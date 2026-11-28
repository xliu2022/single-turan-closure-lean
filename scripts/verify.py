#!/usr/bin/env python3
"""Rebuild every project module from source and audit all declaration axioms.

Dependency objects are read from the installed, pinned Lake packages. Project
objects are written to a fresh isolated directory: copied development objects
cannot make a failed or unbuilt source file appear verified.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_executable() -> str:
    configured = os.environ.get("SINGLE_TURAN_LEAN")
    local = ROOT / ".local-runtime.json"
    if configured:
        return configured
    if local.exists():
        return json.loads(local.read_text())["lean"]
    found = shutil.which("lean")
    if not found:
        raise SystemExit("Install lean-toolchain or set SINGLE_TURAN_LEAN.")
    return found


def runtime_pin_record(lean: str) -> dict:
    """Check the executable version and actual installed dependency revisions."""
    expected = (ROOT / "lean-toolchain").read_text().strip()
    version = subprocess.run([lean, "--version"], cwd=ROOT, capture_output=True,
                             text=True, timeout=30)
    version_text = version.stdout.strip()
    match = re.search(r"\(version ([^,\s]+)", version_text)
    expected_version = expected.rsplit(":", 1)[-1].removeprefix("v")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())

    def inspect(package):
        path = ROOT / manifest.get("packagesDir", ".lake/packages") / package["name"]
        head = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"],
                              capture_output=True, text=True, timeout=30)
        status = subprocess.run(
            ["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"],
            capture_output=True, text=True, timeout=30)
        actual = head.stdout.strip()
        return {
            "package": package["name"],
            "expected_revision": package["rev"],
            "actual_revision": actual,
            "revision_matches": head.returncode == 0 and actual == package["rev"],
            "tracked_source_clean": status.returncode == 0 and not status.stdout.strip(),
        }

    packages = [p for p in manifest["packages"] if p.get("type") == "git"]
    with ThreadPoolExecutor(max_workers=4) as pool:
        dependencies = list(pool.map(inspect, packages))
    version_matches = version.returncode == 0 and bool(match) and match.group(1) == expected_version
    return {
        "expected_toolchain": expected,
        "actual_lean_version": version_text,
        "lean_version_matches": version_matches,
        "dependencies": dependencies,
        "passed": version_matches and all(
            p["revision_matches"] and p["tracked_source_clean"] for p in dependencies),
    }


def code_without_comments(text: str) -> str:
    """Remove nested Lean comments and strings before checking declarations."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        pair = text[i : i + 2]
        c = text[i]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif string:
            if c == "\\":
                i += 2
            else:
                if c == '"':
                    string = False
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        elif c == '"':
            string = True
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def source_modules() -> dict[str, Path]:
    sources = {}
    for namespace in ("SingleSpectrum", "SingleTuran"):
        for path in sorted((ROOT / namespace).rglob("*.lean")):
            sources[".".join(path.relative_to(ROOT).with_suffix("").parts)] = path
    for name in ("SingleTuran", "Solution"):
        sources[name] = ROOT / (name + ".lean")
    return sources


def project_imports(path: Path) -> list[str]:
    code = code_without_comments(path.read_text())
    return re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.]+)", code)


def import_closure(roots: list[str], sources: dict[str, Path]) -> set[str]:
    selected: set[str] = set()

    def visit(name: str) -> None:
        if name in selected:
            return
        if name not in sources:
            raise SystemExit(f"Unknown project root {name}")
        selected.add(name)
        for dep in project_imports(sources[name]):
            if dep in sources:
                visit(dep)

    for root in roots:
        visit(root)
    return selected


def ordered_modules(sources: dict[str, Path]) -> list[str]:
    order, active, done = [], set(), set()

    def visit(name: str) -> None:
        if name in done:
            return
        if name in active:
            raise RuntimeError(f"Import cycle at {name}")
        active.add(name)
        for dep in project_imports(sources[name]):
            if dep in sources:
                visit(dep)
            elif dep.startswith(("SingleTuran.", "SingleSpectrum.")):
                raise RuntimeError(f"Missing source dependency {dep} of {name}")
        active.remove(name)
        done.add(name)
        order.append(name)

    for name in sources:
        visit(name)
    return order


AUDIT_BODY = '''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := env.header.moduleNames
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let owner := (env.getModuleIdxFor? name).bind fun i => modules[i.toNat]?
    if owner.any (fun m => m == `Solution || (`SingleTuran).isPrefixOf m ||
        (`SingleSpectrum).isPrefixOf m) then
      if info.isAxiom then
        throwError "Project axiom {name}"
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
          throwError "Unapproved axiom {ax} in {name}"
      logInfo m!"{name}: {axioms}"
      count := count + 1
  logInfo m!"AUDIT PASSED: {count} project declarations, including private declarations; only propext, Classical.choice, Quot.sound."
'''


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=int, default=300,
                        help="maximum seconds for each module; default 300")
    parser.add_argument("--jobs", type=int, default=0,
                        help="Lean worker threads per compiler process; default 0")
    parser.add_argument("--roots", nargs="*", default=None,
                        help="optional selected module roots; include all transitive project dependencies")
    parser.add_argument("--report-subdir", default="",
                        help="optional subdirectory below docs/verification")
    parser.add_argument("--require-main", action="store_true",
                        help="also require the unconditional SingleTuran.main_theorem with the exact target type")
    args = parser.parse_args()
    lean = lean_executable()
    sources = source_modules()
    aggregate_missing = sorted(set(sources) - {"Solution"} - import_closure(["SingleTuran"], sources))
    if args.roots:
        selected = import_closure(args.roots, sources)
        sources = {name: path for name, path in sources.items() if name in selected}
    order = ordered_modules(sources)
    initial_hashes = {name: sha256(path) for name, path in sources.items()}
    run_name = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
    output = ROOT / ".verification" / run_name
    objects = output / "lib" / "lean"
    objects.mkdir(parents=True)
    logs = output / "logs"
    logs.mkdir()
    report = {
        "run_utc": run_name,
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "lake_manifest_sha256": sha256(ROOT / "lake-manifest.json"),
        "source_hashes": initial_hashes,
        "selected_roots": args.roots,
        "modules_not_reachable_from_aggregate": aggregate_missing,
        "project_objects_rebuilt_from_source": True,
        "modules": [],
        "status": "running",
        "main_theorem_checked": False,
        "complete_formalization": False,
    }
    reports = ROOT / "docs" / "verification" / args.report_subdir
    reports.mkdir(parents=True, exist_ok=True)
    report_path = reports / "build-report.json"

    def save():
        report_path.write_text(json.dumps(report, indent=2) + "\n")

    save()
    if args.require_main and not args.roots and aggregate_missing:
        report["status"] = "failed-aggregate-coverage"
        report["failure"] = "The public SingleTuran import does not reach every project module."
        save()
        print(report["failure"], flush=True)
        print("\n".join(aggregate_missing), flush=True)
        return 1
    try:
        report["runtime_pins"] = runtime_pin_record(lean)
    except (OSError, subprocess.TimeoutExpired) as error:
        report["runtime_pins"] = {"passed": False, "error": str(error)}
    if not report["runtime_pins"]["passed"]:
        report["status"] = "failed-runtime-pins"
        report["failure"] = "The installed executable/dependency revisions do not match the pinned runtime."
        save()
        print(report["failure"], flush=True)
        return 1
    save()
    banned = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
    for name, path in sources.items():
        bad = banned.search(code_without_comments(path.read_text()))
        if bad:
            report["status"] = "failed-source-audit"
            report["failure"] = f"{name}: disallowed token {bad.group()}"
            save()
            print(report["failure"], flush=True)
            return 1

    env = os.environ.copy()
    dependency_paths = [p / ".lake/build/lib/lean"
                        for p in sorted((ROOT / ".lake/packages").iterdir())]
    env["LEAN_PATH"] = ":".join(str(p) for p in [objects, *dependency_paths])
    env["SINGLE_TURAN_LEAN_PATH"] = env["LEAN_PATH"]
    env["SINGLE_TURAN_LEAN"] = lean

    def run_logged(command, log_path):
        with log_path.open("w") as log:
            process = subprocess.Popen(command, cwd=ROOT, env=env, stdout=log,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            try:
                return process.wait(timeout=args.timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                return "timeout"
            except KeyboardInterrupt:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                report["status"] = "interrupted"
                save()
                raise

    runner = [sys.executable, str(ROOT / "scripts/lean_local.py")]
    print(f"Rebuilding {len(order)} source modules in {output.relative_to(ROOT)}", flush=True)
    for i, name in enumerate(order, 1):
        path = sources[name]
        obj = objects / Path(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log_path = logs / (name + ".log")
        command = [*runner, f"-j{args.jobs}", "-o", str(obj), str(path)]
        print(f"[{i}/{len(order)}] {name}", flush=True)
        start = time.monotonic()
        exit_code = run_logged(command, log_path)
        entry = {"module": name, "exit_code": exit_code,
                 "elapsed_seconds": round(time.monotonic() - start, 3),
                 "source_sha256": initial_hashes[name]}
        report["modules"].append(entry)
        if exit_code != 0:
            report["status"] = "failed-build"
            report["failure"] = name
            save()
            print(log_path.read_text(), flush=True)
            print(f"FAILED: {name} ({exit_code})", flush=True)
            return 1
        if sha256(path) != initial_hashes[name]:
            report["status"] = "source-changed-during-build"
            report["failure"] = name
            save()
            return 1
        save()

    audit_file = output / "Audit.lean"
    audit_file.write_text("module\n\nmeta import Lean.Util.CollectAxioms\nmeta import Lean.Elab.Command\n" +
                         "\n".join("import all " + name for name in order) + "\n" + AUDIT_BODY)
    audit_log = reports / "axioms.txt"
    audit_code = run_logged([*runner, f"-j{args.jobs}", str(audit_file)], audit_log)
    report["axiom_audit_exit_code"] = audit_code
    if audit_code != 0:
        report["status"] = "failed-axiom-audit"
        save()
        print(audit_log.read_text(), flush=True)
        return 1
    audit_count = re.search(r"AUDIT PASSED: (\d+) project declarations", audit_log.read_text())
    if not audit_count:
        report["status"] = "failed-axiom-audit"
        report["failure"] = "The axiom audit did not emit its completion marker."
        save()
        return 1
    report["audited_project_declarations"] = int(audit_count.group(1))
    if args.require_main:
        main_file = output / "MainAcceptance.lean"
        registry_import = "import Solution\n" if "Solution" in sources else ""
        compared = json.loads((ROOT / "comparator.json").read_text())["theorem_names"]
        registry_checks = "".join(f"#print axioms {name}\n" for name in compared) if registry_import else ""
        main_file.write_text(
            "module\n\nimport SingleTuran\nimport SingleTuran.MainStatement\n" + registry_import +
            "example : SingleTuran.MainTheoremStatement := SingleTuran.main_theorem\n"
            "#print axioms SingleTuran.main_theorem\n" + registry_checks)
        main_log = reports / "main-acceptance.txt"
        main_code = run_logged([*runner, f"-j{args.jobs}", str(main_file)], main_log)
        report["main_acceptance_exit_code"] = main_code
        if main_code != 0:
            report["status"] = "failed-main-acceptance"
            save()
            print(main_log.read_text(), flush=True)
            return 1
        report["main_theorem_checked"] = True
    final_hashes = {name: sha256(path) for name, path in sources.items()}
    if final_hashes != initial_hashes:
        report["status"] = "source-changed-during-build"
        save()
        return 1
    report["status"] = "passed"
    report["source_hashes_unchanged"] = True
    report["complete_formalization"] = bool(args.require_main and not args.roots)
    report["allowed_axioms"] = ["propext", "Classical.choice", "Quot.sound"]
    report["note"] = (
        "The unconditional main theorem has the exact target type; all project sources and declaration axioms passed."
        if report["complete_formalization"] else
        "This verifies the listed declarations. It does not assert that the manuscript main theorem has been formalized.")
    save()
    print("PASS: clean source build and declaration axiom audit.", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
