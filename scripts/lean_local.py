#!/usr/bin/env python3
"""Run the pinned Lean against installed project/package objects.

Normal reproduction uses `lake build`.  This helper also supports installations
whose Lean binary is supplied explicitly through SINGLE_TURAN_LEAN.
"""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
lean = os.environ.get('SINGLE_TURAN_LEAN') or shutil.which('lean')
config = root / '.local-runtime.json'
if not lean and config.exists():
    lean = json.loads(config.read_text())['lean']
if not lean:
    raise SystemExit('Install the toolchain in lean-toolchain, or set SINGLE_TURAN_LEAN.')
paths = [root / '.lake/build/lib/lean']
paths += [p / '.lake/build/lib/lean' for p in sorted((root / '.lake/packages').iterdir())]
env = os.environ.copy()
env['LEAN_PATH'] = os.environ.get('SINGLE_TURAN_LEAN_PATH', ':'.join(str(p) for p in paths))

def warm_waiting_imports(child, warmed):
    """Read imported objects if the Linux loader is waiting for file pages.

    Some mounted caches stall on an mmap page fault even though an ordinary
    read succeeds.  This changes no files or Lean options: it reads only object
    files already opened or mapped by this child.  Other platforms simply skip
    this optional runtime workaround.
    """
    proc = Path('/proc') / str(child.pid)
    try:
        waits = [p.read_text() for p in (proc / 'task').glob('*/wchan')]
        if 'folio_wait_bit_common' not in waits:
            return
        paths = []
        for fd in (proc / 'fd').iterdir():
            try:
                paths.append(str(fd.resolve(strict=True)))
            except OSError:
                pass
        def is_object(path):
            return path.endswith(('.olean', '.olean.server', '.olean.private'))
        now = time.monotonic()
        def retry_due(path):
            return now - warmed.get(path, float('-inf')) >= 15
        paths = [p for p in paths if is_object(p) and retry_due(p)]
        if not paths:
            # Lean may close the descriptor before touching the mapped pages.
            paths = [line.split(maxsplit=5)[5]
                     for line in (proc / 'maps').read_text().splitlines()
                     if len(line.split(maxsplit=5)) == 6]
            paths = [p for p in paths if is_object(p) and retry_due(p)]
        paths = list(dict.fromkeys(paths))
        if paths:
            print(f'[Lean runtime] Reading {len(paths)} mapped import objects to resume file I/O.',
                  file=sys.stderr, flush=True)
            if len(paths) <= 2:
                for path in paths:
                    print(f'[Lean runtime] Object: {path}', file=sys.stderr, flush=True)
        started = time.monotonic()
        completed = 0
        for path in paths:
            if child.poll() is not None:
                return
            try:
                with open(path, 'rb') as source:
                    while source.read(1024 * 1024):
                        pass
                warmed[path] = time.monotonic()
                completed += 1
            except OSError:
                pass
        if paths:
            elapsed = time.monotonic() - started
            print(f'[Lean runtime] Read {completed} import objects in {elapsed:.1f}s.',
                  file=sys.stderr, flush=True)
    except (OSError, ProcessLookupError):
        pass


compiler_lock = None
if os.environ.get('SINGLE_TURAN_PARALLEL_PROOFS', '0') != '1':
    try:
        import fcntl
        compiler_lock = (root / '.lean-compiler.lock').open('a')
        try:
            fcntl.flock(compiler_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print('[Lean runtime] Waiting for the project compiler.', file=sys.stderr, flush=True)
            fcntl.flock(compiler_lock, fcntl.LOCK_EX)
    except ImportError:
        pass

child = subprocess.Popen([lean, *sys.argv[1:]], cwd=root, env=env)
warmed = {}
try:
    while True:
        try:
            code = child.wait(timeout=3)
            break
        except subprocess.TimeoutExpired:
            if os.environ.get('SINGLE_TURAN_WARM_IMPORTS', '1') != '0':
                warm_waiting_imports(child, warmed)
except KeyboardInterrupt:
    if child.poll() is None:
        child.terminate()
    code = child.wait()
raise SystemExit(code)
