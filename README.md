# Single-forbidden Turán spectrum closure

Lean formalization of Theorem 1.1 and Corollaries 1.2 and 1.3 of
*The closure of the single-forbidden Turán spectrum in large uniformities*
by Wanfang Chen and Xizhi Liu.

## Palomar statements

[Challenge.lean](Challenge.lean) states all three results using only Mathlib
imports. It defines an ordinary copy by an injection on the entire vertex set
and defines Turán density as the limit of normalized extremal edge counts.
[Solution.lean](Solution.lean) identifies these counts with the proof library's
extremal numbers for every host order, applies the library's convergence
theorem, and proves the three statements. The declarations selected for
comparison and the project provenance are recorded in
[comparator.json](comparator.json) and [formalization.yaml](formalization.yaml).

## Verified result

`SingleTuran/Main.lean` exports the unconditional theorem

```lean
SingleTuran.main_theorem : SingleTuran.MainTheoremStatement
```

The exact statement uses ordinary injective-copy Turán densities:

\[
\exists R\;\forall r\ge R,\qquad
\overline{\Pi_r^{(1)}}=\Pi_r^{(\infty)}
=\{0\}\cup[r!/r^r,1].
\]

The manuscript's main equality, interval description, and approximation form
are also exported as `closure_single_eq_family`, `full_interval_corollary`,
and `approximation_corollary`, respectively. The approximation statement
includes arbitrary infinite and empty forbidden families; its threshold
precedes the choice of both family and error.

Both formerly external inputs are proved without mathematical parameters:

- `SingleTuran.Endpoint.endpoint_seed : EndpointSeed`.
- `SingleTuran.ordinary_transfer : OrdinaryTransfer`.

The endpoint proof uses the actual finite ten-uniform construction with
common collision bounds `(15,3)`. The ordinary transfer is proved by an
explicit finite tree construction and matching bounds for its actual
ordinary Turán density. No missing theorem is assumed as an axiom.

## Final verification

The clean rebuild covered all 188 proof modules, including Solution.
The axiom audit passed for 3,868 declarations owned by those modules,
including private and generated declarations. The verifier also checks the
type of the unconditional library theorem and prints the axiom dependencies
of all three compared declarations. The library type check is

```lean
module

import SingleTuran
import SingleTuran.MainStatement
example : SingleTuran.MainTheoremStatement := SingleTuran.main_theorem
#print axioms SingleTuran.main_theorem
```

The permitted axiom list is exactly:

```text
propext
Classical.choice
Quot.sound
```

The proof-source audit rejects `sorry`, `admit`, newly declared `axiom`,
`native_decide`, `unsafe`, and `implemented_by`. The verifier also checks the
actual Lean version, all installed dependency revisions and tracked source
cleanliness, public-import coverage, and unchanged source hashes throughout
the build. Challenge is built separately and has three deliberate theorem
holes, one for each Comparator target.

Reproducible records:

- `docs/verification/final/build-report.json`: exact source hashes, runtime
  pins, and every module's build result.
- `docs/verification/final/axioms.txt`: all-declaration axiom audit.
- `docs/verification/final/main-acceptance.txt`: exact-main acceptance output.
- `docs/verification/final/comparator-report.json`: local comparison of the
  two exports and kernel replay results.
- `docs/completion-status.json`: concise machine-readable completion record.
- `docs/semantic-review.json`: separate source-level review of meanings,
  quantifiers, graph constructions, and normalization.

Earlier selected-root reports are historical milestones. The `final` report
is the acceptance record for the delivered complete source snapshot.

## Rebuild

- Lean: `leanprover/lean4:v4.35.0-rc2`.
- mathlib: commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
- `lake-manifest.json` pins transitive dependencies.

With Lean/Elan installed and access to the pinned dependencies, run from the
project directory:

```sh
lake exe cache get
lake build
python3 scripts/verify.py --require-main --timeout 600 --jobs 1
```

On Linux with Bubblewrap and the pinned toolchain binaries on the path, run

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

The repository's **Palomar mechanical verification** GitHub Actions workflow
runs the pinned Palomar verifier against the selected commit on Linux.

The verification command writes fresh results below `docs/verification/` by
default. Add `--report-subdir final` to write into the final-report directory.
An optional `SINGLE_TURAN_LEAN` environment variable selects the executable;
the verifier still requires its version to match `lean-toolchain`.

## Reading the proof

For a Chinese explanation and review instructions, see
[`docs/formalization-guide.zh.md`](docs/formalization-guide.zh.md).
The manuscript-to-declaration map is
[`docs/manuscript-map.md`](docs/manuscript-map.md).

| Modules | Role in the proof |
| --- | --- |
| `SingleSpectrum/` | Finite hypergraphs, ordinary extremal densities, normalized Lagrangians, minimal supports, and the proved density–Lagrangian bridge. |
| `Separation`, `CoordinateRectangles`, `CoordinateSwitch`, `BinaryLabels`, `Collision` | Product separation, binary labels, and bounded-collision cancellation. |
| `Endpoint*` | Actual endpoint templates, continued fractions and finite caterpillars, exact auxiliary optimizers, ten-graph localization and uniform error, common compact maxima, interval assembly, and collision witnesses. |
| `SeedWidening`, `ThetaConstruction`, `FinitePropagation`, `BCPropagation`, `LagrangianMesh` | Widening the endpoint seed and propagating intervals with fixed finite collision data. |
| `Initial*`, `Dominant*`, `ZeroTwo`, `Count*`, `Poisson*`, `BinomialPoisson`, `ProfileIntervals` | Initial intervals, separated/even profiles, dominant coordinates, and the interval extending to `37/100`. |
| `OrdinaryTree*`, `OrdinaryTransfer*` | Independent finite-tree proof of ordinary single-forbidden transfer, including the deletion upper bound and actual finite-template approximation lower bound. |
| `TransferAnalysis`, `TransferAsymptotics`, `FinalTransfer` | Scalar iteration and overlap, filling the interval to one at fixed uniformity. |
| `FamilyDensity`, `FamilyDensityRealization`, `FamilyFromBC` | Actual arbitrary-family densities and threshold-family realization of the interval. |
| `InternalProof`, `EndpointConsequences`, `Main` | Assembly of the manuscript and discharge of both external interfaces. |

## Mathematical conventions and scope

A finite simple `r`-graph has finite sets as edges, each of size `r`.
A homomorphism preserves edges and is injective on each edge. An embedding
is globally injective and need not reflect nonedges. Ordinary forbidden-copy
densities are defined using embeddings; homomorphisms enter through proved
bridge lemmas.

The normalized Lagrangian is `r!` times the edge-monomial sum on nonnegative
weights of total mass one. Forbidden families are arbitrary sets of finite
graphs having an edge, and the family itself may be empty. The single spectrum
is the set of actual ordinary densities, and its closure is the usual
topological closure in the reals.

The theorem proves the existence of a sufficiently large uniformity threshold,
as the manuscript does. It does not supply a numerical optimal threshold or
an extracted executable algorithm for the final approximation statement.

## Provenance

`paper/main.tex` is the supplied draft. The dated endpoint source is included
under `paper/external/`. Its role and the independent ordinary-transfer proof
are documented in `docs/external-inputs.md`. The unavailable full original
Ai–Ding–Liu–Yang paper is not claimed to have been read or verified.

The files adapted from the earlier `SingleSpectrum` project and their
pre-migration hashes are recorded in `docs/reused-source-provenance.json`.
The final build report records the hashes of the current module-system
sources. The Lean files retain their licensing and attribution.

The local compiler helper's optional read-only import-page warming addresses
an observed filesystem stall. It does not change Lean proof-checking options
or the contents of imported modules.
