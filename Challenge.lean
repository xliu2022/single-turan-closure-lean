module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The closure of the single-forbidden Turán spectrum

Wanfang Chen and Xizhi Liu prove that at every sufficiently large uniformity
the closure of the single-forbidden spectrum equals the arbitrary-family
spectrum. Both consist of zero and the closed interval from `r! / r^r` to one.
The same threshold works for approximation of every family at every accuracy.
-/

@[expose] public section

namespace SingleTuran.Registry

open Filter Set

/-- A finite simple uniform hypergraph with at least one edge. Its vertex
set is all of `Fin order`, including any isolated vertices. -/
structure Forbidden (r : ℕ) where
  order : ℕ
  edges : Finset (Finset (Fin order))
  uniform : ∀ e ∈ edges, e.card = r
  nonempty : edges.Nonempty

/-- The maximum edge count on `n` vertices when every member of the family
is forbidden. A copy is an injective map on vertices carrying edges to edges. -/
noncomputable def extremalNumber {r : ℕ} (𝓕 : Set (Forbidden r)) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card = r) ∧
    (∀ F ∈ 𝓕, ¬ ∃ f : Fin F.order ↪ Fin n, ∀ e ∈ F.edges, e.image f ∈ G) ∧
    G.card = k}

/-- The ordinary Turán density, the limit of extremal edge counts divided
by the number of possible edges as the host order tends to infinity. -/
noncomputable def density {r : ℕ} (𝓕 : Set (Forbidden r)) : ℝ :=
  limUnder atTop (fun n : ℕ => (extremalNumber 𝓕 n : ℝ) / (n.choose r : ℝ))

/-- Densities obtained by forbidding one finite hypergraph. -/
def singleSpectrum (r : ℕ) : Set ℝ :=
  Set.range (fun F : Forbidden r => density {F})

/-- Densities obtained by forbidding an arbitrary family. The family may
be infinite or empty. -/
def familySpectrum (r : ℕ) : Set ℝ :=
  Set.range (density (r := r))

/-- Theorem 1.1. For every sufficiently large uniformity the closure of the
single-forbidden spectrum equals the arbitrary-family spectrum. -/
theorem closure_single_eq_family :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → closure (singleSpectrum r) = familySpectrum r := by
  sorry

/-- Corollary 1.2. Both spectra in Theorem 1.1 consist of zero and the closed
interval from `r! / r^r` to one, with a common threshold for the equalities. -/
theorem full_interval_corollary :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      closure (singleSpectrum r) = familySpectrum r ∧
      familySpectrum r = ({0} : Set ℝ) ∪ Icc ((r.factorial : ℝ) / (r : ℝ) ^ r) 1 := by
  sorry

/-- Corollary 1.3. Once the uniformity is large enough, a single forbidden
hypergraph approximates the density of any family to any positive accuracy. -/
theorem approximation_corollary :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ 𝓕 : Set (Forbidden r), ∀ ε : ℝ, 0 < ε →
      ∃ F : Forbidden r, |density {F} - density 𝓕| < ε := by
  sorry

end SingleTuran.Registry
