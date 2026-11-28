module

public import SingleTuran.Main
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Ordinary Turán densities and the three manuscript claims

The equivalence below preserves all vertices and edges of each forbidden
hypergraph. It identifies the two finite extremal numbers for every host
order. The convergence theorem for the proof library therefore identifies
the ordinary limit used in the public statements.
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

private def internalForbidden (r : ℕ) : Forbidden r ≃ SingleTuran.FiniteForbidden r where
  toFun F := ⟨F.order, ⟨F.edges, F.uniform⟩, F.nonempty⟩
  invFun F := ⟨F.order, F.graph.edges, F.graph.uniform, F.hasEdge⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem extremalNumber_eq {r : ℕ} (𝓕 : Set (Forbidden r)) (n : ℕ) :
    extremalNumber 𝓕 n = Family.extremalNumber (internalForbidden r '' 𝓕) n := by
  unfold extremalNumber Family.extremalNumber Family.feasibleEdgeCounts
  apply congrArg (sSup : Set ℕ → ℕ)
  ext k
  constructor
  · rintro ⟨E, hu, hfree, hk⟩
    let G : SingleSpectrum.RGraph r (Fin n) := ⟨E, hu⟩
    refine ⟨G, ?_, hk⟩
    rintro _ ⟨F, hF, rfl⟩ ⟨f⟩
    exact hfree F hF ⟨⟨f.toHom.toFun, f.injective⟩, f.map_edge⟩
  · rintro ⟨G, hfree, hk⟩
    refine ⟨G.edges, G.uniform, ?_, hk⟩
    rintro F hF ⟨f, hf⟩
    exact hfree _ ⟨F, hF, rfl⟩ ⟨{ toFun := f, map_edge := hf, injective := f.injective }⟩

private theorem density_eq {r : ℕ} (𝓕 : Set (Forbidden r)) :
    density 𝓕 = Family.turanDensity (internalForbidden r '' 𝓕) := by
  unfold density
  simp only [extremalNumber_eq]
  exact (Family.tendsto_turanDensity _).limUnder_eq

private theorem singleton_density {r : ℕ} (F : Forbidden r) :
    density {F} = ((internalForbidden r) F).graph.turanDensity := by
  rw [density_eq, Set.image_singleton, Family.turanDensity_singleton]

private theorem singleSpectrum_eq (r : ℕ) :
    singleSpectrum r = SingleSpectrum.singleTuranSpectrum r := by
  ext x
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.order, ((internalForbidden r) F).graph, F.nonempty, (singleton_density F).symm⟩
  · rintro ⟨n, G, hG, rfl⟩
    exact ⟨(internalForbidden r).symm ⟨n, G, hG⟩, singleton_density _⟩

private theorem familySpectrum_eq (r : ℕ) :
    familySpectrum r = SingleTuran.familyTuranSpectrum r := by
  ext x
  constructor
  · rintro ⟨𝓕, rfl⟩
    exact ⟨_, (density_eq 𝓕).symm⟩
  · rintro ⟨𝓕, rfl⟩
    refine ⟨(internalForbidden r) ⁻¹' 𝓕, ?_⟩
    rw [density_eq, Set.image_preimage_eq _ (internalForbidden r).surjective]

/-- Theorem 1.1. For every sufficiently large uniformity the closure of the
single-forbidden spectrum equals the arbitrary-family spectrum. -/
theorem closure_single_eq_family :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → closure (singleSpectrum r) = familySpectrum r := by
  simpa only [singleSpectrum_eq, familySpectrum_eq, SingleSpectrum.closedSingleTuranSpectrum]
    using SingleTuran.closure_single_eq_family

/-- Corollary 1.2. Both spectra in Theorem 1.1 consist of zero and the closed
interval from `r! / r^r` to one, with a common threshold for the equalities. -/
theorem full_interval_corollary :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      closure (singleSpectrum r) = familySpectrum r ∧
      familySpectrum r = ({0} : Set ℝ) ∪ Icc ((r.factorial : ℝ) / (r : ℝ) ^ r) 1 := by
  simpa only [singleSpectrum_eq, familySpectrum_eq, SingleSpectrum.closedSingleTuranSpectrum,
    SingleTuran.alpha] using SingleTuran.full_interval_corollary

/-- Corollary 1.3. Once the uniformity is large enough, a single forbidden
hypergraph approximates the density of any family to any positive accuracy. -/
theorem approximation_corollary :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ 𝓕 : Set (Forbidden r), ∀ ε : ℝ, 0 < ε →
      ∃ F : Forbidden r, |density {F} - density 𝓕| < ε := by
  obtain ⟨R, hR⟩ := SingleTuran.approximation_corollary
  refine ⟨R, ?_⟩
  intro r hr 𝓕 ε hε
  obtain ⟨n, G, hG, h⟩ := hR r hr (internalForbidden r '' 𝓕) ε hε
  refine ⟨(internalForbidden r).symm ⟨n, G, hG⟩, ?_⟩
  rw [singleton_density, density_eq]
  exact h

end SingleTuran.Registry
