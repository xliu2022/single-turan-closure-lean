/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointConsequences
public import SingleTuran.OrdinaryTransfer

/-! # The unconditional main theorem and its corollaries

Both mathematical inputs of the manuscript's internal implication have
been proved: the actual endpoint construction and the ordinary single-graph
transfer. The conclusion below uses the ordinary injective-copy densities.
-/

@[expose] public section

namespace SingleTuran

open Set SingleSpectrum SingleSpectrum.RGraph

/-- The main theorem together with the explicit interval description.
There are no unproved mathematical inputs or theorem parameters. -/
theorem main_theorem : MainTheoremStatement :=
  main_theorem_of_ordinary_transfer ordinary_transfer

/-- Theorem 1.1 of the manuscript. -/
theorem closure_single_eq_family :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      closedSingleTuranSpectrum r = familyTuranSpectrum r := by
  obtain ⟨R, hR⟩ := main_theorem
  exact ⟨R, fun r hr => (hR r hr).1⟩

/-- Corollary 1.2, with the same eventual threshold for both equalities. -/
theorem full_interval_corollary :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      closedSingleTuranSpectrum r = familyTuranSpectrum r ∧
      familyTuranSpectrum r = ({0} : Set ℝ) ∪ Icc (alpha r) 1 :=
  main_theorem

/-- Corollary 1.3, including arbitrary infinite and empty forbidden families.
The threshold is independent of the family and of the approximation error. -/
theorem approximation_corollary :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ 𝓕 : Family r, ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, ∃ F : RGraph r (Fin n), F.edges.Nonempty ∧
        |F.turanDensity - Family.turanDensity 𝓕| < ε :=
  approximation_of_main main_theorem

end SingleTuran
