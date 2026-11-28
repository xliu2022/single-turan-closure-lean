/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.MainStatement
public import SingleTuran.TransferAsymptotics

/-! # Final same-uniformity transfer and equality of the spectra

`OrdinaryTransfer` states the combinatorial input separately from the scalar
calculus of `upsilon`. It concerns the actual densities of single finite
forbidden graphs. Its unconditional proof is in `OrdinaryTransfer.lean`;
the present module proves the finishing implication from that interface.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology

/-- The ordinary-density transfer interface used in Section 8.
An independent finite-tree proof is supplied by `ordinary_transfer`. -/
def OrdinaryTransfer : Prop :=
  ∀ r : ℕ, 3 ≤ r → MapsTo (upsilon r) (singleTuranSpectrum r) (singleTuranSpectrum r)

theorem eventual_full_interval_of_pastbarrier_and_transfer
    (hbarrier : ∀ᶠ r : ℕ in atTop,
      Icc (alpha r) (37 / 100 : ℝ) ⊆ closedSingleTuranSpectrum r)
    (htransfer : OrdinaryTransfer) :
    ∀ᶠ r : ℕ in atTop, Icc (alpha r) 1 ⊆ closedSingleTuranSpectrum r := by
  filter_upwards [eventually_ge_atTop 3, hbarrier,
    eventually_alpha_lt (by norm_num : (0 : ℝ) < 37 / 100),
    eventually_upsilon_alpha_lt_thirty_seven_hundredths] with r hr hbarrier ha hoverlap
  have hunit : singleTuranSpectrum r ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    have h := singleTuranSpectrum_subset_Ico r hx
    exact ⟨h.1, h.2.le⟩
  exact interval_extension_in_closure (by omega) hunit (htransfer r hr)
    (alpha_nonneg r) ha.le (by norm_num) hbarrier hoverlap.le

/-- The final implication of Section 8. Its two mathematical inputs are
displayed explicitly, and the conclusion uses ordinary embedding-free
densities and the actual arbitrary-family spectrum. -/
theorem main_of_pastbarrier_and_transfer
    (hbarrier : ∀ᶠ r : ℕ in atTop,
      Icc (alpha r) (37 / 100 : ℝ) ⊆ closedSingleTuranSpectrum r)
    (htransfer : OrdinaryTransfer) : MainTheoremStatement := by
  have hfull := eventual_full_interval_of_pastbarrier_and_transfer hbarrier htransfer
  have hfinal : ∀ᶠ r : ℕ in atTop,
      closedSingleTuranSpectrum r = familyTuranSpectrum r ∧
        familyTuranSpectrum r = ({0} : Set ℝ) ∪ Icc (alpha r) 1 := by
    filter_upwards [eventually_ge_atTop 1, hfull] with r hr hI
    exact ⟨closure_single_eq_family_of_interval (by omega) hI,
      familyTuranSpectrum_eq_gap_of_interval (by omega) hI⟩
  exact eventually_atTop.mp hfinal

/-- The approximation corollary follows from the exact main proposition;
the forbidden family may be infinite or empty. -/
theorem approximation_of_main (hmain : MainTheoremStatement) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ 𝓕 : Family r, ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, ∃ F : RGraph r (Fin n), F.edges.Nonempty ∧
        |F.turanDensity - Family.turanDensity 𝓕| < ε := by
  obtain ⟨R, hR⟩ := hmain
  refine ⟨max R 1, ?_⟩
  intro r hr 𝓕 ε hε
  have hRr := hR r ((le_max_left R 1).trans hr)
  have hinterval : Icc (alpha r) 1 ⊆ closedSingleTuranSpectrum r := by
    rw [hRr.1, hRr.2]
    exact subset_union_right
  exact family_density_approximated_by_single_of_interval
    (by have := (le_max_right R 1).trans hr; omega) hinterval 𝓕 hε

end SingleTuran
