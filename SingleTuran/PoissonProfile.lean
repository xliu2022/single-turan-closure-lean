/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.Profile
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Finite Poisson profile probabilities

The definitions use real-valued finite sums.  The normalization theorem for
the exponential series supplies total mass one.
-/

@[expose] public section

namespace SingleTuran

open Set Filter
open scoped BigOperators Topology

noncomputable def poissonWeight (j : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ j / (j.factorial : ℝ)

noncomputable def poissonProfile (E : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ E, poissonWeight j t

noncomputable def poissonMaximum (E : Finset ℕ) : ℝ :=
  sSup (poissonProfile E '' Ici 0)

theorem poissonWeight_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonWeight j t := by unfold poissonWeight; positivity

theorem continuous_poissonWeight (j : ℕ) : Continuous (poissonWeight j) := by
  unfold poissonWeight
  fun_prop

theorem continuous_poissonProfile (E : Finset ℕ) : Continuous (poissonProfile E) := by
  unfold poissonProfile
  exact continuous_finsetSum _ (fun j _ => continuous_poissonWeight j)

theorem poissonProfile_nonneg (E : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonProfile E t :=
  Finset.sum_nonneg (fun j _ => poissonWeight_nonneg j ht)

theorem hasSum_poissonWeight (t : ℝ) :
    HasSum (fun j => poissonWeight j t) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t)) using 1
  · simp_rw [poissonWeight, mul_div_assoc]
  · simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]

theorem poissonProfile_le_one (E : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    poissonProfile E t ≤ 1 := by
  have hs := hasSum_poissonWeight t
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum E (fun j _ => poissonWeight_nonneg j ht)

theorem poissonProfile_bddAbove (E : Finset ℕ) :
    BddAbove (poissonProfile E '' Ici 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact poissonProfile_le_one E ht

theorem poissonProfile_le_maximum (E : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    poissonProfile E t ≤ poissonMaximum E :=
  le_csSup (poissonProfile_bddAbove E) ⟨t, ht, rfl⟩

theorem poissonMaximum_le {E : Finset ℕ} {M : ℝ}
    (hM : ∀ t, 0 ≤ t → poissonProfile E t ≤ M) : poissonMaximum E ≤ M := by
  unfold poissonMaximum
  apply csSup_le (Nonempty.image _ (nonempty_Ici : (Ici (0 : ℝ)).Nonempty))
  rintro _ ⟨t, ht, rfl⟩
  exact hM t ht

theorem poissonMaximum_mem_unitInterval (E : Finset ℕ) :
    poissonMaximum E ∈ Icc 0 1 := by
  exact ⟨(poissonProfile_nonneg E (t := 0) le_rfl).trans
    (poissonProfile_le_maximum E le_rfl), poissonMaximum_le (fun _ ht => poissonProfile_le_one E ht)⟩

theorem poissonWeight_succ_mul (j : ℕ) (t : ℝ) :
    ((j + 1 : ℕ) : ℝ) * poissonWeight (j + 1) t = t * poissonWeight j t := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem hasSum_mul_poissonWeight (t : ℝ) :
    HasSum (fun j : ℕ => (j : ℝ) * poissonWeight j t) t := by
  have hshift : HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * poissonWeight (j + 1) t) t := by
    simpa only [poissonWeight_succ_mul, mul_one] using (hasSum_poissonWeight t).mul_left t
  simpa using (HasSum.zero_add (f := fun j : ℕ => (j : ℝ) * poissonWeight j t) hshift)

/-- Finite-sum Markov inequality for the Poisson weights. -/
theorem poissonProfile_le_mean_div (E : Finset ℕ) {lower : ℕ} (hlower : 0 < lower)
    (hE : ∀ j ∈ E, lower ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    poissonProfile E t ≤ t / (lower : ℝ) := by
  have hlower' : (0 : ℝ) < lower := by exact_mod_cast hlower
  apply (le_div_iff₀ hlower').mpr
  have hsum : ∑ j ∈ E, (j : ℝ) * poissonWeight j t ≤ t := by
    have hs := hasSum_mul_poissonWeight t
    exact (hs.summable.sum_le_tsum E (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (poissonWeight_nonneg j ht))).trans_eq hs.tsum_eq
  calc
    poissonProfile E t * (lower : ℝ) = ∑ j ∈ E, (lower : ℝ) * poissonWeight j t := by
      rw [poissonProfile, Finset.sum_mul]
      simp only [mul_comm]
    _ ≤ ∑ j ∈ E, (j : ℝ) * poissonWeight j t := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE j hj) (poissonWeight_nonneg j ht)
    _ ≤ t := hsum

theorem tendsto_poissonWeight_atTop (j : ℕ) :
    Tendsto (poissonWeight j) atTop (𝓝 0) := by
  unfold poissonWeight
  simpa only [zero_div, mul_comm] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial : ℝ)

theorem tendsto_poissonProfile_atTop (E : Finset ℕ) :
    Tendsto (poissonProfile E) atTop (𝓝 0) := by
  unfold poissonProfile
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum E (fun j _ => tendsto_poissonWeight_atTop j)

end SingleTuran
