/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.Compact
public import SingleSpectrum.CommonTactics

/-! # A rational bound for the limiting zero-or-two threshold

The draft proves `1/4 < τ* < 1/3` by splitting into three intervals and
minimizing a cubic.  A five-term Taylor bound with an exact rational
sum-of-squares identity proves the stronger upper bound `τ* ≤ 50/151`.
The convergence of the finite-uniformity thresholds is a separate result;
it is not assumed or asserted here.
-/

@[expose] public section

namespace SingleTuran

open Set

noncomputable def fifthExponentialTail (t : ℝ) : ℝ :=
  t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120

/-- The explicit rational polynomial estimate also applies to truncated
binomial expansions; it has no analytic hypothesis. -/
theorem fifthExponentialTail_quadratic_lower {t : ℝ} (ht : 0 ≤ t) :
    (151 / 100 : ℝ) * t ^ 2 ≤ fifthExponentialTail t := by
  have hid : t ^ 4 + 5 * t ^ 3 + 20 * t ^ 2 - (606 / 5 : ℝ) * t + 120 =
      ((t - 3 / 2) * ((t - 3 / 2) + 11 / 2)) ^ 2 +
        (103 / 4 : ℝ) * ((t - 3 / 2) - 279 / 1030) ^ 2 + 8364 / 2575 := by
    ring
  have hquartic : 0 ≤ t ^ 4 + 5 * t ^ 3 + 20 * t ^ 2 - (606 / 5 : ℝ) * t + 120 := by
    rw [hid]
    positivity
  have hmul := mul_nonneg ht hquartic
  unfold fifthExponentialTail
  nlinarith

/-- A uniform quadratic lower bound for the exponential. -/
theorem exp_quadratic_lower {t : ℝ} (ht : 0 ≤ t) :
    1 + (151 / 100 : ℝ) * t ^ 2 ≤ Real.exp t := by
  have hseries := Real.sum_le_exp_of_nonneg ht 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at hseries
  have hpoly := fifthExponentialTail_quadratic_lower ht
  unfold fifthExponentialTail at hpoly
  linarith

/-- The continuous value at zero is automatically zero, using real division
by zero. The expression agrees with the manuscript for every positive `t`. -/
noncomputable def limitingThresholdFunction (t : ℝ) : ℝ :=
  t ^ 2 / (2 * (Real.exp t - 1))

@[simp] theorem limitingThresholdFunction_zero : limitingThresholdFunction 0 = 0 := by
  simp [limitingThresholdFunction]

theorem limitingThresholdFunction_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ limitingThresholdFunction t := by
  have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr he))

theorem limitingThresholdFunction_le {t : ℝ} (ht : 0 ≤ t) :
    limitingThresholdFunction t ≤ (50 / 151 : ℝ) := by
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    norm_num
  · have hden : 0 < 2 * (Real.exp t - 1) :=
      mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos))
    apply (div_le_iff₀ hden).mpr
    have h := exp_quadratic_lower hpos.le
    nlinarith

noncomputable def limitingThreshold : ℝ :=
  sSup (limitingThresholdFunction '' Ici (0 : ℝ))

theorem limitingThreshold_values_bddAbove :
    BddAbove (limitingThresholdFunction '' Ici (0 : ℝ)) := by
  refine ⟨50 / 151, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact limitingThresholdFunction_le ht

theorem limitingThresholdFunction_le_sup {t : ℝ} (ht : 0 ≤ t) :
    limitingThresholdFunction t ≤ limitingThreshold :=
  le_csSup limitingThreshold_values_bddAbove ⟨t, ht, rfl⟩

theorem limitingThreshold_le : limitingThreshold ≤ (50 / 151 : ℝ) := by
  apply csSup_le (Nonempty.image _ ⟨0, le_rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact limitingThresholdFunction_le ht

theorem quarter_lt_limitingThreshold : (1 / 4 : ℝ) < limitingThreshold := by
  have hden : 0 < 2 * (Real.exp 1 - 1) :=
    mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
  have hval : (1 / 4 : ℝ) < limitingThresholdFunction 1 := by
    unfold limitingThresholdFunction
    apply (lt_div_iff₀ hden).mpr
    nlinarith [Real.exp_one_lt_three]
  exact hval.trans_le (limitingThresholdFunction_le_sup (by norm_num))

/-- The strict inequalities needed by the even-profile argument. -/
theorem limitingThreshold_between :
    (1 / 4 : ℝ) < limitingThreshold ∧ limitingThreshold < (1 / 3 : ℝ) := by
  exact ⟨quarter_lt_limitingThreshold, limitingThreshold_le.trans_lt (by norm_num)⟩

/-- The explicit barrier crossed in the manuscript is indeed above `1/e`. -/
theorem exp_neg_one_lt_thirty_seven_hundredths :
    Real.exp (-1) < (37 / 100 : ℝ) := by
  rw [Real.exp_neg]
  rw [← one_div]
  apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
  have h := Real.exp_one_gt_d9
  nlinarith

end SingleTuran
