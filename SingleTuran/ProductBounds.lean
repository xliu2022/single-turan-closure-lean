/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import SingleSpectrum.CommonTactics

/-! # A finite product estimate for dominant-part extraction

This elementary product estimate replaces the logarithmic estimate in the
draft without changing its conclusion or its threshold on `r`.
-/

@[expose] public section

namespace SingleTuran

open Finset

/-- An elementary reciprocal bound for a product of numbers in `[0,1]`.
The multiplication form avoids both division and logarithms. -/
theorem prod_one_sub_mul_one_add_sum_le_one {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    (∏ i ∈ s, (1 - u i)) * (1 + ∑ i ∈ s, u i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hui := hu i (mem_insert_self i s)
    have hus : ∀ j ∈ s, 0 ≤ u j ∧ u j ≤ 1 := fun j hj => hu j (mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, u j := sum_nonneg (fun j hj => (hus j hj).1)
    have hprod : 0 ≤ ∏ j ∈ s, (1 - u j) :=
      prod_nonneg (fun j hj => sub_nonneg.mpr (hus j hj).2)
    have hstep : (1 - u i) * (1 + (u i + ∑ j ∈ s, u j)) ≤
        1 + ∑ j ∈ s, u j := by
      have hmul := mul_nonneg hui.1 hsum
      nlinarith [sq_nonneg (u i)]
    rw [prod_insert hi, sum_insert hi]
    calc
      _ = (∏ j ∈ s, (1 - u j)) *
          ((1 - u i) * (1 + (u i + ∑ j ∈ s, u j))) := by ring
      _ ≤ (∏ j ∈ s, (1 - u j)) * (1 + ∑ j ∈ s, u j) :=
        mul_le_mul_of_nonneg_left hstep hprod
      _ ≤ 1 := ih hus

/-- The exact scalar implication used in the dominant-part argument.
Natural-valued exceptional masses are essential to the final integer step. -/
theorem sum_le_of_prod_one_sub_lower_bound {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (M r : ℕ)
    (hhalf : ∀ i, 2 * a i < r)
    (hr : 2 * M ^ 2 + 2 * M < r)
    (hprod : 1 - 2 * (M : ℝ) / (r : ℝ) ≤
      ∏ i, (1 - 2 * (a i : ℝ) / (r : ℝ))) :
    (∑ i, a i) ≤ M := by
  classical
  have hr0 : 0 < r := by omega
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hr' : 2 * (M : ℝ) ^ 2 + 2 * (M : ℝ) < r := by exact_mod_cast hr
  have hM : (0 : ℝ) ≤ M := by positivity
  have hlow : 0 < 1 - 2 * (M : ℝ) / (r : ℝ) := by
    have hMr : 2 * (M : ℝ) < r := by nlinarith [sq_nonneg (M : ℝ)]
    exact sub_pos.mpr ((div_lt_one hr0').mpr hMr)
  let u : ι → ℝ := fun i => 2 * (a i : ℝ) / (r : ℝ)
  have hu : ∀ i ∈ (univ : Finset ι), 0 ≤ u i ∧ u i ≤ 1 := by
    intro i _
    have hi : (2 : ℝ) * a i < r := by exact_mod_cast hhalf i
    exact ⟨by dsimp [u]; positivity, ((div_lt_one hr0').mpr hi).le⟩
  have hbound := prod_one_sub_mul_one_add_sum_le_one univ u hu
  have hsum : ∑ i, u i = 2 * (∑ i, a i : ℕ) / (r : ℝ) := by
    simp only [u, ← sum_div, ← mul_sum, Nat.cast_sum]
  have hfactor : 0 ≤ 1 + ∑ i, u i := by
    have hs : 0 ≤ ∑ i, u i := sum_nonneg (fun i hi => (hu i hi).1)
    linarith
  have hbound' : (1 - 2 * (M : ℝ) / (r : ℝ)) *
      (1 + 2 * (∑ i, a i : ℕ) / (r : ℝ)) ≤ 1 := by
    rw [← hsum]
    exact (mul_le_mul_of_nonneg_right hprod hfactor).trans hbound
  by_contra hn
  have hnat : M + 1 ≤ ∑ i, a i := by omega
  have hreal : (M : ℝ) + 1 ≤ (∑ i, a i : ℕ) := by exact_mod_cast hnat
  have hsmall : (1 - 2 * (M : ℝ) / (r : ℝ)) *
      (1 + 2 * ((M : ℝ) + 1) / (r : ℝ)) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left ?_ hlow.le) hbound'
    gcongr
  have hstrict : 1 < (1 - 2 * (M : ℝ) / (r : ℝ)) *
      (1 + 2 * ((M : ℝ) + 1) / (r : ℝ)) := by
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0'
    have hid : (1 - 2 * (M : ℝ) / (r : ℝ)) *
        (1 + 2 * ((M : ℝ) + 1) / (r : ℝ)) =
        1 + 2 * ((r : ℝ) - (2 * (M : ℝ) ^ 2 + 2 * (M : ℝ))) / (r : ℝ) ^ 2 := by
      field_simp [hrne]
      ring
    rw [hid]
    have hp : 0 < 2 * ((r : ℝ) - (2 * (M : ℝ) ^ 2 + 2 * (M : ℝ))) / (r : ℝ) ^ 2 :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr hr')) (sq_pos_of_pos hr0')
    linarith
  exact (not_lt_of_ge hsmall) hstrict

end SingleTuran
