/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.ThetaAnalysis
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Quantitative bounds for finite interval propagation

These are the scalar estimates used in Section 4.  The ratio of consecutive
single-edge Lagrangians is the explicit number `upsilon d 0`.
-/

@[expose] public section

namespace SingleTuran

open Set

theorem theta_zero {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    theta d 0 c = c * upsilon d 0 := by
  rcases hc.eq_or_lt with hc | hc
  · subst c
    simp [theta_eq_left hd (by norm_num : (0 : ℝ) ≤ 0) le_rfl]
  · simpa using theta_eq_mul_upsilon hd hc (by norm_num) hc.le

theorem upsilon_zero_pos {d : ℕ} (hd : 2 ≤ d) : 0 < upsilon d 0 :=
  pow_pos (upsilon_ratio_bounds hd (by norm_num : (0 : ℝ) < 1)).1 _

private theorem one_add_second_order_le_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcoeff : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      cases n with
      | zero => norm_num
      | succ n =>
        simp only [Nat.cast_succ, add_sub_cancel_right]
        positivity
    have hrem : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 3 :=
      mul_nonneg hcoeff (pow_nonneg hx _)
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = (1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2) *
          (1 + x) - ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 3 := by ring
      _ ≤ (1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2) *
          (1 + x) := sub_le_self _ hrem
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

theorem upsilon_zero_mul_reciprocal {d : ℕ} (hd : 2 ≤ d) :
    upsilon d 0 * (1 + ((d - 1 : ℕ) : ℝ)⁻¹) ^ (d - 1) = 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hdn : (d : ℝ) ≠ 0 := by linarith
  have hdn' : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold upsilon
  rw [sub_zero, hdc, ← mul_pow]
  have hbase : (((d : ℝ) - 1) / (d : ℝ)) * (1 + ((d : ℝ) - 1)⁻¹) = 1 := by
    field_simp
    ring
  rw [hbase, one_pow]

/-- The lower bound needed for the initial propagation step and mesh overlap. -/
theorem one_third_lt_upsilon_zero {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) / 3 < upsilon d 0 := by
  have hp := upsilon_zero_pos hd
  have hrec := upsilon_zero_mul_reciprocal hd
  have hlt : (1 + ((d - 1 : ℕ) : ℝ)⁻¹) ^ (d - 1) < 3 :=
    Real.one_add_inv_pow_le_exp.trans_lt Real.exp_one_lt_three
  nlinarith

/-- A second-order binomial bound suffices for the sharp uniform upper bound. -/
theorem upsilon_zero_le_four_ninths {d : ℕ} (hd : 3 ≤ d) :
    upsilon d 0 ≤ (4 : ℝ) / 9 := by
  let n := d - 1
  have hn : 2 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hbound := one_add_second_order_le_pow (inv_nonneg.mpr hnpos.le) n
  have hid : 1 + (n : ℝ) * (n : ℝ)⁻¹ +
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((n : ℝ)⁻¹) ^ 2 =
      5 / 2 - 1 / (2 * (n : ℝ)) := by
    field_simp
    ring
  rw [hid] at hbound
  have hinv : 1 / (2 * (n : ℝ)) ≤ (1 : ℝ) / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpow : (9 : ℝ) / 4 ≤ (1 + (n : ℝ)⁻¹) ^ n := by linarith
  have hrec := upsilon_zero_mul_reciprocal (by omega : 2 ≤ d)
  have hp := upsilon_zero_pos (by omega : 2 ≤ d)
  have hmul := mul_le_mul_of_nonneg_left hpow hp.le
  change upsilon d 0 * (9 / 4) ≤ upsilon d 0 * (1 + ((d - 1 : ℕ) : ℝ)⁻¹) ^ (d - 1) at hmul
  rw [hrec] at hmul
  linarith

/-- Bernoulli's inequality gives a convenient rational majorant. -/
theorem upsilon_le_div_one_sub {d : ℕ} (hd : 2 ≤ d) {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b < 1) : upsilon d b ≤ upsilon d 0 / (1 - b) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hdn : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hbdiv : 0 ≤ b / (d : ℝ) := div_nonneg hb hdpos.le
  have hbdiv1 : b / (d : ℝ) < 1 := (div_lt_one hdpos).mpr (by linarith)
  have hden : 0 < (d : ℝ) - b := by linarith
  have hden' : 0 < 1 - b / (d : ℝ) := sub_pos.mpr hbdiv1
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hbern := one_add_mul_le_pow (by linarith : -(2 : ℝ) ≤ -(b / (d : ℝ))) (d - 1)
  have hlower : 1 - b ≤ (1 - b / (d : ℝ)) ^ (d - 1) := by
    rw [hcast] at hbern
    have hmul : (d : ℝ) * (b / (d : ℝ)) = b := by field_simp
    have hlin : 1 - b ≤ 1 + ((d : ℝ) - 1) * -(b / (d : ℝ)) := by nlinarith
    simpa only [sub_eq_add_neg] using hlin.trans hbern
  have hratio : ((d : ℝ) - 1) / ((d : ℝ) - b) =
      (((d : ℝ) - 1) / (d : ℝ)) / (1 - b / (d : ℝ)) := by
    field_simp
  have hid : upsilon d b = upsilon d 0 / (1 - b / (d : ℝ)) ^ (d - 1) := by
    unfold upsilon
    rw [hratio, div_pow, sub_zero]
  rw [hid]
  exact div_le_div_of_nonneg_left (upsilon_zero_pos hd).le (sub_pos.mpr hb1) hlower

/-- The numerical slack used to overlap consecutive bounded-collision classes.
The hypotheses use `a ≤ p*v`, equivalent to `v ≥ a/p` since `p>0`. -/
theorem theta_overlap_bound {d : ℕ} (hd : 3 ≤ d) {a v c : ℝ}
    (ha : 0 ≤ a) (hv : 0 < v) (hscale : a ≤ upsilon d 0 * v)
    (hc : c ≤ (8 : ℝ) / 5 * v) :
    theta d a c ≤ (64 : ℝ) / 65 * v := by
  let p := upsilon d 0
  let q : ℝ := 8 / 5
  have hd2 : 2 ≤ d := by omega
  have hp : 0 < p := upsilon_zero_pos hd2
  have hpbound : p ≤ (4 : ℝ) / 9 := upsilon_zero_le_four_ninths hd
  have hq : 0 < q := by norm_num [q]
  have hqv : 0 < q * v := mul_pos hq hv
  have hap : a / (q * v) ≤ p / q := by
    apply (div_le_iff₀ hqv).mpr
    calc
      a ≤ p * v := hscale
      _ = p / q * (q * v) := by field_simp [q]
  have hpq : p / q < 1 := by dsimp [q]; linarith
  have hab : a / (q * v) < 1 := hap.trans_lt hpq
  have haqv : a ≤ q * v := ((div_lt_one hqv).mp hab).le
  have hbound := upsilon_le_div_one_sub hd2 (div_nonneg ha hqv.le) hab
  have hden : 0 < 1 - p / q := sub_pos.mpr hpq
  have hfrac : p / (1 - a / (q * v)) ≤ p / (1 - p / q) :=
    div_le_div_of_nonneg_left hp.le hden (sub_le_sub_left hap 1)
  have hnum : q * (p / (1 - p / q)) ≤ (64 : ℝ) / 65 := by
    rw [← mul_div_assoc, div_le_iff₀ hden]
    dsimp [q]
    linarith
  calc
    theta d a c ≤ theta d a (q * v) := monotone_theta_right d a hc
    _ = q * v * upsilon d (a / (q * v)) := theta_eq_mul_upsilon hd2 hqv ha haqv
    _ ≤ q * v * (p / (1 - p / q)) :=
      mul_le_mul_of_nonneg_left (hbound.trans hfrac) hqv.le
    _ = (q * (p / (1 - p / q))) * v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum hv.le

theorem theta_strict_overlap {d : ℕ} (hd : 3 ≤ d) {a v c : ℝ}
    (ha : 0 ≤ a) (hv : 0 < v) (hscale : a ≤ upsilon d 0 * v)
    (hc : c ≤ (8 : ℝ) / 5 * v) : theta d a c < v := by
  exact (theta_overlap_bound hd ha hv hscale hc).trans_lt (by nlinarith)

end SingleTuran
