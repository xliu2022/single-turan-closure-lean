/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.ZeroTwo
public import SingleTuran.PoissonThreshold
public import SingleSpectrum.Turan.AsymptoticNormalization

/-! # An eventual finite zero-or-two threshold below one third

For the main theorem it is enough to bound the finite thresholds eventually
by one fixed number below `1/3`. Truncating the binomial theorem at degree
five and using the exact polynomial estimate from `PoissonThreshold` does
this directly. No interchange of a maximum and a limit is needed here.
-/

@[expose] public section

namespace SingleTuran

open Filter Finset SingleSpectrum.RGraph
open scoped BigOperators Topology

private theorem eventually_small_choose_lower :
    ∀ᶠ r : ℕ in atTop, 5 ≤ r ∧
      ∀ j ∈ Icc 1 5,
        (999 / 1000 : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) ≤ (r.choose j : ℝ) := by
  have hlim (j : ℕ) : ∀ᶠ r : ℕ in atTop,
      (999 / 1000 : ℝ) < (j.factorial : ℝ) * (r.choose j : ℝ) / (r : ℝ) ^ j :=
    (tendsto_factorial_choose_div_pow j).eventually (Ioi_mem_nhds (by norm_num))
  have hall := (eventually_all_finset (Icc 1 5)).mpr (fun j _ => hlim j)
  filter_upwards [eventually_ge_atTop 5, hall] with r hr hcoef
  refine ⟨hr, ?_⟩
  intro j hj
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hjpos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  apply (div_le_iff₀ hjpos).mpr
  have hc := (lt_div_iff₀ (pow_pos hrpos j)).mp (hcoef j hj)
  nlinarith

theorem binomial_tail_quadratic_lower {r : ℕ} (hr : 5 ≤ r)
    (hcoef : ∀ j ∈ Icc 1 5,
      (999 / 1000 : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) ≤ (r.choose j : ℝ))
    {y : ℝ} (hy : 0 ≤ y) :
    (150849 / 100000 : ℝ) * ((r : ℝ) * y) ^ 2 ≤ (1 + y) ^ r - 1 := by
  have hsubset : insert 0 (Icc 1 5) ⊆ range (r + 1) := by
    intro j hj
    simp only [mem_insert, mem_Icc, mem_range] at hj ⊢
    omega
  have htrunc : 1 + (∑ j ∈ Icc 1 5, (r.choose j : ℝ) * y ^ j) ≤ (1 + y) ^ r := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => (r.choose j : ℝ) * y ^ j)
      hsubset (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _))
    have hzero : 0 ∉ Icc (1 : ℕ) 5 := by simp
    rw [sum_insert hzero] at hh
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hh
    have hfull : (∑ j ∈ range (r + 1), (r.choose j : ℝ) * y ^ j) = (1 + y) ^ r := by
      rw [add_comm 1 y, add_pow]
      apply sum_congr rfl
      intro j _
      simp only [one_pow, mul_one]
      ring
    rwa [hfull] at hh
  have hcoefs :
      (∑ j ∈ Icc 1 5, (999 / 1000 : ℝ) * ((r : ℝ) * y) ^ j / (j.factorial : ℝ)) ≤
        ∑ j ∈ Icc 1 5, (r.choose j : ℝ) * y ^ j := by
    apply sum_le_sum
    intro j hj
    have hh := mul_le_mul_of_nonneg_right (hcoef j hj) (pow_nonneg hy j)
    simpa only [mul_pow, div_mul_eq_mul_div, mul_assoc] using hh
  have htail :
      (∑ j ∈ Icc 1 5, (999 / 1000 : ℝ) * ((r : ℝ) * y) ^ j / (j.factorial : ℝ)) =
        (999 / 1000 : ℝ) * fifthExponentialTail ((r : ℝ) * y) := by
    have hset : Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
    norm_num [hset, fifthExponentialTail, Nat.factorial]
    ring
  rw [htail] at hcoefs
  have hpoly := fifthExponentialTail_quadratic_lower
    (mul_nonneg (Nat.cast_nonneg r) hy)
  nlinarith

theorem zeroTwoThreshold_of_small_choose_lower {r : ℕ} (hr : 5 ≤ r)
    (hcoef : ∀ j ∈ Icc 1 5,
      (999 / 1000 : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) ≤ (r.choose j : ℝ)) :
    IsZeroTwoThreshold r (50000 / 150849 : ℝ) := by
  have hc : 2 * (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have hh := Nat.descFactorial_le_pow r 2
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
    norm_num at hh
    exact_mod_cast hh
  have hratio (y : ℝ) (hy : 0 ≤ y) :
      (r.choose 2 : ℝ) * y ^ 2 ≤
        (50000 / 150849 : ℝ) * ((1 + y) ^ r - 1) := by
    have hlower := binomial_tail_quadratic_lower hr hcoef hy
    have hnum := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
    nlinarith
  intro x hx
  by_cases hxzero : x = 0
  · subst x
    have hrne : r ≠ 0 := by omega
    have hsubne : r - 2 ≠ 0 := by omega
    norm_num [zero_pow hrne, zero_pow hsubne]
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxzero)
    let y := (1 - x) / x
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.2) hxpos.le
    have hbase : (1 + y) * x = 1 := by
      dsimp [y]
      field_simp [hxzero]
      ring
    have hden : ((1 + y) ^ r - 1) * x ^ r = 1 - x ^ r := by
      rw [sub_mul, one_mul, ← mul_pow, hbase, one_pow]
    have hnum : ((r.choose 2 : ℝ) * y ^ 2) * x ^ r =
        (r.choose 2 : ℝ) * (1 - x) ^ 2 * x ^ (r - 2) := by
      have hpow : x ^ r = x ^ (r - 2) * x ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
      rw [hpow]
      dsimp [y]
      field_simp [hxzero]
    calc
      (r.choose 2 : ℝ) * (1 - x) ^ 2 * x ^ (r - 2) =
          ((r.choose 2 : ℝ) * y ^ 2) * x ^ r := hnum.symm
      _ ≤ ((50000 / 150849 : ℝ) * ((1 + y) ^ r - 1)) * x ^ r :=
        mul_le_mul_of_nonneg_right (hratio y hy) (pow_nonneg hx.1 r)
      _ = (50000 / 150849 : ℝ) * (1 - x ^ r) := by rw [mul_assoc, hden]

/-- A fixed rational number below one third works for every sufficiently
large uniformity. This is the finite threshold input needed by the main proof. -/
theorem eventually_zeroTwoThreshold :
    ∀ᶠ r : ℕ in atTop, IsZeroTwoThreshold r (50000 / 150849 : ℝ) := by
  filter_upwards [eventually_small_choose_lower] with r hr
  exact zeroTwoThreshold_of_small_choose_lower hr.1 hr.2

theorem exists_uniform_zeroTwoThreshold_below_third :
    ∃ z : ℝ, (1 / 4 : ℝ) < z ∧ z < (1 / 3 : ℝ) ∧
      ∃ R : ℕ, ∀ r, R ≤ r → IsZeroTwoThreshold r z := by
  refine ⟨50000 / 150849, by norm_num, by norm_num, ?_⟩
  exact eventually_atTop.mp eventually_zeroTwoThreshold

end SingleTuran
