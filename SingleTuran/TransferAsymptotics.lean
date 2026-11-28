/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.AlphaAnalysis
public import SingleTuran.BinomialPoisson
public import SingleTuran.PoissonThreshold

/-! # The strict overlap for the final same-uniformity transfer

The zero-input transfer value is a binomial probability with mean one.
Its Poisson limit and the elementary rational majorant from `ThetaBounds`
give the final overlap with the fixed endpoint `37/100`.
-/

@[expose] public section

namespace SingleTuran

open Filter
open scoped Topology

theorem upsilon_zero_eq_binomialWeight_one {r : ℕ} (hr : 0 < r) :
    upsilon r 0 = binomialWeight r 1 (1 / (r : ℝ)) := by
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  simp [upsilon, binomialWeight, sub_div, hrne]

theorem tendsto_upsilon_zero :
    Tendsto (fun r : ℕ => upsilon r 0) atTop (𝓝 (Real.exp (-1))) := by
  have h := tendsto_binomialWeight_scaled 1 (tendsto_const_nhds (x := (1 : ℝ)))
  have heq : (fun r : ℕ => binomialWeight r 1 (1 / (r : ℝ))) =ᶠ[atTop]
      (fun r => upsilon r 0) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact (upsilon_zero_eq_binomialWeight_one (by omega)).symm
  simpa only [poissonWeight, pow_one, one_mul, mul_one, Nat.factorial_one,
    Nat.cast_one, div_one] using h.congr' heq

theorem eventually_upsilon_alpha_lt_thirty_seven_hundredths :
    ∀ᶠ r : ℕ in atTop, upsilon r (alpha r) < (37 : ℝ) / 100 := by
  have hlim : Tendsto (fun r : ℕ => upsilon r 0 / (1 - alpha r)) atTop
      (𝓝 (Real.exp (-1))) := by
    have h := tendsto_upsilon_zero.div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_alpha_zero) (by norm_num)
    convert h using 1 <;> simp
  have hbound := hlim.eventually (Iio_mem_nhds exp_neg_one_lt_thirty_seven_hundredths)
  filter_upwards [eventually_ge_atTop 2, eventually_alpha_lt (by norm_num : (0 : ℝ) < 1),
    hbound] with r hr ha hb
  exact (upsilon_le_div_one_sub hr (alpha_nonneg r) ha).trans_lt hb

end SingleTuran
