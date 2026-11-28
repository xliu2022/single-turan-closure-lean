/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.InitialGap
public import SingleTuran.ThetaBounds

/-! # Decay and ratios of the single-edge threshold -/

@[expose] public section

namespace SingleTuran

open Filter
open scoped Topology

theorem alpha_nonneg (r : ℕ) : 0 ≤ alpha r := by
  unfold alpha
  positivity

theorem alpha_succ {r : ℕ} (hr : 0 < r) :
    alpha (r + 1) = alpha r * upsilon (r + 1) 0 := by
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hsne : ((r : ℝ) + 1) ≠ 0 := by positivity
  unfold alpha upsilon
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, add_sub_cancel_right, sub_zero, div_pow, pow_succ]
  field_simp

theorem alpha_geometric_bound (n : ℕ) :
    alpha (n + 2) ≤ (1 / 2 : ℝ) * (4 / 9 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [alpha, Nat.factorial]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega,
      alpha_succ (by omega : 0 < n + 2)]
    calc
      alpha (n + 2) * upsilon (n + 2 + 1) 0 ≤ alpha (n + 2) * (4 / 9 : ℝ) :=
        mul_le_mul_of_nonneg_left (upsilon_zero_le_four_ninths (by omega)) (alpha_nonneg _)
      _ ≤ ((1 / 2 : ℝ) * (4 / 9 : ℝ) ^ n) * (4 / 9 : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (1 / 2 : ℝ) * (4 / 9 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

theorem tendsto_alpha_zero : Tendsto alpha atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (4 / 9 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num : (4 / 9 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
  have ha : Tendsto (fun n : ℕ => alpha (n + 2)) atTop (𝓝 0) :=
    squeeze_zero (fun n => alpha_nonneg _) alpha_geometric_bound hp
  exact (tendsto_add_atTop_iff_nat 2).mp ha

theorem eventually_alpha_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, alpha r < ε :=
  tendsto_alpha_zero.eventually (gt_mem_nhds hε)

end SingleTuran
