/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.BinomialPoisson

/-! # Exact optimization of a single binomial term

The maximizing parameter is the count divided by the uniformity. This
scalar fact is the mass-split optimization needed for joins of hypergraphs.
-/

@[expose] public section

namespace SingleTuran

open Set
open scoped BigOperators

private theorem cast_mul_pow_pred_mul' (n : ℕ) (x : ℝ) :
    (n : ℝ) * x ^ (n - 1) * x = (n : ℝ) * x ^ n := by
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ, mul_assoc]

theorem monotoneOn_binomialWeight_below_mean {r j : ℕ} (hr : 0 < r)
    (hjr : j ≤ r) :
    MonotoneOn (binomialWeight r j) (Icc 0 ((j : ℝ) / (r : ℝ))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hjr' : (j : ℝ) ≤ r := by exact_mod_cast hjr
  have hpeak : (j : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr0).mpr hjr'
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (by unfold binomialWeight; fun_prop)
    (fun p _ => (hasDerivAt_binomialWeight r j p).differentiableAt.differentiableWithinAt) ?_
  intro p hp
  rw [interior_Icc] at hp
  have hp0 : 0 < p := hp.1
  have hq0 : 0 < 1 - p := sub_pos.mpr (hp.2.trans_le hpeak)
  have hmean : (r : ℝ) * p ≤ (j : ℝ) := by
    have h := (le_div_iff₀ hr0).mp hp.2.le
    simpa only [mul_comm] using h
  have hbracket : 0 ≤ (j : ℝ) - (r : ℝ) * p := sub_nonneg.mpr hmean
  rw [(hasDerivAt_binomialWeight r j p).deriv]
  apply nonneg_of_mul_nonneg_left (b := p * (1 - p)) _ (mul_pos hp0 hq0)
  have hid : ((r.choose j : ℝ) * ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (r - j) -
        ((r - j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (r - j - 1))) * (p * (1 - p)) =
      (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j) * ((j : ℝ) - (r : ℝ) * p) := by
    calc
      _ = (r.choose j : ℝ) *
        (((j : ℝ) * p ^ (j - 1) * p) * (1 - p) ^ (r - j) * (1 - p) -
         p ^ j * (((r - j : ℕ) : ℝ) * (1 - p) ^ (r - j - 1) * (1 - p)) * p) := by ring
      _ = _ := by
        rw [cast_mul_pow_pred_mul', cast_mul_pow_pred_mul', Nat.cast_sub hjr]
        ring
  rw [hid]
  exact mul_nonneg (by positivity) hbracket

/-- For an interior count, the binomial term has its global maximum at
the parameter where its mean equals that count. -/
theorem binomialWeight_le_at_mean {r j : ℕ} (hjr : j < r)
    {p : ℝ} (hp : p ∈ Icc 0 1) :
    binomialWeight r j p ≤ binomialWeight r j ((j : ℝ) / (r : ℝ)) := by
  have hr : 0 < r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hjr' : (j : ℝ) ≤ r := by exact_mod_cast hjr.le
  have hpeak : (j : ℝ) / (r : ℝ) ∈ Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hr0.le, (div_le_one hr0).mpr hjr'⟩
  rcases le_total p ((j : ℝ) / (r : ℝ)) with hle | hge
  · exact monotoneOn_binomialWeight_below_mean hr hjr.le
      ⟨hp.1, hle⟩ ⟨hpeak.1, le_rfl⟩ hle
  · exact antitoneOn_binomialWeight_above_mean (le_refl j) (by omega)
      ⟨le_rfl, hpeak.2⟩ ⟨hge, hp.2⟩ hge

end SingleTuran
