/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Analysis.Real.Sqrt

/-! # Product tolerances and square-root error estimates

These are the exact scalar margins following the source's squared-deviation
and product-difference bounds. The fourfold product Lipschitz estimate and
its weighted aggregation are in `EndpointProductDeviation`.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set

theorem fourth_power_deviation_le_five_mul {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ (1 / 2000 : ℝ)) :
    (1 + ε) ^ 4 - 1 ≤ 5 * ε ∧ 1 - (1 - ε) ^ 4 ≤ 5 * ε := by
  have hpoly : 4 + 6 * ε + 4 * ε ^ 2 + ε ^ 3 ≤
      4 + 6 * (1 / 2000 : ℝ) + 4 * (1 / 2000 : ℝ) ^ 2 + (1 / 2000 : ℝ) ^ 3 := by gcongr
  have hconst : 4 + 6 * (1 / 2000 : ℝ) + 4 * (1 / 2000 : ℝ) ^ 2 +
      (1 / 2000 : ℝ) ^ 3 ≤ 5 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left (hpoly.trans hconst) hε0
  have hupper : (1 + ε) ^ 4 - 1 ≤ 5 * ε := by nlinarith
  refine ⟨hupper, ?_⟩
  nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]

theorem four_product_near_one {a b c d ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ (1 / 2000 : ℝ))
    (ha : a ∈ Icc (1 - ε) (1 + ε)) (hb : b ∈ Icc (1 - ε) (1 + ε))
    (hc : c ∈ Icc (1 - ε) (1 + ε)) (hd : d ∈ Icc (1 - ε) (1 + ε)) :
    |a * b * c * d - 1| ≤ 5 * ε := by
  rcases ha with ⟨haL, haR⟩
  rcases hb with ⟨hbL, hbR⟩
  rcases hc with ⟨hcL, hcR⟩
  rcases hd with ⟨hdL, hdR⟩
  have ht0 : 0 ≤ 1 - ε := by linarith
  have ha0 : 0 ≤ a := ht0.trans haL
  have hb0 : 0 ≤ b := ht0.trans hbL
  have hc0 : 0 ≤ c := ht0.trans hcL
  have hd0 : 0 ≤ d := ht0.trans hdL
  have hlo : (1 - ε) ^ 4 ≤ a * b * c * d := by
    calc
      _ = (1 - ε) * (1 - ε) * (1 - ε) * (1 - ε) := by ring
      _ ≤ _ := by gcongr
  have hhi : a * b * c * d ≤ (1 + ε) ^ 4 := by
    calc
      _ ≤ (1 + ε) * (1 + ε) * (1 + ε) * (1 + ε) := by gcongr
      _ = _ := by ring
  have hpow := fourth_power_deviation_le_five_mul hε0 hε
  rw [abs_le]
  constructor <;> linarith [hpow.1, hpow.2]

/-- Completing the square in `sqrt Delta`. -/
theorem sqrt_deficit_upper_bound {Δ : ℝ} (hΔ : 0 ≤ Δ) (c : ℝ) :
    -Δ + c * Real.sqrt Δ ≤ c ^ 2 / 4 := by
  nlinarith [sq_nonneg (2 * Real.sqrt Δ - c), Real.sq_sqrt hΔ]

/-- The coarse feedback estimate used before the refined coordinate bounds. -/
theorem sqrt_feedback_bound {Δ c E : ℝ} (hΔ : 0 ≤ Δ)
    (h : Δ ≤ c * Real.sqrt Δ + E) : Δ ≤ c ^ 2 + 2 * E := by
  nlinarith [sq_nonneg (Real.sqrt Δ - c), Real.sq_sqrt hΔ]

end SingleTuran.Endpoint
