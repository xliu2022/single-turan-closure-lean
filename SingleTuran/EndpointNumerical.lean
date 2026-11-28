/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Analysis.Real.Sqrt

/-! # Numerical margins for endpoint localization

All inequalities use exact rational constants. In particular the small-eta
deduction and amplification estimate use polynomial identities, so neither
an unproved convexity assertion nor an exponential estimate is required.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set

theorem eta_lt_one_thousandth {η : ℝ} (hη1 : η < 1)
    (hbound : η < ((1 + η) / 2) ^ 10) : η < (1 / 1000 : ℝ) := by
  by_contra hη
  have hηlo : (1 / 1000 : ℝ) ≤ η := le_of_not_gt hη
  have hη0 : 0 ≤ η := by linarith
  let Q := η ^ 9 + 11 * η ^ 8 + 56 * η ^ 7 + 176 * η ^ 6 + 386 * η ^ 5 +
    638 * η ^ 4 + 848 * η ^ 3 + 968 * η ^ 2 + 1013 * η - 1
  have hpositive : 0 ≤ η ^ 9 + 11 * η ^ 8 + 56 * η ^ 7 + 176 * η ^ 6 +
      386 * η ^ 5 + 638 * η ^ 4 + 848 * η ^ 3 + 968 * η ^ 2 := by positivity
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hid : (1 + η) ^ 10 - 1024 * η = (η - 1) * Q := by dsimp [Q]; ring
  have hneg : (1 + η) ^ 10 - 1024 * η < 0 := by
    rw [hid]
    exact mul_neg_of_neg_of_pos (by linarith) hQ
  norm_num only [div_pow, show (2 : ℝ) ^ 10 = 1024 by norm_num] at hbound
  linarith

theorem eta_ratio_lt_thirty_one_tenths {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 1000 : ℝ)) :
    (1 + η) * (3 + η) * (1 + 3 * η) ^ 3 / (1 - η) ^ 5 < (31 / 10 : ℝ) := by
  have hdenpos : 0 < (1 - η) ^ 5 := pow_pos (by linarith) _
  have hnum : (1 + η) * (3 + η) * (1 + 3 * η) ^ 3 ≤
      (1001 / 1000 : ℝ) * (3001 / 1000 : ℝ) * (1003 / 1000 : ℝ) ^ 3 := by
    gcongr <;> linarith
  have hden : (999 / 1000 : ℝ) ^ 5 ≤ (1 - η) ^ 5 := by gcongr; linarith
  have hconstant : (1001 / 1000 : ℝ) * (3001 / 1000 : ℝ) * (1003 / 1000 : ℝ) ^ 3 <
      (31 / 10 : ℝ) * (999 / 1000 : ℝ) ^ 5 := by norm_num
  apply (div_lt_iff₀ hdenpos).mpr
  exact hnum.trans_lt (hconstant.trans_le
    (mul_le_mul_of_nonneg_left hden (by norm_num)))

theorem eta_coarse_remainder_coefficient_lt_nine {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 1000 : ℝ)) :
    (26 / 256 : ℝ) * (31 / 10 : ℝ) * (3 + η) ^ 3 < 9 := by
  calc
    _ ≤ (26 / 256 : ℝ) * (31 / 10 : ℝ) * (3001 / 1000 : ℝ) ^ 3 := by
      gcongr <;> linarith
    _ < 9 := by norm_num

theorem eta_mass_factor_le_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (1 - η) ^ 5 * (1 + 3 * η) * (1 + η) ≤ 1 := by
  have ht : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have hpair : (1 - η) * (1 + η) ≤ 1 := by nlinarith [sq_nonneg η]
  have htriple : (1 - η) ^ 3 * (1 + 3 * η) ≤ 1 := by
    have hid : 1 - (1 - η) ^ 3 * (1 + 3 * η) =
        η ^ 2 * (3 * (1 - η) ^ 2 + 2 * (1 - η) + 1) := by ring
    have hnonneg : 0 ≤ η ^ 2 * (3 * (1 - η) ^ 2 + 2 * (1 - η) + 1) := by positivity
    linarith
  have hpair0 : 0 ≤ (1 - η) * (1 + η) := by positivity
  have hprod := mul_le_mul htriple hpair hpair0 (by norm_num : (0 : ℝ) ≤ 1)
  have hfinal := mul_le_mul hprod (show 1 - η ≤ 1 by linarith) ht
    (by norm_num : (0 : ℝ) ≤ 1 * 1)
  convert hfinal using 1 <;> ring

theorem eta_loss_coefficient_le_half {η u : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hu : u ≤ (1 + η) / 2) :
    (1 - η) ^ 5 * (1 + 3 * η) * u ≤ (1 / 2 : ℝ) := by
  have hfactor0 : 0 ≤ (1 - η) ^ 5 * (1 + 3 * η) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hu hfactor0
  have hcap := eta_mass_factor_le_one hη0 hη1
  nlinarith

theorem eta_one_minus_pow_five_gt {η : ℝ}
    (hη : η ≤ (1 / 1000 : ℝ)) : (199 / 200 : ℝ) < (1 - η) ^ 5 := by
  calc
    _ < (999 / 1000 : ℝ) ^ 5 := by norm_num
    _ ≤ (1 - η) ^ 5 := by gcongr; linarith

theorem eta_loss_coefficient_gt {η Y u : ℝ}
    (hη : η ≤ (1 / 1000 : ℝ)) (hY : 1 ≤ Y) (hu : (1 / 11000 : ℝ) ≤ u) :
    (1 / 12000 : ℝ) < (1 - η) ^ 5 * Y * u := by
  have ht := eta_one_minus_pow_five_gt hη
  have hY0 : 0 ≤ Y := by linarith
  have hu0 : 0 ≤ u := by linarith
  calc
    _ < (199 / 200 : ℝ) * 1 * (1 / 11000 : ℝ) := by norm_num
    _ ≤ (1 - η) ^ 5 * Y * u := by gcongr

theorem eta_amplification_le {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 1000 : ℝ)) :
    (1 + η / 3) ^ 4 * (1 + η) ^ 2 * (1 + 3 * η) ^ 4 ≤ 1 + 17 * η := by
  let R : ℝ → ℝ := fun t => t ^ 9 + (46 / 3) * t ^ 8 + (295 / 3) * t ^ 7 +
    (9256 / 27) * t ^ 6 + (57490 / 81) * t ^ 5 + (73052 / 81) * t ^ 4 +
    (57490 / 81) * t ^ 3 + (9256 / 27) * t ^ 2 + (295 / 3) * t + (46 / 3)
  have hmono : R η ≤ R (1 / 1000) := by dsimp [R]; gcongr
  have hconstant : R (1 / 1000) < 17 := by norm_num [R]
  have hid : (1 + η / 3) ^ 4 * (1 + η) ^ 2 * (1 + 3 * η) ^ 4 = 1 + η * R η := by
    dsimp [R]
    ring
  have hmul := mul_le_mul_of_nonneg_left (hmono.trans hconstant.le) hη0
  rw [hid]
  linarith

theorem sqrt_ten_lt_sixteen_fifths : Real.sqrt 10 < (16 / 5 : ℝ) :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem coarse_cauchy_coefficient_lt_eight {S : ℝ}
    (hS0 : 0 ≤ S) (hS : S ≤ (3001 / 1000 : ℝ)) :
    22599 * Real.sqrt 10 * S ^ 2 / 81920 < 8 := by
  calc
    _ ≤ 22599 * (16 / 5 : ℝ) * (3001 / 1000 : ℝ) ^ 2 / 81920 := by
      gcongr
      exact sqrt_ten_lt_sixteen_fifths.le
    _ < 8 := by norm_num

theorem refined_cauchy_coefficient_lt_one_twenty_fifth {S : ℝ}
    (hS0 : 0 ≤ S) (hS : S ≤ (3001 / 1000 : ℝ)) :
    31 * Real.sqrt 10 * S ^ 2 / 25920 < (1 / 25 : ℝ) := by
  calc
    _ ≤ 31 * (16 / 5 : ℝ) * (3001 / 1000 : ℝ) ^ 2 / 25920 := by
      gcongr
      exact sqrt_ten_lt_sixteen_fifths.le
    _ < (1 / 25 : ℝ) := by norm_num

theorem large_n_cube_bound {q n : ℝ} (hq : (1000000000 : ℝ) ≤ q) (hn : 2 * q ≤ n) :
    120000 * q < n ^ 3 := by
  have hq0 : 0 < q := by linarith
  have hq2 : (15000 : ℝ) < q ^ 2 := by nlinarith
  calc
    120000 * q = (8 * q) * 15000 := by ring
    _ < (8 * q) * q ^ 2 := mul_lt_mul_of_pos_left hq2 (by positivity)
    _ = (2 * q) ^ 3 := by ring
    _ ≤ n ^ 3 := by gcongr

theorem coarse_remainder_absorbed {q n : ℝ}
    (hq : (1000000000 : ℝ) ≤ q) (hn : 2 * q ≤ n) :
    120000 * q ^ 2 / n ^ 8 ≤ q / n ^ 5 := by
  have hq0 : 0 < q := by linarith
  have hn0 : 0 < n := by linarith
  have hn3 : 120000 * q / n ^ 3 ≤ 1 := by
    apply (div_le_iff₀ (pow_pos hn0 3)).mpr
    simpa only [one_mul] using (large_n_cube_bound hq hn).le
  calc
    _ = (q / n ^ 5) * (120000 * q / n ^ 3) := by field_simp
    _ ≤ (q / n ^ 5) * 1 := mul_le_mul_of_nonneg_left hn3 (by positivity)
    _ = q / n ^ 5 := mul_one _

theorem final_remainder_absorbed {q n : ℝ}
    (hq : (1000000000 : ℝ) ≤ q) (hn : 2 * q ≤ n) :
    q / (5000 * n ^ 5) + 5 * q ^ 2 / n ^ 8 ≤ q / (4000 * n ^ 5) := by
  have hq0 : 0 < q := by linarith
  have hn0 : 0 < n := by linarith
  have hcube : 100000 * q ≤ n ^ 3 := by
    linarith [large_n_cube_bound hq hn]
  have hfrac : 100000 * q / n ^ 3 ≤ 1 := by
    apply (div_le_iff₀ (pow_pos hn0 3)).mpr
    simpa only [one_mul] using hcube
  have hsmall : 5 * q ^ 2 / n ^ 8 ≤ q / (20000 * n ^ 5) := by
    calc
      _ = (q / (20000 * n ^ 5)) * (100000 * q / n ^ 3) := by field_simp; ring
      _ ≤ (q / (20000 * n ^ 5)) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := mul_one _
  calc
    _ ≤ q / (5000 * n ^ 5) + q / (20000 * n ^ 5) := add_le_add le_rfl hsmall
    _ = q / (4000 * n ^ 5) := by ring

theorem relative_coordinate_tolerance {q n : ℝ}
    (hq : (1000000000 : ℝ) ≤ q) (hn : 2 * q ≤ n) :
    26 * Real.sqrt q / n < (1 / 2000 : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hn0 : 0 < n := by linarith
  have hroot : (26000 : ℝ) < Real.sqrt q :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hprod : 26000 * Real.sqrt q < q := by
    calc
      _ < Real.sqrt q * Real.sqrt q :=
        mul_lt_mul_of_pos_right hroot (Real.sqrt_pos.mpr hq0)
      _ = q := Real.mul_self_sqrt hq0.le
  apply (div_lt_iff₀ hn0).mpr
  linarith

theorem relative_product_tolerance {q n : ℝ}
    (hq : (1000000000 : ℝ) ≤ q) (hn : 2 * q ≤ n) :
    130 * Real.sqrt q / n < (1 / 400 : ℝ) := by
  calc
    _ = 5 * (26 * Real.sqrt q / n) := by ring
    _ < 5 * (1 / 2000 : ℝ) :=
      mul_lt_mul_of_pos_left (relative_coordinate_tolerance hq hn) (by norm_num)
    _ = (1 / 400 : ℝ) := by norm_num

theorem coordinate_error_of_deficit {q n Δ : ℝ}
    (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ) (hbound : Δ ≤ 65 * q / n ^ 5) :
    n * Real.sqrt (10 * n * Δ) ≤ 26 * Real.sqrt q / n := by
  have hrad : 0 ≤ 10 * n * Δ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 10 * n ^ 3)
  have hscaled : 10 * n ^ 3 * Δ ≤ 650 * q / n ^ 2 := by
    convert hmul using 1
    field_simp
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hrad, Real.sq_sqrt hq]
  calc
    n ^ 2 * (10 * n * Δ) = 10 * n ^ 3 * Δ := by ring
    _ ≤ 650 * q / n ^ 2 := hscaled
    _ ≤ 26 ^ 2 * q / n ^ 2 := by gcongr; norm_num

theorem amplified_leading_term_error {q n η Ψ : ℝ}
    (hq : 0 ≤ q) (hn : 0 < n) (hη0 : 0 ≤ η) (hη : η ≤ (1 / 1000 : ℝ))
    (hηbound : η ≤ 288 * q / n ^ 4) (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ q) :
    Ψ / (4 ^ 5 * n ^ 4) *
      ((1 + η / 3) ^ 4 * (1 + η) ^ 2 * (1 + 3 * η) ^ 4) ≤
        Ψ / (4 ^ 5 * n ^ 4) + 5 * q ^ 2 / n ^ 8 := by
  have hamp := eta_amplification_le hη0 hη
  have hcoef0 : 0 ≤ Ψ / (4 ^ 5 * n ^ 4) := by positivity
  have hsmall : 17 * η * Ψ / (4 ^ 5 * n ^ 4) ≤ 5 * q ^ 2 / n ^ 8 := by
    calc
      _ ≤ 17 * (288 * q / n ^ 4) * q / (4 ^ 5 * n ^ 4) := by gcongr
      _ = (153 / 32 : ℝ) * q ^ 2 / n ^ 8 := by field_simp; ring
      _ ≤ 5 * q ^ 2 / n ^ 8 := by gcongr; norm_num
  calc
    _ ≤ Ψ / (4 ^ 5 * n ^ 4) * (1 + 17 * η) := mul_le_mul_of_nonneg_left hamp hcoef0
    _ = Ψ / (4 ^ 5 * n ^ 4) + 17 * η * Ψ / (4 ^ 5 * n ^ 4) := by ring
    _ ≤ _ := add_le_add le_rfl hsmall

end SingleTuran.Endpoint
