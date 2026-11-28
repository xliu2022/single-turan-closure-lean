/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Basic.Real.Basic

/-! # Polynomial estimates for the four-class endpoint construction

The estimates below are the elementary scalar ingredients of Claim 2.3
in the supplied Li--Liu--Mubayi manuscript. All constants are exact.
-/

@[expose] public section

namespace SingleTuran.Endpoint

theorem cubic_cap {S x : ℝ} (hx : 0 ≤ x) (hxS : x ≤ S) :
    x * (S - x) ^ 2 / 4 ≤ S ^ 3 / 27 := by
  have hfactor : 0 ≤ 4 * S - 3 * x := by linarith
  nlinarith [mul_nonneg (sq_nonneg (S - 3 * x)) hfactor]

theorem quartic_deficit {x : ℝ} (hx : x ≤ 4) :
    (x - 1) ^ 2 ≤ 9 * (1 - x * (4 - x) ^ 3 / 27) := by
  have hfactor : 0 ≤ (4 - x) * (6 - x) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) hfactor]

theorem mixed_cap {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsum : A + B + C + D = 4) :
    A * D * (B + C) ^ 2 / 4 ≤ A * (4 - A) ^ 3 / 27 := by
  have hcap := cubic_cap hD (show D ≤ 4 - A by linarith)
  have hmul := mul_le_mul_of_nonneg_left hcap hA
  have heq : B + C = 4 - A - D := by linarith
  rw [heq]
  nlinarith [hmul]

theorem mixed_le_one {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsum : A + B + C + D = 4) : A * D * (B + C) ^ 2 / 4 ≤ 1 := by
  have hcap := mixed_cap hA hB hC hD hsum
  have hdef := quartic_deficit (show A ≤ 4 by linarith)
  nlinarith [sq_nonneg (A - 1)]

theorem mixed_deviation_le {A B C D G : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsum : A + B + C + D = 4) (hG : G ≤ A * D * (B + C) ^ 2 / 4) :
    (A - 1) ^ 2 ≤ 9 * (1 - G) := by
  have hcap := mixed_cap hA hB hC hD hsum
  have hdef := quartic_deficit (show A ≤ 4 by linarith)
  linarith

theorem four_product_le_one {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsum : A + B + C + D = 4) : A * B * C * D ≤ 1 := by
  have hAB : A * B ≤ (A + B) ^ 2 / 4 := by nlinarith [sq_nonneg (A - B)]
  have hCD : C * D ≤ (C + D) ^ 2 / 4 := by nlinarith [sq_nonneg (C - D)]
  have hcap : (A + B) * (C + D) ≤ 4 := by nlinarith [sq_nonneg (A + B - C - D)]
  have hprod := mul_le_mul hAB hCD (mul_nonneg hC hD)
    (by positivity : 0 ≤ (A + B) ^ 2 / 4)
  have hpos : 0 ≤ (A + B) * (C + D) := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (4 - (A + B) * (C + D)),
    mul_nonneg hpos (sub_nonneg.mpr hcap)]

theorem paired_product_sum_le_four {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsum : A + B + C + D = 4) : A * B + C * D ≤ 4 := by
  have hcross : 0 ≤ (A + B) * (C + D) := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (A - B), sq_nonneg (C - D)]

theorem paired_product_sum_deviation {A B C D : ℝ}
    (hsum : A + B + C + D = 4) :
    A * B + C * D ≤ 2 + ((A - 1)^2 + (B - 1)^2 + (C - 1)^2 + (D - 1)^2) / 2 := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (C - D)]

private theorem cauchy_four (x y z w a b c d : ℝ) :
    (x*a + y*b + z*c + w*d)^2 ≤ (x^2+y^2+z^2+w^2)*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (x*b-y*a), sq_nonneg (x*c-z*a), sq_nonneg (x*d-w*a),
    sq_nonneg (y*c-z*b), sq_nonneg (y*d-w*b), sq_nonneg (z*d-w*c)]

theorem paired_product_difference_deviation {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsum : A + B + C + D = 4) :
    (A * B - C * D)^2 ≤
      16 * ((A - 1)^2 + (B - 1)^2 + (C - 1)^2 + (D - 1)^2) := by
  have hA4 : A ≤ 4 := by linarith
  have hB4 : B ≤ 4 := by linarith
  have hC4 : C ≤ 4 := by linarith
  have hD4 : D ≤ 4 := by linarith
  have hnorm : (B+1)^2+(A+1)^2+(-(D+1))^2+(-(C+1))^2 ≤ 28 := by
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hA4),
      mul_nonneg hB (sub_nonneg.mpr hB4), mul_nonneg hC (sub_nonneg.mpr hC4),
      mul_nonneg hD (sub_nonneg.mpr hD4)]
  have hδ : 0 ≤ (A-1)^2+(B-1)^2+(C-1)^2+(D-1)^2 := by positivity
  have hcs := cauchy_four (A-1) (B-1) (C-1) (D-1) (B+1) (A+1) (-(D+1)) (-(C+1))
  have hid : (A-1)*(B+1)+(B-1)*(A+1)+(C-1)*(-(D+1))+(D-1)*(-(C+1)) =
      2 * (A*B-C*D) := by ring
  rw [hid] at hcs
  have hmul := mul_le_mul_of_nonneg_left hnorm hδ
  nlinarith

end SingleTuran.Endpoint
