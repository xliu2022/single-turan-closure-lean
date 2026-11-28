/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointLocalizationScalars
public import SingleTuran.EndpointProductEstimates

/-! # Scalar coefficients for the endpoint asymptotic estimate

We write the error scale as `sqrt (q / n^5)`. This is the nonnegative
quantity written as `sqrt q * n^(-5/2)` in the source.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

theorem localization_uv_gt {η S Y u v n Ψ added : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (hu : 0 < u) (hv : 0 < v)
    (hn : 0 < n) (hΨ : 0 < Ψ)
    (hlower : Ψ/(4^5*n^4) ≤ added)
    (hupper : added ≤ u*v*(Y/4)^4*(9*S/(4*n))^4*Ψ) :
    (1/10000 : ℝ) < u*v := by
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have hY0 : 0 ≤ Y := by rw [hY]; linarith
  have hSup : S ≤ (3001/1000 : ℝ) := by rw [hS]; linarith
  have hYup : Y ≤ (1003/1000 : ℝ) := by rw [hY]; linarith
  have hscale : 0 < Ψ/n^4 := div_pos hΨ (pow_pos hn _)
  have hscaled : (1/(4^5) : ℝ)*(Ψ/n^4) ≤
      (u*v*(Y/4)^4*(9*S/4)^4)*(Ψ/n^4) := by
    convert hlower.trans hupper using 1 <;> ring
  have hcancel : (1/(4^5) : ℝ) ≤ u*v*(Y/4)^4*(9*S/4)^4 :=
    (mul_le_mul_iff_left₀ hscale).mp hscaled
  by_contra h
  have huv : u*v ≤ (1/10000 : ℝ) := le_of_not_gt h
  have hcap : u*v*(Y/4)^4*(9*S/4)^4 ≤
      (1/10000 : ℝ)*((1003/1000 : ℝ)/4)^4*(9*(3001/1000 : ℝ)/4)^4 := by
    gcongr
  have hconst : (1/10000 : ℝ)*((1003/1000 : ℝ)/4)^4*(9*(3001/1000 : ℝ)/4)^4 <
      (1/(4^5) : ℝ) := by norm_num
  exact (not_lt_of_ge hcancel) (hcap.trans_lt hconst)

theorem localization_min_gt {η u v : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hu : 0 < u) (hv : 0 < v) (huv : u+v=1+η)
    (hprod : (1/10000 : ℝ) < u*v) : (1/11000 : ℝ) < min u v := by
  have hmin0 : 0 ≤ min u v := le_min hu.le hv.le
  have hmul : u*v ≤ min u v*(u+v) := by
    rcases le_total u v with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg u]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg v]
  rw [huv] at hmul
  by_contra h
  have hm : min u v ≤ (1/11000 : ℝ) := le_of_not_gt h
  have hcap : min u v*(1+η) ≤ (1/11000 : ℝ)*(1001/1000 : ℝ) := by gcongr <;> linarith
  have hconst : (1/11000 : ℝ)*(1001/1000 : ℝ) < (1/10000 : ℝ) := by norm_num
  exact (not_lt_of_ge (hmul.trans hcap)) (hconst.trans hprod)

theorem localizationLoss_gt_from_added {η S Y u v n Ψ added : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) (hΨ : 0 < Ψ)
    (hlower : Ψ/(4^5*n^4) ≤ added)
    (hupper : added ≤ u*v*(Y/4)^4*(9*S/(4*n))^4*Ψ) :
    (1/12000 : ℝ) < localizationLoss η Y u v := by
  have hprod := localization_uv_gt hη0 hη hS hY hu hv hn hΨ hlower hupper
  have hmin := localization_min_gt hη0 hη hu hv huv hprod
  exact eta_loss_coefficient_gt hη (by rw [hY]; linarith) hmin.le

theorem cauchy_radical_identity {q n Δ : ℝ}
    (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ) :
    Real.sqrt (4*q)*Real.sqrt (10*n*Δ) =
      2*Real.sqrt 10*n^3*Real.sqrt (q/n^5)*Real.sqrt Δ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 4*q by positivity),
    Real.sq_sqrt (show 0 ≤ 10*n*Δ by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num),
    Real.sq_sqrt (show 0 ≤ q/n^5 by positivity), Real.sq_sqrt hΔ]
  field_simp
  <;> ring

theorem localization_leading_term_le {η S Y u v n Ψ : ℝ}
    (hη0 : 0 ≤ η) (hS : S=3+η) (hY : Y=1+3*η)
    (huv : u+v=1+η) (hn : 0 < n) (hΨ : 0 ≤ Ψ) :
    u*v*(Y/4)^4*(S/(3*n))^4*Ψ ≤
      Ψ/(4^5*n^4)*((1+η/3)^4*(1+η)^2*(1+3*η)^4) := by
  have hprod : u*v ≤ (1+η)^2/4 := by nlinarith [sq_nonneg (u-v)]
  calc
    _ ≤ ((1+η)^2/4)*(Y/4)^4*(S/(3*n))^4*Ψ := by gcongr
    _ = _ := by rw [hS, hY]; field_simp <;> ring

theorem localization_coarse_cauchy_le {η S Y u v q n Δ : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ) :
    u*v*(Y/4)^4*(9*S/(4*n))^3*Real.sqrt (4*q)*Real.sqrt (10*n*Δ) ≤
      localizationLoss η Y u v*(8*Real.sqrt (q/n^5)*Real.sqrt Δ) := by
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have hSup : S ≤ (3001/1000 : ℝ) := by rw [hS]; linarith
  have hc : 0 ≤ localizationLoss η Y u v :=
    (localizationLoss_pos hη (by rw [hY]; linarith) hu hv).le
  have hcoef := localization_scaled_coefficient_le hη0 hη hS hY huv hu hv
  have hnum := (coarse_cauchy_coefficient_lt_eight hS0 hSup).le
  calc
    _ = (u*v*(Y/4)^4*S)*(729*Real.sqrt 10*S^2/32)*
        Real.sqrt (q/n^5)*Real.sqrt Δ := by
      calc
        _ = u*v*(Y/4)^4*(9*S/(4*n))^3*
            (Real.sqrt (4*q)*Real.sqrt (10*n*Δ)) := by ring
        _ = _ := by rw [cauchy_radical_identity hq hn hΔ]; field_simp; ring
    _ ≤ ((31/2560 : ℝ)*localizationLoss η Y u v)*(729*Real.sqrt 10*S^2/32)*
        Real.sqrt (q/n^5)*Real.sqrt Δ := by gcongr
    _ = localizationLoss η Y u v*(22599*Real.sqrt 10*S^2/81920)*
        Real.sqrt (q/n^5)*Real.sqrt Δ := by ring
    _ ≤ localizationLoss η Y u v*8*Real.sqrt (q/n^5)*Real.sqrt Δ := by gcongr
    _ = _ := by ring

theorem localization_refined_cauchy_le {η S Y u v q n Δ : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ) :
    u*v*(Y/4)^4*((11/10 : ℝ)*S/(3*n))^3*Real.sqrt (4*q)*Real.sqrt (10*n*Δ) ≤
      localizationLoss η Y u v*((1/25 : ℝ)*Real.sqrt (q/n^5)*Real.sqrt Δ) := by
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have hSup : S ≤ (3001/1000 : ℝ) := by rw [hS]; linarith
  have hc : 0 ≤ localizationLoss η Y u v :=
    (localizationLoss_pos hη (by rw [hY]; linarith) hu hv).le
  have hcoef := localization_scaled_coefficient_le hη0 hη hS hY huv hu hv
  have hnum := (refined_cauchy_coefficient_lt_one_twenty_fifth hS0 hSup).le
  have hcube : ((11/10 : ℝ)*S/(3*n))^3 ≤ (4/3 : ℝ)*(S/(3*n))^3 := by
    have h := mul_le_mul_of_nonneg_right (show (11/10 : ℝ)^3 ≤ 4/3 by norm_num)
      (show 0 ≤ (S/(3*n))^3 by positivity)
    convert h using 1 <;> ring
  calc
    _ ≤ u*v*(Y/4)^4*((4/3 : ℝ)*(S/(3*n))^3)*
        Real.sqrt (4*q)*Real.sqrt (10*n*Δ) := by gcongr
    _ = (u*v*(Y/4)^4*S)*(8*Real.sqrt 10*S^2/81)*
        Real.sqrt (q/n^5)*Real.sqrt Δ := by
      calc
        _ = u*v*(Y/4)^4*((4/3 : ℝ)*(S/(3*n))^3)*
            (Real.sqrt (4*q)*Real.sqrt (10*n*Δ)) := by ring
        _ = _ := by rw [cauchy_radical_identity hq hn hΔ]; field_simp; ring
    _ ≤ ((31/2560 : ℝ)*localizationLoss η Y u v)*(8*Real.sqrt 10*S^2/81)*
        Real.sqrt (q/n^5)*Real.sqrt Δ := by gcongr
    _ = localizationLoss η Y u v*(31*Real.sqrt 10*S^2/25920)*
        Real.sqrt (q/n^5)*Real.sqrt Δ := by ring
    _ ≤ localizationLoss η Y u v*(1/25 : ℝ)*Real.sqrt (q/n^5)*Real.sqrt Δ := by gcongr
    _ = _ := by ring

end SingleTuran.Endpoint
