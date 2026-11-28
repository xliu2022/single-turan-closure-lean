/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointAsymptoticScalars

/-! # Feedback and the final endpoint error term

These results consume the direct polynomial upper estimate obtained from
the actual graph. The final bound uses no unspecified error constants.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

theorem localization_value_upper_from_cauchy
    {η S Y u v q n Δ Ψ F U k : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hq : 0 ≤ q) (hn : 0 < n) (hηbound : η ≤ 288*q/n^4)
    (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ q)
    (herror : u*v*(Y/4)^4*U^3*Real.sqrt (4*q)*Real.sqrt (10*n*Δ) ≤
      localizationLoss η Y u v*(k*Real.sqrt (q/n^5)*Real.sqrt Δ))
    (hvalue : F ≤ 1-localizationLoss η Y u v*Δ +
      u*v*(Y/4)^4*((S/(3*n))^4*Ψ + U^3*Real.sqrt (4*q)*Real.sqrt (10*n*Δ))) :
    F ≤ 1+Ψ/(4^5*n^4)+5*q^2/n^8+
      localizationLoss η Y u v*(-Δ+k*Real.sqrt (q/n^5)*Real.sqrt Δ) := by
  have hlead := (localization_leading_term_le hη0 hS hY huv hn hΨ0).trans
    (amplified_leading_term_error hq hn hη0 hη hηbound hΨ0 hΨ)
  calc
    F ≤ 1-localizationLoss η Y u v*Δ+
        (u*v*(Y/4)^4*(S/(3*n))^4*Ψ+
          u*v*(Y/4)^4*U^3*Real.sqrt (4*q)*Real.sqrt (10*n*Δ)) := by
      convert hvalue using 1 <;> ring
    _ ≤ 1-localizationLoss η Y u v*Δ+
        ((Ψ/(4^5*n^4)+5*q^2/n^8)+
          localizationLoss η Y u v*(k*Real.sqrt (q/n^5)*Real.sqrt Δ)) :=
      add_le_add le_rfl (add_le_add hlead herror)
    _ = _ := by ring

theorem localization_coarse_value_upper {η S Y u v q n Δ Ψ F : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ)
    (hηbound : η ≤ 288*q/n^4) (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ q)
    (hvalue : F ≤ 1-localizationLoss η Y u v*Δ +
      u*v*(Y/4)^4*((S/(3*n))^4*Ψ +
        (9*S/(4*n))^3*Real.sqrt (4*q)*Real.sqrt (10*n*Δ))) :
    F ≤ 1+Ψ/(4^5*n^4)+5*q^2/n^8+
      localizationLoss η Y u v*(-Δ+8*Real.sqrt (q/n^5)*Real.sqrt Δ) :=
  localization_value_upper_from_cauchy hη0 hη hS hY huv hq hn hηbound hΨ0 hΨ
    (localization_coarse_cauchy_le hη0 hη hS hY huv hu hv hq hn hΔ) hvalue

theorem localization_refined_value_upper {η S Y u v q n Δ Ψ F : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ)
    (hηbound : η ≤ 288*q/n^4) (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ q)
    (hvalue : F ≤ 1-localizationLoss η Y u v*Δ +
      u*v*(Y/4)^4*((S/(3*n))^4*Ψ +
        ((11/10 : ℝ)*S/(3*n))^3*Real.sqrt (4*q)*Real.sqrt (10*n*Δ))) :
    F ≤ 1+Ψ/(4^5*n^4)+5*q^2/n^8+
      localizationLoss η Y u v*(-Δ+(1/25 : ℝ)*Real.sqrt (q/n^5)*Real.sqrt Δ) :=
  localization_value_upper_from_cauchy hη0 hη hS hY huv hq hn hηbound hΨ0 hΨ
    (localization_refined_cauchy_le hη0 hη hS hY huv hu hv hq hn hΔ) hvalue

theorem coarse_deficit_feedback {q n Δ c L F : ℝ}
    (hq : (1000000000 : ℝ) ≤ q) (hn : 2*q ≤ n) (hΔ : 0 ≤ Δ)
    (hc : (1/12000 : ℝ) < c) (hlower : 1+L ≤ F)
    (hupper : F ≤ 1+L+5*q^2/n^8+c*(-Δ+8*Real.sqrt (q/n^5)*Real.sqrt Δ)) :
    Δ ≤ 65*q/n^5 := by
  have hq0 : 0 ≤ q := by linarith
  have hn0 : 0 < n := by linarith
  have hc0 : 0 < c := by linarith
  let E := 5*q^2/n^8
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hscale : 1 ≤ c*12000 := by linarith
  have hEscaled : E ≤ c*(12000*E) := by
    have h := mul_le_mul_of_nonneg_right hscale hE
    nlinarith only [h]
  have hmain : c*Δ ≤ c*(8*Real.sqrt (q/n^5)*Real.sqrt Δ+12000*E) := by
    change F ≤ 1+L+E+c*(-Δ+8*Real.sqrt (q/n^5)*Real.sqrt Δ) at hupper
    nlinarith only [hlower, hupper, hEscaled]
  have hfeedback : Δ ≤ 8*Real.sqrt (q/n^5)*Real.sqrt Δ+12000*E :=
    (mul_le_mul_iff_right₀ hc0).mp hmain
  have hbound := sqrt_feedback_bound hΔ hfeedback
  calc
    Δ ≤ (8*Real.sqrt (q/n^5))^2+2*(12000*E) := hbound
    _ = 64*q/n^5+120000*q^2/n^8 := by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ q/n^5 by positivity)]
      dsimp [E]
      ring
    _ ≤ 64*q/n^5+q/n^5 := add_le_add le_rfl (coarse_remainder_absorbed hq hn)
    _ = 65*q/n^5 := by ring

theorem refined_asymptotic_upper {q n Δ c L F : ℝ}
    (hq : (1000000000 : ℝ) ≤ q) (hn : 2*q ≤ n) (hΔ : 0 ≤ Δ)
    (hc0 : 0 ≤ c) (hc : c ≤ (1/2 : ℝ))
    (hupper : F ≤ 1+L+5*q^2/n^8+
      c*(-Δ+(1/25 : ℝ)*Real.sqrt (q/n^5)*Real.sqrt Δ)) :
    F ≤ 1+L+q/(4000*n^5) := by
  have hq0 : 0 ≤ q := by linarith
  have hn0 : 0 < n := by linarith
  have herror : -Δ+(1/25 : ℝ)*Real.sqrt (q/n^5)*Real.sqrt Δ ≤ q/(2500*n^5) := by
    calc
      _ ≤ ((1/25 : ℝ)*Real.sqrt (q/n^5))^2/4 := sqrt_deficit_upper_bound hΔ _
      _ = _ := by rw [mul_pow, Real.sq_sqrt (show 0 ≤ q/n^5 by positivity)]; ring
  have hscaled : c*(-Δ+(1/25 : ℝ)*Real.sqrt (q/n^5)*Real.sqrt Δ) ≤ q/(5000*n^5) := by
    calc
      _ ≤ c*(q/(2500*n^5)) := mul_le_mul_of_nonneg_left herror hc0
      _ ≤ (1/2 : ℝ)*(q/(2500*n^5)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  calc
    F ≤ 1+L+5*q^2/n^8+q/(5000*n^5) :=
      hupper.trans (add_le_add le_rfl hscaled)
    _ = 1+L+(q/(5000*n^5)+5*q^2/n^8) := by ring
    _ ≤ 1+L+q/(4000*n^5) := add_le_add le_rfl (final_remainder_absorbed hq hn)

end SingleTuran.Endpoint
