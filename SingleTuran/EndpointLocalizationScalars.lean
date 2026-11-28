/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointNumerical

/-! # The scalar assembly of Claim 2.7

The hypotheses in this file are the mass identities and polynomial bounds
obtained from the actual ten-uniform graph. All numerical factors in the
localization deduction are derived here.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

def localizationLoss (η Y u v : ℝ) : ℝ := (1-η)^5*Y*min u v

theorem localizationLoss_pos {η Y u v : ℝ}
    (hη : η ≤ (1/1000 : ℝ)) (hY : 0 < Y) (hu : 0 < u) (hv : 0 < v) :
    0 < localizationLoss η Y u v := by
  unfold localizationLoss
  exact mul_pos (mul_pos (pow_pos (by linarith) _) hY) (lt_min hu hv)

theorem localizationLoss_le_half {η Y u v : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hY : Y=1+3*η) (huv : u+v=1+η) :
    localizationLoss η Y u v ≤ (1/2 : ℝ) := by
  have hmin : min u v ≤ (1+η)/2 := by
    have h₁ := min_le_left u v
    have h₂ := min_le_right u v
    linarith
  unfold localizationLoss
  rw [hY]
  exact eta_loss_coefficient_le_half hη0 (by linarith) hmin

theorem localization_scaled_coefficient_le {η S Y u v : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) :
    u*v*(Y/4)^4*S ≤ (31/2560 : ℝ)*localizationLoss η Y u v := by
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have hY0 : 0 ≤ Y := by rw [hY]; linarith
  have hden : 0 < (1-η)^5 := pow_pos (by linarith) _
  have hmin : 0 ≤ min u v := le_min hu.le hv.le
  have hprod : u*v ≤ min u v*(u+v) := by
    rcases le_total u v with huv' | hvu'
    · rw [min_eq_left huv']
      nlinarith [sq_nonneg u]
    · rw [min_eq_right hvu']
      nlinarith [sq_nonneg v]
  have hratio : (1+η)*S*Y^3 < (31/10 : ℝ)*(1-η)^5 := by
    rw [hS, hY]
    exact (div_lt_iff₀ hden).mp (eta_ratio_lt_thirty_one_tenths hη0 hη)
  have hcore : u*v*S*Y^3 ≤ (31/10 : ℝ)*(1-η)^5*min u v := by
    calc
      _ ≤ (min u v*(u+v))*S*Y^3 := by gcongr
      _ = min u v*((1+η)*S*Y^3) := by rw [huv]; ring
      _ ≤ min u v*((31/10 : ℝ)*(1-η)^5) :=
        mul_le_mul_of_nonneg_left hratio.le hmin
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right hcore (show 0 ≤ Y/256 by positivity)
  unfold localizationLoss
  nlinarith

theorem localization_added_le_factored {η S Y u v q n Δ added : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ)
    (hadded : added ≤ u*v*(Y/4)^4*(80*S*Δ+26*q*S^4/n^4)) :
    added ≤ localizationLoss η Y u v*((31/32 : ℝ)*Δ+9*q/n^4) := by
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have hYpos : 0 < Y := by rw [hY]; linarith
  have hc : 0 ≤ localizationLoss η Y u v := (localizationLoss_pos hη hYpos hu hv).le
  have hcoef := localization_scaled_coefficient_le hη0 hη hS hY huv hu hv
  have hrem : (26/256 : ℝ)*(31/10 : ℝ)*S^3 ≤ 9 := by
    rw [hS]
    exact (eta_coarse_remainder_coefficient_lt_nine hη0 hη).le
  calc
    added ≤ u*v*(Y/4)^4*(80*S*Δ+26*q*S^4/n^4) := hadded
    _ = (u*v*(Y/4)^4*S)*(80*Δ+26*S^3*q/n^4) := by ring
    _ ≤ ((31/2560 : ℝ)*localizationLoss η Y u v)*(80*Δ+26*S^3*q/n^4) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = localizationLoss η Y u v*((31/32 : ℝ)*Δ+
        ((26/256 : ℝ)*(31/10 : ℝ)*S^3)*q/n^4) := by ring
    _ ≤ _ := by gcongr

theorem localization_strong_value_le_one {η S Y u v Δ base added : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hΔ : 0 ≤ Δ)
    (hbase : base ≤ 1-localizationLoss η Y u v*Δ)
    (hadded : added ≤ u*v*(Y/4)^4*(80*S*Δ)) : base+added ≤ 1 := by
  have hYpos : 0 < Y := by rw [hY]; linarith
  have hc : 0 ≤ localizationLoss η Y u v := (localizationLoss_pos hη hYpos hu hv).le
  have hcoef := localization_scaled_coefficient_le hη0 hη hS hY huv hu hv
  have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 80*Δ by positivity)
  have ha : added ≤ (31/32 : ℝ)*localizationLoss η Y u v*Δ := by
    calc
      added ≤ u*v*(Y/4)^4*(80*S*Δ) := hadded
      _ = (u*v*(Y/4)^4*S)*(80*Δ) := by ring
      _ ≤ ((31/2560 : ℝ)*localizationLoss η Y u v)*(80*Δ) := hm
      _ = _ := by ring
  have hnonneg := mul_nonneg hc hΔ
  nlinarith

theorem localization_bounds_of_factored {η Y u v q n Δ base added : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hY : Y=1+3*η) (huv : u+v=1+η) (hu : 0 < u) (hv : 0 < v)
    (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ)
    (hbase : base ≤ 1-localizationLoss η Y u v*Δ)
    (hadded : added ≤ localizationLoss η Y u v*((31/32 : ℝ)*Δ+9*q/n^4))
    (hvalue : 1 < base+added) (hηeq : η=added/(base+added)) :
    Δ < 288*q/n^4 ∧ added < 144*q/n^4 ∧ η < 288*q/n^4 := by
  let c := localizationLoss η Y u v
  have hYpos : 0 < Y := by rw [hY]; linarith
  have hc : 0 < c := localizationLoss_pos hη hYpos hu hv
  have hcupper : c ≤ (1/2 : ℝ) := localizationLoss_le_half hη0 hη hY huv
  change base ≤ 1-c*Δ at hbase
  change added ≤ c*((31/32 : ℝ)*Δ+9*q/n^4) at hadded
  have hpositive : 0 < c*(-Δ/32+9*q/n^4) := by nlinarith
  have hbracket : 0 < -Δ/32+9*q/n^4 := (mul_pos_iff_of_pos_left hc).mp hpositive
  have hscale : 288*q/n^4 = 32*(9*q/n^4) := by ring
  have hdelta' : Δ < 32*(9*q/n^4) := by linarith only [hbracket]
  have hdelta : Δ < 288*q/n^4 := hdelta'.trans_eq hscale.symm
  have hinner : (31/32 : ℝ)*Δ+9*q/n^4 < 288*q/n^4 := by
    rw [hscale]
    linarith only [hdelta']
  have haddlt : added < 144*q/n^4 := by
    calc
      added ≤ c*((31/32 : ℝ)*Δ+9*q/n^4) := hadded
      _ < c*(288*q/n^4) := mul_lt_mul_of_pos_left hinner hc
      _ ≤ (1/2 : ℝ)*(288*q/n^4) := mul_le_mul_of_nonneg_right hcupper (by positivity)
      _ = _ := by ring
  have hηprod : η*(base+added)=added := (eq_div_iff (by linarith)).mp hηeq
  have hηle : η ≤ added := by nlinarith
  have hratio : 144*q/n^4 ≤ 288*q/n^4 := by gcongr <;> norm_num
  exact ⟨hdelta, haddlt, hηle.trans_lt (haddlt.trans_le hratio)⟩

/-- The two quantitative bounds in Claim 2.7, together with its stronger
intermediate estimate on the added polynomial. -/
theorem localization_bounds {η S Y u v q n Δ base added : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (1/1000 : ℝ))
    (hS : S=3+η) (hY : Y=1+3*η) (huv : u+v=1+η)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hn : 0 < n) (hΔ : 0 ≤ Δ)
    (hbase : base ≤ 1-localizationLoss η Y u v*Δ)
    (hadded : added ≤ u*v*(Y/4)^4*(80*S*Δ+26*q*S^4/n^4))
    (hvalue : 1 < base+added) (hηeq : η=added/(base+added)) :
    Δ < 288*q/n^4 ∧ added < 144*q/n^4 ∧ η < 288*q/n^4 := by
  exact localization_bounds_of_factored hη0 hη hY huv hu hv hq hn hΔ hbase
    (localization_added_le_factored hη0 hη hS hY huv hu hv hq hn hΔ hadded) hvalue hηeq

end SingleTuran.Endpoint
