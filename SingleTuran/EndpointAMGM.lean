/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.InitialGap

/-! # Finite product bounds with the endpoint mass normalization -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

theorem finite_product_le_pow_mean {K : Type*} [Fintype K] [Nonempty K]
    (x : K → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ((∑ i, x i)/(Fintype.card K:ℝ))^(Fintype.card K) := by
  have hcard : 0 < Fintype.card K := Fintype.card_pos
  have hprod : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx i
  have hmean : (∏ i, x i)^((Fintype.card K:ℝ)⁻¹) ≤
      (∑ i, x i)/(Fintype.card K:ℝ) := by
    have h := Real.geom_mean_le_arith_mean (univ : Finset K) (fun _ => (1:ℝ)) x
      (by intros; norm_num) (by simpa using (show (0:ℝ)<Fintype.card K by exact_mod_cast hcard))
      (fun i _ => hx i)
    simpa [div_eq_mul_inv, mul_comm] using h
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hmean (Fintype.card K)
  simpa only [Real.rpow_inv_natCast_pow hprod hcard.ne'] using h

theorem endpoint_base_mass_cap (t : Fin 5 → ℝ) {U Y S : ℝ}
    (ht : ∀ i, 0 ≤ t i) (hU : 0 ≤ U) (hY : 0 ≤ Y) (hS : 0 ≤ S)
    (htotal : (∑ i, t i)+U+S+Y=10) :
    (∏ i, t i)*Y*U*(S^3/27) ≤ 1 := by
  let z : Fin 5 ⊕ (Bool ⊕ Fin 3) → ℝ :=
    Sum.elim t (Sum.elim (fun b => if b then U else Y) (fun _ => S/3))
  have hz : ∀ i, 0 ≤ z i := by
    rintro (i | b | i)
    · exact ht i
    · cases b <;> assumption
    · exact div_nonneg hS (by norm_num)
  have hsum : (∑ i, z i)=10 := by
    simp only [z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have h := finite_product_le_pow_mean z hz
  rw [hsum] at h
  simpa [z, Fintype.prod_sum_type, Fintype.prod_bool, div_pow, mul_assoc, mul_left_comm,
    mul_comm, show (3:ℝ)^3=27 by norm_num] using h

theorem endpoint_added_mass_cap {u v S Y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hS : 0 ≤ S) (hY : 0 ≤ Y) :
    u*v*(S/4)^4*(Y/4)^4 ≤ ((u+v+S+Y)/10)^10 := by
  let z : Bool ⊕ (Fin 4 ⊕ Fin 4) → ℝ :=
    Sum.elim (fun b => if b then v else u) (Sum.elim (fun _ => S/4) (fun _ => Y/4))
  have hz : ∀ i, 0 ≤ z i := by
    rintro (b | i | i)
    · cases b <;> assumption
    · exact div_nonneg hS (by norm_num)
    · exact div_nonneg hY (by norm_num)
  have hsum : (∑ i, z i)=u+v+S+Y := by
    simp only [z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h := finite_product_le_pow_mean z hz
  rw [hsum] at h
  simpa [z, Fintype.prod_sum_type, Fintype.prod_bool, div_pow, mul_assoc, mul_left_comm, mul_comm] using h

end SingleTuran.Endpoint
