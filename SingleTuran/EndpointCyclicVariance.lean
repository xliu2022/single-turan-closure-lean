/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCyclicProducts

/-! # The squared-deviation estimate on page 14

The mean minimizes a finite sum of squares. Combining that exact identity
with the proved lower coordinate bounds turns the weighted cyclic error
into the ordinary squared deviation from `S/(3n)`.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

theorem finite_sum_sq_shift {I : Type*} [Fintype I] (x : I → ℝ) (c : ℝ) :
    (∑ i, (x i-c)^2) = (∑ i, x i^2) - 2*c*(∑ i, x i) + (Fintype.card I : ℝ)*c^2 := by
  calc
    _ = ∑ i, (x i^2 - 2*c*x i + c^2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      simp

theorem finite_variance_identity {I : Type*} [Fintype I] [Nonempty I]
    (x : I → ℝ) (c : ℝ) :
    (∑ i, (x i-c)^2) =
      (∑ i, (x i-(∑ j, x j)/(Fintype.card I : ℝ))^2) +
      (Fintype.card I : ℝ)*((∑ j, x j)/(Fintype.card I : ℝ)-c)^2 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  rw [finite_sum_sq_shift, finite_sum_sq_shift]
  field_simp
  <;> ring

theorem finite_variance_center_bound {I : Type*} [Fintype I] [Nonempty I]
    (x : I → ℝ) (ρ c : ℝ) :
    (∑ i, (x i-c)^2) ≤ (∑ i, (x i-ρ)^2) +
      (Fintype.card I : ℝ)*((∑ j, x j)/(Fintype.card I : ℝ)-c)^2 := by
  have hmean : (∑ i, (x i-(∑ j, x j)/(Fintype.card I : ℝ))^2) ≤
      ∑ i, (x i-ρ)^2 := by
    rw [finite_variance_identity x ρ]
    exact le_add_of_nonneg_right (by positivity)
  rw [finite_variance_identity x c]
  exact add_le_add hmean le_rfl

namespace AuxWeights

variable {I : Type*} [Fintype I] [Nonempty I] (y : AuxWeights I)

def uniformDeviation : ℝ :=
  ∑ i, ((y.a i-y.S/(3*(Fintype.card I : ℝ)))^2 +
    (y.b i-y.S/(3*(Fintype.card I : ℝ)))^2)

theorem uniformDeviation_nonneg : 0 ≤ y.uniformDeviation :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rho_deviation_le (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 0 < y.S) (hsmall : y.deficit σ < y.height^3/28) :
    (∑ i, (y.a i-y.rhoA)^2) + (∑ i, (y.b i-y.rhoB)^2) ≤
      27*(Fintype.card I : ℝ)*y.deficit σ/y.S := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hcoord := y.small_deficit_coordinates σ hσ hS hsmall
  have h₁ : y.S/(27*(Fintype.card I : ℝ))*(∑ i, (y.b i-y.rhoB)^2) ≤ y.zeta1 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hcoord i).1.le (sq_nonneg _)
  have h₂ : y.S/(27*(Fintype.card I : ℝ))*(∑ i, (y.a (σ i)-y.rhoA)^2) ≤ y.zeta2 σ := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hcoord i).2.2.1.le (sq_nonneg _)
  have hperm : (∑ i, (y.a (σ i)-y.rhoA)^2) = ∑ i, (y.a i-y.rhoA)^2 :=
    Equiv.sum_comp σ (fun i => (y.a i-y.rhoA)^2)
  rw [hperm] at h₂
  have hweighted : y.S/(27*(Fintype.card I : ℝ))*
      ((∑ i, (y.a i-y.rhoA)^2)+(∑ i, (y.b i-y.rhoB)^2)) ≤ y.deficit σ := by
    have hz := y.zeta_le_deficit σ
    dsimp [zeta] at hz
    nlinarith
  calc
    _ ≤ y.deficit σ/(y.S/(27*(Fintype.card I : ℝ))) := by
      apply (le_div_iff₀ (div_pos hS (by positivity))).mpr
      simpa only [mul_comm] using hweighted
    _ = _ := by field_simp <;> ring

theorem uniformDeviation_le_coefficient (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 0 < y.S) (hsmall : y.deficit σ < y.height^3/28) :
    y.uniformDeviation ≤
      (27*(Fintype.card I : ℝ)/y.S + 12/(y.S*(Fintype.card I : ℝ)))*y.deficit σ := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have ha := finite_variance_center_bound y.a y.rhoA (y.S/(3*(Fintype.card I : ℝ)))
  have hb := finite_variance_center_bound y.b y.rhoB (y.S/(3*(Fintype.card I : ℝ)))
  change (∑ i, (y.a i-y.S/(3*(Fintype.card I : ℝ)))^2) ≤
    (∑ i, (y.a i-y.rhoA)^2)+(Fintype.card I : ℝ)*(y.A/(Fintype.card I : ℝ)-
      y.S/(3*(Fintype.card I : ℝ)))^2 at ha
  change (∑ i, (y.b i-y.S/(3*(Fintype.card I : ℝ)))^2) ≤
    (∑ i, (y.b i-y.rhoB)^2)+(Fintype.card I : ℝ)*(y.B/(Fintype.card I : ℝ)-
      y.S/(3*(Fintype.card I : ℝ)))^2 at hb
  have hmean : (Fintype.card I : ℝ)*
      ((y.A/(Fintype.card I : ℝ)-y.S/(3*(Fintype.card I : ℝ)))^2 +
        (y.B/(Fintype.card I : ℝ)-y.S/(3*(Fintype.card I : ℝ)))^2) ≤
      12*y.deficit σ/(y.S*(Fintype.card I : ℝ)) := by
    calc
      _ = ((y.A-y.S/3)^2+(y.B-y.S/3)^2)/(Fintype.card I : ℝ) := by
        field_simp
        <;> ring
      _ ≤ (12*y.deficit σ/y.S)/(Fintype.card I : ℝ) :=
        div_le_div_of_nonneg_right (y.deviations_le σ hS) hn.le
      _ = _ := by ring
  calc
    y.uniformDeviation ≤ ((∑ i, (y.a i-y.rhoA)^2)+(∑ i, (y.b i-y.rhoB)^2)) +
        (Fintype.card I : ℝ)*
        ((y.A/(Fintype.card I : ℝ)-y.S/(3*(Fintype.card I : ℝ)))^2 +
          (y.B/(Fintype.card I : ℝ)-y.S/(3*(Fintype.card I : ℝ)))^2) := by
      rw [uniformDeviation, sum_add_distrib]
      linarith
    _ ≤ 27*(Fintype.card I : ℝ)*y.deficit σ/y.S +
        12*y.deficit σ/(y.S*(Fintype.card I : ℝ)) :=
      add_le_add (y.rho_deviation_le σ hσ hS hsmall) hmean
    _ = _ := by ring

/-- The bound `10 n Δ` in the proof of Proposition 2.5. -/
theorem uniformDeviation_le_ten (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 3 ≤ y.S) (hn : 2 ≤ Fintype.card I)
    (hsmall : y.deficit σ < y.height^3/28) :
    y.uniformDeviation ≤ 10*(Fintype.card I : ℝ)*y.deficit σ := by
  have hSpos : 0 < y.S := by linarith
  have hnreal : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < Fintype.card I := by linarith
  have h₁ : 27*(Fintype.card I : ℝ)/y.S ≤ 9*(Fintype.card I : ℝ) := by
    apply (div_le_iff₀ hSpos).mpr
    nlinarith [mul_nonneg hnpos.le (show 0 ≤ y.S-3 by linarith)]
  have h₂ : 12/(y.S*(Fintype.card I : ℝ)) ≤ (Fintype.card I : ℝ) := by
    apply (div_le_iff₀ (mul_pos hSpos hnpos)).mpr
    have hsq : (4 : ℝ) ≤ (Fintype.card I : ℝ)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hS (sq_nonneg (Fintype.card I : ℝ))
    nlinarith
  apply (y.uniformDeviation_le_coefficient σ hσ hSpos hsmall).trans
  have hcoef : 27*(Fintype.card I : ℝ)/y.S +
      12/(y.S*(Fintype.card I : ℝ)) ≤ 10*(Fintype.card I : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hcoef (y.deficit_nonneg σ)

end AuxWeights
end SingleTuran.Endpoint
