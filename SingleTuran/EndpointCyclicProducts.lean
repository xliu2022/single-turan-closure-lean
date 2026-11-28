/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCyclicStability
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

/-! # The disjoint four-product estimate of Claim 2.6

The pair embedding is explicitly required to follow the cyclic successor.
Its injectivity makes the selected error summands distinct. This is the
combinatorial hypothesis needed for the `80 S Δ` bound.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

private theorem square_le_twentyfive_gap {x h ρ : ℝ} (hx : 0 ≤ x)
    (hρ : ρ ≤ h) (hlarge : 5*h/4 < x) : x^2 ≤ 25*(x-ρ)^2 := by
  have hgap : x/5 ≤ x-ρ := by linarith
  have hs := pow_le_pow_left₀ (div_nonneg hx (by norm_num)) hgap 2
  nlinarith

theorem four_product_error_bound {S h ρA ρB x₀ x₁ x₂ x₃ : ℝ}
    (hS : 0 ≤ S) (hh : 0 ≤ h) (hA : ρA ≤ h) (hB : ρB ≤ h)
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hx₀S : x₀ ≤ S) (hx₁S : x₁ ≤ S) (hx₂S : x₂ ≤ S) (hx₃S : x₃ ≤ S) :
    x₀*x₁*x₂*x₃ ≤
      25*S*(x₀*(x₁-ρB)^2+x₁*(x₂-ρA)^2+x₂*(x₃-ρB)^2) + (125/64)*h^3*x₀ := by
  let t := max x₁ (max x₂ x₃)
  have h₁ : x₁ ≤ t := le_max_left _ _
  have h₂ : x₂ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : x₃ ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have he₁ : 0 ≤ x₀*(x₁-ρB)^2 := mul_nonneg hx₀ (sq_nonneg _)
  have he₂ : 0 ≤ x₁*(x₂-ρA)^2 := mul_nonneg hx₁ (sq_nonneg _)
  have he₃ : 0 ≤ x₂*(x₃-ρB)^2 := mul_nonneg hx₂ (sq_nonneg _)
  have hc : 0 ≤ (125/64 : ℝ)*h^3*x₀ := by positivity
  by_cases ht : t ≤ 5*h/4
  · have ht₁ := h₁.trans ht
    have ht₂ := h₂.trans ht
    have ht₃ := h₃.trans ht
    calc
      _ ≤ x₀*(5*h/4)*(5*h/4)*(5*h/4) := by gcongr
      _ = (125/64 : ℝ)*h^3*x₀ := by ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
  · have ht : 5*h/4 < t := lt_of_not_ge ht
    have hcases : t = x₁ ∨ t = x₂ ∨ t = x₃ := by
      dsimp [t]
      simp only [max_def]
      split_ifs <;> simp_all
    rcases hcases with ht₁ | ht₂ | ht₃
    · have hx : 5*h/4 < x₁ := by linarith
      have hsq := square_le_twentyfive_gap hx₁ hB hx
      have hp : x₀*x₁*x₂*x₃ ≤ S*x₀*x₁^2 := by
        calc
          _ ≤ x₀*x₁*x₁*S := by gcongr <;> linarith
          _ = _ := by ring
      have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg hS hx₀)
      have hn₂ := mul_nonneg (show 0 ≤ 25*S by positivity) he₂
      have hn₃ := mul_nonneg (show 0 ≤ 25*S by positivity) he₃
      nlinarith
    · have hx : 5*h/4 < x₂ := by linarith
      have hsq := square_le_twentyfive_gap hx₂ hA hx
      have hp : x₀*x₁*x₂*x₃ ≤ S*x₁*x₂^2 := by
        calc
          _ ≤ S*x₁*x₂*x₂ := by gcongr <;> linarith
          _ = _ := by ring
      have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg hS hx₁)
      have hn₁ := mul_nonneg (show 0 ≤ 25*S by positivity) he₁
      have hn₃ := mul_nonneg (show 0 ≤ 25*S by positivity) he₃
      nlinarith
    · have hx : 5*h/4 < x₃ := by linarith
      have hsq := square_le_twentyfive_gap hx₃ hB hx
      have hp : x₀*x₁*x₂*x₃ ≤ S*x₂*x₃^2 := by
        calc
          _ ≤ S*x₃*x₂*x₃ := by gcongr <;> linarith
          _ = _ := by ring
      have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg hS hx₂)
      have hn₁ := mul_nonneg (show 0 ≤ 25*S by positivity) he₁
      have hn₂ := mul_nonneg (show 0 ≤ 25*S by positivity) he₂
      nlinarith

theorem endpoint_sum_comp_le {I J : Type*} [Fintype I] [Fintype J]
    (f : J → I) (hf : Function.Injective f) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ j, w (f j)) ≤ ∑ i, w i := by
  classical
  calc
    _ = ∑ i ∈ univ.image f, w i := (sum_image hf.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)

namespace AuxWeights

variable {I J : Type*} [Fintype I] [Fintype J] (y : AuxWeights I)

def pairProduct (q : J × Bool ↪ I) (j : J) : ℝ :=
  y.a (q (j,false))*y.b (q (j,false))*y.a (q (j,true))*y.b (q (j,true))

def pairError (q : J × Bool ↪ I) (j : J) : ℝ :=
  y.a (q (j,false))*(y.b (q (j,false))-y.rhoB)^2 +
    y.b (q (j,false))*(y.a (q (j,true))-y.rhoA)^2 +
    y.a (q (j,true))*(y.b (q (j,true))-y.rhoB)^2

theorem pairProduct_le_error (q : J × Bool ↪ I) (j : J) :
    y.pairProduct q j ≤ 25*y.S*y.pairError q j + (125/64)*y.height^3*y.a (q (j,false)) := by
  exact four_product_error_bound y.S_nonneg y.height_nonneg y.rhoA_le_height y.rhoB_le_height
    (y.a_nonneg _) (y.b_nonneg _) (y.a_nonneg _) (y.b_nonneg _)
    (y.a_le_S _) (y.b_le_S _) (y.a_le_S _) (y.b_le_S _)

theorem sum_pairError_le_zeta (σ : Equiv.Perm I) (q : J × Bool ↪ I)
    (hq : ∀ j, q (j,true) = σ (q (j,false))) :
    (∑ j, y.pairError q j) ≤ y.zeta σ := by
  have hinj : Function.Injective (fun j => q (j,false)) := by
    intro j k h
    exact (Prod.mk.inj (q.injective h)).1
  have h₁ := endpoint_sum_comp_le q q.injective
    (fun i => y.a i*(y.b i-y.rhoB)^2)
    (fun i => mul_nonneg (y.a_nonneg i) (sq_nonneg _))
  have h₂ := endpoint_sum_comp_le (fun j => q (j,false)) hinj
    (fun i => y.b i*(y.a (σ i)-y.rhoA)^2)
    (fun i => mul_nonneg (y.b_nonneg i) (sq_nonneg _))
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib] at h₁
  simp only [pairError, hq, sum_add_distrib, zeta, zeta1, zeta2]
  simp only [hq] at h₁
  linarith

theorem sum_pairProducts_le_zeta (σ : Equiv.Perm I) (q : J × Bool ↪ I)
    (hq : ∀ j, q (j,true) = σ (q (j,false))) :
    (∑ j, y.pairProduct q j) ≤ 25*y.S*y.zeta σ + (125/64)*y.S*y.height^3 := by
  have herr := y.sum_pairError_le_zeta σ q hq
  have hinj : Function.Injective (fun j => q (j,false)) := by
    intro j k h
    exact (Prod.mk.inj (q.injective h)).1
  have hstart : (∑ j, y.a (q (j,false))) ≤ y.S :=
    (endpoint_sum_comp_le _ hinj y.a y.a_nonneg).trans y.A_le_S
  have hsum := sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => y.pairProduct_le_error q j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc
    _ ≤ 25*y.S*(∑ j, y.pairError q j) +
        ((125/64)*y.height^3)*(∑ j, y.a (q (j,false))) := hsum
    _ ≤ 25*y.S*y.zeta σ + ((125/64)*y.height^3)*y.S := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left herr (by have := y.S_nonneg; positivity)
      · exact mul_le_mul_of_nonneg_left hstart (by have := y.height_nonneg; positivity)
    _ = _ := by ring

theorem sum_pairProducts_le_large (σ : Equiv.Perm I) (q : J × Bool ↪ I)
    (hq : ∀ j, q (j,true) = σ (q (j,false)))
    (hlarge : y.height^3/28 ≤ y.deficit σ) :
    (∑ j, y.pairProduct q j) ≤ 80*y.S*y.deficit σ := by
  apply (y.sum_pairProducts_le_zeta σ q hq).trans
  have hz := mul_le_mul_of_nonneg_left (y.zeta_le_deficit σ) y.S_nonneg
  have hh := mul_le_mul_of_nonneg_left hlarge y.S_nonneg
  have hnonneg := mul_nonneg y.S_nonneg (y.deficit_nonneg σ)
  nlinarith

theorem pairProduct_le_small [Nonempty I] (σ : Equiv.Perm I)
    (hσ : CyclicPermutation σ) (q : J × Bool ↪ I) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) (j : J) :
    y.pairProduct q j ≤ 26*y.S^4/(Fintype.card I : ℝ)^4 := by
  have hcoords := y.small_deficit_coordinates σ hσ hS hsmall
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have ha₀ := (hcoords (q (j,false))).2.1
  have hb₀ := (hcoords (q (j,false))).2.2.2
  have ha₁ := (hcoords (q (j,true))).2.1
  have hb₁ := (hcoords (q (j,true))).2.2.2
  have hua : 0 ≤ 9*y.S/(4*(Fintype.card I : ℝ)) := by positivity
  have hprod : y.pairProduct q j ≤ (9*y.S/(4*(Fintype.card I : ℝ)))^4 := by
    unfold pairProduct
    calc
      _ ≤ (9*y.S/(4*(Fintype.card I : ℝ)))*(9*y.S/(4*(Fintype.card I : ℝ)))*
          (9*y.S/(4*(Fintype.card I : ℝ)))*(9*y.S/(4*(Fintype.card I : ℝ))) := by
        gcongr <;> first | assumption | exact y.a_nonneg _ | exact y.b_nonneg _
      _ = _ := by ring
  apply hprod.trans
  have hnonneg : 0 ≤ y.S^4/(Fintype.card I : ℝ)^4 := by positivity
  have heq : (9*y.S/(4*(Fintype.card I : ℝ)))^4 =
      (6561/256 : ℝ)*(y.S^4/(Fintype.card I : ℝ)^4) := by ring
  rw [heq]
  calc
    _ ≤ 26*(y.S^4/(Fintype.card I : ℝ)^4) :=
      mul_le_mul_of_nonneg_right (by norm_num) hnonneg
    _ = _ := by ring

theorem sum_pairProducts_le_small [Nonempty I] (σ : Equiv.Perm I)
    (hσ : CyclicPermutation σ) (q : J × Bool ↪ I) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) :
    (∑ j, y.pairProduct q j) ≤
      26*(Fintype.card J : ℝ)*y.S^4/(Fintype.card I : ℝ)^4 := by
  calc
    _ ≤ ∑ _j : J, 26*y.S^4/(Fintype.card I : ℝ)^4 :=
      sum_le_sum fun j _ => y.pairProduct_le_small σ hσ q hS hsmall j
    _ = _ := by simp; ring

/-- Full product-sum estimate of Claim 2.6, with its actual adjacency requirement. -/
theorem sum_pairProducts_le [Nonempty I] (σ : Equiv.Perm I)
    (hσ : CyclicPermutation σ) (q : J × Bool ↪ I)
    (hq : ∀ j, q (j,true) = σ (q (j,false))) :
    (∑ j, y.pairProduct q j) ≤ 80*y.S*y.deficit σ +
      26*(Fintype.card J : ℝ)*y.S^4/(Fintype.card I : ℝ)^4 := by
  by_cases hlarge : y.height^3/28 ≤ y.deficit σ
  · apply (y.sum_pairProducts_le_large σ q hq hlarge).trans
    exact le_add_of_nonneg_right (by positivity)
  · have hsmall : y.deficit σ < y.height^3/28 := lt_of_not_ge hlarge
    have hS : 0 < y.S := by
      linarith [y.small_deficit_height_pos σ hsmall, y.height_le_half_mass]
    apply (y.sum_pairProducts_le_small σ hσ q hS hsmall).trans
    exact le_add_of_nonneg_left (by
      have := y.S_nonneg
      have := y.deficit_nonneg σ
      positivity)

end AuxWeights
end SingleTuran.Endpoint
