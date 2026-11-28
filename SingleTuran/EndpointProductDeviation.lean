/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCyclicVariance
public import SingleTuran.EndpointProductEstimates
public import Mathlib.Analysis.Real.Sqrt

/-! # Four-product Lipschitz and Cauchy bounds

Telescoping the fourfold product gives the same bound as the source's
mean-value argument. The common coordinate upper bound remains a parameter
so both the first and sharpened estimates in Proposition 2.5 can use it.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

theorem four_product_lipschitz {U c x₀ x₁ x₂ x₃ : ℝ}
    (hU : 0 ≤ U) (hc : 0 ≤ c) (hcU : c ≤ U)
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (h₀ : x₀ ≤ U) (h₁ : x₁ ≤ U) (h₂ : x₂ ≤ U) (h₃ : x₃ ≤ U) :
    |x₀*x₁*x₂*x₃-c^4| ≤ U^3*(|x₀-c|+|x₁-c|+|x₂-c|+|x₃-c|) := by
  have hcoef₀ : x₁*x₂*x₃ ≤ U^3 := by
    calc
      _ ≤ U*U*U := by gcongr
      _ = _ := by ring
  have hcoef₁ : c*x₂*x₃ ≤ U^3 := by
    calc
      _ ≤ U*U*U := by gcongr
      _ = _ := by ring
  have hcoef₂ : c^2*x₃ ≤ U^3 := by
    calc
      _ ≤ U^2*U := by gcongr
      _ = _ := by ring
  have hcoef₃ : c^3 ≤ U^3 := pow_le_pow_left₀ hc hcU 3
  have hbound (a k : ℝ) (hk : 0 ≤ k) (hku : k ≤ U^3) : |a*k| ≤ U^3*|a| := by
    rw [abs_mul, abs_of_nonneg hk]
    calc
      _ ≤ |a| * U^3 := mul_le_mul_of_nonneg_left hku (abs_nonneg _)
      _ = _ := by ring
  have hb₀ := hbound (x₀-c) (x₁*x₂*x₃) (by positivity) hcoef₀
  have hb₁ := hbound (x₁-c) (c*x₂*x₃) (by positivity) hcoef₁
  have hb₂ := hbound (x₂-c) (c^2*x₃) (by positivity) hcoef₂
  have hb₃ := hbound (x₃-c) (c^3) (by positivity) hcoef₃
  have heq : x₀*x₁*x₂*x₃-c^4 =
      (x₀-c)*(x₁*x₂*x₃)+(x₁-c)*(c*x₂*x₃)+(x₂-c)*(c^2*x₃)+(x₃-c)*c^3 := by ring
  rw [heq]
  have ht₁ := abs_add_le ((x₀-c)*(x₁*x₂*x₃)) ((x₁-c)*(c*x₂*x₃))
  have ht₂ := abs_add_le ((x₀-c)*(x₁*x₂*x₃)+(x₁-c)*(c*x₂*x₃)) ((x₂-c)*(c^2*x₃))
  have ht₃ := abs_add_le ((x₀-c)*(x₁*x₂*x₃)+(x₁-c)*(c*x₂*x₃)+(x₂-c)*(c^2*x₃)) ((x₃-c)*c^3)
  nlinarith

namespace AuxWeights

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] (y : AuxWeights I)

theorem coordinate_deviation_sq_le (i : I) :
    (y.a i-y.S/(3*(Fintype.card I : ℝ)))^2 ≤ y.uniformDeviation ∧
    (y.b i-y.S/(3*(Fintype.card I : ℝ)))^2 ≤ y.uniformDeviation := by
  have hterm : (y.a i-y.S/(3*(Fintype.card I : ℝ)))^2 +
      (y.b i-y.S/(3*(Fintype.card I : ℝ)))^2 ≤ y.uniformDeviation := by
    unfold uniformDeviation
    exact single_le_sum
      (f := fun j : I => (y.a j-y.S/(3*(Fintype.card I : ℝ)))^2 +
        (y.b j-y.S/(3*(Fintype.card I : ℝ)))^2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
  constructor <;> nlinarith [sq_nonneg (y.a i-y.S/(3*(Fintype.card I : ℝ))),
    sq_nonneg (y.b i-y.S/(3*(Fintype.card I : ℝ)))]

theorem relative_coordinates_le_cyclic (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 3 ≤ y.S) (hn : 2 ≤ Fintype.card I)
    (hsmall : y.deficit σ < y.height^3/28) (i : I) :
    |y.a i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤
        (Fintype.card I : ℝ)*Real.sqrt (10*(Fintype.card I : ℝ)*y.deficit σ) ∧
    |y.b i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤
        (Fintype.card I : ℝ)*Real.sqrt (10*(Fintype.card I : ℝ)*y.deficit σ) := by
  have hnpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hSpos : 0 < y.S := by linarith
  have hscale : 0 ≤ 3*(Fintype.card I : ℝ)/y.S := by positivity
  have hscale_le : 3*(Fintype.card I : ℝ)/y.S ≤ (Fintype.card I : ℝ) := by
    apply (div_le_iff₀ hSpos).mpr
    nlinarith
  have hbound (x : ℝ) (hx : (x-y.S/(3*(Fintype.card I : ℝ)))^2 ≤ y.uniformDeviation) :
      |x/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤
        (Fintype.card I : ℝ)*Real.sqrt (10*(Fintype.card I : ℝ)*y.deficit σ) := by
    have heq : x/(y.S/(3*(Fintype.card I : ℝ)))-1 =
        (3*(Fintype.card I : ℝ)/y.S)*(x-y.S/(3*(Fintype.card I : ℝ))) := by
      field_simp
      <;> ring
    rw [heq, abs_mul, abs_of_nonneg hscale]
    calc
      _ ≤ (3*(Fintype.card I : ℝ)/y.S)*Real.sqrt y.uniformDeviation :=
        mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hx) hscale
      _ ≤ (Fintype.card I : ℝ)*Real.sqrt y.uniformDeviation :=
        mul_le_mul_of_nonneg_right hscale_le (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (y.uniformDeviation_le_ten σ hσ hS hn hsmall)) hnpos.le
  exact ⟨hbound _ (y.coordinate_deviation_sq_le i).1,
    hbound _ (y.coordinate_deviation_sq_le i).2⟩

theorem relative_coordinates_upper {ε : ℝ} (hS : 0 < y.S)
    (hcoord : ∀ i,
      |y.a i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤ ε ∧
      |y.b i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤ ε) :
    ∀ i, y.a i ≤ (1+ε)*(y.S/(3*(Fintype.card I : ℝ))) ∧
      y.b i ≤ (1+ε)*(y.S/(3*(Fintype.card I : ℝ))) := by
  have hc : 0 < y.S/(3*(Fintype.card I : ℝ)) := div_pos hS (by positivity)
  intro i
  constructor
  · apply (div_le_iff₀ hc).mp
    have hh := (abs_le.mp (hcoord i).1).2
    linarith
  · apply (div_le_iff₀ hc).mp
    have hh := (abs_le.mp (hcoord i).2).2
    linarith

theorem pairProduct_relative_le (q : J × Bool ↪ I) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ (1/2000 : ℝ))
    (hcoord : ∀ i,
      |y.a i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤ ε ∧
      |y.b i/(y.S/(3*(Fintype.card I : ℝ)))-1| ≤ ε) (j : J) :
    |y.pairProduct q j/(y.S/(3*(Fintype.card I : ℝ)))^4-1| ≤ 5*ε := by
  have hmem (x : ℝ) (hx : |x-1| ≤ ε) : x ∈ Set.Icc (1-ε) (1+ε) := by
    rcases abs_le.mp hx with ⟨hl, hu⟩
    constructor <;> linarith
  have h := four_product_near_one hε0 hε
    (hmem _ (hcoord (q (j,false))).1) (hmem _ (hcoord (q (j,false))).2)
    (hmem _ (hcoord (q (j,true))).1) (hmem _ (hcoord (q (j,true))).2)
  have heq : y.pairProduct q j/(y.S/(3*(Fintype.card I : ℝ)))^4 =
      (y.a (q (j,false))/(y.S/(3*(Fintype.card I : ℝ))))*
      (y.b (q (j,false))/(y.S/(3*(Fintype.card I : ℝ))))*
      (y.a (q (j,true))/(y.S/(3*(Fintype.card I : ℝ))))*
      (y.b (q (j,true))/(y.S/(3*(Fintype.card I : ℝ)))) := by
    simp only [pairProduct, div_eq_mul_inv, inv_pow]
    ring
  rw [heq]
  exact h

def pairDeviation (q : J × Bool ↪ I) (j : J) : ℝ :=
  |y.a (q (j,false))-y.S/(3*(Fintype.card I : ℝ))| +
  |y.b (q (j,false))-y.S/(3*(Fintype.card I : ℝ))| +
  |y.a (q (j,true))-y.S/(3*(Fintype.card I : ℝ))| +
  |y.b (q (j,true))-y.S/(3*(Fintype.card I : ℝ))|

def pairDeviationSum (q : J × Bool ↪ I) : ℝ := ∑ j, y.pairDeviation q j

theorem pairDeviation_nonneg (q : J × Bool ↪ I) (j : J) : 0 ≤ y.pairDeviation q j := by
  unfold pairDeviation
  positivity

theorem pairDeviationSum_eq (q : J × Bool ↪ I) :
    y.pairDeviationSum q = ∑ p : J × Bool,
      (|y.a (q p)-y.S/(3*(Fintype.card I : ℝ))| +
       |y.b (q p)-y.S/(3*(Fintype.card I : ℝ))|) := by
  rw [Fintype.sum_prod_type]
  unfold pairDeviationSum
  apply sum_congr rfl
  intro j _
  simp [pairDeviation, Fintype.sum_bool]
  <;> ring

theorem pairDeviationSum_sq_le (q : J × Bool ↪ I) :
    (y.pairDeviationSum q)^2 ≤ 4*(Fintype.card J : ℝ)*y.uniformDeviation := by
  let f : J × Bool → ℝ := fun p =>
    |y.a (q p)-y.S/(3*(Fintype.card I : ℝ))| +
    |y.b (q p)-y.S/(3*(Fintype.card I : ℝ))|
  have hlocal : ∀ p : J × Bool, f p^2 ≤
      2*((y.a (q p)-y.S/(3*(Fintype.card I : ℝ)))^2 +
        (y.b (q p)-y.S/(3*(Fintype.card I : ℝ)))^2) := by
    intro p
    dsimp [f]
    have h₁ := sq_abs (y.a (q p)-y.S/(3*(Fintype.card I : ℝ)))
    have h₂ := sq_abs (y.b (q p)-y.S/(3*(Fintype.card I : ℝ)))
    have h₃ := sq_nonneg (|y.a (q p)-y.S/(3*(Fintype.card I : ℝ))|-
      |y.b (q p)-y.S/(3*(Fintype.card I : ℝ))|)
    nlinarith
  have hselected : (∑ p : J × Bool,
      ((y.a (q p)-y.S/(3*(Fintype.card I : ℝ)))^2 +
        (y.b (q p)-y.S/(3*(Fintype.card I : ℝ)))^2)) ≤ y.uniformDeviation := by
    unfold uniformDeviation
    exact endpoint_sum_comp_le q q.injective
      (fun i : I => (y.a i-y.S/(3*(Fintype.card I : ℝ)))^2 +
        (y.b i-y.S/(3*(Fintype.card I : ℝ)))^2)
      (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsum : (∑ p, f p^2) ≤ 2*y.uniformDeviation := by
    calc
      _ ≤ ∑ p : J × Bool, 2*((y.a (q p)-y.S/(3*(Fintype.card I : ℝ)))^2 +
          (y.b (q p)-y.S/(3*(Fintype.card I : ℝ)))^2) := sum_le_sum fun p _ => hlocal p
      _ = 2*(∑ p : J × Bool,
          ((y.a (q p)-y.S/(3*(Fintype.card I : ℝ)))^2 +
            (y.b (q p)-y.S/(3*(Fintype.card I : ℝ)))^2)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hselected (by norm_num)
  have hc : (∑ p, f p)^2 ≤ (2*(Fintype.card J : ℝ))*(∑ p, f p^2) := by
    simpa [mul_comm] using
      (sum_mul_sq_le_sq_mul_sq (univ : Finset (J × Bool)) f (fun _ => (1 : ℝ)))
  have hm := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 2*(Fintype.card J : ℝ) by positivity)
  rw [y.pairDeviationSum_eq]
  change (∑ p, f p)^2 ≤ _
  nlinarith

theorem pairDeviationSum_le_sqrt (q : J × Bool ↪ I) :
    y.pairDeviationSum q ≤ Real.sqrt (4*(Fintype.card J : ℝ))*Real.sqrt y.uniformDeviation := by
  calc
    _ ≤ Real.sqrt (4*(Fintype.card J : ℝ)*y.uniformDeviation) :=
      Real.le_sqrt_of_sq_le (y.pairDeviationSum_sq_le q)
    _ = _ := Real.sqrt_mul (by positivity) _

theorem pairProduct_deviation_le (q : J × Bool ↪ I) (j : J) {U : ℝ}
    (hU : 0 ≤ U) (hc : y.S/(3*(Fintype.card I : ℝ)) ≤ U)
    (ha : ∀ i, y.a i ≤ U) (hb : ∀ i, y.b i ≤ U) :
    |y.pairProduct q j-(y.S/(3*(Fintype.card I : ℝ)))^4| ≤ U^3*y.pairDeviation q j := by
  apply four_product_lipschitz hU
    (div_nonneg y.S_nonneg (by positivity)) hc
    (y.a_nonneg _) (y.b_nonneg _) (y.a_nonneg _) (y.b_nonneg _)
    (ha _) (hb _) (ha _) (hb _)

theorem weighted_pairProducts_le_variance (q : J × Bool ↪ I) {U Ψ : ℝ}
    (hU : 0 ≤ U) (hc : y.S/(3*(Fintype.card I : ℝ)) ≤ U)
    (ha : ∀ i, y.a i ≤ U) (hb : ∀ i, y.b i ≤ U)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (hΨ : (∑ j, w j) ≤ Ψ) :
    (∑ j, y.pairProduct q j*w j) ≤
      (y.S/(3*(Fintype.card I : ℝ)))^4*Ψ +
        U^3*Real.sqrt (4*(Fintype.card J : ℝ))*Real.sqrt y.uniformDeviation := by
  have hlocal : ∀ j, y.pairProduct q j*w j ≤
      (y.S/(3*(Fintype.card I : ℝ)))^4*w j + U^3*y.pairDeviation q j := by
    intro j
    have hp := (le_abs_self (y.pairProduct q j-(y.S/(3*(Fintype.card I : ℝ)))^4)).trans
      (y.pairProduct_deviation_le q j hU hc ha hb)
    have hm := mul_le_mul_of_nonneg_right hp (hw j).1
    have hnonneg : 0 ≤ U^3*y.pairDeviation q j := mul_nonneg (pow_nonneg hU _) (y.pairDeviation_nonneg q j)
    have hw' := mul_le_of_le_one_right hnonneg (hw j).2
    nlinarith
  have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => hlocal j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hlead := mul_le_mul_of_nonneg_left hΨ (sq_nonneg ((y.S/(3*(Fintype.card I : ℝ)))^2))
  have herr := mul_le_mul_of_nonneg_left (y.pairDeviationSum_le_sqrt q) (pow_nonneg hU 3)
  change U^3*(∑ j, y.pairDeviation q j) ≤
    U^3*(Real.sqrt (4*(Fintype.card J : ℝ))*Real.sqrt y.uniformDeviation) at herr
  nlinarith

/-- Source p14, with a free bound `U` for both the coarse and refined step. -/
theorem weighted_pairProducts_le_cyclic (σ : Equiv.Perm I) (hσ : CyclicPermutation σ)
    (hS : 3 ≤ y.S) (hn : 2 ≤ Fintype.card I)
    (hsmall : y.deficit σ < y.height^3/28) (q : J × Bool ↪ I) {U Ψ : ℝ}
    (hU : 0 ≤ U) (hc : y.S/(3*(Fintype.card I : ℝ)) ≤ U)
    (ha : ∀ i, y.a i ≤ U) (hb : ∀ i, y.b i ≤ U)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (hΨ : (∑ j, w j) ≤ Ψ) :
    (∑ j, y.pairProduct q j*w j) ≤
      (y.S/(3*(Fintype.card I : ℝ)))^4*Ψ +
        U^3*Real.sqrt (4*(Fintype.card J : ℝ))*
          Real.sqrt (10*(Fintype.card I : ℝ)*y.deficit σ) := by
  apply (y.weighted_pairProducts_le_variance q hU hc ha hb w hw hΨ).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left
  · exact Real.sqrt_le_sqrt (y.uniformDeviation_le_ten σ hσ hS hn hsmall)
  · exact mul_nonneg (pow_nonneg hU 3) (Real.sqrt_nonneg _)

end AuxWeights
end SingleTuran.Endpoint
