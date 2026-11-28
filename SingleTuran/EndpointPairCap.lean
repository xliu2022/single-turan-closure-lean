/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointPairBlocks
public import SingleTuran.EndpointProductCaps
public import SingleTuran.EndpointThreeMinimum
public import SingleTuran.EndpointCyclicProducts

/-! # The sharp mass cap for the disjoint paired four-sets -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem auxWeight_coordinates (x : AuxVertex X → ℝ) :
    auxWeight (fun i => x (auxX i)) (fun i => x (auxY i)) (x auxZ0) (x auxZ) = x := by
  funext v
  rcases v with ((i | i) | b)
  · rfl
  · rfl
  · cases b <;> rfl

theorem sum_pairBlock (q : J × Bool ↪ X) (j : J) (x : AuxVertex X → ℝ) :
    (∑ v ∈ pairBlock q j, x v) = x (auxX (q (j,false))) + x (auxY (q (j,false))) +
      x (auxX (q (j,true))) + x (auxY (q (j,true))) := by
  have hne : q (j, false) ≠ q (j, true) := by
    intro h
    have hf := congrArg Prod.snd (q.injective h)
    cases hf
  simp [pairBlock, auxX, auxY, hne, Ne.symm hne, add_assoc]

theorem prod_pairBlock_le_quarter_mass (q : J × Bool ↪ X) (j : J)
    (x : AuxVertex X → ℝ) (hx : ∀ v, 0 ≤ x v) :
    (∏ v ∈ pairBlock q j, x v) ≤ ((∑ v ∈ pairBlock q j, x v)/4)^4 := by
  have hprod : (∏ v ∈ pairBlock q j, x v) =
      x (auxX (q (j,false)))*x (auxY (q (j,false)))*
        x (auxX (q (j,true)))*x (auxY (q (j,true))) := by
    have h := prod_pairBlock q j (fun i => x (auxX i)) (fun i => x (auxY i)) (x auxZ0) (x auxZ)
    rwa [auxWeight_coordinates] at h
  rw [hprod, sum_pairBlock]
  exact four_product_le_quarter_power (hx _) (hx _) (hx _) (hx _)

theorem sum_pairBlock_masses_le (q : J × Bool ↪ X) (x : AuxVertex X → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    (∑ j, ∑ v ∈ pairBlock q j, x v) ≤ ∑ v, x v := by
  have hsum : (∑ v ∈ univ.biUnion (pairBlock q), x v) = ∑ j, ∑ v ∈ pairBlock q j, x v := by
    apply sum_biUnion
    intro i hi j hj hij
    exact pairBlock_disjoint q hij
  rw [← hsum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hx v)

theorem sum_pairBlock_products_le_quarter_mass (q : J × Bool ↪ X) (x : AuxVertex X → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    (∑ j, ∏ v ∈ pairBlock q j, x v) ≤ ((∑ v, x v)/4)^4 := by
  have hmass : ∀ j, 0 ≤ ∑ v ∈ pairBlock q j, x v :=
    fun j => sum_nonneg fun v _ => hx v
  calc
    _ ≤ ∑ j, ((∑ v ∈ pairBlock q j, x v)/4)^4 :=
      sum_le_sum fun j _ => prod_pairBlock_le_quarter_mass q j x hx
    _ = (∑ j, (∑ v ∈ pairBlock q j, x v)^4)/(4:ℝ)^4 := by
      simp only [div_pow, ← sum_div]
    _ ≤ (∑ j, ∑ v ∈ pairBlock q j, x v)^4/(4:ℝ)^4 :=
      div_le_div_of_nonneg_right
        (sum_fourth_le_fourth_sum univ (fun j => ∑ v ∈ pairBlock q j, x v) (fun j _ => hmass j))
        (by norm_num)
    _ = ((∑ j, ∑ v ∈ pairBlock q j, x v)/4)^4 := by rw [div_pow]
    _ ≤ ((∑ v, x v)/4)^4 := by
      gcongr
      · exact div_nonneg (sum_nonneg fun j _ => hmass j) (by norm_num)
      · exact sum_pairBlock_masses_le q x hx

theorem AuxWeights.sum_pairProducts_le_quarter_mass (y : AuxWeights X) (q : J × Bool ↪ X) :
    (∑ j, y.pairProduct q j) ≤ (y.S/4)^4 := by
  have h := sum_pairBlock_products_le_quarter_mass q y.vertexWeight y.vertexWeight_nonneg
  rw [y.sum_vertexWeight] at h
  simpa only [AuxWeights.vertexWeight, prod_pairBlock, AuxWeights.pairProduct] using h

end SingleTuran.Endpoint
