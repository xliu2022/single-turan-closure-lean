/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenGraph
public import SingleTuran.EndpointThreeMinimum
public import SingleTuran.EndpointCyclicProducts

/-! # Actual weightings of the ten-uniform endpoint graphs

The scalar objective is identified with the edge polynomial on every
nonnegative weighting of total mass ten. Its maximum is therefore the
actual hypergraph Lagrangian divided by `alpha 10`.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

structure TenWeights (X I : Type*) [Fintype X] [Fintype I] where
  t : Fin 5 → ℝ
  u : Bool → ℝ
  aux : AuxWeights X
  y : Vertex I → ℝ
  t_nonneg : ∀ i, 0 ≤ t i
  u_nonneg : ∀ b, 0 ≤ u b
  y_nonneg : ∀ v, 0 ≤ y v
  total : (∑ i, t i)+(∑ b, u b)+aux.S+(∑ v, y v)=10

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace TenWeights

def Y (w : TenWeights X I) : ℝ := ∑ v, w.y v
def U (w : TenWeights X I) : ℝ := w.u false+w.u true
def vertexWeight (w : TenWeights X I) : TenVertex X I → ℝ :=
  tenWeight w.t w.u w.aux.vertexWeight w.y
def base (w : TenWeights X I) (σ : X ≃ X) : ℝ :=
  (∏ i, w.t i)*w.Y*(w.u false*w.aux.P1+w.u true*w.aux.P2 σ)
def added (w : TenWeights X I) (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) : ℝ :=
  w.u false*w.u true/24 * ∑ j, w.aux.pairProduct q j*(D j).polynomial w.y
def value (w : TenWeights X I) (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) : ℝ := w.base σ+w.added q D

theorem Y_nonneg (w : TenWeights X I) : 0 ≤ w.Y := sum_nonneg fun v _ => w.y_nonneg v
theorem U_nonneg (w : TenWeights X I) : 0 ≤ w.U := add_nonneg (w.u_nonneg _) (w.u_nonneg _)
theorem vertexWeight_nonneg (w : TenWeights X I) : ∀ v, 0 ≤ w.vertexWeight v := by
  rintro (i | b | x | y)
  · exact w.t_nonneg i
  · exact w.u_nonneg b
  · exact w.aux.vertexWeight_nonneg x
  · exact w.y_nonneg y

theorem sum_vertexWeight (w : TenWeights X I) : (∑ v, w.vertexWeight v)=10 := by
  rw [vertexWeight, sum_tenWeight, AuxWeights.sum_vertexWeight]
  exact w.total

theorem polynomial_base (w : TenWeights X I) (σ : X ≃ X) :
    (tenBaseGraph σ).polynomial w.vertexWeight = ((10).factorial:ℝ)*w.base σ := by
  rw [vertexWeight, polynomial_tenBaseGraph, w.aux.polynomial_graphP1,
    w.aux.polynomial_graphP2]
  unfold base Y
  ring

theorem polynomial_added (w : TenWeights X I) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) :
    (tenAddedGraph q D).polynomial w.vertexWeight = ((10).factorial:ℝ)*w.added q D := by
  rw [vertexWeight, polynomial_tenAddedGraph]
  simp only [AuxWeights.vertexWeight, prod_pairBlock]
  unfold added AuxWeights.pairProduct
  ring

theorem polynomial_graph (w : TenWeights X I) (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) :
    (tenGraph σ q D).polynomial w.vertexWeight = ((10).factorial:ℝ)*w.value σ q D := by
  rw [polynomial_tenGraph_eq_add, w.polynomial_base, w.polynomial_added, value]
  ring

theorem base_nonneg (w : TenWeights X I) (σ : X ≃ X) : 0 ≤ w.base σ := by
  exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => w.t_nonneg i) w.Y_nonneg)
    (add_nonneg (mul_nonneg (w.u_nonneg _) w.aux.P1_nonneg)
      (mul_nonneg (w.u_nonneg _) (w.aux.P2_nonneg σ)))

theorem added_nonneg (w : TenWeights X I) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) : 0 ≤ w.added q D := by
  exact mul_nonneg (div_nonneg (mul_nonneg (w.u_nonneg _) (w.u_nonneg _)) (by norm_num))
    (sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (w.aux.a_nonneg _) (w.aux.b_nonneg _))
        (w.aux.a_nonneg _)) (w.aux.b_nonneg _))
      ((D j).polynomial_nonneg w.y_nonneg))

theorem value_le_lagrangian (w : TenWeights X I) (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) :
    w.value σ q D ≤ (tenGraph σ q D).lagrangian/alpha 10 := by
  have h := (tenGraph σ q D).polynomial_le_mass_pow_lagrangian
    (by norm_num) w.vertexWeight_nonneg
  rw [w.sum_vertexWeight, w.polynomial_graph] at h
  norm_num [alpha] at h ⊢
  linarith

def IsMaximizing (w : TenWeights X I) (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) : Prop :=
  ∀ z : TenWeights X I, z.value σ q D ≤ w.value σ q D

end TenWeights

def tenWeightsOfVertex (z : TenVertex X I → ℝ) (hz : ∀ v, 0 ≤ z v)
    (hsum : (∑ v, z v)=10) : TenWeights X I where
  t i := z (Sum.inl i)
  u b := z (Sum.inr (Sum.inl b))
  aux := {
    a i := z (Sum.inr (Sum.inr (Sum.inl (auxX i))))
    b i := z (Sum.inr (Sum.inr (Sum.inl (auxY i))))
    d0 := z (Sum.inr (Sum.inr (Sum.inl auxZ0)))
    d := z (Sum.inr (Sum.inr (Sum.inl auxZ)))
    a_nonneg _ := hz _
    b_nonneg _ := hz _
    d0_nonneg := hz _
    d_nonneg := hz _ }
  y v := z (Sum.inr (Sum.inr (Sum.inr v)))
  t_nonneg _ := hz _
  u_nonneg _ := hz _
  y_nonneg _ := hz _
  total := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, AuxWeights.S,
      AuxWeights.A, AuxWeights.B, auxX, auxY, auxZ0, auxZ] at hsum ⊢
    linarith only [hsum]

theorem vertexWeight_tenWeightsOfVertex (z : TenVertex X I → ℝ)
    (hz : ∀ v, 0 ≤ z v) (hsum : (∑ v, z v)=10) :
    (tenWeightsOfVertex z hz hsum).vertexWeight=z := by
  funext v
  rcases v with i | b | ((i | i) | b) | y
  · rfl
  · rfl
  · rfl
  · rfl
  · cases b <;> rfl
  · rfl

theorem exists_tenWeights_maximum (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) :
    ∃ w : TenWeights X I, w.IsMaximizing σ q D ∧
      w.value σ q D=(tenGraph σ q D).lagrangian/alpha 10 := by
  obtain ⟨z, hz, hopt⟩ := (tenGraph σ q D).exists_optimal
  have hx : ∀ v, 0 ≤ (10:ℝ)*z v := fun v => mul_nonneg (by norm_num) (hz.1 v)
  have hsum : (∑ v, (10:ℝ)*z v)=10 := by rw [← mul_sum, hz.2, mul_one]
  let w := tenWeightsOfVertex (fun v => 10*z v) hx hsum
  have hw : w.vertexWeight=(fun v => 10*z v) := vertexWeight_tenWeightsOfVertex _ _ _
  have heq : w.value σ q D=(tenGraph σ q D).lagrangian/alpha 10 := by
    have h := w.polynomial_graph σ q D
    rw [hw, RGraph.polynomial_mul, hopt] at h
    norm_num [alpha] at h ⊢
    linarith
  refine ⟨w, ?_, heq⟩
  intro v
  rw [heq]
  exact v.value_le_lagrangian σ q D

theorem TenWeights.maximizing_value_eq (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) :
    w.value σ q D=(tenGraph σ q D).lagrangian/alpha 10 := by
  obtain ⟨z, _, hz⟩ := exists_tenWeights_maximum σ q D
  exact le_antisymm (w.value_le_lagrangian σ q D) (hz ▸ hw z)

end SingleTuran.Endpoint
