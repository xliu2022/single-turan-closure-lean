/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenWeights
public import SingleTuran.EndpointTenGroups
public import SingleTuran.EndpointStationarity

/-! # Exact mass identities at an actual ten-graph maximum -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace TenWeights

theorem groupMass_aux (w : TenWeights X I) : groupMass tenAuxGroup w.vertexWeight=w.aux.S := by
  classical
  rw [groupMass, sum_filter]
  simp only [vertexWeight, tenWeight, Fintype.sum_sum_type, tenAuxGroup, tenPart,
    Sum.elim_inl, Sum.elim_inr]
  simp only [show (0:Fin 4)≠2 by decide, show (1:Fin 4)≠2 by decide,
    show (3:Fin 4)≠2 by decide, ↓reduceIte, sum_const_zero, zero_add, add_zero]
  simpa only [Fintype.sum_sum_type] using w.aux.sum_vertexWeight

theorem groupMass_y (w : TenWeights X I) : groupMass tenYGroup w.vertexWeight=w.Y := by
  classical
  rw [groupMass, sum_filter]
  simp [vertexWeight, tenWeight, Fintype.sum_sum_type, tenYGroup, tenPart, Y]

theorem groupMass_u (w : TenWeights X I) : groupMass tenUGroup w.vertexWeight=w.U := by
  classical
  rw [groupMass, sum_filter]
  simp [vertexWeight, tenWeight, Fintype.sum_sum_type, tenUGroup, tenPart, U,
    Fintype.sum_bool, add_comm]

theorem groupMass_t (w : TenWeights X I) (i : Fin 5) :
    groupMass (tenTGroup i) w.vertexWeight=w.t i := by
  classical
  rw [groupMass, sum_filter]
  simp [vertexWeight, tenWeight, Fintype.sum_sum_type, tenTGroup]

theorem IsMaximizing.polynomial_max (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) (z : TenVertex X I → ℝ)
    (hz : ∀ v, 0 ≤ z v) (hsum : (∑ v, z v)=10) :
    (tenBaseGraph σ).polynomial z+(tenAddedGraph q D).polynomial z ≤
      (tenBaseGraph σ).polynomial w.vertexWeight+
        (tenAddedGraph q D).polynomial w.vertexWeight := by
  let v := tenWeightsOfVertex z hz hsum
  have h := mul_le_mul_of_nonneg_left (hw v) (show 0 ≤ ((10).factorial:ℝ) by positivity)
  rw [← v.polynomial_graph, ← w.polynomial_graph,
    polynomial_tenGraph_eq_add, polynomial_tenGraph_eq_add] at h
  simpa only [v, vertexWeight_tenWeightsOfVertex] using h

theorem maximizing_group_identity (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) (p : TenVertex X I → Prop) [DecidablePred p]
    (a b : ℕ) (ha : a ≤ 10) (hb : b ≤ 10)
    (hbase : ∀ e ∈ (tenBaseGraph (I := I) σ).edges, (e.filter p).card=a)
    (hadded : ∀ e ∈ (tenAddedGraph q D).edges, (e.filter p).card=b) :
    groupMass p w.vertexWeight*w.value σ q D=(a:ℝ)*w.base σ+(b:ℝ)*w.added q D := by
  have h := maximizing_group_euler (by norm_num : 0 < 10)
    (tenBaseGraph σ) (tenAddedGraph q D) p ha hb hbase hadded
    w.vertexWeight w.vertexWeight_nonneg w.sum_vertexWeight
    (IsMaximizing.polynomial_max w σ q D hw)
  rw [w.polynomial_base, w.polynomial_added] at h
  norm_num only [show ((10).factorial:ℝ)=3628800 by norm_num] at h
  unfold value
  nlinarith only [h]

theorem maximizing_mass_equations (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) :
    w.aux.S*w.value σ q D=3*w.base σ+4*w.added q D ∧
    w.Y*w.value σ q D=w.base σ+4*w.added q D ∧
    w.U*w.value σ q D=w.base σ+2*w.added q D ∧
    ∀ i, w.t i*w.value σ q D=w.base σ := by
  classical
  constructor
  · simpa only [w.groupMass_aux, Nat.cast_ofNat] using
      w.maximizing_group_identity σ q D hw tenAuxGroup 3 4 (by norm_num) (by norm_num)
        (fun _ he => tenBaseGraph_aux_count σ he) (fun _ he => tenAddedGraph_aux_count q D he)
  constructor
  · simpa only [w.groupMass_y, Nat.cast_one, Nat.cast_ofNat, one_mul] using
      w.maximizing_group_identity σ q D hw tenYGroup 1 4 (by norm_num) (by norm_num)
        (fun _ he => tenBaseGraph_y_count σ he) (fun _ he => tenAddedGraph_y_count q D he)
  constructor
  · simpa only [w.groupMass_u, Nat.cast_one, Nat.cast_ofNat, one_mul] using
      w.maximizing_group_identity σ q D hw tenUGroup 1 2 (by norm_num) (by norm_num)
        (fun _ he => tenBaseGraph_u_count σ he) (fun _ he => tenAddedGraph_u_count q D he)
  · intro i
    simpa only [w.groupMass_t, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] using
      w.maximizing_group_identity σ q D hw (tenTGroup i) 1 0 (by norm_num) (by norm_num)
        (fun _ he => tenBaseGraph_t_count σ i he) (fun _ he => tenAddedGraph_t_count q D i he)

def eta (w : TenWeights X I) (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) : ℝ := w.added q D/w.value σ q D

theorem maximizing_masses (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) (hvalue : 0 < w.value σ q D) :
    w.aux.S=3+w.eta σ q D ∧ w.Y=1+3*w.eta σ q D ∧
    w.U=1+w.eta σ q D ∧ ∀ i, w.t i=1-w.eta σ q D := by
  obtain ⟨hS,hY,hU,ht⟩ := w.maximizing_mass_equations σ q D hw
  have hV : w.value σ q D=w.base σ+w.added q D := rfl
  unfold eta
  constructor
  · field_simp [hvalue.ne']
    nlinarith only [hS,hV]
  constructor
  · field_simp [hvalue.ne']
    nlinarith only [hY,hV]
  constructor
  · field_simp [hvalue.ne']
    nlinarith only [hU,hV]
  · intro i
    field_simp [hvalue.ne']
    nlinarith only [ht i,hV]

end TenWeights
end SingleTuran.Endpoint
