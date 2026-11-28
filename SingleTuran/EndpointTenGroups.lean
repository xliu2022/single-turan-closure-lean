/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenGraph

/-! # Exact group degrees of the base and added edge families -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph

def tenPart {X I : Type*} : TenVertex X I → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

abbrev tenAuxGroup {X I : Type*} (v : TenVertex X I) : Prop := tenPart v = 2
abbrev tenYGroup {X I : Type*} (v : TenVertex X I) : Prop := tenPart v = 3
abbrev tenUGroup {X I : Type*} (v : TenVertex X I) : Prop := tenPart v = 1
abbrev tenTGroup {X I : Type*} (i : Fin 5) (v : TenVertex X I) : Prop := v = Sum.inl i

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem tenAux_filter_card (e : Finset (TenVertex X I)) :
    (e.filter tenAuxGroup).card = e.toRight.toRight.toLeft.card := by
  have heq : e.filter tenAuxGroup = e.toRight.toRight.toLeft.image
      (fun x : AuxVertex X => (Sum.inr (Sum.inr (Sum.inl x)) : TenVertex X I)) := by
    ext v
    rcases v with i | b | x | y <;> simp [tenAuxGroup, tenPart]
  rw [heq, card_image_of_injective]
  intro x y h
  exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

theorem tenY_filter_card (e : Finset (TenVertex X I)) :
    (e.filter tenYGroup).card = e.toRight.toRight.toRight.card := by
  have heq : e.filter tenYGroup = e.toRight.toRight.toRight.image
      (fun y : Vertex I => (Sum.inr (Sum.inr (Sum.inr y)) : TenVertex X I)) := by
    ext v
    rcases v with i | b | x | y <;> simp [tenYGroup, tenPart]
  rw [heq, card_image_of_injective]
  intro x y h
  exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))

theorem tenU_filter_card (e : Finset (TenVertex X I)) :
    (e.filter tenUGroup).card = e.toRight.toLeft.card := by
  have heq : e.filter tenUGroup = e.toRight.toLeft.image
      (fun b : Bool => (Sum.inr (Sum.inl b) : TenVertex X I)) := by
    ext v
    rcases v with i | b | x | y <;> simp [tenUGroup, tenPart]
  rw [heq, card_image_of_injective]
  intro x y h
  exact Sum.inl.inj (Sum.inr.inj h)

theorem tenT_filter_card (i : Fin 5) (e : Finset (TenVertex X I)) :
    (e.filter (tenTGroup i)).card = (e.toLeft.filter (fun j => j = i)).card := by
  have heq : e.filter (tenTGroup i) = (e.toLeft.filter (fun j => j = i)).image
      (Sum.inl : Fin 5 → TenVertex X I) := by
    ext v
    cases v <;> simp [tenTGroup]
  rw [heq, card_image_of_injective _ Sum.inl_injective]

theorem tenBaseGraph_aux_count (σ : X ≃ X) {e : Finset (TenVertex X I)}
    (he : e ∈ (tenBaseGraph σ).edges) : (e.filter tenAuxGroup).card = 3 := by
  obtain ⟨b, hb⟩ := (mem_indexedUnion _ e).mp he
  rw [tenAux_filter_card]
  exact (threeChoice σ b).uniform _ (mem_sumJoin.mp (mem_sumJoin.mp (mem_sumJoin.mp hb).2).2).1

theorem tenBaseGraph_y_count (σ : X ≃ X) {e : Finset (TenVertex X I)}
    (he : e ∈ (tenBaseGraph σ).edges) : (e.filter tenYGroup).card = 1 := by
  obtain ⟨b, hb⟩ := (mem_indexedUnion _ e).mp he
  rw [tenY_filter_card]
  exact (completeOn 1 (univ : Finset (Vertex I))).uniform _
    (mem_sumJoin.mp (mem_sumJoin.mp (mem_sumJoin.mp hb).2).2).2

theorem tenBaseGraph_u_count (σ : X ≃ X) {e : Finset (TenVertex X I)}
    (he : e ∈ (tenBaseGraph σ).edges) : (e.filter tenUGroup).card = 1 := by
  obtain ⟨b, hb⟩ := (mem_indexedUnion _ e).mp he
  rw [tenU_filter_card, tenBaseFiber_uPart σ b hb]
  exact card_singleton _

theorem tenBaseGraph_t_count (σ : X ≃ X) (i : Fin 5) {e : Finset (TenVertex X I)}
    (he : e ∈ (tenBaseGraph σ).edges) : (e.filter (tenTGroup i)).card = 1 := by
  obtain ⟨b, hb⟩ := (mem_indexedUnion _ e).mp he
  rw [tenT_filter_card, tenBaseFiber_tPart σ b hb]
  have hfilter : (univ : Finset (Fin 5)).filter (fun j => j = i) = {i} := by ext j; simp
  rw [hfilter, card_singleton]

theorem tenAddedGraph_aux_count (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    {e : Finset (TenVertex X I)} (he : e ∈ (tenAddedGraph q D).edges) :
    (e.filter tenAuxGroup).card = 4 := by
  obtain ⟨j, hj⟩ := (mem_indexedUnion _ e).mp he
  rw [tenAux_filter_card, tenAddedFiber_auxPart q D j hj]
  exact pairBlock_card q j

theorem tenAddedGraph_y_count (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    {e : Finset (TenVertex X I)} (he : e ∈ (tenAddedGraph q D).edges) :
    (e.filter tenYGroup).card = 4 := by
  obtain ⟨j, hj⟩ := (mem_indexedUnion _ e).mp he
  rw [tenY_filter_card]
  exact (D j).uniform _ (mem_sumJoin.mp (mem_sumJoin.mp (mem_sumJoin.mp hj).2).2).2

theorem tenAddedGraph_u_count (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    {e : Finset (TenVertex X I)} (he : e ∈ (tenAddedGraph q D).edges) :
    (e.filter tenUGroup).card = 2 := by
  obtain ⟨j, hj⟩ := (mem_indexedUnion _ e).mp he
  rw [tenU_filter_card]
  exact (oneEdgeOn 2 (univ : Finset Bool) (by decide)).uniform _
    (mem_sumJoin.mp (mem_sumJoin.mp hj).2).1

theorem tenAddedGraph_t_count (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) (i : Fin 5)
    {e : Finset (TenVertex X I)} (he : e ∈ (tenAddedGraph q D).edges) :
    (e.filter (tenTGroup i)).card = 0 := by
  obtain ⟨j, hj⟩ := (mem_indexedUnion _ e).mp he
  rw [tenT_filter_card, tenAddedFiber_tPart q D j hj]
  simp

end SingleTuran.Endpoint
