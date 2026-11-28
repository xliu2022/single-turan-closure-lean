/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointGraphsGadgets
public import SingleTuran.EndpointGraphsRooted
public import SingleTuran.CollisionRelabel

/-! # One common collision witness for the auxiliary four-graphs

The four vertex classes are the labels. The auxiliary graph is the disjoint
union of the four-vertex cliques at each index, hence has maximum degree
three. The same labeling and graph work for every member of the list.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph

variable {I : Type*} [Fintype I] [DecidableEq I]

def vertexColor : Vertex I → Fin 4
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr _) => 3

def vertexIndex : Vertex I → I
  | Sum.inl (Sum.inl i) => i
  | Sum.inl (Sum.inr i) => i
  | Sum.inr (Sum.inl i) => i
  | Sum.inr (Sum.inr i) => i

theorem vertex_color_index_injective {u v : Vertex I}
    (hc : vertexColor u = vertexColor v) (hi : vertexIndex u = vertexIndex v) : u = v := by
  rcases u with ((i | i) | (i | i)) <;>
    rcases v with ((j | j) | (j | j)) <;>
    simp_all [vertexColor, vertexIndex]

def indexCliques : SimpleGraph (Vertex I) where
  Adj u v := vertexIndex u = vertexIndex v ∧ vertexColor u ≠ vertexColor v
  symm := by
    constructor
    intro u v huv
    exact ⟨huv.1.symm, Ne.symm huv.2⟩
  loopless := by
    constructor
    intro u huu
    exact huu.2 rfl

theorem indexCliques_degree_le (u : Vertex I) :
    Nat.card {v : Vertex I // (indexCliques (I := I)).Adj u v} ≤ 3 := by
  classical
  let f : {v : Vertex I // (indexCliques (I := I)).Adj u v} →
      {c : Fin 4 // c ≠ vertexColor u} :=
    fun v => ⟨vertexColor v.val, Ne.symm v.property.2⟩
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    exact vertex_color_index_injective (congrArg Subtype.val h)
      (v.property.1.symm.trans w.property.1)
  have hcard := Nat.card_le_card_of_injective f hf
  have htarget : Nat.card {c : Fin 4 // c ≠ vertexColor u} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  exact hcard.trans_eq htarget

def CommonCollision (H : RGraph 4 (Vertex I)) : Prop :=
  ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → vertexColor u = vertexColor v →
    ∃ t ∈ e, (indexCliques (I := I)).Adj u t ∨ (indexCliques (I := I)).Adj v t

def commonCollisionData (H : RGraph 4 (Vertex I)) (h : CommonCollision H) :
    CollisionData H 4 3 where
  label := vertexColor
  auxiliary := indexCliques
  degree_le := indexCliques_degree_le
  collision := h

theorem color_injective_on_quartet (q : Quad I) :
    Set.InjOn vertexColor (quartet q : Set (Vertex I)) := by
  intro u hu v hv hcol
  simp only [quartet, mem_coe, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    simp_all [vertexColor, aVertex, bVertex, cVertex, dVertex]

theorem fourPartite_commonCollision (S : Finset (Quad I)) : CommonCollision (fourPartite S) := by
  intro e he u hu v hv huv hcol
  obtain ⟨q, hq, rfl⟩ := mem_image.mp he
  exact False.elim (huv (color_injective_on_quartet q hu hv hcol))

theorem g1Edge_eq (i j k l : I) : g1Edge (i, j, k, l) =
    {aVertex i, (if j = i then bVertex j else cVertex j),
      (if k = i then cVertex k else bVertex k), dVertex l} := by
  simp [g1Edge, quartet]

theorem graphG1_commonCollision : CommonCollision (graphG1 (I := I)) := by
  intro e he u hu v hv huv hcol
  obtain ⟨⟨i, j, k, l⟩, hq, rfl⟩ := mem_image.mp he
  refine ⟨aVertex i, (mem_g1Edge_a _ _).mpr rfl, ?_⟩
  rw [g1Edge_eq] at hu hv
  by_cases hj : j = i <;> by_cases hk : k = i
  all_goals
    simp only [hj, hk, ite_true, ite_false, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl <;>
      simp_all [indexCliques, vertexColor, vertexIndex, aVertex, bVertex, cVertex, dVertex]

theorem vertexColor_halfSwap_congr {u v : Vertex I}
    (h : vertexColor u = vertexColor v) :
    vertexColor (halfSwap.symm u) = vertexColor (halfSwap.symm v) := by
  rcases u with ((i | i) | (i | i)) <;>
    rcases v with ((j | j) | (j | j)) <;>
    simp_all [vertexColor, halfSwap]

theorem indexCliques_halfSwap (u v : Vertex I) :
    (indexCliques (I := I)).Adj (halfSwap.symm u) (halfSwap.symm v) ↔
      (indexCliques (I := I)).Adj u v := by
  rcases u with ((i | i) | (i | i)) <;>
    rcases v with ((j | j) | (j | j)) <;>
    simp [indexCliques, vertexColor, vertexIndex, halfSwap]

theorem graphG2_commonCollision : CommonCollision (graphG2 (I := I)) := by
  let C := (commonCollisionData _ (graphG1_commonCollision (I := I))).relabel halfSwap
  intro e he u hu v hv huv hcol
  have hcol' : C.label u = C.label v := vertexColor_halfSwap_congr hcol
  obtain ⟨t, ht, hAdj⟩ := C.collision e he u hu v hv huv hcol'
  refine ⟨t, ht, ?_⟩
  rcases hAdj with h | h
  · exact Or.inl ((indexCliques_halfSwap u t).mp h)
  · exact Or.inr ((indexCliques_halfSwap v t).mp h)

theorem graphG1_hasBoundedCollision : HasBoundedCollision (graphG1 (I := I)) 4 3 :=
  ⟨commonCollisionData _ graphG1_commonCollision⟩

theorem graphG2_hasBoundedCollision : HasBoundedCollision (graphG2 (I := I)) 4 3 :=
  ⟨commonCollisionData _ graphG2_commonCollision⟩

theorem graphWminusM_commonCollision : CommonCollision (graphWminusM (I := I)) :=
  fourPartite_commonCollision _

theorem graphGT_commonCollision (T : SimpleGraph I) : CommonCollision (graphGT T) :=
  fourPartite_commonCollision _

theorem graphG0_commonCollision (root : I) : CommonCollision (graphG0 root) :=
  fourPartite_commonCollision _

end SingleTuran.Endpoint
