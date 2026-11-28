/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenGraph
public import SingleTuran.EndpointGraphsCollision
public import SingleTuran.CollisionJoins

/-! # The literal ten-graph has bounded collision data `(15,3)`

All fibers use exactly the same labeling and auxiliary graph. Joining
keeps labels disjoint between the `t`, `u`, cyclic, and four-class parts.
The subsequent edge unions therefore retain those same collision data.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

def boolColor (b : Bool) : Fin 2 := if b then 1 else 0

theorem boolColor_injective : Function.Injective boolColor := by
  intro b c h
  cases b <;> cases c <;> simp_all [boolColor]

def boolCollision {r : ℕ} (H : RGraph r Bool) : CollisionData H 2 0 :=
  CollisionData.ofInjectiveLabels H boolColor boolColor_injective

def oneClassCollision : CollisionData (completeOn 1 (univ : Finset (Vertex I))) 4 3 where
  label := vertexColor
  auxiliary := indexCliques
  degree_le := indexCliques_degree_le
  collision := by
    intro e he u hu v hv huv hcol
    obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_completeOn.mp he).2
    exact False.elim (huv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))

def threeChoiceCollision (σ : X ≃ X) (b : Bool) : CollisionData (threeChoice σ b) 4 2 :=
  auxCollisionData σ _ (by
    cases b
    · exact graphP1_commonCollision σ
    · exact graphP2_commonCollision σ)

def tenBaseFiberCollision (σ : X ≃ X) (b : Bool) :
    CollisionData (tenBaseFiber (I := I) σ b) 15 3 :=
  (CollisionData.ofInjectiveLabels (singleEdge 5) id Function.injective_id).sumJoin
    ((boolCollision (oneEdgeOn 1 {b} (by simp))).sumJoin
      ((threeChoiceCollision σ b).sumJoin oneClassCollision))

def tenAddedFiberCollision (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, CommonCollision (D j)) (j : J) :
    CollisionData (tenAddedFiber q D j) 15 3 :=
  (CollisionData.ofInjectiveLabels (oneEdgeOn 0 (∅ : Finset (Fin 5)) card_empty) id
    Function.injective_id).sumJoin
    ((boolCollision (oneEdgeOn 2 (univ : Finset Bool) (by decide))).sumJoin
      ((auxCollisionData σ _ (pairBlock_commonCollision σ q j)).sumJoin
        (commonCollisionData _ (hD j))))

def tenBaseCollision (σ : X ≃ X) : CollisionData (tenBaseGraph (I := I) σ) 15 3 where
  label := (tenBaseFiberCollision (I := I) σ false).label
  auxiliary := (tenBaseFiberCollision (I := I) σ false).auxiliary
  degree_le := (tenBaseFiberCollision (I := I) σ false).degree_le
  collision := by
    intro e he u hu v hv huv hcol
    obtain ⟨b, hb⟩ := (mem_indexedUnion _ e).mp he
    exact (tenBaseFiberCollision σ b).collision e hb u hu v hv huv hcol

def tenAddedCollision (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, CommonCollision (D j)) :
    CollisionData (tenAddedGraph q D) 15 3 where
  label := (tenBaseFiberCollision (I := I) σ false).label
  auxiliary := (tenBaseFiberCollision (I := I) σ false).auxiliary
  degree_le := (tenBaseFiberCollision (I := I) σ false).degree_le
  collision := by
    intro e he u hu v hv huv hcol
    obtain ⟨j, hj⟩ := (mem_indexedUnion _ e).mp he
    exact (tenAddedFiberCollision σ q D hD j).collision e hj u hu v hv huv hcol

def tenCollisionData (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, CommonCollision (D j)) :
    CollisionData (tenGraph σ q D) 15 3 where
  label := (tenBaseFiberCollision (I := I) σ false).label
  auxiliary := (tenBaseFiberCollision (I := I) σ false).auxiliary
  degree_le := (tenBaseFiberCollision (I := I) σ false).degree_le
  collision := by
    intro e he u hu v hv huv hcol
    obtain ⟨b, hb⟩ := (mem_indexedUnion _ e).mp he
    cases b
    · exact (tenBaseCollision σ).collision e hb u hu v hv huv hcol
    · exact (tenAddedCollision σ q D hD).collision e hb u hu v hv huv hcol

theorem tenGraph_hasBoundedCollision (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, CommonCollision (D j)) :
    HasBoundedCollision (tenGraph σ q D) 15 3 := ⟨tenCollisionData σ q D hD⟩

end SingleTuran.Endpoint
