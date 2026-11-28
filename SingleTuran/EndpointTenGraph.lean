/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointPairBlocks
public import SingleTuran.EndpointGraphsBasic
public import SingleTuran.SumJoins

/-! # The literal ten-uniform endpoint construction

The base and added families are separate actual ten-graphs. Their edges
are disjoint, as witnessed by the five `t` vertices. The added fibers are
disjoint because their paired four-sets determine their list index.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

abbrev TenVertex (X I : Type*) := Fin 5 ⊕ (Bool ⊕ (AuxVertex X ⊕ Vertex I))

set_option synthInstance.maxSize 1024 in
instance instDecidableEqTenVertex {X I : Type*} [DecidableEq X] [DecidableEq I] :
    DecidableEq (TenVertex X I) :=
  inferInstanceAs (DecidableEq (Fin 5 ⊕ (Bool ⊕ (AuxVertex X ⊕ Vertex I))))

def tenWeight {X I : Type*} (t : Fin 5 → ℝ) (u : Bool → ℝ)
    (x : AuxVertex X → ℝ) (y : Vertex I → ℝ) : TenVertex X I → ℝ :=
  Sum.elim t (Sum.elim u (Sum.elim x y))

theorem tenWeight_coordinates {X I : Type*} (w : TenVertex X I → ℝ) :
    tenWeight (fun i => w (Sum.inl i)) (fun b => w (Sum.inr (Sum.inl b)))
      (fun x => w (Sum.inr (Sum.inr (Sum.inl x))))
      (fun y => w (Sum.inr (Sum.inr (Sum.inr y)))) = w := by
  funext v
  rcases v with i | b | x | y <;> rfl

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem sum_tenWeight (t : Fin 5 → ℝ) (u : Bool → ℝ)
    (x : AuxVertex X → ℝ) (y : Vertex I → ℝ) :
    (∑ v, tenWeight t u x y v) = (∑ i, t i) + (∑ b, u b) + (∑ a, x a) + ∑ b, y b := by
  simp only [tenWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

def threeChoice (σ : X ≃ X) (b : Bool) : RGraph 3 (AuxVertex X) :=
  if b then graphP2 σ else graphP1

def tenBaseFiber (σ : X ≃ X) (b : Bool) : RGraph 10 (TenVertex X I) :=
  sumJoin (singleEdge 5) (sumJoin (oneEdgeOn 1 {b} (by simp))
    (sumJoin (threeChoice σ b) (completeOn 1 (univ : Finset (Vertex I)))))

def tenBaseGraph (σ : X ≃ X) : RGraph 10 (TenVertex X I) := indexedUnion (tenBaseFiber σ)

def tenAddedFiber (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) (j : J) :
    RGraph 10 (TenVertex X I) :=
  sumJoin (oneEdgeOn 0 (∅ : Finset (Fin 5)) card_empty)
    (sumJoin (oneEdgeOn 2 (univ : Finset Bool) (by decide))
      (sumJoin (pairBlockGraph q j) (D j)))

def tenAddedGraph (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) :
    RGraph 10 (TenVertex X I) := indexedUnion (tenAddedFiber q D)

def tenGraph (σ : X ≃ X) (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) :
    RGraph 10 (TenVertex X I) :=
  indexedUnion (fun b : Bool => if b then tenAddedGraph q D else tenBaseGraph σ)

theorem tenBaseFiber_tPart (σ : X ≃ X) (b : Bool) {e : Finset (TenVertex X I)}
    (he : e ∈ (tenBaseFiber σ b).edges) : e.toLeft = univ := by
  have h := (mem_sumJoin.mp he).1
  simpa only [singleEdge_edges, mem_singleton] using h

theorem tenBaseFiber_uPart (σ : X ≃ X) (b : Bool) {e : Finset (TenVertex X I)}
    (he : e ∈ (tenBaseFiber σ b).edges) : e.toRight.toLeft = {b} :=
  mem_oneEdgeOn.mp (mem_sumJoin.mp (mem_sumJoin.mp he).2).1

theorem tenAddedFiber_tPart (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (j : J) {e : Finset (TenVertex X I)} (he : e ∈ (tenAddedFiber q D j).edges) :
    e.toLeft = ∅ := mem_oneEdgeOn.mp (mem_sumJoin.mp he).1

theorem tenAddedFiber_auxPart (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (j : J) {e : Finset (TenVertex X I)} (he : e ∈ (tenAddedFiber q D j).edges) :
    e.toRight.toRight.toLeft = pairBlock q j :=
  (mem_pairBlockGraph q j _).mp (mem_sumJoin.mp (mem_sumJoin.mp (mem_sumJoin.mp he).2).2).1

theorem tenBaseFiber_disjoint (σ : X ≃ X) :
    Pairwise fun b c : Bool => Disjoint (tenBaseFiber (I := I) σ b).edges (tenBaseFiber σ c).edges := by
  intro b c hbc
  apply disjoint_left.mpr
  intro e heb hec
  exact hbc (singleton_injective ((tenBaseFiber_uPart σ b heb).symm.trans (tenBaseFiber_uPart σ c hec)))

theorem tenAddedFiber_disjoint (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) :
    Pairwise fun j k => Disjoint (tenAddedFiber q D j).edges (tenAddedFiber q D k).edges := by
  intro j k hjk
  apply disjoint_left.mpr
  intro e hej hek
  exact hjk (pairBlock_injective q ((tenAddedFiber_auxPart q D j hej).symm.trans
    (tenAddedFiber_auxPart q D k hek)))

theorem tenBase_added_disjoint (σ : X ≃ X) (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) :
    Disjoint (tenBaseGraph σ).edges (tenAddedGraph q D).edges := by
  apply disjoint_left.mpr
  intro e heb hea
  obtain ⟨b, hb⟩ := (mem_indexedUnion _ e).mp heb
  obtain ⟨j, hj⟩ := (mem_indexedUnion _ e).mp hea
  have hbad : (univ : Finset (Fin 5)) = ∅ :=
    (tenBaseFiber_tPart σ b hb).symm.trans (tenAddedFiber_tPart q D j hj)
  have hmem : (0 : Fin 5) ∈ (∅ : Finset (Fin 5)) := hbad ▸ mem_univ (0 : Fin 5)
  simpa using hmem

theorem tenGraph_family_disjoint (σ : X ≃ X) (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) :
    Pairwise fun b c : Bool => Disjoint
      (if b then tenAddedGraph q D else tenBaseGraph σ).edges
      (if c then tenAddedGraph q D else tenBaseGraph σ).edges := by
  intro b c hbc
  cases b <;> cases c
  · exact False.elim (hbc rfl)
  · exact tenBase_added_disjoint σ q D
  · exact (tenBase_added_disjoint σ q D).symm
  · exact False.elim (hbc rfl)

theorem polynomial_tenGraph_eq_add (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (w : TenVertex X I → ℝ) :
    (tenGraph σ q D).polynomial w =
      (tenBaseGraph σ).polynomial w + (tenAddedGraph q D).polynomial w := by
  rw [tenGraph, polynomial_indexedUnion _ (tenGraph_family_disjoint σ q D)]
  simp [Fintype.sum_bool, add_comm]

theorem polynomial_oneEdgeOn {V : Type*} [DecidableEq V] (r : ℕ) (s : Finset V)
    (hs : s.card = r) (w : V → ℝ) :
    (oneEdgeOn r s hs).polynomial w = (r.factorial : ℝ) * ∏ v ∈ s, w v := by
  simp [RGraph.polynomial, oneEdgeOn]

theorem polynomial_singleEdge (r : ℕ) (w : Fin r → ℝ) :
    (singleEdge r).polynomial w = (r.factorial : ℝ) * ∏ v, w v := by
  simp [RGraph.polynomial, singleEdge_edges]

theorem polynomial_tenBaseFiber (σ : X ≃ X) (b : Bool)
    (t : Fin 5 → ℝ) (u : Bool → ℝ) (x : AuxVertex X → ℝ) (y : Vertex I → ℝ) :
    (tenBaseFiber σ b).polynomial (tenWeight t u x y) =
      ((10).factorial : ℝ)/6 * (∏ i, t i) * (∑ v, y v) * u b * (threeChoice σ b).polynomial x := by
  rw [tenBaseFiber, polynomial_sumJoin, polynomial_sumJoin, polynomial_sumJoin,
    polynomial_singleEdge, polynomial_oneEdgeOn, polynomial_completeOn_one]
  simp only [tenWeight, Sum.elim_inl, Sum.elim_inr, prod_singleton]
  norm_num [Nat.choose]
  ring

theorem polynomial_tenBaseGraph (σ : X ≃ X)
    (t : Fin 5 → ℝ) (u : Bool → ℝ) (x : AuxVertex X → ℝ) (y : Vertex I → ℝ) :
    (tenBaseGraph σ).polynomial (tenWeight t u x y) =
      ((10).factorial : ℝ)/6 * (∏ i, t i) * (∑ v, y v) *
        (u false*(graphP1 (I := X)).polynomial x + u true*(graphP2 σ).polynomial x) := by
  rw [tenBaseGraph, polynomial_indexedUnion _ (tenBaseFiber_disjoint σ)]
  simp only [polynomial_tenBaseFiber, Fintype.sum_bool, threeChoice, Bool.false_eq_true,
    ↓reduceIte]
  ring

theorem polynomial_tenAddedFiber (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) (j : J)
    (t : Fin 5 → ℝ) (u : Bool → ℝ) (x : AuxVertex X → ℝ) (y : Vertex I → ℝ) :
    (tenAddedFiber q D j).polynomial (tenWeight t u x y) =
      ((10).factorial : ℝ)/24 * u false*u true*(∏ v ∈ pairBlock q j, x v)*(D j).polynomial y := by
  rw [tenAddedFiber, polynomial_sumJoin, polynomial_sumJoin, polynomial_sumJoin,
    polynomial_oneEdgeOn, polynomial_oneEdgeOn, polynomial_pairBlockGraph]
  simp only [tenWeight, Sum.elim_inl, Sum.elim_inr, prod_empty, Fintype.prod_bool]
  norm_num [Nat.choose]
  ring

theorem polynomial_tenAddedGraph (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (t : Fin 5 → ℝ) (u : Bool → ℝ) (x : AuxVertex X → ℝ) (y : Vertex I → ℝ) :
    (tenAddedGraph q D).polynomial (tenWeight t u x y) =
      ((10).factorial : ℝ)/24 * u false*u true*
        ∑ j, (∏ v ∈ pairBlock q j, x v)*(D j).polynomial y := by
  rw [tenAddedGraph, polynomial_indexedUnion _ (tenAddedFiber_disjoint q D)]
  simp only [polynomial_tenAddedFiber, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end SingleTuran.Endpoint
