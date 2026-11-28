/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.JoinPolynomials
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Literal four-class graphs in the endpoint construction

The vertex type consists of four disjoint labeled copies of an arbitrary
finite index type. All graph polynomials here use `RGraph.polynomial`, which
includes the factor `4! = 24`. Thus they are 24 times the unnormalized edge
polynomials displayed in Section 2.2 of the endpoint source.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

abbrev Vertex (I : Type*) := (I ⊕ I) ⊕ (I ⊕ I)

def aVertex {I : Type*} (i : I) : Vertex I := Sum.inl (Sum.inl i)
def bVertex {I : Type*} (i : I) : Vertex I := Sum.inl (Sum.inr i)
def cVertex {I : Type*} (i : I) : Vertex I := Sum.inr (Sum.inl i)
def dVertex {I : Type*} (i : I) : Vertex I := Sum.inr (Sum.inr i)

def weight {I : Type*} (a b c d : I → ℝ) : Vertex I → ℝ :=
  Sum.elim (Sum.elim a b) (Sum.elim c d)

@[simp] theorem weight_a {I : Type*} (a b c d : I → ℝ) (i : I) :
    weight a b c d (aVertex i) = a i := rfl
@[simp] theorem weight_b {I : Type*} (a b c d : I → ℝ) (i : I) :
    weight a b c d (bVertex i) = b i := rfl
@[simp] theorem weight_c {I : Type*} (a b c d : I → ℝ) (i : I) :
    weight a b c d (cVertex i) = c i := rfl
@[simp] theorem weight_d {I : Type*} (a b c d : I → ℝ) (i : I) :
    weight a b c d (dVertex i) = d i := rfl

theorem sum_weight {I : Type*} [Fintype I] (a b c d : I → ℝ) :
    (∑ v, weight a b c d v) = (∑ i, a i) + (∑ i, b i) +
      (∑ i, c i) + (∑ i, d i) := by
  simp only [weight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Quad (I : Type*) := I × I × I × I

def quartet (q : Quad I) : Finset (Vertex I) :=
  {aVertex q.1, bVertex q.2.1, cVertex q.2.2.1, dVertex q.2.2.2}

@[simp] theorem mem_quartet_a (i : I) (q : Quad I) :
    aVertex i ∈ quartet q ↔ i = q.1 := by
  simp [quartet, aVertex, bVertex, cVertex, dVertex]
@[simp] theorem mem_quartet_b (i : I) (q : Quad I) :
    bVertex i ∈ quartet q ↔ i = q.2.1 := by
  simp [quartet, aVertex, bVertex, cVertex, dVertex]
@[simp] theorem mem_quartet_c (i : I) (q : Quad I) :
    cVertex i ∈ quartet q ↔ i = q.2.2.1 := by
  simp [quartet, aVertex, bVertex, cVertex, dVertex]
@[simp] theorem mem_quartet_d (i : I) (q : Quad I) :
    dVertex i ∈ quartet q ↔ i = q.2.2.2 := by
  simp [quartet, aVertex, bVertex, cVertex, dVertex]

@[simp] theorem quartet_card (q : Quad I) : (quartet q).card = 4 := by
  simp [quartet, aVertex, bVertex, cVertex, dVertex]

theorem quartet_injective : Function.Injective (quartet (I := I)) := by
  intro p q hpq
  have ha : p.1 = q.1 := (mem_quartet_a p.1 q).mp (hpq ▸ (mem_quartet_a p.1 p).mpr rfl)
  have hb : p.2.1 = q.2.1 := (mem_quartet_b p.2.1 q).mp
    (hpq ▸ (mem_quartet_b p.2.1 p).mpr rfl)
  have hc : p.2.2.1 = q.2.2.1 := (mem_quartet_c p.2.2.1 q).mp
    (hpq ▸ (mem_quartet_c p.2.2.1 p).mpr rfl)
  have hd : p.2.2.2 = q.2.2.2 := (mem_quartet_d p.2.2.2 q).mp
    (hpq ▸ (mem_quartet_d p.2.2.2 p).mpr rfl)
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

@[simp] theorem prod_quartet (a b c d : I → ℝ) (q : Quad I) :
    (∏ v ∈ quartet q, weight a b c d v) =
      a q.1 * b q.2.1 * c q.2.2.1 * d q.2.2.2 := by
  simp [quartet, aVertex, bVertex, cVertex, dVertex, weight, mul_assoc]

/-- A literal simple four-partite graph on any selected quadruples. -/
def fourPartite (S : Finset (Quad I)) : RGraph 4 (Vertex I) where
  edges := S.image quartet
  uniform := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    exact quartet_card q

@[simp] theorem quartet_mem_fourPartite (S : Finset (Quad I)) (q : Quad I) :
    quartet q ∈ (fourPartite S).edges ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := mem_image.mp h
    exact quartet_injective hpq ▸ hp
  · intro hq
    exact mem_image.mpr ⟨q, hq, rfl⟩

theorem polynomial_fourPartite (S : Finset (Quad I)) (a b c d : I → ℝ) :
    (fourPartite S).polynomial (weight a b c d) =
      24 * ∑ q ∈ S, a q.1 * b q.2.1 * c q.2.2.1 * d q.2.2.2 := by
  unfold RGraph.polynomial fourPartite
  rw [sum_image quartet_injective.injOn]
  simp only [prod_quartet]
  norm_num

theorem fourPartite_mono {S T : Finset (Quad I)} (h : S ⊆ T) :
    (fourPartite S).edges ⊆ (fourPartite T).edges := image_subset_image h

/-- The complete four-partite four-graph `W`. -/
def graphW : RGraph 4 (Vertex I) := fourPartite univ

theorem polynomial_graphW (a b c d : I → ℝ) :
    (graphW (I := I)).polynomial (weight a b c d) =
      24 * ((∑ i, a i) * (∑ i, b i) * (∑ i, c i) * (∑ i, d i)) := by
  rw [graphW, polynomial_fourPartite]
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul]

/-- The matching with one edge for each common index. -/
def graphM : RGraph 4 (Vertex I) :=
  fourPartite (univ.image (fun i : I => (i, i, i, i)))

theorem polynomial_graphM (a b c d : I → ℝ) :
    (graphM (I := I)).polynomial (weight a b c d) =
      24 * ∑ i, a i * b i * c i * d i := by
  have hinj : Function.Injective (fun i : I => (i, i, i, i)) := by
    intro i j hij
    exact congrArg Prod.fst hij
  rw [graphM, polynomial_fourPartite, sum_image hinj.injOn]

/-- The complete four-partite graph with the matching edges deleted. -/
def graphWminusM : RGraph 4 (Vertex I) :=
  fourPartite (univ \ univ.image (fun i : I => (i, i, i, i)))

theorem graphWminusM_edges : (graphWminusM (I := I)).edges =
    (graphW (I := I)).edges \ (graphM (I := I)).edges := by
  exact image_sdiff _ _ quartet_injective

theorem polynomial_graphWminusM (a b c d : I → ℝ) :
    (graphWminusM (I := I)).polynomial (weight a b c d) =
      24 * (((∑ i, a i) * (∑ i, b i) * (∑ i, c i) * (∑ i, d i)) -
        ∑ i, a i * b i * c i * d i) := by
  have hsub : (graphM (I := I)).edges ⊆ (graphW (I := I)).edges :=
    fourPartite_mono (subset_univ _)
  have hpoly : (graphWminusM (I := I)).polynomial (weight a b c d) =
      (graphW (I := I)).polynomial (weight a b c d) -
        (graphM (I := I)).polynomial (weight a b c d) := by
    unfold RGraph.polynomial
    rw [graphWminusM_edges, sum_sdiff_eq_sub hsub]
    ring
  rw [hpoly, polynomial_graphW, polynomial_graphM]
  ring

end SingleTuran.Endpoint
