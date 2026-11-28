/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointGraphsGadgets
public import SingleTuran.EndpointGraphsRooted
public import SingleTuran.EndpointStability
public import SingleTuran.InitialGap
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! # Exact auxiliary-graph polynomials and their minimum Lagrangians

This is the literal-graph interface to the scalar endpoint estimates.
Every polynomial identity is valid for arbitrary real coordinates. The
minimum-Lagrangian statements retain the nonemptiness hypotheses actually
needed by the matching deletion, graph term, and root term.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace FourWeights

def vertexWeight (y : FourWeights I) : Vertex I → ℝ := weight y.a y.b y.c y.d

theorem vertexWeight_nonneg (y : FourWeights I) : ∀ v, 0 ≤ y.vertexWeight v := by
  rintro ((i | i) | (i | i))
  · exact y.a_nonneg i
  · exact y.b_nonneg i
  · exact y.c_nonneg i
  · exact y.d_nonneg i

theorem sum_vertexWeight (y : FourWeights I) : (∑ v, y.vertexWeight v) = 4 := by
  rw [vertexWeight, sum_weight]
  exact y.total

theorem polynomial_graphG1 (y : FourWeights I) :
    (Endpoint.graphG1 (I := I)).polynomial y.vertexWeight = 24*y.G1 :=
  Endpoint.polynomial_graphG1 y.a y.b y.c y.d

theorem polynomial_graphG2 (y : FourWeights I) :
    (Endpoint.graphG2 (I := I)).polynomial y.vertexWeight = 24*y.G2 :=
  Endpoint.polynomial_graphG2 y.a y.b y.c y.d

theorem polynomial_graphW (y : FourWeights I) :
    (Endpoint.graphW (I := I)).polynomial y.vertexWeight = 24*y.W :=
  Endpoint.polynomial_graphW y.a y.b y.c y.d

theorem polynomial_graphM (y : FourWeights I) :
    (Endpoint.graphM (I := I)).polynomial y.vertexWeight =
      24*∑ i, y.a i*y.b i*y.c i*y.d i :=
  Endpoint.polynomial_graphM y.a y.b y.c y.d

theorem polynomial_graphWminusM (y : FourWeights I) :
    (Endpoint.graphWminusM (I := I)).polynomial y.vertexWeight =
      24*(y.W - ∑ i, y.a i*y.b i*y.c i*y.d i) :=
  Endpoint.polynomial_graphWminusM y.a y.b y.c y.d

theorem polynomial_graphGT (y : FourWeights I) (T : SimpleGraph I)
    [DecidableRel T.Adj] :
    (Endpoint.graphGT T).polynomial y.vertexWeight =
      24*((fun i => y.a i*y.b i) ⬝ᵥ (T.adjMatrix ℝ *ᵥ (fun i => y.c i*y.d i))) := by
  rw [vertexWeight, Endpoint.polynomial_graphGT, T.dotProduct_mulVec_adjMatrix]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : T.Adj i j <;> simp [h, mul_assoc]

theorem polynomial_graphG0 (y : FourWeights I) (root : I) :
    (Endpoint.graphG0 root).polynomial y.vertexWeight =
      24*(y.a root*y.b root*(y.C*y.D) + y.c root*y.d root*(y.A*y.B) -
        2*(y.a root*y.b root*y.c root*y.d root)) :=
  Endpoint.polynomial_graphG0 root y.a y.b y.c y.d

end FourWeights

theorem weight_coordinates (x : Vertex I → ℝ) :
    weight (fun i => x (aVertex i)) (fun i => x (bVertex i))
      (fun i => x (cVertex i)) (fun i => x (dVertex i)) = x := by
  funext v
  rcases v with ((i | i) | (i | i)) <;> rfl

def fourWeightsOfSimplex (x : Vertex I → ℝ) (hx : x ∈ probabilitySimplex (Vertex I)) :
    FourWeights I where
  a i := 4*x (aVertex i)
  b i := 4*x (bVertex i)
  c i := 4*x (cVertex i)
  d i := 4*x (dVertex i)
  a_nonneg i := mul_nonneg (by norm_num) (hx.1 _)
  b_nonneg i := mul_nonneg (by norm_num) (hx.1 _)
  c_nonneg i := mul_nonneg (by norm_num) (hx.1 _)
  d_nonneg i := mul_nonneg (by norm_num) (hx.1 _)
  total := by
    rw [← sum_weight]
    have hfun := weight_coordinates (fun v => 4*x v)
    rw [hfun, ← mul_sum, hx.2]
    ring

theorem vertexWeight_fourWeightsOfSimplex (x : Vertex I → ℝ)
    (hx : x ∈ probabilitySimplex (Vertex I)) :
    (fourWeightsOfSimplex x hx).vertexWeight = fun v => 4*x v :=
  weight_coordinates (fun v => 4*x v)

theorem lagrangian_le_alpha_four [Nonempty I] (H : RGraph 4 (Vertex I))
    (h : ∀ y : FourWeights I, H.polynomial y.vertexWeight ≤ 24) : H.lagrangian ≤ alpha 4 := by
  apply H.lagrangian_le
  intro x hx
  have hy := h (fourWeightsOfSimplex x hx)
  rw [vertexWeight_fourWeightsOfSimplex, H.polynomial_mul] at hy
  norm_num [alpha] at *
  linarith

theorem alpha_four_le_lagrangian_of_nonempty (H : RGraph 4 (Vertex I))
    (hH : H.edges.Nonempty) : alpha 4 ≤ H.lagrangian := by
  obtain ⟨e, he⟩ := hH
  exact (alpha_le_lagrangian_singleEdge (by norm_num : 0 < 4)).trans
    (singleEdgeHom he).lagrangian_le

theorem graphG1_edges_nonempty [Nonempty I] : (graphG1 (I := I)).edges.Nonempty := by
  let i : I := Classical.choice inferInstance
  exact ⟨g1Edge (i, i, i, i), mem_image.mpr ⟨(i, i, i, i), mem_univ _, rfl⟩⟩

theorem graphG2_edges_nonempty [Nonempty I] : (graphG2 (I := I)).edges.Nonempty := by
  obtain ⟨e, he⟩ := graphG1_edges_nonempty (I := I)
  exact ⟨e.image halfSwap, mem_image.mpr ⟨e, he, rfl⟩⟩

theorem graphW_edges_nonempty [Nonempty I] : (graphW (I := I)).edges.Nonempty := by
  let i : I := Classical.choice inferInstance
  exact ⟨quartet (i, i, i, i), (quartet_mem_fourPartite _ _).mpr (mem_univ _)⟩

theorem lagrangian_graphG1 [Nonempty I] : (graphG1 (I := I)).lagrangian = alpha 4 := by
  apply le_antisymm _ (alpha_four_le_lagrangian_of_nonempty _ graphG1_edges_nonempty)
  apply lagrangian_le_alpha_four
  intro y
  rw [y.polynomial_graphG1]
  linarith [y.G1_le_one]

theorem lagrangian_graphG2 [Nonempty I] : (graphG2 (I := I)).lagrangian = alpha 4 := by
  apply le_antisymm _ (alpha_four_le_lagrangian_of_nonempty _ graphG2_edges_nonempty)
  apply lagrangian_le_alpha_four
  intro y
  rw [y.polynomial_graphG2]
  linarith [y.G2_le_one]

theorem lagrangian_graphW [Nonempty I] : (graphW (I := I)).lagrangian = alpha 4 := by
  apply le_antisymm _ (alpha_four_le_lagrangian_of_nonempty _ graphW_edges_nonempty)
  apply lagrangian_le_alpha_four
  intro y
  rw [y.polynomial_graphW]
  linarith [y.W_le_one]

theorem lagrangian_subgraphW [Nonempty I] (H : RGraph 4 (Vertex I))
    (hsub : H.edges ⊆ (graphW (I := I)).edges) (hne : H.edges.Nonempty) :
    H.lagrangian = alpha 4 := by
  apply le_antisymm _ (alpha_four_le_lagrangian_of_nonempty H hne)
  exact (RGraph.lagrangian_mono hsub).trans_eq lagrangian_graphW

theorem graphWminusM_edges_nonempty (i j : I) (hij : i ≠ j) :
    (graphWminusM (I := I)).edges.Nonempty := by
  refine ⟨quartet (i, i, j, j), (quartet_mem_fourPartite _ _).mpr ?_⟩
  apply mem_sdiff.mpr
  refine ⟨mem_univ _, ?_⟩
  intro h
  obtain ⟨k, hk, heq⟩ := mem_image.mp h
  have hki : k = i := congrArg Prod.fst heq
  have hkj : k = j := congrArg (fun q : Quad I => q.2.2.1) heq
  exact hij (hki.symm.trans hkj)

theorem lagrangian_graphWminusM (i j : I) (hij : i ≠ j) :
    (graphWminusM (I := I)).lagrangian = alpha 4 := by
  letI : Nonempty I := ⟨i⟩
  exact lagrangian_subgraphW _ (fourPartite_mono (subset_univ _))
    (graphWminusM_edges_nonempty i j hij)

theorem graphGT_edges_nonempty (T : SimpleGraph I) {i j : I} (hij : T.Adj i j) :
    (graphGT T).edges.Nonempty := by
  classical
  refine ⟨quartet (pairedQuad (i, j)), (quartet_mem_fourPartite _ _).mpr ?_⟩
  exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩

theorem lagrangian_graphGT (T : SimpleGraph I) {i j : I} (hij : T.Adj i j) :
    (graphGT T).lagrangian = alpha 4 := by
  letI : Nonempty I := ⟨i⟩
  exact lagrangian_subgraphW _ (graphGT_subgraph T) (graphGT_edges_nonempty T hij)

theorem graphG0_edges_nonempty (root other : I) (hne : other ≠ root) :
    (graphG0 root).edges.Nonempty := by
  refine ⟨quartet (rootLeftQuad root (other, root)), (quartet_mem_fourPartite _ _).mpr ?_⟩
  apply mem_union_left
  apply mem_image.mpr
  refine ⟨(other, root), ?_, rfl⟩
  simp [rootPairIndices, hne]

theorem lagrangian_graphG0 (root other : I) (hne : other ≠ root) :
    (graphG0 root).lagrangian = alpha 4 := by
  letI : Nonempty I := ⟨root⟩
  exact lagrangian_subgraphW _ (graphG0_subgraph root) (graphG0_edges_nonempty root other hne)

end SingleTuran.Endpoint
