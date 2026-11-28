/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointThreeGraphs
public import SingleTuran.EndpointCyclicWeights
public import SingleTuran.InitialGap

/-! # The actual auxiliary three-graphs have minimum Lagrangian -/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace AuxWeights

def vertexWeight (y : AuxWeights I) : AuxVertex I → ℝ := auxWeight y.a y.b y.d0 y.d

theorem vertexWeight_nonneg (y : AuxWeights I) : ∀ v, 0 ≤ y.vertexWeight v := by
  rintro ((i | i) | b)
  · exact y.a_nonneg i
  · exact y.b_nonneg i
  · cases b
    · exact y.d0_nonneg
    · exact y.d_nonneg

theorem sum_vertexWeight (y : AuxWeights I) : (∑ v, y.vertexWeight v) = y.S := by
  simp only [vertexWeight, auxWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, S, A, B]
  ring

theorem polynomial_graphP1 (y : AuxWeights I) :
    (Endpoint.graphP1 (I := I)).polynomial y.vertexWeight = 6*y.P1 :=
  Endpoint.polynomial_graphP1 y.a y.b y.d0 y.d

theorem polynomial_graphP2 (y : AuxWeights I) (σ : I ≃ I) :
    (Endpoint.graphP2 σ).polynomial y.vertexWeight = 6*y.P2 σ :=
  Endpoint.polynomial_graphP2 σ y.a y.b y.d0 y.d

end AuxWeights

def auxWeightsOfSimplex (x : AuxVertex I → ℝ) (hx : x ∈ probabilitySimplex (AuxVertex I)) :
    AuxWeights I where
  a i := x (auxX i)
  b i := x (auxY i)
  d0 := x auxZ0
  d := x auxZ
  a_nonneg i := hx.1 _
  b_nonneg i := hx.1 _
  d0_nonneg := hx.1 _
  d_nonneg := hx.1 _

theorem vertexWeight_auxWeightsOfSimplex (x : AuxVertex I → ℝ)
    (hx : x ∈ probabilitySimplex (AuxVertex I)) :
    (auxWeightsOfSimplex x hx).vertexWeight = x := by
  funext v
  rcases v with ((i | i) | b)
  · rfl
  · rfl
  · cases b <;> rfl

theorem mass_auxWeightsOfSimplex (x : AuxVertex I → ℝ)
    (hx : x ∈ probabilitySimplex (AuxVertex I)) : (auxWeightsOfSimplex x hx).S = 1 := by
  rw [← AuxWeights.sum_vertexWeight, vertexWeight_auxWeightsOfSimplex]
  exact hx.2

theorem graphP1_edges_nonempty [Nonempty I] : (graphP1 (I := I)).edges.Nonempty := by
  let i : I := Classical.choice inferInstance
  refine ⟨{auxX i, auxY i, auxZ}, (mem_indexedUnion _ _).mpr ⟨i, ?_⟩⟩
  apply mem_p1Fiber.mpr
  exact ⟨auxY i, by simp [p1Middle], auxZ, by simp [p1Right], rfl⟩

theorem graphP2_edges_nonempty [Nonempty I] (σ : I ≃ I) : (graphP2 σ).edges.Nonempty := by
  obtain ⟨e, he⟩ := graphP1_edges_nonempty (I := I)
  exact ⟨e.image (auxTurn σ), mem_image.mpr ⟨e, he, rfl⟩⟩

theorem lagrangian_graphP1 [Nonempty I] : (graphP1 (I := I)).lagrangian = alpha 3 := by
  apply le_antisymm
  · apply RGraph.lagrangian_le
    intro x hx
    let y := auxWeightsOfSimplex x hx
    have hcap := y.P1_le_cubic
    have hmass : y.S = 1 := mass_auxWeightsOfSimplex x hx
    have hpoly := y.polynomial_graphP1
    rw [vertexWeight_auxWeightsOfSimplex] at hpoly
    rw [hpoly]
    rw [hmass] at hcap
    norm_num [alpha] at *
    linarith
  · obtain ⟨e, he⟩ := graphP1_edges_nonempty (I := I)
    exact (alpha_le_lagrangian_singleEdge (by norm_num : 0 < 3)).trans (singleEdgeHom he).lagrangian_le

theorem lagrangian_graphP2 [Nonempty I] (σ : I ≃ I) : (graphP2 σ).lagrangian = alpha 3 := by
  apply le_antisymm
  · apply RGraph.lagrangian_le
    intro x hx
    let y := auxWeightsOfSimplex x hx
    have hcap := y.P2_le_cubic σ
    have hmass : y.S = 1 := mass_auxWeightsOfSimplex x hx
    have hpoly := y.polynomial_graphP2 σ
    rw [vertexWeight_auxWeightsOfSimplex] at hpoly
    rw [hpoly]
    rw [hmass] at hcap
    norm_num [alpha] at *
    linarith
  · obtain ⟨e, he⟩ := graphP2_edges_nonempty (I := I) σ
    exact (alpha_le_lagrangian_singleEdge (by norm_num : 0 < 3)).trans (singleEdgeHom he).lagrangian_le

end SingleTuran.Endpoint
