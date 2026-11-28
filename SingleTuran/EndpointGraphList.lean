/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointGraphs
public import SingleTuran.EndpointGraphsCollision
public import SingleTuran.EndpointCoefficients

/-! # The repeated auxiliary graph list

The five blocks remain symbolic finite types throughout. Repetition is in
the list only; every entry is itself a literal simple four-graph.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

local instance graphListDecidableEqReserveVertex (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance

local instance graphListDecidableEqFourVertex (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

variable {I : Type*} [Fintype I] [DecidableEq I] {L M : ℕ}

def listedGraph (T : SimpleGraph I) (root : I) : AuxiliaryIndex L M → RGraph 4 (Vertex I)
  | Sum.inl _ => graphG1
  | Sum.inr (Sum.inl _) => graphG2
  | Sum.inr (Sum.inr (Sum.inl _)) => graphWminusM
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => graphGT T
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => graphG0 root

theorem listedGraph_commonCollision (T : SimpleGraph I) (root : I) (j : AuxiliaryIndex L M) :
    CommonCollision (listedGraph T root j) := by
  rcases j with j | j | j | j | j
  · exact graphG1_commonCollision
  · exact graphG2_commonCollision
  · exact graphWminusM_commonCollision
  · exact graphGT_commonCollision T
  · exact graphG0_commonCollision root

theorem lagrangian_listedGraph (T : SimpleGraph I) (root other : I) (hne : other ≠ root)
    {i k : I} (hedge : T.Adj i k) (j : AuxiliaryIndex L M) :
    (listedGraph T root j).lagrangian = alpha 4 := by
  letI : Nonempty I := ⟨root⟩
  rcases j with j | j | j | j | j
  · exact lagrangian_graphG1
  · exact lagrangian_graphG2
  · exact lagrangian_graphWminusM other root hne
  · exact lagrangian_graphGT T hedge
  · exact lagrangian_graphG0 root other hne

theorem listedGraph_edges_nonempty (T : SimpleGraph I) (root other : I) (hne : other ≠ root)
    {i k : I} (hedge : T.Adj i k) (j : AuxiliaryIndex L M) :
    (listedGraph T root j).edges.Nonempty := by
  letI : Nonempty I := ⟨root⟩
  rcases j with j | j | j | j | j
  · exact graphG1_edges_nonempty
  · exact graphG2_edges_nonempty
  · exact graphWminusM_edges_nonempty other root hne
  · exact graphGT_edges_nonempty T hedge
  · exact graphG0_edges_nonempty root other hne

theorem polynomial_listedGraph_sum (T : SimpleGraph I) [DecidableRel T.Adj]
    (root : I) (c : CoefficientData L M) (y : FourWeights I) :
    (∑ j, c.value j * (listedGraph T root j).polynomial y.vertexWeight) =
      24*y.weightedPolynomial (T.adjMatrix ℝ) root c.muOne c.muTwo c.gamma c.nu c.beta := by
  simp only [Fintype.sum_sum_type, listedGraph, y.polynomial_graphG1,
    y.polynomial_graphG2, y.polynomial_graphWminusM, y.polynomial_graphGT,
    y.polynomial_graphG0, Fin.sum_univ_one]
  simp only [← sum_mul]
  dsimp [FourWeights.weightedPolynomial, FourWeights.matching, FourWeights.pairedAdjacency,
    FourWeights.rootPolynomial, CoefficientData.muOne, CoefficientData.muTwo,
    CoefficientData.gamma, CoefficientData.nu, CoefficientData.beta]
  ring

theorem reserve_root_has_neighbor (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) :
    ∃ v : ReserveVertex m, (reserveCaterpillar ω m).Adj (reserveRoot m hm) v := by
  refine ⟨Sum.inl (Sum.inr (⟨0, hm⟩, (0 : Fin 14))), ?_⟩
  change (caterpillar ω m).Adj (Sum.inl ⟨0, hm⟩) (Sum.inr (⟨0, hm⟩, (0 : Fin 14)))
  change (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ ∧ 0 < (ω 0).val + 5
  exact ⟨rfl, by omega⟩

theorem lagrangian_reserve_listedGraph (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (j : AuxiliaryIndex L M) :
    (listedGraph (reserveCaterpillar ω m) (reserveRoot m hm) j).lagrangian = alpha 4 := by
  obtain ⟨v, hv⟩ := reserve_root_has_neighbor ω m hm
  exact lagrangian_listedGraph _ _ (Sum.inr (0 : Fin 4))
    (by simp [reserveRoot]) hv j

theorem reserve_listedGraph_edges_nonempty (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (j : AuxiliaryIndex L M) :
    (listedGraph (reserveCaterpillar ω m) (reserveRoot m hm) j).edges.Nonempty := by
  obtain ⟨v, hv⟩ := reserve_root_has_neighbor ω m hm
  exact listedGraph_edges_nonempty _ _ (Sum.inr (0 : Fin 4))
    (by simp [reserveRoot]) hv j

end SingleTuran.Endpoint
