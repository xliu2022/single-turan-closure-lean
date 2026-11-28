/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenEstimates
public import SingleTuran.EndpointTenTest

/-! # The endpoint estimates for the specified finite templates

Every graph input to the general ten-graph estimate is discharged here:
the cyclic pairing, the fixed list size, the minimum four-graph
Lagrangians, the exact auxiliary maximum, and the explicit test weighting.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

local instance seedEstimatesReserveDecEq (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance
local instance seedEstimatesVertexDecEq (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

attribute [local irreducible] CoefficientData.muOne CoefficientData.muTwo
  CoefficientData.gamma CoefficientData.nu CoefficientData.beta

theorem seedTenGraph_maximizer_estimates (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) (w : TenWeights (Fin n) (ReserveVertex m))
    (hw : w.IsMaximizing (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm)) :
    w.Estimates (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm)
      ((CoefficientData.one seedL seedM).finitePsi ω m) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (seed_n_pos hn)
  have hn2 : 2 ≤ n := by have hq := seedQ_value; omega
  have hσ := cyclicPermutation_finRotate hn2
  have hD : ∀ j : SeedIndex, (seedListedGraph ω m hm j).lagrangian ≤ alpha 4 :=
    fun j => (lagrangian_seedListedGraph ω m hm j).le
  have hQ : (1000000000:ℝ) ≤ (Fintype.card SeedIndex:ℝ) := by
    rw [card_seedIndex,seedQ_value]
    norm_num
  have hN : 2*(Fintype.card SeedIndex:ℝ) ≤ (Fintype.card (Fin n):ℝ) := by
    rw [card_seedIndex,Fintype.card_fin]
    exact_mod_cast hn
  have hΨ0 := (CoefficientData.one seedL seedM).finitePsi_pos ω m
  have hΨ : (CoefficientData.one seedL seedM).finitePsi ω m ≤ (Fintype.card SeedIndex:ℝ) := by
    rw [card_seedIndex]
    exact CoefficientData.finitePsi_one_le_seedQ ω m hm
  have heq := w.maximizing_value_eq (finRotate n) (seedPairEmbedding n hn)
    (seedListedGraph ω m hm) hw
  have hlower : 1+(CoefficientData.one seedL seedM).finitePsi ω m /
      (4^5*(Fintype.card (Fin n):ℝ)^4) ≤
        w.value (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm) := by
    rw [heq,Fintype.card_fin]
    exact seedTenGraph_lagrangian_lower ω m hm n hn
  have hV : 0 < w.value (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm) := by
    have hnpos : (0:ℝ)<n := by exact_mod_cast seed_n_pos hn
    have hf : 0 < (CoefficientData.one seedL seedM).finitePsi ω m/(4^5*(n:ℝ)^4) :=
      div_pos hΨ0 (by positivity)
    rw [Fintype.card_fin] at hlower
    linarith only [hlower,hf]
  have hY := (w.maximizing_masses (finRotate n) (seedPairEmbedding n hn)
    (seedListedGraph ω m hm) hw hV).2.1
  have hη : 0 ≤ w.eta (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm) :=
    div_nonneg (w.added_nonneg _ _) hV.le
  have hYpos : 0 < w.Y := by linarith only [hY,hη]
  exact w.estimates_at_maximum (finRotate n) hσ (seedPairEmbedding n hn)
    (seedPairEmbedding_successor n hn) (seedListedGraph ω m hm) hD hw hQ hN
    hΨ0 hΨ (w.normalizedSeedValues_sum_le ω hm hYpos) hlower

theorem seedTenGraph_lagrangian_estimate (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) :
    0 ≤ (seedTenGraph ω m hm n hn).lagrangian/alpha 10-1-
        (CoefficientData.one seedL seedM).finitePsi ω m/(4^5*(n:ℝ)^4) ∧
      (seedTenGraph ω m hm n hn).lagrangian/alpha 10-1-
        (CoefficientData.one seedL seedM).finitePsi ω m/(4^5*(n:ℝ)^4) ≤
          (seedQ:ℝ)/(4000*(n:ℝ)^5) := by
  obtain ⟨w,hw,heq⟩ := exists_tenWeights_maximum (finRotate n)
    (seedPairEmbedding n hn) (seedListedGraph ω m hm)
  have hest := seedTenGraph_maximizer_estimates ω m hm n hn w hw
  have herror := TenWeights.Estimates.error_bounds w (finRotate n) (seedPairEmbedding n hn)
    (seedListedGraph ω m hm) hest
  rw [heq] at herror
  simpa only [Fintype.card_fin, card_seedIndex, seedTenGraph, seedListedGraph] using herror

theorem seedTenGraph_maximizer_localization (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2*seedQ ≤ n) (w : TenWeights (Fin n) (ReserveVertex m))
    (hw : w.IsMaximizing (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm)) :
    w.aux.S ∈ Icc (2:ℝ) 4 ∧ w.Y ∈ Icc (1/2:ℝ) 4 ∧
      ∀ j : SeedIndex, (3*(n:ℝ)/w.aux.S)^4*w.aux.pairProduct (seedPairEmbedding n hn) j ∈
        Icc (399/400:ℝ) (401/400:ℝ) := by
  have h := seedTenGraph_maximizer_estimates ω m hm n hn w hw
  refine ⟨⟨by linarith [h.aux_mass.1],h.aux_mass.2⟩,
    ⟨by linarith [h.core_mass.1],h.core_mass.2⟩,?_⟩
  intro j
  have hp := (h.products j).2.le
  rw [Fintype.card_fin] at hp
  have hnpos : (0:ℝ)<n := by exact_mod_cast seed_n_pos hn
  have hSpos : 0 < w.aux.S := by linarith [h.aux_mass.1]
  have heq : (3*(n:ℝ)/w.aux.S)^4*w.aux.pairProduct (seedPairEmbedding n hn) j =
      w.aux.pairProduct (seedPairEmbedding n hn) j/(w.aux.S/(3*(n:ℝ)))^4 := by
    field_simp [hSpos.ne',hnpos.ne']
  rw [heq]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hp
  constructor <;> linarith

end SingleTuran.Endpoint
