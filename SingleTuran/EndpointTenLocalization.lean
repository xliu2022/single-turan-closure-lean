/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenEuler
public import SingleTuran.EndpointTenCaps
public import SingleTuran.EndpointLocalizationScalars

/-! # Localization at an actual graph maximum

Group Euler identities, the two graph polynomial caps, and cyclic
stability give the mass and deficit assertions of Claim 2.7.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace TenWeights

theorem maximizing_eta_small (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hpairs : (∑ j, w.aux.pairProduct q j) ≤ (w.aux.S/4)^4)
    (hvalue : 1 < w.value σ q D) :
    0 < w.eta σ q D ∧ w.eta σ q D < (1/1000:ℝ) := by
  obtain ⟨hb,ha⟩ := w.positive_parts_of_value_gt_one σ q D hD hpairs hvalue
  have hV : 0 < w.value σ q D := by linarith
  have hη0 : 0 < w.eta σ q D := div_pos ha hV
  have hη1 : w.eta σ q D < 1 := by
    unfold eta
    apply (div_lt_one hV).mpr
    dsimp [value]
    linarith
  have hηadd : w.eta σ q D < w.added q D := by
    unfold eta
    apply (div_lt_iff₀ hV).mpr
    nlinarith only [ha,hvalue]
  obtain ⟨hS,hY,hU,_⟩ := w.maximizing_masses σ q D hw hV
  have hcap := w.added_le_mass_cap q D hD hpairs
  rw [hU,hS,hY] at hcap
  have heq : ((1+w.eta σ q D+(3+w.eta σ q D)+(1+3*w.eta σ q D))/10)^10 =
      ((1+w.eta σ q D)/2)^10 := by congr 1; ring
  rw [heq] at hcap
  exact ⟨hη0, eta_lt_one_thousandth hη1 (hηadd.trans_le hcap)⟩

theorem maximizing_loss_eq (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) (hvalue : 0 < w.value σ q D) :
    w.loss=localizationLoss (w.eta σ q D) w.Y (w.u false) (w.u true) := by
  have ht := (w.maximizing_masses σ q D hw hvalue).2.2.2
  have hp : (∏ i, w.t i)=(1-w.eta σ q D)^5 := by simp_rw [ht]; simp
  rw [loss,hp,localizationLoss]

theorem maximizing_coarse_localization [Nonempty X] (w : TenWeights X I)
    (σ : X ≃ X) (hσ : CyclicPermutation σ) (q : J × Bool ↪ X)
    (hq : ∀ j, q (j,true)=σ (q (j,false))) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hpairs : (∑ j, w.aux.pairProduct q j) ≤ (w.aux.S/4)^4)
    (hvalue : 1 < w.value σ q D) :
    w.aux.deficit σ < 288*(Fintype.card J:ℝ)/(Fintype.card X:ℝ)^4 ∧
    w.eta σ q D < 288*(Fintype.card J:ℝ)/(Fintype.card X:ℝ)^4 ∧
    w.aux.deficit σ < w.aux.height^3/28 := by
  have hV : 0 < w.value σ q D := by linarith
  obtain ⟨hη0,hη⟩ := w.maximizing_eta_small σ q D hw hD hpairs hvalue
  obtain ⟨hS,hY,hU,_⟩ := w.maximizing_masses σ q D hw hV
  have hu := w.positive_u_of_added_pos q D
    (w.positive_parts_of_value_gt_one σ q D hD hpairs hvalue).2
  have hbase := w.base_le_one_sub_loss σ
  rw [w.maximizing_loss_eq σ q D hw hV] at hbase
  have hadd := w.added_le_of_pair_sum q D hD (w.aux.sum_pairProducts_le σ hσ q hq)
  have hn : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hbounds := localization_bounds hη0.le hη.le hS hY hU hu.1 hu.2
    (Nat.cast_nonneg (Fintype.card J)) hn (w.aux.deficit_nonneg σ)
    hbase hadd hvalue (show w.eta σ q D=w.added q D/(w.base σ+w.added q D) from rfl)
  refine ⟨hbounds.1,hbounds.2.2,?_⟩
  by_contra hsmall
  have hlarge : w.aux.height^3/28 ≤ w.aux.deficit σ := le_of_not_gt hsmall
  have haddStrong := w.added_le_of_pair_sum q D hD (w.aux.sum_pairProducts_le_large σ q hq hlarge)
  have hbad := localization_strong_value_le_one hη0.le hη.le hS hY hU hu.1 hu.2
    (w.aux.deficit_nonneg σ) hbase haddStrong
  exact (not_le_of_gt hvalue) hbad

theorem maximizing_coarse_coordinates [Nonempty X] (w : TenWeights X I)
    (σ : X ≃ X) (hσ : CyclicPermutation σ) (q : J × Bool ↪ X)
    (hq : ∀ j, q (j,true)=σ (q (j,false))) (D : J → RGraph 4 (Vertex I))
    (hw : w.IsMaximizing σ q D) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hpairs : (∑ j, w.aux.pairProduct q j) ≤ (w.aux.S/4)^4)
    (hvalue : 1 < w.value σ q D) :
    3 ≤ w.aux.S ∧ w.aux.S ≤ (3001/1000:ℝ) ∧ 1 ≤ w.Y ∧ w.Y ≤ (1003/1000:ℝ) ∧
    ∀ i, w.aux.S/(27*(Fintype.card X:ℝ)) < w.aux.a i ∧
      w.aux.a i ≤ 9*w.aux.S/(4*(Fintype.card X:ℝ)) ∧
      w.aux.S/(27*(Fintype.card X:ℝ)) < w.aux.b i ∧
      w.aux.b i ≤ 9*w.aux.S/(4*(Fintype.card X:ℝ)) := by
  have hV : 0 < w.value σ q D := by linarith
  obtain ⟨hη0,hη⟩ := w.maximizing_eta_small σ q D hw hD hpairs hvalue
  obtain ⟨hS,hY,_,_⟩ := w.maximizing_masses σ q D hw hV
  have hsmall := (w.maximizing_coarse_localization σ hσ q hq D hw hD hpairs hvalue).2.2
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  exact w.aux.small_deficit_coordinates σ hσ (by linarith) hsmall

end TenWeights
end SingleTuran.Endpoint
