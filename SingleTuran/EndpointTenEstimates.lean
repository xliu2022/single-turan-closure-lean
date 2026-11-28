/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenLocalization
public import SingleTuran.EndpointTenNormalized
public import SingleTuran.EndpointPairCap
public import SingleTuran.EndpointDeficitRefinement
public import SingleTuran.EndpointCoordinateRefinement

/-! # Proposition 2.5 for the actual ten-uniform graph

The four-graph Lagrangian bounds, their normalized sum bound, and a test
weighting lower bound are the only graph inputs. The mass localization,
refined deficit, paired-product control, and final asymptotic error are
then derived for every actual maximizing weighting.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {X I J : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace TenWeights

structure Estimates (w : TenWeights X I) (σ : X ≃ X) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (Ψ : ℝ) : Prop where
  aux_mass : w.aux.S ∈ Set.Icc 3 4
  core_mass : w.Y ∈ Set.Icc 1 4
  deficit : w.aux.deficit σ ≤ 65*(Fintype.card J : ℝ)/(Fintype.card X : ℝ)^5
  coordinates : ∀ i,
    w.aux.a i ≤ (11/10 : ℝ)*w.aux.S/(3*(Fintype.card X : ℝ)) ∧
    w.aux.b i ≤ (11/10 : ℝ)*w.aux.S/(3*(Fintype.card X : ℝ))
  products : ∀ j,
    |w.aux.pairProduct q j/(w.aux.S/(3*(Fintype.card X : ℝ)))^4-1| ≤
        130*Real.sqrt (Fintype.card J : ℝ)/(Fintype.card X : ℝ) ∧
      |w.aux.pairProduct q j/(w.aux.S/(3*(Fintype.card X : ℝ)))^4-1| < (1/400 : ℝ)
  lower : 1+Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤ w.value σ q D
  upper : w.value σ q D ≤ 1+Ψ/(4^5*(Fintype.card X : ℝ)^4)+
    (Fintype.card J : ℝ)/(4000*(Fintype.card X : ℝ)^5)

theorem estimates_at_maximum [Nonempty X] (w : TenWeights X I) (σ : X ≃ X)
    (hσ : CyclicPermutation σ) (q : J × Bool ↪ X)
    (hq : ∀ j, q (j,true)=σ (q (j,false)))
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hw : w.IsMaximizing σ q D)
    (hQ : (1000000000 : ℝ) ≤ (Fintype.card J : ℝ))
    (hn : 2*(Fintype.card J : ℝ) ≤ (Fintype.card X : ℝ))
    {Ψ : ℝ} (hΨpos : 0 < Ψ) (hΨ : Ψ ≤ (Fintype.card J : ℝ))
    (hsum : (∑ j, w.normalizedFourValue (D j)) ≤ Ψ)
    (hlower : 1+Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤ w.value σ q D) :
    w.Estimates σ q D Ψ := by
  have hnpos : (0 : ℝ) < Fintype.card X := by linarith
  have hnreal : (2 : ℝ) ≤ Fintype.card X := by linarith
  have hncard : 2 ≤ Fintype.card X := by exact_mod_cast hnreal
  have hvalue : 1 < w.value σ q D := by
    have ht : 0 < Ψ/(4^5*(Fintype.card X : ℝ)^4) := div_pos hΨpos (by positivity)
    linarith
  have hV : 0 < w.value σ q D := by linarith
  have hpairs := w.aux.sum_pairProducts_le_quarter_mass q
  obtain ⟨hη0,hη⟩ := w.maximizing_eta_small σ q D hw hD hpairs hvalue
  obtain ⟨hS,hY,hU,ht⟩ := w.maximizing_masses σ q D hw hV
  have hu := w.positive_u_of_added_pos q D
    (w.positive_parts_of_value_gt_one σ q D hD hpairs hvalue).2
  have hloc := w.maximizing_coarse_localization σ hσ q hq D hw hD hpairs hvalue
  have hcoords := w.maximizing_coarse_coordinates σ hσ q hq D hw hD hpairs hvalue
  have hSlo := hcoords.1
  have hYlo := hcoords.2.2.1
  have hYpos : 0 < w.Y := by linarith
  have hloss := w.maximizing_loss_eq σ q D hw hV
  have hcoarse_nonneg : 0 ≤ 9*w.aux.S/(4*(Fintype.card X : ℝ)) := by positivity
  have hcoarse_center : w.aux.S/(3*(Fintype.card X : ℝ)) ≤
      9*w.aux.S/(4*(Fintype.card X : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (show (1/3 : ℝ) ≤ 9/4 by norm_num)
      (div_nonneg w.aux.S_nonneg hnpos.le)
    convert h using 1 <;> ring
  have ha : ∀ i, w.aux.a i ≤ 9*w.aux.S/(4*(Fintype.card X : ℝ)) :=
    fun i => (hcoords.2.2.2.2 i).2.1
  have hb : ∀ i, w.aux.b i ≤ 9*w.aux.S/(4*(Fintype.card X : ℝ)) :=
    fun i => (hcoords.2.2.2.2 i).2.2.2
  have haddcap := w.added_le_normalized_sum hYpos q D hD
    (fun j => w.pairProduct_le_pow q hcoarse_nonneg ha hb j)
    (pow_nonneg hcoarse_nonneg 4) hsum
  have haddlower : Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤ w.added q D := by
    have ht := hlower
    change 1+Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤ w.base σ+w.added q D at ht
    linarith [w.base_le_one σ]
  have hclower := localizationLoss_gt_from_added hη0.le hη.le hS hY hU hu.1 hu.2
    hnpos hΨpos haddlower haddcap
  have hcoarse := w.value_le_normalized_cauchy σ hσ hSlo hncard hloc.2.2 hYpos q D hD
    hcoarse_nonneg hcoarse_center ha hb hsum
  rw [hloss] at hcoarse
  have hcoarse_upper := localization_coarse_value_upper hη0.le hη.le hS hY hU hu.1 hu.2
    (Nat.cast_nonneg (Fintype.card J)) hnpos (w.aux.deficit_nonneg σ)
    hloc.2.1.le hΨpos.le hΨ hcoarse
  have hdeficit := coarse_deficit_feedback hQ hn (w.aux.deficit_nonneg σ)
    hclower hlower hcoarse_upper
  have hrefined_coords := w.aux.refined_coordinate_upper σ hσ hSlo hloc.2.2 hQ hn hdeficit
  have hrefined_products := w.aux.refined_pairProduct_relative σ hσ hSlo hloc.2.2 hQ hn hdeficit q
  have hrefined_nonneg : 0 ≤ (11/10 : ℝ)*w.aux.S/(3*(Fintype.card X : ℝ)) := by positivity
  have hrefined_center : w.aux.S/(3*(Fintype.card X : ℝ)) ≤
      (11/10 : ℝ)*w.aux.S/(3*(Fintype.card X : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 11/10 by norm_num)
      (show 0 ≤ w.aux.S/(3*(Fintype.card X : ℝ)) by positivity)
    convert h using 1 <;> ring
  have hrefined := w.value_le_normalized_cauchy σ hσ hSlo hncard hloc.2.2 hYpos q D hD
    hrefined_nonneg hrefined_center (fun i => (hrefined_coords i).1)
    (fun i => (hrefined_coords i).2) hsum
  rw [hloss] at hrefined
  have hrefined_upper := localization_refined_value_upper hη0.le hη.le hS hY hU hu.1 hu.2
    (Nat.cast_nonneg (Fintype.card J)) hnpos (w.aux.deficit_nonneg σ)
    hloc.2.1.le hΨpos.le hΨ hrefined
  have hupper := refined_asymptotic_upper hQ hn (w.aux.deficit_nonneg σ)
    (show 0 ≤ localizationLoss (w.eta σ q D) w.Y (w.u false) (w.u true) by linarith)
    (localizationLoss_le_half hη0.le hη.le hY hU) hrefined_upper
  exact {
    aux_mass := ⟨hSlo, by linarith [hcoords.2.1]⟩
    core_mass := ⟨hYlo, by linarith [hcoords.2.2.2.1]⟩
    deficit := hdeficit
    coordinates := hrefined_coords
    products := hrefined_products
    lower := hlower
    upper := hupper }

theorem Estimates.error_bounds (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) {Ψ : ℝ}
    (h : w.Estimates σ q D Ψ) :
    0 ≤ w.value σ q D-1-Ψ/(4^5*(Fintype.card X : ℝ)^4) ∧
      w.value σ q D-1-Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤
        (Fintype.card J : ℝ)/(4000*(Fintype.card X : ℝ)^5) := by
  constructor <;> linarith [h.lower, h.upper]

end TenWeights

theorem tenGraph_lagrangian_estimate [Nonempty X] (σ : X ≃ X) (hσ : CyclicPermutation σ)
    (q : J × Bool ↪ X) (hq : ∀ j, q (j,true)=σ (q (j,false)))
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hQ : (1000000000 : ℝ) ≤ (Fintype.card J : ℝ))
    (hn : 2*(Fintype.card J : ℝ) ≤ (Fintype.card X : ℝ))
    {Ψ : ℝ} (hΨpos : 0 < Ψ) (hΨ : Ψ ≤ (Fintype.card J : ℝ))
    (hsum : ∀ w : TenWeights X I, 0 < w.Y →
      (∑ j, w.normalizedFourValue (D j)) ≤ Ψ)
    (hlower : 1+Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤ (tenGraph σ q D).lagrangian/alpha 10) :
    0 ≤ (tenGraph σ q D).lagrangian/alpha 10-1-Ψ/(4^5*(Fintype.card X : ℝ)^4) ∧
      (tenGraph σ q D).lagrangian/alpha 10-1-Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤
        (Fintype.card J : ℝ)/(4000*(Fintype.card X : ℝ)^5) := by
  obtain ⟨w, hw, heq⟩ := exists_tenWeights_maximum σ q D
  have hnpos : (0 : ℝ) < Fintype.card X := by linarith
  have hlowerw : 1+Ψ/(4^5*(Fintype.card X : ℝ)^4) ≤ w.value σ q D := by
    rw [heq]
    exact hlower
  have hvalue : 1 < w.value σ q D := by
    have ht : 0 < Ψ/(4^5*(Fintype.card X : ℝ)^4) := div_pos hΨpos (by positivity)
    linarith
  have hpairs := w.aux.sum_pairProducts_le_quarter_mass q
  have hcoords := w.maximizing_coarse_coordinates σ hσ q hq D hw hD hpairs hvalue
  have hY : 0 < w.Y := by linarith [hcoords.2.2.1]
  have hest := w.estimates_at_maximum σ hσ q hq D hD hw hQ hn hΨpos hΨ (hsum w hY) hlowerw
  have herror := TenWeights.Estimates.error_bounds w σ q D hest
  rwa [heq] at herror

end SingleTuran.Endpoint
