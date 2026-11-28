/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenCaps
public import SingleTuran.EndpointAuxiliaryMaximum
public import SingleTuran.EndpointProductDeviation

/-! # Normalized four-graph values in the ten-graph estimates

The weights multiplying the paired products are the actual auxiliary
edge polynomials at total mass four. This file derives their pointwise
and sum bounds, and transfers the proved cyclic product estimates to
the actual ten-graph objective.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace TenWeights

def normalizedY (w : TenWeights X I) : Vertex I → ℝ := fun v => (4/w.Y)*w.y v
def normalizedFourValue (w : TenWeights X I) (D : RGraph 4 (Vertex I)) : ℝ :=
  D.polynomial w.normalizedY/24

theorem normalizedY_nonneg (w : TenWeights X I) (hY : 0 < w.Y) :
    ∀ v, 0 ≤ w.normalizedY v :=
  fun v => mul_nonneg (div_nonneg (by norm_num) hY.le) (w.y_nonneg v)

theorem sum_normalizedY (w : TenWeights X I) (hY : 0 < w.Y) :
    (∑ v, w.normalizedY v)=4 := by
  unfold normalizedY
  rw [← mul_sum]
  change (4/w.Y)*w.Y=4
  field_simp

theorem normalizedFourValue_mem (w : TenWeights X I) (hY : 0 < w.Y)
    (D : RGraph 4 (Vertex I)) (hD : D.lagrangian ≤ alpha 4) :
    0 ≤ w.normalizedFourValue D ∧ w.normalizedFourValue D ≤ 1 := by
  have hx := w.normalizedY_nonneg hY
  have h := D.polynomial_le_mass_pow_lagrangian (by norm_num) hx
  rw [w.sum_normalizedY hY] at h
  have hlagrangian : (4:ℝ)^4*D.lagrangian ≤ 24 := by
    have hm := mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ)≤4^4)
    norm_num [alpha] at hm
    simpa only [show (4 : ℝ)^4=256 by norm_num] using hm
  constructor
  · exact div_nonneg (D.polynomial_nonneg hx) (by norm_num)
  · unfold normalizedFourValue
    linarith [h.trans hlagrangian]

theorem fourValue_scale (w : TenWeights X I) (hY : 0 < w.Y)
    (D : RGraph 4 (Vertex I)) :
    D.polynomial w.y/24 = (w.Y/4)^4*w.normalizedFourValue D := by
  change D.polynomial w.y/24 = (w.Y/4)^4*
    (D.polynomial (fun v => (4/w.Y)*w.y v)/24)
  rw [RGraph.polynomial_mul]
  field_simp [hY.ne']
  <;> ring

theorem added_eq_normalized (w : TenWeights X I) (hY : 0 < w.Y)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I)) :
    w.added q D=w.u false*w.u true*(w.Y/4)^4*
      ∑ j, w.aux.pairProduct q j*w.normalizedFourValue (D j) := by
  have hs : (∑ j, w.aux.pairProduct q j*(D j).polynomial w.y)/24 =
      (w.Y/4)^4*∑ j, w.aux.pairProduct q j*w.normalizedFourValue (D j) := by
    rw [sum_div, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_div_assoc, w.fourValue_scale hY]
    ring
  unfold added
  calc
    _ = (w.u false*w.u true)*
        ((∑ j, w.aux.pairProduct q j*(D j).polynomial w.y)/24) := by ring
    _ = (w.u false*w.u true)*
        ((w.Y/4)^4*∑ j, w.aux.pairProduct q j*w.normalizedFourValue (D j)) := by rw [hs]
    _ = _ := by ring

theorem added_le_normalized_sum (w : TenWeights X I) (hY : 0 < w.Y)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hD : ∀ j, (D j).lagrangian ≤ alpha 4) {B Ψ : ℝ}
    (hpairs : ∀ j, w.aux.pairProduct q j ≤ B)
    (hB : 0 ≤ B) (hsum : (∑ j, w.normalizedFourValue (D j)) ≤ Ψ) :
    w.added q D ≤ w.u false*w.u true*(w.Y/4)^4*B*Ψ := by
  have hprod : (∑ j, w.aux.pairProduct q j*w.normalizedFourValue (D j)) ≤ B*Ψ := by
    calc
      _ ≤ ∑ j, B*w.normalizedFourValue (D j) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hpairs j) (w.normalizedFourValue_mem hY (D j) (hD j)).1
      _ = B*(∑ j, w.normalizedFourValue (D j)) := by rw [mul_sum]
      _ ≤ B*Ψ := mul_le_mul_of_nonneg_left hsum hB
  rw [w.added_eq_normalized hY]
  have h := mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (mul_nonneg (w.u_nonneg false) (w.u_nonneg true))
      (show 0 ≤ (w.Y/4)^4 by positivity))
  nlinarith only [h]

theorem value_le_normalized_cauchy [Nonempty X] (w : TenWeights X I)
    (σ : X ≃ X) (hσ : CyclicPermutation σ) (hS : 3 ≤ w.aux.S)
    (hn : 2 ≤ Fintype.card X) (hsmall : w.aux.deficit σ < w.aux.height^3/28)
    (hY : 0 < w.Y) (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hD : ∀ j, (D j).lagrangian ≤ alpha 4) {U Ψ : ℝ}
    (hU : 0 ≤ U) (hc : w.aux.S/(3*(Fintype.card X:ℝ)) ≤ U)
    (ha : ∀ i, w.aux.a i ≤ U) (hb : ∀ i, w.aux.b i ≤ U)
    (hsum : (∑ j, w.normalizedFourValue (D j)) ≤ Ψ) :
    w.value σ q D ≤ 1-w.loss*w.aux.deficit σ+
      w.u false*w.u true*(w.Y/4)^4*
        ((w.aux.S/(3*(Fintype.card X:ℝ)))^4*Ψ+
          U^3*Real.sqrt (4*(Fintype.card J:ℝ))*Real.sqrt (10*(Fintype.card X:ℝ)*w.aux.deficit σ)) := by
  have hprod := w.aux.weighted_pairProducts_le_cyclic σ hσ hS hn hsmall q hU hc ha hb
    (fun j => w.normalizedFourValue (D j))
    (fun j => w.normalizedFourValue_mem hY (D j) (hD j)) hsum
  have hadd := mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (mul_nonneg (w.u_nonneg false) (w.u_nonneg true)) (by positivity : 0 ≤ (w.Y/4)^4))
  rw [← w.added_eq_normalized hY] at hadd
  exact add_le_add (w.base_le_one_sub_loss σ) hadd

end TenWeights

local instance normalizedReserveDecidableEq (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance
local instance normalizedVertexDecidableEq (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

theorem TenWeights.normalizedSeedValues_sum_le (ω : ℕ → Digit) {m : ℕ} (hm : 0 < m)
    (w : TenWeights X (ReserveVertex m)) (hY : 0 < w.Y) :
    (∑ j : SeedIndex, w.normalizedFourValue (seedListedGraph ω m hm j)) ≤
      (CoefficientData.one seedL seedM).finitePsi ω m := by
  have h := auxiliaryValue_le_finitePsi (CoefficientData.one seedL seedM) ω m hm
    w.normalizedY (w.normalizedY_nonneg hY) (w.sum_normalizedY hY)
  simpa only [TenWeights.normalizedFourValue, ← sum_div, auxiliaryValue, seedListedGraph,
    CoefficientData.value_one, one_mul] using h

end SingleTuran.Endpoint
