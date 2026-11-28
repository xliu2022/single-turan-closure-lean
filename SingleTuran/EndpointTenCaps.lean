/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointTenWeights
public import SingleTuran.EndpointAMGM

/-! # The two objective bounds and the exact cubic loss

The only input about the auxiliary four-graphs in this file is their
ordinary, already defined Lagrangian bound. All weight inequalities are
derived for the literal ten-graph polynomial.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace TenWeights

theorem pairProduct_nonneg (w : TenWeights X I) (q : J × Bool ↪ X) (j : J) :
    0 ≤ w.aux.pairProduct q j :=
  mul_nonneg (mul_nonneg (mul_nonneg (w.aux.a_nonneg _) (w.aux.b_nonneg _))
    (w.aux.a_nonneg _)) (w.aux.b_nonneg _)

theorem pairProduct_le_pow (w : TenWeights X I) (q : J × Bool ↪ X) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i, w.aux.a i ≤ B) (hb : ∀ i, w.aux.b i ≤ B) (j : J) :
    w.aux.pairProduct q j ≤ B^4 := by
  unfold AuxWeights.pairProduct
  calc
    _ ≤ B*B*B*B := by
      gcongr <;> first | exact w.aux.a_nonneg _ | exact w.aux.b_nonneg _ | exact ha _ | exact hb _ | assumption
    _ = B^4 := by ring

theorem total_mass (w : TenWeights X I) :
    (∑ i, w.t i)+w.U+w.aux.S+w.Y=10 := by
  simpa only [U, Y, Fintype.sum_bool, add_comm, add_left_comm, add_assoc] using w.total

theorem base_mass_cap (w : TenWeights X I) :
    (∏ i, w.t i)*w.Y*w.U*(w.aux.S^3/27) ≤ 1 :=
  endpoint_base_mass_cap w.t w.t_nonneg w.U_nonneg w.Y_nonneg w.aux.S_nonneg w.total_mass

theorem base_le_one (w : TenWeights X I) (σ : X ≃ X) : w.base σ ≤ 1 := by
  have hweight : w.u false*w.aux.P1+w.u true*w.aux.P2 σ ≤ w.U*(w.aux.S^3/27) := by
    have h1 := mul_le_mul_of_nonneg_left w.aux.P1_le_cubic (w.u_nonneg false)
    have h2 := mul_le_mul_of_nonneg_left (w.aux.P2_le_cubic σ) (w.u_nonneg true)
    dsimp [U]
    linarith
  have h := mul_le_mul_of_nonneg_left hweight
    (show 0 ≤ (∏ i, w.t i)*w.Y from
      mul_nonneg (prod_nonneg fun i _ => w.t_nonneg i) w.Y_nonneg)
  have hcap := w.base_mass_cap
  unfold base
  nlinarith only [h,hcap]

def loss (w : TenWeights X I) : ℝ := (∏ i, w.t i)*w.Y*min (w.u false) (w.u true)

theorem loss_nonneg (w : TenWeights X I) : 0 ≤ w.loss :=
  mul_nonneg (mul_nonneg (prod_nonneg fun i _ => w.t_nonneg i) w.Y_nonneg)
    (le_min (w.u_nonneg false) (w.u_nonneg true))

theorem base_le_one_sub_loss (w : TenWeights X I) (σ : X ≃ X) :
    w.base σ ≤ 1-w.loss*w.aux.deficit σ := by
  have h1 := mul_nonneg
    (sub_nonneg.mpr (min_le_left (w.u false) (w.u true)))
    (sub_nonneg.mpr w.aux.P1_le_cubic)
  have h2 := mul_nonneg
    (sub_nonneg.mpr (min_le_right (w.u false) (w.u true)))
    (sub_nonneg.mpr (w.aux.P2_le_cubic σ))
  have hweight : w.u false*w.aux.P1+w.u true*w.aux.P2 σ ≤
      w.U*(w.aux.S^3/27)-min (w.u false) (w.u true)*w.aux.deficit σ := by
    dsimp [U, AuxWeights.deficit]
    nlinarith only [h1,h2]
  have h := mul_le_mul_of_nonneg_left hweight
    (show 0 ≤ (∏ i, w.t i)*w.Y from
      mul_nonneg (prod_nonneg fun i _ => w.t_nonneg i) w.Y_nonneg)
  have hcap := w.base_mass_cap
  unfold base loss
  nlinarith only [h,hcap]

theorem fourGraph_polynomial_cap (w : TenWeights X I) (D : RGraph 4 (Vertex I))
    (hD : D.lagrangian ≤ alpha 4) : D.polynomial w.y ≤ 24*(w.Y/4)^4 := by
  have h := D.polynomial_le_mass_pow_lagrangian (by norm_num) w.y_nonneg
  have hmul := mul_le_mul_of_nonneg_left hD (pow_nonneg w.Y_nonneg 4)
  change D.polynomial w.y ≤ w.Y^4*D.lagrangian at h
  norm_num [alpha] at hmul
  nlinarith only [h,hmul]

theorem added_le_pair_sum (w : TenWeights X I) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, (D j).lagrangian ≤ alpha 4) :
    w.added q D ≤ w.u false*w.u true*(w.Y/4)^4*(∑ j, w.aux.pairProduct q j) := by
  have hsum : (∑ j, w.aux.pairProduct q j*(D j).polynomial w.y) ≤
      (24*(w.Y/4)^4)*(∑ j, w.aux.pairProduct q j) := by
    calc
      _ ≤ ∑ j, w.aux.pairProduct q j*(24*(w.Y/4)^4) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (w.fourGraph_polynomial_cap (D j) (hD j)) (w.pairProduct_nonneg q j)
      _ = _ := by rw [← sum_mul]; ring
  have h := mul_le_mul_of_nonneg_left hsum
    (div_nonneg (mul_nonneg (w.u_nonneg false) (w.u_nonneg true)) (by norm_num : (0:ℝ)≤24))
  unfold added
  nlinarith only [h]

theorem added_le_of_pair_sum (w : TenWeights X I) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    {B : ℝ} (hB : (∑ j, w.aux.pairProduct q j) ≤ B) :
    w.added q D ≤ w.u false*w.u true*(w.Y/4)^4*B :=
  (w.added_le_pair_sum q D hD).trans
    (mul_le_mul_of_nonneg_left hB
      (mul_nonneg (mul_nonneg (w.u_nonneg _) (w.u_nonneg _)) (by positivity)))

/-- This cap uses only the disjointness of the paired four-sets. -/
theorem added_le_mass_cap (w : TenWeights X I) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hpairs : (∑ j, w.aux.pairProduct q j) ≤ (w.aux.S/4)^4) :
    w.added q D ≤ ((w.U+w.aux.S+w.Y)/10)^10 := by
  have h := w.added_le_of_pair_sum q D hD hpairs
  have hcap := endpoint_added_mass_cap (w.u_nonneg false) (w.u_nonneg true)
    w.aux.S_nonneg w.Y_nonneg
  unfold U
  nlinarith only [h,hcap]

theorem added_le_one (w : TenWeights X I) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hpairs : (∑ j, w.aux.pairProduct q j) ≤ (w.aux.S/4)^4) : w.added q D ≤ 1 := by
  have ht : 0 ≤ ∑ i, w.t i := sum_nonneg fun i _ => w.t_nonneg i
  have htotal := w.total_mass
  have hmean0 : 0 ≤ (w.U+w.aux.S+w.Y)/10 :=
    div_nonneg (add_nonneg (add_nonneg w.U_nonneg w.aux.S_nonneg) w.Y_nonneg) (by norm_num)
  have hmean : (w.U+w.aux.S+w.Y)/10 ≤ 1 := by linarith
  have hp := pow_le_pow_left₀ hmean0 hmean 10
  simpa only [one_pow] using (w.added_le_mass_cap q D hD hpairs).trans hp

theorem positive_parts_of_value_gt_one (w : TenWeights X I) (σ : X ≃ X)
    (q : J × Bool ↪ X) (D : J → RGraph 4 (Vertex I))
    (hD : ∀ j, (D j).lagrangian ≤ alpha 4)
    (hpairs : (∑ j, w.aux.pairProduct q j) ≤ (w.aux.S/4)^4)
    (hvalue : 1 < w.value σ q D) : 0 < w.base σ ∧ 0 < w.added q D := by
  have hbase := w.base_le_one σ
  have hadd := w.added_le_one q D hD hpairs
  dsimp [value] at hvalue
  constructor <;> linarith

theorem positive_u_of_added_pos (w : TenWeights X I) (q : J × Bool ↪ X)
    (D : J → RGraph 4 (Vertex I)) (hadd : 0 < w.added q D) :
    0 < w.u false ∧ 0 < w.u true := by
  have h0 (b : Bool) (hb : w.u b=0) : w.added q D=0 := by
    cases b <;> simp [added, hb]
  constructor
  · exact lt_of_le_of_ne (w.u_nonneg false) (fun h => (ne_of_gt hadd) (h0 false h.symm))
  · exact lt_of_le_of_ne (w.u_nonneg true) (fun h => (ne_of_gt hadd) (h0 true h.symm))

end TenWeights
end SingleTuran.Endpoint
