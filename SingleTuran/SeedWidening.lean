/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.JoinClosures
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Widening an explicitly assumed endpoint seed

This module proves Lemma 3.4 from the precise endpoint interval in Lemma
3.3.  `EndpointSeed` is a hypothesis, not an axiom or a claimed proof of
the external endpoint construction.  The joins, anchors, and collision
bounds used in the implication are actual finite constructions.
-/

@[expose] public section

namespace SingleTuran

open Set

/-- The endpoint input supplied by the external 10-uniform construction. -/
def EndpointSeed : Prop :=
  ∃ η : ℝ, 0 < η ∧
    Icc (alpha 10) ((1 + η) * alpha 10) ⊆ bcClosure 10 15 3

theorem iterated_seed_join_interval {η : ℝ} (hη : 0 < η)
    (hseed : Icc (alpha 10) ((1 + η) * alpha 10) ⊆ bcClosure 10 15 3) :
    ∀ h : ℕ,
      Icc (alpha (10 * (h + 1))) ((1 + η) ^ (h + 1) * alpha (10 * (h + 1))) ⊆
        bcClosure (10 * (h + 1)) (15 * (h + 1)) 3 := by
  intro h
  induction h with
  | zero => simpa using hseed
  | succ h ih =>
    have hbase : 1 ≤ 1 + η := by linarith
    have hpower : 1 ≤ (1 + η) ^ (h + 1) := one_le_pow₀ hbase
    have hjoin := join_normalized_intervals
      (a := 10 * (h + 1)) (b := 10) (by omega) (by norm_num)
      hpower hbase ih hseed
    simpa only [Nat.succ_eq_add_one, Nat.mul_succ, pow_succ, max_self] using hjoin

/-- Lemma 3.4 with the manuscript's explicit bounds: after sufficiently
many 10-uniform joins, the remaining uniformity is supplied by anchors. -/
theorem wide_seed_of_endpoint_seed (hseed : EndpointSeed) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ L D : ℕ, Icc (alpha d) (3 * alpha d) ⊆ bcClosure d L D := by
  obtain ⟨η, hη, hinterval⟩ := hseed
  obtain ⟨h, _, hpower⟩ := exists_nat_pow_near
    (show (1 : ℝ) ≤ 3 by norm_num) (show 1 < 1 + η by linarith)
  let d₀ := 10 * (h + 1)
  have hd₀ : 0 < d₀ := by dsimp [d₀]; omega
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd
  let k := d - d₀
  have heq : d₀ + k = d := by dsimp [k]; omega
  have hjoined := iterated_seed_join_interval hη hinterval h
  have hanchored := addAnchors_normalized_interval hd₀ hjoined k
  rw [heq] at hanchored
  refine ⟨15 * (h + 1) + k, 3, ?_⟩
  intro z hz
  apply hanchored
  refine ⟨hz.1, hz.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hpower.le (alpha_pos (hd₀.trans_le hd)).le

end SingleTuran
