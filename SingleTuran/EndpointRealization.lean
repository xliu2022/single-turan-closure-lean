/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointStability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Sum

/-! # Realizing balanced products using four reserve indices

Every nonnegative vector whose square roots sum to at most one is realized
as both paired products. Each class has total one; each reserve index is
used by exactly one class. Consequently the two stabilizing polynomials
both attain one. This is the feasible-weight part of Proposition 2.2.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I]

def reserveClass (u : I → ℝ) (k : Fin 4) : I ⊕ Fin 4 → ℝ :=
  Sum.elim (fun i => Real.sqrt (u i))
    (fun j => if j=k then 1-∑ i, Real.sqrt (u i) else 0)

theorem reserveClass_nonneg (u : I → ℝ)
    (hsum : (∑ i, Real.sqrt (u i)) ≤ 1) (k : Fin 4) (v : I ⊕ Fin 4) :
    0 ≤ reserveClass u k v := by
  cases v with
  | inl i => exact Real.sqrt_nonneg _
  | inr j => simp only [reserveClass, Sum.elim_inr]; split_ifs <;> linarith

theorem reserveClass_total (u : I → ℝ) (k : Fin 4) :
    (∑ v, reserveClass u k v) = 1 := by
  simp [reserveClass, Fintype.sum_sum_type]

def balancedWeights (u : I → ℝ) (hsum : (∑ i, Real.sqrt (u i)) ≤ 1) :
    FourWeights (I ⊕ Fin 4) where
  a := reserveClass u 0
  b := reserveClass u 1
  c := reserveClass u 2
  d := reserveClass u 3
  a_nonneg := reserveClass_nonneg u hsum 0
  b_nonneg := reserveClass_nonneg u hsum 1
  c_nonneg := reserveClass_nonneg u hsum 2
  d_nonneg := reserveClass_nonneg u hsum 3
  total := by simp only [reserveClass_total]; norm_num

namespace balancedWeights

variable (u : I → ℝ) (hsum : (∑ i, Real.sqrt (u i)) ≤ 1)

theorem totals : (balancedWeights u hsum).A=1 ∧ (balancedWeights u hsum).B=1 ∧
    (balancedWeights u hsum).C=1 ∧ (balancedWeights u hsum).D=1 := by
  exact ⟨reserveClass_total u 0, reserveClass_total u 1,
    reserveClass_total u 2, reserveClass_total u 3⟩

theorem paired_products_left (hu : ∀ i, 0 ≤ u i) (i : I) :
    (balancedWeights u hsum).a (Sum.inl i)*(balancedWeights u hsum).b (Sum.inl i)=u i ∧
    (balancedWeights u hsum).c (Sum.inl i)*(balancedWeights u hsum).d (Sum.inl i)=u i := by
  simp [balancedWeights, reserveClass, Real.mul_self_sqrt (hu i)]

theorem paired_products_reserve (k : Fin 4) :
    (balancedWeights u hsum).a (Sum.inr k)*(balancedWeights u hsum).b (Sum.inr k)=0 ∧
    (balancedWeights u hsum).c (Sum.inr k)*(balancedWeights u hsum).d (Sum.inr k)=0 := by
  fin_cases k <;> norm_num [balancedWeights, reserveClass]

theorem z_eq (hu : ∀ i, 0 ≤ u i) :
    (balancedWeights u hsum).z = Sum.elim u (fun _ : Fin 4 => 0) := by
  ext v
  cases v with
  | inl i =>
    have h := paired_products_left u hsum hu i
    simp only [FourWeights.z, h.1, h.2, Sum.elim_inl]
    ring
  | inr k =>
    have h := paired_products_reserve u hsum k
    simp only [FourWeights.z, h.1, h.2, Sum.elim_inr]
    norm_num

theorem w_eq (hu : ∀ i, 0 ≤ u i) : (balancedWeights u hsum).w = 0 := by
  ext v
  cases v with
  | inl i =>
    have h := paired_products_left u hsum hu i
    simp [FourWeights.w, h.1, h.2]
  | inr k =>
    have h := paired_products_reserve u hsum k
    simp [FourWeights.w, h.1, h.2]

theorem zeta1_eq_zero : (balancedWeights u hsum).zeta1=0 := by
  have ht := totals u hsum
  unfold FourWeights.zeta1
  rw [ht.2.1, ht.2.2.1]
  apply sum_eq_zero
  intro v _
  cases v with
  | inl i => simp [balancedWeights, reserveClass]
  | inr k => fin_cases k <;> norm_num [balancedWeights, reserveClass]

theorem zeta2_eq_zero : (balancedWeights u hsum).zeta2=0 := by
  have ht := totals u hsum
  unfold FourWeights.zeta2
  rw [ht.1, ht.2.2.2]
  apply sum_eq_zero
  intro v _
  cases v with
  | inl i => simp [balancedWeights, reserveClass]
  | inr k => fin_cases k <;> norm_num [balancedWeights, reserveClass]

theorem stabilizers_eq_one : (balancedWeights u hsum).G1=1 ∧
    (balancedWeights u hsum).G2=1 ∧ (balancedWeights u hsum).W=1 := by
  have ht := totals u hsum
  norm_num [(balancedWeights u hsum).G1_decomposition,
    (balancedWeights u hsum).G2_decomposition, FourWeights.W,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, zeta1_eq_zero u hsum, zeta2_eq_zero u hsum]

end balancedWeights
end SingleTuran.Endpoint
