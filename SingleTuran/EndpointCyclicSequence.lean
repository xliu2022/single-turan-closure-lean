/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic

/-! # The elementary cyclic-sequence stability fact

This proves the fact used in Claim 2.6 directly on finite cyclic
permutations. A small weighted error prevents a transition below one half;
cyclicity then propagates the lower bound to every coordinate.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset Equiv
open scoped BigOperators

def CyclicPermutation {I : Type*} (σ : Equiv.Perm I) : Prop :=
  ∀ i j, ∃ k : ℕ, (σ^k) i = j

theorem cyclicPermutation_finRotate {n : ℕ} (hn : 2 ≤ n) :
    CyclicPermutation (finRotate n) := by
  intro i j
  apply (isCycle_finRotate_of_le hn).exists_pow_eq
  · apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le hn]
    exact mem_univ i
  · apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le hn]
    exact mem_univ j

/-- Alternate the `a` and `b` coordinates around the given cycle. -/
def alternatingNext {I : Type*} (σ : Equiv.Perm I) : Equiv.Perm (I ⊕ I) where
  toFun
    | Sum.inl i => Sum.inr i
    | Sum.inr i => Sum.inl (σ i)
  invFun
    | Sum.inl i => Sum.inr (σ.symm i)
    | Sum.inr i => Sum.inl i
  left_inv := by intro i; cases i <;> simp
  right_inv := by intro i; cases i <;> simp

theorem alternatingNext_pow_even {I : Type*} (σ : Equiv.Perm I) (k : ℕ) (i : I) :
    (alternatingNext σ ^ (2*k)) (Sum.inl i) = Sum.inl ((σ^k) i) ∧
      (alternatingNext σ ^ (2*k)) (Sum.inr i) = Sum.inr ((σ^k) i) := by
  induction k generalizing i with
  | zero => constructor <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_add]
    constructor
    · change (alternatingNext σ ^ (2*k)) (Sum.inl (σ i)) = Sum.inl ((σ^(k+1)) i)
      rw [(ih (σ i)).1]
      simp [pow_succ, Equiv.Perm.mul_apply]
    · change (alternatingNext σ ^ (2*k)) (Sum.inr (σ i)) = Sum.inr ((σ^(k+1)) i)
      rw [(ih (σ i)).2]
      simp [pow_succ, Equiv.Perm.mul_apply]

theorem CyclicPermutation.alternating {I : Type*} {σ : Equiv.Perm I}
    (hσ : CyclicPermutation σ) : CyclicPermutation (alternatingNext σ) := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      obtain ⟨k, hk⟩ := hσ i j
      exact ⟨2*k, (alternatingNext_pow_even σ k i).1.trans (congrArg Sum.inl hk)⟩
    | inr j =>
      obtain ⟨k, hk⟩ := hσ i j
      refine ⟨2*k+1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, (alternatingNext_pow_even σ k i).1, hk]
      rfl
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨k, hk⟩ := hσ i (σ.symm j)
      refine ⟨2*k+1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, (alternatingNext_pow_even σ k i).2, hk]
      simp [alternatingNext]
    | inr j =>
      obtain ⟨k, hk⟩ := hσ i j
      exact ⟨2*k, (alternatingNext_pow_even σ k i).2.trans (congrArg Sum.inr hk)⟩

def cycleEnergy {I : Type*} [Fintype I] (σ : Equiv.Perm I) (x : I → ℝ) : ℝ :=
  ∑ i, x i * (1-x (σ i))^2

theorem cycleEnergy_nonneg {I : Type*} [Fintype I] (σ : Equiv.Perm I)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ cycleEnergy σ x :=
  sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)

theorem cycleEnergy_term_le {I : Type*} [Fintype I] (σ : Equiv.Perm I)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (i : I) :
    x i*(1-x (σ i))^2 ≤ cycleEnergy σ x := by
  classical
  unfold cycleEnergy
  exact single_le_sum (fun j _ => mul_nonneg (hx j) (sq_nonneg (1-x (σ j)))) (mem_univ i)

theorem cycleEnergy_exists_ge_half {I : Type*} [Fintype I] (σ : Equiv.Perm I)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : (1/2 : ℝ) ≤ ∑ i, x i)
    (hK : cycleEnergy σ x < 1/8) : ∃ i, (1/2 : ℝ) ≤ x i := by
  classical
  by_contra! hsmall
  have hterm : ∀ i, x i/4 ≤ x i*(1-x (σ i))^2 := by
    intro i
    have hs : (1/4 : ℝ) ≤ (1-x (σ i))^2 := by
      have h := hsmall (σ i)
      nlinarith [sq_nonneg (x (σ i)-1/2)]
    have h := mul_le_mul_of_nonneg_left hs (hx i)
    nlinarith
  have hsumK : (∑ i, x i)/4 ≤ cycleEnergy σ x := by
    rw [sum_div]
    exact sum_le_sum fun i _ => hterm i
  linarith

theorem cycleEnergy_half_preserved {I : Type*} [Fintype I] (σ : Equiv.Perm I)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hK : cycleEnergy σ x < 1/8)
    (i : I) (hi : (1/2 : ℝ) ≤ x i) : (1/2 : ℝ) ≤ x (σ i) := by
  by_contra hnext
  have hnext : x (σ i) < 1/2 := lt_of_not_ge hnext
  have hs : (1/4 : ℝ) < (1-x (σ i))^2 := by
    nlinarith [sq_nonneg (x (σ i)-1/2)]
  have hterm : (1/8 : ℝ) < x i*(1-x (σ i))^2 := by
    calc
      _ < (1/2 : ℝ)*(1-x (σ i))^2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hle := cycleEnergy_term_le σ x hx i
  linarith

/-- Squared deviation is equivalent to the source's square-root estimate;
the strict half-to-three-halves bounds are its immediate consequence. -/
theorem cyclic_sequence_stability {I : Type*} [Fintype I] (σ : Equiv.Perm I)
    (hσ : CyclicPermutation σ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : (1/2 : ℝ) ≤ ∑ i, x i) (hK : cycleEnergy σ x < 1/8) :
    ∀ i, (x i-1)^2 ≤ 2*cycleEnergy σ x ∧ (1/2 : ℝ) < x i ∧ x i < 3/2 := by
  obtain ⟨i₀, hi₀⟩ := cycleEnergy_exists_ge_half σ x hx hsum hK
  have hhalf : ∀ i, (1/2 : ℝ) ≤ x i := by
    intro i
    obtain ⟨k, rfl⟩ := hσ i₀ i
    induction k with
    | zero => simpa using hi₀
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact cycleEnergy_half_preserved σ x hx hK _ ih
  intro i
  have hterm := cycleEnergy_term_le σ x hx (σ.symm i)
  simp only [Equiv.apply_symm_apply] at hterm
  have hmul := mul_le_mul_of_nonneg_right (hhalf (σ.symm i)) (sq_nonneg (1-x i))
  have hdev : (x i-1)^2 ≤ 2*cycleEnergy σ x := by nlinarith
  refine ⟨hdev, ?_, ?_⟩ <;> nlinarith

end SingleTuran.Endpoint
