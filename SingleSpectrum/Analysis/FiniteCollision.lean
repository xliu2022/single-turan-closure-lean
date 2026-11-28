/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.FiniteBox
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Ring

/-! # Collision bounds for finite independent samples

The union bound is taken over ordered pairs of sample positions. Its loose
quadratic constant is sufficient to turn the complete-box density bound into
an injective finite configuration in sufficiently large hosts.
-/

@[expose] public section

namespace SingleSpectrum
open scoped BigOperators

variable {A I : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype I] [DecidableEq I]

theorem expect_tuple_pair_collision {p q : I} (hpq : p ≠ q) :
    (𝔼 f : I → A, if f p = f q then (1 : ℝ) else 0) = 1 / (Fintype.card A : ℝ) := by
  classical
  let e := Equiv.funSplitAt p A
  have hsplit := Fintype.expect_equiv e.symm
    (fun z : A × ({j : I // j ≠ p} → A) =>
      if e.symm z p = e.symm z q then (1 : ℝ) else 0)
    (fun f : I → A => if f p = f q then (1 : ℝ) else 0) (fun _ => rfl)
  have hsingle (b : A) : (𝔼 a : A, if a = b then (1 : ℝ) else 0) =
      1 / (Fintype.card A : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  calc
    _ = 𝔼 z : A × ({j : I // j ≠ p} → A),
        if e.symm z p = e.symm z q then (1 : ℝ) else 0 := hsplit.symm
    _ = 𝔼 a : A, 𝔼 g : {j : I // j ≠ p} → A,
        if a = g ⟨q, hpq.symm⟩ then (1 : ℝ) else 0 := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hpq.symm]
    _ = 𝔼 g : {j : I // j ≠ p} → A, 𝔼 a : A,
        if a = g ⟨q, hpq.symm⟩ then (1 : ℝ) else 0 := Finset.expect_comm _ _ _
    _ = _ := by simp only [hsingle, Fintype.expect_const]

/-- The probability of any collision is bounded by the number of ordered
position pairs divided by the host size. -/
theorem expect_tuple_noninjective_le :
    (𝔼 f : I → A, if ¬ Function.Injective f then (1 : ℝ) else 0) ≤
      (Fintype.card I : ℝ) ^ 2 / Fintype.card A := by
  classical
  have hnonneg (f : I → A) (p q : I) :
      0 ≤ (if p ≠ q ∧ f p = f q then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hpoint (f : I → A) :
      (if ¬ Function.Injective f then (1 : ℝ) else 0) ≤
        ∑ p : I, ∑ q : I, if p ≠ q ∧ f p = f q then (1 : ℝ) else 0 := by
    by_cases hinj : Function.Injective f
    · simp only [hinj, not_true_eq_false, ite_false]
      exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => hnonneg f p q))
    · simp only [hinj, not_false_eq_true, ite_true]
      have hbad : ∃ p q : I, p ≠ q ∧ f p = f q := by
        by_contra hnone
        apply hinj
        intro p q heq
        by_contra hne
        exact hnone ⟨p, q, hne, heq⟩
      obtain ⟨p, q, hpq, heq⟩ := hbad
      calc
        (1 : ℝ) = if p ≠ q ∧ f p = f q then 1 else 0 := by simp [hpq, heq]
        _ ≤ ∑ q' : I, if p ≠ q' ∧ f p = f q' then (1 : ℝ) else 0 :=
          Finset.single_le_sum (fun q' _ => hnonneg f p q') (Finset.mem_univ q)
        _ ≤ _ := Finset.single_le_sum
          (fun p' _ => Finset.sum_nonneg (fun q' _ => hnonneg f p' q')) (Finset.mem_univ p)
  calc
    _ ≤ 𝔼 f : I → A, ∑ p : I, ∑ q : I,
        if p ≠ q ∧ f p = f q then (1 : ℝ) else 0 :=
      Finset.expect_le_expect (fun f _ => hpoint f)
    _ = ∑ p : I, ∑ q : I, 𝔼 f : I → A,
        if p ≠ q ∧ f p = f q then (1 : ℝ) else 0 := by
      simp_rw [Finset.expect_sum_comm]
    _ ≤ ∑ _p : I, ∑ _q : I, (1 / (Fintype.card A : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro q _
      by_cases hpq : p = q
      · simp [hpq]
      · simpa [hpq] using (expect_tuple_pair_collision (A := A) hpq).le
    _ = _ := by simp; ring

/-- Once the complete-box lower bound exceeds the collision probability,
there is a globally injective array realizing every tuple of the relation. -/
theorem exists_injective_completeBox {s k : ℕ} (P : (Fin k → A) → Prop)
    [DecidablePred P]
    (hlarge : ((k * s : ℕ) : ℝ) ^ 2 / Fintype.card A <
      (𝔼 t : Fin k → A, if P t then (1 : ℝ) else 0) ^ (s ^ k)) :
    ∃ a : Fin k → Fin s → A,
      (∀ c : Fin k → Fin s, P (fun i => a i (c i))) ∧
      Function.Injective (fun p : Fin k × Fin s => a p.1 p.2) := by
  classical
  by_contra h
  have hpoint (a : Fin k → Fin s → A) :
      (if ∀ c : Fin k → Fin s, P (fun i => a i (c i)) then (1 : ℝ) else 0) ≤
        if ¬ Function.Injective (fun p : Fin k × Fin s => a p.1 p.2) then (1 : ℝ) else 0 := by
    by_cases hb : ∀ c : Fin k → Fin s, P (fun i => a i (c i))
    · have hn : ¬ Function.Injective (fun p : Fin k × Fin s => a p.1 p.2) :=
        fun hi => h ⟨a, hb, hi⟩
      simp [hb, hn]
    · simp only [hb, ite_false]
      split_ifs <;> norm_num
  let e : (Fin k × Fin s → A) ≃ (Fin k → Fin s → A) :=
    { toFun := fun f i j => f (i, j)
      invFun := fun a p => a p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcollision : (𝔼 a : Fin k → Fin s → A,
      if ¬ Function.Injective (fun p : Fin k × Fin s => a p.1 p.2) then (1 : ℝ) else 0) ≤
      ((k * s : ℕ) : ℝ) ^ 2 / Fintype.card A := by
    have hmean := Fintype.expect_equiv e
      (fun f : Fin k × Fin s → A => if ¬ Function.Injective f then (1 : ℝ) else 0)
      (fun a : Fin k → Fin s → A =>
        if ¬ Function.Injective (fun p : Fin k × Fin s => a p.1 p.2) then (1 : ℝ) else 0)
      (fun _ => rfl)
    rw [← hmean]
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (expect_tuple_noninjective_le (A := A) (I := Fin k × Fin s))
  have hupper := (Finset.expect_le_expect (fun a _ => hpoint a)).trans hcollision
  exact not_le_of_gt hlarge ((relationDensity_pow_le_boxDensity s k P).trans hupper)

end SingleSpectrum
