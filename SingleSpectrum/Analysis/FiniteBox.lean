/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.SplitIfs

/-! # Finite complete-box density

Repeated finite Jensen inequalities give the complete multipartite
homomorphism-density bound. This elementary analytic statement is the
supersaturation ingredient for finite hypergraph blow-ups.
-/

@[expose] public section

namespace SingleSpectrum
open scoped BigOperators

variable {A : Type*} [Fintype A] [Nonempty A]

theorem pow_expect_le_expect_pow (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (k : ℕ) :
    (𝔼 a, f a) ^ k ≤ 𝔼 a, (f a) ^ k := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : ∑ _a : A, (1 / (Fintype.card A : ℝ)) = 1 := by simp [hc]
  have h := (convexOn_pow k : ConvexOn ℝ (Set.Ici 0) (fun z : ℝ => z ^ k)).map_sum_le
    (t := Finset.univ) (w := fun _ : A => 1 / (Fintype.card A : ℝ))
    (p := f) (fun _ _ => by positivity) hw (fun a _ => hf a)
  simp only [Fintype.expect_eq_sum_div_card]
  simpa only [smul_eq_mul, one_div, mul_comm, ← Finset.sum_mul, div_eq_mul_inv, mul_one] using h

omit [Nonempty A] in
theorem expect_tuple_prod_eq_pow (f : A → ℝ) (s : ℕ) :
    (𝔼 a : Fin s → A, ∏ j, f (a j)) = (𝔼 a, f a) ^ s := by
  classical
  symm
  simpa only [Fintype.piFinset_univ] using Finset.expect_pow Finset.univ f s

omit [Nonempty A] in
theorem expect_fin_cons {k : ℕ} (f : (Fin (k + 1) → A) → ℝ) :
    (𝔼 t, f t) = 𝔼 a : A, 𝔼 t : Fin k → A, f (Fin.cons a t) := by
  classical
  have h := Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => A))
    (fun p : A × (Fin k → A) => f (Fin.cons p.1 p.2)) f (fun _ => rfl)
  rw [← h, ← Finset.univ_product_univ, Finset.expect_product]

/-- The average product over every vertex of a complete `s × ⋯ × s` box.
The recursive form makes the finite Jensen proof independent of choices of
enumerations of product types. -/
noncomputable def completeBoxAverage (s : ℕ) :
    (k : ℕ) → ((Fin k → A) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => 𝔼 a : Fin s → A,
      completeBoxAverage s k (fun t => ∏ j, f (Fin.cons (a j) t))

omit [Nonempty A] in
theorem completeBoxAverage_nonneg (s k : ℕ) (f : (Fin k → A) → ℝ)
    (hf : ∀ t, 0 ≤ f t) : 0 ≤ completeBoxAverage s k f := by
  induction k with
  | zero => exact hf _
  | succ k ih =>
    apply Finset.expect_nonneg
    intro a _
    exact ih _ (fun t => Finset.prod_nonneg (fun j _ => hf _))

/-- Complete boxes have density at least the appropriate power of the
original relation's density. No asymptotic or removal theorem is used. -/
theorem expect_pow_le_completeBoxAverage (s k : ℕ) (f : (Fin k → A) → ℝ)
    (hf : ∀ t, 0 ≤ f t) :
    (𝔼 t, f t) ^ (s ^ k) ≤ completeBoxAverage s k f := by
  classical
  induction k with
  | zero =>
    have he : (𝔼 t : Fin 0 → A, f t) = f Fin.elim0 := by
      calc
        _ = 𝔼 _t : Fin 0 → A, f Fin.elim0 :=
          Finset.expect_congr rfl (fun t _ => congrArg f (Subsingleton.elim _ _))
        _ = _ := Fintype.expect_const _
    simp only [completeBoxAverage, pow_zero, pow_one, he, le_refl]
  | succ k ih =>
    let g : (Fin s → A) → (Fin k → A) → ℝ :=
      fun a t => ∏ j, f (Fin.cons (a j) t)
    have hg (a : Fin s → A) (t : Fin k → A) : 0 ≤ g a t :=
      Finset.prod_nonneg (fun j _ => hf _)
    have hav (t : Fin k → A) : 0 ≤ 𝔼 a : A, f (Fin.cons a t) :=
      Finset.expect_nonneg (fun a _ => hf _)
    have hJ := pow_expect_le_expect_pow
      (fun t : Fin k → A => 𝔼 a : A, f (Fin.cons a t)) hav s
    have hmean : (𝔼 t, f t) = 𝔼 t : Fin k → A, 𝔼 a : A, f (Fin.cons a t) := by
      rw [expect_fin_cons, Finset.expect_comm]
    have hproduct : (𝔼 t : Fin k → A, (𝔼 a : A, f (Fin.cons a t)) ^ s) =
        𝔼 a : Fin s → A, 𝔼 t : Fin k → A, g a t := by
      simp_rw [← expect_tuple_prod_eq_pow]
      exact Finset.expect_comm _ _ _
    have hbase : 0 ≤ (𝔼 t : Fin k → A, 𝔼 a : A, f (Fin.cons a t)) ^ s :=
      pow_nonneg (Finset.expect_nonneg (fun t _ => hav t)) s
    calc
      (𝔼 t, f t) ^ (s ^ (k + 1)) =
          ((𝔼 t : Fin k → A, 𝔼 a : A, f (Fin.cons a t)) ^ s) ^ (s ^ k) := by
        rw [hmean, ← pow_mul, pow_succ']
      _ ≤ (𝔼 t : Fin k → A, (𝔼 a : A, f (Fin.cons a t)) ^ s) ^ (s ^ k) :=
        pow_le_pow_left₀ hbase hJ _
      _ = (𝔼 a : Fin s → A, 𝔼 t : Fin k → A, g a t) ^ (s ^ k) := by rw [hproduct]
      _ ≤ 𝔼 a : Fin s → A, (𝔼 t : Fin k → A, g a t) ^ (s ^ k) :=
        pow_expect_le_expect_pow _
          (fun a => Finset.expect_nonneg (fun t _ => hg a t)) _
      _ ≤ 𝔼 a : Fin s → A, completeBoxAverage s k (g a) :=
        Finset.expect_le_expect (fun a _ => ih _ (hg a))
      _ = completeBoxAverage s (k + 1) f := rfl

omit [Nonempty A] in
theorem prod_fin_cons {k : ℕ} (f : (Fin (k + 1) → A) → ℝ) :
    (∏ t, f t) = ∏ a : A, ∏ t : Fin k → A, f (Fin.cons a t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => A)).prod_comp, Fintype.prod_prod_type]
  rfl

def completeBoxWeight (s k : ℕ) (f : (Fin k → A) → ℝ)
    (a : Fin k → Fin s → A) : ℝ :=
  ∏ c : Fin k → Fin s, f (fun i => a i (c i))

/-- The recursive box average is the uniform average of the product over
all choices of one sample in each coordinate. -/
theorem completeBoxAverage_eq_expect (s k : ℕ) (f : (Fin k → A) → ℝ) :
    completeBoxAverage s k f = 𝔼 a : Fin k → Fin s → A, completeBoxWeight s k f a := by
  classical
  induction k with
  | zero =>
    have hw (a : Fin 0 → Fin s → A) : completeBoxWeight s 0 f a = f Fin.elim0 := by
      unfold completeBoxWeight
      rw [Fintype.prod_subsingleton _ (Fin.elim0 : Fin 0 → Fin s)]
      exact congrArg f (Subsingleton.elim _ _)
    simp only [completeBoxAverage, hw, Fintype.expect_const]
  | succ k ih =>
    rw [completeBoxAverage, expect_fin_cons]
    apply Finset.expect_congr rfl
    intro a _
    rw [ih]
    apply Finset.expect_congr rfl
    intro b _
    unfold completeBoxWeight
    rw [prod_fin_cons, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro c _
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

omit [Fintype A] [Nonempty A] in
theorem completeBoxWeight_indicator (s k : ℕ) (P : (Fin k → A) → Prop)
    [DecidablePred P] (a : Fin k → Fin s → A) :
    completeBoxWeight s k (fun t => if P t then 1 else 0) a =
      if ∀ c : Fin k → Fin s, P (fun i => a i (c i)) then 1 else 0 := by
  classical
  by_cases h : ∀ c : Fin k → Fin s, P (fun i => a i (c i))
  · simp [completeBoxWeight, h]
  · simp only [h, ite_false]
    obtain ⟨c, hc⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

/-- The finite complete-partite supersaturation inequality for an arbitrary
relation. The indices and samples are all finite. -/
theorem relationDensity_pow_le_boxDensity (s k : ℕ) (P : (Fin k → A) → Prop)
    [DecidablePred P] :
    (𝔼 t : Fin k → A, if P t then (1 : ℝ) else 0) ^ (s ^ k) ≤
      𝔼 a : Fin k → Fin s → A,
        if ∀ c : Fin k → Fin s, P (fun i => a i (c i)) then (1 : ℝ) else 0 := by
  have h := expect_pow_le_completeBoxAverage s k (fun t => if P t then (1 : ℝ) else 0)
    (fun t => by split_ifs <;> norm_num)
  rwa [completeBoxAverage_eq_expect,
    Finset.expect_congr rfl (fun a _ => completeBoxWeight_indicator s k P a)] at h

end SingleSpectrum
