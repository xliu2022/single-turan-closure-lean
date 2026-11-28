/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Sampling

/-! # Independent finite probability weights and their marginals -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def independentWeight (x : ∀ i, V i → ℝ) (a : ∀ i, V i) : ℝ :=
  ∏ i, x i (a i)

theorem independentWeight_nonneg (x : ∀ i, V i → ℝ)
    (hx : ∀ i v, 0 ≤ x i v) (a : ∀ i, V i) : 0 ≤ independentWeight x a :=
  Finset.prod_nonneg (fun i _ => hx i (a i))

theorem sum_independentWeight (x : ∀ i, V i → ℝ)
    (hx : ∀ i, ∑ v, x i v = 1) : (∑ a, independentWeight x a) = 1 := by
  unfold independentWeight
  rw [← Fintype.prod_sum]
  simp_rw [hx]
  simp

theorem independentWeight_mem_simplex (x : ∀ i, V i → ℝ)
    (hx : ∀ i, x i ∈ probabilitySimplex (V i)) :
    independentWeight x ∈ probabilitySimplex (∀ i, V i) :=
  ⟨independentWeight_nonneg x (fun i => (hx i).1),
    sum_independentWeight x (fun i => (hx i).2)⟩

theorem pushWeight_independentWeight (x : ∀ i, V i → ℝ)
    (hx : ∀ i, ∑ v, x i v = 1) (h : ι) :
    pushWeight (fun a : ∀ i, V i => a h) (independentWeight x) = x h := by
  funext w
  let y : ∀ i, V i → ℝ := Function.update x h (fun v => if v = w then x h v else 0)
  have hprod (a : ∀ i, V i) :
      (∏ i, y i (a i)) = if a h = w then independentWeight x a else 0 := by
    by_cases ha : a h = w
    · rw [if_pos ha]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = h
      · subst i
        simp [y, ha]
      · simp [y, hi]
    · rw [if_neg ha]
      apply Finset.prod_eq_zero (Finset.mem_univ h)
      simp [y, ha]
  have hsum (i : ι) : (∑ v, y i v) = if i = h then x h w else 1 := by
    by_cases hi : i = h
    · subst i
      simp [y]
    · simp [y, hi, hx i]
  calc
    pushWeight (fun a : ∀ i, V i => a h) (independentWeight x) w =
        ∑ a : (∀ i, V i), if a h = w then independentWeight x a else 0 := by
      simp [pushWeight, Finset.sum_filter]
    _ = ∑ a : (∀ i, V i), ∏ i, y i (a i) := by simp_rw [hprod]
    _ = ∏ i, ∑ v, y i v := by rw [← Fintype.prod_sum]
    _ = ∏ i, if i = h then x h w else 1 := Finset.prod_congr rfl (fun i _ => hsum i)
    _ = x h w := by simp

end SingleTuran
