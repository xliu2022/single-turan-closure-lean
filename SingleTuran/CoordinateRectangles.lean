/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.Rectangle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Abel

/-! # Rectangular functions on finite products

The algebraic part of Lemma 2.2.  These results are proved for actual functions
on a finite dependent product, without assuming an additive decomposition.
-/

@[expose] public section

namespace SingleTuran

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}

/-- Every coordinate rectangle has equal diagonal sums. -/
def CoordinateRectangles {G : Type*} [Add G] (f : (∀ i, V i) → G) : Prop :=
  ∀ (i : ι) (x y : ∀ j, V j) (a b : V i),
    f (Function.update x i a) + f (Function.update y i b) =
      f (Function.update x i b) + f (Function.update y i a)

/-- A rectangular function is the sum of its changes along single coordinates. -/
theorem coordinateRectangles_decomposition {G : Type*} [AddCommGroup G]
    (f : (∀ i, V i) → G) (hf : CoordinateRectangles f) (base x : ∀ i, V i) :
    f x = f base + ∑ i, (f (Function.update base i (x i)) - f base) := by
  classical
  let mixedTuple (s : Finset ι) : ∀ i, V i := fun i => if i ∈ s then x i else base i
  have hmixedTuple (s : Finset ι) :
      f (mixedTuple s) = f base + ∑ i ∈ s, (f (Function.update base i (x i)) - f base) := by
    induction s using Finset.induction_on with
    | empty => simp [mixedTuple]
    | @insert i s his ih =>
      have hnew : mixedTuple (insert i s) = Function.update (mixedTuple s) i (x i) := by
        funext j
        by_cases hji : j = i
        · subst j; simp [mixedTuple]
        · simp [mixedTuple, hji]
      have hold : Function.update (mixedTuple s) i (base i) = mixedTuple s := by
        apply Function.update_eq_self_iff.mpr
        simp [mixedTuple, his]
      have hbase : Function.update base i (base i) = base := Function.update_eq_self i base
      have h := hf i (mixedTuple s) base (x i) (base i)
      rw [hold, hbase, ← hnew] at h
      rw [Finset.sum_insert his]
      rw [ih] at h
      abel_nf at h ⊢
      exact add_right_cancel (h.trans (by abel))
  simpa [mixedTuple] using hmixedTuple Finset.univ

/-- The constant term can be absorbed into one coordinate when the index set
is nonempty.  Over `ZMod 2` this is exactly an XOR decomposition. -/
theorem coordinateRectangles_eq_sum [Nonempty ι] {G : Type*} [AddCommGroup G]
    (f : (∀ i, V i) → G) (hf : CoordinateRectangles f) (base : ∀ i, V i) :
    ∃ g : ∀ i, V i → G, ∀ x, f x = ∑ i, g i (x i) := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  let g : ∀ i, V i → G := fun i a =>
    (f (Function.update base i a) - f base) + if i = i₀ then f base else 0
  refine ⟨g, ?_⟩
  intro x
  rw [coordinateRectangles_decomposition f hf base x]
  simp only [g, Finset.sum_add_distrib]
  simp [add_comm]

/-- A zero-one function satisfying all coordinate rectangles is constant or
depends on just one coordinate. -/
theorem binary_coordinate_rigidity [∀ i, Nonempty (V i)]
    (f : (∀ i, V i) → ℕ) (h01 : ∀ x, f x ≤ 1)
    (hf : CoordinateRectangles f) :
    (∃ c : ℕ, ∀ x, f x = c) ∨
      (∃ i : ι, ∃ g : V i → ℕ, ∀ x, f x = g (x i)) := by
  classical
  let base : ∀ i, V i := fun i => Classical.choice inferInstance
  by_cases hconst : ∀ i a, f (Function.update base i a) = f base
  · left
    refine ⟨f base, ?_⟩
    intro x
    have hi : CoordinateRectangles (fun y => (f y : ℤ)) := by
      intro i y z a b
      dsimp only
      exact_mod_cast hf i y z a b
    have h := coordinateRectangles_decomposition (fun y => (f y : ℤ)) hi base x
    simp only [hconst, sub_self, Finset.sum_const_zero, add_zero] at h
    exact_mod_cast h
  · push Not at hconst
    obtain ⟨i, a, ha⟩ := hconst
    right
    refine ⟨i, fun b => f (Function.update base i b), ?_⟩
    intro x
    change f x = f (Function.update base i (x i))
    have hbase : Function.update base i (base i) = base := Function.update_eq_self i base
    have hrect := hf i x base a (base i)
    rw [hbase] at hrect
    have hxa := h01 (Function.update x i a)
    have hxb := h01 (Function.update x i (base i))
    have hba := h01 (Function.update base i a)
    have hbb := h01 base
    have hsame : f (Function.update x i (base i)) = f base := by omega
    have hrect' := hf i x base (x i) (base i)
    rw [Function.update_eq_self i x, hbase, hsame] at hrect'
    omega

end SingleTuran
