/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Order.Compact
public import SingleSpectrum.CommonTactics

/-! # Finite probability vectors and compact maximization

This module uses ordinary real-valued functions, so the combinatorial modules
can take finite sums without repeatedly converting between weight types.
-/

@[expose] public section

namespace SingleSpectrum

open Set
open scoped BigOperators

/-- Nonnegative weights of total mass one on a finite vertex type. -/
def probabilitySimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

variable {V : Type*} [Fintype V]

@[simp] theorem mem_probabilitySimplex {x : V → ℝ} :
    x ∈ probabilitySimplex V ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 := Iff.rfl

theorem simplex_nonneg {x : V → ℝ} (hx : x ∈ probabilitySimplex V) (v : V) :
    0 ≤ x v := hx.1 v

theorem simplex_sum {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    ∑ v, x v = 1 := hx.2

theorem simplex_le_one {x : V → ℝ} (hx : x ∈ probabilitySimplex V) (v : V) :
    x v ≤ 1 := by
  calc
    x v ≤ ∑ w, x w := Finset.single_le_sum (fun w _ => hx.1 w) (Finset.mem_univ v)
    _ = 1 := hx.2

theorem probabilitySimplex_subset_cube :
    probabilitySimplex V ⊆ Set.Icc (0 : V → ℝ) 1 := by
  intro x hx
  exact ⟨hx.1, simplex_le_one hx⟩

theorem isClosed_probabilitySimplex : IsClosed (probabilitySimplex V) := by
  have heq : probabilitySimplex V =
      (⋂ v, {x : V → ℝ | 0 ≤ x v}) ∩ {x | ∑ v, x v = 1} := by
    ext x
    simp [probabilitySimplex]
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (by fun_prop) continuous_const

theorem isCompact_probabilitySimplex : IsCompact (probabilitySimplex V) :=
  isCompact_Icc.of_isClosed_subset isClosed_probabilitySimplex probabilitySimplex_subset_cube

theorem single_mem_probabilitySimplex [DecidableEq V] (v : V) :
    Pi.single v (1 : ℝ) ∈ probabilitySimplex V := by
  constructor
  · intro w
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · simp

theorem probabilitySimplex_nonempty [Nonempty V] : (probabilitySimplex V).Nonempty := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨_, single_mem_probabilitySimplex v⟩

theorem simplex_sum_cube_le_one {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    ∑ v, x v ^ 3 ≤ 1 := by
  calc
    ∑ v, x v ^ 3 ≤ ∑ v, x v := by
      apply Finset.sum_le_sum
      intro v _
      have h0 := hx.1 v
      have h1 := simplex_le_one hx v
      have hsq : x v ^ 2 ≤ x v := by nlinarith
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hsq)]
    _ = 1 := hx.2

/-- Supremum of a real objective on the finite probability simplex. -/
noncomputable def simplexMaximum (f : (V → ℝ) → ℝ) : ℝ :=
  sSup (f '' probabilitySimplex V)

theorem simplexMaximum_exists [Nonempty V] {f : (V → ℝ) → ℝ}
    (hf : ContinuousOn f (probabilitySimplex V)) :
    ∃ x ∈ probabilitySimplex V, f x = simplexMaximum f := by
  obtain ⟨x, hx, hmax⟩ := isCompact_probabilitySimplex.exists_isMaxOn
    probabilitySimplex_nonempty hf
  refine ⟨x, hx, ?_⟩
  apply le_antisymm
  · exact le_csSup (isCompact_probabilitySimplex.image_of_continuousOn hf).bddAbove
      ⟨x, hx, rfl⟩
  · exact csSup_le (probabilitySimplex_nonempty.image f) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hmax hy)

theorem le_simplexMaximum {f : (V → ℝ) → ℝ}
    (hf : ContinuousOn f (probabilitySimplex V)) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : f x ≤ simplexMaximum f :=
  le_csSup (isCompact_probabilitySimplex.image_of_continuousOn hf).bddAbove ⟨x, hx, rfl⟩

theorem simplexMaximum_le [Nonempty V] {f : (V → ℝ) → ℝ} {b : ℝ}
    (h : ∀ x ∈ probabilitySimplex V, f x ≤ b) : simplexMaximum f ≤ b :=
  csSup_le (probabilitySimplex_nonempty.image f) (by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx)

theorem simplexMaximum_mono [Nonempty V] {f g : (V → ℝ) → ℝ}
    (hg : ContinuousOn g (probabilitySimplex V))
    (hfg : ∀ x ∈ probabilitySimplex V, f x ≤ g x) :
    simplexMaximum f ≤ simplexMaximum g := by
  apply simplexMaximum_le
  intro x hx
  exact (hfg x hx).trans (le_simplexMaximum hg hx)

end SingleSpectrum
