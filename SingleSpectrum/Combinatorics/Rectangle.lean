/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics

/-! # Zero-one rectangular rigidity

Lemma 2.3 of Chen--Liu, proved for arbitrary nonempty types. Finiteness is
unnecessary. The natural-valued form avoids coercions in indicator sums.
-/

@[expose] public section

namespace SingleSpectrum

/-- A zero-one matrix whose every rectangle has equal diagonal sums depends
on at most one coordinate. -/
theorem zero_one_rectangle {U V : Type*} [Nonempty U] [Nonempty V]
    (f : U → V → ℕ)
    (h01 : ∀ u v, f u v ≤ 1)
    (hrect : ∀ u u' v v', f u v + f u' v' = f u v' + f u' v) :
    (∃ g : U → ℕ, ∀ u v, f u v = g u) ∨
      (∃ h : V → ℕ, ∀ u v, f u v = h v) := by
  classical
  let u₀ : U := Classical.choice ‹Nonempty U›
  let v₀ : V := Classical.choice ‹Nonempty V›
  by_cases hcol : ∀ u, f u v₀ = f u₀ v₀
  · right
    refine ⟨f u₀, ?_⟩
    intro u v
    have hr := hrect u u₀ v v₀
    have hc := hcol u
    omega
  · push Not at hcol
    obtain ⟨u₁, hu₁⟩ := hcol
    have hrow : ∀ v, f u₀ v = f u₀ v₀ := by
      intro v
      have hr := hrect u₁ u₀ v v₀
      have h00 := h01 u₀ v₀
      have h10 := h01 u₁ v₀
      have h0v := h01 u₀ v
      have h1v := h01 u₁ v
      omega
    left
    refine ⟨fun u => f u v₀, ?_⟩
    intro u v
    change f u v = f u v₀
    have hr := hrect u u₀ v v₀
    have hv := hrow v
    omega

/-- The indicator-set formulation used for anchor inverse images. -/
theorem rectangle_indicator_depends_on_one_coordinate {U V : Type*}
    [Nonempty U] [Nonempty V] (s : Set (U × V)) [DecidablePred (· ∈ s)]
    (hrect : ∀ u u' v v',
      (if (u, v) ∈ s then 1 else 0 : ℕ) + (if (u', v') ∈ s then 1 else 0) =
      (if (u, v') ∈ s then 1 else 0) + (if (u', v) ∈ s then 1 else 0)) :
    (∃ a : Set U, ∀ u v, (u, v) ∈ s ↔ u ∈ a) ∨
      (∃ b : Set V, ∀ u v, (u, v) ∈ s ↔ v ∈ b) := by
  classical
  let f : U → V → ℕ := fun u v => if (u, v) ∈ s then 1 else 0
  have h01 : ∀ u v, f u v ≤ 1 := by
    intro u v
    dsimp [f]
    split_ifs <;> omega
  rcases zero_one_rectangle f h01 hrect with ⟨g, hg⟩ | ⟨h, hh⟩
  · left
    refine ⟨{u | g u = 1}, ?_⟩
    intro u v
    change ((u, v) ∈ s ↔ g u = 1)
    rw [← hg u v]
    simp [f]
  · right
    refine ⟨{v | h v = 1}, ?_⟩
    intro u v
    change ((u, v) ∈ s ↔ h v = 1)
    rw [← hh u v]
    simp [f]

end SingleSpectrum
