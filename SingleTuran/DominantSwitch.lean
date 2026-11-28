/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CoordinateSwitch
public import Mathlib.Data.ZMod.Basic

/-! # Merging two one-positions by a coordinate switch -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

theorem binary_natCast_injective {m n : ℕ} (hm : m ≤ 1) (hn : n ≤ 1)
    (h : (m : ZMod 2) = (n : ZMod 2)) : m = n := by
  have hv := congrArg ZMod.val h
  simp only [ZMod.val_natCast] at hv
  omega

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The XOR changes by exactly the change of the selected coordinate. -/
theorem xor_change_coordinate (f : (∀ i, V i) → ℕ) (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (x : ∀ i, V i) (i : ι) (v : V i) :
    (f (Function.update x i v) : ZMod 2) + g i (x i) =
      (f x : ZMod 2) + g i v := by
  classical
  have hu : (fun j => g j (Function.update x i v j)) =
      Function.update (fun j => g j (x j)) i (g i v) := by
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [hji]
  have ho : (∑ j, g j (x j)) =
      g i (x i) + ∑ j ∈ Finset.univ \ {i}, g j (x j) := by
    have hh := Finset.sum_update_of_mem (Finset.mem_univ i)
      (fun j => g j (x j)) (g i (x i))
    simpa only [Function.update_eq_self] using hh
  rw [hxor, hxor, hu, Finset.sum_update_of_mem (Finset.mem_univ i), ho]
  abel

/-- A switch that moves one one-labelled token onto a one from another
factor decreases the XOR edge count by exactly two. -/
theorem merging_switch_decreases_count
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (a : ∀ i, Fin r → V i) (i : ι) (u v : Fin r) (huv : u ≠ v)
    (hu : f (edgeRow a u) = 1) (hv : f (edgeRow a v) = 1)
    (hgu : g i (a i u) = 0) (hgv : g i (a i v) = 1) :
    (∑ k, f (edgeRow (switchCoordinate a i u v) k)) + 2 =
      ∑ k, f (edgeRow a k) := by
  classical
  have honeone : (1 : ZMod 2) + 1 = 0 := by decide
  have hnew_u : f (edgeRow (switchCoordinate a i u v) u) = 0 := by
    have hh := xor_change_coordinate f g hxor (edgeRow a u) i (a i v)
    change (f (Function.update (edgeRow a u) i (a i v)) : ZMod 2) + g i (a i u) =
      (f (edgeRow a u) : ZMod 2) + g i (a i v) at hh
    rw [hgu, hgv, hu, Nat.cast_one, add_zero, honeone] at hh
    rw [switchCoordinate_row_left]
    exact binary_natCast_injective (hbinary _) (by omega) hh
  have hnew_v : f (edgeRow (switchCoordinate a i u v) v) = 0 := by
    have hh := xor_change_coordinate f g hxor (edgeRow a v) i (a i u)
    change (f (Function.update (edgeRow a v) i (a i u)) : ZMod 2) + g i (a i v) =
      (f (edgeRow a v) : ZMod 2) + g i (a i u) at hh
    rw [hgu, hgv, hv, Nat.cast_one, add_zero] at hh
    have hh' : (f (Function.update (edgeRow a v) i (a i u)) : ZMod 2) + 1 = 0 + 1 := by
      simpa using hh
    rw [switchCoordinate_row_right]
    exact binary_natCast_injective (hbinary _) (by omega) (add_right_cancel hh')
  have htail :
      (∑ k ∈ (Finset.univ.erase u).erase v, f (edgeRow (switchCoordinate a i u v) k)) =
        ∑ k ∈ (Finset.univ.erase u).erase v, f (edgeRow a k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [switchCoordinate_row_other a i u v k
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
  rw [sum_two_positions _ huv, sum_two_positions _ huv, hnew_u, hnew_v, hu, hv, htail]
  omega

/-- Conditions for merging two one-positions by a single coordinate swap. -/
def MergeablePair (f : (∀ i, V i) → ℕ) (g : ∀ i, V i → ZMod 2)
    (a : ∀ i, Fin r → V i) (i : ι) (u v : Fin r) : Prop :=
  f (edgeRow a u) = 1 ∧ f (edgeRow a v) = 1 ∧
    g i (a i u) = 0 ∧ g i (a i v) = 1

theorem mergeablePair_preserved
    (f : (∀ i, V i) → ℕ) (g : ∀ i, V i → ZMod 2)
    (a : ∀ i, Fin r → V i) (i j : ι) (u v x y : Fin r)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hm : MergeablePair f g a i u v) :
    MergeablePair f g (switchCoordinate a j x y) i u v := by
  have hu := switchCoordinate_row_other a j x y u hux huy
  have hv := switchCoordinate_row_other a j x y v hvx hvy
  have hgu := congrFun hu i
  have hgv := congrFun hv i
  rcases hm with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu]; exact h₁
  · rw [hv]; exact h₂
  · change g i (edgeRow (switchCoordinate a j x y) u i) = 0
    rw [hgu]; exact h₃
  · change g i (edgeRow (switchCoordinate a j x y) v i) = 1
    rw [hgv]; exact h₄

/-- Three disjoint mergeable pairs force four consecutive even counts to
be allowed. All four counts are realised by actual product edges. -/
theorem three_merges_force_four_counts [Nonempty ι]
    (H : ∀ i, RGraph r (V i)) (J : Set ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (a : ∀ i, Fin r → V i) (hinj : ∀ i, Function.Injective (a i))
    (hedge : ∀ i, Finset.univ.image (a i) ∈ (H i).edges)
    (coord : Fin 3 → ι) (left right : Fin 3 → Fin r)
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hcross : ∀ i j, left i ≠ right j)
    (hmerge : ∀ k, MergeablePair f g a (coord k) (left k) (right k)) :
    ∃ b : ℕ, b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J := by
  classical
  let a₁ := switchCoordinate a (coord 0) (left 0) (right 0)
  let a₂ := switchCoordinate a₁ (coord 1) (left 1) (right 1)
  let a₃ := switchCoordinate a₂ (coord 2) (left 2) (right 2)
  have hremain (k l : Fin 3) (hkl : k ≠ l) :
      left k ≠ left l ∧ left k ≠ right l ∧
        right k ≠ left l ∧ right k ≠ right l :=
    ⟨fun h => hkl (hleft h), hcross k l, (hcross l k).symm, fun h => hkl (hright h)⟩
  have hm₁ : MergeablePair f g a₁ (coord 1) (left 1) (right 1) := by
    have hs := hremain 1 0 (by decide)
    exact mergeablePair_preserved f g a (coord 1) (coord 0)
      (left 1) (right 1) (left 0) (right 0) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (hmerge 1)
  have hm₂ : MergeablePair f g a₂ (coord 2) (left 2) (right 2) := by
    have hs₀ := hremain 2 0 (by decide)
    have hs₁ := hremain 2 1 (by decide)
    have hh := mergeablePair_preserved f g a (coord 2) (coord 0)
      (left 2) (right 2) (left 0) (right 0)
      hs₀.1 hs₀.2.1 hs₀.2.2.1 hs₀.2.2.2 (hmerge 2)
    exact mergeablePair_preserved f g a₁ (coord 2) (coord 1)
      (left 2) (right 2) (left 1) (right 1)
      hs₁.1 hs₁.2.1 hs₁.2.2.1 hs₁.2.2.2 hh
  have hd₀ := merging_switch_decreases_count f hbinary g hxor a
    (coord 0) (left 0) (right 0) (hcross 0 0)
    (hmerge 0).1 (hmerge 0).2.1 (hmerge 0).2.2.1 (hmerge 0).2.2.2
  have hd₁ := merging_switch_decreases_count f hbinary g hxor a₁
    (coord 1) (left 1) (right 1) (hcross 1 1)
    hm₁.1 hm₁.2.1 hm₁.2.2.1 hm₁.2.2.2
  have hd₂ := merging_switch_decreases_count f hbinary g hxor a₂
    (coord 2) (left 2) (right 2) (hcross 2 2)
    hm₂.1 hm₂.2.1 hm₂.2.2.1 hm₂.2.2.2
  have hallowed (b : ∀ i, Fin r → V i)
      (hb : ∀ i, Function.Injective (b i))
      (he : ∀ i, Finset.univ.image (b i) ∈ (H i).edges) :
      (∑ k, f (edgeRow b k)) ∈ J := by
    have hh := hcounts _ (pi_edge_of_enumerations H b hb he)
    rw [sum_pi_enumeration f b hb] at hh
    exact hh
  have hi₁ := switchCoordinate_injective a hinj (coord 0) (left 0) (right 0)
  have he₁ (i : ι) : Finset.univ.image (a₁ i) ∈ (H i).edges := by
    dsimp [a₁]
    rw [switchCoordinate_image]
    exact hedge i
  have hi₂ := switchCoordinate_injective a₁ hi₁ (coord 1) (left 1) (right 1)
  have he₂ (i : ι) : Finset.univ.image (a₂ i) ∈ (H i).edges := by
    dsimp [a₂]
    rw [switchCoordinate_image]
    exact he₁ i
  have hi₃ := switchCoordinate_injective a₂ hi₂ (coord 2) (left 2) (right 2)
  have he₃ (i : ι) : Finset.univ.image (a₃ i) ∈ (H i).edges := by
    dsimp [a₃]
    rw [switchCoordinate_image]
    exact he₂ i
  have h₀ := hallowed a hinj hedge
  have h₁ := hallowed a₁ hi₁ he₁
  have h₂ := hallowed a₂ hi₂ he₂
  have h₃ := hallowed a₃ hi₃ he₃
  change (∑ k, f (edgeRow a₁ k)) + 2 = ∑ k, f (edgeRow a k) at hd₀
  change (∑ k, f (edgeRow a₂ k)) + 2 = ∑ k, f (edgeRow a₁ k) at hd₁
  change (∑ k, f (edgeRow a₃ k)) + 2 = ∑ k, f (edgeRow a₂ k) at hd₂
  refine ⟨∑ k, f (edgeRow a₃ k), h₃, ?_, ?_, ?_⟩
  · simpa only [hd₂] using h₂
  · have heq : (∑ k, f (edgeRow a₃ k)) + 4 = ∑ k, f (edgeRow a₁ k) := by omega
    simpa only [heq] using h₁
  · have heq : (∑ k, f (edgeRow a₃ k)) + 6 = ∑ k, f (edgeRow a k) := by omega
    simpa only [heq] using h₀

end SingleTuran
