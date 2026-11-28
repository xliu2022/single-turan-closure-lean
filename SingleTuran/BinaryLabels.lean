/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CoordinateSwitch
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Binary labels on categorical products

Both conclusions of Lemma 2.2 of the manuscript.  The hypotheses concern
actual product edges, not an assumed rectangle identity.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Distinct allowed edge counts are separated by at least three. -/
def SeparatedCounts (J : Set ℕ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, a < b → a + 3 ≤ b

theorem separatedCounts_eq_of_close {J : Set ℕ} (hJ : SeparatedCounts J)
    {a b : ℕ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b + 2) (hba : b ≤ a + 2) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := hJ a ha b hb h; omega
  · exact h
  · have := hJ b hb a ha h; omega

theorem separated_counts_switchInvariant (H : ∀ i, RGraph r (V i))
    (f : (∀ i, V i) → ℕ) (h01 : ∀ x, f x ≤ 1)
    {J : Set ℕ} (hJ : SeparatedCounts J)
    (hsum : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J) :
    SwitchInvariant H (fun x => (f x : ℤ)) := by
  classical
  intro a hinj hedge i u v
  by_cases huv : u = v
  · subst v
    simp [switchCoordinate, Function.update_eq_self]
  let b := switchCoordinate a i u v
  have hbinj : ∀ j, Function.Injective (b j) := switchCoordinate_injective a hinj i u v
  have hbedge : ∀ j, Finset.univ.image (b j) ∈ (H j).edges := by
    intro j
    simpa only [b, switchCoordinate_image] using hedge j
  have hsum₁ : (∑ k, f (edgeRow a k)) ∈ J := by
    have h := hsum _ (pi_edge_of_enumerations H a hinj hedge)
    rwa [sum_pi_enumeration f a hinj] at h
  have hsum₂ : (∑ k, f (edgeRow b k)) ∈ J := by
    have h := hsum _ (pi_edge_of_enumerations H b hbinj hbedge)
    rwa [sum_pi_enumeration f b hbinj] at h
  have htail :
      (∑ k ∈ (Finset.univ.erase u).erase v, f (edgeRow b k)) =
      ∑ k ∈ (Finset.univ.erase u).erase v, f (edgeRow a k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show edgeRow b k = edgeRow a k from switchCoordinate_row_other a i u v k
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
  have ha₀ := h01 (edgeRow a u)
  have ha₁ := h01 (edgeRow a v)
  have hb₀ := h01 (edgeRow b u)
  have hb₁ := h01 (edgeRow b v)
  have hab : (∑ k, f (edgeRow a k)) ≤ (∑ k, f (edgeRow b k)) + 2 := by
    rw [sum_two_positions _ huv, sum_two_positions _ huv, htail]
    omega
  have hba : (∑ k, f (edgeRow b k)) ≤ (∑ k, f (edgeRow a k)) + 2 := by
    rw [sum_two_positions _ huv, sum_two_positions _ huv, htail]
    omega
  have heq := separatedCounts_eq_of_close hJ hsum₁ hsum₂ hab hba
  have hz := congrArg (fun n : ℕ => (n : ℤ)) heq
  simpa only [Nat.cast_sum, b] using hz

private theorem factor_card_ge {H : ∀ i, RGraph r (V i)}
    (hr : 3 ≤ r) (he : ∀ i, (H i).edges.Nonempty) (i : ι) :
    3 ≤ Fintype.card (V i) := by
  obtain ⟨e, he⟩ := he i
  exact hr.trans ((H i).uniform e he ▸ Finset.card_le_univ e)

/-- Lemma 2.2(i): separated counts force a constant label or one-coordinate
dependence. -/
theorem separated_edge_sums_coordinate (H : ∀ i, RGraph r (V i))
    (hr : 3 ≤ r) (hH : ∀ i, (H i).TwoCovered)
    (hedge : ∀ i, (H i).edges.Nonempty)
    (f : (∀ i, V i) → ℕ) (h01 : ∀ x, f x ≤ 1)
    {J : Set ℕ} (hJ : SeparatedCounts J)
    (hsum : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J) :
    (∃ c : ℕ, ∀ x, f x = c) ∨
      (∃ i : ι, ∃ g : V i → ℕ, ∀ x, f x = g (x i)) := by
  have hcard := factor_card_ge hr hedge
  letI : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp (by have := hcard i; omega)
  have hint := coordinateRectangles_of_switchInvariant H (fun x => (f x : ℤ))
    (separated_counts_switchInvariant H f h01 hJ hsum) (by omega) hH hcard
  apply binary_coordinate_rigidity f h01
  intro i x y a b
  have h := hint i x y a b
  dsimp only at h
  exact_mod_cast h

/-- Constant edge sums in an abelian group are invariant under every switch. -/
theorem constant_edge_sums_switchInvariant {G : Type*} [AddCommGroup G]
    (H : ∀ i, RGraph r (V i)) (f : (∀ i, V i) → G) (c : G)
    (hsum : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) = c) :
    SwitchInvariant H f := by
  classical
  intro a hinj hedge i u v
  let b := switchCoordinate a i u v
  have hbinj : ∀ j, Function.Injective (b j) := switchCoordinate_injective a hinj i u v
  have hbedge : ∀ j, Finset.univ.image (b j) ∈ (H j).edges := by
    intro j
    simpa only [b, switchCoordinate_image] using hedge j
  have h₁ := hsum _ (pi_edge_of_enumerations H a hinj hedge)
  have h₂ := hsum _ (pi_edge_of_enumerations H b hbinj hbedge)
  rw [sum_pi_enumeration f a hinj] at h₁
  rw [sum_pi_enumeration f b hbinj] at h₂
  exact h₁.trans h₂.symm

/-- Lemma 2.2(ii): even integer edge sums give an XOR decomposition into
coordinate labels.  Binary integer labels are the case used in the paper. -/
theorem even_edge_sums_xor (H : ∀ i, RGraph r (V i))
    (hr : 3 ≤ r) (hH : ∀ i, (H i).TwoCovered)
    (hedge : ∀ i, (H i).edges.Nonempty)
    (f : (∀ i, V i) → ℕ)
    (heven : ∀ e ∈ (pi H).edges, Even (∑ x ∈ e, f x)) :
    ∃ g : ∀ i, V i → ZMod 2, ∀ x, (f x : ZMod 2) = ∑ i, g i (x i) := by
  classical
  have hcard := factor_card_ge hr hedge
  letI : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp (by have := hcard i; omega)
  have hsum : ∀ e ∈ (pi H).edges, (∑ x ∈ e, (f x : ZMod 2)) = 0 := by
    intro e he
    simpa only [Nat.cast_sum] using (heven e he).natCast_zmod_two
  have hrect := coordinateRectangles_of_switchInvariant H (fun x => (f x : ZMod 2))
    (constant_edge_sums_switchInvariant H (fun x => (f x : ZMod 2)) 0 hsum)
    (by omega) hH hcard
  exact coordinateRectangles_eq_sum (fun x => (f x : ZMod 2)) hrect
    (fun i => Classical.choice inferInstance)

end SingleTuran
