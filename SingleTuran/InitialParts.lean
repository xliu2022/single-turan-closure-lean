/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.BinaryLabels
public import SingleTuran.TraceTransport

/-! # Disjoint fixed-count parts depend on one common factor -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*}

theorem coordinate_eq_of_disjoint_ones
    (f q : (∀ i, V i) → ℕ) (i j : ι)
    (g : V i → ℕ) (k : V j → ℕ)
    (hf : ∀ x, f x = g (x i)) (hq : ∀ x, q x = k (x j))
    (hfne : ∃ x, f x = 1) (hqne : ∃ x, q x = 1)
    (hdisjoint : ∀ x, ¬ (f x = 1 ∧ q x = 1)) : i = j := by
  classical
  by_contra hij
  obtain ⟨x, hx⟩ := hfne
  obtain ⟨y, hy⟩ := hqne
  let z := Function.update x j (y j)
  apply hdisjoint z
  constructor
  · rw [hf]
    simpa [z, Function.update_of_ne hij] using (hf x).symm.trans hx
  · rw [hq]
    simpa [z] using (hq y).symm.trans hy

theorem common_coordinate_of_disjoint_nonempty_indicators
    {P : Type*} [Nonempty P] (f : P → (∀ i, V i) → ℕ)
    (hne : ∀ p, ∃ x, f p x = 1)
    (hdisjoint : ∀ p q, p ≠ q → ∀ x, ¬ (f p x = 1 ∧ f q x = 1))
    (hcoordinate : ∀ p, ∃ i : ι, ∃ g : V i → ℕ, ∀ x, f p x = g (x i)) :
    ∃ h : ι, ∀ p, ∃ g : V h → ℕ, ∀ x, f p x = g (x h) := by
  classical
  let p₀ : P := Classical.choice inferInstance
  obtain ⟨h, g₀, hg₀⟩ := hcoordinate p₀
  refine ⟨h, ?_⟩
  intro p
  by_cases hp : p = p₀
  · subst p
    exact ⟨g₀, hg₀⟩
  obtain ⟨i, g, hg⟩ := hcoordinate p
  have hih := coordinate_eq_of_disjoint_ones (f p) (f p₀) i h g g₀ hg hg₀
    (hne p) (hne p₀) (hdisjoint p p₀ hp)
  subst i
  exact ⟨g, hg⟩

theorem exists_one_of_positive_binary_sum {A : Type*}
    (f : A → ℕ) (hbinary : ∀ x, f x ≤ 1) (e : Finset A)
    (hpos : 0 < ∑ x ∈ e, f x) : ∃ x, f x = 1 := by
  by_contra h
  push Not at h
  have hz : (∑ x ∈ e, f x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hb := hbinary x
    have hn := h x
    omega
  omega

theorem internal_binary_sum_not_constant {A : Type*}
    (f : A → ℕ) (hbinary : ∀ x, f x ≤ 1) (e : Finset A) (c : ℕ)
    (hc : 0 < c ∧ c < e.card) (hsum : (∑ x ∈ e, f x) = c) :
    ¬ ∃ k : ℕ, ∀ x, f x = k := by
  rintro ⟨k, hk⟩
  obtain ⟨x, hx⟩ := exists_one_of_positive_binary_sum f hbinary e (hsum ▸ hc.1)
  have hk1 : k = 1 := (hk x).symm.trans hx
  have hh : (∑ x ∈ e, f x) = e.card := by simp [hk, hk1]
  omega

variable {r : ℕ} [Fintype ι] [Nonempty ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The common-coordinate step for the two ordinary parts and every
individual anchor in the initial-interval construction. -/
theorem fixed_internal_parts_common_coordinate
    {P : Type*} [Nonempty P]
    (H : ∀ i, RGraph r (V i)) (hr : 3 ≤ r)
    (hH : ∀ i, (H i).TwoCovered) (hedge : ∀ i, (H i).edges.Nonempty)
    (f : P → (∀ i, V i) → ℕ) (hbinary : ∀ p x, f p x ≤ 1)
    (count : P → ℕ) (hcount : ∀ p, 0 < count p ∧ count p < r)
    (hsums : ∀ p e, e ∈ (pi H).edges → (∑ x ∈ e, f p x) = count p)
    (hdisjoint : ∀ p q, p ≠ q → ∀ x, ¬ (f p x = 1 ∧ f q x = 1)) :
    ∃ h : ι, ∀ p, ∃ g : V h → ℕ, ∀ x, f p x = g (x h) := by
  classical
  obtain ⟨e₀, he₀⟩ := pi_edges_nonempty H hedge
  have hne (p : P) : ∃ x, f p x = 1 :=
    exists_one_of_positive_binary_sum (f p) (hbinary p) e₀
      (by rw [hsums p e₀ he₀]; exact (hcount p).1)
  apply common_coordinate_of_disjoint_nonempty_indicators f hne hdisjoint
  intro p
  have hsep : SeparatedCounts ({count p} : Set ℕ) := by
    intro a ha b hb hab
    simp only [Set.mem_singleton_iff] at ha hb
    omega
  rcases separated_edge_sums_coordinate H hr hH hedge (f p) (hbinary p) hsep
      (by intro e he; simpa only [Set.mem_singleton_iff] using hsums p e he) with
    hconst | hcoord
  · exact False.elim (internal_binary_sum_not_constant (f p) (hbinary p) e₀ (count p)
      (by rw [(pi H).uniform e₀ he₀]; exact hcount p) (hsums p e₀ he₀) hconst)
  · exact hcoord

/-- An exact target part count descends to the coordinate which determines
that part, since every factor edge extends to a product edge. -/
theorem factor_part_count_of_target_hom
    {W : Type*} [Fintype W] [DecidableEq W] (T : RGraph r W) (A : Finset W)
    (c : ℕ) (hc : ∀ e ∈ T.edges, (e ∩ A).card = c)
    (H : ∀ i, RGraph r (V i)) (hedge : ∀ i, (H i).edges.Nonempty)
    (φ : Hom (pi H) T) (h : ι) (U : Finset (V h))
    (hpart : ∀ x, φ x ∈ A ↔ x h ∈ U) :
    ∀ e ∈ (H h).edges, (e ∩ U).card = c := by
  intro e he
  obtain ⟨F, hF, hproj⟩ := exists_pi_edge_projection H hedge h he
  have hφ := card_image_inter_of_part_iff φ (coordinatePart h U) A
    (by intro x; simpa only [mem_coordinatePart] using hpart x) hF
  have hp := card_image_inter_of_part_iff (piProjection H h) (coordinatePart h U) U
    (by intro x; exact (mem_coordinatePart h U x).symm) hF
  have heq : (F.image φ ∩ A).card = (e ∩ U).card := by
    rw [hφ, ← hp]
    change ((F.image (fun x => x h)) ∩ U).card = (e ∩ U).card
    rw [hproj]
  rw [← heq]
  exact hc _ (φ.map_mem hF)

end SingleTuran
