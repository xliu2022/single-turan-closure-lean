/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.BinaryLabels
public import SingleTuran.DominantCounts
public import SingleTuran.DominantNormalization
public import SingleTuran.DominantPlacement

/-! # One dominant coordinate for short even profiles

This is the actual product-hypergraph statement of Lemma 6.3. In particular,
the XOR decomposition, normalization, total-token bound, and the three-pair
contradiction are all derived, rather than listed as hypotheses.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem sparse_tuple_count_mem
    (H : ∀ i, RGraph r (V i)) (J : Set ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (e : ∀ i, Finset (V i)) (he : ∀ i, e i ∈ (H i).edges)
    (hsize : (∑ i, ∑ v ∈ e i, (g i v).val) ≤ r) :
    (∑ i, ∑ v ∈ e i, (g i v).val) ∈ J := by
  classical
  obtain ⟨pos, a, hi, ha, hm⟩ := exists_disjoint_ones_enumerations H e he g hsize
  have hh := hcounts _ (pi_edge_of_enumerations H a hi (fun i => ha i ▸ he i))
  rw [sum_pi_enumeration f a hi] at hh
  change (∑ k, f (edgeRow a k)) ∈ J at hh
  rwa [disjoint_matching_row_count e g pos a hm f hbinary hxor] at hh

theorem sparse_tuple_minor_bound
    (H : ∀ i, RGraph r (V i)) (J : Set ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (e : ∀ i, Finset (V i)) (he : ∀ i, e i ∈ (H i).edges)
    (hlower : 8 ≤ ∑ i, ∑ v ∈ e i, (g i v).val)
    (hsize : (∑ i, ∑ v ∈ e i, (g i v).val) ≤ r) :
    ∃ h : ι, (∑ i ∈ Finset.univ.erase h, ∑ v ∈ e i, (g i v).val) ≤ 2 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨pos, a, hi, ha, hm⟩ := exists_disjoint_ones_enumerations H e he g hsize
  have hcard : 8 ≤ (Finset.univ : Finset (OneToken e g)).card := by
    rw [Finset.card_univ, oneToken_card]
    exact hlower
  have houtside (i : ι) : 3 ≤
      (Finset.univ.filter (fun t : OneToken e g => t.1 ≠ i)).card := by
    rw [oneToken_outside_card]
    have hh := h i
    omega
  obtain ⟨P⟩ := exists_three_disjoint_cross_pairs
    (Finset.univ : Finset (OneToken e g)) Sigma.fst hcard houtside
  let left := fun k => pos (P.left k)
  let right := fun k => pos (P.right k)
  let coord := fun k => (P.right k).1
  have hmerge (k : Fin 3) : MergeablePair f g a (coord k) (left k) (right k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [disjoint_matching_row_indicator e g pos a hm f hbinary hxor]
      exact ite_eq_left (Finset.mem_image.mpr ⟨P.left k, Finset.mem_univ _, rfl⟩)
    · rw [disjoint_matching_row_indicator e g pos a hm f hbinary hxor]
      exact ite_eq_left (Finset.mem_image.mpr ⟨P.right k, Finset.mem_univ _, rfl⟩)
    · have hh := disjoint_matching_token_labels e g pos a hm (P.left k) (coord k)
      simpa only [coord, left, ite_eq_right (Ne.symm (P.different_colours k))] using hh
    · have hh := disjoint_matching_token_labels e g pos a hm (P.right k) (coord k)
      simpa [coord, right] using hh
  obtain ⟨b, hb⟩ := three_merges_force_four_counts H J f hbinary g hxor hcounts
    a hi (fun i => ha i ▸ he i) coord left right
    (pos.injective.comp P.left_injective) (pos.injective.comp P.right_injective)
    (fun i j hij => P.cross_ne i j (pos.injective hij)) hmerge
  exact hshort b hb

/-- Lemma 6.3, expressed using a lower and upper bound for the allowed
profile counts. Taking `lower = min J` and `M = max J` gives the manuscript
statement. `ZMod 2` functions are binary labels. -/
theorem dominant_coordinate_of_short_even_profiles
    (H : ∀ i, RGraph r (V i)) (hH : ∀ i, (H i).TwoCovered)
    (hne : ∀ i, (H i).edges.Nonempty)
    (J : Set ℕ) (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J) :
    ∃ g : ∀ i, V i → ZMod 2, ∃ h : ι,
      (∀ x, (f x : ZMod 2) = ∑ i, g i (x i)) ∧
      (∀ e ∈ (H h).edges, lower - 2 ≤ (∑ v ∈ e, (g h v).val) ∧
        (∑ v ∈ e, (g h v).val) ≤ M) ∧
      (∑ i ∈ Finset.univ.erase h,
        (H i).edges.sup (fun e => ∑ v ∈ e, (g i v).val)) ≤ 2 ∧
      (∀ i, i ≠ h →
        (∀ e ∈ (H i).edges, (∑ v ∈ e, (g i v).val) = 0 ∨
          (∑ v ∈ e, (g i v).val) = 2) ∨
        (∃ root : V i, g i root = 1 ∧ (∀ v, v ≠ root → g i v = 0) ∧
          ∀ e ∈ (H i).edges, root ∈ e)) := by
  classical
  obtain ⟨e₀, he₀⟩ := pi_edges_nonempty H hne
  have hLM := hJbounds _ (hcounts e₀ he₀)
  have hr3 : 3 ≤ r := by omega
  have hMr : M ≤ r := by omega
  obtain ⟨g₀, hxor₀⟩ := even_edge_sums_xor H hr3 hH hne f
    (fun e he => hJeven _ (hcounts e he))
  obtain ⟨g, hxor, hhalf, htotal⟩ := sparse_xor_normalization H hne f hbinary g₀ hxor₀ M hr
    (fun e he => (hJbounds _ (hcounts e he)).2)
  let E := fun i => {e : Finset (V i) // e ∈ (H i).edges}
  letI : ∀ i, Nonempty (E i) := fun i => ⟨⟨(hne i).choose, (hne i).choose_spec⟩⟩
  let count : ∀ i, E i → ℕ := fun i e => ∑ v ∈ e.val, (g i v).val
  let maxCount := fun i => (H i).edges.sup (fun e => ∑ v ∈ e, (g i v).val)
  have hmax (i : ι) (e : E i) : count i e ≤ maxCount i := by
    exact Finset.le_sup (f := fun e => ∑ v ∈ e, (g i v).val) e.property
  have hattain (i : ι) : ∃ e : E i, count i e = maxCount i := by
    obtain ⟨e, he, hh⟩ := Finset.exists_mem_eq_sup (H i).edges (hne i)
      (fun e => ∑ v ∈ e, (g i v).val)
    exact ⟨⟨e, he⟩, hh.symm⟩
  have hmem (x : ∀ i, E i) : (∑ i, count i (x i)) ∈ J :=
    sparse_tuple_count_mem H J f hbinary g hxor hcounts
      (fun i => (x i).val) (fun i => (x i).property)
      ((htotal _ (fun i => (x i).property)).trans hMr)
  have hminor (x : ∀ i, E i) : ∃ h : ι,
      (∑ i ∈ Finset.univ.erase h, count i (x i)) ≤ 2 :=
    sparse_tuple_minor_bound H J f hbinary g hxor hcounts hshort
      (fun i => (x i).val) (fun i => (x i).property)
      (hlower.trans (hJbounds _ (hmem x)).1)
      ((htotal _ (fun i => (x i).property)).trans hMr)
  obtain ⟨h, hmaxsum, hmain, hminorMax⟩ := dominant_coordinate_of_tuple_bounds
    count maxCount lower M hmax hattain
    (fun x => (hJbounds _ (hmem x)).1)
    (fun x => htotal _ (fun i => (x i).property)) hminor
  refine ⟨g, h, hxor, ?_, hmaxsum, ?_⟩
  · intro e he
    exact hmain ⟨e, he⟩
  · intro i hih
    have hbound (e : E i) : count i e ≤ 2 := (hmax i e).trans (hminorMax i hih)
    have hparity (e e' : E i) : count i e % 2 = count i e' % 2 :=
      tuple_even_forces_coordinate_parity count (fun x => hJeven _ (hmem x)) i e e'
    rcases parity_classification_below_three (count i) hbound hparity with heven | hone
    · left
      intro e he
      exact heven ⟨e, he⟩
    · right
      obtain ⟨root, hroot, hother, huniversal⟩ := exactly_one_label_is_universal
        (hH i) (hne i) (fun v => (g i v).val)
        (fun v => by have hh := (g i v).val_lt; omega)
        (fun e he => hone ⟨e, he⟩)
      refine ⟨root, (ZMod.val_eq_one (by decide) _).mp hroot, ?_, huniversal⟩
      intro v hv
      exact (ZMod.val_eq_zero _).mp (hother v hv)

end SingleTuran
