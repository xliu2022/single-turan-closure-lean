/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Product
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Ring.Parity

/-! # Finite count consequences in the dominant-coordinate argument

These are exact finite lemmas used after sparse XOR normalization. In
particular, the tuple hypotheses in `dominant_coordinate_of_tuple_bounds`
are explicit; this lemma alone is not the draft's full Lemma 6.3.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

section Counts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, Nonempty (E i)]

/-- Choosing a maximum in every coordinate makes the dominant index uniform
over all edge tuples, rather than allowing it to vary with the tuple. -/
theorem dominant_coordinate_of_tuple_bounds
    (a : ∀ i, E i → ℕ) (maxCount : ι → ℕ) (lower upper : ℕ)
    (hmax : ∀ i x, a i x ≤ maxCount i)
    (hattain : ∀ i, ∃ x, a i x = maxCount i)
    (hlower : ∀ x : ∀ i, E i, lower ≤ ∑ i, a i (x i))
    (hupper : ∀ x : ∀ i, E i, (∑ i, a i (x i)) ≤ upper)
    (hminor : ∀ x : ∀ i, E i, ∃ h : ι,
      (∑ i ∈ Finset.univ.erase h, a i (x i)) ≤ 2) :
    ∃ h : ι,
      (∑ i ∈ Finset.univ.erase h, maxCount i) ≤ 2 ∧
      (∀ x, lower - 2 ≤ a h x ∧ a h x ≤ upper) ∧
      (∀ i, i ≠ h → maxCount i ≤ 2) := by
  classical
  choose peak hpeak using hattain
  obtain ⟨h, hh⟩ := hminor peak
  have hsum : (∑ i ∈ Finset.univ.erase h, maxCount i) ≤ 2 := by
    simpa only [hpeak] using hh
  refine ⟨h, hsum, ?_, ?_⟩
  · intro x
    let tuple := Function.update peak h x
    have hsmall : (∑ i ∈ Finset.univ.erase h, a i (tuple i)) ≤ 2 := by
      calc
        (∑ i ∈ Finset.univ.erase h, a i (tuple i)) ≤
            ∑ i ∈ Finset.univ.erase h, maxCount i :=
          Finset.sum_le_sum (fun i _ => hmax i _)
        _ ≤ 2 := hsum
    have heq := Finset.sum_erase_add (s := Finset.univ)
      (f := fun i => a i (tuple i)) (Finset.mem_univ h)
    have hl := hlower tuple
    have hu := hupper tuple
    have hav : a h (tuple h) = a h x := by simp [tuple]
    rw [hav] at heq
    omega
  · intro i hih
    have hi := Finset.single_le_sum (f := maxCount)
      (fun j _ => Nat.zero_le (maxCount j))
      (Finset.mem_erase.mpr ⟨hih, Finset.mem_univ i⟩)
    exact hi.trans hsum

/-- If all tuple sums are even, each individual coordinate has fixed parity. -/
theorem tuple_even_forces_coordinate_parity
    (a : ∀ i, E i → ℕ)
    (heven : ∀ x : ∀ i, E i, Even (∑ i, a i (x i)))
    (i : ι) (x y : E i) : a i x % 2 = a i y % 2 := by
  classical
  let base : ∀ i, E i := fun i => Classical.choice inferInstance
  let X := Function.update base i x
  let Y := Function.update base i y
  have hrest : (∑ j ∈ Finset.univ.erase i, a j (X j)) =
      ∑ j ∈ Finset.univ.erase i, a j (Y j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [X, Y, Function.update_of_ne hji]
  have hx := Finset.sum_erase_add (s := Finset.univ)
    (f := fun j => a j (X j)) (Finset.mem_univ i)
  have hy := Finset.sum_erase_add (s := Finset.univ)
    (f := fun j => a j (Y j)) (Finset.mem_univ i)
  have hxval : a i (X i) = a i x := by simp [X]
  have hyval : a i (Y i) = a i y := by simp [Y]
  rw [hxval, hrest] at hx
  rw [hyval] at hy
  obtain ⟨kx, hkx⟩ := heven X
  obtain ⟨ky, hky⟩ := heven Y
  omega

/-- Counts bounded by two and having a common parity are zero-or-two,
or are identically one. -/
theorem parity_classification_below_three {A : Type*} [Nonempty A]
    (a : A → ℕ) (hbound : ∀ x, a x ≤ 2)
    (hparity : ∀ x y, a x % 2 = a y % 2) :
    (∀ x, a x = 0 ∨ a x = 2) ∨ (∀ x, a x = 1) := by
  classical
  let x₀ : A := Classical.choice inferInstance
  by_cases hzero : a x₀ % 2 = 0
  · left
    intro x
    have h := hparity x x₀
    have hb := hbound x
    omega
  · right
    intro x
    have h := hparity x x₀
    have hb := hbound x
    have hb₀ := hbound x₀
    omega

end Counts

section HypergraphCounts

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- If every edge has exactly one one-labelled vertex in a pair-covered
hypergraph, that vertex is globally unique and belongs to every edge. -/
theorem exactly_one_label_is_universal
    {H : RGraph r V} (hH : H.TwoCovered) (hne : H.edges.Nonempty)
    (g : V → ℕ) (hbinary : ∀ v, g v ≤ 1)
    (hcount : ∀ e ∈ H.edges, (∑ v ∈ e, g v) = 1) :
    ∃ root : V, g root = 1 ∧ (∀ v, v ≠ root → g v = 0) ∧
      (∀ e ∈ H.edges, root ∈ e) := by
  classical
  obtain ⟨e, he⟩ := hne
  have hex : ∃ v ∈ e, g v = 1 := by
    by_contra h
    push Not at h
    have hz : ∑ v ∈ e, g v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have h₀ := h v hv
      have h₁ := hbinary v
      omega
    have ho := hcount e he
    omega
  obtain ⟨root, hroot, hgroot⟩ := hex
  have hother : ∀ v, v ≠ root → g v = 0 := by
    intro v hvr
    by_contra hgv
    have hvone : g v = 1 := by have hh := hbinary v; omega
    obtain ⟨a, ha, hva, hra⟩ := hH hvr
    have hsub : ({v, root} : Finset V) ⊆ a := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hva
      · exact (Finset.mem_singleton.mp hw) ▸ hra
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := g)
    rw [Finset.sum_pair hvr, hvone, hgroot, hcount a ha] at hh
    omega
  refine ⟨root, hgroot, hother, ?_⟩
  intro a ha
  by_contra hr
  have hz : ∑ v ∈ a, g v = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    exact hother v (fun hvroot => hr (hvroot ▸ hv))
  have ho := hcount a ha
  omega

end HypergraphCounts

end SingleTuran
