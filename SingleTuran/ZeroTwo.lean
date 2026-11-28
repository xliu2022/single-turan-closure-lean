/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CountProfiles

/-! # Deleting the labelled part in the zero-or-two case

`A` is the set of vertices labelled zero.  Each edge has either zero or
two vertices outside `A`.  A pointwise analytic threshold bounds the gain
from the latter edges.  Above this threshold all Lagrangian mass can be
kept on `A`, so deleting its complement preserves the Lagrangian.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

/-- Pointwise form of the zero-or-two threshold; the variable is the mass
of the vertices labelled zero. -/
def IsZeroTwoThreshold (r : ℕ) (z : ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1,
    (r.choose 2 : ℝ) * (1 - p) ^ 2 * p ^ (r - 2) ≤ z * (1 - p ^ r)

theorem IsZeroTwoThreshold.mono {r : ℕ} {z w : ℝ} (hz : IsZeroTwoThreshold r z)
    (hzw : z ≤ w) : IsZeroTwoThreshold r w := by
  intro p hp
  exact (hz p hp).trans (mul_le_mul_of_nonneg_right hzw
    (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)))

theorem zeroTwo_expression_le_max {r : ℕ} {z b p : ℝ}
    (hz : IsZeroTwoThreshold r z) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    b * p ^ r + (r.choose 2 : ℝ) * (1 - p) ^ 2 * p ^ (r - 2) ≤ max b z := by
  have hpow : 0 ≤ p ^ r := pow_nonneg hp.1 r
  have hrest : 0 ≤ 1 - p ^ r := sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)
  have hb := mul_le_mul_of_nonneg_right (le_max_left b z) hpow
  have hz' := mul_le_mul_of_nonneg_right (le_max_right b z) hrest
  have ht := hz p hp
  nlinarith

def zeroTwoCoefficient (r : ℕ) (b : ℝ) (d : ℕ) : ℝ :=
  if d = r then b else 1

theorem profilePolynomial_zeroTwo (r : ℕ) (hr : 4 ≤ r) (b p : ℝ) :
    profilePolynomial r {r, r - 2} (zeroTwoCoefficient r b) p =
      b * p ^ r + (r.choose 2 : ℝ) * (1 - p) ^ 2 * p ^ (r - 2) := by
  have hne : r ≠ r - 2 := by omega
  have hsub : r - (r - 2) = 2 := by omega
  have hchoose : r.choose (r - 2) = r.choose 2 := Nat.choose_symm (by omega)
  simp [profilePolynomial, zeroTwoCoefficient, binomialWeight, hne, hne.symm,
    hsub, hchoose]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

theorem zeroTwo_counts_in_profile (H : RGraph r V) (A : Finset V)
    (hcounts : ∀ e ∈ H.edges, (e \ A).card = 0 ∨ (e \ A).card = 2) :
    ∀ e ∈ H.edges, (e ∩ A).card ∈ ({r, r - 2} : Finset ℕ) := by
  intro e he
  have hcard := Finset.card_inter_add_card_sdiff e A
  rw [H.uniform e he] at hcard
  rcases hcounts e he with hc | hc
  · have heq : (e ∩ A).card = r := by omega
    simp [heq]
  · have heq : (e ∩ A).card = r - 2 := by omega
    simp [heq]

theorem lagrangian_le_max_induce_of_zeroTwo (H : RGraph r V) (A : Finset V)
    (hr : 4 ≤ r) {z : ℝ} (hz : IsZeroTwoThreshold r z)
    (hcounts : ∀ e ∈ H.edges, (e \ A).card = 0 ∨ (e \ A).card = 2) :
    H.lagrangian ≤ max (H.induce A).lagrangian z := by
  have hJ : ∀ d ∈ ({r, r - 2} : Finset ℕ), 0 < d ∧ d ≤ r := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> omega
  have hb : ∀ d ∈ ({r, r - 2} : Finset ℕ),
      (partTrace H A d).lagrangian ≤ zeroTwoCoefficient r (H.induce A).lagrangian d := by
    intro d _
    by_cases hd : d = r
    · subst d
      simp [zeroTwoCoefficient]
    · simpa [zeroTwoCoefficient, hd] using (partTrace H A d).lagrangian_le_one
  refine (lagrangian_le_profileMaximum_of_trace H A {r, r - 2}
    (zeroTwoCoefficient r (H.induce A).lagrangian)
    (zeroTwo_counts_in_profile H A hcounts) hJ hb).trans ?_
  apply profileMaximum_le
  intro p hp
  rw [profilePolynomial_zeroTwo r hr]
  exact zeroTwo_expression_le_max hz hp

/-- Above the zero-or-two threshold, deleting all nonzero-labelled vertices
preserves the actual hypergraph Lagrangian. -/
theorem zeroTwo_deletion (H : RGraph r V) (A : Finset V)
    (hr : 4 ≤ r) {z : ℝ} (hz : IsZeroTwoThreshold r z)
    (hcounts : ∀ e ∈ H.edges, (e \ A).card = 0 ∨ (e \ A).card = 2)
    (hhigh : z < H.lagrangian) : (H.induce A).lagrangian = H.lagrangian := by
  apply le_antisymm
  · exact RGraph.lagrangian_mono (Finset.filter_subset _ _)
  · have h := lagrangian_le_max_induce_of_zeroTwo H A hr hz hcounts
    rcases (le_max_iff.mp h) with h | h
    · exact h
    · exact False.elim (not_le.mpr hhigh h)

def zeroLabelSet (f : V → ℕ) : Finset V := Finset.univ.filter (fun v => f v = 0)

theorem card_sdiff_zeroLabelSet_eq_sum (e : Finset V) (f : V → ℕ)
    (h01 : ∀ v, f v ≤ 1) : (e \ zeroLabelSet f).card = ∑ v ∈ e, f v := by
  have hfilter : e \ zeroLabelSet f = e.filter (fun v => f v = 1) := by
    ext v
    simp only [Finset.mem_sdiff, zeroLabelSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have h := h01 v
    constructor
    · rintro ⟨hv, hne⟩
      exact ⟨hv, by omega⟩
    · rintro ⟨hv, heq⟩
      exact ⟨hv, by omega⟩
  rw [hfilter, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  have h := h01 v
  split_ifs <;> omega

/-- Version in the binary integer labels used by the product rigidity lemma. -/
theorem zeroTwo_label_deletion (H : RGraph r V) (f : V → ℕ)
    (h01 : ∀ v, f v ≤ 1) (hr : 4 ≤ r) {z : ℝ} (hz : IsZeroTwoThreshold r z)
    (hsums : ∀ e ∈ H.edges, (∑ v ∈ e, f v) = 0 ∨ (∑ v ∈ e, f v) = 2)
    (hhigh : z < H.lagrangian) :
    (H.induce (zeroLabelSet f)).lagrangian = H.lagrangian := by
  apply zeroTwo_deletion H (zeroLabelSet f) hr hz (hhigh := hhigh)
  intro e he
  simpa only [card_sdiff_zeroLabelSet_eq_sum e f h01] using hsums e he

end SingleTuran
