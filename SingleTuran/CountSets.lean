/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.Profile
public import Mathlib.Algebra.Ring.Parity

/-! # The finite residue profiles and their erosions

The erosions are represented as finite sets of natural numbers by their
least required member.  This avoids truncated subtraction at zero. For the
draft's profiles, whose minimum is at least eight, these are exactly its
integer-defined sets `E₁(J)` and `E₂(J)`.
-/

@[expose] public section

namespace SingleTuran

open Finset

def erosionOne (J : Finset ℕ) : Finset ℕ :=
  (J.filter (fun d => d + 2 ∈ J)).image (fun d => d + 1)

def erosionTwo (J : Finset ℕ) : Finset ℕ :=
  (J.filter (fun d => d + 2 ∈ J ∧ d + 4 ∈ J)).image (fun d => d + 2)

theorem mem_erosionOne {J : Finset ℕ} {a : ℕ} :
    a ∈ erosionOne J ↔ 1 ≤ a ∧ a - 1 ∈ J ∧ a + 1 ∈ J := by
  constructor
  · rintro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    obtain ⟨hd, hd₂⟩ := mem_filter.mp hd
    simpa only [Nat.add_sub_cancel, Nat.add_assoc, one_add_one_eq_two] using
      (show 1 ≤ d + 1 ∧ d ∈ J ∧ d + 2 ∈ J from ⟨by omega, hd, hd₂⟩)
  · rintro ⟨ha, hleft, hright⟩
    exact mem_image.mpr ⟨a - 1,
      mem_filter.mpr ⟨hleft, by convert hright using 1 <;> omega⟩, by omega⟩

theorem mem_erosionTwo {J : Finset ℕ} {a : ℕ} :
    a ∈ erosionTwo J ↔ 2 ≤ a ∧ a - 2 ∈ J ∧ a ∈ J ∧ a + 2 ∈ J := by
  constructor
  · rintro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    obtain ⟨hd, hmid, hright⟩ := mem_filter.mp hd
    refine ⟨by omega, ?_, hmid, ?_⟩
    · simpa using hd
    · convert hright using 1 <;> omega
  · rintro ⟨ha, hleft, hmid, hright⟩
    exact mem_image.mpr ⟨a - 2,
      mem_filter.mpr ⟨hleft, by convert hmid using 1 <;> omega,
        by convert hright using 1 <;> omega⟩, by omega⟩

theorem erosionOne_mono {J K : Finset ℕ} (h : J ⊆ K) :
    erosionOne J ⊆ erosionOne K := by
  intro a ha
  obtain ⟨h₀, h₁, h₂⟩ := mem_erosionOne.mp ha
  exact mem_erosionOne.mpr ⟨h₀, h h₁, h h₂⟩

theorem erosionTwo_mono {J K : Finset ℕ} (h : J ⊆ K) :
    erosionTwo J ⊆ erosionTwo K := by
  intro a ha
  obtain ⟨h₀, h₁, h₂, h₃⟩ := mem_erosionTwo.mp ha
  exact mem_erosionTwo.mpr ⟨h₀, h h₁, h h₂, h h₃⟩

def residueProfile (lower upper : ℕ) : Finset ℕ :=
  (Icc lower upper).filter (fun d => d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4)

@[simp] theorem mem_residueProfile {lower upper d : ℕ} :
    d ∈ residueProfile lower upper ↔
      lower ≤ d ∧ d ≤ upper ∧ (d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4) := by
  simp only [residueProfile, mem_filter, mem_Icc]
  tauto

theorem residueProfile_even {lower upper d : ℕ}
    (hd : d ∈ residueProfile lower upper) : Even d := by
  rw [Nat.even_iff]
  have h := (mem_residueProfile.mp hd).2.2
  omega

theorem residueProfile_no_four {lower upper a : ℕ} :
    ¬ (a ∈ residueProfile lower upper ∧ a + 2 ∈ residueProfile lower upper ∧
      a + 4 ∈ residueProfile lower upper ∧ a + 6 ∈ residueProfile lower upper) := by
  rintro ⟨h₀, h₂, h₄, h₆⟩
  have h₀ := (mem_residueProfile.mp h₀).2.2
  have h₂ := (mem_residueProfile.mp h₂).2.2
  have h₄ := (mem_residueProfile.mp h₄).2.2
  have h₆ := (mem_residueProfile.mp h₆).2.2
  omega

theorem erosionOne_residueProfile {lower upper a : ℕ}
    (ha : a ∈ erosionOne (residueProfile lower upper)) :
    lower + 1 ≤ a ∧ a + 1 ≤ upper ∧ (a % 8 = 1 ∨ a % 8 = 3) := by
  obtain ⟨ha₀, hleft, hright⟩ := mem_erosionOne.mp ha
  have hl := mem_residueProfile.mp hleft
  have hr := mem_residueProfile.mp hright
  omega

theorem erosionTwo_residueProfile {lower upper a : ℕ}
    (ha : a ∈ erosionTwo (residueProfile lower upper)) :
    lower + 2 ≤ a ∧ a + 2 ≤ upper ∧ a % 8 = 2 := by
  obtain ⟨ha₀, hleft, hmid, hright⟩ := mem_erosionTwo.mp ha
  have hl := mem_residueProfile.mp hleft
  have hm := mem_residueProfile.mp hmid
  have hr := mem_residueProfile.mp hright
  omega

theorem kappa_mono (r : ℕ) {J K : Finset ℕ} (h : J ⊆ K) :
    kappa r J ≤ kappa r K := by
  apply profileMaximum_le
  intro p hp
  refine le_trans ?_ (profilePolynomial_le_maximum r K (fun _ => 1) hp)
  simp only [profilePolynomial, one_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun d _ _ => binomialWeight_nonneg r d hp)

end SingleTuran
