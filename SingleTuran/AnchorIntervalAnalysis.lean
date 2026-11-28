/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.AlphaAnalysis

/-! # Joining the initial anchor intervals

The elementary bound `p_s > 1/3` gives the positive endpoint
`3 * (1/3)^d`, uniformly for every `r>d`. This slightly smaller endpoint
is enough for the initial-interval step and needs no exponential limit.
-/

@[expose] public section

namespace SingleTuran

open Set

theorem alpha_add_lower {n : ℕ} (hn : 0 < n) (d : ℕ) :
    alpha n * (1 / 3 : ℝ) ^ d ≤ alpha (n + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    change alpha n * (1 / 3 : ℝ) ^ (d + 1) ≤ alpha ((n + d) + 1)
    rw [alpha_succ (by omega : 0 < n + d)]
    calc
      alpha n * (1 / 3 : ℝ) ^ (d + 1) =
          (alpha n * (1 / 3 : ℝ) ^ d) * (1 / 3 : ℝ) := by rw [pow_succ]; ring
      _ ≤ alpha (n + d) * (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ alpha (n + d) * upsilon (n + d + 1) 0 :=
        mul_le_mul_of_nonneg_left (one_third_lt_upsilon_zero (by omega)).le (alpha_nonneg _)

theorem alpha_div_shift_lower {d r : ℕ} (hdr : d < r) :
    (1 / 3 : ℝ) ^ d ≤ alpha r / alpha (r - d) := by
  have h := alpha_add_lower (n := r - d) (by omega) d
  rw [Nat.sub_add_cancel hdr.le] at h
  apply (le_div_iff₀ (alpha_pos (by omega : 0 < r - d))).mpr
  simpa only [mul_comm] using h

theorem anchor_interval_overlap (r : ℕ) {t : ℕ} (ht : 0 < t) :
    alpha r / alpha (t + 1) ≤ 3 * alpha r / alpha t := by
  have hp := one_third_lt_upsilon_zero (by omega : 2 ≤ t + 1)
  have hratio : alpha t ≤ 3 * alpha (t + 1) := by
    rw [alpha_succ ht]
    nlinarith [alpha_nonneg t]
  apply (div_le_div_iff₀ (alpha_pos (by omega : 0 < t + 1)) (alpha_pos ht)).mpr
  have h := mul_le_mul_of_nonneg_left hratio (alpha_nonneg r)
  nlinarith

theorem Icc_subset_of_overlap_right {C : Set ℝ} {a b c d : ℝ}
    (hleft : Icc a b ⊆ C) (hright : Icc c d ⊆ C) (hoverlap : c ≤ b) :
    Icc a d ⊆ C := by
  intro x hx
  by_cases hxb : x ≤ b
  · exact hleft ⟨hx.1, hxb⟩
  · exact hright ⟨hoverlap.trans (le_of_not_ge hxb), hx.2⟩

theorem anchor_intervals_glue {C : Set ℝ} (r n : ℕ)
    (hI : ∀ t : ℕ, 1 ≤ t → t ≤ n + 1 →
      Icc (alpha r / alpha t) (3 * alpha r / alpha t) ⊆ C) :
    Icc (alpha r) (3 * alpha r / alpha (n + 1)) ⊆ C := by
  revert hI
  induction n with
  | zero =>
    intro hI
    have ha : alpha 1 = (1 : ℝ) := by norm_num [alpha, Nat.factorial]
    simpa only [ha, div_one] using hI 1 (by omega) (by omega)
  | succ n ih =>
    intro hI
    have hprev := ih (fun t ht htn => hI t ht (by omega))
    exact Icc_subset_of_overlap_right hprev (hI (n + 2) (by omega) (by omega))
      (anchor_interval_overlap r (by omega : 0 < n + 1))

/-- The anchor intervals cover a fixed positive interval, independently of
the sufficiently large ambient uniformity. -/
theorem initial_interval_of_anchor_intervals {C : Set ℝ} {d r : ℕ} (hdr : d < r)
    (hI : ∀ t : ℕ, 1 ≤ t → t ≤ r - d →
      Icc (alpha r / alpha t) (3 * alpha r / alpha t) ⊆ C) :
    Icc (alpha r) (3 * (1 / 3 : ℝ) ^ d) ⊆ C := by
  have ht : 1 ≤ r - d := by omega
  have heq : r - d - 1 + 1 = r - d := Nat.sub_add_cancel ht
  have hglue := anchor_intervals_glue r (r - d - 1)
    (fun t ht₁ ht₂ => hI t ht₁ (by omega))
  rw [heq] at hglue
  have hend : 3 * (1 / 3 : ℝ) ^ d ≤ 3 * alpha r / alpha (r - d) := by
    have h := mul_le_mul_of_nonneg_left (alpha_div_shift_lower hdr) (by norm_num : (0 : ℝ) ≤ 3)
    simpa only [mul_div_assoc] using h
  exact fun _ hx => hglue ⟨hx.1, hx.2.trans hend⟩

end SingleTuran
