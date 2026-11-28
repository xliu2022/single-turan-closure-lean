/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.Profile

/-! # Strict bounds for internal two-part profiles -/

@[expose] public section

namespace SingleTuran

open scoped BigOperators

theorem binomialWeight_pos (r d : ℕ) (hd : d ≤ r) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < binomialWeight r d p := by
  unfold binomialWeight
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hd) (pow_pos hp.1 d))
    (pow_pos (sub_pos.mpr hp.2) (r - d))

theorem profileMaximum_pos_of_coefficient {r : ℕ} {J : Finset ℕ} {b : ℕ → ℝ}
    (hb : ∀ d ∈ J, 0 ≤ b d) (hpos : ∃ d ∈ J, d ≤ r ∧ 0 < b d) :
    0 < profileMaximum r J b := by
  obtain ⟨d, hd, hdr, hbd⟩ := hpos
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hterm : 0 < b d * binomialWeight r d (1 / 2) :=
    mul_pos hbd (binomialWeight_pos r d hdr (by norm_num))
  have hsum : b d * binomialWeight r d (1 / 2) ≤ profilePolynomial r J b (1 / 2) :=
    Finset.single_le_sum (fun e he => mul_nonneg (hb e he) (binomialWeight_nonneg r e hp)) hd
  exact hterm.trans_le (hsum.trans (profilePolynomial_le_maximum r J b hp))

theorem profileMaximum_lt_one_of_internal_counts {r : ℕ} {J : Finset ℕ} {b : ℕ → ℝ}
    (hJ : ∀ d ∈ J, 0 < d ∧ d < r) (hb : ∀ d ∈ J, b d ≤ 1) :
    profileMaximum r J b < 1 := by
  obtain ⟨p, hp, hmax⟩ := profileMaximum_attained r J b
  rw [← hmax]
  have hbound : profilePolynomial r J b p ≤ ∑ d ∈ J, binomialWeight r d p := by
    apply Finset.sum_le_sum
    intro d hd
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hb d hd) (binomialWeight_nonneg r d hp)
  rcases eq_or_lt_of_le hp.2 with hp1 | hp1
  · subst p
    have hzero : profilePolynomial r J b 1 = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      simp [binomialWeight, Nat.sub_pos_of_lt (hJ d hd).2 |>.ne']
    rw [hzero]
    norm_num
  · have h0 : 0 ∉ J := by
      intro h
      have := (hJ 0 h).1
      omega
    have hins := sum_binomialWeight_le_one r (insert 0 J) (by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · omega
      · exact (hJ d hd).2.le) hp
    rw [Finset.sum_insert h0] at hins
    have hw : 0 < binomialWeight r 0 p := by
      simpa [binomialWeight] using pow_pos (sub_pos.mpr hp1) r
    linarith

end SingleTuran
