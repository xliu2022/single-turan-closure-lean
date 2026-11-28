/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCFContinuity

/-! # The symbolic branch overlap for the endpoint construction

The extreme constant sequences are separated uniformly by `25/84`.
The exact functional identities then compare adjacent branches after any
finite common prefix, as required in Li--Liu--Mubayi, Lemma 2.1(5).
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set

theorem cfDiagonal_min_gt {s : ℝ} (hs : s ∈ parameterInterval) :
    (53 / 14 : ℝ) < cfDiagonal (0 : Digit) s := by
  have hdiv : (5 : ℝ) / s ≤ 5 / (99 / 20 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs.1
  have hlow := hs.1
  have heq : cfDiagonal (0 : Digit) s = s - 5 / s := by simp [cfDiagonal, digitValue]
  rw [heq]
  norm_num at hdiv
  linarith

theorem cfDiagonal_max_lt {s : ℝ} (hs : s ∈ parameterInterval) :
    cfDiagonal (9 : Digit) s < (193 / 84 : ℝ) := by
  have hdiv : (14 : ℝ) / (101 / 20) ≤ 14 / s :=
    div_le_div_of_nonneg_left (by norm_num) (parameter_pos hs) hs.2
  have hupp := hs.2
  have heq : cfDiagonal (9 : Digit) s = s - 14 / s := by norm_num [cfDiagonal, digitValue]
  rw [heq]
  norm_num at hdiv
  linarith

theorem xi_min_lt_two_sevenths {s : ℝ} (hs : s ∈ parameterInterval) :
    xi (fun _ => (0 : Digit)) s < (2 / 7 : ℝ) := by
  have hκ := cfDiagonal_min_gt hs
  have hx := xi_mem_open_tailInterval (fun _ => (0 : Digit)) hs
  have hquad := xi_constant_quadratic (0 : Digit) hs
  by_contra h
  have hge : (2 / 7 : ℝ) ≤ xi (fun _ => (0 : Digit)) s := le_of_not_gt h
  have hfactor :
      (xi (fun _ => (0 : Digit)) s - 2 / 7) *
        (xi (fun _ => (0 : Digit)) s - 7 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hx.2])
  have hprod := mul_lt_mul_of_pos_right hκ hx.1
  nlinarith

theorem seven_twelfths_lt_xi_max {s : ℝ} (hs : s ∈ parameterInterval) :
    (7 / 12 : ℝ) < xi (fun _ => (9 : Digit)) s := by
  have hκ := cfDiagonal_max_lt hs
  have hx := xi_mem_open_tailInterval (fun _ => (9 : Digit)) hs
  have hquad := xi_constant_quadratic (9 : Digit) hs
  by_contra h
  have hle : xi (fun _ => (9 : Digit)) s ≤ (7 / 12 : ℝ) := le_of_not_gt h
  have hfactor :
      0 ≤ (xi (fun _ => (9 : Digit)) s - 7 / 12) *
        (xi (fun _ => (9 : Digit)) s - 12 / 7) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hprod := mul_lt_mul_of_pos_right hκ hx.1
  nlinarith

theorem xi_constant_gap {s : ℝ} (hs : s ∈ parameterInterval) :
    (25 / 84 : ℝ) < xi (fun _ => (9 : Digit)) s - xi (fun _ => (0 : Digit)) s := by
  have hlow := seven_twelfths_lt_xi_max hs
  have hhigh := xi_min_lt_two_sevenths hs
  linarith

theorem inv_parameter_lt_gap_constant {s : ℝ} (hs : s ∈ parameterInterval) :
    1 / s < (25 / 84 : ℝ) := by
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 99 / 20) hs.1
  norm_num at h
  rw [one_div]
  linarith

theorem cfStep_adjacent_constant_overlap {s : ℝ} (hs : s ∈ parameterInterval)
    {d e : Digit} (hde : e.val = d.val + 1) :
    cfStep e s (xi (fun _ => (0 : Digit)) s) ≤
      cfStep d s (xi (fun _ => (9 : Digit)) s) := by
  have hvalue : digitValue e = digitValue d + 1 := by
    dsimp [digitValue]
    rw [hde, Nat.cast_add, Nat.cast_one]
    ring
  have hdiag : cfDiagonal e s = cfDiagonal d s - 1 / s := by
    unfold cfDiagonal
    rw [hvalue, add_div]
    ring
  have hpos : 0 < cfDiagonal d s - xi (fun _ => (9 : Digit)) s := by
    linarith [cfDenominator_gt hs (xi_mem_tailInterval (fun _ => (9 : Digit)) hs) d]
  have hgap := (inv_parameter_lt_gap_constant hs).trans (xi_constant_gap hs)
  apply one_div_le_one_div_of_le hpos
  rw [hdiag]
  linarith

theorem cfPrefix_adjacent_constant_overlap (ω : ℕ → Digit) (n : ℕ)
    {s : ℝ} (hs : s ∈ parameterInterval) {d e : Digit} (hde : e.val = d.val + 1) :
    cfPrefix ω s n (cfStep e s (xi (fun _ => (0 : Digit)) s)) ≤
      cfPrefix ω s n (cfStep d s (xi (fun _ => (9 : Digit)) s)) :=
  cfPrefix_monotone ω hs n
    (cfStep_mapsTo hs e (xi_mem_tailInterval (fun _ => (0 : Digit)) hs))
    (cfStep_mapsTo hs d (xi_mem_tailInterval (fun _ => (9 : Digit)) hs))
    (cfStep_adjacent_constant_overlap hs hde)

def cfCons (d : Digit) (ω : ℕ → Digit) : ℕ → Digit
  | 0 => d
  | n + 1 => ω n

def cfSplice (ω : ℕ → Digit) (n : ℕ) (η : ℕ → Digit) : ℕ → Digit :=
  fun j => if j < n then ω j else η (j - n)

theorem cfPrefix_congr_prefix {ω η : ℕ → Digit} {n : ℕ}
    (h : ∀ j < n, ω j = η j) (s t : ℝ) : cfPrefix ω s n t = cfPrefix η s n t := by
  induction n generalizing ω η with
  | zero => rfl
  | succ n ih =>
    have hzero := h 0 (by omega)
    have hshift : ∀ j < n, cfShift ω 1 j = cfShift η 1 j := by
      intro j hj
      exact h (1 + j) (by omega)
    simp only [cfPrefix, hzero, ih hshift]

@[simp] theorem cfShift_cons (d : Digit) (ω : ℕ → Digit) : cfShift (cfCons d ω) 1 = ω := by
  funext j
  simp only [cfShift, Nat.one_add, cfCons]

@[simp] theorem cfShift_splice (ω : ℕ → Digit) (n : ℕ) (η : ℕ → Digit) :
    cfShift (cfSplice ω n η) n = η := by
  funext j
  simp only [cfShift, cfSplice, if_neg (by omega : ¬ n + j < n), Nat.add_sub_cancel_left]

theorem xi_cons (d : Digit) (ω : ℕ → Digit) {s : ℝ} (hs : s ∈ parameterInterval) :
    xi (cfCons d ω) s = cfStep d s (xi ω s) := by
  simpa only [cfCons, cfShift_cons] using xi_eq_cfStep (cfCons d ω) hs

theorem xi_splice (ω : ℕ → Digit) (n : ℕ) (η : ℕ → Digit)
    {s : ℝ} (hs : s ∈ parameterInterval) :
    xi (cfSplice ω n η) s = cfPrefix ω s n (xi η s) := by
  rw [xi_eq_prefix (cfSplice ω n η) hs n, cfShift_splice]
  apply cfPrefix_congr_prefix
  intro j hj
  simp only [cfSplice, if_pos hj]

/-- The full infinite-sequence formulation of the finite-prefix overlap. -/
theorem xi_adjacent_prefix_overlap (ω : ℕ → Digit) (n : ℕ)
    {s : ℝ} (hs : s ∈ parameterInterval) {d e : Digit} (hde : e.val = d.val + 1) :
    xi (cfSplice ω n (cfCons e (fun _ => (0 : Digit)))) s ≤
      xi (cfSplice ω n (cfCons d (fun _ => (9 : Digit)))) s := by
  rw [xi_splice ω n _ hs, xi_splice ω n _ hs, xi_cons _ _ hs, xi_cons _ _ hs]
  exact cfPrefix_adjacent_constant_overlap ω n hs hde

end SingleTuran.Endpoint
