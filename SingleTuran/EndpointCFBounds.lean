/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The elementary continued-fraction bounds of the endpoint source

This is the scalar part of Li--Liu--Mubayi, Lemma 2.1(1), with the exact
parameter interval and contraction constant from the supplied manuscript.
The root-resolvent identity and the hypergraph endpoint construction are
separate statements; this file does not assert the endpoint seed.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set

abbrev Digit := Fin 10

def digitValue (d : Digit) : ℝ := (d.val : ℝ) + 5

def parameterInterval : Set ℝ := Icc (99 / 20) (101 / 20)

def tailInterval : Set ℝ := Icc 0 (3 / 4)

noncomputable def cfDiagonal (d : Digit) (s : ℝ) : ℝ := s - digitValue d / s

noncomputable def cfStep (d : Digit) (s t : ℝ) : ℝ := 1 / (cfDiagonal d s - t)

theorem digitValue_bounds (d : Digit) : 5 ≤ digitValue d ∧ digitValue d ≤ 14 := by
  have h0 : (0 : ℝ) ≤ d.val := Nat.cast_nonneg _
  have h9 : (d.val : ℝ) ≤ 9 := by exact_mod_cast (show d.val ≤ 9 by omega)
  dsimp [digitValue]
  constructor <;> linarith

theorem parameter_pos {s : ℝ} (hs : s ∈ parameterInterval) : 0 < s := by
  have h := hs.1
  norm_num [parameterInterval] at h ⊢
  linarith

theorem cfDiagonal_gt {s : ℝ} (hs : s ∈ parameterInterval) (d : Digit) :
    (25 / 12 : ℝ) < cfDiagonal d s := by
  have hdiv : digitValue d / s ≤ 14 / (99 / 20 : ℝ) := by
    calc
      digitValue d / s ≤ 14 / s :=
        div_le_div_of_nonneg_right (digitValue_bounds d).2 (parameter_pos hs).le
      _ ≤ 14 / (99 / 20 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs.1
  have hlow := hs.1
  dsimp [cfDiagonal]
  norm_num at hdiv
  linarith

theorem cfDenominator_gt {s t : ℝ} (hs : s ∈ parameterInterval)
    (ht : t ∈ tailInterval) (d : Digit) :
    (4 / 3 : ℝ) < cfDiagonal d s - t := by
  have hd := cfDiagonal_gt hs d
  have htail := ht.2
  linarith

theorem cfStep_mem_open {s t : ℝ} (hs : s ∈ parameterInterval)
    (ht : t ∈ tailInterval) (d : Digit) : cfStep d s t ∈ Ioo 0 (3 / 4 : ℝ) := by
  have hden := cfDenominator_gt hs ht d
  have hpos : 0 < cfDiagonal d s - t := by linarith
  constructor
  · exact one_div_pos.mpr hpos
  · apply (div_lt_iff₀ hpos).mpr
    nlinarith

theorem cfStep_mapsTo {s : ℝ} (hs : s ∈ parameterInterval) (d : Digit) :
    MapsTo (cfStep d s) tailInterval tailInterval := by
  intro t ht
  have h := cfStep_mem_open hs ht d
  exact ⟨h.1.le, h.2.le⟩

/-- The contraction estimate is obtained from an exact reciprocal identity. -/
theorem cfStep_lipschitz {s t u : ℝ} (hs : s ∈ parameterInterval)
    (ht : t ∈ tailInterval) (hu : u ∈ tailInterval) (d : Digit) :
    |cfStep d s t - cfStep d s u| ≤ (9 / 16 : ℝ) * |t - u| := by
  have hdenT : 0 < cfDiagonal d s - t := by linarith [cfDenominator_gt hs ht d]
  have hdenU : 0 < cfDiagonal d s - u := by linarith [cfDenominator_gt hs hu d]
  have hT := cfStep_mem_open hs ht d
  have hU := cfStep_mem_open hs hu d
  have hid : cfStep d s t - cfStep d s u =
      (t - u) * cfStep d s t * cfStep d s u := by
    unfold cfStep
    field_simp [ne_of_gt hdenT, ne_of_gt hdenU]
    ring
  rw [hid, abs_mul, abs_mul, abs_of_pos hT.1, abs_of_pos hU.1]
  have hprod : cfStep d s t * cfStep d s u ≤ (9 / 16 : ℝ) := by
    have h := mul_le_mul hT.2.le hU.2.le hU.1.le (by norm_num : (0 : ℝ) ≤ 3 / 4)
    norm_num at h
    exact h
  have h := mul_le_mul_of_nonneg_left hprod (abs_nonneg (t - u))
  nlinarith

theorem cfStep_monotone {s : ℝ} (hs : s ∈ parameterInterval) (d : Digit) :
    MonotoneOn (cfStep d s) tailInterval := by
  intro t ht u hu htu
  have hdenU : 0 < cfDiagonal d s - u := by linarith [cfDenominator_gt hs hu d]
  exact one_div_le_one_div_of_le hdenU (sub_le_sub_left htu _)

theorem cfStep_monotone_digit {s t : ℝ} (hs : s ∈ parameterInterval)
    (ht : t ∈ tailInterval) {d e : Digit} (hde : d ≤ e) : cfStep d s t ≤ cfStep e s t := by
  have hvalues : digitValue d ≤ digitValue e := by
    have h : (d.val : ℝ) ≤ e.val := by exact_mod_cast hde
    dsimp [digitValue]
    linarith
  have hden : 0 < cfDiagonal e s - t := by linarith [cfDenominator_gt hs ht e]
  have hdiv := div_le_div_of_nonneg_right hvalues (parameter_pos hs).le
  apply one_div_le_one_div_of_le hden
  dsimp [cfDiagonal]
  linarith

theorem continuousOn_cfStep (d : Digit) :
    ContinuousOn (fun p : ℝ × ℝ => cfStep d p.1 p.2)
      (parameterInterval ×ˢ tailInterval) := by
  intro p hp
  have hs0 : p.1 ≠ 0 := ne_of_gt (parameter_pos hp.1)
  have hden0 : cfDiagonal d p.1 - p.2 ≠ 0 :=
    ne_of_gt (by linarith [cfDenominator_gt hp.1 hp.2 d])
  apply ContinuousAt.continuousWithinAt
  unfold cfStep cfDiagonal at *
  fun_prop

end SingleTuran.Endpoint
