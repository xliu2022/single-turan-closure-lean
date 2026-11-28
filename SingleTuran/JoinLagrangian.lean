/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.SumJoins
public import SingleTuran.BinomialOptimization
public import SingleTuran.InitialGap

/-! # Exact Lagrangian of a disjoint join -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

theorem joinMean_mem_unitInterval (a b : ℕ) (hab : 0 < a + b) :
    (a : ℝ) / (a + b : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hsum : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast hab
  refine ⟨div_nonneg (Nat.cast_nonneg _) hsum.le, ?_⟩
  apply (div_le_one hsum).mpr
  exact_mod_cast Nat.le_add_right a b

section Weights

variable {V W : Type*} [Fintype V] [Fintype W]

def sumWeight (x : V → ℝ) (y : W → ℝ) (p : ℝ) : V ⊕ W → ℝ :=
  Sum.elim (fun v => p * x v) (fun w => (1 - p) * y w)

theorem sumWeight_mem_simplex {x : V → ℝ} {y : W → ℝ}
    (hx : x ∈ probabilitySimplex V) (hy : y ∈ probabilitySimplex W)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    sumWeight x y p ∈ probabilitySimplex (V ⊕ W) := by
  constructor
  · intro v
    cases v with
    | inl v => exact mul_nonneg hp.1 (hx.1 v)
    | inr w => exact mul_nonneg (sub_nonneg.mpr hp.2) (hy.1 w)
  · simp only [sumWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    ring

end Weights

section Join

variable {a b : ℕ} {V W : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

theorem polynomial_sumJoin_le_binomialMean (G : RGraph a V) (H : RGraph b W)
    (ha : 0 < a) (hb : 0 < b) {w : V ⊕ W → ℝ}
    (hw : w ∈ probabilitySimplex (V ⊕ W)) :
    (sumJoin G H).polynomial w ≤
      binomialWeight (a + b) a ((a : ℝ) / (a + b : ℕ)) * G.lagrangian * H.lagrangian := by
  let p : ℝ := ∑ v, w (Sum.inl v)
  let q : ℝ := ∑ v, w (Sum.inr v)
  have hp0 : 0 ≤ p := Finset.sum_nonneg (fun v _ => hw.1 (Sum.inl v))
  have hq0 : 0 ≤ q := Finset.sum_nonneg (fun v _ => hw.1 (Sum.inr v))
  have hsum : p + q = 1 := by
    simpa only [Fintype.sum_sum_type] using hw.2
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hq : q = 1 - p := by linarith
  have hG := G.polynomial_le_mass_pow_lagrangian ha (fun v => hw.1 (Sum.inl v))
  have hH := H.polynomial_le_mass_pow_lagrangian hb (fun v => hw.1 (Sum.inr v))
  have hprod := mul_le_mul hG hH (H.polynomial_nonneg (fun v => hw.1 (Sum.inr v)))
    (mul_nonneg (pow_nonneg hp0 a) G.lagrangian_nonneg)
  have hc := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) ((a + b).choose a))
  have hmean := binomialWeight_le_at_mean (r := a + b) (j := a) (by omega) hp
  have hcoeff := mul_nonneg G.lagrangian_nonneg H.lagrangian_nonneg
  calc
    (sumJoin G H).polynomial w = ((a + b).choose a : ℝ) *
        G.polynomial (fun v => w (Sum.inl v)) * H.polynomial (fun v => w (Sum.inr v)) :=
      polynomial_sumJoin G H w
    _ ≤ ((a + b).choose a : ℝ) * (p ^ a * G.lagrangian * (q ^ b * H.lagrangian)) := by
      simpa only [p, q, mul_assoc] using hc
    _ = (G.lagrangian * H.lagrangian) * binomialWeight (a + b) a p := by
      rw [hq]
      simp only [binomialWeight, Nat.add_sub_cancel_left]
      ring
    _ ≤ (G.lagrangian * H.lagrangian) *
        binomialWeight (a + b) a ((a : ℝ) / (a + b : ℕ)) :=
      mul_le_mul_of_nonneg_left hmean hcoeff
    _ = _ := by ring

theorem lagrangian_sumJoin_eq_binomialMean (G : RGraph a V) (H : RGraph b W)
    (ha : 0 < a) (hb : 0 < b) :
    (sumJoin G H).lagrangian =
      binomialWeight (a + b) a ((a : ℝ) / (a + b : ℕ)) * G.lagrangian * H.lagrangian := by
  have hp := joinMean_mem_unitInterval a b (by omega)
  apply le_antisymm
  · cases isEmpty_or_nonempty (V ⊕ W)
    · rw [RGraph.lagrangian_of_isEmpty]
      exact mul_nonneg
        (mul_nonneg (binomialWeight_nonneg _ _ hp) G.lagrangian_nonneg) H.lagrangian_nonneg
    · exact (sumJoin G H).lagrangian_le (fun _ hw => polynomial_sumJoin_le_binomialMean G H ha hb hw)
  · cases isEmpty_or_nonempty V
    · simpa only [RGraph.lagrangian_of_isEmpty, mul_zero, zero_mul] using
        (sumJoin G H).lagrangian_nonneg
    · cases isEmpty_or_nonempty W
      · simpa only [RGraph.lagrangian_of_isEmpty, mul_zero, zero_mul] using
          (sumJoin G H).lagrangian_nonneg
      · obtain ⟨x, hx, hoptx⟩ := G.exists_optimal
        obtain ⟨y, hy, hopty⟩ := H.exists_optimal
        have hw := sumWeight_mem_simplex hx hy hp
        have hpoly : (sumJoin G H).polynomial (sumWeight x y ((a : ℝ) / (a + b : ℕ))) =
            binomialWeight (a + b) a ((a : ℝ) / (a + b : ℕ)) * G.lagrangian * H.lagrangian := by
          rw [polynomial_sumJoin]
          change ((a + b).choose a : ℝ) *
            G.polynomial (fun v => ((a : ℝ) / (a + b : ℕ)) * x v) *
            H.polynomial (fun v => (1 - (a : ℝ) / (a + b : ℕ)) * y v) = _
          rw [polynomial_mul, polynomial_mul, hoptx, hopty]
          simp only [binomialWeight, Nat.add_sub_cancel_left]
          ring
        have h := (sumJoin G H).polynomial_le_lagrangian hw
        rwa [hpoly] at h

end Join

theorem binomialMean_eq_alpha_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    binomialWeight (a + b) a ((a : ℝ) / (a + b : ℕ)) =
      alpha (a + b) / (alpha a * alpha b) := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hr0 : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : a + b ≠ 0)
  have haf : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hbf : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  have hrest : 1 - (a : ℝ) / (a + b : ℕ) = (b : ℝ) / (a + b : ℕ) := by
    field_simp [hr0]
    push_cast
    ring
  have hnat : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hfac : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by exact_mod_cast hnat
  unfold binomialWeight alpha
  rw [hrest, Nat.add_sub_cancel_left, div_pow, div_pow, pow_add, ← hfac]
  field_simp [ha0, hb0, hr0, haf, hbf]
  <;> ring

theorem lagrangian_sumJoin {a b : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : RGraph a V) (H : RGraph b W)
    (ha : 0 < a) (hb : 0 < b) :
    (sumJoin G H).lagrangian =
      (alpha (a + b) / (alpha a * alpha b)) * G.lagrangian * H.lagrangian := by
  rw [lagrangian_sumJoin_eq_binomialMean G H ha hb, binomialMean_eq_alpha_ratio ha hb]

end SingleTuran
