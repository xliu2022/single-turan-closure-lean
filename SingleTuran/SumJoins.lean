/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.JoinPolynomials
public import Mathlib.Data.Finset.Sum

/-! # Joins on a disjoint sum of vertex types -/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {a b : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

def sumJoin (G : RGraph a V) (H : RGraph b W) : RGraph (a + b) (V ⊕ W) where
  edges := (G.edges ×ˢ H.edges).image (fun ef => ef.1.disjSum ef.2)
  uniform := by
    intro e he
    obtain ⟨⟨g, h⟩, hgh, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_disjSum, G.uniform g (Finset.mem_product.mp hgh).1,
      H.uniform h (Finset.mem_product.mp hgh).2]

@[simp] theorem mem_sumJoin {G : RGraph a V} {H : RGraph b W} {e : Finset (V ⊕ W)} :
    e ∈ (sumJoin G H).edges ↔ e.toLeft ∈ G.edges ∧ e.toRight ∈ H.edges := by
  constructor
  · intro he
    obtain ⟨⟨g, h⟩, hgh, rfl⟩ := Finset.mem_image.mp he
    simpa using Finset.mem_product.mp hgh
  · intro he
    exact Finset.mem_image.mpr ⟨(e.toLeft, e.toRight), Finset.mem_product.mpr he,
      Finset.toLeft_disjSum_toRight⟩

theorem polynomial_sumJoin (G : RGraph a V) (H : RGraph b W) (x : V ⊕ W → ℝ) :
    (sumJoin G H).polynomial x =
      ((a + b).choose a : ℝ) * G.polynomial (fun v => x (Sum.inl v)) *
        H.polynomial (fun w => x (Sum.inr w)) := by
  have hi : Function.Injective (fun p : Finset V × Finset W => p.1.disjSum p.2) := by
    intro p q hpq
    obtain ⟨hp, hq⟩ := Finset.disjSum_inj.mp hpq
    exact Prod.ext hp hq
  have hsum : (∑ e ∈ (sumJoin G H).edges, ∏ v ∈ e, x v) =
      (∑ e ∈ G.edges, ∏ v ∈ e, x (Sum.inl v)) *
        (∑ e ∈ H.edges, ∏ v ∈ e, x (Sum.inr v)) := by
    change (∑ e ∈ (G.edges ×ˢ H.edges).image (fun p => p.1.disjSum p.2), ∏ v ∈ e, x v) = _
    rw [Finset.sum_image hi.injOn]
    simp_rw [Finset.prod_disjSum]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hnat : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hfac : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by exact_mod_cast hnat
  simp only [RGraph.polynomial, hsum]
  rw [← hfac]
  ring

end SingleTuran
