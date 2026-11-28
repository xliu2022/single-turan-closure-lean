/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.CommonTactics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-! # The finite XOR averaging identity

All averages here are finite sums. No measure-theoretic probability is
needed for the expectation calculation in Lemma 6.3.
-/

@[expose] public section

namespace SingleTuran

open Finset
open scoped BigOperators

/-- The sign character of the additive group with two elements. -/
def xorSign (a : ZMod 2) : ℝ := 1 - 2 * (a.val : ℝ)

@[simp] theorem xorSign_zero : xorSign 0 = 1 := by norm_num [xorSign]

@[simp] theorem xorSign_one : xorSign 1 = -1 := by
  have hv : (1 : ZMod 2).val = 1 := by decide
  simp only [xorSign, hv]
  norm_num

theorem xorSign_add (a b : ZMod 2) : xorSign (a + b) = xorSign a * xorSign b := by
  have hnat : ∀ a b : ZMod 2,
      (a + b).val + 2 * a.val * b.val = a.val + b.val := by decide
  have hreal : ((a + b).val : ℝ) + 2 * (a.val : ℝ) * (b.val : ℝ) =
      (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hnat a b
  dsimp [xorSign]
  nlinarith

@[simp] theorem xorSign_pos_iff (a : ZMod 2) : 0 < xorSign a ↔ a = 0 := by
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases a with rfl | rfl <;> norm_num

theorem xorSign_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    xorSign (∑ i ∈ s, g i) = ∏ i ∈ s, xorSign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, Finset.prod_insert his, xorSign_add, ih]

/-- Exact unnormalised XOR expectation for independent uniform finite
coordinates. Dividing by the product cardinality gives the probability
formula used in the manuscript. -/
theorem xor_sum_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)]
    (g : ∀ i, V i → ZMod 2) :
    (Fintype.card (∀ i, V i) : ℝ) -
      2 * (∑ x : ∀ i, V i, ((∑ i, g i (x i)).val : ℝ)) =
      ∏ i, ((Fintype.card (V i) : ℝ) - 2 * ∑ v : V i, ((g i v).val : ℝ)) := by
  classical
  calc
    (Fintype.card (∀ i, V i) : ℝ) -
        2 * (∑ x : ∀ i, V i, ((∑ i, g i (x i)).val : ℝ)) =
        ∑ x : ∀ i, V i, xorSign (∑ i, g i (x i)) := by
          simp [xorSign, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ x : ∀ i, V i, ∏ i, xorSign (g i (x i)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact xorSign_sum Finset.univ (fun i => g i (x i))
    _ = ∏ i, ∑ v : V i, xorSign (g i v) :=
      (Fintype.prod_sum (fun (i : ι) (v : V i) => xorSign (g i v))).symm
    _ = ∏ i, ((Fintype.card (V i) : ℝ) - 2 * ∑ v : V i, ((g i v).val : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i _
      simp [xorSign, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Translating every coordinate by the row index averages each tuple
equally often. This replaces averaging over all permutations by the smaller
family of independent cyclic shifts. -/
theorem finite_shift_average_bound {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [AddGroup A] (F : (ι → A) → ℝ) (M : ℝ)
    (hbound : ∀ shift : ι → A, (∑ k : A, F (fun i => k + shift i)) ≤ M) :
    (Fintype.card A : ℝ) * (∑ x : ι → A, F x) ≤
      (Fintype.card (ι → A) : ℝ) * M := by
  classical
  have htranslate (k : A) :
      (∑ x : ι → A, F (fun i => k + x i)) = ∑ x : ι → A, F x := by
    have hb : Function.Bijective (fun x : ι → A => fun i => k + x i) := by
      constructor
      · intro x y hxy
        funext i
        exact add_left_cancel (congrFun hxy i)
      · intro y
        refine ⟨fun i => -k + y i, ?_⟩
        funext i
        simp [← add_assoc]
    exact Fintype.sum_bijective _ hb _ _ (fun _ => rfl)
  calc
    (Fintype.card A : ℝ) * (∑ x : ι → A, F x) =
        ∑ k : A, ∑ x : ι → A, F (fun i => k + x i) := by
          simp_rw [htranslate]
          simp
    _ = ∑ x : ι → A, ∑ k : A, F (fun i => k + x i) := Finset.sum_comm
    _ ≤ ∑ _x : ι → A, M := Finset.sum_le_sum (fun x _ => hbound x)
    _ = (Fintype.card (ι → A) : ℝ) * M := by simp

/-- The product lower bound in the XOR expectation argument, deduced only
from the upper bound on every cyclic matching of the factor edges. -/
theorem xor_product_lower_bound_of_row_bounds {ι : Type*}
    [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    (g : ι → ZMod r → ZMod 2) (M : ℕ)
    (hbound : ∀ shift : ι → ZMod r,
      (∑ k : ZMod r, (∑ i, g i (k + shift i)).val) ≤ M) :
    1 - 2 * (M : ℝ) / (r : ℝ) ≤
      ∏ i, (1 - 2 * (∑ v : ZMod r, ((g i v).val : ℝ)) / (r : ℝ)) := by
  classical
  let F : (ι → ZMod r) → ℝ := fun x => ((∑ i, g i (x i)).val : ℝ)
  let total : ℝ := ∑ x : ι → ZMod r, F x
  let C : ℝ := Fintype.card (ι → ZMod r)
  have hr : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (ι → ZMod r) from ⟨fun _ => 0⟩)
  have haverage : (r : ℝ) * total ≤ C * (M : ℝ) := by
    have hh := finite_shift_average_bound F (M : ℝ) (fun shift => by
      dsimp [F]
      exact_mod_cast hbound shift)
    simpa only [ZMod.card, total, C] using hh
  have hratio : total / C ≤ (M : ℝ) / r := by
    apply (div_le_div_iff₀ hC hr).mpr
    nlinarith [haverage]
  have hsign : C - 2 * total =
      ∏ i, ((r : ℝ) - 2 * ∑ v : ZMod r, ((g i v).val : ℝ)) := by
    simpa only [C, total, F, ZMod.card] using xor_sum_identity g
  have hprod : (∏ i, (1 - 2 * (∑ v : ZMod r, ((g i v).val : ℝ)) / (r : ℝ))) =
      (C - 2 * total) / C := by
    calc
      (∏ i, (1 - 2 * (∑ v : ZMod r, ((g i v).val : ℝ)) / (r : ℝ))) =
          ∏ i, (((r : ℝ) - 2 * ∑ v : ZMod r, ((g i v).val : ℝ)) / r) := by
            apply Finset.prod_congr rfl
            intro i _
            field_simp
      _ = (∏ i, ((r : ℝ) - 2 * ∑ v : ZMod r, ((g i v).val : ℝ))) / C := by
        rw [Finset.prod_div_distrib]
        simp [C, Fintype.card_fun, ZMod.card]
      _ = (C - 2 * total) / C := by rw [← hsign]
  rw [hprod]
  have hrewrite : (C - 2 * total) / C = 1 - 2 * (total / C) := by
    field_simp
  rw [hrewrite]
  rw [mul_div_assoc]
  linarith

end SingleTuran
