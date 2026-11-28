/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointScalar
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

/-! # Four-class stability for the endpoint construction

This proves the quantitative weight estimates in Claim 2.3 of the supplied
Li--Liu--Mubayi source. The functions `G1` and `G2` are the displayed edge
polynomials. Their identification with literal finite hypergraphs belongs
to the separate graph-construction layer.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Finset
open scoped BigOperators

structure FourWeights (I : Type*) [Fintype I] where
  a : I → ℝ
  b : I → ℝ
  c : I → ℝ
  d : I → ℝ
  a_nonneg : ∀ i, 0 ≤ a i
  b_nonneg : ∀ i, 0 ≤ b i
  c_nonneg : ∀ i, 0 ≤ c i
  d_nonneg : ∀ i, 0 ≤ d i
  total : (∑ i, a i) + (∑ i, b i) + (∑ i, c i) + (∑ i, d i) = 4

namespace FourWeights

variable {I : Type*} [Fintype I] (y : FourWeights I)

def A : ℝ := ∑ i, y.a i
def B : ℝ := ∑ i, y.b i
def C : ℝ := ∑ i, y.c i
def D : ℝ := ∑ i, y.d i
def G1 : ℝ := y.D * ∑ i, y.a i * (y.b i + y.C - y.c i) * (y.B - y.b i + y.c i)
def G2 : ℝ := y.B * ∑ i, y.c i * (y.a i + y.D - y.d i) * (y.A - y.a i + y.d i)
def W : ℝ := y.A * y.B * y.C * y.D
def z (i : I) : ℝ := (y.a i * y.b i + y.c i * y.d i) / 2
def w (i : I) : ℝ := (y.a i * y.b i - y.c i * y.d i) / 2
def delta : ℝ := (y.A-1)^2 + (y.B-1)^2 + (y.C-1)^2 + (y.D-1)^2
def deficit : ℝ := (1-y.G1) + (1-y.G2)
def zeta1 : ℝ := ∑ i, y.a i * (y.b i - y.c i - (y.B-y.C)/2)^2
def zeta2 : ℝ := ∑ i, y.c i * (y.a i - y.d i - (y.A-y.D)/2)^2

theorem A_nonneg : 0 ≤ y.A := sum_nonneg fun i _ => y.a_nonneg i
theorem B_nonneg : 0 ≤ y.B := sum_nonneg fun i _ => y.b_nonneg i
theorem C_nonneg : 0 ≤ y.C := sum_nonneg fun i _ => y.c_nonneg i
theorem D_nonneg : 0 ≤ y.D := sum_nonneg fun i _ => y.d_nonneg i
theorem totals : y.A + y.B + y.C + y.D = 4 := y.total
theorem A_le_four : y.A ≤ 4 := by linarith [y.totals, y.B_nonneg, y.C_nonneg, y.D_nonneg]
theorem B_le_four : y.B ≤ 4 := by linarith [y.totals, y.A_nonneg, y.C_nonneg, y.D_nonneg]
theorem C_le_four : y.C ≤ 4 := by linarith [y.totals, y.A_nonneg, y.B_nonneg, y.D_nonneg]
theorem D_le_four : y.D ≤ 4 := by linarith [y.totals, y.A_nonneg, y.B_nonneg, y.C_nonneg]

theorem a_le_total (i : I) : y.a i ≤ y.A :=
  single_le_sum (fun j _ => y.a_nonneg j) (mem_univ i)
theorem b_le_total (i : I) : y.b i ≤ y.B :=
  single_le_sum (fun j _ => y.b_nonneg j) (mem_univ i)
theorem c_le_total (i : I) : y.c i ≤ y.C :=
  single_le_sum (fun j _ => y.c_nonneg j) (mem_univ i)
theorem d_le_total (i : I) : y.d i ≤ y.D :=
  single_le_sum (fun j _ => y.d_nonneg j) (mem_univ i)

theorem zeta1_nonneg : 0 ≤ y.zeta1 :=
  sum_nonneg fun i _ => mul_nonneg (y.a_nonneg i) (sq_nonneg _)
theorem zeta2_nonneg : 0 ≤ y.zeta2 :=
  sum_nonneg fun i _ => mul_nonneg (y.c_nonneg i) (sq_nonneg _)
theorem delta_nonneg : 0 ≤ y.delta := by unfold delta; positivity

private theorem quadratic_factor_sum (a b c : I → ℝ) (B C : ℝ) :
    (∑ i, a i * (b i + C - c i) * (B - b i + c i)) =
      (∑ i, a i) * (B+C)^2/4 - ∑ i, a i * (b i-c i-(B-C)/2)^2 := by
  calc
    _ = ∑ i, (a i * ((B+C)^2/4) - a i * (b i-c i-(B-C)/2)^2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul]; ring

theorem G1_decomposition :
    y.G1 = y.A * y.D * (y.B+y.C)^2/4 - y.D*y.zeta1 := by
  unfold G1
  rw [quadratic_factor_sum]
  dsimp [A, zeta1]
  ring

theorem G2_decomposition :
    y.G2 = y.B * y.C * (y.A+y.D)^2/4 - y.B*y.zeta2 := by
  unfold G2
  rw [quadratic_factor_sum]
  dsimp [C, zeta2]
  ring

theorem G1_le_mixed : y.G1 ≤ y.A * y.D * (y.B+y.C)^2/4 := by
  rw [y.G1_decomposition]
  exact sub_le_self _ (mul_nonneg y.D_nonneg y.zeta1_nonneg)

theorem G2_le_mixed : y.G2 ≤ y.B * y.C * (y.A+y.D)^2/4 := by
  rw [y.G2_decomposition]
  exact sub_le_self _ (mul_nonneg y.B_nonneg y.zeta2_nonneg)

theorem G1_le_one : y.G1 ≤ 1 :=
  y.G1_le_mixed.trans (mixed_le_one y.A_nonneg y.B_nonneg y.C_nonneg y.D_nonneg y.totals)

theorem G2_le_one : y.G2 ≤ 1 := by
  apply y.G2_le_mixed.trans
  exact mixed_le_one y.B_nonneg y.A_nonneg y.D_nonneg y.C_nonneg (by linarith [y.totals])

theorem W_le_one : y.W ≤ 1 :=
  four_product_le_one y.A_nonneg y.B_nonneg y.C_nonneg y.D_nonneg y.totals

theorem deficit_nonneg : 0 ≤ y.deficit := by
  unfold deficit
  linarith [y.G1_le_one, y.G2_le_one]

theorem A_deviation : (y.A-1)^2 ≤ 9*(1-y.G1) :=
  mixed_deviation_le y.A_nonneg y.B_nonneg y.C_nonneg y.D_nonneg y.totals y.G1_le_mixed

theorem D_deviation : (y.D-1)^2 ≤ 9*(1-y.G1) := by
  apply mixed_deviation_le y.D_nonneg y.B_nonneg y.C_nonneg y.A_nonneg
    (by linarith [y.totals])
  simpa only [mul_comm y.D y.A] using y.G1_le_mixed

theorem B_deviation : (y.B-1)^2 ≤ 9*(1-y.G2) :=
  mixed_deviation_le y.B_nonneg y.A_nonneg y.D_nonneg y.C_nonneg
    (by linarith [y.totals]) y.G2_le_mixed

theorem C_deviation : (y.C-1)^2 ≤ 9*(1-y.G2) := by
  apply mixed_deviation_le y.C_nonneg y.A_nonneg y.D_nonneg y.B_nonneg
    (by linarith [y.totals])
  simpa only [mul_comm y.C y.B] using y.G2_le_mixed

theorem delta_le_deficit : y.delta ≤ 18*y.deficit := by
  unfold delta deficit
  linarith [y.A_deviation, y.B_deviation, y.C_deviation, y.D_deviation]

theorem z_nonneg (i : I) : 0 ≤ y.z i := by
  unfold z
  exact div_nonneg (add_nonneg (mul_nonneg (y.a_nonneg i) (y.b_nonneg i))
    (mul_nonneg (y.c_nonneg i) (y.d_nonneg i))) (by norm_num)

theorem z_sum_le_two : (∑ i, y.z i) ≤ 2 := by
  have hab : (∑ i, y.a i * y.b i) ≤ y.A*y.B := by
    calc
      _ ≤ ∑ i, y.a i*y.B := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (y.b_le_total i) (y.a_nonneg i)
      _ = _ := by rw [← sum_mul]; rfl
  have hcd : (∑ i, y.c i * y.d i) ≤ y.C*y.D := by
    calc
      _ ≤ ∑ i, y.c i*y.D := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (y.d_le_total i) (y.c_nonneg i)
      _ = _ := by rw [← sum_mul]; rfl
  have htotal := paired_product_sum_le_four y.A_nonneg y.B_nonneg y.C_nonneg y.D_nonneg y.totals
  simp only [z, ← sum_div, sum_add_distrib]
  linarith

theorem paired_sum_deviation : y.A*y.B+y.C*y.D ≤ 2+y.delta/2 :=
  paired_product_sum_deviation y.totals

theorem paired_difference_deviation : (y.A*y.B-y.C*y.D)^2 ≤ 16*y.delta :=
  paired_product_difference_deviation y.A_nonneg y.B_nonneg y.C_nonneg y.D_nonneg y.totals

theorem w_sq_le_z_sq (i : I) : (y.w i)^2 ≤ (y.z i)^2 := by
  have hp := mul_nonneg (y.a_nonneg i) (y.b_nonneg i)
  have hq := mul_nonneg (y.c_nonneg i) (y.d_nonneg i)
  dsimp [w, z]
  nlinarith [mul_nonneg hp hq]

theorem w_sq_sum_le_four : (∑ i, (y.w i)^2) ≤ 4 := by
  have hsq : (∑ i, (y.z i)^2) ≤ (∑ i, y.z i)^2 :=
    sum_sq_le_sq_sum_of_nonneg (fun i _ => y.z_nonneg i)
  have hsum : 0 ≤ ∑ i, y.z i := sum_nonneg fun i _ => y.z_nonneg i
  have hw : (∑ i, (y.w i)^2) ≤ ∑ i, (y.z i)^2 :=
    sum_le_sum fun i _ => y.w_sq_le_z_sq i
  nlinarith [y.z_sum_le_two]

private theorem weighted_shift_sq (a u : I → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) :
    (∑ i, a i*(u i)^2) ≤ 2*(∑ i, a i*(u i-t)^2) + (2*t^2)*(∑ i, a i) := by
  calc
    _ ≤ ∑ i, (2*(a i*(u i-t)^2)+(2*t^2)*a i) := by
      apply sum_le_sum
      intro i _
      nlinarith [mul_nonneg (ha i) (sq_nonneg (u i-2*t))]
    _ = _ := by rw [sum_add_distrib, mul_sum, mul_sum]

theorem w_sq_le_weighted_errors (i : I) :
    (y.w i)^2 ≤ y.a i*(y.b i-y.c i)^2 + y.c i*(y.a i-y.d i)^2 := by
  have ha := y.a_nonneg i
  have hc := y.c_nonneg i
  have ht : y.a i+y.c i ≤ 4 := by
    linarith [y.a_le_total i, y.c_le_total i, y.B_nonneg, y.D_nonneg, y.totals]
  have hE : 0 ≤ y.a i*(y.b i-y.c i)^2 + y.c i*(y.a i-y.d i)^2 := by positivity
  have hcs : (y.a i*y.b i-y.c i*y.d i)^2 ≤
      (y.a i+y.c i)*(y.a i*(y.b i-y.c i)^2+y.c i*(y.a i-y.d i)^2) := by
    nlinarith [mul_nonneg (mul_nonneg ha hc)
      (sq_nonneg ((y.b i-y.c i)-(y.a i-y.d i)))]
  have hm := mul_le_mul_of_nonneg_right ht hE
  dsimp [w]
  nlinarith

theorem weighted_errors_le (hB : (1/2 : ℝ) ≤ y.B) (hD : (1/2 : ℝ) ≤ y.D) :
    (∑ i, (y.a i*(y.b i-y.c i)^2 + y.c i*(y.a i-y.d i)^2)) ≤ 76*y.deficit := by
  have hm1 := mixed_le_one y.A_nonneg y.B_nonneg y.C_nonneg y.D_nonneg y.totals
  have hm2 := mixed_le_one y.B_nonneg y.A_nonneg y.D_nonneg y.C_nonneg
    (show y.B+y.A+y.D+y.C=4 by linarith [y.totals])
  have hζ : y.zeta1+y.zeta2 ≤ 2*y.deficit := by
    have h1 := y.G1_decomposition
    have h2 := y.G2_decomposition
    have hn1 := mul_nonneg (show 0 ≤ y.D-1/2 by linarith) y.zeta1_nonneg
    have hn2 := mul_nonneg (show 0 ≤ y.B-1/2 by linarith) y.zeta2_nonneg
    unfold deficit
    nlinarith
  have he1 : (∑ i, y.a i*(y.b i-y.c i)^2) ≤
      2*y.zeta1 + ((y.B-y.C)^2/2)*y.A := by
    convert weighted_shift_sq y.a (fun i => y.b i-y.c i) y.a_nonneg ((y.B-y.C)/2) using 1
    dsimp [zeta1, A]
    ring
  have he2 : (∑ i, y.c i*(y.a i-y.d i)^2) ≤
      2*y.zeta2 + ((y.A-y.D)^2/2)*y.C := by
    convert weighted_shift_sq y.c (fun i => y.a i-y.d i) y.c_nonneg ((y.A-y.D)/2) using 1
    dsimp [zeta2, C]
    ring
  have ht1 := mul_le_mul_of_nonneg_left y.A_le_four (sq_nonneg (y.B-y.C))
  have ht2 := mul_le_mul_of_nonneg_left y.C_le_four (sq_nonneg (y.A-y.D))
  have htail : ((y.B-y.C)^2/2)*y.A + ((y.A-y.D)^2/2)*y.C ≤ 4*y.delta := by
    dsimp [delta]
    nlinarith [sq_nonneg (y.B+y.C-2), sq_nonneg (y.A+y.D-2)]
  rw [sum_add_distrib]
  nlinarith [y.delta_le_deficit]

/-- The exact uniform constant in Claim 2.3, including the small-total case. -/
theorem w_sq_sum_le_deficit : (∑ i, (y.w i)^2) ≤ 144*y.deficit := by
  by_cases hB : (1/2 : ℝ) ≤ y.B
  · by_cases hD : (1/2 : ℝ) ≤ y.D
    · have he := y.weighted_errors_le hB hD
      have hw := sum_le_sum (s := (univ : Finset I))
        (fun i _ => y.w_sq_le_weighted_errors i)
      linarith [y.deficit_nonneg]
    · have hD' : y.D < (1/2 : ℝ) := lt_of_not_ge hD
      have hdef : (1/36 : ℝ) ≤ y.deficit := by
        have hd := y.D_deviation
        have hg := y.G2_le_one
        dsimp [deficit]
        nlinarith [sq_nonneg (y.D-1/2)]
      linarith [y.w_sq_sum_le_four]
  · have hB' : y.B < (1/2 : ℝ) := lt_of_not_ge hB
    have hdef : (1/36 : ℝ) ≤ y.deficit := by
      have hb := y.B_deviation
      have hg := y.G1_le_one
      dsimp [deficit]
      nlinarith [sq_nonneg (y.B-1/2)]
    linarith [y.w_sq_sum_le_four]

/-- Claim 2.3, with the displayed graph polynomials and actual finite sums. -/
theorem stability : y.G1 ≤ 1 ∧ y.G2 ≤ 1 ∧ y.W ≤ 1 ∧
    y.delta ≤ 18*y.deficit ∧ (∑ i, (y.w i)^2) ≤ 144*y.deficit ∧
    (∑ i, y.z i) ≤ 2 ∧ y.A*y.B+y.C*y.D ≤ 2+y.delta/2 ∧
    (y.A*y.B-y.C*y.D)^2 ≤ 16*y.delta :=
  ⟨y.G1_le_one, y.G2_le_one, y.W_le_one, y.delta_le_deficit,
    y.w_sq_sum_le_deficit, y.z_sum_le_two, y.paired_sum_deviation,
    y.paired_difference_deviation⟩

end FourWeights
end SingleTuran.Endpoint
