/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCyclicWeights
public import SingleTuran.EndpointCyclicSequence

/-! # Small-deficit coordinate bounds

This is the coordinate part of Claim 2.6. The proof works at the original
mass, so rescaling introduces no separate normalization hypothesis.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint.AuxWeights

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] (y : AuxWeights I)

theorem small_deficit_height_pos (σ : Equiv.Perm I)
    (hsmall : y.deficit σ < y.height^3/28) : 0 < y.height := by
  by_contra h
  have heq : y.height = 0 := le_antisymm (le_of_not_gt h) y.height_nonneg
  rw [heq] at hsmall
  norm_num at hsmall
  exact (y.deficit_nonneg σ).not_gt hsmall

theorem small_deficit_rho_bounds (σ : Equiv.Perm I) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) :
    2*y.height/3 < y.rhoA ∧ 2*y.height/3 < y.rhoB := by
  have hh := y.small_deficit_height_pos σ hsmall
  have hhalf := y.height_le_half_mass
  have hdiff : (y.rhoA-y.rhoB)^2 < (y.height/3)^2 := by
    apply lt_of_le_of_lt (y.rho_difference_bound σ hS)
    apply (div_lt_iff₀ hS).mpr
    have hc := pow_pos hh 3
    have hp := mul_nonneg (sq_nonneg y.height) (show 0 ≤ y.S-2*y.height by linarith)
    nlinarith
  have hgap := abs_lt_of_sq_lt_sq' hdiff (by linarith : 0 ≤ y.height/3)
  rcases y.height_eq_rho hh with ha | hb <;> constructor <;> linarith

theorem small_deficit_mass_lower (σ : Equiv.Perm I) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) : y.S/3 < y.A+y.B := by
  have hdev := y.deviations_le σ hS
  have hsumSq : (y.A+y.B-2*y.S/3)^2 ≤ 24*y.deficit σ/y.S := by
    calc
      _ ≤ 2*((y.A-y.S/3)^2+(y.B-y.S/3)^2) := by
        nlinarith [sq_nonneg ((y.A-y.S/3)-(y.B-y.S/3))]
      _ ≤ 2*(12*y.deficit σ/y.S) := mul_le_mul_of_nonneg_left hdev (by norm_num)
      _ = _ := by ring
  have hcubes := pow_le_pow_left₀ y.height_nonneg y.height_le_half_mass 3
  have hbound : 24*y.deficit σ/y.S < (y.S/3)^2 := by
    apply (div_lt_iff₀ hS).mpr
    nlinarith [pow_pos hS 3]
  have hgap := abs_lt_of_sq_lt_sq' (hsumSq.trans_lt hbound) (by linarith : 0 ≤ y.S/3)
  linarith

def normalizedCycle : I ⊕ I → ℝ :=
  Sum.elim (fun i => y.a i/y.rhoA) (fun i => y.b i/y.rhoB)

theorem normalizedCycle_sum :
    (∑ i : I ⊕ I, y.normalizedCycle i) = y.A/y.rhoA + y.B/y.rhoB := by
  rw [Fintype.sum_sum_type]
  simp [normalizedCycle, ← sum_div, A, B]

theorem normalizedCycle_energy (σ : Equiv.Perm I)
    (ha : y.rhoA ≠ 0) (hb : y.rhoB ≠ 0) :
    cycleEnergy (alternatingNext σ) y.normalizedCycle =
      y.zeta1/(y.rhoA*y.rhoB^2) + y.zeta2 σ/(y.rhoB*y.rhoA^2) := by
  unfold cycleEnergy
  rw [Fintype.sum_sum_type]
  change (∑ i, y.a i/y.rhoA*(1-y.b i/y.rhoB)^2) +
      (∑ i, y.b i/y.rhoB*(1-y.a (σ i)/y.rhoA)^2) = _
  have h₁ : ∀ i, y.a i/y.rhoA*(1-y.b i/y.rhoB)^2 =
      (y.a i*(y.b i-y.rhoB)^2)/(y.rhoA*y.rhoB^2) := by
    intro i
    field_simp
    <;> ring
  have h₂ : ∀ i, y.b i/y.rhoB*(1-y.a (σ i)/y.rhoA)^2 =
      (y.b i*(y.a (σ i)-y.rhoA)^2)/(y.rhoB*y.rhoA^2) := by
    intro i
    field_simp
    <;> ring
  simp_rw [h₁, h₂, ← sum_div]
  rfl

theorem normalizedCycle_sum_ge_half (σ : Equiv.Perm I) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) :
    (1/2 : ℝ) ≤ ∑ i, y.normalizedCycle i := by
  have hh := y.small_deficit_height_pos σ hsmall
  obtain ⟨ha, hb⟩ := y.small_deficit_rho_bounds σ hS hsmall
  have hapos : 0 < y.rhoA := by linarith
  have hbpos : 0 < y.rhoB := by linarith
  have hdiva : y.A/(y.S/2) ≤ y.A/y.rhoA :=
    div_le_div_of_nonneg_left y.A_nonneg hapos
      (y.rhoA_le_height.trans y.height_le_half_mass)
  have hdivb : y.B/(y.S/2) ≤ y.B/y.rhoB :=
    div_le_div_of_nonneg_left y.B_nonneg hbpos
      (y.rhoB_le_height.trans y.height_le_half_mass)
  have heq : y.A/(y.S/2)+y.B/(y.S/2) = 2*(y.A+y.B)/y.S := by ring
  have hlarge : (1/2 : ℝ) < 2*(y.A+y.B)/y.S := by
    apply (lt_div_iff₀ hS).mpr
    linarith [y.small_deficit_mass_lower σ hS hsmall]
  rw [y.normalizedCycle_sum]
  linarith

theorem normalizedCycle_energy_lt (σ : Equiv.Perm I) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) :
    cycleEnergy (alternatingNext σ) y.normalizedCycle < 1/8 := by
  have hh := y.small_deficit_height_pos σ hsmall
  obtain ⟨ha, hb⟩ := y.small_deficit_rho_bounds σ hS hsmall
  have ht : 0 < 2*y.height/3 := by linarith
  have hapos : 0 < y.rhoA := by linarith
  have hbpos : 0 < y.rhoB := by linarith
  have hdena : (2*y.height/3)^3 ≤ y.rhoA*y.rhoB^2 := by
    calc
      _ = (2*y.height/3)*(2*y.height/3)^2 := by ring
      _ ≤ _ := mul_le_mul ha.le (pow_le_pow_left₀ ht.le hb.le 2)
        (sq_nonneg _) hapos.le
  have hdenb : (2*y.height/3)^3 ≤ y.rhoB*y.rhoA^2 := by
    calc
      _ = (2*y.height/3)*(2*y.height/3)^2 := by ring
      _ ≤ _ := mul_le_mul hb.le (pow_le_pow_left₀ ht.le ha.le 2)
        (sq_nonneg _) hbpos.le
  rw [y.normalizedCycle_energy σ hapos.ne' hbpos.ne']
  calc
    _ ≤ y.zeta1/(2*y.height/3)^3 + y.zeta2 σ/(2*y.height/3)^3 :=
      add_le_add (div_le_div_of_nonneg_left y.zeta1_nonneg (pow_pos ht 3) hdena)
        (div_le_div_of_nonneg_left (y.zeta2_nonneg σ) (pow_pos ht 3) hdenb)
    _ = y.zeta σ/(2*y.height/3)^3 := by dsimp [zeta]; ring
    _ < 1/8 := by
      apply (div_lt_iff₀ (pow_pos ht 3)).mpr
      have hz := y.zeta_le_deficit σ
      nlinarith [pow_pos hh 3]

theorem small_deficit_relative_coordinates (σ : Equiv.Perm I)
    (hσ : CyclicPermutation σ) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) :
    ∀ i, y.height/3 < y.a i ∧ y.a i < 3*y.height/2 ∧
      y.height/3 < y.b i ∧ y.b i < 3*y.height/2 := by
  have hh := y.small_deficit_height_pos σ hsmall
  obtain ⟨ha, hb⟩ := y.small_deficit_rho_bounds σ hS hsmall
  have hapos : 0 < y.rhoA := by linarith
  have hbpos : 0 < y.rhoB := by linarith
  have hx : ∀ i, 0 ≤ y.normalizedCycle i := by
    intro i
    cases i with
    | inl i => exact div_nonneg (y.a_nonneg i) hapos.le
    | inr i => exact div_nonneg (y.b_nonneg i) hbpos.le
  have hstable := cyclic_sequence_stability (alternatingNext σ) hσ.alternating
    y.normalizedCycle hx (y.normalizedCycle_sum_ge_half σ hS hsmall)
    (y.normalizedCycle_energy_lt σ hS hsmall)
  intro i
  have hai := (hstable (Sum.inl i)).2
  have hbi := (hstable (Sum.inr i)).2
  change (1/2 : ℝ) < y.a i/y.rhoA ∧ y.a i/y.rhoA < 3/2 at hai
  change (1/2 : ℝ) < y.b i/y.rhoB ∧ y.b i/y.rhoB < 3/2 at hbi
  have ha₁ := (lt_div_iff₀ hapos).mp hai.1
  have ha₂ := (div_lt_iff₀ hapos).mp hai.2
  have hb₁ := (lt_div_iff₀ hbpos).mp hbi.1
  have hb₂ := (div_lt_iff₀ hbpos).mp hbi.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [y.rhoA_le_height, y.rhoB_le_height]

/-- The actual `S/(27n)` and `9S/(4n)` coordinate bounds of Claim 2.6. -/
theorem small_deficit_coordinates [Nonempty I] (σ : Equiv.Perm I)
    (hσ : CyclicPermutation σ) (hS : 0 < y.S)
    (hsmall : y.deficit σ < y.height^3/28) :
    ∀ i, y.S/(27*(Fintype.card I : ℝ)) < y.a i ∧
      y.a i ≤ 9*y.S/(4*(Fintype.card I : ℝ)) ∧
      y.S/(27*(Fintype.card I : ℝ)) < y.b i ∧
      y.b i ≤ 9*y.S/(4*(Fintype.card I : ℝ)) := by
  classical
  have hrel := y.small_deficit_relative_coordinates σ hσ hS hsmall
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hla := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun i _ => (hrel i).1)
  have hlb := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun i _ => (hrel i).2.2.1)
  have hua := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun i _ => (hrel i).2.1)
  have hub := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun i _ => (hrel i).2.2.2)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hla hlb hua hub
  change (Fintype.card I : ℝ)*(y.height/3) < y.A at hla
  change (Fintype.card I : ℝ)*(y.height/3) < y.B at hlb
  change y.A < (Fintype.card I : ℝ)*(3*y.height/2) at hua
  change y.B < (Fintype.card I : ℝ)*(3*y.height/2) at hub
  have hhlo : y.S/(9*(Fintype.card I : ℝ)) < y.height := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 9*(Fintype.card I : ℝ))).mpr
    nlinarith [y.small_deficit_mass_lower σ hS hsmall]
  have hhhi : y.height ≤ 3*y.S/(2*(Fintype.card I : ℝ)) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2*(Fintype.card I : ℝ))).mpr
    nlinarith [y.AB_le_S]
  have hlo : y.S/(27*(Fintype.card I : ℝ)) < y.height/3 := by
    calc
      _ = (y.S/(9*(Fintype.card I : ℝ)))/3 := by ring
      _ < _ := div_lt_div_of_pos_right hhlo (by norm_num)
  have hhi : 3*y.height/2 ≤ 9*y.S/(4*(Fintype.card I : ℝ)) := by
    calc
      _ ≤ 3*(3*y.S/(2*(Fintype.card I : ℝ)))/2 := by gcongr
      _ = _ := by ring
  intro i
  exact ⟨hlo.trans (hrel i).1, (hrel i).2.1.le.trans hhi,
    hlo.trans (hrel i).2.2.1, (hrel i).2.2.2.le.trans hhi⟩

end SingleTuran.Endpoint.AuxWeights
