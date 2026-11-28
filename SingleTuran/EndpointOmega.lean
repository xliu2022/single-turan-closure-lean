/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCoefficientTopology
public import SingleTuran.EndpointCyclicProducts

/-! # The actual common compact feasible domain

The coordinate domain contains the five t-weights, two u-weights, all
auxiliary weights, and the total mass Y of the four-class gadget. It is
independent of the caterpillar prefix. The coefficient cube is expressed
by equivalent polynomial inequalities so that closedness is immediate
without extending division continuously through S=0.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Finset
open scoped Topology BigOperators

abbrev OutsideIndex (X : Type*) := Fin 5 ⊕ (Bool ⊕ (X ⊕ (X ⊕ Fin 3)))
abbrev OutsideCoordinates (X : Type*) := OutsideIndex X → ℝ

variable {X : Type*} [Fintype X]

def outsideT (w : OutsideCoordinates X) (i : Fin 5) : ℝ := w (Sum.inl i)
def outsideU (w : OutsideCoordinates X) (i : Bool) : ℝ := w (Sum.inr (Sum.inl i))
def outsideA (w : OutsideCoordinates X) (i : X) : ℝ := w (Sum.inr (Sum.inr (Sum.inl i)))
def outsideB (w : OutsideCoordinates X) (i : X) : ℝ := w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
def outsideD0 (w : OutsideCoordinates X) : ℝ := w (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))
def outsideD (w : OutsideCoordinates X) : ℝ := w (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1))))
def outsideY (w : OutsideCoordinates X) : ℝ := w (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2))))
def outsideTotal (w : OutsideCoordinates X) : ℝ := ∑ i, w i
def outsideS (w : OutsideCoordinates X) : ℝ :=
  (∑ i, outsideA w i) + (∑ i, outsideB w i) + outsideD0 w + outsideD w

def outsideP1 (w : OutsideCoordinates X) : ℝ :=
  ∑ i, outsideA w i * (outsideB w i + outsideD0 w) *
    ((∑ j, outsideB w j) - outsideB w i + outsideD w)

def outsideP2 (σ : Equiv.Perm X) (w : OutsideCoordinates X) : ℝ :=
  ∑ i, outsideB w i * (outsideA w (σ i) + outsideD0 w) *
    ((∑ j, outsideA w j) - outsideA w (σ i) + outsideD w)

def outsidePairProduct (q : SeedIndex × Bool ↪ X) (w : OutsideCoordinates X) (j : SeedIndex) : ℝ :=
  outsideA w (q (j, false)) * outsideB w (q (j, false)) *
    outsideA w (q (j, true)) * outsideB w (q (j, true))

def outsideBase (σ : Equiv.Perm X) (w : OutsideCoordinates X) : ℝ :=
  (∏ i, outsideT w i) * outsideY w *
    (outsideU w false * outsideP1 w + outsideU w true * outsideP2 σ w)

def outsideCoefficient (w : OutsideCoordinates X) : ℝ :=
  outsideU w false * outsideU w true *
    (outsideS w * outsideY w / (12 * (Fintype.card X : ℝ))) ^ 4

theorem outsideTotal_eq (w : OutsideCoordinates X) :
    outsideTotal w = (∑ i, outsideT w i) + (∑ i, outsideU w i) + outsideS w + outsideY w := by
  have hthree : (∑ i : Fin 3, w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
      outsideD0 w + outsideD w + outsideY w := by
    simp [Fin.sum_univ_succ, outsideD0, outsideD, outsideY, add_assoc]
  simp only [outsideTotal, Fintype.sum_sum_type, hthree, outsideS,
    outsideT, outsideU, outsideA, outsideB]
  ring

theorem continuous_outsideTotal : Continuous (outsideTotal (X := X)) := by
  unfold outsideTotal
  exact continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem continuous_outsideS : Continuous (outsideS (X := X)) := by
  unfold outsideS outsideA outsideB outsideD0 outsideD
  fun_prop

theorem continuous_outsideY : Continuous (outsideY (X := X)) := continuous_apply _

theorem continuous_outsidePairProduct (q : SeedIndex × Bool ↪ X) (j : SeedIndex) :
    Continuous (fun w => outsidePairProduct q w j) := by
  unfold outsidePairProduct outsideA outsideB
  fun_prop

theorem continuous_outsideBase (σ : Equiv.Perm X) : Continuous (outsideBase σ) := by
  unfold outsideBase outsideP1 outsideP2 outsideT outsideU outsideY outsideA outsideB outsideD0 outsideD
  fun_prop

theorem continuous_outsideCoefficient : Continuous (outsideCoefficient (X := X)) := by
  have hfalse : Continuous (fun w : OutsideCoordinates X => outsideU w false) := continuous_apply _
  have htrue : Continuous (fun w : OutsideCoordinates X => outsideU w true) := continuous_apply _
  exact (hfalse.mul htrue).mul
    ((((continuous_outsideS (X := X)).mul continuous_outsideY).div_const _).pow 4)

def outsideFeasible (q : SeedIndex × Bool ↪ X) : Set (OutsideCoordinates X) :=
  {w | (∀ i, 0 ≤ w i) ∧ outsideTotal w = 10 ∧
    outsideS w ∈ Icc (2 : ℝ) 4 ∧ outsideY w ∈ Icc (1 / 2 : ℝ) 4 ∧
    ∀ j : SeedIndex,
      (399 / 400 : ℝ) * outsideS w ^ 4 ≤
          (3 * (Fintype.card X : ℝ)) ^ 4 * outsidePairProduct q w j ∧
      (3 * (Fintype.card X : ℝ)) ^ 4 * outsidePairProduct q w j ≤
          (401 / 400 : ℝ) * outsideS w ^ 4}

theorem isClosed_outsideFeasible (q : SeedIndex × Bool ↪ X) : IsClosed (outsideFeasible q) := by
  have hnonneg : IsClosed {w : OutsideCoordinates X | ∀ i, 0 ≤ w i} :=
    by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have htotal : IsClosed {w : OutsideCoordinates X | outsideTotal w = 10} :=
    isClosed_eq continuous_outsideTotal continuous_const
  have hS : IsClosed {w : OutsideCoordinates X | outsideS w ∈ Icc (2 : ℝ) 4} :=
    isClosed_Icc.preimage continuous_outsideS
  have hY : IsClosed {w : OutsideCoordinates X | outsideY w ∈ Icc (1 / 2 : ℝ) 4} :=
    isClosed_Icc.preimage continuous_outsideY
  have hcoeff : IsClosed {w : OutsideCoordinates X | ∀ j : SeedIndex,
      (399 / 400 : ℝ) * outsideS w ^ 4 ≤
          (3 * (Fintype.card X : ℝ)) ^ 4 * outsidePairProduct q w j ∧
      (3 * (Fintype.card X : ℝ)) ^ 4 * outsidePairProduct q w j ≤
          (401 / 400 : ℝ) * outsideS w ^ 4} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    exact (isClosed_le (continuous_const.mul (continuous_outsideS.pow 4))
      (continuous_const.mul (continuous_outsidePairProduct q j))).inter
      (isClosed_le (continuous_const.mul (continuous_outsidePairProduct q j))
        (continuous_const.mul (continuous_outsideS.pow 4)))
  exact hnonneg.inter (htotal.inter (hS.inter (hY.inter hcoeff)))

theorem outsideFeasible_subset_cube (q : SeedIndex × Bool ↪ X) :
    outsideFeasible q ⊆ Icc (fun _ => (0 : ℝ)) (fun _ => (10 : ℝ)) := by
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro i
  have hle : w i ≤ ∑ j, w j := single_le_sum (fun j _ => hw.1 j) (mem_univ i)
  exact hle.trans_eq hw.2.1

theorem isCompact_outsideFeasible (q : SeedIndex × Bool ↪ X) : IsCompact (outsideFeasible q) :=
  isCompact_Icc.of_isClosed_subset (isClosed_outsideFeasible q) (outsideFeasible_subset_cube q)

abbrev Omega (q : SeedIndex × Bool ↪ X) := {w : OutsideCoordinates X // w ∈ outsideFeasible q}

instance omegaCompactSpace (q : SeedIndex × Bool ↪ X) : CompactSpace (Omega q) :=
  isCompact_iff_compactSpace.mp (isCompact_outsideFeasible q)

namespace Omega

variable {q : SeedIndex × Bool ↪ X} (w : Omega q)

theorem nonneg (i : OutsideIndex X) : 0 ≤ w.val i := w.property.1 i
theorem total : outsideTotal w.val = 10 := w.property.2.1
theorem S_mem : outsideS w.val ∈ Icc (2 : ℝ) 4 := w.property.2.2.1
theorem Y_mem : outsideY w.val ∈ Icc (1 / 2 : ℝ) 4 := w.property.2.2.2.1
theorem S_pos : 0 < outsideS w.val := by linarith [w.S_mem.1]

def t : Fin 5 → ℝ := outsideT w.val
def u : Bool → ℝ := outsideU w.val
def Y : ℝ := outsideY w.val

def aux : AuxWeights X where
  a := outsideA w.val
  b := outsideB w.val
  d0 := outsideD0 w.val
  d := outsideD w.val
  a_nonneg := fun i => w.nonneg _
  b_nonneg := fun i => w.nonneg _
  d0_nonneg := w.nonneg _
  d_nonneg := w.nonneg _

@[simp] theorem aux_S : w.aux.S = outsideS w.val := rfl
@[simp] theorem aux_P1 : w.aux.P1 = outsideP1 w.val := rfl
@[simp] theorem aux_P2 (σ : Equiv.Perm X) : w.aux.P2 σ = outsideP2 σ w.val := rfl
@[simp] theorem aux_pairProduct (j : SeedIndex) : w.aux.pairProduct q j = outsidePairProduct q w.val j := rfl

theorem total_eq_ten : (∑ i, w.t i) + (∑ i, w.u i) + w.aux.S + w.Y = 10 := by
  have h := w.total
  rw [outsideTotal_eq] at h
  exact h

def coefficients : CoefficientData seedL seedM :=
  ⟨fun j => (3 * (Fintype.card X : ℝ) / outsideS w.val) ^ 4 * outsidePairProduct q w.val j, by
    intro j
    dsimp only
    have hS4 : 0 < outsideS w.val ^ 4 := pow_pos w.S_pos _
    have h := w.property.2.2.2.2 j
    have heq : (3 * (Fintype.card X : ℝ) / outsideS w.val) ^ 4 * outsidePairProduct q w.val j =
        ((3 * (Fintype.card X : ℝ)) ^ 4 * outsidePairProduct q w.val j) / outsideS w.val ^ 4 := by
      rw [div_pow]
      ring
    rw [heq]
    exact ⟨(le_div_iff₀ hS4).mpr h.1, (div_le_iff₀ hS4).mpr h.2⟩⟩

@[simp] theorem coefficients_value (j : SeedIndex) :
    w.coefficients.value j = (3 * (Fintype.card X : ℝ) / w.aux.S) ^ 4 * w.aux.pairProduct q j := rfl

theorem continuous_coefficients : Continuous (coefficients (q := q)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have hS : Continuous (fun w : Omega q => outsideS w.val) :=
    continuous_outsideS.comp continuous_subtype_val
  have hpair : Continuous (fun w : Omega q => outsidePairProduct q w.val j) :=
    (continuous_outsidePairProduct q j).comp continuous_subtype_val
  exact ((continuous_const.div hS (fun w => w.S_pos.ne')).pow 4).mul hpair

def base (σ : Equiv.Perm X) : ℝ := outsideBase σ w.val
def coefficient : ℝ := outsideCoefficient w.val

theorem coefficient_nonneg : 0 ≤ w.coefficient := by
  exact mul_nonneg (mul_nonneg (w.nonneg _) (w.nonneg _)) (by positivity)

theorem continuous_base (σ : Equiv.Perm X) : Continuous (fun w : Omega q => w.base σ) :=
  (continuous_outsideBase σ).comp continuous_subtype_val

theorem continuous_coefficient : Continuous (coefficient (q := q)) :=
  continuous_outsideCoefficient.comp continuous_subtype_val

end Omega

end SingleTuran.Endpoint
