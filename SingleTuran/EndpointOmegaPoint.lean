/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointOmega
public import SingleTuran.EndpointAuxUniform

/-! # Concrete points of the common compact domain

The constructor accepts exactly the outside weights, total mass, and
localized coefficient bounds. The source's uniform test point proves that
the common compact domain is nonempty.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Finset
open scoped Topology BigOperators

variable {X : Type*} [Fintype X]

def outsideFromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    OutsideCoordinates X
  | Sum.inl i => t i
  | Sum.inr (Sum.inl i) => u i
  | Sum.inr (Sum.inr (Sum.inl i)) => a i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => b i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => if i = 0 then d0 else if i = 1 then d else Y

@[simp] theorem outsideT_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    outsideT (outsideFromParts t u a b d0 d Y) = t := rfl
@[simp] theorem outsideU_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    outsideU (outsideFromParts t u a b d0 d Y) = u := rfl
@[simp] theorem outsideA_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    outsideA (outsideFromParts t u a b d0 d Y) = a := rfl
@[simp] theorem outsideB_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    outsideB (outsideFromParts t u a b d0 d Y) = b := rfl
@[simp] theorem outsideD0_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    outsideD0 (outsideFromParts t u a b d0 d Y) = d0 := by simp [outsideD0, outsideFromParts]
@[simp] theorem outsideD_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    outsideD (outsideFromParts t u a b d0 d Y) = d := by simp [outsideD, outsideFromParts]
@[simp] theorem outsideY_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ) :
    outsideY (outsideFromParts t u a b d0 d Y) = Y := by simp [outsideY, outsideFromParts]

theorem outsideFromParts_nonneg (t : Fin 5 → ℝ) (u : Bool → ℝ) (a b : X → ℝ) (d0 d Y : ℝ)
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, 0 ≤ u i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hd0 : 0 ≤ d0) (hd : 0 ≤ d) (hY : 0 ≤ Y) :
    ∀ i, 0 ≤ outsideFromParts t u a b d0 d Y i := by
  rintro (i | i | i | i | i)
  · exact ht i
  · exact hu i
  · exact ha i
  · exact hb i
  · fin_cases i <;> simp [outsideFromParts] <;> assumption

@[simp] theorem outsideS_fromParts (t : Fin 5 → ℝ) (u : Bool → ℝ) (x : AuxWeights X) (Y : ℝ) :
    outsideS (outsideFromParts t u x.a x.b x.d0 x.d Y) = x.S := by
  simp only [outsideS, outsideA_fromParts, outsideB_fromParts, outsideD0_fromParts, outsideD_fromParts]
  rfl

@[simp] theorem outsidePairProduct_fromParts (q : SeedIndex × Bool ↪ X) (t : Fin 5 → ℝ)
    (u : Bool → ℝ) (x : AuxWeights X) (Y : ℝ) (j : SeedIndex) :
    outsidePairProduct q (outsideFromParts t u x.a x.b x.d0 x.d Y) j = x.pairProduct q j := rfl

namespace Omega

def ofParts (q : SeedIndex × Bool ↪ X) (t : Fin 5 → ℝ) (u : Bool → ℝ) (x : AuxWeights X) (Y : ℝ)
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, 0 ≤ u i)
    (htotal : (∑ i, t i) + (∑ i, u i) + x.S + Y = 10)
    (hS : x.S ∈ Icc (2 : ℝ) 4) (hY : Y ∈ Icc (1 / 2 : ℝ) 4)
    (hcoeff : ∀ j, (3 * (Fintype.card X : ℝ) / x.S) ^ 4 * x.pairProduct q j ∈
      Icc (399 / 400 : ℝ) (401 / 400 : ℝ)) : Omega q :=
  ⟨outsideFromParts t u x.a x.b x.d0 x.d Y, by
    refine ⟨outsideFromParts_nonneg _ _ _ _ _ _ _ ht hu x.a_nonneg x.b_nonneg
      x.d0_nonneg x.d_nonneg (by linarith [hY.1]), ?_, ?_, ?_, ?_⟩
    · simpa only [outsideTotal_eq, outsideT_fromParts, outsideU_fromParts, outsideS_fromParts,
        outsideY_fromParts] using htotal
    · simpa only [outsideS_fromParts] using hS
    · simpa only [outsideY_fromParts] using hY
    · intro j
      simp only [outsideS_fromParts, outsidePairProduct_fromParts]
      have hS4 : 0 < x.S ^ 4 := pow_pos (by linarith [hS.1]) _
      have heq : (3 * (Fintype.card X : ℝ) / x.S) ^ 4 * x.pairProduct q j =
          ((3 * (Fintype.card X : ℝ)) ^ 4 * x.pairProduct q j) / x.S ^ 4 := by
        rw [div_pow]
        ring
      have h := hcoeff j
      rw [heq] at h
      exact ⟨(le_div_iff₀ hS4).mp h.1, (div_le_iff₀ hS4).mp h.2⟩⟩

@[simp] theorem ofParts_t (q : SeedIndex × Bool ↪ X) (t : Fin 5 → ℝ) (u : Bool → ℝ)
    (x : AuxWeights X) (Y : ℝ) (ht hu htotal hS hY hcoeff) :
    (ofParts q t u x Y ht hu htotal hS hY hcoeff).t = t := rfl

@[simp] theorem ofParts_u (q : SeedIndex × Bool ↪ X) (t : Fin 5 → ℝ) (u : Bool → ℝ)
    (x : AuxWeights X) (Y : ℝ) (ht hu htotal hS hY hcoeff) :
    (ofParts q t u x Y ht hu htotal hS hY hcoeff).u = u := rfl

@[simp] theorem ofParts_Y (q : SeedIndex × Bool ↪ X) (t : Fin 5 → ℝ) (u : Bool → ℝ)
    (x : AuxWeights X) (Y : ℝ) (ht hu htotal hS hY hcoeff) :
    (ofParts q t u x Y ht hu htotal hS hY hcoeff).Y = Y := by
  exact outsideY_fromParts _ _ _ _ _ _ _

@[simp] theorem ofParts_aux (q : SeedIndex × Bool ↪ X) (t : Fin 5 → ℝ) (u : Bool → ℝ)
    (x : AuxWeights X) (Y : ℝ) (ht hu htotal hS hY hcoeff) :
    (ofParts q t u x Y ht hu htotal hS hY hcoeff).aux = x := by
  cases x
  rfl

section Test

variable [Nonempty X]

def testPoint (q : SeedIndex × Bool ↪ X) : Omega q :=
  ofParts q (fun _ => 1) (fun _ => 1 / 2) (uniformAuxWeights X 3 (by norm_num)) 1
    (by intro i; norm_num) (by intro i; norm_num)
    (by rw [uniformAuxWeights_S]; norm_num)
    (by rw [uniformAuxWeights_S]; norm_num) (by norm_num)
    (by
      intro j
      have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
      rw [uniformAuxWeights_S]
      have heq : (3 * (Fintype.card X : ℝ) / 3) ^ 4 *
          (uniformAuxWeights X 3 (by norm_num)).pairProduct q j = 1 := by
        dsimp [AuxWeights.pairProduct, uniformAuxWeights]
        field_simp [hn]
        <;> ring
      rw [heq]
      norm_num)

@[simp] theorem testPoint_t (q : SeedIndex × Bool ↪ X) : (testPoint q).t = fun _ => 1 := rfl
@[simp] theorem testPoint_u (q : SeedIndex × Bool ↪ X) : (testPoint q).u = fun _ => 1 / 2 := rfl
@[simp] theorem testPoint_Y (q : SeedIndex × Bool ↪ X) : (testPoint q).Y = 1 := by
  simp only [testPoint, ofParts_Y]
@[simp] theorem testPoint_aux (q : SeedIndex × Bool ↪ X) :
    (testPoint q).aux = uniformAuxWeights X 3 (by norm_num) := by simp only [testPoint, ofParts_aux]

end Test

end Omega

instance omegaNonempty (q : SeedIndex × Bool ↪ X) : Nonempty (Omega q) := by
  let j : SeedIndex := Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))
  letI : Nonempty X := ⟨q (j, false)⟩
  exact ⟨Omega.testPoint q⟩

end SingleTuran.Endpoint
