/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointOmegaPhi
public import SingleTuran.EndpointAuxiliaryMaximum
public import SingleTuran.EndpointTenWeights

/-! # Identifying the common compact maximum with the actual ten-graph

Both directions are proved using the attained auxiliary maximum. The sole
localization hypothesis says that actual maximizing ten-graph weights obey
the stated S/Y bounds and coefficient cube. It is not a maximum identity.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Finset SingleSpectrum SingleSpectrum.RGraph
open scoped Topology BigOperators

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

attribute [local irreducible] CoefficientData.muOne CoefficientData.muTwo
  CoefficientData.gamma CoefficientData.nu CoefficientData.beta

local instance omegaGraphReserveDecidableEq (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance
local instance omegaGraphVertexDecidableEq (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

theorem card_pos_of_seedPairEmbedding (q : SeedIndex × Bool ↪ X) : 0 < Fintype.card X := by
  let j : SeedIndex := Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))
  exact Fintype.card_pos_iff.mpr ⟨q (j, false)⟩

namespace Omega

variable {q : SeedIndex × Bool ↪ X} (w : Omega q)

theorem pairProduct_eq_scaled_coefficient (j : SeedIndex) :
    w.aux.pairProduct q j = (w.aux.S / (3 * (Fintype.card X : ℝ))) ^ 4 * w.coefficients.value j := by
  rw [w.coefficients_value]
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (card_pos_of_seedPairEmbedding q).ne'
  have hS : w.aux.S ≠ 0 := w.S_pos.ne'
  field_simp [hn, hS]

theorem coefficient_factorization :
    w.coefficient = w.u false * w.u true *
      (w.aux.S / (3 * (Fintype.card X : ℝ))) ^ 4 * (w.Y / 4) ^ 4 := by
  change w.u false * w.u true * (w.aux.S * w.Y / (12 * (Fintype.card X : ℝ))) ^ 4 = _
  ring

def toTenWeights (y : Vertex I → ℝ) (hy : ∀ v, 0 ≤ y v) (hsum : (∑ v, y v) = w.Y) :
    TenWeights X I where
  t := w.t
  u := w.u
  aux := w.aux
  y := y
  t_nonneg := fun i => w.nonneg _
  u_nonneg := fun i => w.nonneg _
  y_nonneg := hy
  total := by rw [hsum]; exact w.total_eq_ten

theorem toTenWeights_value (σ : Equiv.Perm X) (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (y : Vertex (ReserveVertex m) → ℝ) (hy : ∀ v, 0 ≤ y v) (hsum : (∑ v, y v) = w.Y) :
    (w.toTenWeights y hy hsum).value σ q (seedListedGraph ω m hm) =
      w.base σ + w.u false * w.u true * (w.aux.S / (3 * (Fintype.card X : ℝ))) ^ 4 *
        auxiliaryValue (reserveCaterpillar ω m) (reserveRoot m hm) w.coefficients y := by
  have hsumprod :
      (∑ j : SeedIndex, w.aux.pairProduct q j * (seedListedGraph ω m hm j).polynomial y) =
        (w.aux.S / (3 * (Fintype.card X : ℝ))) ^ 4 *
          ∑ j : SeedIndex, w.coefficients.value j * (seedListedGraph ω m hm j).polynomial y := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [w.pairProduct_eq_scaled_coefficient j]
    ring
  change (∏ i, w.t i) * (∑ v, y v) * (w.u false * w.aux.P1 + w.u true * w.aux.P2 σ) +
    w.u false * w.u true / 24 *
      (∑ j, w.aux.pairProduct q j * (seedListedGraph ω m hm j).polynomial y) = _
  rw [hsum, hsumprod]
  change w.base σ + w.u false * w.u true / 24 *
    ((w.aux.S / (3 * (Fintype.card X : ℝ))) ^ 4 *
      ∑ j, w.coefficients.value j * (seedListedGraph ω m hm j).polynomial y) = _
  unfold auxiliaryValue seedListedGraph
  ring

theorem toTenWeights_value_le (σ : Equiv.Perm X) (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (y : Vertex (ReserveVertex m) → ℝ) (hy : ∀ v, 0 ≤ y v) (hsum : (∑ v, y v) = w.Y) :
    (w.toTenWeights y hy hsum).value σ q (seedListedGraph ω m hm) ≤
      w.base σ + w.coefficient * w.coefficients.finitePsi ω m := by
  have hYlo : (1 / 2 : ℝ) ≤ w.Y := w.Y_mem.1
  have hY : 0 < w.Y := by linarith only [hYlo]
  have h := (auxiliaryValue_mass_maximum w.coefficients ω m hm hY).1 y hy hsum
  have hfactor : 0 ≤ w.u false * w.u true *
      (w.aux.S / (3 * (Fintype.card X : ℝ))) ^ 4 :=
    mul_nonneg (mul_nonneg (w.nonneg _) (w.nonneg _)) (by positivity)
  rw [w.toTenWeights_value σ ω m hm y hy hsum]
  calc
    _ ≤ w.base σ + w.u false * w.u true * (w.aux.S / (3 * (Fintype.card X : ℝ))) ^ 4 *
        ((w.Y / 4) ^ 4 * w.coefficients.finitePsi ω m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h hfactor)
    _ = _ := by rw [w.coefficient_factorization]; ring

theorem exists_tenWeights_value_eq (σ : Equiv.Perm X) (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) :
    ∃ z : TenWeights X (ReserveVertex m),
      z.value σ q (seedListedGraph ω m hm) =
        w.base σ + w.coefficient * w.coefficients.finitePsi ω m := by
  have hYlo : (1 / 2 : ℝ) ≤ w.Y := w.Y_mem.1
  have hY : 0 < w.Y := by linarith only [hYlo]
  obtain ⟨y, hy, hsum, hvalue⟩ := (auxiliaryValue_mass_maximum w.coefficients ω m hm hY).2
  refine ⟨w.toTenWeights y hy hsum, ?_⟩
  rw [w.toTenWeights_value σ ω m hm y hy hsum, hvalue, w.coefficient_factorization]
  ring

end Omega

namespace TenWeights

def toOmega (w : TenWeights X I) (q : SeedIndex × Bool ↪ X)
    (hS : w.aux.S ∈ Icc (2 : ℝ) 4) (hY : w.Y ∈ Icc (1 / 2 : ℝ) 4)
    (hcoeff : ∀ j, (3 * (Fintype.card X : ℝ) / w.aux.S) ^ 4 * w.aux.pairProduct q j ∈
      Icc (399 / 400 : ℝ) (401 / 400 : ℝ)) : Omega q :=
  Omega.ofParts q w.t w.u w.aux w.Y w.t_nonneg w.u_nonneg w.total hS hY hcoeff

theorem toOmega_roundtrip (w : TenWeights X I) (q : SeedIndex × Bool ↪ X)
    (hS hY hcoeff) :
    (w.toOmega q hS hY hcoeff).toTenWeights w.y w.y_nonneg rfl = w := by
  cases w
  rfl

end TenWeights

/-- The common compact maximum is derived from the actual finite graph.
The explicit hypothesis is exactly the outstanding maximizer localization. -/
theorem lagrangian_tenGraph_eq_omegaFinitePhi
    (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (hlocal : ∀ w : TenWeights X (ReserveVertex m),
      w.IsMaximizing σ q (seedListedGraph ω m hm) →
        w.aux.S ∈ Icc (2 : ℝ) 4 ∧ w.Y ∈ Icc (1 / 2 : ℝ) 4 ∧
          ∀ j, (3 * (Fintype.card X : ℝ) / w.aux.S) ^ 4 * w.aux.pairProduct q j ∈
            Icc (399 / 400 : ℝ) (401 / 400 : ℝ)) :
    (tenGraph σ q (seedListedGraph ω m hm)).lagrangian / alpha 10 = omegaFinitePhi q σ ω m := by
  apply le_antisymm
  · obtain ⟨w, hw, hvalue⟩ := exists_tenWeights_maximum σ q (seedListedGraph ω m hm)
    obtain ⟨hS, hY, hcoeff⟩ := hlocal w hw
    let p := w.toOmega q hS hY hcoeff
    have hupper := p.toTenWeights_value_le σ ω m hm w.y w.y_nonneg rfl
    rw [w.toOmega_roundtrip q hS hY hcoeff] at hupper
    have hmax := le_compactMaximum ((omegaPhiData q σ).continuous_finiteObjective_fixed ω m) p
    rw [omegaPhiData_finiteObjective] at hmax
    rw [← hvalue]
    exact hupper.trans hmax
  · obtain ⟨p, hp⟩ := omegaFinitePhi_attained q σ ω m
    obtain ⟨w, hw⟩ := p.exists_tenWeights_value_eq σ ω m hm
    rw [← hp, ← hw]
    exact w.value_le_lagrangian σ q (seedListedGraph ω m hm)

end SingleTuran.Endpoint
