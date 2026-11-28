/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointGraphList

/-! # The literal auxiliary graph maximum

This is the finite statement of Proposition 2.2. The objective uses the
actual simple four-graphs. Dividing their normalized polynomials by `24`
recovers the unnormalized edge sum used in the endpoint source. Arbitrary
nonnegative vertex weights are covered, and an attaining weighting is
constructed for every positive prescribed total mass.
-/

@[expose] public section

noncomputable section

set_option maxRecDepth 4096

namespace SingleTuran.Endpoint

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {L M : ℕ}

local instance auxiliaryMaximumReserveDecEq (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance

local instance auxiliaryMaximumVertexDecEq (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

attribute [local irreducible] CoefficientData.muOne CoefficientData.muTwo
  CoefficientData.gamma CoefficientData.nu CoefficientData.beta

def fourWeightsOfMassFour (x : Vertex I → ℝ) (hx : ∀ v, 0 ≤ x v)
    (hsum : (∑ v, x v)=4) : FourWeights I where
  a i := x (aVertex i)
  b i := x (bVertex i)
  c i := x (cVertex i)
  d i := x (dVertex i)
  a_nonneg i := hx _
  b_nonneg i := hx _
  c_nonneg i := hx _
  d_nonneg i := hx _
  total := by rw [← sum_weight, weight_coordinates]; exact hsum

theorem vertexWeight_fourWeightsOfMassFour (x : Vertex I → ℝ) (hx : ∀ v, 0 ≤ x v)
    (hsum : (∑ v, x v)=4) : (fourWeightsOfMassFour x hx hsum).vertexWeight=x :=
  weight_coordinates x

def auxiliaryValue (T : SimpleGraph I) (root : I) (c : CoefficientData L M)
    (x : Vertex I → ℝ) : ℝ :=
  (∑ j, c.value j*(listedGraph T root j).polynomial x)/24

theorem auxiliaryValue_vertexWeight (T : SimpleGraph I) [DecidableRel T.Adj]
    (root : I) (c : CoefficientData L M) (y : FourWeights I) :
    auxiliaryValue T root c y.vertexWeight =
      y.weightedPolynomial (T.adjMatrix ℝ) root c.muOne c.muTwo c.gamma c.nu c.beta := by
  rw [auxiliaryValue, polynomial_listedGraph_sum]
  ring

theorem auxiliaryValue_mul (T : SimpleGraph I) (root : I) (c : CoefficientData L M)
    (a : ℝ) (x : Vertex I → ℝ) :
    auxiliaryValue T root c (fun v => a*x v) = a^4*auxiliaryValue T root c x := by
  unfold auxiliaryValue
  simp only [RGraph.polynomial_mul]
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem auxiliaryValue_le_finitePsi (c : CoefficientData seedL seedM)
    (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (x : Vertex (ReserveVertex m) → ℝ) (hx : ∀ v, 0 ≤ x v) (hsum : (∑ v, x v)=4) :
    auxiliaryValue (reserveCaterpillar ω m) (reserveRoot m hm) c x ≤ c.finitePsi ω m := by
  have h := (c.seed_weighted_maximum ω m hm).1 (fourWeightsOfMassFour x hx hsum)
  rw [← auxiliaryValue_vertexWeight, vertexWeight_fourWeightsOfMassFour] at h
  exact h

theorem auxiliaryValue_attains_finitePsi (c : CoefficientData seedL seedM)
    (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) :
    ∃ x : Vertex (ReserveVertex m) → ℝ, (∀ v, 0 ≤ x v) ∧ (∑ v, x v)=4 ∧
      auxiliaryValue (reserveCaterpillar ω m) (reserveRoot m hm) c x = c.finitePsi ω m := by
  obtain ⟨y, hy⟩ := (c.seed_weighted_maximum ω m hm).2
  refine ⟨y.vertexWeight, y.vertexWeight_nonneg, y.sum_vertexWeight, ?_⟩
  rw [auxiliaryValue_vertexWeight]
  exact hy

/-- The maximum at any positive total mass, needed in the ten-graph identity. -/
theorem auxiliaryValue_mass_maximum (c : CoefficientData seedL seedM)
    (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) {Y : ℝ} (hY : 0 < Y) :
    (∀ x : Vertex (ReserveVertex m) → ℝ, (∀ v, 0 ≤ x v) → (∑ v, x v)=Y →
      auxiliaryValue (reserveCaterpillar ω m) (reserveRoot m hm) c x ≤
        (Y/4)^4*c.finitePsi ω m) ∧
    (∃ x : Vertex (ReserveVertex m) → ℝ, (∀ v, 0 ≤ x v) ∧ (∑ v, x v)=Y ∧
      auxiliaryValue (reserveCaterpillar ω m) (reserveRoot m hm) c x =
        (Y/4)^4*c.finitePsi ω m) := by
  constructor
  · intro x hx hsum
    have hnonneg : ∀ v, 0 ≤ (4/Y)*x v := fun v =>
      mul_nonneg (by positivity) (hx v)
    have htotal : (∑ v, (4/Y)*x v)=4 := by rw [← mul_sum, hsum]; field_simp
    have h := auxiliaryValue_le_finitePsi c ω m hm (fun v => (4/Y)*x v) hnonneg htotal
    rw [auxiliaryValue_mul] at h
    have hscaled := mul_le_mul_of_nonneg_left h (show 0 ≤ (Y/4)^4 by positivity)
    have hid : (Y/4)^4*((4/Y)^4*
        auxiliaryValue (reserveCaterpillar ω m) (reserveRoot m hm) c x) =
        auxiliaryValue (reserveCaterpillar ω m) (reserveRoot m hm) c x := by
      field_simp [hY.ne']
    rwa [hid] at hscaled
  · obtain ⟨x, hx, hsum, hvalue⟩ := auxiliaryValue_attains_finitePsi c ω m hm
    refine ⟨fun v => (Y/4)*x v, fun v => mul_nonneg (by positivity) (hx v), ?_, ?_⟩
    · rw [← mul_sum, hsum]
      ring
    · rw [auxiliaryValue_mul, hvalue]

def seedListedGraph (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) :
    SeedIndex → RGraph 4 (Vertex (ReserveVertex m)) :=
  listedGraph (reserveCaterpillar ω m) (reserveRoot m hm)

theorem lagrangian_seedListedGraph (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) (j : SeedIndex) :
    (seedListedGraph ω m hm j).lagrangian=alpha 4 := by
  have hedge : (reserveCaterpillar ω m).Adj (reserveRoot m hm)
      (Sum.inl (Sum.inr (⟨0, hm⟩, (0 : Fin 14)))) := by
    change (⟨0, hm⟩ : Fin m)=⟨0, hm⟩ ∧ (0:Fin 14).val < (ω 0).val+5
    exact ⟨rfl, by omega⟩
  exact lagrangian_listedGraph _ (reserveRoot m hm) (Sum.inr 0)
    (by simp [reserveRoot]) hedge j

namespace CoefficientData

theorem finitePsi_pos (c : CoefficientData seedL seedM) (ω : ℕ → Digit) (m : ℕ) :
    0 < c.finitePsi ω m := by
  have hx := (cfTruncation_mem_tailInterval ω c.seed_ratio_mem m).1
  have hβ := c.seed_beta_mem.1
  have hν := c.seed_nu_pos
  have hγ := c.seed_gamma_mem.1
  have hμ₁ := c.seed_muOne_lower
  have hμ₂ := c.seed_muTwo_lower
  have hfrac : 0 ≤ c.beta^2*cfTruncation ω (c.gamma/c.nu) m /
      (c.nu+2*c.beta*cfTruncation ω (c.gamma/c.nu) m) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hx)
      (add_nonneg hν.le (mul_nonneg (mul_nonneg (by norm_num) hβ) hx))
  unfold finitePsi
  linarith only [hμ₁,hμ₂,hγ,hfrac]

theorem finitePsi_one_le_seedQ (ω : ℕ → Digit) (m : ℕ) (_hm : 0 < m) :
    (one seedL seedM).finitePsi ω m ≤ (seedQ:ℝ) := by
  have hs : (5:ℝ) ∈ parameterInterval := by norm_num [parameterInterval]
  have hx := (cfTruncation_mem_tailInterval ω hs m).1
  have hden : 0 < (65536:ℝ)+2*cfTruncation ω 5 m := by linarith
  have hfrac : cfTruncation ω 5 m/((65536:ℝ)+2*cfTruncation ω 5 m) ≤ 1 := by
    apply (div_le_one₀ hden).mpr
    linarith
  rw [finitePsi, muOne_one, muTwo_one, gamma_one, beta_one, nu_one]
  norm_num only [seedL, seedM, seedQ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    one_pow, one_mul] at *
  linarith only [hfrac]

end CoefficientData
end SingleTuran.Endpoint
