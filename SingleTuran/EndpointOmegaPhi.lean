/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointOmegaPoint
public import SingleTuran.EndpointCoefficientAnalysis
public import SingleTuran.EndpointPhiLimits

/-! # Symbolic maxima on the actual common feasible domain

All hypotheses of the common-maximum analysis are supplied by the explicit
Omega domain. The only graph-specific step remaining at this interface is
identification of each finite maximum with the finite graph Lagrangian.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Filter Finset
open scoped Topology BigOperators

variable {X : Type*} [Fintype X]

attribute [local irreducible] CoefficientData.muOne CoefficientData.muTwo
  CoefficientData.gamma CoefficientData.nu CoefficientData.beta

def omegaPhiData (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) : PhiData (Omega q) :=
  CoefficientData.phiData (Omega.coefficients (q := q)) (fun w => w.base σ)
    (Omega.coefficient (q := q)) Omega.continuous_coefficients (Omega.continuous_base σ)
    Omega.continuous_coefficient (fun w => w.coefficient_nonneg)

@[simp] theorem omegaPhiData_objective (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X)
    (ω : ℕ → Digit) (w : Omega q) :
    (omegaPhiData q σ).objective ω w = w.base σ + w.coefficient * w.coefficients.infinitePsi ω := rfl

@[simp] theorem omegaPhiData_finiteObjective (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X)
    (ω : ℕ → Digit) (m : ℕ) (w : Omega q) :
    (omegaPhiData q σ).finiteObjective ω m w =
      w.base σ + w.coefficient * w.coefficients.finitePsi ω m := rfl

def omegaPhi (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) (ω : ℕ → Digit) : ℝ :=
  (omegaPhiData q σ).phi ω

def omegaFinitePhi (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) (ω : ℕ → Digit) (m : ℕ) : ℝ :=
  (omegaPhiData q σ).finitePhi ω m

theorem omegaPhi_attained (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) (ω : ℕ → Digit) :
    ∃ w : Omega q, w.base σ + w.coefficient * w.coefficients.infinitePsi ω = omegaPhi q σ ω :=
  (omegaPhiData q σ).phi_attained ω

theorem omegaFinitePhi_attained (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X)
    (ω : ℕ → Digit) (m : ℕ) :
    ∃ w : Omega q, w.base σ + w.coefficient * w.coefficients.finitePsi ω m =
      omegaFinitePhi q σ ω m := (omegaPhiData q σ).finitePhi_attained ω m

theorem continuous_omegaPhi (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) :
    Continuous (omegaPhi q σ) := (omegaPhiData q σ).continuous_phi

theorem tendstoUniformly_omegaFinitePhi (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) :
    TendstoUniformly (fun m ω => omegaFinitePhi q σ ω m) (omegaPhi q σ) atTop :=
  (omegaPhiData q σ).tendstoUniformly_finitePhi

theorem tendsto_omegaFinitePhi (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) (ω : ℕ → Digit) :
    Tendsto (omegaFinitePhi q σ ω) atTop (𝓝 (omegaPhi q σ ω)) :=
  (omegaPhiData q σ).tendsto_finitePhi ω

theorem range_omegaPhi_eq_interval (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) :
    range (omegaPhi q σ) =
      Icc (omegaPhi q σ (fun _ => (0 : Digit))) (omegaPhi q σ (fun _ => (9 : Digit))) :=
  (omegaPhiData q σ).range_phi_eq_interval

namespace Omega

variable [Nonempty X]

theorem testPoint_coefficients (q : SeedIndex × Bool ↪ X) :
    (testPoint q).coefficients = CoefficientData.one seedL seedM := by
  apply Subtype.ext
  funext j
  change (testPoint q).coefficients.value j = (CoefficientData.one seedL seedM).value j
  rw [coefficients_value, testPoint_aux, uniformAuxWeights_S, CoefficientData.value_one]
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  dsimp [AuxWeights.pairProduct, uniformAuxWeights]
  field_simp [hn]
  <;> ring

theorem testPoint_base (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X) :
    (testPoint q).base σ = 1 := by
  change (∏ i, (testPoint q).t i) * (testPoint q).Y *
    ((testPoint q).u false * (testPoint q).aux.P1 +
      (testPoint q).u true * (testPoint q).aux.P2 σ) = 1
  rw [testPoint_t, testPoint_Y, testPoint_u, testPoint_aux,
    uniformAuxWeights_P1, uniformAuxWeights_P2]
  norm_num

theorem testPoint_coefficient (q : SeedIndex × Bool ↪ X) :
    (testPoint q).coefficient = 1 / (4 ^ 5 * (Fintype.card X : ℝ) ^ 4) := by
  change (testPoint q).u false * (testPoint q).u true *
    ((testPoint q).aux.S * (testPoint q).Y / (12 * (Fintype.card X : ℝ))) ^ 4 = _
  rw [testPoint_u, testPoint_aux, testPoint_Y, uniformAuxWeights_S]
  ring

end Omega

theorem omegaFinitePhi_test_lower (q : SeedIndex × Bool ↪ X) (σ : Equiv.Perm X)
    (ω : ℕ → Digit) (m : ℕ) :
    1 + (CoefficientData.one seedL seedM).finitePsi ω m /
      (4 ^ 5 * (Fintype.card X : ℝ) ^ 4) ≤ omegaFinitePhi q σ ω m := by
  let j : SeedIndex := Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))
  letI : Nonempty X := ⟨q (j, false)⟩
  have h := le_compactMaximum
    ((omegaPhiData q σ).continuous_finiteObjective_fixed ω m) (Omega.testPoint q)
  change (omegaPhiData q σ).finiteObjective ω m (Omega.testPoint q) ≤ omegaFinitePhi q σ ω m at h
  rw [omegaPhiData_finiteObjective, Omega.testPoint_base, Omega.testPoint_coefficient,
    Omega.testPoint_coefficients] at h
  convert h using 1 <;> ring

end SingleTuran.Endpoint
