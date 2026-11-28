/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCoefficients
public import SingleTuran.EndpointPhi

/-! # Topology of the repeated-list coefficient cube

The continuous block sums and the exact parameter bounds identify the
source's finite and infinite weighted maxima with the rational transform.
The error estimate below is uniform over the entire actual coefficient cube
and every digit sequence, without enumerating any coefficient indices.
-/

@[expose] public section

namespace SingleTuran.Endpoint

set_option maxRecDepth 4096

open Set Filter
open scoped Topology BigOperators

namespace CoefficientData

variable {L M : ℕ}

instance compactSpace (L M : ℕ) : CompactSpace (CoefficientData L M) :=
  isCompact_iff_compactSpace.mp (isCompact_pi_infinite (fun _ => isCompact_Icc))

instance nonempty (L M : ℕ) : Nonempty (CoefficientData L M) :=
  ⟨⟨fun _ => 1, by intro j; norm_num⟩⟩

theorem continuous_value (j : AuxiliaryIndex L M) :
    Continuous (fun c : CoefficientData L M => c.value j) :=
  (continuous_apply j).comp continuous_subtype_val

theorem continuous_muOne : Continuous (muOne (L := L) (M := M)) := by
  unfold muOne
  exact continuous_finsetSum _ (fun _ _ => continuous_value _)

theorem continuous_muTwo : Continuous (muTwo (L := L) (M := M)) := by
  unfold muTwo
  exact continuous_finsetSum _ (fun _ _ => continuous_value _)

theorem continuous_gamma : Continuous (gamma (L := L) (M := M)) := by
  unfold gamma
  exact continuous_finsetSum _ (fun _ _ => continuous_value _)

theorem continuous_nu : Continuous (nu (L := L) (M := M)) := by
  unfold nu
  exact continuous_finsetSum _ (fun _ _ => continuous_value _)

theorem continuous_beta : Continuous (beta (L := L) (M := M)) := continuous_value _

-- Keep the symbolic block sums opaque while specializing to the large fixed
-- index sizes. Otherwise definitional unification can unfold their finite
-- enumerators, although the proofs use only the block-sum lemmas above.
attribute [local irreducible] muOne muTwo gamma nu beta

theorem infinitePsi_eq_psi (c : CoefficientData L M) (ω : ℕ → Digit) :
    c.infinitePsi ω = psi c.muOne c.muTwo c.gamma c.nu c.beta ω := rfl

theorem finitePsi_eq_finitePsi (c : CoefficientData L M) (ω : ℕ → Digit) (n : ℕ) :
    c.finitePsi ω n = Endpoint.finitePsi c.muOne c.muTwo c.gamma c.nu c.beta ω n := rfl


theorem continuous_muOne_comp {A : Type*} [TopologicalSpace A]
    (c : A → CoefficientData L M) (hc : Continuous c) :
    Continuous (fun p => (c p).muOne) := continuous_muOne.comp hc

theorem continuous_muTwo_comp {A : Type*} [TopologicalSpace A]
    (c : A → CoefficientData L M) (hc : Continuous c) :
    Continuous (fun p => (c p).muTwo) := continuous_muTwo.comp hc

theorem continuous_gamma_comp {A : Type*} [TopologicalSpace A]
    (c : A → CoefficientData L M) (hc : Continuous c) :
    Continuous (fun p => (c p).gamma) := continuous_gamma.comp hc

theorem continuous_nu_comp {A : Type*} [TopologicalSpace A]
    (c : A → CoefficientData L M) (hc : Continuous c) :
    Continuous (fun p => (c p).nu) := continuous_nu.comp hc

theorem continuous_beta_comp {A : Type*} [TopologicalSpace A]
    (c : A → CoefficientData L M) (hc : Continuous c) :
    Continuous (fun p => (c p).beta) := continuous_beta.comp hc

theorem continuous_infinitePsi_of_bounds {A : Type*} [TopologicalSpace A]
    (c : A → CoefficientData L M) (ω : A → ℕ → Digit)
    (hc : Continuous c) (hω : Continuous ω)
    (hν : ∀ p, 0 < (c p).nu) (hβ : ∀ p, 0 ≤ (c p).beta)
    (hs : ∀ p, (c p).gamma / (c p).nu ∈ parameterInterval) :
    Continuous (fun p => (c p).infinitePsi (ω p)) :=
  Endpoint.continuous_psi (continuous_muOne_comp c hc) (continuous_muTwo_comp c hc)
    (continuous_gamma_comp c hc) (continuous_nu_comp c hc) (continuous_beta_comp c hc)
    hω hν hβ hs

theorem continuous_finitePsi_of_bounds {A : Type*} [TopologicalSpace A]
    (c : A → CoefficientData L M) (ω : A → ℕ → Digit)
    (hc : Continuous c) (hω : Continuous ω)
    (hν : ∀ p, 0 < (c p).nu) (hβ : ∀ p, 0 ≤ (c p).beta)
    (hs : ∀ p, (c p).gamma / (c p).nu ∈ parameterInterval) (n : ℕ) :
    Continuous (fun p => (c p).finitePsi (ω p) n) :=
  Endpoint.continuous_finitePsi (continuous_muOne_comp c hc) (continuous_muTwo_comp c hc)
    (continuous_gamma_comp c hc) (continuous_nu_comp c hc) (continuous_beta_comp c hc)
    hω hν hβ hs n

noncomputable def phiDataOfBounds {K : Type*} [TopologicalSpace K]
    (c : K → CoefficientData L M) (base coefficient : K → ℝ)
    (hc : Continuous c) (hbase : Continuous base) (hcoef : Continuous coefficient)
    (hcoefnonneg : ∀ p, 0 ≤ coefficient p)
    (hν : ∀ p, 0 < (c p).nu) (hβ : ∀ p, 0 ≤ (c p).beta)
    (hs : ∀ p, (c p).gamma / (c p).nu ∈ parameterInterval) : PhiData K where
  base := base
  coefficient := coefficient
  mu1 := fun p => (c p).muOne
  mu2 := fun p => (c p).muTwo
  gamma := fun p => (c p).gamma
  nu := fun p => (c p).nu
  beta := fun p => (c p).beta
  continuous_base := hbase
  continuous_coefficient := hcoef
  continuous_mu1 := continuous_muOne_comp c hc
  continuous_mu2 := continuous_muTwo_comp c hc
  continuous_gamma := continuous_gamma_comp c hc
  continuous_nu := continuous_nu_comp c hc
  continuous_beta := continuous_beta_comp c hc
  coefficient_nonneg := hcoefnonneg
  nu_pos := hν
  beta_nonneg := hβ
  ratio_mem := hs

end CoefficientData

end SingleTuran.Endpoint
