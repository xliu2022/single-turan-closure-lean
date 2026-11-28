/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointOmegaGraphMaximum
public import SingleTuran.EndpointTenTemplates
public import SingleTuran.SeedWidening

/-! # Assembling the endpoint seed from the actual template estimates

The two hypotheses are the localization and error estimates for the actual
finite ten-graphs. The compact maximum, its interval image, the limiting
finite graph values, and the overlap of consecutive intervals are all
proved. Prefix length zero is never used as a graph representation.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology BigOperators

local instance seedAssemblyReserveDecEq (m : ℕ) : DecidableEq (ReserveVertex m) := inferInstance
local instance seedAssemblyVertexDecEq (m : ℕ) : DecidableEq (Vertex (ReserveVertex m)) :=
  inferInstanceAs (DecidableEq ((ReserveVertex m ⊕ ReserveVertex m) ⊕
    (ReserveVertex m ⊕ ReserveVertex m)))

attribute [local irreducible] CoefficientData.muOne CoefficientData.muTwo
  CoefficientData.gamma CoefficientData.nu CoefficientData.beta

/-- Extending the endpoint sequence over the finitely many unused values
of `n` keeps its asymptotic statements on the ordinary natural filter. -/
def seedEndpointPhi (n : ℕ) (ω : ℕ → Digit) : ℝ :=
  if hn : 2 * seedQ ≤ n then
    omegaPhi (seedPairEmbedding n hn) (finRotate n) ω
  else 1

theorem seedEndpointPhi_eq (n : ℕ) (hn : 2 * seedQ ≤ n) (ω : ℕ → Digit) :
    seedEndpointPhi n ω = omegaPhi (seedPairEmbedding n hn) (finRotate n) ω := by
  simp only [seedEndpointPhi, dite_eq_left hn]

section ActualEstimates

variable
  (hlocal : ∀ (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 2 * seedQ ≤ n)
    (w : TenWeights (Fin n) (ReserveVertex m)),
    w.IsMaximizing (finRotate n) (seedPairEmbedding n hn) (seedListedGraph ω m hm) →
      w.aux.S ∈ Icc (2 : ℝ) 4 ∧ w.Y ∈ Icc (1 / 2 : ℝ) 4 ∧
        ∀ j : SeedIndex, (3 * (n : ℝ) / w.aux.S) ^ 4 *
          w.aux.pairProduct (seedPairEmbedding n hn) j ∈
            Icc (399 / 400 : ℝ) (401 / 400 : ℝ))
  (herror : ∀ (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 2 * seedQ ≤ n),
    0 ≤ (seedTenGraph ω m hm n hn).lagrangian / alpha 10 - 1 -
        (CoefficientData.one seedL seedM).finitePsi ω m / (4 ^ 5 * (n : ℝ) ^ 4) ∧
      (seedTenGraph ω m hm n hn).lagrangian / alpha 10 - 1 -
        (CoefficientData.one seedL seedM).finitePsi ω m / (4 ^ 5 * (n : ℝ) ^ 4) ≤
          (seedQ : ℝ) / (4000 * (n : ℝ) ^ 5))

include hlocal in
theorem seedFinitePhi_eq_lagrangian (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : 2 * seedQ ≤ n) :
    omegaFinitePhi (seedPairEmbedding n hn) (finRotate n) ω m =
      (seedTenGraph ω m hm n hn).lagrangian / alpha 10 := by
  symm
  apply lagrangian_tenGraph_eq_omegaFinitePhi
  intro w hw
  simpa only [Fintype.card_fin] using hlocal ω m hm n hn w hw

include hlocal herror in
/-- The finite graph estimate passes to the actual common compact maximum
by the proved finite-prefix convergence. -/
theorem seedEndpointPhi_error_bounds (ω : ℕ → Digit) (n : ℕ) (hn : 2 * seedQ ≤ n) :
    0 ≤ seedEndpointPhi n ω -
        (1 + (CoefficientData.one seedL seedM).infinitePsi ω / (4 ^ 5 * (n : ℝ) ^ 4)) ∧
      seedEndpointPhi n ω -
        (1 + (CoefficientData.one seedL seedM).infinitePsi ω / (4 ^ 5 * (n : ℝ) ^ 4)) ≤
          (seedQ : ℝ) / (4000 * (n : ℝ) ^ 5) := by
  rw [seedEndpointPhi_eq n hn ω]
  apply (omegaPhiData (seedPairEmbedding n hn) (finRotate n)).error_bound_of_finite_bounds ω
    ((CoefficientData.one seedL seedM).seed_tendsto_finitePsi ω)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmpos : 0 < m := by omega
  have h := herror ω m hmpos n hn
  change 0 ≤ omegaFinitePhi (seedPairEmbedding n hn) (finRotate n) ω m - _ ∧
    omegaFinitePhi (seedPairEmbedding n hn) (finRotate n) ω m - _ ≤ _
  rw [seedFinitePhi_eq_lagrangian hlocal ω m hmpos n hn]
  constructor <;> linarith only [h.1, h.2]

include hlocal herror in
theorem seedEndpointPhi_abs_error (ω : ℕ → Digit) :
    ∀ᶠ n : ℕ in atTop,
      |seedEndpointPhi n ω -
        (1 + ((CoefficientData.one seedL seedM).infinitePsi ω / 4 ^ 5) / (n : ℝ) ^ 4)| ≤
          ((seedQ : ℝ) / 4000) / (n : ℝ) ^ 5 := by
  filter_upwards [eventually_ge_atTop (2 * seedQ)] with n hn
  have h := seedEndpointPhi_error_bounds hlocal herror ω n hn
  have habs : |seedEndpointPhi n ω -
        (1 + (CoefficientData.one seedL seedM).infinitePsi ω / (4 ^ 5 * (n : ℝ) ^ 4))| ≤
          (seedQ : ℝ) / (4000 * (n : ℝ) ^ 5) := by
    simpa only [abs_of_nonneg h.1] using h.2
  simpa only [div_div] using habs

include hlocal in
/-- Every symbolic interval at a fixed sufficiently large `n` belongs to
the closure of actual finite templates with the same bounds `(15,3)`. -/
theorem seedEndpointPhi_interval_subset (n : ℕ) (hn : 2 * seedQ ≤ n) :
    Icc (alpha 10 * seedEndpointPhi n (fun _ => (0 : Digit)))
      (alpha 10 * seedEndpointPhi n (fun _ => (9 : Digit))) ⊆ bcClosure 10 15 3 := by
  rw [seedEndpointPhi_eq n hn, seedEndpointPhi_eq n hn]
  apply (omegaPhiData (seedPairEmbedding n hn) (finRotate n)).scaled_interval_subset_closure_of_eventually_finitePhi_mem
    (alpha_pos (by norm_num))
  intro ω
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmpos : 0 < m := by omega
  have hα : alpha 10 ≠ 0 := (alpha_pos (by norm_num : 0 < 10)).ne'
  have hgraph := lagrangian_mem_bcValues (seedTenGraph_hasBoundedCollision ω m hmpos n hn)
  change alpha 10 * omegaFinitePhi (seedPairEmbedding n hn) (finRotate n) ω m ∈ _
  rw [seedFinitePhi_eq_lagrangian hlocal ω m hmpos n hn]
  simpa only [mul_div_cancel₀ _ hα] using hgraph

/-- The endpoint itself is an actual finite value with the required common
collision bounds. -/
theorem alpha_ten_mem_bcClosure : alpha 10 ∈ bcClosure 10 15 3 := by
  have h : HasBoundedCollision (singleEdge 10) 10 0 :=
    ⟨CollisionData.ofInjectiveLabels (singleEdge 10) id Function.injective_id⟩
  have hval := lagrangian_mem_bcValues (h.mono (by norm_num : 10 ≤ 15) (by norm_num : 0 ≤ 3))
  have hcl : (singleEdge 10).lagrangian ∈ bcClosure 10 15 3 := subset_closure hval
  simpa only [lagrangian_singleEdge (by norm_num : 0 < 10)] using hcl

include hlocal herror in
/-- Li--Liu--Mubayi's endpoint seed, reduced to the two explicit estimates
for the actual finite construction. There is no assumed interval image or
maximum identity in this theorem. -/
theorem endpointSeed_of_actual_estimates : EndpointSeed := by
  let S : Set ℝ := {x | alpha 10 * x ∈ bcClosure 10 15 3}
  let a : ℝ := (CoefficientData.one seedL seedM).infinitePsi (fun _ => (0 : Digit)) / 4 ^ 5
  let b : ℝ := (CoefficientData.one seedL seedM).infinitePsi (fun _ => (9 : Digit)) / 4 ^ 5
  have hα : 0 < alpha 10 := alpha_pos (by norm_num)
  have ha : 0 < a := div_pos
    ((CoefficientData.one seedL seedM).seed_infinitePsi_pos _) (by norm_num)
  have hab : a < b := (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4 ^ 5)).mpr
    (CoefficientData.one seedL seedM).seed_infinitePsi_constant_gap
  have hone : 1 ∈ S := by simpa only [S, mem_ofPred_eq, mul_one] using alpha_ten_mem_bcClosure
  have hinterval : ∀ᶠ n : ℕ in atTop,
      Icc (seedEndpointPhi n (fun _ => (0 : Digit)))
        (seedEndpointPhi n (fun _ => (9 : Digit))) ⊆ S := by
    filter_upwards [eventually_ge_atTop (2 * seedQ)] with n hn
    intro x hx
    exact seedEndpointPhi_interval_subset hlocal n hn
      ⟨mul_le_mul_of_nonneg_left hx.1 hα.le, mul_le_mul_of_nonneg_left hx.2 hα.le⟩
  obtain ⟨ε, hε, hI⟩ := endpoint_interval_of_error_bounds ha hab
    (seedEndpointPhi_abs_error hlocal herror (fun _ => (0 : Digit)))
    (seedEndpointPhi_abs_error hlocal herror (fun _ => (9 : Digit))) hone hinterval
  refine ⟨ε, hε, ?_⟩
  intro x hx
  have hx' : x / alpha 10 ∈ Icc (1 : ℝ) (1 + ε) := by
    constructor
    · exact (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hx.1)
    · exact (div_le_iff₀ hα).mpr hx.2
  have h := hI hx'
  change alpha 10 * (x / alpha 10) ∈ bcClosure 10 15 3 at h
  simpa only [mul_div_cancel₀ _ hα.ne'] using h

end ActualEstimates

end SingleTuran.Endpoint
