/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointPhi
public import SingleTuran.EndpointIntervalAssembly

/-! # Passing finite-template estimates to the symbolic maximum

The explicit finite-prefix errors pass to the proved limits by closedness
of a real interval. Scaling the actual finite-prefix approximations gives
the corresponding interval in the closure of any supplied finite-value set.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

namespace PhiData

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
  (D : PhiData K)

theorem scaled_phi_mem_closure_of_eventually_finitePhi_mem {S : Set ℝ} (scale : ℝ)
    (ω : ℕ → Digit) (hS : ∀ᶠ n : ℕ in atTop, scale * D.finitePhi ω n ∈ S) :
    scale * D.phi ω ∈ closure S :=
  isClosed_closure.mem_of_tendsto ((D.tendsto_finitePhi ω).const_mul scale)
    (hS.mono (fun _ hn => subset_closure hn))

/-- The graph representation may start at positive prefix length. Eventual
membership is sufficient and makes no demand on the zero-length prefix. -/
theorem scaled_interval_subset_closure_of_eventually_finitePhi_mem {S : Set ℝ} {scale : ℝ}
    (hscale : 0 < scale)
    (hS : ∀ ω, ∀ᶠ n : ℕ in atTop, scale * D.finitePhi ω n ∈ S) :
    Icc (scale * D.phi (fun _ => (0 : Digit)))
      (scale * D.phi (fun _ => (9 : Digit))) ⊆ closure S := by
  intro x hx
  have hx' : x / scale ∈
      Icc (D.phi (fun _ => (0 : Digit))) (D.phi (fun _ => (9 : Digit))) := by
    constructor
    · exact (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hx.1)
    · exact (div_le_iff₀ hscale).mpr (by simpa only [mul_comm] using hx.2)
  rw [← D.range_phi_eq_interval] at hx'
  obtain ⟨ω, hω⟩ := hx'
  have h := D.scaled_phi_mem_closure_of_eventually_finitePhi_mem scale ω (hS ω)
  have heq : scale * D.phi ω = x := by
    rw [hω]
    field_simp
  simpa only [heq] using h

theorem error_bound_of_finite_bounds (ω : ℕ → Digit) {a : ℕ → ℝ} {b den err : ℝ}
    (ha : Tendsto a atTop (𝓝 b))
    (hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ D.finitePhi ω n - (1 + a n / den) ∧
        D.finitePhi ω n - (1 + a n / den) ≤ err) :
    0 ≤ D.phi ω - (1 + b / den) ∧ D.phi ω - (1 + b / den) ≤ err := by
  have hlim := (D.tendsto_finitePhi ω).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).add (ha.div_const den))
  exact isClosed_Icc.mem_of_tendsto hlim hbound

theorem abs_error_bound_of_finite_bounds (ω : ℕ → Digit) {a : ℕ → ℝ} {b den err : ℝ}
    (ha : Tendsto a atTop (𝓝 b))
    (hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ D.finitePhi ω n - (1 + a n / den) ∧
        D.finitePhi ω n - (1 + a n / den) ≤ err) :
    |D.phi ω - (1 + b / den)| ≤ err := by
  have h := D.error_bound_of_finite_bounds ω ha hbound
  simpa only [abs_of_nonneg h.1] using h.2

theorem scaled_phi_mem_closure_of_finitePhi_mem {S : Set ℝ} (scale : ℝ)
    (ω : ℕ → Digit) (hS : ∀ n, scale * D.finitePhi ω n ∈ S) :
    scale * D.phi ω ∈ closure S :=
  isClosed_closure.mem_of_tendsto ((D.tendsto_finitePhi ω).const_mul scale)
    (Eventually.of_forall (fun n => subset_closure (hS n)))

theorem scaled_interval_subset_closure_of_finitePhi_mem {S : Set ℝ} {scale : ℝ}
    (hscale : 0 < scale) (hS : ∀ ω n, scale * D.finitePhi ω n ∈ S) :
    Icc (scale * D.phi (fun _ => (0 : Digit)))
      (scale * D.phi (fun _ => (9 : Digit))) ⊆ closure S := by
  intro x hx
  have hx' : x / scale ∈
      Icc (D.phi (fun _ => (0 : Digit))) (D.phi (fun _ => (9 : Digit))) := by
    constructor
    · exact (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hx.1)
    · exact (div_le_iff₀ hscale).mpr (by simpa only [mul_comm] using hx.2)
  rw [← D.range_phi_eq_interval] at hx'
  obtain ⟨ω, hω⟩ := hx'
  have h := D.scaled_phi_mem_closure_of_finitePhi_mem scale ω (hS ω)
  have heq : scale * D.phi ω = x := by
    rw [hω]
    field_simp
  simpa only [heq] using h

end PhiData

end SingleTuran.Endpoint
