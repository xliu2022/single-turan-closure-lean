/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantApproximation
public import SingleTuran.CollisionClasses

/-! # Profile closure from actual bounded-collision classes

The fixed collision bounds are chosen before any approximating sequence.
The sequences and their finite vertex sets are extracted from actual
membership in `bcClosure`.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph Filter Set
open scoped BigOperators Topology

theorem kappa_pos_of_nonempty {r : ℕ} {J : Finset ℕ}
    (hJne : J.Nonempty) (hJ : ∀ d ∈ J, d ≤ r) : 0 < kappa r J := by
  apply profileMaximum_pos_of_coefficient (by intro d _; norm_num)
  obtain ⟨d, hd⟩ := hJne
  exact ⟨d, hd, hJ d hd, by norm_num⟩

theorem separated_profile_mem_of_bcClosure
    {r : ℕ} (J : Finset ℕ) (hJne : J.Nonempty)
    (hr : 3 ≤ r) (hJinternal : ∀ d ∈ J, 0 < d ∧ d < r)
    (hseparated : SeparatedCounts (↑J))
    (L D : J → ℕ) (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (c : ℕ → ℝ) (hc : ∀ d ∈ J, 0 < c d)
    (hclass : ∀ d : J, c d.val ∈ bcClosure d.val (L d) (D d)) :
    profileMaximum r J c ∈ closedSingleTuranSpectrum r := by
  classical
  choose size T hT hlim using fun d => exists_bc_sequence (hclass d)
  let W : ℕ → J → Type := fun n d => Fin (size d n + 1)
  let templates : ∀ n (d : J), RGraph d.val (W n d) := fun n d => T d n
  have hcoeff : ∀ d : J, Tendsto (fun n => (templates n d).lagrangian)
      atTop (𝓝 (c d.val)) := hlim
  have hedge := eventually_template_edges_of_positive_coefficients J W templates c hc hcoeff
  exact separated_profile_mem_of_template_approximation J W templates hJne hedge hr
    hJinternal hseparated L D (fun n d => hT d n) hcollision c hcoeff

theorem short_even_profile_mem_of_bcClosure
    {r : ℕ} (J : Finset ℕ) (hJne : J.Nonempty)
    (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (L D : J → ℕ) (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    (c : ℕ → ℝ) (hc : ∀ d ∈ J, 0 < c d)
    (hclass : ∀ d : J, c d.val ∈ bcClosure d.val (L d) (D d))
    (threshold : ℝ) (hthreshold : IsZeroTwoThreshold r threshold)
    (hthreshold_lt : threshold < profileMaximum r J c)
    (hκ₁ : kappa r (erosionOne J) < profileMaximum r J c)
    (hκ₂ : kappa r (erosionTwo J) < profileMaximum r J c) :
    profileMaximum r J c ∈ closedSingleTuranSpectrum r := by
  classical
  choose size T hT hlim using fun d => exists_bc_sequence (hclass d)
  let W : ℕ → J → Type := fun n d => Fin (size d n + 1)
  let templates : ∀ n (d : J), RGraph d.val (W n d) := fun n d => T d n
  have hcoeff : ∀ d : J, Tendsto (fun n => (templates n d).lagrangian)
      atTop (𝓝 (c d.val)) := hlim
  have hedge := eventually_template_edges_of_positive_coefficients J W templates c hc hcoeff
  exact short_even_profile_mem_of_template_approximation J W templates hJne hedge
    lower M hlower hJbounds hJeven hshort hr L D (fun n d => hT d n) hcollision
    c hcoeff threshold hthreshold hthreshold_lt hκ₁ hκ₂

/-- A common coefficient interval in the fixed collision classes gives
the corresponding full separated-profile interval. -/
theorem separated_interval_of_bcClosure
    {r : ℕ} (J : Finset ℕ) (hJne : J.Nonempty)
    (hr : 3 ≤ r) (hJinternal : ∀ d ∈ J, 0 < d ∧ d < r)
    (hseparated : SeparatedCounts (↑J))
    (L D : J → ℕ) (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    {a b : ℝ} (ha : 0 < a)
    (hclass : ∀ d : J, Set.Icc a b ⊆ bcClosure d.val (L d) (D d)) :
    Set.Icc (a * kappa r J) (b * kappa r J) ⊆ closedSingleTuranSpectrum r := by
  intro z hz
  have hk : 0 < kappa r J :=
    kappa_pos_of_nonempty hJne (fun d hd => (hJinternal d hd).2.le)
  let c := z / kappa r J
  have hca : a ≤ c := (le_div_iff₀ hk).mpr hz.1
  have hcb : c ≤ b := (div_le_iff₀ hk).mpr hz.2
  have hc : 0 < c := ha.trans_le hca
  have hmem := separated_profile_mem_of_bcClosure J hJne hr hJinternal hseparated
    L D hcollision (fun _ => c) (fun _ _ => hc) (fun d => hclass d ⟨hca, hcb⟩)
  have hvalue : profileMaximum r J (fun _ => c) = z := by
    rw [profileMaximum_constant r J hc.le]
    exact div_mul_cancel₀ z hk.ne'
  rwa [hvalue] at hmem

/-- An even-profile value inside the scaled coefficient interval belongs
to the closed spectrum whenever it has the strict exceptional margins. -/
theorem even_profile_value_of_bcClosure_interval
    {r : ℕ} (J : Finset ℕ) (hJne : J.Nonempty)
    (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (L D : J → ℕ) (hcollision : ∀ d, collisionBound d.val (L d) (D d) ≤ r)
    {a b : ℝ} (ha : 0 < a)
    (hclass : ∀ d : J, Set.Icc a b ⊆ bcClosure d.val (L d) (D d))
    (threshold : ℝ) (hthreshold : IsZeroTwoThreshold r threshold)
    (z : ℝ) (hz : z ∈ Set.Icc (a * kappa r J) (b * kappa r J))
    (hthreshold_lt : threshold < z)
    (hκ₁ : kappa r (erosionOne J) < z) (hκ₂ : kappa r (erosionTwo J) < z) :
    z ∈ closedSingleTuranSpectrum r := by
  have hJ : ∀ d ∈ J, d ≤ r := by
    intro d hd
    have hh := (hJbounds d hd).2
    omega
  have hk : 0 < kappa r J := kappa_pos_of_nonempty hJne hJ
  let c := z / kappa r J
  have hca : a ≤ c := (le_div_iff₀ hk).mpr hz.1
  have hcb : c ≤ b := (div_le_iff₀ hk).mpr hz.2
  have hc : 0 < c := ha.trans_le hca
  have hvalue : profileMaximum r J (fun _ => c) = z := by
    rw [profileMaximum_constant r J hc.le]
    exact div_mul_cancel₀ z hk.ne'
  have hmem := short_even_profile_mem_of_bcClosure J hJne lower M hlower hJbounds
    hJeven hshort hr L D hcollision (fun _ => c) (fun _ _ => hc)
    (fun d => hclass d ⟨hca, hcb⟩) threshold hthreshold
    (by rwa [hvalue]) (by rwa [hvalue]) (by rwa [hvalue])
  rwa [hvalue] at hmem

end SingleTuran
