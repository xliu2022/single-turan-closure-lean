/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.FamilyDensity

/-! # Realizing intervals by ordinary forbidden families

For a real threshold `z`, forbid exactly those finite graphs whose normalized
Lagrangian is greater than `z`.  Its ordinary density is at most `z`, and
at least every Lagrangian at most `z`.  Thus a sequence approaching `z` from
below realizes `z` as a family density.

The later interval construction for the closed single-forbidden spectrum
supplies those approximants via the proved density--Lagrangian identity.
This gives the family-spectrum part of the main theorem without assuming
a general theorem that the family spectrum is closed.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph Set Filter
open scoped Topology

/-- The actual forbidden family consisting of graphs with Lagrangian above `z`. -/
def thresholdFamily (r : ℕ) (z : ℝ) : Family r :=
  {F | z < F.graph.lagrangian}

/-- Every finite graph free of the threshold family has Lagrangian at most `z`. -/
theorem lagrangian_le_of_free_threshold {r n : ℕ} {z : ℝ} (hz : 0 ≤ z)
    {H : RGraph r (Fin n)} (hH : Family.Free (thresholdFamily r z) H) :
    H.lagrangian ≤ z := by
  by_contra h
  have hgt : z < H.lagrangian := lt_of_not_ge h
  have hedge := H.edges_nonempty_of_lagrangian_pos (lt_of_le_of_lt hz hgt)
  let F : FiniteForbidden r := ⟨n, H, hedge⟩
  have hF : F ∈ thresholdFamily r z := hgt
  have hfree := hH F hF
  exact hfree ⟨{ toHom := Hom.id H, injective := Function.injective_id }⟩

/-- The upper bound uses ordinary family extremal graphs and their limit. -/
theorem thresholdFamily_density_le {r : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    Family.turanDensity (thresholdFamily r z) ≤ z := by
  apply le_of_tendsto (Family.tendsto_factorial_extremalNumber_div_pow (thresholdFamily r z))
  filter_upwards [eventually_ge_atTop 1] with n hn
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨H, hH, hcard⟩ := Family.exists_extremal (thresholdFamily r z) n
  have hl := lagrangian_le_of_free_threshold hz hH
  have hbound := H.normalized_edge_count_le_lagrangian.trans hl
  simpa only [Fintype.card_fin, hcard] using hbound

/-- Every Lagrangian below the threshold gives a genuine ordinary lower bound. -/
theorem lagrangian_le_thresholdFamily_density {r : ℕ} {z : ℝ} {V : Type*}
    [Fintype V] [DecidableEq V] {T : RGraph r V} (hT : T.lagrangian ≤ z) :
    T.lagrangian ≤ Family.turanDensity (thresholdFamily r z) := by
  apply Family.lagrangian_le_turanDensity_of_noHom
  intro F hF
  rintro ⟨f⟩
  exact not_le_of_gt hF (f.lagrangian_le.trans hT)

/-- Approximation of a real value by finite Lagrangians not exceeding it. -/
def LagrangianApproachableFromBelow (r : ℕ) (z : ℝ) : Prop :=
  ∀ a < z, ∃ n : ℕ, ∃ T : RGraph r (Fin n),
    a < T.lagrangian ∧ T.lagrangian ≤ z

theorem thresholdFamily_density_eq {r : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (happrox : LagrangianApproachableFromBelow r z) :
    Family.turanDensity (thresholdFamily r z) = z := by
  apply le_antisymm (thresholdFamily_density_le hz)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, T, hlow, hhigh⟩ := happrox (z - ε) (sub_lt_self z hε)
  have hT := lagrangian_le_thresholdFamily_density hhigh
  linarith

/-- A closed-single-spectrum interval supplies all required Lagrangian
approximants from below.  The lower endpoint uses the exact single-edge value. -/
theorem lagrangianApproachableFromBelow_of_interval {r : ℕ} (hr : 0 < r)
    (hinterval : Icc (alpha r) 1 ⊆ closedSingleTuranSpectrum r)
    {z : ℝ} (hz : z ∈ Icc (alpha r) 1) :
    LagrangianApproachableFromBelow r z := by
  intro a haz
  by_cases hza : z = alpha r
  · refine ⟨r, singleEdge r, ?_, ?_⟩
    · simpa only [lagrangian_singleEdge hr, hza] using haz
    · exact (lagrangian_singleEdge hr).le.trans hza.ge
  · have hazero : alpha r < z := lt_of_le_of_ne hz.1 (Ne.symm hza)
    obtain ⟨y, hylo, hyhi⟩ := exists_between (max_lt_iff.mpr ⟨hazero, haz⟩)
    have hya : alpha r ≤ y := (le_max_left (alpha r) a).trans hylo.le
    have hay : a < y := (le_max_right (alpha r) a).trans_lt hylo
    have hyspec := hinterval ⟨hya, hyhi.le.trans hz.2⟩
    obtain ⟨b, ⟨hab, hbz⟩, hbspec⟩ :=
      mem_closure_iff.mp hyspec (Ioo a z) isOpen_Ioo ⟨hay, hyhi⟩
    obtain ⟨m, F, hF, hFb⟩ := hbspec
    have haSup : a < homAvoidingLagrangianSup F := by
      rw [← turanDensity_eq_homAvoidingLagrangianSup hF, hFb]
      exact hab
    obtain ⟨c, ⟨n, T, hno, hTc⟩, hac⟩ :=
      exists_lt_of_lt_csSup (homAvoidingLagrangianValues_nonempty hF) haSup
    refine ⟨n, T, ?_, ?_⟩
    · simpa only [hTc] using hac
    · have hT := lagrangian_le_turanDensity_of_noHom hno
      rw [hFb] at hT
      exact hT.trans hbz.le

theorem familyTuranSpectrum_eq_gap_of_interval {r : ℕ} (hr : 0 < r)
    (hinterval : Icc (alpha r) 1 ⊆ closedSingleTuranSpectrum r) :
    familyTuranSpectrum r = ({0} : Set ℝ) ∪ Icc (alpha r) 1 := by
  apply Set.Subset.antisymm (familyTuranSpectrum_subset_gap hr)
  intro z hz
  rcases hz with hz | hz
  · have hz0 : z = 0 := hz
    subst z
    exact singleTuranSpectrum_subset_familyTuranSpectrum r (zero_mem_singleTuranSpectrum r)
  · refine ⟨thresholdFamily r z, ?_⟩
    exact thresholdFamily_density_eq ((alpha_pos hr).le.trans hz.1)
      (lagrangianApproachableFromBelow_of_interval hr hinterval hz)

theorem closedSingleTuranSpectrum_eq_gap_of_interval {r : ℕ} (hr : 0 < r)
    (hinterval : Icc (alpha r) 1 ⊆ closedSingleTuranSpectrum r) :
    closedSingleTuranSpectrum r = ({0} : Set ℝ) ∪ Icc (alpha r) 1 := by
  apply Set.Subset.antisymm (closedSingleTuranSpectrum_subset_gap hr)
  intro z hz
  rcases hz with hz | hz
  · have hz0 : z = 0 := hz
    subst z
    exact zero_mem_closedSingleTuranSpectrum r
  · exact hinterval hz

/-- Once the construction fills the interval for single graphs, the two
actual ordinary spectra are equal. -/
theorem closure_single_eq_family_of_interval {r : ℕ} (hr : 0 < r)
    (hinterval : Icc (alpha r) 1 ⊆ closedSingleTuranSpectrum r) :
    closedSingleTuranSpectrum r = familyTuranSpectrum r :=
  (closedSingleTuranSpectrum_eq_gap_of_interval hr hinterval).trans
    (familyTuranSpectrum_eq_gap_of_interval hr hinterval).symm

/-- The approximation form of the main theorem follows for every arbitrary
family, including the empty family. -/
theorem family_density_approximated_by_single_of_interval {r : ℕ} (hr : 0 < r)
    (hinterval : Icc (alpha r) 1 ⊆ closedSingleTuranSpectrum r)
    (𝓕 : Family r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ F : RGraph r (Fin n), F.edges.Nonempty ∧
      |F.turanDensity - Family.turanDensity 𝓕| < ε := by
  have hmem : Family.turanDensity 𝓕 ∈ familyTuranSpectrum r := ⟨𝓕, rfl⟩
  rw [← closure_single_eq_family_of_interval hr hinterval] at hmem
  obtain ⟨b, ⟨n, F, hF, hFb⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨n, F, hF, ?_⟩
  rw [hFb]
  simpa only [Real.dist_eq, abs_sub_comm] using hdist

end SingleTuran
