/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionClasses
public import SingleTuran.FamilyDensityRealization
public import SingleTuran.BCPropagation

/-! # The family-spectrum conclusion from the proved template intervals

Arbitrary forbidden families can be realized directly from finite
Lagrangians approaching a threshold from below. Thus this part of the
main conclusion does not need the single-forbidden transfer theorem.
-/

@[expose] public section

namespace SingleTuran

open Set SingleSpectrum SingleSpectrum.RGraph

theorem lagrangianApproachableFromBelow_of_bc_intervals {r : ℕ} (hr : 0 < r)
    (hinterval : ∀ b : ℝ, b < 1 → HasBCInterval r (alpha r) b)
    {z : ℝ} (hz : z ∈ Icc (alpha r) 1) : LagrangianApproachableFromBelow r z := by
  intro a haz
  by_cases hza : z=alpha r
  · refine ⟨r,singleEdge r,?_,?_⟩
    · simpa only [lagrangian_singleEdge hr,hza] using haz
    · exact (lagrangian_singleEdge hr).le.trans hza.ge
  · have halpha : alpha r < z := lt_of_le_of_ne hz.1 (Ne.symm hza)
    obtain ⟨y,hylo,hyhi⟩ := exists_between (max_lt_iff.mpr ⟨halpha,haz⟩)
    have hya : alpha r ≤ y := (le_max_left (alpha r) a).trans hylo.le
    have hay : a < y := (le_max_right (alpha r) a).trans_lt hylo
    obtain ⟨L,D,hI⟩ := hinterval y (hyhi.trans_le hz.2)
    have hy : y ∈ lagrangianClosure r :=
      bcClosure_subset_lagrangianClosure r L D (hI ⟨hya,le_rfl⟩)
    obtain ⟨b,⟨hab,hbz⟩,hb⟩ := mem_closure_iff.mp hy (Ioo a z) isOpen_Ioo ⟨hay,hyhi⟩
    obtain ⟨n,T,hT⟩ := hb
    refine ⟨n+1,T,?_,?_⟩
    · simpa only [hT] using hab
    · simpa only [hT] using hbz.le

theorem familyTuranSpectrum_eq_gap_of_bc_intervals {r : ℕ} (hr : 0 < r)
    (hinterval : ∀ b : ℝ, b < 1 → HasBCInterval r (alpha r) b) :
    familyTuranSpectrum r=({0}:Set ℝ) ∪ Icc (alpha r) 1 := by
  apply Set.Subset.antisymm (familyTuranSpectrum_subset_gap hr)
  intro z hz
  rcases hz with hz | hz
  · have hz0 : z=0 := hz
    subst z
    exact singleTuranSpectrum_subset_familyTuranSpectrum r (zero_mem_singleTuranSpectrum r)
  · refine ⟨thresholdFamily r z,?_⟩
    exact thresholdFamily_density_eq ((alpha_pos hr).le.trans hz.1)
      (lagrangianApproachableFromBelow_of_bc_intervals hr hinterval hz)

end SingleTuran
