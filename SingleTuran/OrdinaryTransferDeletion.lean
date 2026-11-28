/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CountProfiles
public import SingleTuran.ThetaAnalysis
public import SingleSpectrum.Lagrangian.Support

/-! # Vertex deletion and minimal optimal supports for ordinary transfer

The two possible edge counts outside one vertex give the actual polynomial
bound defining `theta r b 1`.  The support statement packages the existing
weight-merging proof, retaining strictly positive optimal weights on the
restricted vertex type.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem vertex_deletion_edge_counts (H : RGraph r V) (v : V)
    {e : Finset V} (he : e ∈ H.edges) :
    (e ∩ (Finset.univ.erase v)).card ∈ ({r, r - 1} : Finset ℕ) := by
  have hinter : e ∩ (Finset.univ.erase v) = e.erase v := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  rw [hinter]
  by_cases hv : v ∈ e
  · simp [Finset.card_erase_of_mem hv, H.uniform e he]
  · simp [Finset.erase_eq_of_notMem hv, H.uniform e he]

theorem deletion_profile_eq_thetaObjective (hr : 2 ≤ r) (b p : ℝ) :
    profilePolynomial r {r, r - 1} (fun d => if d = r then b else 1) p =
      thetaObjective r b 1 p := by
  have hne : r ≠ r - 1 := by omega
  have hsub : r - (r - 1) = 1 := by omega
  have hchoose : r.choose (r - 1) = r := by
    rw [Nat.choose_symm (show 1 ≤ r by omega), Nat.choose_one_right]
  simp [profilePolynomial, binomialWeight, hne, hne.symm, hsub, hchoose,
    thetaObjective]
  ring

/-- If deleting a vertex leaves Lagrangian at most `b`, the original graph
is bounded by the one-vertex transfer objective. -/
theorem lagrangian_le_theta_of_vertex_deletion (H : RGraph r V) (v : V)
    (hr : 2 ≤ r) {b : ℝ}
    (hdelete : (H.induce (Finset.univ.erase v)).lagrangian ≤ b) :
    H.lagrangian ≤ theta r b 1 := by
  have hbound := lagrangian_le_profileMaximum_of_trace H (Finset.univ.erase v)
    {r, r - 1} (fun d => if d = r then b else 1)
    (fun _ he => vertex_deletion_edge_counts H v he)
    (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> omega)
    (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · simpa using hdelete
      · have hne : r - 1 ≠ r := by omega
        simpa [hne] using (partTrace H (Finset.univ.erase v) (r - 1)).lagrangian_le_one)
  refine hbound.trans (profileMaximum_le ?_)
  intro p hp
  rw [deletion_profile_eq_thetaObjective hr]
  exact thetaObjective_le_theta r b 1 hp

theorem theta_one_eq_upsilon (hr : 2 ≤ r) {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
    theta r b 1 = upsilon r b := by
  simpa using theta_eq_mul_upsilon hr (by norm_num : (0 : ℝ) < 1) hb.1 hb.2

theorem lagrangian_le_upsilon_of_vertex_deletion (H : RGraph r V) (v : V)
    (hr : 2 ≤ r) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    (hdelete : (H.induce (Finset.univ.erase v)).lagrangian ≤ b) :
    H.lagrangian ≤ upsilon r b := by
  rw [← theta_one_eq_upsilon hr hb]
  exact lagrangian_le_theta_of_vertex_deletion H v hr hdelete

/-- The deletion bound on the actual subtype of retained vertices.  This
convention forces every homomorphism vertex, including isolated vertices,
to avoid the deleted vertex. -/
theorem lagrangian_le_upsilon_of_restrict_vertex_deletion (H : RGraph r V) (v : V)
    (hr : 2 ≤ r) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    (hretained : (Finset.univ.erase v).Nonempty)
    (hdelete : (H.restrict (Finset.univ.erase v)).lagrangian ≤ b) :
    H.lagrangian ≤ upsilon r b := by
  apply lagrangian_le_upsilon_of_vertex_deletion H v hr hb
  rwa [← H.lagrangian_restrict_eq_induce _ hretained]

theorem vertex_deletion_lagrangian_gt (H : RGraph r V) (v : V)
    (hr : 2 ≤ r) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    (hretained : (Finset.univ.erase v).Nonempty)
    (hlarge : upsilon r b < H.lagrangian) :
    b < (H.restrict (Finset.univ.erase v)).lagrangian := by
  by_contra h
  exact (not_le_of_gt hlarge)
    (lagrangian_le_upsilon_of_restrict_vertex_deletion H v hr hb hretained
      (le_of_not_gt h))

theorem vertex_deletion_nonempty_of_positive_lagrangian (H : RGraph r V) (v : V)
    (hr : 2 ≤ r) (hpositive : 0 < H.lagrangian) :
    (Finset.univ.erase v).Nonempty := by
  obtain ⟨e, he⟩ := H.edges_nonempty_of_lagrangian_pos hpositive
  have hcard : r ≤ Fintype.card V := by
    simpa only [H.uniform e he] using Finset.card_le_univ e
  apply Finset.card_pos.mp
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  omega

/-- The strict upper-threshold hypothesis itself guarantees that deletion
has a nonempty vertex type. -/
theorem vertex_deletion_lagrangian_gt_of_large (H : RGraph r V) (v : V)
    (hr : 2 ≤ r) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    (hlarge : upsilon r b < H.lagrangian) :
    b < (H.restrict (Finset.univ.erase v)).lagrangian := by
  have hpositive : 0 < H.lagrangian :=
    lt_of_le_of_lt (upsilon_mapsTo_unitInterval hr hb).1 hlarge
  exact vertex_deletion_lagrangian_gt H v hr hb
    (vertex_deletion_nonempty_of_positive_lagrangian H v hr hpositive) hlarge

/-- A nonempty finite graph has an actual two-covered restriction with the
same Lagrangian, attained by a strictly positive probability weighting. -/
theorem exists_positive_optimal_twoCovered_restriction [Nonempty V] (H : RGraph r V) :
    ∃ S : Finset V, S.Nonempty ∧
      (H.restrict S).lagrangian = H.lagrangian ∧
      (H.restrict S).TwoCovered ∧
      ∃ y : S → ℝ, (H.restrict S).IsOptimal y ∧ ∀ v, 0 < y v := by
  classical
  obtain ⟨x, hx⟩ := H.exists_minimal_optimal
  let S := weightSupport x
  have hS : S.Nonempty := weightSupport_nonempty hx.1.1
  let f := H.induceToRestrict S hS
  let y : S → ℝ := pushWeight f x
  have hy : y ∈ probabilitySimplex S := pushWeight_mem_simplex f hx.1.1
  have hopt : (H.restrict S).IsOptimal y := by
    refine ⟨hy, le_antisymm ((H.restrict S).polynomial_le_lagrangian hy) ?_⟩
    have hpush := f.polynomial_le_pushWeight_of_minimal_optimal hx.induce_weightSupport
    change (H.induce S).polynomial x ≤ (H.restrict S).polynomial y at hpush
    rw [H.polynomial_induce_weightSupport hx.1.1.1, hx.1.2] at hpush
    calc
      (H.restrict S).lagrangian = H.lagrangian := hx.restrict_lagrangian
      _ ≤ (H.restrict S).polynomial y := hpush
  refine ⟨S, hS, hx.restrict_lagrangian, hx.restrict_twoCovered, y, hopt, ?_⟩
  intro v
  have hfv : f v.val = v := by
    change (if h : v.val ∈ S then (⟨v.val, h⟩ : S) else
      ⟨hS.choose, hS.choose_spec⟩) = v
    simp only [dite_eq_left v.property]
  have hcoord := pushWeight_apply_of_injOn_support hx.1.1.1
    (f.injOn_minimal_optimal hx.induce_weightSupport) v.property
  rw [hfv] at hcoord
  change 0 < pushWeight f x v
  rw [hcoord]
  exact mem_weightSupport.mp v.property

end SingleTuran
