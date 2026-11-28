/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.TwoPartTargets
public import SingleTuran.TraceTransport

/-! # The finite trace lemma for two-part targets

This is Lemma 5.2 of the manuscript.  Its only quantitative assumption is
the displayed collision bound.  All finite trace maps and cancellation
steps are constructed from the actual product and target edges.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} (J : Finset ℕ) (W : J → Type*)
  [∀ d, Fintype (W d)] [∀ d, DecidableEq (W d)]
  (T : ∀ d : J, RGraph d.val (W d))
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem factor_counts_of_target_hom (H : ∀ i, RGraph r (V i))
    (hedge : ∀ i, (H i).edges.Nonempty) {n : ℕ}
    (φ : Hom (pi H) (twoPartTarget J W r T n)) (h : ι) (U : Finset (V h))
    (hpart : ∀ x, φ x ∈ targetLeft J W n ↔ x h ∈ U) :
    ∀ e ∈ (H h).edges, (e ∩ U).card ∈ J := by
  intro e he
  obtain ⟨F, hF, hproj⟩ := exists_pi_edge_projection H hedge h he
  have hpart' : ∀ x, φ x ∈ targetLeft J W n ↔ x ∈ coordinatePart h U := by
    intro x
    simpa only [mem_coordinatePart] using hpart x
  have hφ := card_image_inter_of_part_iff φ (coordinatePart h U)
    (targetLeft J W n) hpart' hF
  have hp := card_image_inter_of_part_iff (piProjection H h) (coordinatePart h U) U
    (by intro x; exact (mem_coordinatePart h U x).symm) hF
  have heq : (F.image φ ∩ targetLeft J W n).card = (e ∩ U).card := by
    rw [hφ, ← hp]
    change ((F.image (fun x => x h)) ∩ U).card = (e ∩ U).card
    rw [hproj]
  rw [← heq]
  exact twoPartTarget_counts J W r T n _ (φ.map_mem hF)

/-- A fixed diagonal `K_r` in the other coordinates transports each trace
to its corresponding template.  The construction also covers one factor. -/
noncomputable def targetDiagonalTraceHom (default : ∀ d : J, W d)
    (H : ∀ i, RGraph r (V i)) (hedge : ∀ i, (H i).edges.Nonempty) {n : ℕ}
    (φ : Hom (pi H) (twoPartTarget J W r T n)) (h : ι) (U : Finset (V h))
    (hpart : ∀ x, φ x ∈ targetLeft J W n ↔ x h ∈ U) (d : J) :
    Hom ((RGraph.complete : RGraph d.val (Fin r)).prod (partTrace (H h) U d.val))
      (T d) :=
  (targetTraceHom J W r T default n d).comp
    ((partTraceHom φ (coordinatePart h U) (targetLeft J W n)
      (by intro x; simpa only [mem_coordinatePart] using hpart x) d.val).comp
      (diagonalTraceHom H hedge h U d.val))

theorem factor_trace_lagrangian_le_template (default : ∀ d : J, W d)
    (H : ∀ i, RGraph r (V i)) (hedge : ∀ i, (H i).edges.Nonempty) {n : ℕ}
    (φ : Hom (pi H) (twoPartTarget J W r T n)) (h : ι) (U : Finset (V h))
    (hpart : ∀ x, φ x ∈ targetLeft J W n ↔ x h ∈ U) (d : J)
    {L D : ℕ} (hT : HasBoundedCollision (T d) L D)
    (hr : collisionBound d.val L D ≤ r) :
    (partTrace (H h) U d.val).lagrangian ≤ (T d).lagrangian := by
  exact lagrangian_le_of_complete_prod_hom _ _ hT hr
    (targetDiagonalTraceHom J W T default H hedge φ h U hpart d)

/-- Lemma 5.2: if the target part indicator is determined by factor `h`,
the Lagrangian of that actual factor is bounded by the target profile. -/
theorem target_trace_bound (default : ∀ d : J, W d)
    (H : ∀ i, RGraph r (V i)) (hedge : ∀ i, (H i).edges.Nonempty) {n : ℕ}
    (φ : Hom (pi H) (twoPartTarget J W r T n)) (h : ι) (U : Finset (V h))
    (hpart : ∀ x, φ x ∈ targetLeft J W n ↔ x h ∈ U)
    (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r)
    (L D : J → ℕ) (hT : ∀ d, HasBoundedCollision (T d) (L d) (D d))
    (hr : ∀ d, collisionBound d.val (L d) (D d) ≤ r) :
    (H h).lagrangian ≤ profileMaximum r J (templateCoefficient J W T) := by
  apply lagrangian_le_profileMaximum_of_trace (H h) U J (templateCoefficient J W T)
    (factor_counts_of_target_hom J W T H hedge φ h U hpart) hJ
  intro d hd
  have hbound := factor_trace_lagrangian_le_template J W T default H hedge φ h U hpart
    ⟨d, hd⟩ (hT ⟨d, hd⟩) (hr ⟨d, hd⟩)
  simpa only [templateCoefficient, dif_pos hd] using hbound

end SingleTuran
