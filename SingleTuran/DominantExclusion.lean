/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantRestriction

/-! # The no-map conclusion of the short-even-profile argument

The trace property below is the independent conclusion of the target trace
lemma. The structural work needed to reduce a product map to that lemma is
proved here, including both restrictions to actual vertex subtypes.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

theorem pullback_indicator_sum {r : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] {H : RGraph r V} {T : RGraph r W}
    (φ : Hom H T) (A : Finset W) (e : Finset V) (he : e ∈ H.edges) :
    (∑ x ∈ e, if φ x ∈ A then (1 : ℕ) else 0) = (e.image φ ∩ A).card := by
  classical
  calc
    (∑ x ∈ e, if φ x ∈ A then (1 : ℕ) else 0) =
        ∑ y ∈ e.image φ, if y ∈ A then (1 : ℕ) else 0 :=
      (Finset.sum_image (f := fun y => if y ∈ A then (1 : ℕ) else 0)
        (φ.injOn_edge he)).symm
    _ = (e.image φ ∩ A).card := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
      simp

/-- A target has this property when its trace lemma bounds the factor
which determines membership in its distinguished part. -/
def PartTraceBound {r : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (T : RGraph r W) (A : Finset W) (z : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)), (∀ i, (H i).edges.Nonempty) →
    ∀ (φ : Hom (pi H) T) (h : ι) (U : Finset (V h)),
      (∀ x, φ x ∈ A ↔ x h ∈ U) → (H h).lagrangian ≤ z

theorem short_even_profile_excludes_hom
    {r : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (T : RGraph r W) (A : Finset W) (J : Finset ℕ)
    (hTcounts : ∀ e ∈ T.edges, (e ∩ A).card ∈ J)
    (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (z : ℝ) (hz : 0 ≤ z) (hthreshold : IsZeroTwoThreshold r z)
    (hκ₁ : kappa r (erosionOne J) ≤ z) (hκ₂ : kappa r (erosionTwo J) ≤ z)
    (htrace : PartTraceBound T A z)
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)) (hhigh : ∀ i, z < (H i).lagrangian) :
    ¬ Nonempty (Hom (pi H) T) := by
  classical
  rintro ⟨φ⟩
  have hsupport (i : ι) := exists_paircovered_restriction_of_positive_lagrangian
    (H i) (hz.trans_lt (hhigh i))
  choose S hSnonempty hSlambda hScovered hSedge using hsupport
  let K := fun i => (H i).restrict (S i)
  let φ₀ : Hom (pi K) T := φ.comp (restrictPiInclusion H S)
  let f : (∀ i, S i) → ℕ := fun x => if φ₀ x ∈ A then 1 else 0
  have hbinary (x : ∀ i, S i) : f x ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hcounts : ∀ e ∈ (pi K).edges, (∑ x ∈ e, f x) ∈ J := by
    intro e he
    change (∑ x ∈ e, if φ₀ x ∈ A then 1 else 0) ∈ J
    rw [pullback_indicator_sum φ₀ A e he]
    exact hTcounts _ (φ₀.map_edge e he)
  have hhighK (i : ι) : z < (K i).lagrangian := by
    dsimp [K]
    rw [hSlambda]
    exact hhigh i
  obtain ⟨B, hBlambda, hBedge, h, label, hdepend⟩ :=
    short_even_profile_restricts_to_coordinate K hScovered hSedge J lower M hlower
      hJbounds hJeven hshort hr f hbinary hcounts z hz hhighK hthreshold hκ₁ hκ₂
  let L := fun i => (K i).restrict (B i)
  let φ₁ : Hom (pi L) T := φ₀.comp (restrictPiInclusion K B)
  let U : Finset (B h) := Finset.univ.filter (fun v => label v = 1)
  have hpart : ∀ x : ∀ i, B i, φ₁ x ∈ A ↔ x h ∈ U := by
    intro x
    have hh := hdepend x
    change (if φ₁ x ∈ A then 1 else 0) = (label (x h)).val at hh
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rw [if_pos hx] at hh
      exact (ZMod.val_eq_one (by decide) _).mp hh.symm
    · intro hx
      by_contra hnot
      rw [if_neg hnot, hx] at hh
      have hv : (1 : ZMod 2).val = 1 := by decide
      rw [hv] at hh
      omega
  have hbound : (L h).lagrangian ≤ z := htrace ι (fun i => B i) L hBedge φ₁ h U hpart
  have hhighL : z < (L h).lagrangian := by
    dsimp [L]
    rw [hBlambda]
    exact hhighK h
  exact (not_le_of_gt hhighL) hbound

/-- The separated-count argument needs only the ordinary coordinate
rigidity theorem; the constant case is also coordinate-dependent. -/
theorem separated_profile_excludes_hom
    {r : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (T : RGraph r W) (A : Finset W) (J : Finset ℕ)
    (hTcounts : ∀ e ∈ T.edges, (e ∩ A).card ∈ J)
    (hr : 3 ≤ r) (hJ : SeparatedCounts (↑J))
    (z : ℝ) (hz : 0 ≤ z) (htrace : PartTraceBound T A z)
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)) (hhigh : ∀ i, z < (H i).lagrangian) :
    ¬ Nonempty (Hom (pi H) T) := by
  classical
  rintro ⟨φ⟩
  have hsupport (i : ι) := exists_paircovered_restriction_of_positive_lagrangian
    (H i) (hz.trans_lt (hhigh i))
  choose S hSnonempty hSlambda hScovered hSedge using hsupport
  let K := fun i => (H i).restrict (S i)
  let φ₀ : Hom (pi K) T := φ.comp (restrictPiInclusion H S)
  let f : (∀ i, S i) → ℕ := fun x => if φ₀ x ∈ A then 1 else 0
  have hbinary (x : ∀ i, S i) : f x ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hcounts : ∀ e ∈ (pi K).edges, (∑ x ∈ e, f x) ∈ J := by
    intro e he
    change (∑ x ∈ e, if φ₀ x ∈ A then 1 else 0) ∈ J
    rw [pullback_indicator_sum φ₀ A e he]
    exact hTcounts _ (φ₀.map_edge e he)
  have hcoordinate : ∃ h : ι, ∃ g : S h → ℕ, ∀ x, f x = g (x h) := by
    rcases separated_edge_sums_coordinate K hr hScovered hSedge f hbinary hJ hcounts with
      ⟨c, hc⟩ | hcoord
    · exact ⟨Classical.choice (inferInstance : Nonempty ι), fun _ => c, hc⟩
    · exact hcoord
  obtain ⟨h, label, hdepend⟩ := hcoordinate
  let U : Finset (S h) := Finset.univ.filter (fun v => label v = 1)
  have hpart : ∀ x : ∀ i, S i, φ₀ x ∈ A ↔ x h ∈ U := by
    intro x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hdepend x]
    simp [f]
  have hbound := htrace ι (fun i => S i) K hSedge φ₀ h U hpart
  have hhighK : z < (K h).lagrangian := by
    dsimp [K]
    rw [hSlambda]
    exact hhigh h
  exact (not_le_of_gt hhighK) hbound

end SingleTuran
