/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.InitialParts
public import SingleTuran.InitialJoinBound
public import SingleTuran.InitialAnchorTarget
public import SingleTuran.DominantExclusion

/-! # Product exclusion for the anchored initial-interval targets -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem initial_anchor_trace_bound
    (T : RGraph d W) (default : W) (t j n : ℕ)
    {L D : ℕ} (hT : HasBoundedCollision T L D)
    (hr : collisionBound d L D ≤ d + t + j)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph (d + t + j) (V i)) (hedge : ∀ i, (H i).edges.Nonempty)
    (φ : Hom (pi H) (initialAnchorTarget T t j n)) (h : ι) (U : Finset (V h))
    (hpart : ∀ x, φ x ∈ initialPartSet W n j (Sum.inl false) ↔ x h ∈ U) :
    (partTrace (H h) U d).lagrangian ≤ T.lagrangian := by
  let f := (initialTargetTraceHom T default t j n).comp
    ((partTraceHom φ (coordinatePart h U) (initialPartSet W n j (Sum.inl false))
      (by intro x; simpa only [mem_coordinatePart] using hpart x) d).comp
      (diagonalTraceHom H hedge h U d))
  exact lagrangian_le_of_complete_prod_hom _ T hT hr f

/-- The anchored target cannot receive a product of factors all above
its limiting Lagrangian. The collision threshold is the original one
for `T`, independent of the number of anchors. -/
theorem initial_anchor_target_excludes_hom
    (T : RGraph d W) (default : W) (t j n : ℕ)
    (hd : 3 ≤ d) (ht : 0 < t)
    {L D : ℕ} (hT : HasBoundedCollision T L D)
    (hr : collisionBound d L D ≤ d + t + j)
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph (d + t + j) (V i))
    (hhigh : ∀ i, initialAnchorFactor d t j * T.lagrangian < (H i).lagrangian) :
    ¬ Nonempty (Hom (pi H) (initialAnchorTarget T t j n)) := by
  classical
  rintro ⟨φ⟩
  have hfactor : 0 < initialAnchorFactor d t j := initialAnchorFactor_pos d t j (by omega) ht
  have hz : 0 ≤ initialAnchorFactor d t j * T.lagrangian :=
    mul_nonneg hfactor.le T.lagrangian_nonneg
  have hs (i : ι) := exists_paircovered_restriction_of_positive_lagrangian
    (H i) (hz.trans_lt (hhigh i))
  choose S hSnonempty hSlambda hScovered hSedge using hs
  let K := fun i => (H i).restrict (S i)
  let φ₀ : Hom (pi K) (initialAnchorTarget T t j n) := φ.comp (restrictPiInclusion H S)
  let f : InitialPart j → (∀ i, S i) → ℕ :=
    fun p x => if φ₀ x ∈ initialPartSet W n j p then 1 else 0
  have hbinary (p : InitialPart j) (x : ∀ i, S i) : f p x ≤ 1 := by
    dsimp [f]
    split_ifs <;> omega
  have hcount (p : InitialPart j) :
      0 < initialPartCount d t p ∧ initialPartCount d t p < d + t + j := by
    cases p with
    | inl b => cases b <;> dsimp [initialPartCount] <;> omega
    | inr k => dsimp [initialPartCount]; omega
  have hsums (p : InitialPart j) (e : Finset (∀ i, S i)) (he : e ∈ (pi K).edges) :
      (∑ x ∈ e, f p x) = initialPartCount d t p := by
    change (∑ x ∈ e, if φ₀ x ∈ initialPartSet W n j p then (1 : ℕ) else 0) = _
    rw [pullback_indicator_sum φ₀ _ e he]
    exact initialAnchorTarget_part_count T t j n p _ (φ₀.map_edge e he)
  have hdisjoint (p q : InitialPart j) (hpq : p ≠ q) (x : ∀ i, S i) :
      ¬ (f p x = 1 ∧ f q x = 1) := by
    rintro ⟨hp, hq⟩
    have hp' : φ₀ x ∈ initialPartSet W n j p := by simpa [f] using hp
    have hq' : φ₀ x ∈ initialPartSet W n j q := by simpa [f] using hq
    exact Finset.disjoint_left.mp (initialPartSet_disjoint n j hpq) hp' hq'
  obtain ⟨h, hg⟩ := fixed_internal_parts_common_coordinate K (by omega)
    hScovered hSedge f hbinary (initialPartCount d t) hcount hsums hdisjoint
  choose label hlabel using hg
  let U : InitialPart j → Finset (S h) := fun p =>
    Finset.univ.filter (fun v => label p v = 1)
  have hpart (p : InitialPart j) (x : ∀ i, S i) :
      φ₀ x ∈ initialPartSet W n j p ↔ x h ∈ U p := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hlabel p x]
    simp [f]
  have hUcounts (p : InitialPart j) : ∀ e ∈ (K h).edges,
      (e ∩ U p).card = initialPartCount d t p :=
    factor_part_count_of_target_hom (initialAnchorTarget T t j n) (initialPartSet W n j p)
      (initialPartCount d t p) (initialAnchorTarget_part_count T t j n p)
      K hSedge φ₀ h (U p) (hpart p)
  let base : ∀ i, S i := fun i => ⟨(hSnonempty i).choose, (hSnonempty i).choose_spec⟩
  have hUdisjoint (p q : InitialPart j) (hpq : p ≠ q) : Disjoint (U p) (U q) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    let x := Function.update base h v
    have hp : φ₀ x ∈ initialPartSet W n j p :=
      (hpart p x).mpr (by simpa [x] using hv)
    have hq : φ₀ x ∈ initialPartSet W n j q :=
      (hpart q x).mpr (by simpa [x] using hw)
    exact Finset.disjoint_left.mp (initialPartSet_disjoint n j hpq) hp hq
  have hroots (k : Fin j) : ∃ root : S h,
      root ∈ U (Sum.inr k) ∧ U (Sum.inr k) = {root} ∧
        ∀ e ∈ (K h).edges, root ∈ e := by
    let a : S h → ℕ := fun v => if v ∈ U (Sum.inr k) then 1 else 0
    have ha : ∀ v, a v ≤ 1 := by intro v; dsimp [a]; split_ifs <;> omega
    have he : ∀ e ∈ (K h).edges, (∑ v ∈ e, a v) = 1 := by
      intro e he
      have hh := pullback_indicator_sum (Hom.id (K h)) (U (Sum.inr k)) e he
      have hc := hUcounts (Sum.inr k) e he
      have hh' : (∑ v ∈ e, a v) = (e ∩ U (Sum.inr k)).card := by simpa [a] using hh
      exact hh'.trans hc
    obtain ⟨root, hroot, hother, huniversal⟩ :=
      exactly_one_label_is_universal (hScovered h) (hSedge h) a ha he
    have hrootU : root ∈ U (Sum.inr k) := by simpa [a] using hroot
    refine ⟨root, hrootU, ?_, huniversal⟩
    ext v
    constructor
    · intro hv
      apply Finset.mem_singleton.mpr
      by_contra hne
      have hh := hother v hne
      simp [a, hv] at hh
    · intro hv
      exact (Finset.mem_singleton.mp hv) ▸ hrootU
  choose root hrootU hrootSet hrootEdge using hroots
  have hrootinj : Function.Injective root := by
    intro k l hkl
    by_contra hne
    have hsep := hUdisjoint (Sum.inr k) (Sum.inr l) (fun hh => hne (Sum.inr.inj hh))
    exact Finset.disjoint_left.mp hsep (hrootU k) (by rw [hkl]; exact hrootU l)
  let R : Finset (S h) := Finset.univ.image root
  have hRcard : R.card = j := by
    dsimp [R]
    rw [Finset.card_image_of_injective _ hrootinj, Finset.card_univ, Fintype.card_fin]
  have hRsubset : ∀ e ∈ (K h).edges, R ⊆ e := by
    intro e he v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact hrootEdge k e he
  have hAR : Disjoint (U (Sum.inl false)) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.disjoint_left.mp (hUdisjoint (Sum.inl false) (Sum.inr k) (by simp)) hv (hrootU k)
  have hBR : Disjoint (U (Sum.inl true)) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.disjoint_left.mp (hUdisjoint (Sum.inl true) (Sum.inr k) (by simp)) hv (hrootU k)
  have hjoin := lagrangian_le_anchored_trace d t j (by omega) ht (K h)
    (U (Sum.inl false)) (U (Sum.inl true)) R
    (hUdisjoint _ _ (by simp)) hAR hBR
    (hUcounts (Sum.inl false)) (hUcounts (Sum.inl true)) hRcard hRsubset
  have htrace := initial_anchor_trace_bound T default t j n hT hr
    K hSedge φ₀ h (U (Sum.inl false)) (hpart (Sum.inl false))
  have hbound : (K h).lagrangian ≤ initialAnchorFactor d t j * T.lagrangian :=
    hjoin.trans (mul_le_mul_of_nonneg_left htrace hfactor.le)
  have hhighK : initialAnchorFactor d t j * T.lagrangian < (K h).lagrangian := by
    dsimp [K]
    rw [hSlambda]
    exact hhigh h
  exact (not_le_of_gt hhighK) hbound

end SingleTuran
