/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.InitialAnchorExclusion
public import SingleTuran.Separation
public import SingleTuran.CollisionClasses

/-! # Anchored initial-profile values in the closed single spectrum -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph Filter Set
open scoped BigOperators Topology

variable {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]

def initialAnchorClass (T : RGraph d W) (t j : ℕ) : HypergraphClass (d + t + j) :=
  fun G => ∃ n : ℕ, Nonempty (Hom G (initialAnchorTarget T t j n))

theorem initialAnchorTarget_lagrangian_mem_class (T : RGraph d W) (t j n : ℕ) :
    (initialAnchorTarget T t j n).lagrangian ∈
      ClassLagrangianValues (initialAnchorClass T t j) := by
  classical
  let G := initialAnchorTarget T t j n
  let e := Fintype.equivFin ((W ⊕ Fin n) ⊕ Fin j)
  let G' := G.map e.toEmbedding
  have hback : Hom G' G := (G.mapEquivInverse e).toHom
  have hfwd : Hom G G' := (G.mapEmbedding e.toEmbedding).toHom
  exact ⟨Fintype.card ((W ⊕ Fin n) ⊕ Fin j), G', ⟨n, ⟨hback⟩⟩,
    le_antisymm hback.lagrangian_le hfwd.lagrangian_le⟩

theorem initialAnchorClass_sup (T : RGraph d W) (t j : ℕ)
    (hd : 0 < d) (ht : 0 < t) :
    sSup (ClassLagrangianValues (initialAnchorClass T t j)) =
      initialAnchorFactor d t j * T.lagrangian := by
  have hne : (ClassLagrangianValues (initialAnchorClass T t j)).Nonempty :=
    ⟨_, initialAnchorTarget_lagrangian_mem_class T t j 0⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro x ⟨m, G, ⟨n, ⟨φ⟩⟩, rfl⟩
    exact φ.lagrangian_le.trans (initialAnchorTarget_lagrangian_le T t j n hd ht)
  · apply le_of_tendsto (initialAnchorTarget_lagrangian_tendsto T t j hd ht)
    exact Filter.Eventually.of_forall (fun n => le_csSup
      (classLagrangianValues_bddAbove (initialAnchorClass T t j))
      (initialAnchorTarget_lagrangian_mem_class T t j (n + 1)))

theorem initial_anchor_value_lt_one (T : RGraph d W) (t j : ℕ)
    (hd : 0 < d) (ht : 0 < t) :
    initialAnchorFactor d t j * T.lagrangian < 1 := by
  have hbound (n : ℕ) : (initialAnchorTarget T t j (n + 1)).lagrangian ≤
      kappa (d + t + j) {d} := by
    apply lagrangian_le_kappa (initialAnchorTarget T t j (n + 1))
      (initialPartSet W (n + 1) j (Sum.inl false)) {d}
    · intro e he
      simpa only [Finset.mem_singleton, initialPartCount] using
        initialAnchorTarget_part_count T t j (n + 1) (Sum.inl false) e he
    · intro a ha
      have ha' := Finset.mem_singleton.mp ha
      subst a
      omega
  have hsup : initialAnchorFactor d t j * T.lagrangian ≤ kappa (d + t + j) {d} :=
    le_of_tendsto (initialAnchorTarget_lagrangian_tendsto T t j hd ht)
      (Filter.Eventually.of_forall hbound)
  apply hsup.trans_lt
  apply profileMaximum_lt_one_of_internal_counts
  · intro a ha
    have ha' := Finset.mem_singleton.mp ha
    subst a
    constructor <;> omega
  · intro a _
    norm_num

theorem initial_anchor_class_exclusion
    (T : RGraph d W) (default : W) (t j : ℕ) (hd : 3 ≤ d) (ht : 0 < t)
    {L D : ℕ} (hT : HasBoundedCollision T L D)
    (hr : collisionBound d L D ≤ d + t + j) :
    TemplateProductExclusion (initialAnchorClass T t j)
      (initialAnchorFactor d t j * T.lagrangian) := by
  intro ι _ _ _ V _ _ H hhigh U _ _ G hG
  obtain ⟨n, ⟨ψ⟩⟩ := hG
  rintro ⟨φ⟩
  exact initial_anchor_target_excludes_hom T default t j n hd ht hT hr ι V H hhigh
    ⟨ψ.comp φ⟩

theorem initial_anchor_value_mem_closedSpectrum
    (T : RGraph d W) (t j : ℕ) (hd : 3 ≤ d) (ht : 0 < t)
    (hne : T.edges.Nonempty) {L D : ℕ} (hT : HasBoundedCollision T L D)
    (hr : collisionBound d L D ≤ d + t + j) :
    initialAnchorFactor d t j * T.lagrangian ∈ closedSingleTuranSpectrum (d + t + j) := by
  classical
  obtain ⟨e, he⟩ := hne
  have hcard : 0 < e.card := by rw [T.uniform e he]; omega
  obtain ⟨default, _⟩ := Finset.card_pos.mp hcard
  have hTpos : 0 < T.lagrangian := (alpha_pos (by omega : 0 < d)).trans_le
    ((alpha_le_lagrangian_singleEdge (by omega)).trans (singleEdgeHom he).lagrangian_le)
  exact separation_mem_closedSpectrum (initialAnchorClass T t j)
    (initial_anchor_class_exclusion T default t j hd ht hT hr)
    (initialAnchorClass_sup T t j (by omega) ht) (by omega)
    (mul_pos (initialAnchorFactor_pos d t j (by omega) ht) hTpos)
    (initial_anchor_value_lt_one T t j (by omega) ht)

theorem initial_anchor_value_mem_of_bcClosure
    (d t j : ℕ) (hd : 3 ≤ d) (ht : 0 < t) (L D : ℕ)
    (hr : collisionBound d L D ≤ d + t + j) {b : ℝ}
    (hb : 0 < b) (hclass : b ∈ bcClosure d L D) :
    initialAnchorFactor d t j * b ∈ closedSingleTuranSpectrum (d + t + j) := by
  obtain ⟨size, T, hT, hlim⟩ := exists_bc_sequence hclass
  apply (isClosed_closedSingleTuranSpectrum (d + t + j)).mem_of_tendsto
    (hlim.const_mul (initialAnchorFactor d t j))
  filter_upwards [hlim.eventually (Ioi_mem_nhds hb)] with n hn
  exact initial_anchor_value_mem_closedSpectrum (T n) t j hd ht
    (edges_nonempty_of_lagrangian_pos (T n) hn) (hT n) hr

theorem initial_anchor_interval_of_bcClosure
    (d t j : ℕ) (hd : 3 ≤ d) (ht : 0 < t) (L D : ℕ)
    (hr : collisionBound d L D ≤ d + t + j)
    (hclass : Set.Icc (alpha d) (3 * alpha d) ⊆ bcClosure d L D) :
    Set.Icc (alpha (d + t + j) / alpha t) (3 * alpha (d + t + j) / alpha t) ⊆
      closedSingleTuranSpectrum (d + t + j) := by
  intro z hz
  have hf := initialAnchorFactor_pos d t j (by omega) ht
  have hα := alpha_pos (by omega : 0 < d)
  have hl : alpha d * initialAnchorFactor d t j = alpha (d + t + j) / alpha t := by
    unfold initialAnchorFactor
    field_simp [hα.ne', (alpha_pos ht).ne']
    <;> ring
  have hu : (3 * alpha d) * initialAnchorFactor d t j =
      3 * alpha (d + t + j) / alpha t := by rw [mul_assoc, hl]; ring
  let b := z / initialAnchorFactor d t j
  have hblo : alpha d ≤ b := (le_div_iff₀ hf).mpr (by rw [hl]; exact hz.1)
  have hbhi : b ≤ 3 * alpha d := (div_le_iff₀ hf).mpr (by rw [hu]; exact hz.2)
  have hmem := initial_anchor_value_mem_of_bcClosure d t j hd ht L D hr
    (hα.trans_le hblo) (hclass ⟨hblo, hbhi⟩)
  have heq : initialAnchorFactor d t j * b = z := by
    dsimp [b]
    field_simp [hf.ne']
    <;> ring
  rwa [heq] at hmem

end SingleTuran
