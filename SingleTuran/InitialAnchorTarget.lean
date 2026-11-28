/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.AnchorLagrangian
public import SingleTuran.TargetSupremum
public import SingleTuran.ProfileBounds
public import SingleTuran.TraceTransport

/-! # Literal targets for the initial interval

A fixed `d`-uniform template is joined to a complete `t`-graph and then
given `j` individual common anchors. The collision cancellation threshold
continues to use `d` and its original bounds.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph Filter
open scoped BigOperators Topology

abbrev InitialPart (j : ℕ) := Bool ⊕ Fin j

def initialPartOf {W : Type*} {n j : ℕ} : (W ⊕ Fin n) ⊕ Fin j → InitialPart j
  | Sum.inl (Sum.inl _) => Sum.inl false
  | Sum.inl (Sum.inr _) => Sum.inl true
  | Sum.inr k => Sum.inr k

variable {d : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

def initialAnchorTarget (T : RGraph d W) (t j n : ℕ) :
    RGraph (d + t + j) ((W ⊕ Fin n) ⊕ Fin j) :=
  addAnchors (sumJoin T (RGraph.complete : RGraph t (Fin n))) j

def initialPartSet (W : Type*) [Fintype W] [DecidableEq W] (n j : ℕ)
    (p : InitialPart j) : Finset ((W ⊕ Fin n) ⊕ Fin j) :=
  Finset.univ.filter (fun v => initialPartOf v = p)

@[simp] theorem mem_initialPartSet {n j : ℕ} {p : InitialPart j}
    {v : (W ⊕ Fin n) ⊕ Fin j} :
    v ∈ initialPartSet W n j p ↔ initialPartOf v = p := by simp [initialPartSet]

theorem initialPartSet_disjoint (n j : ℕ) {p q : InitialPart j} (hpq : p ≠ q) :
    Disjoint (initialPartSet W n j p) (initialPartSet W n j q) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact hpq ((mem_initialPartSet.mp hv).symm.trans (mem_initialPartSet.mp hw))

theorem initialPartSet_anchor (n j : ℕ) (k : Fin j) :
    initialPartSet W n j (Sum.inr k) = {Sum.inr k} := by
  ext v
  cases v with
  | inl v => cases v <;> simp [initialPartOf]
  | inr l => simp [initialPartOf]

theorem initialPart_left_image (n j : ℕ) (e : Finset ((W ⊕ Fin n) ⊕ Fin j)) :
    e ∩ initialPartSet W n j (Sum.inl false) =
      e.toLeft.toLeft.image (fun v => Sum.inl (Sum.inl v)) := by
  ext v
  cases v with
  | inl v => cases v <;> simp [initialPartOf]
  | inr k => simp [initialPartOf]

theorem initialPart_right_image (n j : ℕ) (e : Finset ((W ⊕ Fin n) ⊕ Fin j)) :
    e ∩ initialPartSet W n j (Sum.inl true) =
      e.toLeft.toRight.image (fun v => Sum.inl (Sum.inr v)) := by
  ext v
  cases v with
  | inl v => cases v <;> simp [initialPartOf]
  | inr k => simp [initialPartOf]

def initialPartCount (d t : ℕ) {j : ℕ} : InitialPart j → ℕ
  | Sum.inl false => d
  | Sum.inl true => t
  | Sum.inr _ => 1

theorem initialAnchorTarget_parts (T : RGraph d W) (t j n : ℕ)
    (e : Finset ((W ⊕ Fin n) ⊕ Fin j)) (he : e ∈ (initialAnchorTarget T t j n).edges) :
    e.toLeft.toLeft ∈ T.edges ∧ e.toLeft.toRight.card = t ∧ e.toRight = Finset.univ := by
  have he' : e.toLeft ∈ (sumJoin T (RGraph.complete : RGraph t (Fin n))).edges ∧
      e.toRight ∈ (RGraph.complete : RGraph j (Fin j)).edges := mem_sumJoin.mp he
  have hh := mem_sumJoin.mp he'.1
  refine ⟨hh.1, mem_complete.mp hh.2, ?_⟩
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin, mem_complete.mp he'.2]
  exact le_rfl

theorem initialAnchorTarget_part_count (T : RGraph d W) (t j n : ℕ)
    (p : InitialPart j) : ∀ e ∈ (initialAnchorTarget T t j n).edges,
      (e ∩ initialPartSet W n j p).card = initialPartCount d t p := by
  intro e he
  obtain ⟨hleft, hright, hanchors⟩ := initialAnchorTarget_parts T t j n e he
  cases p with
  | inl b =>
    cases b
    · rw [initialPart_left_image, Finset.card_image_of_injective _
        (show Function.Injective (fun v : W => (Sum.inl (Sum.inl v) : (W ⊕ Fin n) ⊕ Fin j)) from
          fun _ _ hh => Sum.inl.inj (Sum.inl.inj hh))]
      exact T.uniform _ hleft
    · rw [initialPart_right_image, Finset.card_image_of_injective _
        (show Function.Injective (fun v : Fin n => (Sum.inl (Sum.inr v) : (W ⊕ Fin n) ⊕ Fin j)) from
          fun _ _ hh => Sum.inr.inj (Sum.inl.inj hh))]
      exact hright
  | inr k =>
    have hk : Sum.inr k ∈ e := by
      have hh : k ∈ e.toRight := by rw [hanchors]; simp
      exact Finset.mem_toRight.mp hh
    rw [initialPartSet_anchor, Finset.inter_singleton_of_mem hk]
    rfl

def initialTemplateProjection (default : W) {n j : ℕ} : (W ⊕ Fin n) ⊕ Fin j → W
  | Sum.inl (Sum.inl v) => v
  | _ => default

noncomputable def initialTargetTraceHom (T : RGraph d W) (default : W) (t j n : ℕ) :
    Hom (partTrace (initialAnchorTarget T t j n)
      (initialPartSet W n j (Sum.inl false)) d) T where
  toFun := initialTemplateProjection default
  map_edge := by
    intro f hf
    obtain ⟨e, he, _, rfl⟩ := mem_partTrace.mp hf
    rw [initialPart_left_image, Finset.image_image]
    change e.toLeft.toLeft.image id ∈ T.edges
    rw [Finset.image_id]
    exact (initialAnchorTarget_parts T t j n e he).1

noncomputable def initialAnchorFactor (d t j : ℕ) : ℝ := alpha (d + t + j) / (alpha d * alpha t)

theorem initialAnchorFactor_pos (d t j : ℕ) (hd : 0 < d) (ht : 0 < t) :
    0 < initialAnchorFactor d t j :=
  div_pos (alpha_pos (by omega)) (mul_pos (alpha_pos hd) (alpha_pos ht))

theorem lagrangian_initialAnchorTarget (T : RGraph d W) (t j n : ℕ)
    (hd : 0 < d) (ht : 0 < t) :
    (initialAnchorTarget T t j n).lagrangian =
      initialAnchorFactor d t j * T.lagrangian *
        (RGraph.complete : RGraph t (Fin n)).lagrangian := by
  unfold initialAnchorTarget
  rw [lagrangian_addAnchors _ (by omega), lagrangian_sumJoin _ _ hd ht]
  unfold initialAnchorFactor
  field_simp [(alpha_pos hd).ne', (alpha_pos ht).ne', (alpha_pos (by omega : 0 < d + t)).ne']
  <;> ring

theorem initialAnchorTarget_lagrangian_le (T : RGraph d W) (t j n : ℕ)
    (hd : 0 < d) (ht : 0 < t) :
    (initialAnchorTarget T t j n).lagrangian ≤ initialAnchorFactor d t j * T.lagrangian := by
  rw [lagrangian_initialAnchorTarget T t j n hd ht]
  exact mul_le_of_le_one_right
    (mul_nonneg (initialAnchorFactor_pos d t j hd ht).le T.lagrangian_nonneg)
    (RGraph.complete : RGraph t (Fin n)).lagrangian_le_one

theorem initialAnchorTarget_lagrangian_tendsto (T : RGraph d W) (t j : ℕ)
    (hd : 0 < d) (ht : 0 < t) :
    Tendsto (fun n => (initialAnchorTarget T t j (n + 1)).lagrangian) atTop
      (𝓝 (initialAnchorFactor d t j * T.lagrangian)) := by
  have hlow (n : ℕ) : uniformCompleteValue t (n + 1) ≤
      (RGraph.complete : RGraph t (Fin (n + 1))).lagrangian := by
    rw [← polynomial_complete_uniformWeight]
    exact RGraph.polynomial_le_lagrangian _ uniformWeight_mem_simplex
  have hlim : Tendsto (fun n : ℕ => (RGraph.complete : RGraph t (Fin (n + 1))).lagrangian)
      atTop (𝓝 1) :=
    (tendsto_uniformCompleteValue t).squeeze' tendsto_const_nhds
      (Filter.Eventually.of_forall hlow)
      (Filter.Eventually.of_forall (fun _ => RGraph.lagrangian_le_one _))
  simpa only [lagrangian_initialAnchorTarget T t j _ hd ht, mul_one] using
    hlim.const_mul (initialAnchorFactor d t j * T.lagrangian)

end SingleTuran
