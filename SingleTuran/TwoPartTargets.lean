/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CountProfiles
public import SingleSpectrum.Lagrangian.Support
public import Mathlib.Data.Finset.Sum

/-! # The literal two-part targets of Section 5

The left part is the product of the template vertex sets, and the right
part has `n` vertices.  An edge with `d` left vertices is allowed exactly
when their `d`th coordinates form an edge of the `d`-uniform template.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable (J : Finset ℕ) (V : J → Type*) [∀ d, Fintype (V d)]
  [∀ d, DecidableEq (V d)]

abbrev TargetVertex (n : ℕ) := (∀ d : J, V d) ⊕ Fin n

def targetLeft (n : ℕ) : Finset (TargetVertex J V n) :=
  Finset.univ.image Sum.inl

@[simp] theorem inl_mem_targetLeft (n : ℕ) (a : ∀ d : J, V d) :
    Sum.inl a ∈ targetLeft J V n := by simp [targetLeft]

@[simp] theorem inr_not_mem_targetLeft (n : ℕ) (b : Fin n) :
    Sum.inr b ∉ targetLeft J V n := by simp [targetLeft]

theorem image_inl_toLeft (n : ℕ) (e : Finset (TargetVertex J V n)) :
    e.toLeft.image Sum.inl = e ∩ targetLeft J V n := by
  ext v
  cases v <;> simp [targetLeft]

theorem card_inter_targetLeft (n : ℕ) (e : Finset (TargetVertex J V n)) :
    (e ∩ targetLeft J V n).card = e.toLeft.card := by
  rw [← image_inl_toLeft]
  exact Finset.card_image_of_injective _ Sum.inl_injective

def targetCoordinate (default : ∀ d : J, V d) (n : ℕ) (d : J) :
    TargetVertex J V n → V d :=
  Sum.elim (fun a => a d) (fun _ => default d)

@[simp] theorem targetCoordinate_inl (default : ∀ d : J, V d) (n : ℕ)
    (d : J) (a : ∀ d : J, V d) :
    targetCoordinate J V default n d (Sum.inl a) = a d := rfl

theorem image_targetCoordinate_inter (default : ∀ d : J, V d) (n : ℕ)
    (d : J) (e : Finset (TargetVertex J V n)) :
    (e ∩ targetLeft J V n).image (targetCoordinate J V default n d) =
      e.toLeft.image (fun a => a d) := by
  rw [← image_inl_toLeft, Finset.image_image]
  rfl

def twoPartTarget (r : ℕ) (T : ∀ d : J, RGraph d.val (V d)) (n : ℕ) :
    RGraph r (TargetVertex J V n) where
  edges := Finset.univ.powerset.filter (fun e => e.card = r ∧
    ∃ d : J, e.toLeft.card = d.val ∧ e.toLeft.image (fun a => a d) ∈ (T d).edges)
  uniform := fun _ he => (Finset.mem_filter.mp he).2.1

@[simp] theorem mem_twoPartTarget {r n : ℕ} {T : ∀ d : J, RGraph d.val (V d)}
    {e : Finset (TargetVertex J V n)} :
    e ∈ (twoPartTarget J V r T n).edges ↔ e.card = r ∧
      ∃ d : J, e.toLeft.card = d.val ∧ e.toLeft.image (fun a => a d) ∈ (T d).edges := by
  simp [twoPartTarget]

theorem twoPartTarget_counts (r : ℕ) (T : ∀ d : J, RGraph d.val (V d)) (n : ℕ) :
    ∀ e ∈ (twoPartTarget J V r T n).edges,
      (e ∩ targetLeft J V n).card ∈ J := by
  intro e he
  obtain ⟨_, d, hd, _⟩ := mem_twoPartTarget J V |>.mp he
  rw [card_inter_targetLeft, hd]
  exact d.property

/-- Projecting the `d`th target trace to its template is a genuine homomorphism.
The default only specifies the map on isolated vertices outside the left part. -/
def targetTraceHom (r : ℕ) (T : ∀ d : J, RGraph d.val (V d))
    (default : ∀ d : J, V d) (n : ℕ) (d : J) :
    Hom (partTrace (twoPartTarget J V r T n) (targetLeft J V n) d.val) (T d) where
  toFun := targetCoordinate J V default n d
  map_edge := by
    intro f hf
    obtain ⟨e, he, hc, rfl⟩ := mem_partTrace.mp hf
    obtain ⟨_, c, hcard, hproj⟩ := (mem_twoPartTarget J V).mp he
    have hcd : c = d := Subtype.ext (by rw [card_inter_targetLeft] at hc; omega)
    subst c
    rw [image_targetCoordinate_inter]
    exact hproj

noncomputable def templateCoefficient (T : ∀ d : J, RGraph d.val (V d)) (d : ℕ) : ℝ :=
  if h : d ∈ J then (T ⟨d, h⟩).lagrangian else 0

@[simp] theorem templateCoefficient_of_mem (T : ∀ d : J, RGraph d.val (V d)) (d : J) :
    templateCoefficient J V T d.val = (T d).lagrangian := by
  simp [templateCoefficient, d.property]

theorem templateCoefficient_nonneg (T : ∀ d : J, RGraph d.val (V d)) (d : ℕ) :
    0 ≤ templateCoefficient J V T d := by
  unfold templateCoefficient
  split_ifs
  · exact RGraph.lagrangian_nonneg _
  · rfl

/-- The upper bound in Lemma 5.1, derived from actual target traces. -/
theorem twoPartTarget_lagrangian_le_profile (r : ℕ)
    (T : ∀ d : J, RGraph d.val (V d)) (default : ∀ d : J, V d) (n : ℕ)
    (hJ : ∀ d ∈ J, 0 < d ∧ d ≤ r) :
    (twoPartTarget J V r T n).lagrangian ≤
      profileMaximum r J (templateCoefficient J V T) := by
  apply lagrangian_le_profileMaximum_of_trace (twoPartTarget J V r T n)
    (targetLeft J V n) J (templateCoefficient J V T)
    (twoPartTarget_counts J V r T n) hJ
  intro d hd
  have h := (targetTraceHom J V r T default n ⟨d, hd⟩).lagrangian_le
  simpa only [templateCoefficient, dif_pos hd] using h

end SingleTuran
