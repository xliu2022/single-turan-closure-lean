/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantRows
public import SingleTuran.DominantSwitch
public import SingleTuran.DominantTokens
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Placing all one-tokens in distinct rows -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev OneToken (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2) :=
  Σ i, {v : V i // v ∈ e i ∧ g i v = 1}

theorem one_count_eq_card (e : Finset (V i)) (g : V i → ZMod 2) :
    (∑ v ∈ e, (g v).val) = Fintype.card {v : V i // v ∈ e ∧ g v = 1} := by
  classical
  have hv : ∀ a : ZMod 2, a.val = if a = 1 then 1 else 0 := by decide
  simp_rw [hv]
  rw [Fintype.card_subtype]
  simp
  congr 1
  ext v
  simp

theorem oneToken_card (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2) :
    Fintype.card (OneToken e g) = ∑ i, ∑ v ∈ e i, (g i v).val := by
  classical
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact (one_count_eq_card (e i) (g i)).symm

theorem oneToken_fibre_card (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2) (i : ι) :
    (Finset.univ.filter (fun t : OneToken e g => t.1 = i)).card =
      ∑ v ∈ e i, (g i v).val := by
  classical
  let inc : {v : V i // v ∈ e i ∧ g i v = 1} → OneToken e g := fun v => ⟨i, v⟩
  have hinj : Function.Injective inc := by
    intro v w hvw
    exact eq_of_heq (Sigma.mk.inj_iff.mp hvw).2
  have himage : Finset.univ.filter (fun t : OneToken e g => t.1 = i) =
      Finset.univ.image inc := by
    ext t
    constructor
    · intro ht
      obtain ⟨j, v⟩ := t
      have hji : j = i := (Finset.mem_filter.mp ht).2
      subst j
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    · intro ht
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  exact (one_count_eq_card (e i) (g i)).symm

theorem oneToken_outside_card (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2) (i : ι) :
    (Finset.univ.filter (fun t : OneToken e g => t.1 ≠ i)).card =
      ∑ j ∈ Finset.univ.erase i, ∑ v ∈ e j, (g j v).val := by
  classical
  have hh := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (OneToken e g))) (fun t => t.1 = i)
  rw [oneToken_fibre_card, Finset.card_univ, oneToken_card] at hh
  have hs := Finset.sum_erase_add Finset.univ
    (fun j => ∑ v ∈ e j, (g j v).val) (Finset.mem_univ i)
  change (∑ v ∈ e i, (g i v).val) +
    (Finset.univ.filter (fun t : OneToken e g => t.1 ≠ i)).card =
    ∑ j, ∑ v ∈ e j, (g j v).val at hh
  omega

/-- Enumerate each edge so that all one-tokens occupy distinct rows. -/
theorem exists_disjoint_ones_enumerations
    (H : ∀ i, RGraph r (V i)) (e : ∀ i, Finset (V i))
    (he : ∀ i, e i ∈ (H i).edges) (g : ∀ i, V i → ZMod 2)
    (hsize : (∑ i, ∑ v ∈ e i, (g i v).val) ≤ r) :
    ∃ pos : OneToken e g ↪ Fin r, ∃ a : ∀ i, Fin r → V i,
      (∀ i, Function.Injective (a i)) ∧
      (∀ i, Finset.univ.image (a i) = e i) ∧
      (∀ i k, g i (a i k) = 1 ↔
        ∃ v : {v : V i // v ∈ e i ∧ g i v = 1}, pos ⟨i, v⟩ = k) := by
  classical
  obtain ⟨pos⟩ : Nonempty (OneToken e g ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, oneToken_card]
      exact hsize)
  let S := fun i => Finset.univ.image
    (fun v : {v : V i // v ∈ e i ∧ g i v = 1} => pos ⟨i, v⟩)
  have hScard (i : ι) : (S i).card = ∑ v ∈ e i, (g i v).val := by
    have hi : Function.Injective (fun v : {v : V i // v ∈ e i ∧ g i v = 1} => pos ⟨i, v⟩) := by
      intro v w hvw
      exact Sigma.mk.inj_iff.mp (pos.injective hvw) |>.2 |> eq_of_heq
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
    exact (one_count_eq_card (e i) (g i)).symm
  have hchoose (i : ι) : ∃ a : Fin r → V i, Function.Injective a ∧
      Finset.univ.image a = e i ∧ ∀ k, g i (a k) = 1 ↔ k ∈ S i := by
    obtain ⟨a, hi, heq, hm⟩ := edge_enumeration_with_prescribed_ones (he i)
      (fun v => (g i v).val) (fun v => by have hh := (g i v).val_lt; omega) (S i) (hScard i)
    refine ⟨a, hi, heq, ?_⟩
    intro k
    exact (ZMod.val_eq_one (by decide) (g i (a k))).symm.trans (hm k)
  choose a hi heq hm using hchoose
  refine ⟨pos, a, hi, heq, ?_⟩
  intro i k
  rw [hm i k]
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and]

/-- At the row occupied by one token, precisely its own factor is labelled one. -/
theorem disjoint_matching_token_labels
    (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2)
    (pos : OneToken e g ↪ Fin r) (a : ∀ i, Fin r → V i)
    (hmask : ∀ i k, g i (a i k) = 1 ↔
      ∃ v : {v : V i // v ∈ e i ∧ g i v = 1}, pos ⟨i, v⟩ = k)
    (t : OneToken e g) (i : ι) :
    g i (a i (pos t)) = if i = t.1 then 1 else 0 := by
  classical
  obtain ⟨j, v⟩ := t
  by_cases hij : i = j
  · subst i
    simp only [ite_eq_left rfl]
    exact (hmask j _).mpr ⟨v, rfl⟩
  · rw [ite_eq_right hij]
    have hn : g i (a i (pos ⟨j, v⟩)) ≠ 1 := by
      intro h
      obtain ⟨w, hw⟩ := (hmask i _).mp h
      exact hij (congrArg Sigma.fst (pos.injective hw))
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (hcases _).resolve_right hn

/-- The XOR equals one at each token row and zero at every unused row. -/
theorem disjoint_matching_row_indicator
    (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2)
    (pos : OneToken e g ↪ Fin r) (a : ∀ i, Fin r → V i)
    (hmask : ∀ i k, g i (a i k) = 1 ↔
      ∃ v : {v : V i // v ∈ e i ∧ g i v = 1}, pos ⟨i, v⟩ = k)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i)) (k : Fin r) :
    f (edgeRow a k) = if k ∈ Finset.univ.image pos then 1 else 0 := by
  classical
  by_cases hk : k ∈ Finset.univ.image pos
  · rw [ite_eq_left hk]
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    apply binary_natCast_injective (hbinary _) (by omega)
    rw [hxor]
    change (∑ i, g i (a i (pos t))) = (1 : ZMod 2)
    simp_rw [disjoint_matching_token_labels e g pos a hmask t]
    simp
  · rw [ite_eq_right hk]
    apply binary_natCast_injective (hbinary _) (by omega)
    rw [hxor]
    apply Finset.sum_eq_zero
    intro i _
    have hn : g i (a i k) ≠ 1 := by
      intro h
      obtain ⟨v, hv⟩ := (hmask i k).mp h
      exact hk (Finset.mem_image.mpr ⟨⟨i, v⟩, Finset.mem_univ _, hv⟩)
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (hcases _).resolve_right hn

theorem disjoint_matching_row_count
    (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2)
    (pos : OneToken e g ↪ Fin r) (a : ∀ i, Fin r → V i)
    (hmask : ∀ i k, g i (a i k) = 1 ↔
      ∃ v : {v : V i // v ∈ e i ∧ g i v = 1}, pos ⟨i, v⟩ = k)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i)) :
    (∑ k, f (edgeRow a k)) = ∑ i, ∑ v ∈ e i, (g i v).val := by
  classical
  simp_rw [disjoint_matching_row_indicator e g pos a hmask f hbinary hxor]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.card_image_of_injective _ pos.injective, Finset.card_univ, oneToken_card]
  simp

end SingleTuran
