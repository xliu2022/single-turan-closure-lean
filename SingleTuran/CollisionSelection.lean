/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import SingleSpectrum.CommonTactics

/-! # Finite selections used by bounded-collision cancellation -/

@[expose] public section

namespace SingleTuran

open Finset

section FiniteSelections

variable {V A W : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq W]

/-- A finite pigeonhole principle with an integral fibre-size target. -/
theorem exists_large_fibre [Fintype A] [Fintype W] (f : A → W) (w₀ : W) (k : ℕ)
    (hsize : Fintype.card W * k ≤ Fintype.card A) :
    ∃ w, k ≤ (Finset.univ.filter (fun a => f a = w)).card := by
  classical
  by_contra h
  push_neg at h
  have hsum : (∑ w : W, (Finset.univ.filter (fun a => f a = w)).card) <
      ∑ _w : W, k :=
    Finset.sum_lt_sum (fun w _ => (h w).le) ⟨w₀, Finset.mem_univ _, h w₀⟩
  have heq : (∑ w : W, (Finset.univ.filter (fun a => f a = w)).card) =
      Fintype.card A := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset A) (Finset.univ : Finset W) f
  rw [heq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- A union of fibres of a map has at most the sum of their size bounds. -/
theorem filter_mem_card_le_mul (s : Finset A) (f : A → W) (t : Finset W) (k : ℕ)
    (h : ∀ w ∈ t, (s.filter (fun a => f a = w)).card ≤ k) :
    (s.filter (fun a => f a ∈ t)).card ≤ t.card * k := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  calc
    ∑ w ∈ t, (s.filter (fun a => f a = w)).card ≤ ∑ _w ∈ t, k :=
      Finset.sum_le_sum h
    _ = t.card * k := by simp

/-- Greedily select distinct representatives from sets all at least as large
as the index set, while avoiding a prescribed finite set of rows. -/
theorem exists_injective_selection_avoiding (s : Finset V) (S : V → Finset A)
    (banned : Finset A) (a₀ : A)
    (hsize : ∀ v ∈ s, s.card + banned.card ≤ (S v).card) :
    ∃ f : V → A, (∀ v ∈ s, f v ∈ S v ∧ f v ∉ banned) ∧
      Set.InjOn f (s : Set V) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => a₀, by simp, by simp⟩
  | @insert v s hvs ih =>
    have hsmall : ∀ u ∈ s, s.card + banned.card ≤ (S u).card := by
      intro u hu
      have hh := hsize u (Finset.mem_insert_of_mem hu)
      rw [Finset.card_insert_of_notMem hvs] at hh
      omega
    obtain ⟨f, hf, hinj⟩ := ih hsmall
    have hbad : (banned ∪ s.image f).card < (S v).card := by
      have hc := Finset.card_union_le banned (s.image f)
      have hi := Finset.card_image_le (s := s) (f := f)
      have hv := hsize v (Finset.mem_insert_self v s)
      rw [Finset.card_insert_of_notMem hvs] at hv
      omega
    obtain ⟨a, ha, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
    have hab : a ∉ banned := fun hb => hnot (Finset.mem_union_left _ hb)
    have haf : ∀ u ∈ s, a ≠ f u := by
      intro u hu hau
      apply hnot
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, hau.symm⟩)
    refine ⟨Function.update f v a, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simpa using And.intro ha hab
      · have huv : u ≠ v := by intro huv; exact hvs (huv ▸ hu)
        simpa [Function.update_of_ne huv] using hf u hu
    · intro u hu w hw huw
      rcases Finset.mem_insert.mp hu with huv | hu
      · subst u
        rcases Finset.mem_insert.mp hw with hwv | hw
        · exact hwv.symm
        · have hwv : w ≠ v := by intro hwv; exact hvs (hwv ▸ hw)
          simp only [Function.update_self, Function.update_of_ne hwv] at huw
          exact (haf w hw huw).elim
      · rcases Finset.mem_insert.mp hw with hwv | hw
        · subst w
          have huv : u ≠ v := by intro huv; exact hvs (huv ▸ hu)
          simp only [Function.update_self, Function.update_of_ne huv] at huw
          exact (haf u hu huw.symm).elim
        · have huv : u ≠ v := by intro huv; exact hvs (huv ▸ hu)
          have hwv : w ≠ v := by intro hwv; exact hvs (hwv ▸ hw)
          simp only [Function.update_of_ne huv, Function.update_of_ne hwv] at huw
          exact hinj hu hw huw

/-- Extend rows already assigned to one part of a finite set. On the other
part, any row in its prescribed large fibre may be chosen. -/
theorem extend_injective_rows (s : Finset V) (p : V → Prop) [DecidablePred p]
    (S : V → Finset A) (f : V → A) (a₀ : A)
    (hinj : Set.InjOn f (↑(s.filter (fun v => ¬ p v)) : Set V))
    (hsize : ∀ v ∈ s, p v → s.card ≤ (S v).card) :
    ∃ g : V → A, Set.InjOn g (s : Set V) ∧
      (∀ v ∈ s, p v → g v ∈ S v) ∧
      (∀ v ∈ s, ¬ p v → g v = f v) := by
  classical
  let t := s.filter p
  let u := s.filter (fun v => ¬ p v)
  have hcard : t.card + u.card = s.card := Finset.card_filter_add_card_filter_not p
  obtain ⟨g, hg, hginj⟩ := exists_injective_selection_avoiding t S (u.image f) a₀ (by
    intro v hv
    have hh := hsize v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    have hi := Finset.card_image_le (s := u) (f := f)
    omega)
  let g' := fun v => if p v then g v else f v
  refine ⟨g', ?_, ?_, ?_⟩
  · intro v hv w hw heq
    by_cases hpv : p v <;> by_cases hpw : p w
    · simp only [g', if_pos hpv, if_pos hpw] at heq
      exact hginj (Finset.mem_filter.mpr ⟨hv, hpv⟩)
        (Finset.mem_filter.mpr ⟨hw, hpw⟩) heq
    · simp only [g', if_pos hpv, if_neg hpw] at heq
      exact ((hg v (Finset.mem_filter.mpr ⟨hv, hpv⟩)).2
        (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hpw⟩, heq.symm⟩)).elim
    · simp only [g', if_neg hpv, if_pos hpw] at heq
      exact ((hg w (Finset.mem_filter.mpr ⟨hw, hpw⟩)).2
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hpv⟩, heq⟩)).elim
    · simp only [g', if_neg hpv, if_neg hpw] at heq
      exact hinj (Finset.mem_filter.mpr ⟨hv, hpv⟩)
        (Finset.mem_filter.mpr ⟨hw, hpw⟩) heq
  · intro v hv hpv
    simpa only [g', if_pos hpv] using (hg v (Finset.mem_filter.mpr ⟨hv, hpv⟩)).1
  · intro v _ hpv
    simp only [g', if_neg hpv]

variable [Fintype W]

/-- Select rows with distinct indices and images having no auxiliary edges
among themselves or to a fixed set. Each column has bounded fibres. -/
theorem exists_collision_avoiding_selection
    (B : SimpleGraph W) [DecidableRel B.Adj] (S : V → Finset A) (image : A → V → W)
    (s : Finset V) (fixed : Finset W) (a₀ : A) (d D k : ℕ)
    (hdegree : ∀ w, (Finset.univ.filter (fun t => B.Adj w t)).card ≤ D)
    (hbudget : fixed.card + s.card ≤ d)
    (hsize : ∀ v ∈ s, d * D * k + d < (S v).card)
    (hfibres : ∀ v ∈ s, ∀ w, ((S v).filter (fun a => image a v = w)).card ≤ k) :
    ∃ f : V → A,
      (∀ v ∈ s, f v ∈ S v) ∧ Set.InjOn f (s : Set V) ∧
      (∀ v ∈ s, ∀ t ∈ fixed, ¬ B.Adj (image (f v) v) t) ∧
      (∀ v ∈ s, ∀ u ∈ s, ¬ B.Adj (image (f v) v) (image (f u) u)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => a₀, by simp, by simp, by simp, by simp⟩
  | @insert v s hvs ih =>
    have hb : fixed.card + s.card ≤ d := by
      rw [Finset.card_insert_of_notMem hvs] at hbudget
      omega
    obtain ⟨f, hf, hinj, hfixed, hpair⟩ := ih hb
      (fun u hu => hsize u (Finset.mem_insert_of_mem hu))
      (fun u hu => hfibres u (Finset.mem_insert_of_mem hu))
    let Q := fixed ∪ s.image (fun u => image (f u) u)
    let N := Q.biUnion (fun w => Finset.univ.filter (fun t => B.Adj w t))
    have hQ : Q.card ≤ d := by
      have h₁ := Finset.card_union_le fixed (s.image (fun u => image (f u) u))
      have h₂ := Finset.card_image_le (s := s) (f := fun u => image (f u) u)
      dsimp [Q]
      omega
    have hN : N.card ≤ d * D := by
      calc
        N.card ≤ ∑ w ∈ Q, (Finset.univ.filter (fun t => B.Adj w t)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ Q, D := Finset.sum_le_sum (fun w _ => hdegree w)
        _ = Q.card * D := by simp
        _ ≤ d * D := Nat.mul_le_mul_right D hQ
    let bad := s.image f ∪ (S v).filter (fun a => image a v ∈ N)
    have hbad : bad.card < (S v).card := by
      have h₁ := Finset.card_union_le (s.image f)
        ((S v).filter (fun a => image a v ∈ N))
      have h₂ := Finset.card_image_le (s := s) (f := f)
      have h₃ := filter_mem_card_le_mul (S v) (fun a => image a v) N k
        (fun w _ => hfibres v (Finset.mem_insert_self _ _) w)
      have h₄ := Nat.mul_le_mul_right k hN
      have hv := hsize v (Finset.mem_insert_self _ _)
      dsimp [bad]
      omega
    obtain ⟨a, ha, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
    have haf : ∀ u ∈ s, a ≠ f u := by
      intro u hu hau
      apply hnot
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, hau.symm⟩)
    have haway : ∀ t ∈ Q, ¬ B.Adj (image a v) t := by
      intro t ht hadj
      apply hnot
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨ha, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.adj_symm hadj⟩
    let g := Function.update f v a
    have hg_new : g v = a := Function.update_self v a f
    have hg_old : ∀ u ∈ s, g u = f u := by
      intro u hu
      apply Function.update_of_ne
      intro huv
      exact hvs (huv ▸ hu)
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simpa [hg_new] using ha
      · simpa [hg_old u hu] using hf u hu
    · intro u hu w hw huw
      rcases Finset.mem_insert.mp hu with huv | hu
      · subst u
        rcases Finset.mem_insert.mp hw with hwv | hw
        · exact hwv.symm
        · rw [hg_new, hg_old w hw] at huw
          exact (haf w hw huw).elim
      · rcases Finset.mem_insert.mp hw with hwv | hw
        · subst w
          rw [hg_old u hu, hg_new] at huw
          exact (haf u hu huw.symm).elim
        · rw [hg_old u hu, hg_old w hw] at huw
          exact hinj hu hw huw
    · intro u hu t ht
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rw [hg_new]
        exact haway t (Finset.mem_union_left _ ht)
      · rw [hg_old u hu]
        exact hfixed u hu t ht
    · intro u hu w hw
      rcases Finset.mem_insert.mp hu with huv | hu
      · subst u
        rcases Finset.mem_insert.mp hw with hwv | hw
        · subst w
          exact B.irrefl
        · rw [hg_new, hg_old w hw]
          exact haway _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
      · rcases Finset.mem_insert.mp hw with hwv | hw
        · subst w
          rw [hg_old u hu, hg_new]
          exact fun h => haway _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)) (B.adj_symm h)
        · rw [hg_old u hu, hg_old w hw]
          exact hpair u hu w hw

end FiniteSelections

end SingleTuran
