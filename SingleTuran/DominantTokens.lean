/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionSelection
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Sum.Basic

/-! # Disjoint pairs from different factors

This formalizes the finite pairing step in Lemma 6.3. If at least eight
tokens are present and no single factor contains all but two, three disjoint
pairs can be chosen, each pair using tokens from different factors.
-/

@[expose] public section

namespace SingleTuran

open Finset

variable {A C : Type*} [DecidableEq A] [DecidableEq C]

/-- `k` disjoint pairs in a finite token set, with different factor labels
within each pair. The six endpoints when `k=3` are genuinely distinct. -/
structure CrossPairs (S : Finset A) (colour : A → C) (k : ℕ) where
  left : Fin k → A
  right : Fin k → A
  left_mem : ∀ i, left i ∈ S
  right_mem : ∀ i, right i ∈ S
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  cross_ne : ∀ i j, left i ≠ right j
  different_colours : ∀ i, colour (left i) ≠ colour (right i)

namespace CrossPairs

variable {S T : Finset A} {colour : A → C} {k : ℕ}

def mono (P : CrossPairs S colour k) (hST : S ⊆ T) : CrossPairs T colour k where
  left := P.left
  right := P.right
  left_mem := fun i => hST (P.left_mem i)
  right_mem := fun i => hST (P.right_mem i)
  left_injective := P.left_injective
  right_injective := P.right_injective
  cross_ne := P.cross_ne
  different_colours := P.different_colours

/-- The pair endpoints form an actual embedding of two copies of `Fin k`. -/
def embedding (P : CrossPairs S colour k) : Fin k ⊕ Fin k ↪ A where
  toFun := Sum.elim P.left P.right
  inj' := Sum.elim_injective.mpr
    ⟨P.left_injective, P.right_injective, P.cross_ne⟩

def prepend (P : CrossPairs S colour k) (x y : A) (hx : x ∉ S) (hy : y ∉ S)
    (hcol : colour x ≠ colour y) : CrossPairs (insert x (insert y S)) colour (k + 1) where
  left := Fin.cons x P.left
  right := Fin.cons y P.right
  left_mem := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (P.left_mem i))
  right_mem := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (P.right_mem i))
  left_injective := Fin.cons_injective_iff.mpr ⟨by
      rintro ⟨i, hi⟩
      apply hx
      rw [← hi]
      exact P.left_mem i, P.left_injective⟩
  right_injective := Fin.cons_injective_iff.mpr ⟨by
      rintro ⟨i, hi⟩
      apply hy
      rw [← hi]
      exact P.right_mem i, P.right_injective⟩
  cross_ne := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa using fun hxy : x = y => hcol (congrArg colour hxy)
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        intro hxj
        exact hx (hxj ▸ P.right_mem j)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        intro hiy
        exact hy (hiy ▸ P.left_mem i)
      | succ j => simpa using P.cross_ne i j
  different_colours := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hcol
    | succ i => simpa using P.different_colours i

end CrossPairs

/-- If each factor contributes at most two tokens, two spare tokens suffice
to choose any specified number of disjoint cross-factor pairs. -/
theorem cross_pairs_of_fibres_at_most_two (S : Finset A) (colour : A → C)
    (k : ℕ) (hsize : 2 * k + 2 ≤ S.card)
    (hfibre : ∀ c, (S.filter (fun a => colour a = c)).card ≤ 2) :
    Nonempty (CrossPairs S colour k) := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨⟨Fin.elim0, Fin.elim0, by intro i; exact Fin.elim0 i,
      by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i,
      by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i,
      by intro i; exact Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hyex : ∃ y ∈ S, colour y ≠ colour x := by
      by_contra h
      push Not at h
      have hsub : S ⊆ S.filter (fun a => colour a = colour x) := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨ha, h a ha⟩
      have hc := (Finset.card_le_card hsub).trans (hfibre (colour x))
      omega
    obtain ⟨y, hy, hyx⟩ := hyex
    let R := S \ {x, y}
    have hR : 2 * k + 2 ≤ R.card := by
      have hc := Finset.le_card_sdiff ({x, y} : Finset A) S
      have hp := Finset.card_le_two (a := x) (b := y)
      dsimp [R]
      omega
    have hfR : ∀ c, (R.filter (fun a => colour a = c)).card ≤ 2 := by
      intro c
      apply le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset)))
      exact hfibre c
    obtain ⟨P⟩ := ih R hR hfR
    have hxR : x ∉ R := by simp [R]
    have hyR : y ∉ R := by simp [R]
    have hsub : insert x (insert y R) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        · exact Finset.mem_sdiff.mp hz |>.1
    exact ⟨(P.prepend x y hxR hyR (Ne.symm hyx)).mono hsub⟩

/-- Three tokens of one colour can be paired with any three tokens of
other colours. -/
theorem three_cross_pairs_of_large_fibre (S : Finset A) (colour : A → C) (c : C)
    (hinside : 3 ≤ (S.filter (fun a => colour a = c)).card)
    (houtside : 3 ≤ (S.filter (fun a => colour a ≠ c)).card) :
    Nonempty (CrossPairs S colour 3) := by
  classical
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hinside
  obtain ⟨V, hV, hVc⟩ := Finset.exists_subset_card_eq houtside
  let u : Fin 3 ≃ U := (Fintype.equivFinOfCardEq (by simpa using hUc)).symm
  let v : Fin 3 ≃ V := (Fintype.equivFinOfCardEq (by simpa using hVc)).symm
  have huc : ∀ i, colour (u i).val = c := by
    intro i
    exact (Finset.mem_filter.mp (hU (u i).property)).2
  have hvc : ∀ i, colour (v i).val ≠ c := by
    intro i
    exact (Finset.mem_filter.mp (hV (v i).property)).2
  refine ⟨{
    left := fun i => (u i).val
    right := fun i => (v i).val
    left_mem := fun i => (Finset.mem_filter.mp (hU (u i).property)).1
    right_mem := fun i => (Finset.mem_filter.mp (hV (v i).property)).1
    left_injective := Subtype.val_injective.comp u.injective
    right_injective := Subtype.val_injective.comp v.injective
    cross_ne := ?_
    different_colours := ?_ }⟩
  · intro i j hij
    exact hvc j ((congrArg colour hij).symm.trans (huc i))
  · intro i hi
    exact hvc i (hi.symm.trans (huc i))

/-- The three-pair combinatorial lemma used to rule out four consecutive
even XOR counts. Its hypothesis is precisely that at least three tokens
lie outside every single factor. -/
theorem exists_three_disjoint_cross_pairs (S : Finset A) (colour : A → C)
    (hsize : 8 ≤ S.card)
    (houtside : ∀ c, 3 ≤ (S.filter (fun a => colour a ≠ c)).card) :
    Nonempty (CrossPairs S colour 3) := by
  classical
  by_cases hlarge : ∃ c, 3 ≤ (S.filter (fun a => colour a = c)).card
  · obtain ⟨c, hc⟩ := hlarge
    exact three_cross_pairs_of_large_fibre S colour c hc (houtside c)
  · apply cross_pairs_of_fibres_at_most_two S colour 3 (by omega)
    intro c
    have hc : ¬ 3 ≤ (S.filter (fun a => colour a = c)).card := fun h => hlarge ⟨c, h⟩
    omega

end SingleTuran
