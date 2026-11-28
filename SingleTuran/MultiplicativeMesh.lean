/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.AlphaAnalysis
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.NhdsWithin

/-! # Finite multiplicative meshes

A mesh is recorded by the existence of a nearby point above every point in
its span. This is equivalent to a bound on consecutive ratios after sorting.
The scaled-union recurrence only needs a multiplicative bound on the gap
between the two spans, and so covers the initial three-uniform step as well.
-/

@[expose] public section

namespace SingleTuran

open Set Finset Filter
open scoped Topology

/-- A finite set spanning `[a,b]`, with every successor gap at most `q`. -/
structure IsMultiplicativeMesh (T : Finset ℝ) (a b q : ℝ) : Prop where
  lower_mem : a ∈ T
  upper_mem : b ∈ T
  bounds : ∀ x ∈ T, x ∈ Icc a b
  next : ∀ x : ℝ, a ≤ x → x < b → ∃ y ∈ T, x < y ∧ y ≤ q * x

theorem IsMultiplicativeMesh.scaled_union {T : Finset ℝ} {a p q : ℝ}
    (hT : IsMultiplicativeMesh T a 1 q) (ha : 0 ≤ a)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hgap : a ≤ q * p) :
    IsMultiplicativeMesh (T.image (fun x => p * x) ∪ T) (p * a) 1 q := by
  classical
  refine ⟨mem_union_left _ (mem_image.mpr ⟨a, hT.lower_mem, rfl⟩),
    mem_union_right _ hT.upper_mem, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact ⟨mul_le_mul_of_nonneg_left (hT.bounds y hy).1 hp.le,
        (mul_le_mul_of_nonneg_left (hT.bounds y hy).2 hp.le).trans (by simpa using hp1)⟩
    · exact ⟨(mul_le_of_le_one_left ha hp1).trans (hT.bounds x hx).1,
        (hT.bounds x hx).2⟩
  · intro x hxa hx1
    by_cases hxp : x < p
    · have hxa' : a ≤ x / p := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hxa)
      have hx1' : x / p < 1 := (div_lt_one hp).mpr hxp
      obtain ⟨y, hy, hxy, hyq⟩ := hT.next (x / p) hxa' hx1'
      refine ⟨p * y, mem_union_left _ (mem_image.mpr ⟨y, hy, rfl⟩), ?_, ?_⟩
      · have h := (div_lt_iff₀ hp).mp hxy
        simpa only [mul_comm] using h
      · calc
          p * y ≤ p * (q * (x / p)) := mul_le_mul_of_nonneg_left hyq hp.le
          _ = q * x := by field_simp
    · by_cases hax : a ≤ x
      · obtain ⟨y, hy, hxy, hyq⟩ := hT.next x hax hx1
        exact ⟨y, mem_union_right _ hy, hxy, hyq⟩
      · exact ⟨a, mem_union_right _ hT.lower_mem, lt_of_not_ge hax,
          hgap.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hxp) hq)⟩

noncomputable def standardMesh : ℕ → Finset ℝ
  | 0 => {1 / 2, 2 / 3, 1}
  | n + 1 => (standardMesh n).image (fun x => upsilon (n + 3) 0 * x) ∪ standardMesh n

theorem standardMesh_isMultiplicativeMesh (n : ℕ) :
    IsMultiplicativeMesh (standardMesh n) (alpha (n + 2)) 1 (3 / 2) := by
  classical
  induction n with
  | zero =>
    have ha : alpha 2 = (1 / 2 : ℝ) := by norm_num [alpha, Nat.factorial]
    rw [ha]
    refine ⟨by norm_num [standardMesh], by norm_num [standardMesh], ?_, ?_⟩
    · intro x hx
      simp only [standardMesh, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    · intro x hxa hx1
      by_cases hx : x < 2 / 3
      · exact ⟨2 / 3, by simp [standardMesh], hx, by linarith⟩
      · exact ⟨1, by simp [standardMesh], hx1, by linarith⟩
  | succ n ih =>
    have hp : (1 / 3 : ℝ) < upsilon (n + 3) 0 := one_third_lt_upsilon_zero (by omega)
    have hp1 : upsilon (n + 3) 0 ≤ 1 :=
      (upsilon_zero_le_four_ninths (by omega)).trans (by norm_num)
    have ha : alpha (n + 2) ≤ (1 / 2 : ℝ) := by
      have hpow : (4 / 9 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact (alpha_geometric_bound n).trans (by nlinarith)
    have h := ih.scaled_union (alpha_nonneg _) (by linarith) hp1 (by norm_num)
      (by nlinarith : alpha (n + 2) ≤ (3 / 2 : ℝ) * upsilon (n + 3) 0)
    simpa only [standardMesh, show n + 1 + 2 = (n + 2) + 1 by omega,
      alpha_succ (by omega : 0 < n + 2), mul_comm] using h

theorem standardMesh_subset (C : ℕ → Set ℝ)
    (hhalf : (1 / 2 : ℝ) ∈ C 2) (htwo : (2 / 3 : ℝ) ∈ C 2) (hone : (1 : ℝ) ∈ C 2)
    (hscaled : ∀ n : ℕ, ∀ x ∈ C (n + 2), upsilon (n + 3) 0 * x ∈ C (n + 3))
    (hlifted : ∀ n : ℕ, C (n + 2) ⊆ C (n + 3)) (n : ℕ) :
    ∀ x ∈ standardMesh n, x ∈ C (n + 2) := by
  classical
  induction n with
  | zero =>
    intro x hx
    simp only [standardMesh, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hhalf
    · exact htwo
    · exact hone
  | succ n ih =>
    intro x hx
    change x ∈ (standardMesh n).image (fun y => upsilon (n + 3) 0 * y) ∪ standardMesh n at hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact hscaled n y (ih y hy)
    · exact hlifted n (ih x hx)

/-- Sorting the finite mesh yields the usual consecutive-ratio formulation. -/
theorem IsMultiplicativeMesh.ordered {T : Finset ℝ} {a b q : ℝ}
    (hT : IsMultiplicativeMesh T a b q) :
    ∃ n : ℕ, ∃ c : Fin (n + 1) → ℝ, StrictMono c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
      (∀ i, c i ∈ T) ∧ ∀ i : Fin n, c i.succ ≤ q * c i.castSucc := by
  classical
  have hne : T.Nonempty := ⟨a, hT.lower_mem⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  let e : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hn
  have he_mem (i : Fin (n + 1)) : e i ∈ T := T.orderEmbOfFin_mem hn i
  have hfirst : e 0 = a := by
    rw [show e 0 = T.min' hne by exact Finset.orderEmbOfFin_zero hn (by omega)]
    exact le_antisymm (T.min'_le _ hT.lower_mem) (hT.bounds _ (T.min'_mem hne)).1
  have hlast : e (Fin.last n) = b := by
    rw [show e (Fin.last n) = T.max' hne by
      simpa only [e, Nat.succ_eq_add_one, Nat.add_sub_cancel, Fin.last] using
        Finset.orderEmbOfFin_last hn (by omega)]
    exact le_antisymm (hT.bounds _ (T.max'_mem hne)).2 (T.le_max' _ hT.upper_mem)
  refine ⟨n, e, e.strictMono, hfirst, hlast, he_mem, ?_⟩
  intro i
  have hxlo := (hT.bounds _ (he_mem i.castSucc)).1
  have hxhi : e i.castSucc < b := by
    rw [← hlast]
    exact e.strictMono (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega)
  obtain ⟨y, hy, hxy, hyq⟩ := hT.next (e i.castSucc) hxlo hxhi
  let k : Fin (n + 1) := (T.orderIsoOfFin hn).symm ⟨y, hy⟩
  have hek : e k = y := by
    change ((T.orderIsoOfFin hn) ((T.orderIsoOfFin hn).symm ⟨y, hy⟩) : ℝ) = y
    simp
  have hik : i.castSucc < k := e.lt_iff_lt.mp (by simpa only [hek] using hxy)
  have his : i.succ ≤ k := by
    simp only [Fin.le_def, Fin.val_succ, Fin.lt_def, Fin.val_castSucc] at *
    omega
  exact (e.monotone his).trans (by simpa only [hek] using hyq)

/-- Finitely many closure points can be approximated simultaneously while
preserving order, a strict terminal target, and a slightly relaxed ratio.
The first point is kept exactly fixed in the original set. -/
theorem approximate_ordered_mesh {S : Set ℝ} {n : ℕ} (c : Fin (n + 1) → ℝ)
    (hmono : StrictMono c) {a β q q' : ℝ}
    (hfirst : c 0 = a) (ha : 0 < a) (haS : a ∈ S)
    (hlast : β < c (Fin.last n)) (hmem : ∀ i, c i ∈ closure S)
    (hratio : ∀ i : Fin n, c i.succ ≤ q * c i.castSucc) (hqq : q < q') :
    ∃ v : Fin (n + 1) → ℝ, StrictMono v ∧ v 0 = a ∧ β < v (Fin.last n) ∧
      (∀ i, v i ∈ S) ∧ ∀ i : Fin n, v i.succ < q' * v i.castSucc := by
  classical
  let A : Fin (n + 1) → Set ℝ := fun i => if i = 0 then {a} else S
  have hcA : c ∈ closure (Set.pi Set.univ A) := by
    apply mem_closure_pi.mpr
    intro i _
    by_cases hi : i = 0
    · subst i
      simp only [A, if_pos rfl, closure_singleton, mem_singleton_iff, hfirst]
    · simpa only [A, if_neg hi] using hmem i
  let U : Set (Fin (n + 1) → ℝ) := {v |
    (∀ i : Fin n, v i.castSucc < v i.succ) ∧ β < v (Fin.last n) ∧
      ∀ i : Fin n, v i.succ < q' * v i.castSucc}
  have hopen₁ : IsOpen {v : Fin (n + 1) → ℝ | ∀ i : Fin n, v i.castSucc < v i.succ} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply _) (continuous_apply _))
  have hopen₂ : IsOpen {v : Fin (n + 1) → ℝ | β < v (Fin.last n)} :=
    isOpen_lt continuous_const (continuous_apply _)
  have hopen₃ : IsOpen {v : Fin (n + 1) → ℝ | ∀ i : Fin n, v i.succ < q' * v i.castSucc} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply _)
      (continuous_const.mul (continuous_apply _)))
  have hopen : IsOpen U := hopen₁.inter (hopen₂.inter hopen₃)
  have hcU : c ∈ U := by
    refine ⟨Fin.strictMono_iff_lt_succ.mp hmono, hlast, ?_⟩
    intro i
    have hpos : 0 < c i.castSucc := ha.trans_le (by
      rw [← hfirst]
      exact hmono.monotone (Fin.zero_le _))
    exact (hratio i).trans_lt (mul_lt_mul_of_pos_right hqq hpos)
  obtain ⟨v, hvU, hvA⟩ := mem_closure_iff_nhds.mp hcA U (hopen.mem_nhds hcU)
  have hv0 : v 0 = a := by
    have h := hvA 0 (mem_univ _)
    simpa only [A, if_pos rfl, mem_singleton_iff] using h
  refine ⟨v, Fin.strictMono_iff_lt_succ.mpr hvU.1, hv0, hvU.2.1, ?_, hvU.2.2⟩
  intro i
  by_cases hi : i = 0
  · subst i
    simpa only [hv0] using haS
  · have h := hvA i (mem_univ _)
    simpa only [A, if_neg hi] using h

theorem IsMultiplicativeMesh.approximate {T : Finset ℝ} {S : Set ℝ} {a b β q q' : ℝ}
    (hT : IsMultiplicativeMesh T a b q) (hTS : ∀ x ∈ T, x ∈ closure S)
    (ha : 0 < a) (haS : a ∈ S) (hβ : β < b) (hqq : q < q') :
    ∃ n : ℕ, ∃ c : Fin (n + 1) → ℝ, StrictMono c ∧ c 0 = a ∧ β < c (Fin.last n) ∧
      (∀ i, c i ∈ S) ∧ ∀ i : Fin n, c i.succ < q' * c i.castSucc := by
  obtain ⟨n, c, hmono, hfirst, hlast, hmem, hratio⟩ := hT.ordered
  obtain ⟨v, hv⟩ := approximate_ordered_mesh c hmono hfirst ha haS
    (by simpa only [hlast] using hβ) (fun i => hTS _ (hmem i)) hratio hqq
  exact ⟨n, v, hv⟩

end SingleTuran
