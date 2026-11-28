/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Minimal optimal supports

The proof of two-coverage uses an explicit weight merge, with no differentiability
or unproved optimization principle. This is the support lemma in Lemma 2.1.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices assigned strictly positive weight. -/
noncomputable def weightSupport (x : V → ℝ) : Finset V := Finset.univ.filter (fun v => 0 < x v)

omit [DecidableEq V] in
@[simp] theorem mem_weightSupport {x : V → ℝ} {v : V} :
    v ∈ weightSupport x ↔ 0 < x v := by simp [weightSupport]

def IsOptimal (H : RGraph r V) (x : V → ℝ) : Prop :=
  x ∈ probabilitySimplex V ∧ H.polynomial x = H.lagrangian

/-- An optimal vector with as few positive coordinates as possible. -/
def IsMinimalOptimal (H : RGraph r V) (x : V → ℝ) : Prop :=
  H.IsOptimal x ∧ ∀ y, H.IsOptimal y → (weightSupport x).card ≤ (weightSupport y).card

theorem exists_minimal_optimal [Nonempty V] (H : RGraph r V) :
    ∃ x, H.IsMinimalOptimal x := by
  classical
  have hex : ∃ n : ℕ, ∃ x, H.IsOptimal x ∧ (weightSupport x).card = n := by
    obtain ⟨x, hx, hopt⟩ := H.exists_optimal
    exact ⟨_, x, ⟨hx, hopt⟩, rfl⟩
  obtain ⟨x, hx, hcard⟩ := Nat.find_spec hex
  refine ⟨x, hx, ?_⟩
  intro y hy
  rw [hcard]
  exact Nat.find_min' hex ⟨y, hy, rfl⟩

/-- Move the mass at `v` into `u`. -/
def mergeWeight (x : V → ℝ) (u v : V) : V → ℝ :=
  fun z => if z = u then x u + x v else if z = v then 0 else x z

omit [Fintype V] in
@[simp] theorem mergeWeight_self (x : V → ℝ) (u v : V) :
    mergeWeight x u v u = x u + x v := by simp [mergeWeight]

omit [Fintype V] in
@[simp] theorem mergeWeight_target (x : V → ℝ) {u v : V} (huv : u ≠ v) :
    mergeWeight x u v v = 0 := by simp [mergeWeight, huv.symm]

omit [Fintype V] in
theorem mergeWeight_of_ne (x : V → ℝ) {u v z : V} (hzu : z ≠ u) (hzv : z ≠ v) :
    mergeWeight x u v z = x z := by simp [mergeWeight, hzu, hzv]

theorem mergeWeight_mem_simplex {x : V → ℝ} (hx : x ∈ probabilitySimplex V)
    {u v : V} (huv : u ≠ v) : mergeWeight x u v ∈ probabilitySimplex V := by
  constructor
  · intro z
    simp only [mergeWeight]
    split_ifs
    · exact add_nonneg (hx.1 u) (hx.1 v)
    · exact le_rfl
    · exact hx.1 z
  · have hfun : mergeWeight x u v = fun z =>
        x z + (if z = u then x v else 0) - (if z = v then x v else 0) := by
      funext z
      by_cases hzu : z = u
      · subst z
        simp [mergeWeight, huv]
      · by_cases hzv : z = v
        · subst z
          simp [mergeWeight, huv.symm]
        · simp [mergeWeight, hzu, hzv]
    rw [hfun]
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hx.2]

theorem card_support_merge_lt {x : V → ℝ} {u v : V} (huv : u ≠ v)
    (hu : 0 < x u) (hv : 0 < x v) :
    (weightSupport (mergeWeight x u v)).card < (weightSupport x).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    apply mem_weightSupport.mpr
    have hpos := mem_weightSupport.mp hz
    by_cases hzu : z = u
    · simpa [hzu] using hu
    · by_cases hzv : z = v
      · subst z
        simp [mergeWeight, huv.symm] at hpos
      · simpa [mergeWeight, hzu, hzv] using hpos
  · intro heq
    have hv' : v ∈ weightSupport (mergeWeight x u v) :=
      heq ▸ mem_weightSupport.mpr hv
    simp [mergeWeight, huv.symm] at hv'

/-- The coefficient of the vertex variable before normalization by `r!`. -/
def vertexCoefficient (H : RGraph r V) (x : V → ℝ) (u : V) : ℝ :=
  ∑ e ∈ H.edges, if u ∈ e then ∏ z ∈ e.erase u, x z else 0

omit [Fintype V] in
private theorem prod_mergeWeight {x : V → ℝ} {u v : V} (huv : u ≠ v)
    {e : Finset V} (he : ¬ (u ∈ e ∧ v ∈ e)) :
    (∏ z ∈ e, mergeWeight x u v z) = (∏ z ∈ e, x z) + x v *
      ((if u ∈ e then ∏ z ∈ e.erase u, x z else 0) -
       (if v ∈ e then ∏ z ∈ e.erase v, x z else 0)) := by
  by_cases hu : u ∈ e
  · have hv : v ∉ e := fun hv => he ⟨hu, hv⟩
    have hprod : (∏ z ∈ e.erase u, mergeWeight x u v z) = ∏ z ∈ e.erase u, x z := by
      apply Finset.prod_congr rfl
      intro z hz
      apply mergeWeight_of_ne
      · exact (Finset.mem_erase.mp hz).1
      · intro h
        subst z
        exact hv (Finset.mem_of_mem_erase hz)
    rw [← Finset.mul_prod_erase e (mergeWeight x u v) hu,
      ← Finset.mul_prod_erase e x hu, mergeWeight_self, hprod]
    simp only [hu, hv, ite_true, ite_false, sub_zero]
    ring
  · by_cases hv : v ∈ e
    · rw [Finset.prod_eq_zero hv (mergeWeight_target x huv)]
      rw [← Finset.mul_prod_erase e x hv]
      simp [hu, hv]
    · have hprod : (∏ z ∈ e, mergeWeight x u v z) = ∏ z ∈ e, x z := by
        apply Finset.prod_congr rfl
        intro z hz
        apply mergeWeight_of_ne
        · intro h; subst z; exact hu hz
        · intro h; subst z; exact hv hz
      simp [hu, hv, hprod]

omit [Fintype V] in
/-- When no edge contains both vertices, the change under merging is linear. -/
theorem polynomial_mergeWeight (H : RGraph r V) (x : V → ℝ) {u v : V} (huv : u ≠ v)
    (hpair : ∀ e ∈ H.edges, ¬ (u ∈ e ∧ v ∈ e)) :
    H.polynomial (mergeWeight x u v) = H.polynomial x + (r.factorial : ℝ) * x v *
      (H.vertexCoefficient x u - H.vertexCoefficient x v) := by
  unfold polynomial vertexCoefficient
  rw [Finset.sum_congr rfl (fun e he => prod_mergeWeight huv (hpair e he))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- The positive support of a minimal optimal vector is pair-covered. -/
theorem IsMinimalOptimal.pair_covered {H : RGraph r V} {x : V → ℝ}
    (hx : H.IsMinimalOptimal x) {u v : V} (hu : 0 < x u) (hv : 0 < x v) (huv : u ≠ v) :
    ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := by
  by_contra h
  have hpair : ∀ e ∈ H.edges, ¬ (u ∈ e ∧ v ∈ e) := by
    intro e he hboth
    exact h ⟨e, he, hboth⟩
  have impossible (a b : V) (hab : a ≠ b) (ha : 0 < x a) (hb : 0 < x b)
      (hpair' : ∀ e ∈ H.edges, ¬ (a ∈ e ∧ b ∈ e))
      (hc : H.vertexCoefficient x b ≤ H.vertexCoefficient x a) : False := by
    have hmem := mergeWeight_mem_simplex hx.1.1 hab
    have hge : H.polynomial x ≤ H.polynomial (mergeWeight x a b) := by
      rw [H.polynomial_mergeWeight x hab hpair']
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb.le)
        (sub_nonneg.mpr hc))
    have hopt : H.IsOptimal (mergeWeight x a b) := by
      refine ⟨hmem, le_antisymm (H.polynomial_le_lagrangian hmem) ?_⟩
      rwa [hx.1.2] at hge
    have hc' := hx.2 _ hopt
    exact (Nat.not_le_of_gt (card_support_merge_lt hab ha hb)) hc'
  rcases le_total (H.vertexCoefficient x v) (H.vertexCoefficient x u) with hc | hc
  · exact impossible u v huv hu hv hpair hc
  · apply impossible v u huv.symm hv hu _ hc
    intro e he hboth
    exact hpair e he hboth.symm

/-- Edges outside the positive support have zero monomial. -/
theorem polynomial_induce_weightSupport (H : RGraph r V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) : (H.induce (weightSupport x)).polynomial x = H.polynomial x := by
  unfold polynomial induce
  congr 1
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hnot
  have hsub : ¬ e ⊆ weightSupport x := by
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨he, h⟩)
  obtain ⟨v, hv, hvnot⟩ := Finset.not_subset.mp hsub
  apply Finset.prod_eq_zero hv
  have hn : ¬ 0 < x v := by simpa using hvnot
  exact le_antisymm (le_of_not_gt hn) (hx v)

/-- Passing to the positive support of an optimum leaves the maximum unchanged. -/
theorem IsOptimal.lagrangian_induce_weightSupport {H : RGraph r V} {x : V → ℝ}
    (hx : H.IsOptimal x) : (H.induce (weightSupport x)).lagrangian = H.lagrangian := by
  apply le_antisymm
  · exact lagrangian_mono (Finset.filter_subset _ _)
  · calc
      H.lagrangian = H.polynomial x := hx.2.symm
      _ = (H.induce (weightSupport x)).polynomial x :=
        (H.polynomial_induce_weightSupport hx.1.1).symm
      _ ≤ (H.induce (weightSupport x)).lagrangian := polynomial_le_lagrangian _ hx.1

theorem IsMinimalOptimal.induce_weightSupport {H : RGraph r V} {x : V → ℝ}
    (hx : H.IsMinimalOptimal x) : (H.induce (weightSupport x)).IsMinimalOptimal x := by
  have hLag := hx.1.lagrangian_induce_weightSupport
  refine ⟨⟨hx.1.1, ?_⟩, ?_⟩
  · rw [H.polynomial_induce_weightSupport hx.1.1.1, hLag, hx.1.2]
  · intro y hy
    apply hx.2 y
    refine ⟨hy.1, le_antisymm (H.polynomial_le_lagrangian hy.1) ?_⟩
    calc
      H.lagrangian = (H.induce (weightSupport x)).lagrangian := hLag.symm
      _ = (H.induce (weightSupport x)).polynomial y := hy.2.symm
      _ ≤ H.polynomial y := polynomial_mono (Finset.filter_subset _ _) hy.1.1

/-- Every pair in the minimal positive support lies in an edge entirely within
that support, not merely an edge of the ambient hypergraph. -/
theorem IsMinimalOptimal.pair_covered_within_support {H : RGraph r V} {x : V → ℝ}
    (hx : H.IsMinimalOptimal x) {u v : V} (hu : 0 < x u) (hv : 0 < x v) (huv : u ≠ v) :
    ∃ e ∈ H.edges, e ⊆ weightSupport x ∧ u ∈ e ∧ v ∈ e := by
  obtain ⟨e, he, hu', hv'⟩ := hx.induce_weightSupport.pair_covered hu hv huv
  exact ⟨e, (mem_induce.mp he).1, (mem_induce.mp he).2, hu', hv'⟩

/-- The actual hypergraph on the positive support is two-covered. -/
theorem IsMinimalOptimal.restrict_twoCovered {H : RGraph r V} {x : V → ℝ}
    (hx : H.IsMinimalOptimal x) : (H.restrict (weightSupport x)).TwoCovered := by
  intro u v huv
  have hne : u.val ≠ v.val := fun h => huv (Subtype.ext h)
  obtain ⟨e, he, hsub, hu, hv⟩ := hx.pair_covered_within_support
    (mem_weightSupport.mp u.property) (mem_weightSupport.mp v.property) hne
  let E : Finset (weightSupport x) := Finset.univ.filter (fun z => z.val ∈ e)
  have himage : E.image Subtype.val = e := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hw).2
    · intro hz
      exact Finset.mem_image.mpr ⟨⟨z, hsub hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  refine ⟨E, mem_restrict.mpr (himage ▸ he), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩

section Homomorphism

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- A homomorphism is injective on a minimal optimal support. -/
theorem Hom.injOn_minimal_optimal {H : RGraph r V} {K : RGraph r W}
    (f : Hom H K) {x : V → ℝ} (hx : H.IsMinimalOptimal x) :
    Set.InjOn f (weightSupport x : Set V) := by
  intro u hu v hv huv
  by_contra hne
  obtain ⟨e, he, hu', hv'⟩ := hx.pair_covered
    (mem_weightSupport.mp hu) (mem_weightSupport.mp hv) hne
  exact hne (f.injOn_edge he hu' hv' huv)

omit [Fintype W] [DecidableEq V] in
theorem pushWeight_apply_of_injOn_support {f : V → W} {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hf : Set.InjOn f (weightSupport x : Set V))
    {v : V} (hv : v ∈ weightSupport x) : pushWeight f x (f v) = x v := by
  unfold pushWeight
  apply Finset.sum_eq_single_of_mem (s := Finset.univ.filter (fun u => f u = f v))
    (f := x) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  intro u hu hne
  have hfu := (Finset.mem_filter.mp hu).2
  have hnot : ¬ 0 < x u := by
    intro hpos
    exact hne (hf (mem_weightSupport.mpr hpos) hv hfu)
  exact le_antisymm (le_of_not_gt hnot) (hx u)

omit [Fintype W] in
/-- The minimum-support argument reduces homomorphism monotonicity to an
injective relabeling of the positive-support edges. -/
theorem Hom.polynomial_le_pushWeight_of_minimal_optimal {H : RGraph r V} {K : RGraph r W}
    (f : Hom H K) {x : V → ℝ} (hx : H.IsMinimalOptimal x) :
    H.polynomial x ≤ K.polynomial (pushWeight f x) := by
  let S := weightSupport x
  let E := (H.induce S).edges
  let y := pushWeight f x
  have hf : Set.InjOn f (S : Set V) := f.injOn_minimal_optimal hx
  have hy : ∀ w, 0 ≤ y w := pushWeight_nonneg f hx.1.1.1
  have hcoord : ∀ v ∈ S, y (f v) = x v := fun v hv =>
    pushWeight_apply_of_injOn_support hx.1.1.1 hf hv
  have hmaps : E.image (fun e => e.image f) ⊆ K.edges := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact f.map_mem (mem_induce.mp he).1
  have hinj : ∀ e ∈ E, ∀ e' ∈ E, e.image f = e'.image f → e = e' := by
    intro e he e' he' heq
    have hs := (mem_induce.mp he).2
    have hs' := (mem_induce.mp he').2
    ext v
    constructor
    · intro hv
      have him : f v ∈ e'.image f := heq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp him
      have huv' := hf (hs' hu) (hs hv) huv
      simpa [huv'] using hu
    · intro hv
      have him : f v ∈ e.image f := heq.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp him
      have huv' := hf (hs hu) (hs' hv) huv
      simpa [huv'] using hu
  have hsum : (∑ e ∈ E, ∏ v ∈ e, x v) =
      ∑ a ∈ E.image (fun e => e.image f), ∏ w ∈ a, y w := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.prod_image (f.injOn_edge (mem_induce.mp he).1)]
    apply Finset.prod_congr rfl
    intro v hv
    exact (hcoord v ((mem_induce.mp he).2 hv)).symm
  calc
    H.polynomial x = (H.induce S).polynomial x :=
      (H.polynomial_induce_weightSupport hx.1.1.1).symm
    _ = (r.factorial : ℝ) * ∑ a ∈ E.image (fun e => e.image f), ∏ w ∈ a, y w :=
      congrArg (fun z => (r.factorial : ℝ) * z) hsum
    _ ≤ K.polynomial y := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps
        (by intro a _ _; exact Finset.prod_nonneg fun w _ => hy w)

/-- Homomorphisms cannot decrease the normalized Lagrangian (Lemma 2.1). -/
theorem Hom.lagrangian_le {H : RGraph r V} {K : RGraph r W} (f : Hom H K) :
    H.lagrangian ≤ K.lagrangian := by
  cases isEmpty_or_nonempty V
  · simpa using K.lagrangian_nonneg
  · obtain ⟨x, hx⟩ := H.exists_minimal_optimal
    calc
      H.lagrangian = H.polynomial x := hx.1.2.symm
      _ ≤ K.polynomial (pushWeight f x) := f.polynomial_le_pushWeight_of_minimal_optimal hx
      _ ≤ K.lagrangian := K.polynomial_le_lagrangian (pushWeight_mem_simplex f hx.1.1)

end Homomorphism

/-- Restricting the vertex type or keeping isolated ambient vertices has the
same Lagrangian as long as the retained vertex set is nonempty. -/
theorem lagrangian_restrict_eq_induce (H : RGraph r V) (s : Finset V) (hs : s.Nonempty) :
    (H.restrict s).lagrangian = (H.induce s).lagrangian :=
  le_antisymm (H.restrictToInduce s).lagrangian_le (H.induceToRestrict s hs).lagrangian_le

omit [DecidableEq V] in
theorem weightSupport_nonempty {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    (weightSupport x).Nonempty := by
  by_contra h
  have hz : ∀ v, x v = 0 := by
    intro v
    apply le_antisymm _ (hx.1 v)
    apply le_of_not_gt
    intro hv
    exact h ⟨v, mem_weightSupport.mpr hv⟩
  have hh := hx.2
  simp [hz] at hh

/-- This is the minimum optimal support assertion of Lemma 2.1, with the vertex
type restricted to the support itself. -/
theorem IsMinimalOptimal.restrict_lagrangian {H : RGraph r V} {x : V → ℝ}
    (hx : H.IsMinimalOptimal x) : (H.restrict (weightSupport x)).lagrangian = H.lagrangian := by
  rw [lagrangian_restrict_eq_induce H _ (weightSupport_nonempty hx.1.1)]
  exact hx.1.lagrangian_induce_weightSupport

theorem IsMinimalOptimal.restrict_noIsolatedVertices {H : RGraph r V} {x : V → ℝ}
    (hx : H.IsMinimalOptimal x) (hr : 2 ≤ r) (hpos : 0 < H.lagrangian) :
    (H.restrict (weightSupport x)).NoIsolatedVertices := by
  have hpos' : 0 < (H.restrict (weightSupport x)).lagrangian := by
    rwa [hx.restrict_lagrangian]
  have hcard := card_le_of_edge (edges_nonempty_of_lagrangian_pos _ hpos')
  have htwo : 1 < Fintype.card (weightSupport x) := by
    rw [Fintype.card_coe]
    omega
  let : Nontrivial (weightSupport x) := Fintype.one_lt_card_iff_nontrivial.mp htwo
  exact hx.restrict_twoCovered.noIsolatedVertices

end SingleSpectrum.RGraph
