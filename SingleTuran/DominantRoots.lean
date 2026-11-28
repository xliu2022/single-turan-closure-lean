/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.Dominant
public import SingleTuran.CountSets
public import SingleTuran.CountProfiles

/-! # Actual alignments of one or two exceptional roots

These lemmas produce product edges, so the erosion conditions are consequences
of the allowed-count hypothesis, not extra realizability assumptions.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem disjoint_matching_mergeable
    (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2)
    (pos : OneToken e g ↪ Fin r) (a : ∀ i, Fin r → V i)
    (hm : ∀ i k, g i (a i k) = 1 ↔
      ∃ v : {v : V i // v ∈ e i ∧ g i v = 1}, pos ⟨i, v⟩ = k)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (u v : OneToken e g) (huv : u.1 ≠ v.1) :
    MergeablePair f g a v.1 (pos u) (pos v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjoint_matching_row_indicator e g pos a hm f hbinary hxor]
    exact ite_eq_left (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  · rw [disjoint_matching_row_indicator e g pos a hm f hbinary hxor]
    exact ite_eq_left (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  · simpa [huv.symm] using disjoint_matching_token_labels e g pos a hm u v.1
  · simpa using disjoint_matching_token_labels e g pos a hm v v.1

theorem sum_two_of_zero_outside (a : ι → ℕ) (i j : ι) (hij : i ≠ j)
    (hzero : ∀ k, k ≠ i → k ≠ j → a k = 0) :
    (∑ k, a k) = a i + a j := by
  classical
  calc
    (∑ k, a k) = ∑ k ∈ ({i, j} : Finset ι), a k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hzero k hk.1 hk.2
    _ = a i + a j := Finset.sum_pair hij

theorem sum_three_of_zero_outside (a : ι → ℕ) (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hzero : ∀ l, l ≠ i → l ≠ j → l ≠ k → a l = 0) :
    (∑ l, a l) = a i + a j + a k := by
  classical
  calc
    (∑ l, a l) = ∑ l ∈ ({i, j, k} : Finset ι), a l := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact hzero l hl.1 hl.2.1 hl.2.2
    _ = a i + a j + a k := by simp [hij, hik, hjk, add_assoc]

theorem exists_oneToken_at (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2)
    (i : ι) (hi : 0 < ∑ v ∈ e i, (g i v).val) :
    ∃ t : OneToken e g, t.1 = i := by
  classical
  have hcard : 0 < Fintype.card {v : V i // v ∈ e i ∧ g i v = 1} := by
    rwa [← one_count_eq_card]
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hcard
  exact ⟨⟨i, v⟩, rfl⟩

theorem exists_two_oneTokens_at (e : ∀ i, Finset (V i)) (g : ∀ i, V i → ZMod 2)
    (i : ι) (hi : 2 ≤ ∑ v ∈ e i, (g i v).val) :
    ∃ u v : OneToken e g, u.1 = i ∧ v.1 = i ∧ u ≠ v := by
  classical
  obtain ⟨q⟩ : Nonempty (Fin 2 ↪ {v : V i // v ∈ e i ∧ g i v = 1}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← one_count_eq_card]
      exact hi)
  refine ⟨⟨i, q 0⟩, ⟨i, q 1⟩, rfl, rfl, ?_⟩
  intro h
  have hh : q 0 = q 1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (by decide : (0 : Fin 2) ≠ 1) (q.injective hh)

theorem one_merge_count_mem
    (H : ∀ i, RGraph r (V i)) (J : Set ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (a : ∀ i, Fin r → V i) (hinj : ∀ i, Function.Injective (a i))
    (hedge : ∀ i, Finset.univ.image (a i) ∈ (H i).edges)
    (i : ι) (u v : Fin r) (huv : u ≠ v)
    (hm : MergeablePair f g a i u v) :
    ((∑ k, f (edgeRow a k)) - 2) ∈ J := by
  classical
  let b := switchCoordinate a i u v
  have hi := switchCoordinate_injective a hinj i u v
  have he (j : ι) : Finset.univ.image (b j) ∈ (H j).edges := by
    dsimp [b]
    rw [switchCoordinate_image]
    exact hedge j
  have hallowed := hcounts _ (pi_edge_of_enumerations H b hi he)
  rw [sum_pi_enumeration f b hi] at hallowed
  have hd := merging_switch_decreases_count f hbinary g hxor a i u v huv
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  change (∑ k, f (edgeRow b k)) + 2 = ∑ k, f (edgeRow a k) at hd
  have heq : (∑ k, f (edgeRow a k)) - 2 = ∑ k, f (edgeRow b k) := by omega
  rw [heq]
  exact hallowed

theorem sparse_tuple_one_pair_counts
    (H : ∀ i, RGraph r (V i)) (J : Set ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (e : ∀ i, Finset (V i)) (he : ∀ i, e i ∈ (H i).edges)
    (hsize : (∑ i, ∑ v ∈ e i, (g i v).val) ≤ r)
    (u v : OneToken e g) (huv : u.1 ≠ v.1) :
    (∑ i, ∑ v ∈ e i, (g i v).val) ∈ J ∧
      ((∑ i, ∑ v ∈ e i, (g i v).val) - 2) ∈ J := by
  classical
  refine ⟨sparse_tuple_count_mem H J f hbinary g hxor hcounts e he hsize, ?_⟩
  obtain ⟨pos, a, hi, ha, hm⟩ := exists_disjoint_ones_enumerations H e he g hsize
  have hne : pos u ≠ pos v := by
    intro hh
    exact huv (congrArg Sigma.fst (pos.injective hh))
  have hmerge := disjoint_matching_mergeable e g pos a hm f hbinary hxor u v huv
  have hallowed := one_merge_count_mem H J f hbinary g hxor hcounts
    a hi (fun i => ha i ▸ he i) v.1 (pos u) (pos v) hne hmerge
  rwa [disjoint_matching_row_count e g pos a hm f hbinary hxor] at hallowed

theorem sparse_tuple_two_pair_counts
    (H : ∀ i, RGraph r (V i)) (J : Set ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (e : ∀ i, Finset (V i)) (he : ∀ i, e i ∈ (H i).edges)
    (hsize : (∑ i, ∑ v ∈ e i, (g i v).val) ≤ r)
    (u₀ u₁ v₀ v₁ : OneToken e g)
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hc₀ : u₀.1 ≠ v₀.1) (hc₁ : u₁.1 ≠ v₁.1)
    (hx₀ : u₀ ≠ v₁) (hx₁ : u₁ ≠ v₀) :
    (∑ i, ∑ v ∈ e i, (g i v).val) ∈ J ∧
      ((∑ i, ∑ v ∈ e i, (g i v).val) - 2) ∈ J ∧
      ((∑ i, ∑ v ∈ e i, (g i v).val) - 4) ∈ J := by
  classical
  obtain ⟨h₀, h₁⟩ := sparse_tuple_one_pair_counts H J f hbinary g hxor hcounts
    e he hsize u₀ v₀ hc₀
  refine ⟨h₀, h₁, ?_⟩
  obtain ⟨pos, a, hi, ha, hm⟩ := exists_disjoint_ones_enumerations H e he g hsize
  have hne₀ : pos u₀ ≠ pos v₀ := fun hh => hc₀ (congrArg Sigma.fst (pos.injective hh))
  have hne₁ : pos u₁ ≠ pos v₁ := fun hh => hc₁ (congrArg Sigma.fst (pos.injective hh))
  have hm₀ := disjoint_matching_mergeable e g pos a hm f hbinary hxor u₀ v₀ hc₀
  have hm₁ := disjoint_matching_mergeable e g pos a hm f hbinary hxor u₁ v₁ hc₁
  let b := switchCoordinate a v₀.1 (pos u₀) (pos v₀)
  have hb := switchCoordinate_injective a hi v₀.1 (pos u₀) (pos v₀)
  have heB (i : ι) : Finset.univ.image (b i) ∈ (H i).edges := by
    dsimp [b]
    rw [switchCoordinate_image]
    exact ha i ▸ he i
  have hmB : MergeablePair f g b v₁.1 (pos u₁) (pos v₁) :=
    mergeablePair_preserved f g a v₁.1 v₀.1 (pos u₁) (pos v₁) (pos u₀) (pos v₀)
      (fun hh => hu (pos.injective hh).symm)
      (fun hh => hx₁ (pos.injective hh))
      (fun hh => hx₀ (pos.injective hh).symm)
      (fun hh => hv (pos.injective hh).symm) hm₁
  have hallowed := one_merge_count_mem H J f hbinary g hxor hcounts
    b hb heB v₁.1 (pos u₁) (pos v₁) hne₁ hmB
  have hd := merging_switch_decreases_count f hbinary g hxor a
    v₀.1 (pos u₀) (pos v₀) hne₀ hm₀.1 hm₀.2.1 hm₀.2.2.1 hm₀.2.2.2
  rw [disjoint_matching_row_count e g pos a hm f hbinary hxor] at hd
  change (∑ k, f (edgeRow b k)) + 2 = ∑ i, ∑ v ∈ e i, (g i v).val at hd
  have heq : ((∑ i, ∑ v ∈ e i, (g i v).val) - 4) =
      ((∑ k, f (edgeRow b k)) - 2) := by omega
  rwa [heq]

theorem one_root_tuple_forces_erosion
    (H : ∀ i, RGraph r (V i)) (J : Finset ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (e : ∀ i, Finset (V i)) (he : ∀ i, e i ∈ (H i).edges)
    (h j : ι) (hhj : h ≠ j)
    (hroot : (∑ v ∈ e j, (g j v).val) = 1)
    (hzero : ∀ i, i ≠ h → i ≠ j → (∑ v ∈ e i, (g i v).val) = 0)
    (hpos : 1 ≤ ∑ v ∈ e h, (g h v).val)
    (hspace : (∑ v ∈ e h, (g h v).val) + 1 ≤ r) :
    (∑ v ∈ e h, (g h v).val) ∈ erosionOne J := by
  have htotal : (∑ i, ∑ v ∈ e i, (g i v).val) =
      (∑ v ∈ e h, (g h v).val) + 1 := by
    rw [sum_two_of_zero_outside (fun i => ∑ v ∈ e i, (g i v).val) h j hhj hzero, hroot]
  obtain ⟨u, hu⟩ := exists_oneToken_at e g h hpos
  obtain ⟨v, hv⟩ := exists_oneToken_at e g j (by omega)
  have hc : u.1 ≠ v.1 := by simpa only [hu, hv] using hhj
  obtain ⟨hplus, hminus⟩ := sparse_tuple_one_pair_counts H (↑J) f hbinary g hxor
    hcounts e he (by omega) u v hc
  rw [htotal] at hplus hminus
  have hsub : (∑ v ∈ e h, (g h v).val) + 1 - 2 =
      (∑ v ∈ e h, (g h v).val) - 1 := by omega
  rw [hsub] at hminus
  exact mem_erosionOne.mpr ⟨hpos, hminus, hplus⟩

theorem two_root_tuple_forces_erosion
    (H : ∀ i, RGraph r (V i)) (J : Finset ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (e : ∀ i, Finset (V i)) (he : ∀ i, e i ∈ (H i).edges)
    (h j k : ι) (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k)
    (hrootj : (∑ v ∈ e j, (g j v).val) = 1)
    (hrootk : (∑ v ∈ e k, (g k v).val) = 1)
    (hzero : ∀ i, i ≠ h → i ≠ j → i ≠ k → (∑ v ∈ e i, (g i v).val) = 0)
    (hpos : 2 ≤ ∑ v ∈ e h, (g h v).val)
    (hspace : (∑ v ∈ e h, (g h v).val) + 2 ≤ r) :
    (∑ v ∈ e h, (g h v).val) ∈ erosionTwo J := by
  have htotal : (∑ i, ∑ v ∈ e i, (g i v).val) =
      (∑ v ∈ e h, (g h v).val) + 2 := by
    rw [sum_three_of_zero_outside (fun i => ∑ v ∈ e i, (g i v).val)
      h j k hhj hhk hjk hzero, hrootj, hrootk]
  obtain ⟨u₀, u₁, hu₀, hu₁, hu⟩ := exists_two_oneTokens_at e g h hpos
  obtain ⟨v₀, hv₀⟩ := exists_oneToken_at e g j (by omega)
  obtain ⟨v₁, hv₁⟩ := exists_oneToken_at e g k (by omega)
  have hv : v₀ ≠ v₁ := by intro heq; exact hjk (hv₀.symm.trans ((congrArg Sigma.fst heq).trans hv₁))
  have hc₀ : u₀.1 ≠ v₀.1 := by simpa only [hu₀, hv₀] using hhj
  have hc₁ : u₁.1 ≠ v₁.1 := by simpa only [hu₁, hv₁] using hhk
  have hx₀ : u₀ ≠ v₁ := by intro heq; exact hhk (hu₀.symm.trans ((congrArg Sigma.fst heq).trans hv₁))
  have hx₁ : u₁ ≠ v₀ := by intro heq; exact hhj (hu₁.symm.trans ((congrArg Sigma.fst heq).trans hv₀))
  obtain ⟨hplus, hmid, hminus⟩ := sparse_tuple_two_pair_counts H (↑J) f hbinary g hxor
    hcounts e he (by omega) u₀ u₁ v₀ v₁ hu hv hc₀ hc₁ hx₀ hx₁
  rw [htotal] at hplus hmid hminus
  have hsub : (∑ v ∈ e h, (g h v).val) + 2 - 4 =
      (∑ v ∈ e h, (g h v).val) - 2 := by omega
  rw [hsub] at hminus
  rw [Nat.add_sub_cancel] at hmid
  exact mem_erosionTwo.mpr ⟨hpos, hminus, hmid, hplus⟩

theorem card_inter_ones_eq_sum (e : Finset (V i)) (g : V i → ZMod 2) :
    (e ∩ Finset.univ.filter (fun v => g v = 1)).card = ∑ v ∈ e, (g v).val := by
  classical
  rw [one_count_eq_card, Fintype.card_subtype]
  congr 1
  ext v
  simp

theorem lagrangian_le_kappa_of_zmod_counts
    (H : RGraph r (V i)) (g : V i → ZMod 2) (J : Finset ℕ)
    (hcounts : ∀ e ∈ H.edges, (∑ v ∈ e, (g v).val) ∈ J)
    (hJ : ∀ d ∈ J, d ≤ r) : H.lagrangian ≤ kappa r J := by
  classical
  apply lagrangian_le_kappa H (Finset.univ.filter (fun v => g v = 1)) J
    (hJ := hJ)
  intro e he
  rw [card_inter_ones_eq_sum]
  exact hcounts e he

theorem one_root_factor_lagrangian_bound
    (H : ∀ i, RGraph r (V i)) (hne : ∀ i, (H i).edges.Nonempty) (J : Finset ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (h j : ι) (hhj : h ≠ j)
    (hroot : ∀ e ∈ (H j).edges, (∑ v ∈ e, (g j v).val) = 1)
    (hzero : ∀ i, i ≠ h → i ≠ j → ∀ e ∈ (H i).edges,
      (∑ v ∈ e, (g i v).val) = 0)
    (hdom : ∀ e ∈ (H h).edges, 1 ≤ (∑ v ∈ e, (g h v).val) ∧
      (∑ v ∈ e, (g h v).val) + 1 ≤ r)
    (hJ : ∀ d ∈ erosionOne J, d ≤ r) :
    (H h).lagrangian ≤ kappa r (erosionOne J) := by
  classical
  apply lagrangian_le_kappa_of_zmod_counts (H h) (g h) (erosionOne J) (hJ := hJ)
  intro a ha
  let base := fun i => (hne i).choose
  let e := Function.update base h a
  have he (i : ι) : e i ∈ (H i).edges := by
    by_cases hih : i = h
    · subst i; simpa [e] using ha
    · simpa [e, Function.update_of_ne hih, base] using (hne i).choose_spec
  have hh := one_root_tuple_forces_erosion H J f hbinary g hxor hcounts e he h j hhj
    (hroot _ (he j)) (fun i hih hij => hzero i hih hij _ (he i))
    (hdom _ (he h)).1 (hdom _ (he h)).2
  simpa [e] using hh

theorem two_root_factor_lagrangian_bound
    (H : ∀ i, RGraph r (V i)) (hne : ∀ i, (H i).edges.Nonempty) (J : Finset ℕ)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (g : ∀ i, V i → ZMod 2)
    (hxor : ∀ x, (f x : ZMod 2) = ∑ i, g i (x i))
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (h j k : ι) (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k)
    (hrootj : ∀ e ∈ (H j).edges, (∑ v ∈ e, (g j v).val) = 1)
    (hrootk : ∀ e ∈ (H k).edges, (∑ v ∈ e, (g k v).val) = 1)
    (hzero : ∀ i, i ≠ h → i ≠ j → i ≠ k → ∀ e ∈ (H i).edges,
      (∑ v ∈ e, (g i v).val) = 0)
    (hdom : ∀ e ∈ (H h).edges, 2 ≤ (∑ v ∈ e, (g h v).val) ∧
      (∑ v ∈ e, (g h v).val) + 2 ≤ r)
    (hJ : ∀ d ∈ erosionTwo J, d ≤ r) :
    (H h).lagrangian ≤ kappa r (erosionTwo J) := by
  classical
  apply lagrangian_le_kappa_of_zmod_counts (H h) (g h) (erosionTwo J) (hJ := hJ)
  intro a ha
  let base := fun i => (hne i).choose
  let e := Function.update base h a
  have he (i : ι) : e i ∈ (H i).edges := by
    by_cases hih : i = h
    · subst i; simpa [e] using ha
    · simpa [e, Function.update_of_ne hih, base] using (hne i).choose_spec
  have hh := two_root_tuple_forces_erosion H J f hbinary g hxor hcounts e he h j k
    hhj hhk hjk (hrootj _ (he j)) (hrootk _ (he k))
    (fun i hih hij hik => hzero i hih hij hik _ (he i))
    (hdom _ (he h)).1 (hdom _ (he h)).2
  simpa [e] using hh

end SingleTuran
