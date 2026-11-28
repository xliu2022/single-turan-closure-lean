/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.DominantRoots
public import SingleTuran.ZeroTwo
public import SingleSpectrum.Lagrangian.Support

/-! # Removing even minor factors without lowering their Lagrangians -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

noncomputable def restrictPiInclusion
    (H : ∀ i, RGraph r (V i)) (S : ∀ i, Finset (V i)) :
    Hom (pi (fun i => (H i).restrict (S i))) (pi H) :=
  piLift (fun i => ((H i).restrictEmbedding (S i)).toHom.comp
    (piProjection (fun i => (H i).restrict (S i)) i))

@[simp] theorem restrictPiInclusion_apply
    (H : ∀ i, RGraph r (V i)) (S : ∀ i, Finset (V i))
    (x : ∀ i, S i) (i : ι) : restrictPiInclusion H S x i = (x i).val := rfl

theorem restrictPiInclusion_injective
    (H : ∀ i, RGraph r (V i)) (S : ∀ i, Finset (V i)) :
    Function.Injective (restrictPiInclusion H S) := by
  intro x y hxy
  funext i
  exact Subtype.ext (congrFun hxy i)

theorem positive_induce_support_nonempty (H : RGraph r (V i))
    (S : Finset (V i)) (hr : 0 < r) (hpos : 0 < (H.induce S).lagrangian) :
    S.Nonempty := by
  obtain ⟨e, he⟩ := edges_nonempty_of_lagrangian_pos (H.induce S) hpos
  have hc : 0 < e.card := by rw [(H.induce S).uniform e he]; exact hr
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hc
  exact ⟨v, (mem_induce.mp he).2 hv⟩

theorem lagrangian_restrict_univ_of_pos (H : RGraph r (V i)) (hr : 0 < r)
    (hpos : 0 < H.lagrangian) :
    (H.restrict Finset.univ).lagrangian = H.lagrangian := by
  have hu : H.induce Finset.univ = H := by ext e; simp
  have hne : (Finset.univ : Finset (V i)).Nonempty :=
    positive_induce_support_nonempty H Finset.univ hr (by rw [hu]; exact hpos)
  rw [lagrangian_restrict_eq_induce H Finset.univ hne, hu]

theorem root_labels_count_one
    (H : RGraph r (V i)) (g : V i → ZMod 2) (root : V i)
    (hroot : g root = 1) (hother : ∀ v, v ≠ root → g v = 0)
    (huniversal : ∀ e ∈ H.edges, root ∈ e) :
    ∀ e ∈ H.edges, (∑ v ∈ e, (g v).val) = 1 := by
  intro e he
  rw [Finset.sum_eq_single root]
  · rw [hroot]
    decide
  · intro v _ hv
    simp [hother v hv]
  · intro hr
    exact False.elim (hr (huniversal e he))

/-- Each even minor can be restricted to its zero vertices without changing
its Lagrangian. The remaining minor factors have edge count exactly one.
The dominant factor is retained in full. -/
theorem restrict_even_minor_factors
    (H : ∀ i, RGraph r (V i)) (g : ∀ i, V i → ZMod 2) (h : ι)
    (hr : 4 ≤ r) (z : ℝ) (hz : 0 ≤ z) (hhigh : ∀ i, z < (H i).lagrangian)
    (hthreshold : IsZeroTwoThreshold r z)
    (hminor : ∀ i, i ≠ h →
      (∀ e ∈ (H i).edges, (∑ v ∈ e, (g i v).val) = 0 ∨
        (∑ v ∈ e, (g i v).val) = 2) ∨
      (∀ e ∈ (H i).edges, (∑ v ∈ e, (g i v).val) = 1)) :
    ∃ S : ∀ i, Finset (V i),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, ((H i).restrict (S i)).lagrangian = (H i).lagrangian) ∧
      S h = Finset.univ ∧
      (∀ i, i ≠ h →
        (∀ v : S i, g i v.val = 0) ∨
        (∀ e ∈ ((H i).restrict (S i)).edges, (∑ v ∈ e, (g i v.val).val) = 1)) := by
  classical
  have hchoose (i : ι) : ∃ S : Finset (V i), S.Nonempty ∧
      ((H i).restrict S).lagrangian = (H i).lagrangian ∧
      (i = h → S = Finset.univ) ∧
      (i ≠ h → (∀ v : S, g i v.val = 0) ∨
        (∀ e ∈ ((H i).restrict S).edges, (∑ v ∈ e, (g i v.val).val) = 1)) := by
    have hpos : 0 < (H i).lagrangian := hz.trans_lt (hhigh i)
    have hu : (H i).induce Finset.univ = H i := by ext e; simp
    have hneU : (Finset.univ : Finset (V i)).Nonempty :=
      positive_induce_support_nonempty (H i) Finset.univ (by omega) (by rw [hu]; exact hpos)
    by_cases hih : i = h
    · exact ⟨Finset.univ, hneU,
        lagrangian_restrict_univ_of_pos (H i) (by omega) hpos,
        fun _ => rfl, fun hh => False.elim (hh hih)⟩
    rcases hminor i hih with heven | hone
    · let S := zeroLabelSet (fun v => (g i v).val)
      have hdelete : ((H i).induce S).lagrangian = (H i).lagrangian :=
        zeroTwo_label_deletion (H i) (fun v => (g i v).val)
          (fun v => by have hh := (g i v).val_lt; omega) hr hthreshold heven (hhigh i)
      have hneS : S.Nonempty := positive_induce_support_nonempty (H i) S
        (by omega) (hdelete ▸ hpos)
      refine ⟨S, hneS, ?_, fun hh => False.elim (hih hh), ?_⟩
      · rw [lagrangian_restrict_eq_induce (H i) S hneS, hdelete]
      · intro _
        left
        intro v
        apply (ZMod.val_eq_zero _).mp
        exact (Finset.mem_filter.mp v.property).2
    · refine ⟨Finset.univ, hneU,
        lagrangian_restrict_univ_of_pos (H i) (by omega) hpos,
        fun hh => False.elim (hih hh), ?_⟩
      intro _
      right
      intro e he
      have hh := hone _ (mem_restrict.mp he)
      rw [Finset.sum_image Subtype.val_injective.injOn] at hh
      exact hh
  choose S hne heq hdom hminor' using hchoose
  exact ⟨S, hne, heq, hdom h rfl, hminor'⟩

/-- The structural part of Proposition 6.5. After preserving each factor's
Lagrangian by vertex restriction, the original binary map depends on one
coordinate. The one- and two-root cases are excluded by actual erosion
Lagrangian bounds. -/
theorem short_even_profile_restricts_to_coordinate
    (H : ∀ i, RGraph r (V i)) (hH : ∀ i, (H i).TwoCovered)
    (hne : ∀ i, (H i).edges.Nonempty)
    (J : Finset ℕ) (lower M : ℕ) (hlower : 8 ≤ lower)
    (hJbounds : ∀ b ∈ J, lower ≤ b ∧ b ≤ M)
    (hJeven : ∀ b ∈ J, Even b)
    (hshort : ∀ b : ℕ, ¬ (b ∈ J ∧ b + 2 ∈ J ∧ b + 4 ∈ J ∧ b + 6 ∈ J))
    (hr : 2 * M ^ 2 + 2 * M < r)
    (f : (∀ i, V i) → ℕ) (hbinary : ∀ x, f x ≤ 1)
    (hcounts : ∀ e ∈ (pi H).edges, (∑ x ∈ e, f x) ∈ J)
    (z : ℝ) (hz : 0 ≤ z) (hhigh : ∀ i, z < (H i).lagrangian)
    (hthreshold : IsZeroTwoThreshold r z)
    (hκ₁ : kappa r (erosionOne J) ≤ z)
    (hκ₂ : kappa r (erosionTwo J) ≤ z) :
    ∃ S : ∀ i, Finset (V i),
      (∀ i, ((H i).restrict (S i)).lagrangian = (H i).lagrangian) ∧
      (∀ i, ((H i).restrict (S i)).edges.Nonempty) ∧
      ∃ h : ι, ∃ label : S h → ZMod 2,
        ∀ x : ∀ i, S i, f (fun i => (x i).val) = (label (x h)).val := by
  classical
  obtain ⟨e₀, he₀⟩ := pi_edges_nonempty H hne
  have hLM := hJbounds _ (hcounts e₀ he₀)
  have hr4 : 4 ≤ r := by omega
  have hM2 : M + 2 ≤ r := by omega
  obtain ⟨g, h, hxor, hmain, hmaxsum, hminor⟩ :=
    dominant_coordinate_of_short_even_profiles H hH hne (↑J) lower M hlower
      hJbounds hJeven hshort hr f hbinary hcounts
  have hclass (i : ι) (hih : i ≠ h) :
      (∀ e ∈ (H i).edges, (∑ v ∈ e, (g i v).val) = 0 ∨
        (∑ v ∈ e, (g i v).val) = 2) ∨
      (∀ e ∈ (H i).edges, (∑ v ∈ e, (g i v).val) = 1) := by
    rcases hminor i hih with heven | ⟨root, hroot, hother, huniversal⟩
    · exact Or.inl heven
    · exact Or.inr (root_labels_count_one (H i) (g i) root hroot hother huniversal)
  obtain ⟨S, hSnonempty, hSlambda, hSmain, hSminor⟩ :=
    restrict_even_minor_factors H g h hr4 z hz hhigh hthreshold hclass
  let K := fun i => (H i).restrict (S i)
  let g' : ∀ i, S i → ZMod 2 := fun i v => g i v.val
  let f' : (∀ i, S i) → ℕ := fun x => f (fun i => (x i).val)
  have hhighK (i : ι) : z < (K i).lagrangian := by
    dsimp [K]
    rw [hSlambda]
    exact hhigh i
  have hneK (i : ι) : (K i).edges.Nonempty :=
    edges_nonempty_of_lagrangian_pos (K i) (hz.trans_lt (hhighK i))
  have hbinary' (x : ∀ i, S i) : f' x ≤ 1 := hbinary _
  have hxor' (x : ∀ i, S i) : (f' x : ZMod 2) = ∑ i, g' i (x i) := hxor _
  have hcounts' : ∀ e ∈ (pi K).edges, (∑ x ∈ e, f' x) ∈ J := by
    intro e he
    let incl := restrictPiInclusion H S
    have hh := hcounts _ (incl.map_edge e he)
    change (∑ x ∈ e.image (restrictPiInclusion H S), f x) ∈ J at hh
    rw [Finset.sum_image (restrictPiInclusion_injective H S).injOn] at hh
    exact hh
  have hmain' : ∀ e ∈ (K h).edges, lower - 2 ≤ (∑ v ∈ e, (g' h v).val) ∧
      (∑ v ∈ e, (g' h v).val) ≤ M := by
    intro e he
    have hh := hmain _ (mem_restrict.mp he)
    rw [Finset.sum_image Subtype.val_injective.injOn] at hh
    exact hh
  let R := (Finset.univ.erase h).filter (fun i => ¬ ∀ v : S i, g' i v = 0)
  have hR (i : ι) : i ∈ R ↔ i ≠ h ∧ ¬ ∀ v : S i, g' i v = 0 := by simp [R]
  have hroot (i : ι) (hi : i ∈ R) :
      ∀ e ∈ (K i).edges, (∑ v ∈ e, (g' i v).val) = 1 := by
    rcases hSminor i ((hR i).mp hi).1 with hzero | hone
    · exact False.elim (((hR i).mp hi).2 hzero)
    · exact hone
  have hzero (i : ι) (hih : i ≠ h) (hi : i ∉ R) : ∀ v : S i, g' i v = 0 := by
    by_contra hn
    exact hi ((hR i).mpr ⟨hih, hn⟩)
  have hRcard : R.card ≤ 2 := by
    let mx := fun i => (H i).edges.sup (fun e => ∑ v ∈ e, (g i v).val)
    have hpositive (i : ι) (hi : i ∈ R) : 1 ≤ mx i := by
      obtain ⟨e, he⟩ := hneK i
      have hc := hroot i hi e he
      have ho : (∑ v ∈ e.image Subtype.val, (g i v).val) = 1 := by
        rw [Finset.sum_image Subtype.val_injective.injOn]
        exact hc
      have hs : (∑ v ∈ e.image Subtype.val, (g i v).val) ≤ mx i :=
        Finset.le_sup (f := fun e => ∑ v ∈ e, (g i v).val) (mem_restrict.mp he)
      rwa [ho] at hs
    calc
      R.card = ∑ i ∈ R, 1 := by simp
      _ ≤ ∑ i ∈ R, mx i := Finset.sum_le_sum hpositive
      _ ≤ ∑ i ∈ Finset.univ.erase h, mx i :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 2 := hmaxsum
  have hE₁ : ∀ d ∈ erosionOne J, d ≤ r := by
    intro d hd
    have hh := (hJbounds _ (mem_erosionOne.mp hd).2.2).2
    omega
  have hE₂ : ∀ d ∈ erosionTwo J, d ≤ r := by
    intro d hd
    have hh := (hJbounds _ (mem_erosionTwo.mp hd).2.2.2).2
    omega
  have hRempty : R = ∅ := by
    by_contra hempty
    have hpos : 0 < R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    have hcard : R.card = 1 ∨ R.card = 2 := by omega
    rcases hcard with hone | htwo
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hone
      have hjR : j ∈ R := by rw [hj]; simp
      have hhj : h ≠ j := ((hR j).mp hjR).1.symm
      have hbound := one_root_factor_lagrangian_bound K hneK J f' hbinary' g' hxor'
        hcounts' h j hhj (hroot j hjR)
        (fun i hih hij e he => by
          have hiR : i ∉ R := by rw [hj]; simpa using hij
          apply Finset.sum_eq_zero
          intro v _
          simp [hzero i hih hiR v])
        (fun e he => by
          have hh := hmain' e he
          constructor <;> omega) hE₁
      exact (not_le_of_gt (hhighK h)) (hbound.trans hκ₁)
    · obtain ⟨j, k, hjk, hjkR⟩ := Finset.card_eq_two.mp htwo
      have hjR : j ∈ R := by rw [hjkR]; simp
      have hkR : k ∈ R := by rw [hjkR]; simp
      have hhj : h ≠ j := ((hR j).mp hjR).1.symm
      have hhk : h ≠ k := ((hR k).mp hkR).1.symm
      have hbound := two_root_factor_lagrangian_bound K hneK J f' hbinary' g' hxor'
        hcounts' h j k hhj hhk hjk (hroot j hjR) (hroot k hkR)
        (fun i hih hij hik e he => by
          have hiR : i ∉ R := by rw [hjkR]; simp [hij, hik]
          apply Finset.sum_eq_zero
          intro v _
          simp [hzero i hih hiR v])
        (fun e he => by
          have hh := hmain' e he
          constructor <;> omega) hE₂
      exact (not_le_of_gt (hhighK h)) (hbound.trans hκ₂)
  refine ⟨S, hSlambda, hneK, h, g' h, ?_⟩
  intro x
  have hsum : (∑ i, g' i (x i)) = g' h (x h) := by
    apply Finset.sum_eq_single h
    · intro i _ hih
      exact hzero i hih (by rw [hRempty]; simp) (x i)
    · simp
  have hh := congrArg ZMod.val (hxor' x |>.trans hsum)
  simp only [ZMod.val_natCast] at hh
  have hb := hbinary' x
  change f' x = (g' h (x h)).val
  omega

theorem exists_paircovered_restriction_of_positive_lagrangian
    (H : RGraph r (V i)) (hpos : 0 < H.lagrangian) :
    ∃ S : Finset (V i), S.Nonempty ∧
      (H.restrict S).lagrangian = H.lagrangian ∧
      (H.restrict S).TwoCovered ∧ (H.restrict S).edges.Nonempty := by
  classical
  cases isEmpty_or_nonempty (V i)
  · rw [H.lagrangian_of_isEmpty] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · obtain ⟨x, hx⟩ := H.exists_minimal_optimal
    refine ⟨weightSupport x, weightSupport_nonempty hx.1.1,
      hx.restrict_lagrangian, hx.restrict_twoCovered, ?_⟩
    apply edges_nonempty_of_lagrangian_pos
    rwa [hx.restrict_lagrangian]

end SingleTuran
