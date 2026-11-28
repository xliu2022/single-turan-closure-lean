/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.JoinLagrangian
public import SingleTuran.CountProfiles
public import SingleSpectrum.Lagrangian.Support

/-! # Bounding a factor by its trace, free part, and common anchors -/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def disjointJoinToSumJoin {a b : ℕ}
    (G : RGraph a V) (H : RGraph b V) (A B : Finset V)
    (hG : SupportedOn G A) (hH : SupportedOn H B) (hAB : Disjoint A B) :
    Hom (disjointJoin G H (hG.disjointEdgeSupports hH hAB)) (sumJoin G H) := by
  classical
  let f : V → V ⊕ V := fun v => if v ∈ A then Sum.inl v else Sum.inr v
  refine ⟨f, ?_⟩
  intro e he
  obtain ⟨g, hg, h, hh, rfl⟩ := mem_disjointJoin.mp he
  have hgimage : g.image f = g.image (Sum.inl : V → V ⊕ V) := by
    apply Finset.image_congr
    intro v hv
    simp [f, hG g hg hv]
  have hhimage : h.image f = h.image (Sum.inr : V → V ⊕ V) := by
    apply Finset.image_congr
    intro v hv
    have hvA : v ∉ A := fun hvA => Finset.disjoint_left.mp hAB hvA (hH h hh hv)
    simp [f, hvA]
  have himage : (g ∪ h).image f = g.disjSum h := by
    rw [Finset.image_union, hgimage, hhimage]
    ext v
    cases v <;> simp
  rw [himage, mem_sumJoin]
  simpa using And.intro hg hh

theorem lagrangian_disjointJoin_le {a b : ℕ}
    (G : RGraph a V) (H : RGraph b V) (A B : Finset V)
    (hG : SupportedOn G A) (hH : SupportedOn H B) (hAB : Disjoint A B)
    (ha : 0 < a) (hb : 0 < b) :
    (disjointJoin G H (hG.disjointEdgeSupports hH hAB)).lagrangian ≤
      (alpha (a + b) / (alpha a * alpha b)) * G.lagrangian * H.lagrangian := by
  have hh := (disjointJoinToSumJoin G H A B hG hH hAB).lagrangian_le
  rwa [lagrangian_sumJoin G H ha hb] at hh

theorem disjointJoin_supported {a b : ℕ}
    (G : RGraph a V) (H : RGraph b V) (A B : Finset V)
    (hG : SupportedOn G A) (hH : SupportedOn H B) (hAB : Disjoint A B) :
    SupportedOn (disjointJoin G H (hG.disjointEdgeSupports hH hAB)) (A ∪ B) := by
  intro e he
  obtain ⟨g, hg, h, hh, rfl⟩ := mem_disjointJoin.mp he
  exact Finset.union_subset_union (hG g hg) (hH h hh)

def oneEdgeOn (j : ℕ) (R : Finset V) (hR : R.card = j) : RGraph j V where
  edges := {R}
  uniform := by intro e he; simpa only [Finset.mem_singleton.mp he] using hR

@[simp] theorem mem_oneEdgeOn {j : ℕ} {R : Finset V} {hR : R.card = j} {e : Finset V} :
    e ∈ (oneEdgeOn j R hR).edges ↔ e = R := Finset.mem_singleton

theorem oneEdgeOn_supported (j : ℕ) (R : Finset V) (hR : R.card = j) :
    SupportedOn (oneEdgeOn j R hR) R := by
  intro e he
  rw [mem_oneEdgeOn] at he
  exact he ▸ Finset.Subset.refl R

theorem lagrangian_oneEdgeOn_le_alpha (j : ℕ) (R : Finset V)
    (hR : R.card = j) (hj : 0 < j) :
    (oneEdgeOn j R hR).lagrangian ≤ alpha j := by
  classical
  let q : R ≃ Fin j := Fintype.equivFinOfCardEq (by simpa using hR)
  let f : V → Fin j := fun v => if h : v ∈ R then q ⟨v, h⟩ else ⟨0, hj⟩
  have himage : R.image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro k
    refine Finset.mem_image.mpr ⟨(q.symm k).val, (q.symm k).property, ?_⟩
    simp [f]
  let φ : Hom (oneEdgeOn j R hR) (singleEdge j) :=
    ⟨f, by
      intro e he
      have heq := mem_oneEdgeOn.mp he
      subst e
      rw [himage, singleEdge_edges]
      simp⟩
  have hh := φ.lagrangian_le
  rwa [lagrangian_singleEdge hj] at hh

theorem card_union_parts_eq {d t j : ℕ} (e A B R : Finset V)
    (hAB : Disjoint A B) (hAR : Disjoint A R) (hBR : Disjoint B R)
    (hA : (e ∩ A).card = d) (hB : (e ∩ B).card = t) (hR : R.card = j) :
    ((e ∩ A) ∪ (e ∩ B) ∪ R).card = d + t + j := by
  have h₁ : Disjoint (e ∩ A) (e ∩ B) := hAB.mono Finset.inter_subset_right Finset.inter_subset_right
  have h₂ : Disjoint ((e ∩ A) ∪ (e ∩ B)) R :=
    Finset.disjoint_union_left.mpr
      ⟨hAR.mono_left Finset.inter_subset_right, hBR.mono_left Finset.inter_subset_right⟩
  rw [Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁, hA, hB, hR]

theorem edge_eq_union_parts {d t j : ℕ} (e A B R : Finset V)
    (he : e.card = d + t + j) (hAB : Disjoint A B)
    (hAR : Disjoint A R) (hBR : Disjoint B R)
    (hA : (e ∩ A).card = d) (hB : (e ∩ B).card = t)
    (hR : R.card = j) (hRe : R ⊆ e) :
    (e ∩ A) ∪ (e ∩ B) ∪ R = e := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.union_subset (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left) hRe
  · rw [card_union_parts_eq e A B R hAB hAR hBR hA hB hR, he]

/-- If every edge has a prescribed trace part, a free part, and the same
fixed anchors, its Lagrangian is bounded by the exact anchored join factor.
No assumption about the values on isolated vertices is required. -/
theorem lagrangian_le_anchored_trace
    (d t j : ℕ) (hd : 0 < d) (ht : 0 < t)
    (H : RGraph (d + t + j) V) (A B R : Finset V)
    (hAB : Disjoint A B) (hAR : Disjoint A R) (hBR : Disjoint B R)
    (hA : ∀ e ∈ H.edges, (e ∩ A).card = d)
    (hB : ∀ e ∈ H.edges, (e ∩ B).card = t)
    (hR : R.card = j) (huniversal : ∀ e ∈ H.edges, R ⊆ e) :
    H.lagrangian ≤ (alpha (d + t + j) / (alpha d * alpha t)) *
      (partTrace H A d).lagrangian := by
  let X := partTrace H A d
  let Y := completeOn t B
  have hX : SupportedOn X A := partTrace_supported H A d
  have hY : SupportedOn Y B := completeOn_supported t B
  let G := disjointJoin X Y (hX.disjointEdgeSupports hY hAB)
  have hG : SupportedOn G (A ∪ B) := disjointJoin_supported X Y A B hX hY hAB
  let Z := oneEdgeOn j R hR
  have hZ : SupportedOn Z R := oneEdgeOn_supported j R hR
  have hABR : Disjoint (A ∪ B) R := Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩
  let hsep := hG.disjointEdgeSupports hZ hABR
  have hsub : H.edges ⊆ (disjointJoin G Z hsep).edges := by
    intro e he
    apply mem_disjointJoin.mpr
    refine ⟨(e ∩ A) ∪ (e ∩ B), ?_, R, by simp [Z], ?_⟩
    · apply mem_disjointJoin.mpr
      refine ⟨e ∩ A, ?_, e ∩ B, ?_, rfl⟩
      · exact mem_partTrace.mpr ⟨e, he, hA e he, rfl⟩
      · exact mem_completeOn.mpr ⟨Finset.inter_subset_right, hB e he⟩
    · exact edge_eq_union_parts e A B R (H.uniform e he) hAB hAR hBR
        (hA e he) (hB e he) hR (huniversal e he)
  have hc₀ : 0 ≤ alpha (d + t) / (alpha d * alpha t) :=
    div_nonneg (alpha_pos (by omega)).le (mul_pos (alpha_pos hd) (alpha_pos ht)).le
  have hGlambda : G.lagrangian ≤
      (alpha (d + t) / (alpha d * alpha t)) * X.lagrangian := by
    calc
      G.lagrangian ≤ (alpha (d + t) / (alpha d * alpha t)) * X.lagrangian * Y.lagrangian :=
        lagrangian_disjointJoin_le X Y A B hX hY hAB hd ht
      _ ≤ (alpha (d + t) / (alpha d * alpha t)) * X.lagrangian :=
        mul_le_of_le_one_right (mul_nonneg hc₀ X.lagrangian_nonneg) Y.lagrangian_le_one
  by_cases hj : j = 0
  · cases hj
    have hRempty : R = ∅ := Finset.card_eq_zero.mp hR
    have houter : disjointJoin G Z hsep = G := by
      apply RGraph.ext
      ext e
      simp [mem_disjointJoin, Z, oneEdgeOn, hRempty]
    have hmono := RGraph.lagrangian_mono hsub
    rw [houter] at hmono
    exact hmono.trans hGlambda
  · have hjpos : 0 < j := by omega
    have hZlambda : Z.lagrangian ≤ alpha j := lagrangian_oneEdgeOn_le_alpha j R hR hjpos
    have hc₁ : 0 ≤ alpha (d + t + j) / (alpha (d + t) * alpha j) :=
      div_nonneg (alpha_pos (by omega)).le
        (mul_pos (alpha_pos (by omega)) (alpha_pos hjpos)).le
    calc
      H.lagrangian ≤ (disjointJoin G Z hsep).lagrangian := RGraph.lagrangian_mono hsub
      _ ≤ (alpha (d + t + j) / (alpha (d + t) * alpha j)) * G.lagrangian * Z.lagrangian :=
        lagrangian_disjointJoin_le G Z (A ∪ B) R hG hZ hABR (by omega) hjpos
      _ ≤ (alpha (d + t + j) / (alpha (d + t) * alpha j)) * G.lagrangian * alpha j :=
        mul_le_mul_of_nonneg_left hZlambda (mul_nonneg hc₁ G.lagrangian_nonneg)
      _ ≤ (alpha (d + t + j) / (alpha (d + t) * alpha j)) *
          ((alpha (d + t) / (alpha d * alpha t)) * X.lagrangian) * alpha j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGlambda hc₁) (alpha_pos hjpos).le
      _ = (alpha (d + t + j) / (alpha d * alpha t)) * (partTrace H A d).lagrangian := by
        dsimp [X]
        field_simp [(alpha_pos hd).ne', (alpha_pos ht).ne',
          (alpha_pos (by omega : 0 < d + t)).ne', (alpha_pos hjpos).ne']
        <;> ring

end SingleTuran
