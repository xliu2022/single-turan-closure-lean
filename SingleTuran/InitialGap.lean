/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.DensityBridge
public import SingleSpectrum.Turan.Spectrum
public import Mathlib.Analysis.MeanInequalities

/-! # The first gap in the ordinary single-forbidden spectrum

The standard gap `(0,r!/r^r)` follows directly from the proved ordinary
density--Lagrangian identity.  If the forbidden graph maps to the single
`r`-edge then its density is zero.  Otherwise the single edge is a
homomorphism-avoiding target, and its uniform weighting gives the required
lower bound.  No multipartite supersaturation result is left as an input.
-/

@[expose] public section

namespace SingleTuran

open Set SingleSpectrum SingleSpectrum.RGraph

/-- The least possible positive ordinary Turán-density threshold. -/
noncomputable def alpha (r : ℕ) : ℝ :=
  (r.factorial : ℝ) / (r : ℝ) ^ r

theorem alpha_pos {r : ℕ} (hr : 0 < r) : 0 < alpha r := by
  apply div_pos
  · exact_mod_cast Nat.factorial_pos r
  · exact pow_pos (by exact_mod_cast hr) r

/-- The complete `r`-graph on `r` vertices is the single-edge template. -/
def singleEdge (r : ℕ) : RGraph r (Fin r) := RGraph.complete

@[simp] theorem singleEdge_edges (r : ℕ) :
    (singleEdge r).edges = {Finset.univ} := by
  ext e
  change e ∈ (RGraph.complete : RGraph r (Fin r)).edges ↔ e ∈ {Finset.univ}
  rw [mem_complete, Finset.mem_singleton]
  constructor
  · intro h
    exact Finset.eq_univ_of_card e (by simpa only [Fintype.card_fin] using h)
  · intro h
    simp [h]

theorem singleEdge_edges_nonempty (r : ℕ) : (singleEdge r).edges.Nonempty := by
  refine ⟨Finset.univ, ?_⟩
  exact mem_complete.mpr (by simp)

/-- Every nonempty `r`-graph receives the single `r`-edge. -/
noncomputable def singleEdgeHom {r : ℕ} {V : Type*} [DecidableEq V]
    {H : RGraph r V} {e : Finset V} (he : e ∈ H.edges) :
    Hom (singleEdge r) H where
  toFun := fun v => (edgeEnumeration he v).val
  map_edge := by
    intro a ha
    have hcard : a.card = r := (singleEdge r).uniform a ha
    have ha' : a = Finset.univ :=
      Finset.eq_univ_of_card a (by simpa only [Fintype.card_fin] using hcard)
    rw [ha']
    have himage : Finset.univ.image (fun v => (edgeEnumeration he v).val) = e := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (edgeEnumeration he i).property
      · intro hv
        obtain ⟨i, hi⟩ := (edgeEnumeration he).surjective ⟨v, hv⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    simpa only [himage] using he

/-- A forbidden graph mapping to the single edge has ordinary density zero. -/
theorem turanDensity_eq_zero_of_hom_singleEdge {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {F : RGraph r V}
    (hF : F.edges.Nonempty) (f : Hom F (singleEdge r)) : F.turanDensity = 0 := by
  apply le_antisymm _ F.turanDensity_nonneg
  rw [turanDensity_eq_homAvoidingLagrangianSup hF]
  apply csSup_le (homAvoidingLagrangianValues_nonempty hF)
  rintro x ⟨n, T, hno, rfl⟩
  have hempty : T.edges = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨e, he⟩
    exact hno ⟨(singleEdgeHom he).comp f⟩
  have hT : T = RGraph.empty := RGraph.ext hempty
  simp [hT]

@[simp] theorem turanDensity_singleEdge (r : ℕ) : (singleEdge r).turanDensity = 0 :=
  turanDensity_eq_zero_of_hom_singleEdge (singleEdge_edges_nonempty r) (Hom.id _)

/-- The uniform weighting of the single edge realizes `alpha r`. -/
theorem alpha_le_lagrangian_singleEdge {r : ℕ} (hr : 0 < r) :
    alpha r ≤ (singleEdge r).lagrangian := by
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  simpa [singleEdge, alpha] using
    (RGraph.complete : RGraph r (Fin r)).normalized_edge_count_le_lagrangian

/-- AM--GM gives the matching upper bound for the single-edge template. -/
theorem lagrangian_singleEdge {r : ℕ} (hr : 0 < r) :
    (singleEdge r).lagrangian = alpha r := by
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  refine le_antisymm ((singleEdge r).lagrangian_le ?_) (alpha_le_lagrangian_singleEdge hr)
  intro x hx
  have hnonneg : ∀ i : Fin r, 0 ≤ x i := simplex_nonneg hx
  have hprod : 0 ≤ ∏ i : Fin r, x i := Finset.prod_nonneg (fun i _ => hnonneg i)
  have hmean : (∏ i : Fin r, x i) ^ ((r : ℝ)⁻¹) ≤ (r : ℝ)⁻¹ := by
    have hamgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) x (by intro i hi; norm_num)
      (by simpa using (show (0 : ℝ) < r by exact_mod_cast hr))
      (fun i _ => hnonneg i)
    simpa [simplex_sum hx] using hamgm
  have hbound : (∏ i : Fin r, x i) ≤ ((r : ℝ)⁻¹) ^ r := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hmean r
    simpa only [Real.rpow_inv_natCast_pow hprod hr.ne'] using h
  simp only [RGraph.polynomial, singleEdge_edges, Finset.sum_singleton]
  calc
    (r.factorial : ℝ) * ∏ i : Fin r, x i ≤
        (r.factorial : ℝ) * ((r : ℝ)⁻¹) ^ r :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = alpha r := by simp [alpha, div_eq_mul_inv]

/-- Every positive ordinary single-forbidden density is at least `alpha r`. -/
theorem single_density_gap {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {F : RGraph r V}
    (hr : 0 < r) (hF : F.edges.Nonempty) :
    F.turanDensity = 0 ∨ alpha r ≤ F.turanDensity := by
  by_cases h : Nonempty (Hom F (singleEdge r))
  · exact Or.inl (turanDensity_eq_zero_of_hom_singleEdge hF h.some)
  · exact Or.inr ((alpha_le_lagrangian_singleEdge hr).trans
      (lagrangian_le_turanDensity_of_noHom h))

theorem zero_mem_singleTuranSpectrum (r : ℕ) : (0 : ℝ) ∈ singleTuranSpectrum r := by
  rw [← turanDensity_singleEdge r]
  exact turanDensity_mem_singleTuranSpectrum (singleEdge_edges_nonempty r)

theorem zero_mem_closedSingleTuranSpectrum (r : ℕ) :
    (0 : ℝ) ∈ closedSingleTuranSpectrum r :=
  singleTuranSpectrum_subset_closure r (zero_mem_singleTuranSpectrum r)

theorem singleTuranSpectrum_subset_gap {r : ℕ} (hr : 0 < r) :
    singleTuranSpectrum r ⊆ ({0} : Set ℝ) ∪ Icc (alpha r) 1 := by
  rintro x ⟨n, F, hF, rfl⟩
  rcases single_density_gap hr hF with hzero | hlower
  · exact Or.inl hzero
  · exact Or.inr ⟨hlower, F.turanDensity_le_one⟩

/-- The reverse inclusion needed in the final spectrum theorem. -/
theorem closedSingleTuranSpectrum_subset_gap {r : ℕ} (hr : 0 < r) :
    closedSingleTuranSpectrum r ⊆ ({0} : Set ℝ) ∪ Icc (alpha r) 1 :=
  closure_minimal (singleTuranSpectrum_subset_gap hr)
    (isClosed_singleton.union isClosed_Icc)

end SingleTuran
