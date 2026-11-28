/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.HomDensity
public import SingleSpectrum.Turan.LagrangianLowerBound

/-! # Homomorphism-free finite samples of large forbidden-free hosts

There are only finitely many hypergraphs on a fixed sample vertex set.
The finite supersaturation estimate makes every possible forbidden homomorphic
image rare, uniformly in the large host. Averaging the sample edge polynomial
then bounds the host density by the homomorphism-avoiding Lagrangian supremum.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Filter
open scoped BigOperators Classical

variable {r m : ℕ} {V A I : Type*} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

omit [DecidableEq A] in
theorem expect_eq_uniform_sample_sum (Z : (I → A) → ℝ) :
    (𝔼 f : I → A, Z f) = ∑ f : I → A, sampleWeight uniformWeight f * Z f := by
  have hw (f : I → A) : sampleWeight uniformWeight f =
      ((Fintype.card A : ℝ) ^ Fintype.card I)⁻¹ := by
    simp [sampleWeight, uniformWeight]
  simp only [hw, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    Nat.cast_pow, div_eq_mul_inv, ← Finset.mul_sum]
  exact mul_comm _ _

theorem expected_sample_polynomial_uniform [Nonempty A] (G : RGraph r A) (m : ℕ) :
    (𝔼 f : Fin m → A, (G.samplePullback f).polynomial uniformWeight) =
      (m.descFactorial r : ℝ) / (m : ℝ) ^ r * G.polynomial uniformWeight := by
  rw [expect_eq_uniform_sample_sum]
  have hp (f : Fin m → A) : (G.samplePullback f).polynomial uniformWeight =
      (r.factorial : ℝ) * (G.samplePullback f).edges.card / (m : ℝ) ^ r := by
    simpa only [Fintype.card_fin] using (G.samplePullback f).polynomial_uniformWeight
  simp_rw [hp, ← mul_div_assoc]
  rw [← Finset.sum_div, G.expected_normalized_sample_edges uniformWeight_mem_simplex]
  simp only [Fintype.card_fin]
  ring

noncomputable def badSampleProbability (F : RGraph r V) (G : RGraph r A) (m : ℕ) : ℝ := by
  classical
  exact 𝔼 f : Fin m → A, if Nonempty (Hom F (G.samplePullback f)) then (1 : ℝ) else 0

omit [Fintype V] in
theorem badSampleProbability_nonneg (F : RGraph r V) (G : RGraph r A) (m : ℕ) :
    0 ≤ badSampleProbability F G m := by
  classical
  apply Finset.expect_nonneg
  intro f _
  split_ifs <;> norm_num

omit [Fintype V] in
theorem badSampleProbability_le_sum_homDensity (F : RGraph r V) (G : RGraph r A) (m : ℕ) :
    badSampleProbability F G m ≤
      ∑ T : RGraph r (Fin m), if Nonempty (Hom F T) then homDensity T G else 0 := by
  classical
  have hterm (T : RGraph r (Fin m)) (f : Fin m → A) :
      0 ≤ (if Nonempty (Hom F T) then
        if HomPredicate T G f then (1 : ℝ) else 0 else 0) := by
    split_ifs <;> norm_num
  have hpoint (f : Fin m → A) :
      (if Nonempty (Hom F (G.samplePullback f)) then (1 : ℝ) else 0) ≤
        ∑ T : RGraph r (Fin m), if Nonempty (Hom F T) then
          if HomPredicate T G f then (1 : ℝ) else 0 else 0 := by
    by_cases hbad : Nonempty (Hom F (G.samplePullback f))
    · simp only [hbad, ite_true]
      have hpred : HomPredicate (G.samplePullback f) G f := (G.sampleHom f).homPredicate
      calc
        (1 : ℝ) = (if Nonempty (Hom F (G.samplePullback f)) then
            if HomPredicate (G.samplePullback f) G f then (1 : ℝ) else 0 else 0) := by
          simp [hbad, hpred]
        _ ≤ _ := Finset.single_le_sum (fun T _ => hterm T f)
          (Finset.mem_univ (G.samplePullback f))
    · simp only [hbad, ite_false]
      exact Finset.sum_nonneg (fun T _ => hterm T f)
  calc
    _ ≤ 𝔼 f : Fin m → A, ∑ T : RGraph r (Fin m), if Nonempty (Hom F T) then
        if HomPredicate T G f then (1 : ℝ) else 0 else 0 :=
      Finset.expect_le_expect (fun f _ => hpoint f)
    _ = _ := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      by_cases hT : Nonempty (Hom F T)
      · simp only [hT, ite_true, homDensity]
      · simp only [hT, ite_false, Finset.expect_const_zero]

omit [Fintype V] in
theorem badSampleProbability_le_card_mul (F : RGraph r V) (G : RGraph r A) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ T : RGraph r (Fin m), Nonempty (Hom F T) → homDensity T G ≤ δ) :
    badSampleProbability F G m ≤ Fintype.card (RGraph r (Fin m)) * δ := by
  apply (badSampleProbability_le_sum_homDensity F G m).trans
  calc
    _ ≤ ∑ _T : RGraph r (Fin m), δ := by
      apply Finset.sum_le_sum
      intro T _
      by_cases hT : Nonempty (Hom F T)
      · simpa only [hT, ite_true] using hsmall T hT
      · simpa only [hT, ite_false] using hδ
    _ = _ := by simp

theorem eventually_badSampleProbability_lt (F : RGraph r V) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : RGraph r (Fin n), F.Free G →
      badSampleProbability F G m < ε := by
  classical
  let C : ℝ := Fintype.card (RGraph r (Fin m))
  let δ := ε / (C + 1)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hscale : δ * (C + 1) = ε := by dsimp only [δ]; field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt
    (((m * (Fintype.card V + 1) : ℕ) : ℝ) ^ 2 / δ ^ ((Fintype.card V + 1) ^ m))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  intro G hG
  have hcard : ((m * (Fintype.card V + 1) : ℕ) : ℝ) ^ 2 /
      δ ^ ((Fintype.card V + 1) ^ m) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
  have hbound := badSampleProbability_le_card_mul F G m hδ.le (fun T hT =>
    (homDensity_lt_of_free_of_large_card hG hT hδ hcard).le)
  change badSampleProbability F G m ≤ C * δ at hbound
  linarith

omit [Fintype V] in
theorem homAvoidingLagrangianSup_nonneg {F : RGraph r V} (hF : F.edges.Nonempty) :
    0 ≤ homAvoidingLagrangianSup F := by
  apply le_csSup (homAvoidingLagrangianValues_bddAbove F)
  refine ⟨0, empty, ?_, lagrangian_empty⟩
  rintro ⟨f⟩
  obtain ⟨e, he⟩ := hF
  have h := f.map_mem he
  simp at h

omit [Fintype V] in
/-- The expected normalized sample density differs from the homomorphism-free
Lagrangian bound only on the explicitly counted bad samples. -/
theorem normalized_host_density_le_sup_add_bad [Nonempty A] {F : RGraph r V}
    (hF : F.edges.Nonempty) (G : RGraph r A) (hm : 0 < m) :
    (m.descFactorial r : ℝ) / (m : ℝ) ^ r * G.polynomial uniformWeight ≤
      homAvoidingLagrangianSup F + badSampleProbability F G m := by
  classical
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hs0 := homAvoidingLagrangianSup_nonneg hF
  have hpoint (f : Fin m → A) : (G.samplePullback f).polynomial uniformWeight ≤
      homAvoidingLagrangianSup F +
        if Nonempty (Hom F (G.samplePullback f)) then (1 : ℝ) else 0 := by
    by_cases hbad : Nonempty (Hom F (G.samplePullback f))
    · simp only [hbad, ite_true]
      exact ((G.samplePullback f).polynomial_le_one uniformWeight_mem_simplex).trans
        (by linarith)
    · simp only [hbad, ite_false, add_zero]
      exact ((G.samplePullback f).polynomial_le_lagrangian uniformWeight_mem_simplex).trans
        (le_csSup (homAvoidingLagrangianValues_bddAbove F) ⟨m, G.samplePullback f, hbad, rfl⟩)
  have h := Finset.expect_le_expect (fun f (_ : f ∈ (Finset.univ : Finset (Fin m → A))) => hpoint f)
  rwa [expected_sample_polynomial_uniform, Finset.expect_add_distrib, Fintype.expect_const] at h

end SingleSpectrum.RGraph
