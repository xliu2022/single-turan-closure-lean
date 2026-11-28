/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointStability
public import SingleTuran.EndpointAdjacency

/-! # Reducing the weighted four-graph polynomial to a quadratic maximum

The graph identities are expressed as finite sums and actual adjacency
matrices. Claim 2.3 controls every error caused by unbalanced products.
The final coefficient inequality uses exact rational bounds, without
numerically enumerating the enormous repeated list of graphs.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Matrix Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace FourWeights

variable (y : FourWeights I)

def matching : ℝ := ∑ i, y.a i*y.b i*y.c i*y.d i

def pairedAdjacency (A : Matrix I I ℝ) : ℝ :=
  (fun i => y.a i*y.b i) ⬝ᵥ (A *ᵥ (fun i => y.c i*y.d i))

def rootPolynomial (root : I) : ℝ :=
  y.a root*y.b root*y.C*y.D + y.c root*y.d root*y.A*y.B -
    2*y.a root*y.b root*y.c root*y.d root

omit [DecidableEq I] in
theorem matching_eq : y.matching = (∑ i, (y.z i)^2) - ∑ i, (y.w i)^2 := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [z, w]
  ring

omit [DecidableEq I] in
theorem pairedAdjacency_eq (A : Matrix I I ℝ) (hA : A.IsHermitian) :
    y.pairedAdjacency A = quadraticValue A y.z - quadraticValue A y.w := by
  have hp : (fun i => y.a i*y.b i) = y.z+y.w := by
    ext i
    dsimp [z, w]
    ring
  have hq : (fun i => y.c i*y.d i) = y.z-y.w := by
    ext i
    dsimp [z, w]
    ring
  have hsym : y.z ⬝ᵥ (A *ᵥ y.w) = y.w ⬝ᵥ (A *ᵥ y.z) := by
    simpa using hA.star_dotProduct_mulVec_comm y.z y.w
  rw [pairedAdjacency, hp, hq, mulVec_sub, add_dotProduct, dotProduct_sub, dotProduct_sub]
  rw [hsym]
  dsimp [quadraticValue]
  ring

omit [DecidableEq I] in
theorem rootPolynomial_eq (root : I) :
    y.rootPolynomial root = y.z root*(y.A*y.B+y.C*y.D) -
      y.w root*(y.A*y.B-y.C*y.D) - 2*(y.z root)^2 + 2*(y.w root)^2 := by
  dsimp [rootPolynomial, z, w]
  ring

omit [DecidableEq I] in
theorem z_le_two (i : I) : y.z i ≤ 2 :=
  (single_le_sum (fun j _ => y.z_nonneg j) (mem_univ i)).trans y.z_sum_le_two

omit [DecidableEq I] in
theorem rootPolynomial_le (root : I) :
    y.rootPolynomial root ≤ 2*y.z root - 2*(y.z root)^2 + 5*y.delta +
      3*(∑ i, (y.w i)^2) := by
  have hprod := mul_le_mul_of_nonneg_left y.paired_sum_deviation (y.z_nonneg root)
  have hδ := mul_le_mul_of_nonneg_right (y.z_le_two root) y.delta_nonneg
  have hdiff := y.paired_difference_deviation
  have hw : (y.w root)^2 ≤ ∑ i, (y.w i)^2 :=
    single_le_sum (fun j _ => sq_nonneg (y.w j)) (mem_univ root)
  have hcross : -y.w root*(y.A*y.B-y.C*y.D) ≤
      (y.w root)^2+(y.A*y.B-y.C*y.D)^2/4 := by
    nlinarith [sq_nonneg (y.w root+(y.A*y.B-y.C*y.D)/2)]
  rw [y.rootPolynomial_eq]
  nlinarith only [hprod, hδ, hdiff, hw, hcross]

def weightedPolynomial (A : Matrix I I ℝ) (root : I) (μ₁ μ₂ γ ν β : ℝ) : ℝ :=
  μ₁*y.G1 + μ₂*y.G2 + γ*(y.W-y.matching) + ν*y.pairedAdjacency A +
    β*y.rootPolynomial root

end FourWeights

def optimizerMatrix (A : Matrix I I ℝ) (root : I) (γ ν β : ℝ) : Matrix I I ℝ :=
  γ • 1 - ν • A + Matrix.diagonal (Pi.single root (2*β))

theorem optimizerMatrix_quadratic (A : Matrix I I ℝ) (root : I)
    (γ ν β : ℝ) (z : I → ℝ) :
    quadraticValue (optimizerMatrix A root γ ν β) z =
      γ*(∑ i, (z i)^2) - ν*quadraticValue A z + 2*β*(z root)^2 := by
  have hdiag : z ⬝ᵥ (Matrix.diagonal (Pi.single root (2*β)) *ᵥ z) = 2*β*(z root)^2 := by
    simp only [dotProduct, mulVec_diagonal]
    simp [Pi.single_apply, mul_ite, ite_mul, sq]
    ring
  simp only [quadraticValue, optimizerMatrix, add_mulVec, sub_mulVec, smul_mulVec,
    one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdiag]
  congr 2
  simp only [dotProduct, sq]

omit [Fintype I] in
theorem optimizerMatrix_eq_rootPerturbation (A : Matrix I I ℝ) (root : I)
    (γ ν β : ℝ) (hν : ν ≠ 0) :
    optimizerMatrix A root γ ν β =
      rootPerturbation ((γ/ν) • 1 - A) root ν β := by
  unfold optimizerMatrix rootPerturbation
  rw [smul_sub, smul_smul]
  have h : ν*(γ/ν)=γ := by field_simp
  rw [h]

theorem weightedPolynomial_le_with_penalty
    (G : SimpleGraph I) [DecidableRel G.Adj] (hdegree : ∀ i, G.degree i ≤ 16)
    (y : FourWeights I) (root : I) {μ₁ μ₂ γ ν β : ℝ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hβ : 0 ≤ β) :
    y.weightedPolynomial (G.adjMatrix ℝ) root μ₁ μ₂ γ ν β ≤
      μ₁+μ₂+γ+2*β*y.z root - quadraticValue (optimizerMatrix (G.adjMatrix ℝ) root γ ν β) y.z -
      (min μ₁ μ₂ - 90*β - 144*(γ+3*β+16*ν))*y.deficit := by
  have hA : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hmin₁ := mul_le_mul_of_nonneg_right (min_le_left μ₁ μ₂)
    (show 0 ≤ 1-y.G1 by linarith [y.G1_le_one])
  have hmin₂ := mul_le_mul_of_nonneg_right (min_le_right μ₁ μ₂)
    (show 0 ≤ 1-y.G2 by linarith [y.G2_le_one])
  have hμ : μ₁*y.G1+μ₂*y.G2 ≤ μ₁+μ₂-min μ₁ μ₂*y.deficit := by
    dsimp [FourWeights.deficit]
    nlinarith only [hmin₁, hmin₂]
  have hW := mul_le_mul_of_nonneg_left y.W_le_one hγ
  have hgraph := (abs_le.mp (adjacency_quadratic_abs_le G
    (Δ := 16) (fun i => by exact_mod_cast hdegree i) y.w)).1
  have hgraph' := mul_le_mul_of_nonneg_left hgraph hν
  have hroot := mul_le_mul_of_nonneg_left (y.rootPolynomial_le root) hβ
  have hδ := mul_le_mul_of_nonneg_left y.delta_le_deficit
    (show 0 ≤ 5*β by positivity)
  have hw := mul_le_mul_of_nonneg_left y.w_sq_sum_le_deficit
    (show 0 ≤ γ+3*β+16*ν by positivity)
  rw [FourWeights.weightedPolynomial, y.matching_eq, y.pairedAdjacency_eq _ hA,
    optimizerMatrix_quadratic]
  nlinarith only [hμ, hW, hgraph', hroot, hδ, hw]

theorem endpoint_coefficient_penalty_pos {L μ₁ μ₂ γ ν β : ℝ}
    (hL : 1 ≤ L) (hμ₁ : 10000*L ≤ μ₁) (hμ₂ : 10000*L ≤ μ₂)
    (hγ : γ ≤ 10*L) (hν : ν ≤ 2*L) (hβ : β ≤ 2) :
    0 < min μ₁ μ₂ - 90*β - 144*(γ+3*β+16*ν) := by
  have hmin : 10000*L ≤ min μ₁ μ₂ := le_min hμ₁ hμ₂
  linarith

theorem weightedPolynomial_le_quadratic
    (G : SimpleGraph I) [DecidableRel G.Adj] (hdegree : ∀ i, G.degree i ≤ 16)
    (y : FourWeights I) (root : I) {μ₁ μ₂ γ ν β : ℝ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hpenalty : 0 ≤ min μ₁ μ₂ - 90*β - 144*(γ+3*β+16*ν)) :
    y.weightedPolynomial (G.adjMatrix ℝ) root μ₁ μ₂ γ ν β ≤
      μ₁+μ₂+γ+2*β*y.z root - quadraticValue (optimizerMatrix (G.adjMatrix ℝ) root γ ν β) y.z := by
  exact (weightedPolynomial_le_with_penalty G hdegree y root hγ hν hβ).trans
    (sub_le_self _ (mul_nonneg hpenalty y.deficit_nonneg))

theorem weightedPolynomial_eq_balanced
    (A : Matrix I I ℝ) (hA : A.IsHermitian) (y : FourWeights I) (root : I)
    (μ₁ μ₂ γ ν β : ℝ)
    (ht : y.A=1 ∧ y.B=1 ∧ y.C=1 ∧ y.D=1)
    (hG1 : y.G1=1) (hG2 : y.G2=1) (hw : y.w=0) :
    y.weightedPolynomial A root μ₁ μ₂ γ ν β =
      μ₁+μ₂+γ+2*β*y.z root - quadraticValue (optimizerMatrix A root γ ν β) y.z := by
  rw [FourWeights.weightedPolynomial, y.matching_eq, y.pairedAdjacency_eq _ hA,
    y.rootPolynomial_eq, optimizerMatrix_quadratic]
  simp only [FourWeights.W, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, hG1, hG2, hw,
    Pi.zero_apply, zero_pow (by omega : 2 ≠ 0), sum_const_zero, quadraticValue,
    mulVec_zero, dotProduct_zero]
  ring

end SingleTuran.Endpoint
