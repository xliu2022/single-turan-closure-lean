/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointConstants
public import SingleTuran.EndpointOptimizer

/-! # The repeated-list coefficients

All coefficient sums are symbolic sums over the five blocks. The fixed
cube gives the parameter interval, the positive quadratic penalty, and
the small inverse-column multiplier used for feasibility.
-/

@[expose] public section

noncomputable section

namespace SingleTuran.Endpoint

open Set Finset
open scoped BigOperators

abbrev CoefficientData (L M : ℕ) :=
  {v : AuxiliaryIndex L M → ℝ // ∀ j, v j ∈ Icc (399/400 : ℝ) (401/400 : ℝ)}

namespace CoefficientData

variable {L M : ℕ}

def value (c : CoefficientData L M) : AuxiliaryIndex L M → ℝ := c.val
def muOne (c : CoefficientData L M) : ℝ := ∑ i : Fin M, c.value (Sum.inl i)
def muTwo (c : CoefficientData L M) : ℝ := ∑ i : Fin M, c.value (Sum.inr (Sum.inl i))
def gamma (c : CoefficientData L M) : ℝ := ∑ i : Fin (5*L), c.value (Sum.inr (Sum.inr (Sum.inl i)))
def nu (c : CoefficientData L M) : ℝ := ∑ i : Fin L, c.value (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
def beta (c : CoefficientData L M) : ℝ := c.value (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))

def one (L M : ℕ) : CoefficientData L M := ⟨fun _ => 1, by intro j; norm_num⟩

@[simp] theorem value_one (L M : ℕ) (j : AuxiliaryIndex L M) : (one L M).value j=1 := rfl
@[simp] theorem muOne_one (L M : ℕ) : (one L M).muOne=(M:ℝ) := by simp [muOne]
@[simp] theorem muTwo_one (L M : ℕ) : (one L M).muTwo=(M:ℝ) := by simp [muTwo]
@[simp] theorem gamma_one (L M : ℕ) : (one L M).gamma=5*(L:ℝ) := by simp [gamma]
@[simp] theorem nu_one (L M : ℕ) : (one L M).nu=(L:ℝ) := by simp [nu]
@[simp] theorem beta_one (L M : ℕ) : (one L M).beta=1 := rfl

theorem value_mem (c : CoefficientData L M) (j : AuxiliaryIndex L M) :
    c.value j ∈ Icc (399/400 : ℝ) (401/400 : ℝ) := c.property j

private theorem sum_bounds {n : ℕ} (f : Fin n → ℝ)
    (hf : ∀ i, f i ∈ Icc (399/400 : ℝ) (401/400 : ℝ)) :
    (n:ℝ)*(399/400) ≤ ∑ i, f i ∧ (∑ i, f i) ≤ (n:ℝ)*(401/400) := by
  constructor
  · calc
      _ = ∑ _i : Fin n, (399/400 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => (hf i).1
  · calc
      _ ≤ ∑ _i : Fin n, (401/400 : ℝ) := sum_le_sum fun i _ => (hf i).2
      _ = _ := by simp

theorem muOne_bounds (c : CoefficientData L M) :
    (M:ℝ)*(399/400) ≤ c.muOne ∧ c.muOne ≤ (M:ℝ)*(401/400) :=
  sum_bounds _ (fun i => c.value_mem (Sum.inl i))

theorem muTwo_bounds (c : CoefficientData L M) :
    (M:ℝ)*(399/400) ≤ c.muTwo ∧ c.muTwo ≤ (M:ℝ)*(401/400) :=
  sum_bounds _ (fun i => c.value_mem (Sum.inr (Sum.inl i)))

theorem gamma_bounds (c : CoefficientData L M) :
    (5*L:ℝ)*(399/400) ≤ c.gamma ∧ c.gamma ≤ (5*L:ℝ)*(401/400) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, gamma] using
    sum_bounds _ (fun i : Fin (5*L) => c.value_mem (Sum.inr (Sum.inr (Sum.inl i))))

theorem nu_bounds (c : CoefficientData L M) :
    (L:ℝ)*(399/400) ≤ c.nu ∧ c.nu ≤ (L:ℝ)*(401/400) :=
  sum_bounds _ (fun i => c.value_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))

theorem beta_bounds (c : CoefficientData L M) : c.beta ∈ Icc (399/400 : ℝ) (401/400 : ℝ) :=
  c.value_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))

theorem seed_muOne_lower (c : CoefficientData seedL seedM) : 10000*(65536:ℝ) ≤ c.muOne := by
  have h := c.muOne_bounds.1
  norm_num [seedM, seedL] at h ⊢
  linarith

theorem seed_muTwo_lower (c : CoefficientData seedL seedM) : 10000*(65536:ℝ) ≤ c.muTwo := by
  have h := c.muTwo_bounds.1
  norm_num [seedM, seedL] at h ⊢
  linarith

theorem seed_gamma_mem (c : CoefficientData seedL seedM) : c.gamma ∈ Icc (0:ℝ) (10*65536) := by
  have h := c.gamma_bounds
  norm_num [seedL] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem seed_nu_mem (c : CoefficientData seedL seedM) : c.nu ∈ Icc (32768:ℝ) (2*65536) := by
  have h := c.nu_bounds
  norm_num [seedL] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem seed_beta_mem (c : CoefficientData seedL seedM) : c.beta ∈ Icc (0:ℝ) 2 := by
  have h := c.beta_bounds
  constructor <;> linarith [h.1, h.2]

theorem seed_nu_pos (c : CoefficientData seedL seedM) : 0 < c.nu := by
  linarith [c.seed_nu_mem.1]

theorem seed_ratio_mem (c : CoefficientData seedL seedM) : c.gamma/c.nu ∈ parameterInterval := by
  have hγ := c.gamma_bounds
  have hν := c.nu_bounds
  norm_num [seedL] at hγ hν
  constructor
  · apply (le_div_iff₀ c.seed_nu_pos).mpr
    linarith [hγ.1, hν.2]
  · apply (div_le_iff₀ c.seed_nu_pos).mpr
    linarith [hγ.2, hν.1]

theorem seed_root_ratio_le (c : CoefficientData seedL seedM) : c.beta/c.nu ≤ (1/16384:ℝ) := by
  apply (div_le_iff₀ c.seed_nu_pos).mpr
  linarith [c.seed_beta_mem.2, c.seed_nu_mem.1]

theorem seed_penalty_pos (c : CoefficientData seedL seedM) :
    0 < min c.muOne c.muTwo - 90*c.beta - 144*(c.gamma+3*c.beta+16*c.nu) :=
  endpoint_coefficient_penalty_pos (L := 65536) (by norm_num)
    c.seed_muOne_lower c.seed_muTwo_lower c.seed_gamma_mem.2 c.seed_nu_mem.2 c.seed_beta_mem.2

def finitePsi (c : CoefficientData L M) (ω : ℕ → Digit) (m : ℕ) : ℝ :=
  c.muOne+c.muTwo+c.gamma + c.beta^2*cfTruncation ω (c.gamma/c.nu) m /
    (c.nu+2*c.beta*cfTruncation ω (c.gamma/c.nu) m)

def infinitePsi (c : CoefficientData L M) (ω : ℕ → Digit) : ℝ :=
  c.muOne+c.muTwo+c.gamma + c.beta^2*xi ω (c.gamma/c.nu) /
    (c.nu+2*c.beta*xi ω (c.gamma/c.nu))

/-- The scalar maximum for every coefficient vector in the stated cube. -/
theorem seed_weighted_maximum (c : CoefficientData seedL seedM)
    (ω : ℕ → Digit) (m : ℕ) (hm : 0 < m) :
    (∀ y : FourWeights (ReserveVertex m),
      y.weightedPolynomial ((reserveCaterpillar ω m).adjMatrix ℝ) (reserveRoot m hm)
        c.muOne c.muTwo c.gamma c.nu c.beta ≤ c.finitePsi ω m) ∧
    (∃ y : FourWeights (ReserveVertex m),
      y.weightedPolynomial ((reserveCaterpillar ω m).adjMatrix ℝ) (reserveRoot m hm)
        c.muOne c.muTwo c.gamma c.nu c.beta = c.finitePsi ω m) :=
  caterpillar_weighted_maximum ω m hm c.seed_gamma_mem.1 c.seed_nu_pos c.seed_beta_mem.1
    c.seed_ratio_mem c.seed_root_ratio_le c.seed_penalty_pos.le

end CoefficientData
end SingleTuran.Endpoint
