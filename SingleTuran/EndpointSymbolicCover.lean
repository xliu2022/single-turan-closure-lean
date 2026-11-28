/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.EndpointCFOverlap
public import Mathlib.Topology.Compactness.Compact

/-! # Symbolic interval covering

Ordered cylinder endpoints, adjacent branch overlap, and a vanishing
cylinder width force the image of a symbolic function to be a full interval.
This is the interval-covering step used in Claim 3.1 of the endpoint source.
-/

@[expose] public section

namespace SingleTuran.Endpoint

open Set Filter
open scoped Topology

theorem exists_mem_interval_of_adjacent_overlap {n : ℕ}
    (lo hi : Fin (n + 1) → ℝ)
    (hoverlap : ∀ i : Fin n, lo i.succ ≤ hi i.castSucc)
    {x : ℝ} (hx : x ∈ Icc (lo 0) (hi (Fin.last n))) :
    ∃ i : Fin (n + 1), x ∈ Icc (lo i) (hi i) := by
  classical
  let T := Finset.univ.filter (fun i : Fin (n + 1) => x ≤ hi i)
  have hne : T.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩
  let k := T.min' hne
  have hk : x ≤ hi k := (Finset.mem_filter.mp (T.min'_mem hne)).2
  refine ⟨k, ?_, hk⟩
  by_cases hk0 : k = 0
  · simpa only [hk0] using hx.1
  · obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hk0
    have hpre : ¬ x ≤ hi j.castSucc := by
      intro hpre
      have hjT : j.castSucc ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre⟩
      have hmin : k ≤ j.castSucc := T.min'_le _ hjT
      rw [hj] at hmin
      have hvals : j.val + 1 ≤ j.val := hmin
      omega
    rw [hj]
    exact (hoverlap j).trans (le_of_not_ge hpre)

@[simp] theorem cfCons_constant (d : Digit) : cfCons d (fun _ => d) = (fun _ => d) := by
  funext n
  cases n <;> rfl

@[simp] theorem cfSplice_zero (ω η : ℕ → Digit) : cfSplice ω 0 η = η := by
  funext j
  simp [cfSplice]

theorem cfSplice_extend (ω : ℕ → Digit) (n : ℕ) (d : Digit) (η ζ : ℕ → Digit) :
    cfSplice (cfSplice ω n (cfCons d η)) (n + 1) ζ = cfSplice ω n (cfCons d ζ) := by
  funext j
  by_cases hj : j < n
  · simp only [cfSplice, if_pos hj, if_pos (by omega : j < n + 1)]
  · by_cases hje : j = n
    · subst j
      simp [cfSplice, cfCons]
    · have hj' : ¬ j < n + 1 := by omega
      have hsub : j - n = (j - (n + 1)) + 1 := by omega
      simp only [cfSplice, if_neg hj, if_neg hj', hsub, cfCons]

theorem cfSplice_lower_le (ω : ℕ → Digit) (n : ℕ) :
    cfSplice ω n (fun _ => (0 : Digit)) ≤ ω := by
  intro j
  by_cases hj : j < n
  · simp only [cfSplice, if_pos hj, le_refl]
  · simp only [cfSplice, if_neg hj]
    exact Fin.zero_le _

theorem le_cfSplice_upper (ω : ℕ → Digit) (n : ℕ) :
    ω ≤ cfSplice ω n (fun _ => (9 : Digit)) := by
  intro j
  by_cases hj : j < n
  · simp only [cfSplice, if_pos hj, le_refl]
  · simp only [cfSplice, if_neg hj]
    exact Fin.le_last _

theorem cfSplice_lower_mono_step (ω : ℕ → Digit) (n : ℕ) :
    cfSplice ω n (fun _ => (0 : Digit)) ≤ cfSplice ω (n + 1) (fun _ => (0 : Digit)) := by
  intro j
  by_cases hj : j < n
  · simp only [cfSplice, if_pos hj, if_pos (by omega : j < n + 1), le_refl]
  · by_cases hj' : j < n + 1
    · simp only [cfSplice, if_neg hj, if_pos hj']
      exact Fin.zero_le _
    · simp only [cfSplice, if_neg hj, if_neg hj', le_refl]

theorem cfSplice_upper_antitone_step (ω : ℕ → Digit) (n : ℕ) :
    cfSplice ω (n + 1) (fun _ => (9 : Digit)) ≤ cfSplice ω n (fun _ => (9 : Digit)) := by
  intro j
  by_cases hj : j < n
  · simp only [cfSplice, if_pos hj, if_pos (by omega : j < n + 1), le_refl]
  · by_cases hj' : j < n + 1
    · simp only [cfSplice, if_neg hj, if_pos hj']
      exact Fin.le_last _
    · simp only [cfSplice, if_neg hj, if_neg hj', le_refl]

/-- An arbitrary function evaluated at a fixed-tail prefix is continuous,
because it factors through a finite discrete set of prefixes. -/
theorem continuous_comp_cfSplice (F : (ℕ → Digit) → ℝ) (n : ℕ) (η : ℕ → Digit) :
    Continuous (fun ω : ℕ → Digit => F (cfSplice ω n η)) := by
  let G : (Fin n → Digit) → ℝ := fun p =>
    F (fun j => if hj : j < n then p ⟨j, hj⟩ else η (j - n))
  have hG : Continuous G := continuous_of_discreteTopology
  have hrestrict : Continuous (fun ω : ℕ → Digit => fun i : Fin n => ω i.val) :=
    continuous_pi (fun i => continuous_apply i.val)
  convert hG.comp hrestrict using 1
  funext ω
  apply congrArg F
  funext j
  by_cases hj : j < n <;> simp only [G, cfSplice, Function.comp_def, hj, ↓reduceDIte, ↓reduceIte]

/-- A generic form of the symbolic covering argument. All endpoint and
branch hypotheses concern the actual function `F`. -/
theorem range_eq_Icc_of_symbolic_overlap (F : (ℕ → Digit) → ℝ) (hmono : Monotone F)
    (hbranch : ∀ (ω : ℕ → Digit) (n : ℕ) (d : Fin 9),
      F (cfSplice ω n (cfCons d.succ (fun _ => (0 : Digit)))) ≤
        F (cfSplice ω n (cfCons d.castSucc (fun _ => (9 : Digit)))))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hshrink : ∀ (ω : ℕ → Digit) (n : ℕ),
      F (cfSplice ω n (fun _ => (9 : Digit))) -
        F (cfSplice ω n (fun _ => (0 : Digit))) ≤ ε n) :
    range F = Icc (F (fun _ => (0 : Digit))) (F (fun _ => (9 : Digit))) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨ω, rfl⟩
    exact ⟨hmono (fun j => Fin.zero_le (ω j)), hmono (fun j => Fin.le_last (ω j))⟩
  · intro x hx
    let C : ℕ → Set (ℕ → Digit) := fun n => {ω |
      F (cfSplice ω n (fun _ => (0 : Digit))) ≤ x ∧
        x ≤ F (cfSplice ω n (fun _ => (9 : Digit)))}
    have hclosed (n : ℕ) : IsClosed (C n) :=
      (isClosed_le (continuous_comp_cfSplice F n _) continuous_const).inter
        (isClosed_le continuous_const (continuous_comp_cfSplice F n _))
    have hdecreasing (n : ℕ) : C (n + 1) ⊆ C n := by
      intro ω hω
      exact ⟨(hmono (cfSplice_lower_mono_step ω n)).trans hω.1,
        hω.2.trans (hmono (cfSplice_upper_antitone_step ω n))⟩
    have hnonempty (n : ℕ) : (C n).Nonempty := by
      induction n with
      | zero =>
        refine ⟨fun _ => 0, ?_⟩
        simpa only [C, mem_setOf_eq, cfSplice_zero, Set.mem_Icc] using hx
      | succ n ih =>
        obtain ⟨ω, hω⟩ := ih
        let lo : Digit → ℝ := fun d => F (cfSplice ω n (cfCons d (fun _ => (0 : Digit))))
        let hi : Digit → ℝ := fun d => F (cfSplice ω n (cfCons d (fun _ => (9 : Digit))))
        have hx' : x ∈ Icc (lo 0) (hi (Fin.last 9)) := by
          have hlast : (Fin.last 9 : Digit) = (9 : Digit) := by decide
          simpa only [C, mem_setOf_eq, lo, hi, hlast, cfCons_constant, Set.mem_Icc] using hω
        obtain ⟨d, hd⟩ := exists_mem_interval_of_adjacent_overlap lo hi (hbranch ω n) hx'
        refine ⟨cfSplice ω n (cfCons d (fun _ => (0 : Digit))), ?_⟩
        change x ∈ Icc
          (F (cfSplice (cfSplice ω n (cfCons d (fun _ => (0 : Digit)))) (n + 1) (fun _ => 0)))
          (F (cfSplice (cfSplice ω n (cfCons d (fun _ => (0 : Digit)))) (n + 1) (fun _ => 9)))
        simpa only [cfSplice_extend, lo, hi] using hd
    obtain ⟨ω, hω⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      hdecreasing hnonempty (hclosed 0).isCompact hclosed
    have hω' : ∀ n, ω ∈ C n := mem_iInter.mp hω
    have hbound (n : ℕ) : |F ω - x| ≤ ε n := by
      have hlo := hmono (cfSplice_lower_le ω n)
      have hhi := hmono (le_cfSplice_upper ω n)
      have hxlo := (hω' n).1
      have hxhi := (hω' n).2
      have hwidth := hshrink ω n
      rw [abs_le]
      constructor <;> linarith
    have hlim : Tendsto (fun _ : ℕ => |F ω - x|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) hbound hε
    have heq : |F ω - x| = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    exact ⟨ω, sub_eq_zero.mp (abs_eq_zero.mp heq)⟩

/-- In particular, the continued-fraction values fill their whole endpoint interval. -/
theorem range_xi_eq_interval {s : ℝ} (hs : s ∈ parameterInterval) :
    range (fun ω : ℕ → Digit => xi ω s) =
      Icc (xi (fun _ => (0 : Digit)) s) (xi (fun _ => (9 : Digit)) s) := by
  apply range_eq_Icc_of_symbolic_overlap (fun ω => xi ω s)
    (fun _ _ h => xi_monotone_digits h hs)
    (fun ω n d => xi_adjacent_prefix_overlap ω n hs (by rfl))
    (ε := fun n => (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num : (9 / 16 : ℝ) < 1)).const_mul (3 / 4 : ℝ)
  · intro ω n
    rw [xi_splice ω n _ hs, xi_splice ω n _ hs]
    have hmin := xi_mem_tailInterval (fun _ => (0 : Digit)) hs
    have hmax := xi_mem_tailInterval (fun _ => (9 : Digit)) hs
    have habs : |xi (fun _ => (9 : Digit)) s - xi (fun _ => (0 : Digit)) s| ≤ (3 / 4 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hmin.1, hmin.2, hmax.1, hmax.2]
    have h := cfPrefix_lipschitz ω hs hmax hmin n
    have hmul := mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ n)
    exact (le_abs_self _).trans ((h.trans hmul).trans_eq (by ring))

end SingleTuran.Endpoint
