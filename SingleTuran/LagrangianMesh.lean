/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.MultiplicativeMesh
public import SingleTuran.LagrangianClosure

/-! # Fixed finite coefficient graphs

The scalar mesh is realized in the actual closure of finite Lagrangians.
Finite approximation then selects actual graphs, with the first value fixed
at the single-edge threshold and a strict final value above the requested
target. All choices precede the subsequent propagation and approximation.
-/

@[expose] public section

namespace SingleTuran

open Set SingleSpectrum SingleSpectrum.RGraph

theorem standardMesh_subset_lagrangianClosure (n : ℕ) :
    ∀ x ∈ standardMesh n, x ∈ lagrangianClosure (n + 2) := by
  apply standardMesh_subset lagrangianClosure
  · have h := alpha_mem_lagrangianClosure (by norm_num : 0 < 2)
    norm_num [alpha, Nat.factorial] at h
    exact h
  · exact two_thirds_mem_lagrangianClosure
  · exact one_mem_lagrangianClosure 2
  · intro k x hx
    exact scaled_lagrangianClosure_succ (by omega : 0 < k + 2) hx
  · intro k x hx
    exact lifted_lagrangianClosure_succ (by omega : 0 < k + 2) hx

/-- Lemma 4.2, in ordered-family form. -/
theorem exists_lagrangian_closure_mesh {s : ℕ} (hs : 2 ≤ s) :
    ∃ m : ℕ, ∃ c : Fin (m + 1) → ℝ, StrictMono c ∧ c 0 = alpha s ∧
      c (Fin.last m) = 1 ∧ (∀ i, c i ∈ lagrangianClosure s) ∧
      ∀ i : Fin m, c i.succ ≤ (3 / 2 : ℝ) * c i.castSucc := by
  have heq : s - 2 + 2 = s := Nat.sub_add_cancel hs
  have hmesh := standardMesh_isMultiplicativeMesh (s - 2)
  rw [heq] at hmesh
  obtain ⟨m, c, hmono, hfirst, hlast, hmem, hratio⟩ := hmesh.ordered
  refine ⟨m, c, hmono, hfirst, hlast, ?_, hratio⟩
  intro i
  simpa only [heq] using standardMesh_subset_lagrangianClosure (s - 2) (c i) (hmem i)

/-- The fixed real-valued mesh consists of actual finite Lagrangians, with
strict slack between `3/2` and `31/20`. -/
theorem exists_finite_lagrangian_mesh {s : ℕ} (hs : 2 ≤ s) {β : ℝ} (hβ : β < 1) :
    ∃ m : ℕ, ∃ c : Fin (m + 1) → ℝ, StrictMono c ∧ c 0 = alpha s ∧
      β < c (Fin.last m) ∧ (∀ i, c i ∈ lagrangianValues s) ∧
      ∀ i : Fin m, c i.succ < (31 / 20 : ℝ) * c i.castSucc := by
  have hs0 : 0 < s := by omega
  have haS : alpha s ∈ lagrangianValues s := by
    letI : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs0
    rw [← lagrangian_singleEdge hs0]
    exact lagrangian_mem_values (singleEdge s)
  obtain ⟨m, c, hmono, hfirst, hlast, hmem, hratio⟩ := exists_lagrangian_closure_mesh hs
  obtain ⟨v, hv⟩ := approximate_ordered_mesh c hmono hfirst (alpha_pos hs0) haS
    (by simpa only [hlast] using hβ) hmem hratio (by norm_num : (3 / 2 : ℝ) < 31 / 20)
  exact ⟨m, v, hv⟩

/-- Actual finite coefficient graphs for the finite propagation argument. -/
theorem exists_coefficient_graph_mesh {s : ℕ} (hs : 2 ≤ s) {β : ℝ} (hβ : β < 1) :
    ∃ m : ℕ, ∃ n : Fin (m + 1) → ℕ,
      ∃ F : ∀ i, RGraph s (Fin (n i + 1)),
        StrictMono (fun i => (F i).lagrangian) ∧ (F 0).lagrangian = alpha s ∧
        β < (F (Fin.last m)).lagrangian ∧
        ∀ i : Fin m, (F i.succ).lagrangian ≤ (31 / 20 : ℝ) * (F i.castSucc).lagrangian := by
  obtain ⟨m, c, hmono, hfirst, hlast, hmem, hratio⟩ := exists_finite_lagrangian_mesh hs hβ
  choose n F hF using hmem
  refine ⟨m, n, F, ?_, ?_, ?_, ?_⟩
  · simpa only [hF] using hmono
  · simpa only [hF] using hfirst
  · simpa only [hF] using hlast
  · intro i
    simpa only [hF] using (hratio i).le

end SingleTuran
