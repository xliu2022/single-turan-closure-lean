/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CollisionClasses
public import SingleTuran.AlphaAnalysis
public import SingleTuran.TargetSupremum

/-! # Transfers for the closure of finite Lagrangians

Every transfer below is obtained from a concrete finite hypergraph and a
limit. In particular the two inclusions used to construct the finite mesh
are not axioms about an abstract closed set.
-/

@[expose] public section

namespace SingleTuran

open Set Filter SingleSpectrum SingleSpectrum.RGraph
open scoped Topology

theorem zero_mem_lagrangianClosure (d : ℕ) : (0 : ℝ) ∈ lagrangianClosure d := by
  apply subset_closure
  exact ⟨0, (RGraph.empty : RGraph d (Fin 1)), by simp⟩

theorem one_mem_lagrangianClosure (d : ℕ) : (1 : ℝ) ∈ lagrangianClosure d := by
  have hlow (n : ℕ) : uniformCompleteValue d (n + 1) ≤
      (RGraph.complete : RGraph d (Fin (n + 1))).lagrangian := by
    rw [← polynomial_complete_uniformWeight]
    exact RGraph.polynomial_le_lagrangian _ uniformWeight_mem_simplex
  have hlim : Tendsto
      (fun n : ℕ => (RGraph.complete : RGraph d (Fin (n + 1))).lagrangian)
      atTop (𝓝 1) :=
    (tendsto_uniformCompleteValue d).squeeze' tendsto_const_nhds
      (Filter.Eventually.of_forall hlow)
      (Filter.Eventually.of_forall (fun _ => RGraph.lagrangian_le_one _))
  exact (isClosed_lagrangianClosure d).mem_of_tendsto hlim
    (Eventually.of_forall (fun n => subset_closure ⟨n, RGraph.complete, rfl⟩))

theorem alpha_mem_lagrangianClosure {d : ℕ} (hd : 0 < d) :
    alpha d ∈ lagrangianClosure d := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [← lagrangian_singleEdge hd]
  exact subset_closure (lagrangian_mem_values (singleEdge d))

theorem theta_mem_lagrangianClosure_fixed {s : ℕ} (hs : 0 < s)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (F : RGraph s W) {b : ℝ} (hb : b ∈ lagrangianClosure (s + 1)) :
    theta (s + 1) b F.lagrangian ∈ lagrangianClosure (s + 1) := by
  have hclosed : IsClosed {x : ℝ | theta (s + 1) x F.lagrangian ∈
      lagrangianClosure (s + 1)} :=
    (isClosed_lagrangianClosure _).preimage (continuous_theta_left _ _)
  apply closure_minimal (t := {x : ℝ | theta (s + 1) x F.lagrangian ∈
    lagrangianClosure (s + 1)}) ?_ hclosed hb
  rintro x ⟨n, G, rfl⟩
  change theta (s + 1) G.lagrangian F.lagrangian ∈ lagrangianClosure (s + 1)
  rw [← lagrangian_thetaGraph G F hs]
  exact subset_closure (lagrangian_mem_values (thetaGraph G F))

theorem theta_mem_lagrangianClosure {s : ℕ} (hs : 0 < s)
    {b c : ℝ} (hb : b ∈ lagrangianClosure (s + 1)) (hc : c ∈ lagrangianClosure s) :
    theta (s + 1) b c ∈ lagrangianClosure (s + 1) := by
  have hclosed : IsClosed {x : ℝ | theta (s + 1) b x ∈ lagrangianClosure (s + 1)} :=
    (isClosed_lagrangianClosure _).preimage (continuous_theta_right _ _)
  apply closure_minimal (t := {x : ℝ | theta (s + 1) b x ∈
    lagrangianClosure (s + 1)}) ?_ hclosed hc
  rintro x ⟨n, F, rfl⟩
  exact theta_mem_lagrangianClosure_fixed hs F hb

theorem scaled_lagrangianClosure_succ {s : ℕ} (hs : 0 < s)
    {c : ℝ} (hc : c ∈ lagrangianClosure s) :
    upsilon (s + 1) 0 * c ∈ lagrangianClosure (s + 1) := by
  have h := theta_mem_lagrangianClosure hs (zero_mem_lagrangianClosure _) hc
  have hc0 := (lagrangianClosure_subset_unit s hc).1
  simpa only [theta_zero (by omega : 2 ≤ s + 1) hc0, mul_comm] using h

theorem lifted_lagrangianClosure_succ {s : ℕ} (hs : 0 < s)
    {c : ℝ} (hc : c ∈ lagrangianClosure s) : c ∈ lagrangianClosure (s + 1) := by
  have hc0 := (lagrangianClosure_subset_unit s hc).1
  have hmem (n : ℕ) : (fun b => theta (s + 1) b c)^[n] 0 ∈
      lagrangianClosure (s + 1) := by
    induction n with
    | zero => simpa using zero_mem_lagrangianClosure (s + 1)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact theta_mem_lagrangianClosure hs ih hc
  exact (isClosed_lagrangianClosure _).mem_of_tendsto
    (tendsto_theta_iterates (by omega : 2 ≤ s + 1) (show (0 : ℝ) ∈ Icc 0 c from ⟨le_rfl, hc0⟩))
    (Eventually.of_forall hmem)

theorem scaled_lagrangianClosure {d : ℕ} (hd : 3 ≤ d)
    {c : ℝ} (hc : c ∈ lagrangianClosure (d - 1)) :
    upsilon d 0 * c ∈ lagrangianClosure d := by
  have heq : d - 1 + 1 = d := by omega
  simpa only [heq] using scaled_lagrangianClosure_succ (by omega : 0 < d - 1) hc

theorem lifted_lagrangianClosure {d : ℕ} (hd : 3 ≤ d)
    {c : ℝ} (hc : c ∈ lagrangianClosure (d - 1)) : c ∈ lagrangianClosure d := by
  have heq : d - 1 + 1 = d := by omega
  simpa only [heq] using lifted_lagrangianClosure_succ (by omega : 0 < d - 1) hc

theorem two_thirds_mem_lagrangianClosure : (2 / 3 : ℝ) ∈ lagrangianClosure 2 := by
  have h := theta_mem_lagrangianClosure (by norm_num : 0 < 1)
    (alpha_mem_lagrangianClosure (by norm_num : 0 < 2)) (one_mem_lagrangianClosure 1)
  have ha : alpha 2 = (1 / 2 : ℝ) := by norm_num [alpha, Nat.factorial]
  rw [ha, theta_formula (by norm_num) (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

end SingleTuran
