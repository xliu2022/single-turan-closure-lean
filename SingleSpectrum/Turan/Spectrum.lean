/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.Basic
public import Mathlib.Data.Set.Countable

/-!
# The spectrum of single forbidden hypergraphs

The ordinary single-hypergraph spectrum is countable and lies in `[0,1)`.
Its topological closure is a separate definition: the interval theorem in the
paper concerns this closure, not the countable spectrum itself.
-/

@[expose] public section

namespace SingleSpectrum

/-- Densities of single finite forbidden `r`-graphs having an edge. -/
def singleTuranSpectrum (r : ℕ) : Set ℝ :=
  {x | ∃ n : ℕ, ∃ F : RGraph r (Fin n), F.edges.Nonempty ∧ F.turanDensity = x}

/-- The closure of the single-forbidden-hypergraph spectrum. -/
def closedSingleTuranSpectrum (r : ℕ) : Set ℝ := closure (singleTuranSpectrum r)

theorem turanDensity_mem_singleTuranSpectrum {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {F : RGraph r V} (hF : F.edges.Nonempty) :
    F.turanDensity ∈ singleTuranSpectrum r := by
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, F.map e.toEmbedding, ?_, RGraph.turanDensity_map_equiv F e⟩
  exact Finset.image_nonempty.mpr hF

theorem singleTuranSpectrum_subset_Ico (r : ℕ) :
    singleTuranSpectrum r ⊆ Set.Ico (0 : ℝ) 1 := by
  rintro x ⟨n, F, hF, rfl⟩
  exact ⟨F.turanDensity_nonneg, RGraph.turanDensity_lt_one hF⟩

theorem countable_singleTuranSpectrum (r : ℕ) : (singleTuranSpectrum r).Countable := by
  have h := Set.countable_range (fun p : Σ n : ℕ, RGraph r (Fin n) => p.2.turanDensity)
  apply h.mono
  rintro x ⟨n, F, _, rfl⟩
  exact ⟨⟨n, F⟩, rfl⟩

theorem isClosed_closedSingleTuranSpectrum (r : ℕ) :
    IsClosed (closedSingleTuranSpectrum r) := isClosed_closure

theorem singleTuranSpectrum_subset_closure (r : ℕ) :
    singleTuranSpectrum r ⊆ closedSingleTuranSpectrum r := subset_closure

theorem closedSingleTuranSpectrum_subset_Icc (r : ℕ) :
    closedSingleTuranSpectrum r ⊆ Set.Icc (0 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have h := singleTuranSpectrum_subset_Ico r hx
  exact ⟨h.1, h.2.le⟩

end SingleSpectrum
