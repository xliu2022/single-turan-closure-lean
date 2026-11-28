/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Product
public import SingleSpectrum.Turan.LagrangianLowerBound

/-! # Finite hypergraph classes and the density identity

`DensityLagrangianBridge` records the identity from Lemma 2.1. The identity
is proved for every uniformity in `Turan.DensityBridge`. Stating the
interface here keeps the class arguments independent of that proof.
-/

@[expose] public section

namespace SingleSpectrum

abbrev HypergraphClass (r : ℕ) :=
  {V : Type} → [Fintype V] → [DecidableEq V] → RGraph r V → Prop

def ClassLagrangianValues {r : ℕ} (P : HypergraphClass r) : Set ℝ :=
  {x | ∃ n : ℕ, ∃ T : RGraph r (Fin n), P T ∧ T.lagrangian = x}

def HomClosed {r : ℕ} (P : HypergraphClass r) : Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : RGraph r V} {T : RGraph r W}, RGraph.Hom H T → P T → P H

def HighProductExclusion {r : ℕ} (P : HypergraphClass r) (d : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)),
    (∀ i, d < (H i).lagrangian) → ¬ P (RGraph.pi H)

/-- The general density identity from Lemma 2.1. Its unconditional proof is
`densityLagrangianBridge` in `Turan.DensityBridge`. -/
def DensityLagrangianBridge (r : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F : RGraph r V),
    F.edges.Nonempty → F.turanDensity = RGraph.homAvoidingLagrangianSup F

theorem classLagrangianValues_bddAbove {r : ℕ} (P : HypergraphClass r) :
    BddAbove (ClassLagrangianValues P) := by
  refine ⟨1, ?_⟩
  rintro x ⟨n, T, _, rfl⟩
  exact T.lagrangian_le_one

end SingleSpectrum
