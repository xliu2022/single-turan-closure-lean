/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.FiniteCollision
public import SingleSpectrum.Hypergraph.Blowup
public import SingleSpectrum.Turan.Basic

/-! # Homomorphism densities and finite supersaturation

A complete box in the relation of edge-preserving maps realizes an injective
copy of every fixed hypergraph mapping into the relation's source. The finite
box lower bound and the collision union bound therefore give a quantitative
upper bound on homomorphism densities in an ordinary forbidden-copy-free host.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {V W A : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq A]

def HomPredicate (F : RGraph r V) (H : RGraph r W) (f : V → W) : Prop :=
  ∀ e ∈ F.edges, e.image f ∈ H.edges

theorem Hom.homPredicate {F : RGraph r V} {H : RGraph r W} (f : Hom F H) :
    HomPredicate F H f := f.map_edge

def HomPredicate.toHom {F : RGraph r V} {H : RGraph r W} {f : V → W}
    (hf : HomPredicate F H f) : Hom F H where
  toFun := f
  map_edge := hf

noncomputable def homDensity [Fintype V] [Fintype W] (F : RGraph r V) (H : RGraph r W) : ℝ := by
  classical
  exact 𝔼 f : V → W, if HomPredicate F H f then (1 : ℝ) else 0

theorem homDensity_nonneg [Fintype V] [Fintype W] (F : RGraph r V) (H : RGraph r W) :
    0 ≤ homDensity F H := by
  classical
  apply Finset.expect_nonneg
  intro f _
  split_ifs <;> norm_num

theorem homDensity_le_one [Fintype V] [Fintype W] [Nonempty W]
    (F : RGraph r V) (H : RGraph r W) : homDensity F H ≤ 1 := by
  classical
  apply Finset.expect_le Finset.univ_nonempty
  intro f _
  split_ifs <;> norm_num

/-- A complete injective array lifts any source homomorphism to an actual
embedding. A separate choice function is used for each edge; homomorphisms
are injective on edges, so these choices are consistent. -/
noncomputable def embeddingOfCompleteBox {k s : ℕ} [Nonempty (Fin s)]
    {F : RGraph r V} {T : RGraph r (Fin k)} {G : RGraph r A}
    (f : Hom F T) (label : V ↪ Fin s) (a : Fin k → Fin s → A)
    (ha : Function.Injective (fun p : Fin k × Fin s => a p.1 p.2))
    (hbox : ∀ c : Fin k → Fin s, HomPredicate T G (fun i => a i (c i))) :
    Embedding F G where
  toFun := fun v => a (f v) (label v)
  injective := by
    intro u v huv
    have hp : (f u, label u) = (f v, label v) := ha huv
    exact label.injective (congrArg (fun p : Fin k × Fin s => p.2) hp)
  map_edge := by
    classical
    intro e he
    let z : Fin s := Classical.choice (inferInstance : Nonempty (Fin s))
    let c : Fin k → Fin s := fun i =>
      if h : ∃ v ∈ e, f v = i then label (Classical.choose h) else z
    have hc (v : V) (hv : v ∈ e) : c (f v) = label v := by
      have hex : ∃ w ∈ e, f w = f v := ⟨v, hv, rfl⟩
      have hchoose := Classical.choose_spec hex
      simp only [c, dite_eq_left hex]
      exact congrArg label (f.injOn_edge he hchoose.1 hv hchoose.2)
    have hmap := hbox c (e.image f) (f.map_mem he)
    have himage : e.image (fun v => a (f v) (label v)) =
        (e.image f).image (fun i => a i (c i)) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro v hv
      simp only [Function.comp_def, hc v hv]
    change e.image (fun v => a (f v) (label v)) ∈ G.edges
    rw [himage]
    exact hmap

/-- Quantitative supersaturation: if `F` maps into `T`, then the density of
maps from `T` to an ordinary `F`-free host tends uniformly to zero as its
number of vertices tends to infinity. -/
theorem homDensity_pow_le_collision_of_free [Fintype V] [Fintype A] [Nonempty A]
    {k : ℕ} {F : RGraph r V} {T : RGraph r (Fin k)} {G : RGraph r A}
    (hfree : F.Free G) (hFT : Nonempty (Hom F T)) :
    (homDensity T G) ^ ((Fintype.card V + 1) ^ k) ≤
      ((k * (Fintype.card V + 1) : ℕ) : ℝ) ^ 2 / Fintype.card A := by
  classical
  by_contra h
  have hlarge := lt_of_not_ge h
  change ((k * (Fintype.card V + 1) : ℕ) : ℝ) ^ 2 / Fintype.card A <
    (𝔼 t : Fin k → A, if HomPredicate T G t then (1 : ℝ) else 0) ^
      ((Fintype.card V + 1) ^ k) at hlarge
  obtain ⟨a, hbox, ha⟩ := exists_injective_completeBox (HomPredicate T G) hlarge
  let label : V ↪ Fin (Fintype.card V + 1) :=
    (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb (Nat.le_succ _))
  exact hfree ⟨embeddingOfCompleteBox (Classical.choice hFT) label a ha hbox⟩

theorem homDensity_lt_of_free_of_large_card [Fintype V] [Fintype A] [Nonempty A]
    {k : ℕ} {F : RGraph r V} {T : RGraph r (Fin k)} {G : RGraph r A}
    (hfree : F.Free G) (hFT : Nonempty (Hom F T)) {δ : ℝ} (hδ : 0 < δ)
    (hcard : ((k * (Fintype.card V + 1) : ℕ) : ℝ) ^ 2 /
      δ ^ ((Fintype.card V + 1) ^ k) < Fintype.card A) :
    homDensity T G < δ := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hpow : 0 < δ ^ ((Fintype.card V + 1) ^ k) := pow_pos hδ _
  have hsmall : ((k * (Fintype.card V + 1) : ℕ) : ℝ) ^ 2 / Fintype.card A <
      δ ^ ((Fintype.card V + 1) ^ k) := by
    apply (div_lt_iff₀ hn).mpr
    have h := (div_lt_iff₀ hpow).mp hcard
    nlinarith
  by_contra h
  have hpower := pow_le_pow_left₀ hδ.le (le_of_not_gt h) ((Fintype.card V + 1) ^ k)
  exact not_le_of_gt hsmall (hpower.trans (homDensity_pow_le_collision_of_free hfree hFT))

end SingleSpectrum.RGraph
