/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Embedding

/-! # Actual finite blow-ups

Each original vertex is replaced by `n` independent copies. Every
homomorphism lifts to an injective copy in a sufficiently large blow-up of
its target. These are finite combinatorial constructions, independent of
any assertion of asymptotic blow-up invariance.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r n : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

def blowUp [Fintype V] (H : RGraph r V) (n : ℕ) : RGraph r (V × Fin n) :=
  H.samplePullback Prod.fst

@[simp] theorem mem_blowUp [Fintype V] {H : RGraph r V} {e : Finset (V × Fin n)} :
    e ∈ (H.blowUp n).edges ↔ e.card = r ∧ e.image Prod.fst ∈ H.edges :=
  mem_samplePullback

def blowUpProjection [Fintype V] (H : RGraph r V) (n : ℕ) : Hom (H.blowUp n) H :=
  H.sampleHom Prod.fst

@[simp] theorem blowUpProjection_apply [Fintype V] (H : RGraph r V) (n : ℕ)
    (v : V × Fin n) : H.blowUpProjection n v = v.1 := rfl

def blowUpEmbedding [Fintype V] (H : RGraph r V) (i : Fin n) :
    Embedding H (H.blowUp n) where
  toFun := fun v => (v, i)
  injective := fun _ _ h => congrArg Prod.fst h
  map_edge := by
    intro e he
    apply mem_blowUp.mpr
    constructor
    · rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      exact H.uniform e he
    · simpa [Finset.image_image, Function.comp_def] using he

/-- Distinct labels separate all source vertices, even when their images in
the original target coincide. -/
def Hom.toBlowUpEmbedding [Fintype W] {F : RGraph r V} {H : RGraph r W}
    (f : Hom F H) (label : V ↪ Fin n) : Embedding F (H.blowUp n) where
  toFun := fun v => (f v, label v)
  injective := by
    intro u v huv
    exact label.injective (congrArg Prod.snd huv)
  map_edge := by
    intro e he
    apply mem_blowUp.mpr
    constructor
    · rw [Finset.card_image_of_injective _ (fun _ _ h => label.injective (congrArg Prod.snd h))]
      exact F.uniform e he
    · simpa only [Finset.image_image, Function.comp_def] using f.map_mem he

theorem hom_iff_embedding_blowUp [Fintype V] [Fintype W]
    {F : RGraph r V} {H : RGraph r W} (hn : Fintype.card V ≤ n) :
    Nonempty (Hom F H) ↔ Nonempty (Embedding F (H.blowUp n)) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toBlowUpEmbedding ((Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hn))⟩
  · rintro ⟨f⟩
    exact ⟨(H.blowUpProjection n).comp f.toHom⟩

end SingleSpectrum.RGraph
