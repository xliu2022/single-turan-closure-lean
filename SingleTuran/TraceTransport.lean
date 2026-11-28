/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleTuran.CountProfiles
public import SingleTuran.OrderedEdges
public import SingleTuran.Collision
public import SingleSpectrum.Lagrangian.Support

/-! # Finite trace transport and cancellation

The diagonal complete factor is constructed by extending a partial row
matching to an enumeration of an actual edge.  Thus the trace map used
in Lemma 5.2 is proved from the ordinary edge definition.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph
open scoped BigOperators

section TraceMaps

variable {r d : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
  {H : RGraph r V} {K : RGraph r W}

theorem image_inter_of_part_iff (f : V → W) (A : Finset V) (B : Finset W)
    (hpart : ∀ v, f v ∈ B ↔ v ∈ A) (e : Finset V) :
    (e ∩ A).image f = e.image f ∩ B := by
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1, rfl⟩,
        (hpart v).mpr (Finset.mem_inter.mp hv).2⟩
  · intro hw
    obtain ⟨hwimage, hwB⟩ := Finset.mem_inter.mp hw
    obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hwimage
    exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨hve, (hpart v).mp hwB⟩, rfl⟩

theorem card_image_inter_of_part_iff (f : Hom H K) (A : Finset V) (B : Finset W)
    (hpart : ∀ v, f v ∈ B ↔ v ∈ A) {e : Finset V} (he : e ∈ H.edges) :
    (e.image f ∩ B).card = (e ∩ A).card := by
  rw [← image_inter_of_part_iff f A B hpart]
  exact Finset.card_image_iff.mpr
    (f.injOn_edge he |>.mono (by intro v hv; exact (Finset.mem_inter.mp hv).1))

/-- A homomorphism that respects the two parts induces a homomorphism of traces. -/
def partTraceHom (f : Hom H K) (A : Finset V) (B : Finset W)
    (hpart : ∀ v, f v ∈ B ↔ v ∈ A) (d : ℕ) :
    Hom (partTrace H A d) (partTrace K B d) where
  toFun := f
  map_edge := by
    intro s hs
    obtain ⟨e, he, hc, rfl⟩ := mem_partTrace.mp hs
    have himage := image_inter_of_part_iff f A B hpart e
    apply mem_partTrace.mpr
    refine ⟨e.image f, f.map_mem he, ?_, himage.symm⟩
    rw [← himage, Finset.card_image_iff.mpr
      (f.injOn_edge he |>.mono (by intro v hv; exact (Finset.mem_inter.mp hv).1)), hc]

end TraceMaps

section Extension

variable {r d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem image_edgeEnumeration {H : RGraph r V} {e : Finset V} (he : e ∈ H.edges) :
    Finset.univ.image (fun k => (edgeEnumeration he k).val) = e := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact (edgeEnumeration he k).property
  · intro hv
    obtain ⟨k, hk⟩ := (edgeEnumeration he).surjective ⟨v, hv⟩
    exact ⟨k, congrArg Subtype.val hk⟩

/-- A `d`-edge in `K_r × trace` prescribes an injective partial matching of
rows to an `r`-edge.  Extend it to a full edge enumeration, preserving the
positions that lie in the selected part. -/
theorem exists_trace_enumeration (H : RGraph r V) (U : Finset V)
    {E : Finset (Fin r × V)}
    (hE : E ∈ ((RGraph.complete : RGraph d (Fin r)).prod (partTrace H U d)).edges) :
    ∃ a : Fin r → V, Function.Injective a ∧
      Finset.univ.image a ∈ H.edges ∧
      (∀ p ∈ E, a p.1 = p.2) ∧
      (∀ k, a k ∈ U ↔ ∃ v, (k, v) ∈ E) := by
  classical
  have hfst := (RGraph.prodFst (RGraph.complete : RGraph d (Fin r))
    (partTrace H U d)).injOn_edge hE
  have hsnd := (RGraph.prodSnd (RGraph.complete : RGraph d (Fin r))
    (partTrace H U d)).injOn_edge hE
  obtain ⟨e, he, hecard, heproj⟩ := mem_partTrace.mp (mem_prod.mp hE).2.2
  have hv (p : E) : p.val.2 ∈ e := by
    have hp : p.val.2 ∈ E.image Prod.snd := Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩
    rw [← heproj] at hp
    exact (Finset.mem_inter.mp hp).1
  let t := edgeEnumeration he
  let left : E → Fin r := fun p => p.val.1
  let right : E → Fin r := fun p => t.symm ⟨p.val.2, hv p⟩
  have hl : Function.Injective left := by
    intro p q hpq
    apply Subtype.ext
    exact hfst p.property q.property hpq
  have hr : Function.Injective right := by
    intro p q hpq
    apply Subtype.ext
    apply hsnd p.property q.property
    exact congrArg Subtype.val (t.symm.injective hpq)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair left right hl hr
  let a : Fin r → V := fun k => (t (σ k)).val
  have ha : Function.Injective a := Subtype.val_injective.comp (t.injective.comp σ.injective)
  have himage : Finset.univ.image a = e := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact (t (σ k)).property
    · intro hv
      obtain ⟨k, hk⟩ := (σ.trans t).surjective ⟨v, hv⟩
      exact ⟨k, congrArg Subtype.val hk⟩
  have hagree : ∀ p ∈ E, a p.1 = p.2 := by
    intro p hp
    have h := hσ ⟨p, hp⟩
    change σ p.1 = t.symm ⟨p.2, hv ⟨p, hp⟩⟩ at h
    dsimp [a]
    rw [h, t.apply_symm_apply]
  refine ⟨a, ha, himage ▸ he, hagree, ?_⟩
  intro k
  constructor
  · intro hk
    have hke : a k ∈ e := himage ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hproj : a k ∈ E.image Prod.snd :=
      heproj ▸ Finset.mem_inter.mpr ⟨hke, hk⟩
    obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hproj
    have hrow : p.1 = k := ha ((hagree p hp).trans hpk)
    exact ⟨p.2, hrow ▸ hp⟩
  · rintro ⟨v, hv'⟩
    have hvU : v ∈ U := by
      have hproj : v ∈ E.image Prod.snd := Finset.mem_image.mpr ⟨(k, v), hv', rfl⟩
      rw [← heproj] at hproj
      exact (Finset.mem_inter.mp hproj).2
    rwa [hagree (k, v) hv']

end Extension

section ProductTrace

variable {r d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def coordinatePart (h : ι) (U : Finset (V h)) : Finset (∀ i, V i) :=
  Finset.univ.filter (fun x => x h ∈ U)

@[simp] theorem mem_coordinatePart (h : ι) (U : Finset (V h)) (x : ∀ i, V i) :
    x ∈ coordinatePart h U ↔ x h ∈ U := by simp [coordinatePart]

theorem exists_pi_edge_projection (H : ∀ i, RGraph r (V i))
    (hedge : ∀ i, (H i).edges.Nonempty) (h : ι) {e : Finset (V h)}
    (he : e ∈ (H h).edges) :
    ∃ F ∈ (pi H).edges, F.image (fun x => x h) = e := by
  classical
  choose f hf using hedge
  let base : ∀ i, Fin r → V i := fun i k => (edgeEnumeration (hf i) k).val
  let a : ∀ i, Fin r → V i :=
    Function.update base h (fun k => (edgeEnumeration he k).val)
  have hinj : ∀ i, Function.Injective (a i) := by
    intro i
    by_cases hi : i = h
    · subst i
      simpa only [a, Function.update_self, Function.comp_def] using
        Subtype.val_injective.comp (edgeEnumeration he).injective
    · simpa only [a, Function.update_of_ne hi, base, Function.comp_def] using
        Subtype.val_injective.comp (edgeEnumeration (hf i)).injective
  have haedge : ∀ i, Finset.univ.image (a i) ∈ (H i).edges := by
    intro i
    by_cases hi : i = h
    · subst i
      simpa only [a, Function.update_self, image_edgeEnumeration] using he
    · simpa only [a, Function.update_of_ne hi, base, image_edgeEnumeration] using hf i
  refine ⟨Finset.univ.image (fun k i => a i k), pi_edge_of_enumerations H a hinj haedge, ?_⟩
  simp only [Finset.image_image, Function.comp_def, a, Function.update_self,
    image_edgeEnumeration]

def diagonalTuple (a : ∀ i, Fin r → V i) (h : ι) (p : Fin r × V h) : ∀ i, V i :=
  Function.update (fun i => a i p.1) h p.2

@[simp] theorem diagonalTuple_self (a : ∀ i, Fin r → V i) (h : ι) (p : Fin r × V h) :
    diagonalTuple a h p h = p.2 := by simp [diagonalTuple]

theorem diagonalTuple_other (a : ∀ i, Fin r → V i) (h : ι) (p : Fin r × V h)
    {i : ι} (hi : i ≠ h) : diagonalTuple a h p i = a i p.1 := by
  simp [diagonalTuple, hi]

/-- The direct diagonal version of the finite trace map in Lemma 5.2. -/
def diagonalTraceHomOfEnumerations (H : ∀ i, RGraph r (V i))
    (a : ∀ i, Fin r → V i) (hainj : ∀ i, Function.Injective (a i))
    (haedge : ∀ i, Finset.univ.image (a i) ∈ (H i).edges)
    (h : ι) (U : Finset (V h)) (d : ℕ) :
    Hom ((RGraph.complete : RGraph d (Fin r)).prod (partTrace (H h) U d))
      (partTrace (pi H) (coordinatePart h U) d) where
  toFun := diagonalTuple a h
  map_edge := by
    intro E hE
    obtain ⟨b, hbinj, hbedge, hbagree, hbpart⟩ := exists_trace_enumeration (H h) U hE
    let rows : Fin r → ∀ i, V i := fun k => diagonalTuple a h (k, b k)
    let F := Finset.univ.image rows
    have hrowsinj : Function.Injective rows := by
      intro k l hkl
      apply hbinj
      simpa only [rows, diagonalTuple_self] using congrFun hkl h
    have hF : F ∈ (pi H).edges := by
      apply mem_pi.mpr
      constructor
      · simp only [F, Finset.card_image_of_injective _ hrowsinj, Finset.card_univ,
          Fintype.card_fin]
      · intro i
        by_cases hi : i = h
        · subst i
          simpa only [F, Finset.image_image, Function.comp_def, rows, diagonalTuple_self]
            using hbedge
        · have hrowi : (fun k => rows k i) = a i := by
            funext k
            exact diagonalTuple_other a h (k, b k) hi
          simpa only [F, Finset.image_image, Function.comp_def, hrowi] using haedge i
    have hslice : F ∩ coordinatePart h U = E.image (diagonalTuple a h) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxF, hxU⟩ := Finset.mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxF
        have hkU : b k ∈ U := by
          simpa only [mem_coordinatePart, rows, diagonalTuple_self] using hxU
        obtain ⟨v, hkv⟩ := (hbpart k).mp hkU
        apply Finset.mem_image.mpr
        refine ⟨(k, v), hkv, ?_⟩
        change diagonalTuple a h (k, v) = diagonalTuple a h (k, b k)
        rw [hbagree (k, v) hkv]
      · intro hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        apply Finset.mem_inter.mpr
        constructor
        · apply Finset.mem_image.mpr
          refine ⟨p.1, Finset.mem_univ _, ?_⟩
          change diagonalTuple a h (p.1, b p.1) = diagonalTuple a h p
          rw [hbagree p hp]
        · apply (mem_coordinatePart h U _).mpr
          rw [diagonalTuple_self]
          have hu := (hbpart p.1).mpr ⟨p.2, hp⟩
          rwa [hbagree p hp] at hu
    have hdiag : Set.InjOn (diagonalTuple a h) (↑E : Set (Fin r × V h)) := by
      intro p hp q hq hpq
      apply (RGraph.prodSnd (RGraph.complete : RGraph d (Fin r))
        (partTrace (H h) U d)).injOn_edge hE hp hq
      change p.2 = q.2
      simpa only [diagonalTuple_self] using congrFun hpq h
    apply mem_partTrace.mpr
    refine ⟨F, hF, ?_, hslice⟩
    rw [hslice, Finset.card_image_iff.mpr hdiag]
    exact ((RGraph.complete : RGraph d (Fin r)).prod (partTrace (H h) U d)).uniform E hE

noncomputable def diagonalTraceHom (H : ∀ i, RGraph r (V i))
    (hedge : ∀ i, (H i).edges.Nonempty) (h : ι) (U : Finset (V h)) (d : ℕ) :
    Hom ((RGraph.complete : RGraph d (Fin r)).prod (partTrace (H h) U d))
      (partTrace (pi H) (coordinatePart h U) d) := by
  classical
  choose e he using hedge
  let a : ∀ i, Fin r → V i := fun i k => (edgeEnumeration (he i) k).val
  apply diagonalTraceHomOfEnumerations H a
  · intro i
    exact Subtype.val_injective.comp (edgeEnumeration (he i)).injective
  · intro i
    have himage : Finset.univ.image (a i) = e i := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        exact (edgeEnumeration (he i) k).property
      · intro hv
        obtain ⟨k, hk⟩ := (edgeEnumeration (he i)).surjective ⟨v, hv⟩
        exact ⟨k, congrArg Subtype.val hk⟩
    exact himage ▸ he i

end ProductTrace

section CancellationBound

variable {d n L D : ℕ} {V W : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

/-- Cancellation on a minimum optimal support bounds the Lagrangian of an
arbitrary trace, without a pair-coverage assumption on the trace itself. -/
theorem lagrangian_le_of_complete_prod_hom (X : RGraph d V) (T : RGraph d W)
    (hT : HasBoundedCollision T L D) (hn : collisionBound d L D ≤ n)
    (f : Hom ((RGraph.complete : RGraph d (Fin n)).prod X) T) :
    X.lagrangian ≤ T.lagrangian := by
  classical
  cases isEmpty_or_nonempty V
  · simpa using T.lagrangian_nonneg
  · by_contra hle
    have hhigh : T.lagrangian < X.lagrangian := lt_of_not_ge hle
    have hpos : 0 < X.lagrangian := lt_of_le_of_lt T.lagrangian_nonneg hhigh
    obtain ⟨x, hx⟩ := X.exists_minimal_optimal
    let X' := X.restrict (weightSupport x)
    have hX' : X'.lagrangian = X.lagrangian := hx.restrict_lagrangian
    have heX' : X'.edges.Nonempty := X'.edges_nonempty_of_lagrangian_pos (hX'.symm ▸ hpos)
    let lift : Hom ((RGraph.complete : RGraph d (Fin n)).prod X')
        ((RGraph.complete : RGraph d (Fin n)).prod X) :=
      prodLift (prodFst _ _) ((X.restrictEmbedding (weightSupport x)).toHom.comp (prodSnd _ _))
    obtain ⟨g⟩ := boundedCollision_cancellation hT hn hx.restrict_twoCovered heX' (f.comp lift)
    have hbound := g.lagrangian_le
    rw [hX'] at hbound
    exact not_le.mpr hhigh hbound

end CancellationBound

end SingleTuran
