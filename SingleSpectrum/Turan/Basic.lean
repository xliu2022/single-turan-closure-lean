/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Order.Lattice.Nat

/-!
# Ordinary Turán numbers and densities for finite uniform hypergraphs

The forbidden configuration is an injective edge-preserving copy, with no
condition on nonedges.  The extremal number is the largest feasible edge count
on `Fin n`.  The density is the infimum of these actual normalized extremal
numbers, and the averaging argument below proves that it is their limit.
It is not defined using Lagrangians or homomorphism avoidance.
-/

@[expose] public section

open Finset Filter Set
open scoped Topology BigOperators

namespace SingleSpectrum.RGraph

variable {r : ℕ} {U V W : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W]

/-- Compose non-induced hypergraph embeddings. -/
def Embedding.comp {F : RGraph r U} {G : RGraph r V} {H : RGraph r W}
    (g : Embedding G H) (f : Embedding F G) : Embedding F H where
  toHom := g.toHom.comp f.toHom
  injective := g.injective.comp f.injective

/-- Being free of injective copies of the forbidden hypergraph. -/
def Free (F : RGraph r W) (G : RGraph r V) : Prop := ¬ Nonempty (Embedding F G)

theorem Free.of_embedding {F : RGraph r W} {G : RGraph r V} {H : RGraph r U}
    (h : F.Free H) (f : Embedding G H) : F.Free G := by
  rintro ⟨g⟩
  exact h ⟨f.comp g⟩

/-- A graph admitting a homomorphism to a target avoiding `F`-homomorphisms
is free of ordinary injective copies of `F`. -/
theorem free_of_hom_target {F : RGraph r W} {G : RGraph r V} {T : RGraph r U}
    (hF : ¬ Nonempty (Hom F T)) (g : Hom G T) : F.Free G := by
  rintro ⟨f⟩
  exact hF ⟨g.comp f.toHom⟩

theorem free_empty {F : RGraph r W} (hF : F.edges.Nonempty) :
    F.Free (empty : RGraph r V) := by
  rintro ⟨f⟩
  obtain ⟨e, he⟩ := hF
  have h := f.map_edge e he
  simp at h

theorem card_edges_le_choose [Fintype V] (G : RGraph r V) :
    G.edges.card ≤ (Fintype.card V).choose r := by
  calc
    G.edges.card ≤ (Finset.univ.powersetCard r : Finset (Finset V)).card := by
      apply Finset.card_le_card
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, G.uniform e he⟩
    _ = _ := by simp

theorem card_edges_map (G : RGraph r V) (f : V ↪ U) :
    (G.map f).edges.card = G.edges.card := by
  exact Finset.card_image_of_injective _ (Finset.image_injective f.injective)

/-- The inverse relabeling is an embedding as well. -/
def mapEquivInverse (G : RGraph r V) (e : V ≃ U) :
    Embedding (G.map e.toEmbedding) G where
  toFun := e.symm
  injective := e.symm.injective
  map_edge := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    simpa [Finset.image_image] using hb

theorem Free.map_equiv {F : RGraph r W} {G : RGraph r V}
    (h : F.Free G) (e : V ≃ U) : F.Free (G.map e.toEmbedding) :=
  h.of_embedding (mapEquivInverse G e)

/-- Feasible ordinary extremal edge counts on exactly `n` labeled vertices. -/
def feasibleEdgeCounts (F : RGraph r W) (n : ℕ) : Set ℕ :=
  {k | ∃ G : RGraph r (Fin n), F.Free G ∧ G.edges.card = k}

theorem feasibleEdgeCounts_bddAbove (F : RGraph r W) (n : ℕ) :
    BddAbove (feasibleEdgeCounts F n) := by
  refine ⟨n.choose r, ?_⟩
  rintro k ⟨G, _, rfl⟩
  simpa using card_edges_le_choose G

/-- The ordinary extremal number; the supremum of an empty feasible set is zero. -/
noncomputable def extremalNumber (F : RGraph r W) (n : ℕ) : ℕ :=
  sSup (feasibleEdgeCounts F n)

theorem card_le_extremalNumber {F : RGraph r W} {n : ℕ} {G : RGraph r (Fin n)}
    (h : F.Free G) : G.edges.card ≤ extremalNumber F n :=
  le_csSup (feasibleEdgeCounts_bddAbove F n) ⟨G, h, rfl⟩

theorem extremalNumber_le_iff {F : RGraph r W} {n m : ℕ} :
    extremalNumber F n ≤ m ↔ ∀ G : RGraph r (Fin n), F.Free G → G.edges.card ≤ m := by
  constructor
  · intro h G hG
    exact (card_le_extremalNumber hG).trans h
  · intro h
    exact csSup_le' (fun k ⟨G, hG, hk⟩ => hk ▸ h G hG)

theorem extremalNumber_le_choose (F : RGraph r W) (n : ℕ) :
    extremalNumber F n ≤ n.choose r := by
  apply extremalNumber_le_iff.mpr
  intro G _
  simpa using card_edges_le_choose G

theorem exists_extremal {F : RGraph r W} (hF : F.edges.Nonempty) (n : ℕ) :
    ∃ G : RGraph r (Fin n), F.Free G ∧ G.edges.card = extremalNumber F n := by
  apply Nat.sSup_mem _ (feasibleEdgeCounts_bddAbove F n)
  exact ⟨0, empty, free_empty hF, rfl⟩

theorem card_le_extremalNumber_card [Fintype V]
    {F : RGraph r W} {G : RGraph r V} (h : F.Free G) :
    G.edges.card ≤ extremalNumber F (Fintype.card V) := by
  let e := Fintype.equivFin V
  have hm := card_le_extremalNumber (h.map_equiv e)
  rwa [card_edges_map] at hm

/-- Restriction discards exactly the edges not entirely contained in the subset. -/
theorem card_edges_restrict (G : RGraph r V) (s : Finset V) :
    (G.restrict s).edges.card = (G.edges.filter (fun e => e ⊆ s)).card := by
  classical
  apply Finset.card_bij (fun e _ => e.image (Subtype.val : s → V))
  · intro e he
    apply Finset.mem_filter.mpr
    refine ⟨mem_restrict.mp he, ?_⟩
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    exact w.property
  · intro e _ e' _ h
    exact Finset.image_injective Subtype.val_injective h
  · intro e he
    have hs := (Finset.mem_filter.mp he).2
    let e' : Finset s := e.subtype (fun v => v ∈ s)
    have him : e'.image (Subtype.val : s → V) = e := by
      ext v
      constructor
      · intro hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_subtype.mp hw
      · intro hv
        exact Finset.mem_image.mpr ⟨⟨v, hs hv⟩, Finset.mem_subtype.mpr hv, rfl⟩
    refine ⟨e', ?_, him⟩
    apply mem_restrict.mpr
    rw [him]
    exact (Finset.mem_filter.mp he).1

theorem Free.restrict {F : RGraph r W} {G : RGraph r V} (h : F.Free G) (s : Finset V) :
    F.Free (G.restrict s) := h.of_embedding (G.restrictEmbedding s)

theorem card_induced_edges_le_extremalNumber {F : RGraph r W} {G : RGraph r V}
    (h : F.Free G) (s : Finset V) :
    (G.edges.filter (fun e => e ⊆ s)).card ≤ extremalNumber F s.card := by
  rw [← card_edges_restrict]
  simpa using card_le_extremalNumber_card (h.restrict s)

/-- Deleting a vertex from an `F`-free graph leaves at most `ex(n,F)` edges. -/
theorem card_edges_avoiding_vertex_le {F : RGraph r W} {n : ℕ}
    {G : RGraph r (Fin (n + 1))} (h : F.Free G) (v : Fin (n + 1)) :
    (G.edges.filter (fun e => v ∉ e)).card ≤ extremalNumber F n := by
  have hcount := card_induced_edges_le_extremalNumber h (Finset.univ.erase v)
  have hfilter : G.edges.filter (fun e => e ⊆ Finset.univ.erase v) =
      G.edges.filter (fun e => v ∉ e) := by
    apply Finset.filter_congr
    intro e _
    simp only [Finset.subset_erase, Finset.subset_univ, true_and]
  simpa [hfilter] using hcount

/-- The averaging inequality obtained by counting pairs `(v,e)` with `v ∉ e`. -/
theorem extremalNumber_mul_pred_le {F : RGraph r W} (hF : F.edges.Nonempty) (n : ℕ) :
    extremalNumber F (n + 1) * (n + 1 - r) ≤ (n + 1) * extremalNumber F n := by
  obtain ⟨G, hG, hcard⟩ := exists_extremal hF (n + 1)
  have hcount : G.edges.card * (n + 1 - r) ≤
      (Finset.univ : Finset (Fin (n + 1))).card * extremalNumber F n := by
    apply Finset.card_mul_le_card_mul'
      (r := fun (v : Fin (n + 1)) (e : Finset (Fin (n + 1))) => v ∉ e)
    · intro e he
      simp only [Finset.bipartiteBelow]
      have hfilter : Finset.univ.filter (fun v => v ∉ e) = Finset.univ \ e := by
        ext v
        simp
      rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ e), G.uniform e he]
      simp
    · intro v _
      exact card_edges_avoiding_vertex_le hG v
  simpa only [Finset.card_univ, Fintype.card_fin, hcard] using hcount

/-- The actual normalized finite extremal density. -/
noncomputable def extremalDensity (F : RGraph r W) (n : ℕ) : ℝ :=
  (extremalNumber F n : ℝ) / (n.choose r : ℝ)

theorem extremalDensity_nonneg (F : RGraph r W) (n : ℕ) : 0 ≤ extremalDensity F n := by
  unfold extremalDensity
  positivity

theorem extremalDensity_le_one (F : RGraph r W) (n : ℕ) : extremalDensity F n ≤ 1 := by
  unfold extremalDensity
  by_cases hn : n.choose r = 0
  · simp [hn]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
    exact_mod_cast extremalNumber_le_choose F n

/-- Katona--Nemetz--Simonovits averaging: the normalized extremal numbers
decrease once `n ≥ r`. -/
theorem antitoneOn_extremalDensity {F : RGraph r W} (hF : F.edges.Nonempty) :
    AntitoneOn (extremalDensity F) (Ici r) := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro n hn
  have hc : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
  have hc' : (0 : ℝ) < (n + 1).choose r := by
    exact_mod_cast Nat.choose_pos (Nat.le_succ_of_le hn)
  have hm : (extremalNumber F (n + 1) : ℝ) * (n + 1 - r : ℕ) ≤
      (n + 1 : ℕ) * (extremalNumber F n : ℝ) := by
    exact_mod_cast extremalNumber_mul_pred_le hF n
  have hchoose : (n.choose r : ℝ) * (n + 1 : ℕ) =
      ((n + 1).choose r : ℝ) * (n + 1 - r : ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n r
  have hn' : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hm hc.le
  unfold extremalDensity
  apply (div_le_div_iff₀ hc' hc).mpr
  nlinarith

/-- Ordinary Turán density, defined from the actual injective-copy extremal
numbers.  The following theorem verifies its limiting interpretation. -/
noncomputable def turanDensity (F : RGraph r W) : ℝ :=
  sInf (extremalDensity F '' Ici r)

theorem extremalDensity_values_nonempty (F : RGraph r W) :
    (extremalDensity F '' Ici r).Nonempty := ⟨_, r, by simp, rfl⟩

theorem extremalDensity_values_bddBelow (F : RGraph r W) :
    BddBelow (extremalDensity F '' Ici r) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, _, rfl⟩
  exact extremalDensity_nonneg F n

theorem turanDensity_nonneg (F : RGraph r W) : 0 ≤ turanDensity F := by
  exact le_csInf (extremalDensity_values_nonempty F)
    (fun _ ⟨n, _, hn⟩ => hn ▸ extremalDensity_nonneg F n)

theorem turanDensity_le_extremalDensity (F : RGraph r W) {n : ℕ} (hn : r ≤ n) :
    turanDensity F ≤ extremalDensity F n :=
  csInf_le (extremalDensity_values_bddBelow F) ⟨n, hn, rfl⟩

theorem le_turanDensity {F : RGraph r W} {d : ℝ}
    (h : ∀ n, r ≤ n → d ≤ extremalDensity F n) : d ≤ turanDensity F := by
  apply le_csInf (extremalDensity_values_nonempty F)
  rintro _ ⟨n, hn, rfl⟩
  exact h n hn

theorem turanDensity_le_one (F : RGraph r W) : turanDensity F ≤ 1 :=
  (turanDensity_le_extremalDensity F (n := r) le_rfl).trans (extremalDensity_le_one F r)

theorem turanDensity_mem_Icc (F : RGraph r W) : turanDensity F ∈ Icc (0 : ℝ) 1 :=
  ⟨turanDensity_nonneg F, turanDensity_le_one F⟩

theorem tendsto_turanDensity {F : RGraph r W} (hF : F.edges.Nonempty) :
    Tendsto (extremalDensity F) atTop (𝓝 (turanDensity F)) := by
  exact Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
    (antitoneOn_extremalDensity hF) (extremalDensity_values_bddBelow F)

theorem uniformity_le_card_of_edges_nonempty [Fintype W]
    {F : RGraph r W} (hF : F.edges.Nonempty) : r ≤ Fintype.card W := by
  obtain ⟨e, he⟩ := hF
  rw [← F.uniform e he]
  exact Finset.card_le_univ e

/-- A free graph on as many vertices as the forbidden graph must omit an edge. -/
theorem card_edges_lt_choose_at_order [Fintype W] {F : RGraph r W}
    {G : RGraph r (Fin (Fintype.card W))} (hG : F.Free G) :
    G.edges.card < (Fintype.card W).choose r := by
  by_contra h
  have heq : G.edges = (complete : RGraph r (Fin (Fintype.card W))).edges := by
    apply Finset.eq_of_subset_of_card_le G.edges_subset_complete
    simpa using le_of_not_gt h
  apply hG
  let e := Fintype.equivFin W
  refine ⟨{ toFun := e, injective := e.injective, map_edge := ?_ }⟩
  intro a ha
  rw [heq]
  apply mem_complete.mpr
  rw [Finset.card_image_of_injective _ e.injective, F.uniform a ha]

theorem extremalNumber_lt_choose_at_order [Fintype W]
    {F : RGraph r W} (hF : F.edges.Nonempty) :
    extremalNumber F (Fintype.card W) < (Fintype.card W).choose r := by
  obtain ⟨G, hG, hcard⟩ := exists_extremal hF (Fintype.card W)
  rw [← hcard]
  exact card_edges_lt_choose_at_order hG

/-- Every density of a single finite forbidden hypergraph with an edge is
strictly smaller than one. -/
theorem turanDensity_lt_one [Fintype W] {F : RGraph r W} (hF : F.edges.Nonempty) :
    turanDensity F < 1 := by
  have hcard := uniformity_le_card_of_edges_nonempty hF
  apply (turanDensity_le_extremalDensity F hcard).trans_lt
  unfold extremalDensity
  apply (div_lt_one (by exact_mod_cast Nat.choose_pos hcard)).mpr
  exact_mod_cast extremalNumber_lt_choose_at_order hF

theorem extremalNumber_mono_forbidden {F : RGraph r V} {G : RGraph r W}
    (f : Embedding F G) (n : ℕ) : extremalNumber F n ≤ extremalNumber G n := by
  apply extremalNumber_le_iff.mpr
  intro H hH
  apply card_le_extremalNumber
  rintro ⟨g⟩
  exact hH ⟨g.comp f⟩

theorem extremalDensity_mono_forbidden {F : RGraph r V} {G : RGraph r W}
    (f : Embedding F G) (n : ℕ) : extremalDensity F n ≤ extremalDensity G n := by
  unfold extremalDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast extremalNumber_mono_forbidden f n

theorem turanDensity_mono_forbidden {F : RGraph r V} {G : RGraph r W}
    (f : Embedding F G) : turanDensity F ≤ turanDensity G := by
  apply le_csInf (extremalDensity_values_nonempty G)
  rintro x ⟨n, hn, rfl⟩
  exact (turanDensity_le_extremalDensity F hn).trans (extremalDensity_mono_forbidden f n)

theorem turanDensity_map_equiv (F : RGraph r V) (e : V ≃ U) :
    turanDensity (F.map e.toEmbedding) = turanDensity F := by
  exact le_antisymm (turanDensity_mono_forbidden (mapEquivInverse F e))
    (turanDensity_mono_forbidden (F.mapEmbedding e.toEmbedding))

/-- A finite extremal-density excess eventually forces an injective forbidden copy. -/
theorem eventually_contains_of_density_gt {F : RGraph r W}
    (hF : F.edges.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ G : RGraph r (Fin n),
      (turanDensity F + ε) * (n.choose r : ℝ) < (G.edges.card : ℝ) →
      Nonempty (Embedding F G) := by
  have hnear := (tendsto_turanDensity hF).eventually_lt_const (by linarith :
    turanDensity F < turanDensity F + ε)
  filter_upwards [hnear, eventually_ge_atTop r] with n hn hnr
  intro G hG
  by_contra hfree
  have hb : (G.edges.card : ℝ) ≤ extremalNumber F n := by
    exact_mod_cast card_le_extremalNumber hfree
  have hc : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hnr
  have hex := (div_lt_iff₀ hc).mp hn
  linarith

end SingleSpectrum.RGraph
