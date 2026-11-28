/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The finite averaging arguments are adapted from
SingleSpectrum/Turan/Basic.lean and AsymptoticNormalization.lean.
The forbidden object here is an arbitrary family, rather than one graph.
-/
module

public import SingleTuran.InitialGap

/-! # Ordinary Turán densities of arbitrary forbidden families

Every forbidden member is a genuine finite graph with at least one edge.
A family is an arbitrary set of these encoded graphs.  The density is
defined using ordinary injective copies and actual finite extremal numbers.
We prove its limiting interpretation, including the empty-family value `1`.
-/

@[expose] public section

namespace SingleTuran

open SingleSpectrum SingleSpectrum.RGraph Finset Set Filter
open scoped Topology BigOperators

/-- A finite forbidden hypergraph with a chosen finite labeling. -/
structure FiniteForbidden (r : ℕ) where
  order : ℕ
  graph : RGraph r (Fin order)
  hasEdge : graph.edges.Nonempty

/-- An arbitrary, possibly empty, forbidden family. -/
abbrev Family (r : ℕ) := Set (FiniteForbidden r)

namespace Family

variable {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

def Free (𝓕 : Family r) (G : RGraph r V) : Prop :=
  ∀ F ∈ 𝓕, F.graph.Free G

theorem free_empty (𝓕 : Family r) : Free 𝓕 (RGraph.empty : RGraph r V) :=
  fun F _ => RGraph.free_empty F.hasEdge

theorem Free.of_embedding {𝓕 : Family r} {G : RGraph r V} {H : RGraph r W}
    (h : Free 𝓕 H) (f : RGraph.Embedding G H) : Free 𝓕 G :=
  fun F hF => (h F hF).of_embedding f

theorem Free.map_equiv {𝓕 : Family r} {G : RGraph r V}
    (h : Free 𝓕 G) (e : V ≃ W) : Free 𝓕 (G.map e.toEmbedding) :=
  h.of_embedding (G.mapEquivInverse e)

theorem Free.restrict {𝓕 : Family r} {G : RGraph r V}
    (h : Free 𝓕 G) (s : Finset V) : Free 𝓕 (G.restrict s) :=
  h.of_embedding (G.restrictEmbedding s)

def feasibleEdgeCounts (𝓕 : Family r) (n : ℕ) : Set ℕ :=
  {k | ∃ G : RGraph r (Fin n), Free 𝓕 G ∧ G.edges.card = k}

theorem feasibleEdgeCounts_bddAbove (𝓕 : Family r) (n : ℕ) :
    BddAbove (feasibleEdgeCounts 𝓕 n) := by
  refine ⟨n.choose r, ?_⟩
  rintro k ⟨G, _, rfl⟩
  simpa using G.card_edges_le_choose

noncomputable def extremalNumber (𝓕 : Family r) (n : ℕ) : ℕ :=
  sSup (feasibleEdgeCounts 𝓕 n)

theorem card_le_extremalNumber {𝓕 : Family r} {n : ℕ} {G : RGraph r (Fin n)}
    (h : Free 𝓕 G) : G.edges.card ≤ extremalNumber 𝓕 n :=
  le_csSup (feasibleEdgeCounts_bddAbove 𝓕 n) ⟨G, h, rfl⟩

theorem extremalNumber_le_iff {𝓕 : Family r} {n m : ℕ} :
    extremalNumber 𝓕 n ≤ m ↔
      ∀ G : RGraph r (Fin n), Free 𝓕 G → G.edges.card ≤ m := by
  constructor
  · intro h G hG
    exact (card_le_extremalNumber hG).trans h
  · intro h
    exact csSup_le' (fun k ⟨G, hG, hk⟩ => hk ▸ h G hG)

theorem extremalNumber_le_choose (𝓕 : Family r) (n : ℕ) :
    extremalNumber 𝓕 n ≤ n.choose r := by
  apply extremalNumber_le_iff.mpr
  intro G _
  simpa using G.card_edges_le_choose

theorem exists_extremal (𝓕 : Family r) (n : ℕ) :
    ∃ G : RGraph r (Fin n), Free 𝓕 G ∧ G.edges.card = extremalNumber 𝓕 n := by
  apply Nat.sSup_mem _ (feasibleEdgeCounts_bddAbove 𝓕 n)
  exact ⟨0, RGraph.empty, free_empty 𝓕, rfl⟩

theorem card_le_extremalNumber_card [Fintype V]
    {𝓕 : Family r} {G : RGraph r V} (h : Free 𝓕 G) :
    G.edges.card ≤ extremalNumber 𝓕 (Fintype.card V) := by
  let e := Fintype.equivFin V
  have hm := card_le_extremalNumber (h.map_equiv e)
  rwa [RGraph.card_edges_map] at hm

theorem card_induced_edges_le_extremalNumber {𝓕 : Family r} {G : RGraph r V}
    (h : Free 𝓕 G) (s : Finset V) :
    (G.edges.filter (fun e => e ⊆ s)).card ≤ extremalNumber 𝓕 s.card := by
  rw [← RGraph.card_edges_restrict]
  simpa using card_le_extremalNumber_card (h.restrict s)

theorem card_edges_avoiding_vertex_le {𝓕 : Family r} {n : ℕ}
    {G : RGraph r (Fin (n + 1))} (h : Free 𝓕 G) (v : Fin (n + 1)) :
    (G.edges.filter (fun e => v ∉ e)).card ≤ extremalNumber 𝓕 n := by
  have hcount := card_induced_edges_le_extremalNumber h (Finset.univ.erase v)
  have hfilter : G.edges.filter (fun e => e ⊆ Finset.univ.erase v) =
      G.edges.filter (fun e => v ∉ e) := by
    apply Finset.filter_congr
    intro e _
    simp only [Finset.subset_erase, Finset.subset_univ, true_and]
  simpa [hfilter] using hcount

theorem extremalNumber_mul_pred_le (𝓕 : Family r) (n : ℕ) :
    extremalNumber 𝓕 (n + 1) * (n + 1 - r) ≤ (n + 1) * extremalNumber 𝓕 n := by
  obtain ⟨G, hG, hcard⟩ := exists_extremal 𝓕 (n + 1)
  have hcount : G.edges.card * (n + 1 - r) ≤
      (Finset.univ : Finset (Fin (n + 1))).card * extremalNumber 𝓕 n := by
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

noncomputable def extremalDensity (𝓕 : Family r) (n : ℕ) : ℝ :=
  (extremalNumber 𝓕 n : ℝ) / (n.choose r : ℝ)

theorem extremalDensity_nonneg (𝓕 : Family r) (n : ℕ) :
    0 ≤ extremalDensity 𝓕 n := by unfold extremalDensity; positivity

theorem extremalDensity_le_one (𝓕 : Family r) (n : ℕ) :
    extremalDensity 𝓕 n ≤ 1 := by
  unfold extremalDensity
  by_cases hn : n.choose r = 0
  · simp [hn]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
    exact_mod_cast extremalNumber_le_choose 𝓕 n

theorem antitoneOn_extremalDensity (𝓕 : Family r) :
    AntitoneOn (extremalDensity 𝓕) (Ici r) := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro n hn
  have hc : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
  have hc' : (0 : ℝ) < (n + 1).choose r := by
    exact_mod_cast Nat.choose_pos (Nat.le_succ_of_le hn)
  have hm : (extremalNumber 𝓕 (n + 1) : ℝ) * (n + 1 - r : ℕ) ≤
      (n + 1 : ℕ) * (extremalNumber 𝓕 n : ℝ) := by
    exact_mod_cast extremalNumber_mul_pred_le 𝓕 n
  have hchoose : (n.choose r : ℝ) * (n + 1 : ℕ) =
      ((n + 1).choose r : ℝ) * (n + 1 - r : ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n r
  have hn' : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hm hc.le
  unfold extremalDensity
  apply (div_le_div_iff₀ hc' hc).mpr
  nlinarith

/-- Ordinary family density is defined from its finite extremal numbers. -/
noncomputable def turanDensity (𝓕 : Family r) : ℝ :=
  sInf (extremalDensity 𝓕 '' Ici r)

theorem extremalDensity_values_nonempty (𝓕 : Family r) :
    (extremalDensity 𝓕 '' Ici r).Nonempty := ⟨_, r, by simp, rfl⟩

theorem extremalDensity_values_bddBelow (𝓕 : Family r) :
    BddBelow (extremalDensity 𝓕 '' Ici r) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, _, rfl⟩
  exact extremalDensity_nonneg 𝓕 n

theorem turanDensity_nonneg (𝓕 : Family r) : 0 ≤ turanDensity 𝓕 :=
  le_csInf (extremalDensity_values_nonempty 𝓕)
    (fun _ ⟨n, _, hn⟩ => hn ▸ extremalDensity_nonneg 𝓕 n)

theorem turanDensity_le_extremalDensity (𝓕 : Family r) {n : ℕ} (hn : r ≤ n) :
    turanDensity 𝓕 ≤ extremalDensity 𝓕 n :=
  csInf_le (extremalDensity_values_bddBelow 𝓕) ⟨n, hn, rfl⟩

theorem le_turanDensity {𝓕 : Family r} {d : ℝ}
    (h : ∀ n, r ≤ n → d ≤ extremalDensity 𝓕 n) : d ≤ turanDensity 𝓕 := by
  apply le_csInf (extremalDensity_values_nonempty 𝓕)
  rintro _ ⟨n, hn, rfl⟩
  exact h n hn

theorem turanDensity_le_one (𝓕 : Family r) : turanDensity 𝓕 ≤ 1 :=
  (turanDensity_le_extremalDensity 𝓕 (n := r) le_rfl).trans (extremalDensity_le_one 𝓕 r)

theorem tendsto_turanDensity (𝓕 : Family r) :
    Tendsto (extremalDensity 𝓕) atTop (𝓝 (turanDensity 𝓕)) :=
  Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
    (antitoneOn_extremalDensity 𝓕) (extremalDensity_values_bddBelow 𝓕)

theorem extremalDensity_mul_normalization (𝓕 : Family r) (n : ℕ) :
    extremalDensity 𝓕 n * ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) =
      (r.factorial : ℝ) * (extremalNumber 𝓕 n : ℝ) / (n : ℝ) ^ r := by
  by_cases hc : n.choose r = 0
  · have he : extremalNumber 𝓕 n = 0 := by
      have h := extremalNumber_le_choose 𝓕 n
      omega
    simp [extremalDensity, hc, he]
  · have hc' : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast hc
    unfold extremalDensity
    calc
      (extremalNumber 𝓕 n : ℝ) / (n.choose r : ℝ) *
          ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) =
        ((extremalNumber 𝓕 n : ℝ) / (n.choose r : ℝ) * (n.choose r : ℝ)) *
          ((r.factorial : ℝ) / (n : ℝ) ^ r) := by ring
      _ = (extremalNumber 𝓕 n : ℝ) * ((r.factorial : ℝ) / (n : ℝ) ^ r) := by
        rw [div_mul_cancel₀ _ hc']
      _ = _ := by ring

theorem tendsto_factorial_extremalNumber_div_pow (𝓕 : Family r) :
    Tendsto (fun n : ℕ => (r.factorial : ℝ) * (extremalNumber 𝓕 n : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 (turanDensity 𝓕)) := by
  have h := (tendsto_turanDensity 𝓕).mul (RGraph.tendsto_factorial_choose_div_pow r)
  simpa only [extremalDensity_mul_normalization, mul_one] using h

@[simp] theorem turanDensity_singleton (F : FiniteForbidden r) :
    turanDensity ({F} : Family r) = F.graph.turanDensity := by
  have hext : ∀ n, extremalNumber ({F} : Family r) n = F.graph.extremalNumber n := by
    intro n
    unfold extremalNumber RGraph.extremalNumber
    congr 1
    ext k
    simp [feasibleEdgeCounts, RGraph.feasibleEdgeCounts, Free]
  have hdens : extremalDensity ({F} : Family r) = F.graph.extremalDensity := by
    funext n
    simp [extremalDensity, RGraph.extremalDensity, hext]
  simp only [turanDensity, RGraph.turanDensity, hdens]

theorem turanDensity_le_member {𝓕 : Family r} {F : FiniteForbidden r} (hF : F ∈ 𝓕) :
    turanDensity 𝓕 ≤ F.graph.turanDensity := by
  apply RGraph.le_turanDensity
  intro n hn
  apply (turanDensity_le_extremalDensity 𝓕 hn).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (extremalNumber_le_iff.mpr (fun G hG =>
    RGraph.card_le_extremalNumber (hG F hF)) :
      extremalNumber 𝓕 n ≤ F.graph.extremalNumber n)

@[simp] theorem extremalNumber_empty (n : ℕ) :
    extremalNumber (∅ : Family r) n = n.choose r := by
  apply le_antisymm (extremalNumber_le_choose _ _)
  have hfree : Free (∅ : Family r) (RGraph.complete : RGraph r (Fin n)) := by
    intro F hF
    exact False.elim hF
  simpa using card_le_extremalNumber hfree

@[simp] theorem turanDensity_empty : turanDensity (∅ : Family r) = 1 := by
  apply le_antisymm (turanDensity_le_one _)
  apply le_turanDensity
  intro n hn
  have hc : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  simp [extremalDensity, hc]

/-- Every weighting of a target avoiding all forbidden homomorphisms is
a lower bound for each finite family extremal density. -/
theorem polynomial_le_extremalDensity_of_noHom {𝓕 : Family r} [Fintype V]
    {T : RGraph r V} (hT : ∀ F ∈ 𝓕, ¬ Nonempty (Hom F.graph T))
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) {n : ℕ} (hn : r ≤ n) :
    T.polynomial x ≤ extremalDensity 𝓕 n := by
  have hb (f : Fin n → V) : ((T.samplePullback f).edges.card : ℝ) ≤
      extremalNumber 𝓕 n := by
    exact_mod_cast card_le_extremalNumber
      (fun F hF => RGraph.free_of_hom_target (hT F hF) (T.sampleHom f))
  simpa only [Fintype.card_fin, extremalDensity] using
    T.polynomial_le_of_sample_edge_bound (I := Fin n) hx (by simpa using hn) hb

theorem lagrangian_le_turanDensity_of_noHom {𝓕 : Family r} [Fintype V]
    {T : RGraph r V} (hT : ∀ F ∈ 𝓕, ¬ Nonempty (Hom F.graph T)) :
    T.lagrangian ≤ turanDensity 𝓕 := by
  cases isEmpty_or_nonempty V
  · simpa only [lagrangian_of_isEmpty] using turanDensity_nonneg 𝓕
  · apply T.lagrangian_le
    intro x hx
    exact le_turanDensity (fun n hn => polynomial_le_extremalDensity_of_noHom hT hx hn)

/-- The same initial gap holds for arbitrary forbidden families. -/
theorem density_gap (𝓕 : Family r) (hr : 0 < r) :
    turanDensity 𝓕 = 0 ∨ alpha r ≤ turanDensity 𝓕 := by
  by_cases h : ∃ F ∈ 𝓕, Nonempty (Hom F.graph (singleEdge r))
  · obtain ⟨F, hF, ⟨f⟩⟩ := h
    left
    apply le_antisymm _ (turanDensity_nonneg 𝓕)
    exact (turanDensity_le_member hF).trans_eq
      (turanDensity_eq_zero_of_hom_singleEdge F.hasEdge f)
  · right
    apply (alpha_le_lagrangian_singleEdge hr).trans
    apply lagrangian_le_turanDensity_of_noHom
    intro F hF hf
    exact h ⟨F, hF, hf⟩

end Family

/-- Densities of arbitrary families of finite forbidden `r`-graphs. -/
def familyTuranSpectrum (r : ℕ) : Set ℝ := Set.range (@Family.turanDensity r)

theorem familyTuranSpectrum_subset_gap {r : ℕ} (hr : 0 < r) :
    familyTuranSpectrum r ⊆ ({0} : Set ℝ) ∪ Icc (alpha r) 1 := by
  rintro x ⟨𝓕, rfl⟩
  rcases Family.density_gap 𝓕 hr with hzero | hlower
  · exact Or.inl hzero
  · exact Or.inr ⟨hlower, Family.turanDensity_le_one 𝓕⟩

theorem singleTuranSpectrum_subset_familyTuranSpectrum (r : ℕ) :
    singleTuranSpectrum r ⊆ familyTuranSpectrum r := by
  rintro x ⟨n, F, hF, rfl⟩
  let F' : FiniteForbidden r := ⟨n, F, hF⟩
  exact ⟨{F'}, Family.turanDensity_singleton F'⟩

end SingleTuran
