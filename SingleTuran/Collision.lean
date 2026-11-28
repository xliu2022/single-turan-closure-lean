/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Product
public import SingleTuran.CollisionSelection

/-!
# Bounded collision data and cancellation

This file formalizes Definition 3.1 and the size-independent cancellation
lemma (Lemma 3.2) of the draft. The bound is exactly the displayed bound `K`.
-/

@[expose] public section

namespace SingleTuran

open Finset SingleSpectrum SingleSpectrum.RGraph

variable {d n L D : ℕ} {V W : Type*}
  [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Labels and an auxiliary bounded-degree graph witnessing property BC.
The degree is expressed by `Nat.card` to avoid building decidability data
into the mathematical witness. -/
structure CollisionData (T : RGraph d W) (L D : ℕ) where
  label : W → Fin L
  auxiliary : SimpleGraph W
  degree_le : ∀ w, Nat.card {t : W // auxiliary.Adj w t} ≤ D
  collision : ∀ e ∈ T.edges, ∀ u ∈ e, ∀ v ∈ e,
    u ≠ v → label u = label v →
      ∃ t ∈ e, auxiliary.Adj u t ∨ auxiliary.Adj v t

/-- Property `BC(d,L,D)` from the draft. -/
def HasBoundedCollision (T : RGraph d W) (L D : ℕ) : Prop :=
  Nonempty (CollisionData T L D)

/-- The cancellation bound is independent of the number of target vertices. -/
def collisionBound (d L D : ℕ) : ℕ :=
  max (d + 1) (L * max L (d * D * (d - 1) + d + 1))

namespace CollisionData

theorem degree_filter_le {T : RGraph d W} (C : CollisionData T L D)
    [DecidableRel C.auxiliary.Adj] (w : W) :
    (Finset.univ.filter (fun t => C.auxiliary.Adj w t)).card ≤ D := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using C.degree_le w

/-- The same collision witness can be used with larger label and degree bounds. -/
def enlarge {T : RGraph d W} {L' D' : ℕ} (C : CollisionData T L D)
    (hL : L ≤ L') (hD : D ≤ D') : CollisionData T L' D' where
  label := fun w => Fin.castLE hL (C.label w)
  auxiliary := C.auxiliary
  degree_le := fun w => (C.degree_le w).trans hD
  collision := by
    intro e he u hu v hv huv hcol
    apply C.collision e he u hu v hv huv
    apply Fin.ext
    exact congrArg (fun x : Fin L' => x.val) hcol

end CollisionData

/-- Enlarging either collision bound preserves property BC. -/
theorem HasBoundedCollision.mono {T : RGraph d W} {L' D' : ℕ}
    (h : HasBoundedCollision T L D) (hL : L ≤ L') (hD : D ≤ D') :
    HasBoundedCollision T L' D' := by
  obtain ⟨C⟩ := h
  exact ⟨C.enlarge hL hD⟩

/-- Assigning distinct rows on an edge gives an edge of a complete-factor product. -/
theorem complete_prod_edge_of_rows {X : RGraph d V} {e : Finset V}
    (he : e ∈ X.edges) (rows : V → Fin n) (hinj : Set.InjOn rows (e : Set V)) :
    e.image (fun v => (rows v, v)) ∈
      ((complete : RGraph d (Fin n)).prod X).edges := by
  apply mem_prod.mpr
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact X.uniform e he
  · rw [Finset.image_image]
    apply mem_complete.mpr
    change (e.image rows).card = d
    rw [Finset.card_image_iff.mpr hinj, X.uniform e he]
  · rw [Finset.image_image]
    change e.image id ∈ X.edges
    simpa using he

/-- A product homomorphism sends any such row assignment to an edge of its target. -/
theorem hom_image_edge_of_rows {X : RGraph d V} {T : RGraph d W}
    (h : Hom ((complete : RGraph d (Fin n)).prod X) T)
    {e : Finset V} (he : e ∈ X.edges) (rows : V → Fin n)
    (hinj : Set.InjOn rows (e : Set V)) :
    e.image (fun v => h (rows v, v)) ∈ T.edges := by
  change e.image (fun v => h.toFun (rows v, v)) ∈ T.edges
  simpa only [Finset.image_image, Function.comp_def] using
    h.map_edge _ (complete_prod_edge_of_rows he rows hinj)

/-- The column-selection part of cancellation. Frequent columns have chosen
values appearing at least `d` times. In all other columns, every fibre has
size at most `d-1`. -/
private theorem cancellation_from_columns
    {X : RGraph d V} {T : RGraph d W} (C : CollisionData T L D)
    (h : Hom ((complete : RGraph d (Fin n)).prod X) T)
    (hX : X.TwoCovered) (a₀ : Fin n)
    (S : V → Finset (Fin n)) (c : V → Fin L)
    (p : V → Prop) [DecidablePred p] (t : V → W)
    (hsmall : ∀ v, L ≤ (S v).card)
    (hlarge : ∀ v, d * D * (d - 1) + d < (S v).card)
    (hlabel : ∀ v, ∀ a ∈ S v, C.label (h (a, v)) = c v)
    (hfixed : ∀ v, p v → d ≤ ((S v).filter (fun a => h (a, v) = t v)).card)
    (hfree : ∀ v, ¬ p v → ∀ w, ((S v).filter (fun a => h (a, v) = w)).card ≤ d - 1) :
    Nonempty (Hom X T) := by
  classical
  have hdistinct : ∀ {u v : V}, ¬ p u → ¬ p v → c u = c v → u = v := by
    intro u v hpu hpv hcol
    by_contra huv
    obtain ⟨e, he, hue, hve⟩ := hX huv
    let free := e.filter (fun v => ¬ p v)
    let fixed := (e.filter p).image t
    have hbudget : fixed.card + free.card ≤ d := by
      have h₁ := Finset.card_image_le (s := e.filter p) (f := t)
      have h₂ := Finset.card_filter_add_card_filter_not (s := e) p
      have h₃ := X.uniform e he
      dsimp [fixed, free]
      omega
    obtain ⟨f, hf, hfinj, hf_fixed, hf_pair⟩ :=
      exists_collision_avoiding_selection C.auxiliary S (fun a v => h (a, v))
        free fixed a₀ d D (d - 1) C.degree_filter_le hbudget
        (fun v _ => hlarge v)
        (fun v hv => hfree v (Finset.mem_filter.mp hv).2)
    obtain ⟨rows, hrows, hrows_fixed, hrows_free⟩ :=
      extend_injective_rows e p (fun v => (S v).filter (fun a => h (a, v) = t v))
        f a₀ hfinj (by
          intro v hv hp
          rw [X.uniform e he]
          exact hfixed v hp)
    let g := fun v => h (rows v, v)
    have htarget : e.image g ∈ T.edges := hom_image_edge_of_rows h he rows hrows
    have hginj : Set.InjOn g (e : Set V) := by
      apply Finset.card_image_iff.mp
      rw [T.uniform _ htarget, X.uniform e he]
    have huf : u ∈ free := Finset.mem_filter.mpr ⟨hue, hpu⟩
    have hvf : v ∈ free := Finset.mem_filter.mpr ⟨hve, hpv⟩
    have hgu : g u = h (f u, u) := by dsimp [g]; rw [hrows_free u hue hpu]
    have hgv : g v = h (f v, v) := by dsimp [g]; rw [hrows_free v hve hpv]
    have hcolour : C.label (g u) = C.label (g v) := by
      rw [hgu, hgv, hlabel u _ (hf u huf), hlabel v _ (hf v hvf)]
      exact hcol
    obtain ⟨w, hw, hadj⟩ := C.collision _ htarget
      (g u) (Finset.mem_image.mpr ⟨u, hue, rfl⟩)
      (g v) (Finset.mem_image.mpr ⟨v, hve, rfl⟩)
      (fun heq => huv (hginj hue hve heq)) hcolour
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    have havoid (y : V) (hye : y ∈ e) (hyp : ¬ p y) :
        ¬ C.auxiliary.Adj (g y) (g x) := by
      have hyf : y ∈ free := Finset.mem_filter.mpr ⟨hye, hyp⟩
      have hgy : g y = h (f y, y) := by dsimp [g]; rw [hrows_free y hye hyp]
      rw [hgy]
      by_cases hpx : p x
      · have hgx : g x = t x := (Finset.mem_filter.mp (hrows_fixed x hx hpx)).2
        rw [hgx]
        exact hf_fixed y hyf (t x)
          (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hpx⟩, rfl⟩)
      · have hgx : g x = h (f x, x) := by dsimp [g]; rw [hrows_free x hx hpx]
        rw [hgx]
        exact hf_pair y hyf x (Finset.mem_filter.mpr ⟨hx, hpx⟩)
    exact hadj.elim (havoid u hue hpu) (havoid v hve hpv)
  let U := Finset.univ.filter (fun v => ¬ p v)
  have hU : U.card ≤ L := by
    have hi : Set.InjOn c (U : Set V) := by
      intro u hu v hv hc
      exact hdistinct (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hc
    calc
      U.card = (U.image c).card := (Finset.card_image_iff.mpr hi).symm
      _ ≤ Fintype.card (Fin L) := Finset.card_le_univ _
      _ = L := Fintype.card_fin _
  obtain ⟨f, hf, hfinj⟩ := exists_injective_selection_avoiding U S ∅ a₀ (by
    intro v _
    simpa using hU.trans (hsmall v))
  let g := fun v => if p v then t v else h (f v, v)
  refine ⟨⟨g, ?_⟩⟩
  intro e he
  have hinj : Set.InjOn f (↑(e.filter (fun v => ¬ p v)) : Set V) := by
    intro u hu v hv hfv
    exact hfinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩) hfv
  obtain ⟨rows, hrows, hrows_fixed, hrows_free⟩ :=
    extend_injective_rows e p (fun v => (S v).filter (fun a => h (a, v) = t v))
      f a₀ hinj (by
        intro v hv hp
        rw [X.uniform e he]
        exact hfixed v hp)
  have heq : e.image g = e.image (fun v => h (rows v, v)) := by
    apply Finset.image_congr
    intro v hv
    by_cases hp : p v
    · simp only [g, if_pos hp]
      exact (Finset.mem_filter.mp (hrows_fixed v hv hp)).2.symm
    · simp only [g, if_neg hp, hrows_free v hv hp]
  rw [heq]
  exact hom_image_edge_of_rows h he rows hrows

/-- Lemma 3.2: a sufficiently large complete factor can be cancelled from
a homomorphism into a template with bounded collision data. -/
theorem boundedCollision_cancellation
    {X : RGraph d V} {T : RGraph d W}
    (hT : HasBoundedCollision T L D) (hn : collisionBound d L D ≤ n)
    (hX : X.TwoCovered) (hne : X.edges.Nonempty)
    (h : Hom ((complete : RGraph d (Fin n)).prod X) T) :
    Nonempty (Hom X T) := by
  classical
  obtain ⟨C⟩ := hT
  have hnpos : 0 < n := by
    have h₁ : d + 1 ≤ collisionBound d L D := le_max_left _ _
    omega
  let a₀ : Fin n := ⟨0, hnpos⟩
  by_cases hd : d = 0
  · refine ⟨⟨fun v => h (a₀, v), ?_⟩⟩
    intro e he
    apply hom_image_edge_of_rows h he (fun _ => a₀)
    have he0 : e = ∅ := Finset.card_eq_zero.mp ((X.uniform e he).trans hd)
    simp [he0]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  obtain ⟨e, he⟩ := hne
  have hepos : 0 < e.card := by rw [X.uniform e he]; exact hdpos
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hepos
  let colour₀ : Fin L := C.label (h (a₀, v₀))
  let k := max L (d * D * (d - 1) + d + 1)
  have hnk : L * k ≤ n := (le_max_right _ _).trans hn
  have hchoose (v : V) :
      ∃ colour : Fin L, k ≤ (Finset.univ.filter (fun a => C.label (h (a, v)) = colour)).card := by
    apply exists_large_fibre (fun a : Fin n => C.label (h (a, v))) colour₀ k
    simpa using hnk
  choose c hc using hchoose
  let S := fun v => Finset.univ.filter (fun a : Fin n => C.label (h (a, v)) = c v)
  let p := fun v => ∃ w : W, d ≤ ((S v).filter (fun a => h (a, v) = w)).card
  have ht (v : V) : ∃ w : W,
      p v → d ≤ ((S v).filter (fun a => h (a, v) = w)).card := by
    by_cases hp : p v
    · obtain ⟨w, hw⟩ := hp
      exact ⟨w, fun _ => hw⟩
    · exact ⟨h (a₀, v), fun hp' => (hp hp').elim⟩
  choose t ht using ht
  apply cancellation_from_columns C h hX a₀ S c p t
  · intro v
    exact (le_max_left _ _).trans (hc v)
  · intro v
    have hh := (le_max_right L (d * D * (d - 1) + d + 1)).trans (hc v)
    change d * D * (d - 1) + d < (S v).card
    change d * D * (d - 1) + d + 1 ≤ (S v).card at hh
    omega
  · intro v a ha
    exact (Finset.mem_filter.mp ha).2
  · exact ht
  · intro v hp w
    have hh : ¬ d ≤ ((S v).filter (fun a => h (a, v) = w)).card :=
      fun hh => hp ⟨w, hh⟩
    omega

end SingleTuran
