import QuiverMutation.Surfaces2.Prop410All

/-!
# Tagged triangulations in the dart model (SURF2; [FST, §7 and §9])

**Model.** By [FST, Def 9.2 and Lemma 9.3] (and the proof of [FST, Thm 7.9]) every tagged triangulation is
`τ(T°, ε)` for an ideal triangulation `T°` and a sign `ε` at the punctures (`ε(a) = -1`: switch the tags at `a`),
and `τ(T°, ε) = τ(T°, ε')` iff `ε, ε'` agree at all punctures not enclosed by a self-folded triangle of `T°`;
changing `ε` at an enclosed puncture exchanges the tagged arcs of its inner arc and of its loop.  A *labelled*
tagged triangulation in the dart model (`TagTri D L`) is therefore a gluing `G` (the ideal triangulation `T°`),
a sign function `ε : D → Bool` constant on marked points (`true` = `ε(a) = -1`, notched), plain at boundary
points, and a labelling `lab : L ≃ Arc G.α` of the arcs of `T°` (the labels of the tagged arcs,
[FST, Def 9.6]: the ordinary arc of `T°` keeps the label of its tagged arc).  The identification of these data
with maximal collections of pairwise compatible tagged arcs ([FST, Def 7.1, 7.4]) is [FST, Lemma 9.3] and is
topological; it is not formalized here.

* `TagTri.B` — [FST, Def 9.6]: `B(T) = B(T°)`, indexed by the labels.
* `TagTri.tflip` — the flip of the tagged arc labelled `k`, computed in a closed stratum containing `T` and the
  flipped triangulation (the proof of [FST, Lemma 9.7]): an ordinary flip if the arc of `T°` is flippable; if it
  is the inner arc `β` of a self-folded triangle with loop `γ`, switch `ε` at the enclosed puncture (which
  relabels `β ↔ γ`) and flip `γ`; in a once-punctured monogon just switch `ε`.
* `TagTri.tflip_B` — **[FST, Lemma 9.7]**: `B(tflip T k) = μ_k B(T)`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A function on darts that is constant on marked points, as a function on marked points. -/
def εV (G : Gluing D) (ε : D → Bool) (hε : ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → ε d = ε d') : G.Vtx → Bool :=
  Quotient.lift ε (fun a b hab => hε a b (Quotient.sound hab))

/-- Signs transported through the flip at `e`. -/
noncomputable def epsFlip (G : Gluing D) (e : D) (ε : D → Bool)
    (hε : ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → ε d = ε d') (d : D) : Bool :=
  G.εV ε hε (G.flipLabel e d)

lemma epsFlip_const (G : Gluing D) {e : D} (h : G.Flippable e) (ε : D → Bool)
    (hε : ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → ε d = ε d') :
    ∀ d d', (⟦d⟧ : (G.flip e).Vtx) = ⟦d'⟧ → G.epsFlip e ε hε d = G.epsFlip e ε hε d' := by
  intro d d' hdd
  unfold epsFlip
  rw [flipLabel_eqv h (Quotient.exact hdd)]

lemma epsFlip_of_ne (G : Gluing D) {e : D} (ε : D → Bool) (hε : ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → ε d = ε d')
    {d : D} (h1 : d ≠ e) (h2 : d ≠ G.α e) : G.epsFlip e ε hε d = ε d := by
  unfold epsFlip; rw [flipLabel_of_ne h1 h2]; rfl

lemma epsFlip_bdry (G : Gluing D) {e : D} (h : G.Flippable e) (ε : D → Bool)
    (hε : ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → ε d = ε d') {b : D} (hb : G.α b = b) :
    G.epsFlip e ε hε b = ε b := by
  have h1 : b ≠ e := fun h' => h.1 (h' ▸ hb)
  have h2 : b ≠ G.α e := fun h' => by
    have : G.α (G.α e) = G.α e := h' ▸ hb
    rw [G.α2] at this; exact h.1 this.symm
  exact G.epsFlip_of_ne ε hε h1 h2

/-- Switching the sign at the marked point of `q`. -/
noncomputable def epsTog (G : Gluing D) (q : D) (ε : D → Bool) (d : D) : Bool :=
  by classical exact if (⟦d⟧ : G.Vtx) = ⟦q⟧ then !ε d else ε d

lemma epsTog_const (G : Gluing D) (q : D) (ε : D → Bool) (hε : ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → ε d = ε d') :
    ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → G.epsTog q ε d = G.epsTog q ε d' := by
  classical
  intro d d' h
  unfold epsTog
  by_cases hq : (⟦d⟧ : G.Vtx) = ⟦q⟧
  · rw [if_pos hq, if_pos (h ▸ hq), hε d d' h]
  · rw [if_neg hq, if_neg (h ▸ hq), hε d d' h]

/-- An enclosed puncture: its only corner is `q`. -/
lemma vtx_eq_of_encl (G : Gluing D) {q : D} (hq : G.α q = G.σ (G.σ q)) {d : D}
    (hd : (⟦d⟧ : G.Vtx) = ⟦q⟧) : d = q := by
  have hqa : G.α q ≠ q := by rw [hq]; exact G.σσ_ne q
  refine G.eq_of_vtx_of_fixed (fun x hx => ?_) (fun y hy => ?_) hd
  · obtain ⟨-, hx⟩ := hx
    apply G.α_injective
    rw [hq]
    calc G.α x = G.σ (G.σ (G.σ (G.α x))) := (G.σ3 _).symm
      _ = G.σ (G.σ q) := by rw [← hx]
  · obtain ⟨-, rfl⟩ := hy
    rw [hq, G.σ3]

lemma epsTog_bdry (G : Gluing D) {q : D} (hq : G.α q = G.σ (G.σ q)) (ε : D → Bool) {b : D}
    (hb : G.α b = b) : G.epsTog q ε b = ε b := by
  classical
  unfold epsTog
  rw [if_neg]
  intro h
  have := G.vtx_eq_of_encl hq h
  rw [this, hq] at hb
  exact G.σσ_ne q hb

/-- The corner of the enclosed puncture of a folded arc `c`. -/
noncomputable def foldQ (G : Gluing D) (c : Arc G.α) : D :=
  by classical exact if G.α (rep c) = G.σ (G.σ (rep c)) then rep c else G.α (rep c)

lemma foldQ_spec (G : Gluing D) {c : Arc G.α} (hf : G.Fold (rep c)) :
    G.α (G.foldQ c) = G.σ (G.σ (G.foldQ c)) := by
  classical
  unfold foldQ
  by_cases h : G.α (rep c) = G.σ (G.σ (rep c))
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    have h' : G.α (rep c) = G.σ (rep c) := hf.resolve_right h
    rw [G.α2, h', G.σ3]

lemma arcOf_foldQ (G : Gluing D) (c : Arc G.α) : arcOf G.α (G.foldQ c) = some c := by
  classical
  unfold foldQ
  split_ifs
  · exact arcOf_rep c
  · rw [arcOf_alpha G.α2]; exact arcOf_rep c

end Gluing

/-- A labelled tagged triangulation in the dart model ([FST, Def 9.2, Lemma 9.3, Def 9.6]). -/
structure TagTri (D : Type*) [Fintype D] [DecidableEq D] (L : Type*) where
  /-- the ideal triangulation `T°` -/
  G : Gluing D
  /-- the signs (`true`: the tags at the marked point of the dart are switched) -/
  ε : D → Bool
  ε_const : ∀ d d', (⟦d⟧ : G.Vtx) = ⟦d'⟧ → ε d = ε d'
  bdry_plain : ∀ b, G.α b = b → ε b = false
  /-- the labels of the (tagged) arcs -/
  lab : L ≃ Arc G.α

namespace TagTri

variable {D : Type*} [Fintype D] [DecidableEq D] {L : Type*} [DecidableEq L]

/-- **[FST, Def 9.6]**: the signed adjacency matrix of a tagged triangulation is that of `T°`. -/
noncomputable def B (T : TagTri D L) : Matrix L L ℤ := T.G.Bmat.submatrix T.lab T.lab

/-- An ordinary flip (inside the closed stratum of `ε`). -/
noncomputable def flipOrd (T : TagTri D L) (e : D) (h : T.G.Flippable e) : TagTri D L where
  G := T.G.flip e
  ε := T.G.epsFlip e T.ε T.ε_const
  ε_const := T.G.epsFlip_const h T.ε T.ε_const
  bdry_plain := fun b hb => by
    rw [T.G.epsFlip_bdry h T.ε T.ε_const hb]; exact T.bdry_plain b hb
  lab := T.lab

/-- Switching the sign at an enclosed puncture, with a new labelling. -/
noncomputable def toggle (T : TagTri D L) (q : D) (hq : T.G.α q = T.G.σ (T.G.σ q)) (lab' : L ≃ Arc T.G.α) :
    TagTri D L where
  G := T.G
  ε := T.G.epsTog q T.ε
  ε_const := T.G.epsTog_const q T.ε T.ε_const
  bdry_plain := fun b hb => by rw [T.G.epsTog_bdry hq T.ε hb]; exact T.bdry_plain b hb
  lab := lab'

/-- **The flip of the tagged arc labelled `k`** (computed in a closed stratum, as in the proof of
[FST, Lemma 9.7]). -/
noncomputable def tflip (T : TagTri D L) (k : L) : TagTri D L :=
  if hf : T.G.Fold (rep (T.lab k)) then
    if hp : T.G.piA (T.lab k) = none then
      T.toggle (T.G.foldQ (T.lab k)) (T.G.foldQ_spec hf) T.lab
    else
      (T.toggle (T.G.foldQ (T.lab k)) (T.G.foldQ_spec hf)
        (T.lab.trans (Equiv.swap (T.lab k) ((T.G.piA (T.lab k)).get (Option.isSome_iff_ne_none.mpr hp))))).flipOrd
        (rep ((T.G.piA (T.lab k)).get (Option.isSome_iff_ne_none.mpr hp)))
        (T.G.Flippable_rep_of_not_fold (T.G.piD_not_fold (Option.eq_some_of_isSome _)))
  else T.flipOrd (rep (T.lab k)) ⟨(rep_spec _).1, hf⟩

lemma tflip_of_not {T : TagTri D L} {k : L} (hf : ¬ T.G.Fold (rep (T.lab k))) :
    T.tflip k = T.flipOrd (rep (T.lab k)) ⟨(rep_spec _).1, hf⟩ := dif_neg hf

lemma B_submatrix_gmutate (T : TagTri D L) (k : L) :
    (Tang.gmutate (T.lab k) T.G.Bmat).submatrix T.lab T.lab = Tang.gmutate k T.B := by
  have := Tang.gmutate_submatrix T.lab.toEmbedding T.G.Bmat k
  simpa using this

/-- **[FST, Lemma 9.7]**: flips of tagged triangulations are mutations of their signed adjacency matrices. -/
theorem tflip_B (T : TagTri D L) (k : L) : (T.tflip k).B = Tang.gmutate k T.B := by
  rw [← B_submatrix_gmutate]
  unfold tflip
  by_cases hf : T.G.Fold (rep (T.lab k))
  · rw [dif_pos hf]
    by_cases hp : T.G.piA (T.lab k) = none
    · rw [dif_pos hp]
      show T.G.Bmat.submatrix T.lab T.lab = _
      rw [gmutate_Bmat_of_none T.G hp]
    · rw [dif_neg hp]
      set r := (T.G.piA (T.lab k)).get (Option.isSome_iff_ne_none.mpr hp) with hr
      have hpr : T.G.piA (T.lab k) = some r := Option.eq_some_of_isSome _
      have hnr : ¬ T.G.Fold (rep r) := T.G.piD_not_fold hpr
      have hrr := T.G.piA_of_not_fold hnr
      have hfl := T.G.Flippable_rep_of_not_fold hnr
      show (T.G.flip (rep r)).Bmat.submatrix (T.lab.trans (Equiv.swap (T.lab k) r))
        (T.lab.trans (Equiv.swap (T.lab k) r)) = _
      have h1 := Tang.grelabel_gmutate (Equiv.swap (T.lab k) r) (T.lab k) T.G.Bmat
      rw [Equiv.swap_apply_left, grelabel_swap_Bmat T.G hpr hrr] at h1
      rw [← h1, flip_Bmat hfl, kArc_rep T.G hfl]
      funext a b
      simp [Tang.grelabel]
  · rw [dif_neg hf]
    have hfl : T.G.Flippable (rep (T.lab k)) := ⟨(rep_spec _).1, hf⟩
    show (T.G.flip (rep (T.lab k))).Bmat.submatrix T.lab T.lab = _
    rw [flip_Bmat hfl, kArc_rep T.G hfl]
    rfl

end TagTri

end QuiverMutation.Surfaces
