import QuiverMutation.Surfaces2.TaggedConn

/-!
# [FST, Prop 7.10] modulo the mapping class group (SURF2)

`TFlipIso T1 T2 φ`: `T1` and `T2` are related by tagged flips to tagged triangulations that are isomorphic as
unlabelled tagged triangulations (an isomorphism of the ideal triangulations `T°` extending the boundary
correspondence `φ` and respecting the signs at all punctures not enclosed by self-folded triangles; by
[FST, Lemma 9.3] the sign at an enclosed puncture does not change the tagged triangulation).

* `prop_7_10` — if the surface is not closed with exactly one puncture, any two tagged triangulations of the same
  surface type are related by tagged flips and an isomorphism.
* `prop_7_10_closed` — for a closed surface with exactly one puncture, two tagged triangulations are so related iff
  they have the same tag at the puncture: the flip graph has two components (all ends plain / all ends notched).

The isotopy-level statement (flips connect tagged triangulations of one fixed topological surface) is not
formalized; the statements are modulo the mapping class group, for the combinatorial surface type, as for
`flip_connected`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace TagTri

variable {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
  {L1 L2 : Type*} [DecidableEq L1] [DecidableEq L2]

/-- Related by tagged flips and an isomorphism of unlabelled tagged triangulations extending `φ`. -/
def TFlipIso (T1 : TagTri D1 L1) (T2 : TagTri D2 L2) (φ : T1.G.Bdry ≃ T2.G.Bdry) : Prop :=
  ∃ (T1' : TagTri D1 L1) (T2' : TagTri D2 L2), TReach T1 T1' ∧ TReach T2 T2' ∧
    ∃ ψ : Iso T1'.G T2'.G, (∀ b : T1.G.Bdry, ψ.toEquiv b.1 = (φ b).1) ∧
      ∀ d, ¬ T1'.G.Enc d → T2'.ε (ψ.toEquiv d) = T1'.ε d

/-- **[FST, Prop 7.10] modulo the mapping class group**: unless the surface is closed with exactly one
puncture, two tagged triangulations of the same surface type are related by tagged flips and an isomorphism. -/
theorem prop_7_10 (T1 : TagTri D1 L1) (T2 : TagTri D2 L2) (hc1 : T1.G.Connected) (hc2 : T2.G.Connected)
    (ST : SameType T1.G T2.G) (hex : ¬ (T1.G.bdryCount = 0 ∧ T1.G.numV = 1)) : TFlipIso T1 T2 ST.bdry := by
  obtain ⟨T1', hR1, hp1⟩ := exists_plain _ T1 le_rfl hc1 hex
  have hex2 : ¬ (T2.G.bdryCount = 0 ∧ T2.G.numV = 1) := by
    rw [← ST.bdryCount_eq, ← ST.numV_eq]; exact hex
  obtain ⟨T2', hR2, hp2⟩ := exists_plain _ T2 le_rfl hc2 hex2
  obtain ⟨es1, hes1⟩ := TReach_G hR1
  obtain ⟨es2, hes2⟩ := TReach_G hR2
  obtain ⟨fs1, fs2, ψ, hψ⟩ := flip_connected (hc1.flipSeq es1) (hc2.flipSeq es2) (ST.flipSeq es1 es2)
  obtain ⟨T1'', hR1', hG1, hε1⟩ := lift_flipSeq fs1 T1' false hp1
  obtain ⟨T2'', hR2', hG2, hε2⟩ := lift_flipSeq fs2 T2' false hp2
  refine ⟨T1'', T2'', hR1.trans hR1', hR2.trans hR2',
    Iso.ofEq (by rw [hG1, hes1]) (by rw [hG2, hes2]) ψ, fun b => hψ b, fun d _ => ?_⟩
  rw [hε1, hε2]

/-- In a closed gluing with a single marked point there are no self-folded triangles. -/
lemma not_enc_of_one {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D) (h1 : G.numV = 1) (d : D) :
    ¬ G.Enc d := by
  rintro ⟨q, -, hq⟩
  have hsub : Subsingleton G.Vtx := Fintype.card_le_one_iff_subsingleton.mp (by unfold numV at h1; omega)
  have := G.vtx_eq_of_encl hq (d := G.σ q) (Subsingleton.elim _ _)
  exact G.σne q this

lemma not_fold_of_one {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D) (h1 : G.numV = 1)
    (c : Arc G.α) : ¬ G.Fold (rep c) := fun hf =>
  not_enc_of_one G h1 (G.foldQ c) ⟨G.foldQ c, rfl, G.foldQ_spec hf⟩

/-- In a closed surface with one puncture, tagged flips keep the sign at the puncture. -/
lemma TReach_const_of_one {D : Type*} [Fintype D] [DecidableEq D] {L : Type*} [DecidableEq L]
    {T T' : TagTri D L} (h : TReach T T') (h1 : T.G.numV = 1) {c : Bool} (hc : ∀ d, T.ε d = c) :
    (∀ d, T'.ε d = c) ∧ T'.G.numV = 1 := by
  induction h with
  | refl => exact ⟨hc, h1⟩
  | tail _ hbc ih =>
    rename_i b b' _
    obtain ⟨ihc, ih1⟩ := ih
    obtain ⟨k, rfl⟩ := hbc
    have hnf := not_fold_of_one b.G ih1 (b.lab k)
    rw [tflip_of_not hnf]
    exact ⟨b.flipOrd_ε_const _ _ ihc, by show (b.G.flip _).numV = 1; rw [numV_flip]; exact ih1⟩

lemma ε_const_of_one {D : Type*} [Fintype D] [DecidableEq D] {L : Type*} (T : TagTri D L)
    (h1 : T.G.numV = 1) (d0 d : D) : T.ε d = T.ε d0 := by
  have hsub : Subsingleton T.G.Vtx := Fintype.card_le_one_iff_subsingleton.mp (by unfold numV at h1; omega)
  exact T.ε_const d d0 (Subsingleton.elim _ _)

/-- **[FST, Prop 7.10], closed surfaces with one puncture**, modulo the mapping class group: two tagged
triangulations are related by tagged flips and an isomorphism iff they have the same tag at the puncture.
(Stated for every surface with a single marked point; if that point is on the boundary, all tags are plain and
both sides hold, in accordance with `prop_7_10`.) -/
theorem prop_7_10_closed (T1 : TagTri D1 L1) (T2 : TagTri D2 L2) (hc1 : T1.G.Connected) (hc2 : T2.G.Connected)
    (ST : SameType T1.G T2.G) (h1 : T1.G.numV = 1) (d1 : D1) (d2 : D2) :
    TFlipIso T1 T2 ST.bdry ↔ T1.ε d1 = T2.ε d2 := by
  have h2 : T2.G.numV = 1 := ST.numV_eq ▸ h1
  constructor
  · rintro ⟨T1', T2', hR1, hR2, ψ, -, hε⟩
    obtain ⟨hc1', h1'⟩ := TReach_const_of_one hR1 h1 (T1.ε_const_of_one h1 d1)
    obtain ⟨hc2', -⟩ := TReach_const_of_one hR2 h2 (T2.ε_const_of_one h2 d2)
    have := hε d1 (not_enc_of_one T1'.G h1' d1)
    rw [hc1', hc2'] at this
    exact this.symm
  · intro hεe
    obtain ⟨fs1, fs2, ψ, hψ⟩ := flip_connected hc1 hc2 ST
    obtain ⟨T1'', hR1, hG1, hε1⟩ := lift_flipSeq fs1 T1 (T1.ε d1) (T1.ε_const_of_one h1 d1)
    obtain ⟨T2'', hR2, hG2, hε2⟩ := lift_flipSeq fs2 T2 (T1.ε d1)
      (fun d => (T2.ε_const_of_one h2 d2 d).trans hεe.symm)
    refine ⟨T1'', T2'', hR1, hR2, Iso.ofEq hG1 hG2.symm ψ, fun b => hψ b, fun d _ => ?_⟩
    rw [hε1, hε2]

end TagTri

end QuiverMutation.Surfaces
