import QuiverMutation.Ren.QuiverN
import QuiverMutation.Collatz.Presentation

/-!
# An existential, computable Collatz quiver on 38 vertices (via Ren's universal group)

This file is new (not backported). Ren's `2/3` group `P` is universal
(`Ren.SmallPresentationStatements.exists_two_three_universal_with_abelianization_Z`), so the Collatz group
`⟨a, b, t, s, c | collatzRels⟩` embeds into it. Choosing words for the images of the five generators gives a fixed
letter substitution `φ : Word 5 → Word 2` (primitive recursive) with
`IsTrivial collatzRels u ↔ IsTrivial (renRelsOfFP P) (φ u)` (`collatz_reduction`). The norm route for the three
relators of `P` (`NormRoute.isTrivial_iff_mutEquivN3`, certificate `winHyp_renN` from `Ren/QuiverN.lean`) then turns
the Collatz problem into mutation equivalence on `4 · 3 + 26 = 38` vertices, with primitive recursive targets
(`primrec_tgtN3`).

* `substW`, `mk_substW`, `primrec_substW`: letter substitution of words;
* `primrec_collatzWord`: `n ↦ [c, a^n b a^{-n}]` is primitive recursive;
* `collatz_reduction`: the reduction to Ren's three relators;
* **`collatz_quiver38`**: `∃ (src : Mat 38) (tgt : ℕ → Mat 38), IsSkew src ∧ Computable tgt ∧
  ∀ n, (∃ k, Collatz.collatz^[k] n = 1) ↔ MutEquiv src (tgt n)`.

The source and targets are existential (the embedding comes from Higman's theorem), but the target map is
computable, so the statement is not trivialized by choice.
-/

namespace NormRoute

open SmallCancel Tang QuiverMutation WordProblem Collatz

/-! ### Letter substitution -/

/-- Substitute the word `w i` for the letter `i` (and its formal inverse for `i⁻¹`). -/
def substW {k m : ℕ} (w : Fin k → Word m) (u : Word k) : Word m :=
  u.flatMap fun a => cond a.2 (w a.1) (FreeGroup.invRev (w a.1))

theorem mk_substW {k m : ℕ} (w : Fin k → Word m) (u : Word k) :
    FreeGroup.mk (substW w u) = FreeGroup.lift (fun i => FreeGroup.mk (w i)) (FreeGroup.mk u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have hcons : FreeGroup.mk (a :: u) = FreeGroup.mk [a] * FreeGroup.mk u := by
      rw [FreeGroup.mul_mk]; rfl
    rw [hcons, map_mul, ← ih, substW, List.flatMap_cons, ← FreeGroup.mul_mk]
    congr 1
    obtain ⟨i, b⟩ := a
    cases b
    · simp [FreeGroup.lift_mk, ← FreeGroup.inv_mk]
    · simp [FreeGroup.lift_mk]

theorem primrec_substW {k m : ℕ} (w : Fin k → Word m) : Primrec (substW w) :=
  Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite fun a : Fin k × Bool => cond a.2 (w a.1) (FreeGroup.invRev (w a.1))).comp
      Primrec.snd).to₂

/-! ### The Collatz words are primitive recursive -/

theorem primrec_replicate {α : Type*} [Primcodable α] (a : α) :
    Primrec fun n : ℕ => List.replicate n a := by
  refine (Primrec.nat_rec₁ ([] : List α)
    ((Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂)).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ]; rw [← ih]

theorem primrec_collatzWord : Primrec collatzWord := by
  have hp := primrec_replicate ((0 : Fin 5), true)
  have hm := primrec_replicate ((0 : Fin 5), false)
  have hb (b : Bool) : Primrec fun n : ℕ =>
      List.replicate n ((0 : Fin 5), true) ++ ((1 : Fin 5), b) :: List.replicate n ((0 : Fin 5), false) :=
    Primrec.list_append.comp hp (Primrec.list_cons.comp (Primrec.const _) hm)
  refine (Primrec.list_cons.comp (Primrec.const ((4 : Fin 5), true))
    (Primrec.list_append.comp (hb true)
      (Primrec.list_cons.comp (Primrec.const ((4 : Fin 5), false)) (hb false)))).of_eq fun n => ?_
  rw [collatzWord_eq, List.cons_append, List.append_assoc]

/-! ### Reduction of the Collatz group to Ren's universal group -/

/-- Ren's word problem of any presentation is ours for `List.ofFn P.relator`. -/
theorem fp_wordProblem_iff_isTrivial {k r : ℕ} (P : Ren.SmallPresentationStatements.FP k r)
    (w : Word k) : P.wordProblem w ↔ IsTrivial (List.ofFn P.relator) w := by
  unfold Ren.SmallPresentationStatements.FP.wordProblem IsTrivial
  rw [PresentedGroup.mk_eq_one_iff]
  have e : P.relSet = {g | ∃ r ∈ List.ofFn P.relator, FreeGroup.mk r = g} := by
    ext g
    simp only [Ren.SmallPresentationStatements.FP.relSet, Set.mem_range, Set.mem_setOf_eq,
      List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨P.relator i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  rw [e]

/-- The Collatz presentation as a Ren presentation. -/
def collatzFP : Ren.SmallPresentationStatements.FP 5 collatzRels.length := ⟨collatzRels.get⟩

/-- **The Collatz word problem reduces, by a fixed letter substitution, to Ren's three relators.** -/
theorem collatz_reduction : ∃ P : Ren.SmallPresentationStatements.FP 2 3, ∃ φ : Word 5 → Word 2,
    Primrec φ ∧ ∀ u, IsTrivial collatzRels u ↔ IsTrivial (renRelsOfFP P) (φ u) := by
  obtain ⟨P, hU, -, -⟩ :=
    Ren.SmallPresentationStatements.exists_two_three_universal_with_abelianization_Z
  obtain ⟨f, hf⟩ := hU 5 _ collatzFP
  have hsurj (g : P.Group) : ∃ w : Word 2, PresentedGroup.mk P.relSet (FreeGroup.mk w) = g := by
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ g
    exact ⟨x.toWord, by rw [FreeGroup.mk_toWord]⟩
  choose w hw using fun i : Fin 5 => hsurj (f (PresentedGroup.of i))
  refine ⟨P, substW w, primrec_substW w, fun u => ?_⟩
  have hhom : f.comp (PresentedGroup.mk collatzFP.relSet) =
      (PresentedGroup.mk P.relSet).comp (FreeGroup.lift fun i => FreeGroup.mk (w i)) :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of, hw]
      rfl
  have hrels : List.ofFn collatzFP.relator = collatzRels := List.ofFn_get collatzRels
  calc IsTrivial collatzRels u ↔ collatzFP.wordProblem u := by
        rw [fp_wordProblem_iff_isTrivial, hrels]
    _ ↔ f (PresentedGroup.mk collatzFP.relSet (FreeGroup.mk u)) = 1 :=
        ⟨fun h => by rw [Ren.SmallPresentationStatements.FP.wordProblem] at h; rw [h, map_one],
          fun h => hf (h.trans (map_one f).symm)⟩
    _ ↔ PresentedGroup.mk P.relSet
          (FreeGroup.lift (fun i => FreeGroup.mk (w i)) (FreeGroup.mk u)) = 1 := by
        rw [← MonoidHom.comp_apply, hhom, MonoidHom.comp_apply]
    _ ↔ P.wordProblem (substW w u) := by
        rw [Ren.SmallPresentationStatements.FP.wordProblem, mk_substW]
    _ ↔ IsTrivial (renRelsOfFP P) (substW w u) := ren_wordProblem_iff_isTrivial P _

/-! ### The 38-vertex quiver -/

private theorem collatz_transport {N N' : ℕ} (h : N = N') (src : Mat N) (tgt : ℕ → Mat N)
    (hs : IsSkew src) (hc : Computable tgt)
    (hi : ∀ n, (∃ k, Collatz.collatz^[k] n = 1) ↔ MutEquiv src (tgt n)) :
    ∃ (src : Mat N') (tgt : ℕ → Mat N'), IsSkew src ∧ Computable tgt ∧
      ∀ n, (∃ k, Collatz.collatz^[k] n = 1) ↔ MutEquiv src (tgt n) := by
  subst h; exact ⟨src, tgt, hs, hc, hi⟩

/-- **An existential, computable Collatz quiver on 38 vertices**: the Collatz trajectory of `n` reaches `1` iff
the fixed `38 × 38` quiver `src` is mutation equivalent to `tgt n`, and `n ↦ tgt n` is computable. -/
theorem collatz_quiver38 : ∃ (src : Mat 38) (tgt : ℕ → Mat 38), IsSkew src ∧ Computable tgt ∧
    ∀ n, (∃ k, Collatz.collatz^[k] n = 1) ↔ MutEquiv src (tgt n) := by
  obtain ⟨P, φ, hφ, hred⟩ := collatz_reduction
  have hlen : (renRelsOfFP P).length = 3 := renRelsOfFP_length P
  have hN : NSC3of (GN (renRelsOfFP P) ξRen).length = 38 := by rw [NSC3of_GN, hlen]
  have hodd : Odd (renRelsOfFP P).length := by rw [hlen]; decide
  refine collatz_transport hN (srcN3 (renRelsOfFP P) ξRen)
    (fun n => tgtN3 (renRelsOfFP P) ξRen (φ (collatzWord n)))
    (quiverOfSC3E_skew _ (frameHyp_vN (renRelsOfFP P) ξRen) (admE_EN (renRelsOfFP P) ξRen) _)
    ((primrec_tgtN3 (renRelsOfFP P) ξRen).comp (hφ.comp primrec_collatzWord)).to_comp
    fun n => ?_
  exact (isTrivial_collatzWord_iff' n).symm.trans ((hred _).trans
    (isTrivial_iff_mutEquivN3 (renRelsOfFP P) ξRen winHyp_renN hRenN_reduced hodd _))

end NormRoute
