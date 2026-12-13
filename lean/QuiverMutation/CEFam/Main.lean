import QuiverMutation.CEFam.Group
import QuiverMutation.CEFam.Pad
import QuiverMutation.Ren.Pair38

/-!
# Every c.e. equivalence relation is a restriction of mutation equivalence on 38 vertices

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3, **Theorem**: every c.e. equivalence relation
`E` on `ℕ` is computably isomorphic to the restriction of mutation equivalence to a decidable set of
connected, all-even 38-vertex quivers, all with many-one complete ambient classes, with a primitive
recursive range test.

`ce_equivalence_family`: there is a primitive recursive, injective `f : ℕ → Mat 38` with primitive
recursive range such that every `f i` is skew, connected and all-even, `f i ∼ f j ↔ i E j`, and every
class `[f i]` is c.e. and many-one complete.

Route: `exists_words` (group `L`, separation, Higman, universality) gives words `u i` in Ren's universal
group; the frames `tgtN3 (u i)` satisfy `tgtN3 (u i) ∼ tgtN3 (u j) ↔ u i = u j` (`tgtN3_pair_iff`);
padding by powers of `r = T⁻⁴G⁻¹T⁴G ∈ N` (`mutEquiv_pad`, `padF`) gives injectivity and strictly
increasing heights.
-/

namespace CEFam

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ
  Tang QuiverMutation Matrix WordProblem NormRoute NormRoute.PairN3

/-! ### Padding stays in the mutation class -/

theorem rW_mem {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) :
    FreeGroup.mk rW ∈ NsubJ (TLN rels ξ) := by
  rw [rW_eq]
  exact Subgroup.subset_normalClosure ⟨FreeGroup.mk t4gW, ⟨t4gW, by simp [TLN], rfl⟩, rfl⟩

theorem frameW_rPow {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) (n : ℕ) (z : W2) :
    frameW rels ξ (Mr ^ n * repF2.wmat z) = frameWord rels ξ (rPow n ++ z) := by
  rw [frameWord_eq, wmat_rPow_append]

/-- **Padding by `r^n` preserves the mutation class.** -/
theorem mutEquiv_pad {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) (hodd : Odd rels.length)
    (n : ℕ) (z : W2) : MutEquiv (frameWord rels ξ z) (frameW rels ξ (Mr ^ n * repF2.wmat z)) := by
  rw [frameW_rPow, frameWord_iff rels ξ hodd z (rPow n ++ z)]
  · rw [← FreeGroup.mul_mk, mk_rPow_append, mk_invA, mul_inv_cancel_right]
    exact Subgroup.pow_mem _ (rW_mem rels ξ) n
  · rw [mk_rPow_append, map_mul, map_pow, expQ_rW, one_pow, one_mul]

/-! ### Ren's instance -/

/-- Ren's three relators (of the fixed universal presentation `Pren`). -/
noncomputable def Rren : List (Word 2) := renRelsOfFP Pren

theorem Rren_odd : Odd Rren.length := by rw [Rren, renRelsOfFP_length]; decide

theorem Rren_size : NSC3of (GN Rren ξRen).length = 38 := by rw [NSC3of_GN, Rren, renRelsOfFP_length]

theorem tgt_pair (u v : Word 2) : MutEquiv (tgtN3 Rren ξRen u) (tgtN3 Rren ξRen v) ↔
    PresentedGroup.mk Pren.relSet (FreeGroup.mk u) = PresentedGroup.mk Pren.relSet (FreeGroup.mk v) := by
  rw [tgtN3_pair_iff Rren ξRen winHyp_renN hRenN_reduced Rren_odd u v, Rren, ← ren_wordProblem_iff_isTrivial,
    Ren.SmallPresentationStatements.FP.wordProblem, ← FreeGroup.mul_mk, mk_invA, map_mul, map_inv,
    inv_mul_eq_one]

/-- The word problem of `Pren` is many-one complete for c.e. sets. -/
theorem Pren_wp_complete (A : ℕ → Prop) (hA : REPred A) :
    ∃ g : ℕ → Word 2, Computable g ∧ ∀ n, A n ↔ Pren.wordProblem (g n) := by
  obtain ⟨k, rels, h⟩ := WordProblem.novikovBoone
  let Q : Ren.SmallPresentationStatements.FP k rels.length := ⟨rels.get⟩
  have he : Q.relSet = {g | ∃ w ∈ rels, FreeGroup.mk w = g} := by
    ext g
    change (∃ j, FreeGroup.mk (rels.get j) = g) ↔ ∃ w ∈ rels, FreeGroup.mk w = g
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, List.get_mem _ _, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hw
      exact ⟨j, rfl⟩
  obtain ⟨e, he'⟩ := Pren_universal _ _ Q
  obtain ⟨σ, hσ, hmap⟩ := Ren.SmallPresentationStatements.FP.wordProblem_reduction_of_injective e he'
  obtain ⟨f, hf, hiff⟩ := h A hA
  refine ⟨σ ∘ f, hσ.comp hf, fun i => ?_⟩
  rw [Function.comp_apply, hmap, hiff, Ren.SmallPresentationStatements.FP.wordProblem,
    PresentedGroup.mk_eq_one_iff, he]
  rfl

/-- Every frame class `[tgtN3 u]` is many-one complete. -/
theorem tgt_complete (u : Word 2) (A : ℕ → Prop) (hA : REPred A) :
    ManyOneReducible A (MutEquiv (tgtN3 Rren ξRen u)) := by
  obtain ⟨g, hg, hiff⟩ := Pren_wp_complete A hA
  refine ⟨fun n => tgtN3 Rren ξRen (u ++ g n), (primrec_tgtN3 Rren ξRen).to_comp.comp
    (Computable.list_append.comp (Computable.const u) hg), fun n => ?_⟩
  show A n ↔ MutEquiv (tgtN3 Rren ξRen u) (tgtN3 Rren ξRen (u ++ g n))
  rw [tgt_pair, hiff, Ren.SmallPresentationStatements.FP.wordProblem, ← FreeGroup.mul_mk, map_mul,
    left_eq_mul]

/-! ### The theorem at the generic size, then at 38 -/

/-- The properties of the theorem, at size `N`. -/
def GoodFamily (E : ℕ → ℕ → Prop) {N : ℕ} (f : ℕ → Mat N) : Prop :=
  Primrec f ∧ Function.Injective f ∧ PrimrecPred (· ∈ Set.range f) ∧
    (∃ dec : Mat N → ℕ, Primrec dec ∧ ∀ i, dec (f i) = i) ∧
    (∀ i, IsSkew (f i)) ∧
    (∀ i a b, Relation.ReflTransGen (fun x y => f i x y ≠ 0) a b) ∧
    (∀ i a b, Even (f i a b)) ∧
    (∀ i j, MutEquiv (f i) (f j) ↔ E i j) ∧
    ∀ i, REPred (MutEquiv (f i)) ∧ ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (MutEquiv (f i))

theorem good_cast {E : ℕ → ℕ → Prop} {N : ℕ} (hN : N = 38) {f : ℕ → Mat N} (h : GoodFamily E f) :
    ∃ g : ℕ → Mat 38, GoodFamily E g := by
  subst hN; exact ⟨f, h⟩

theorem good_frame (E : ℕ → ℕ → Prop) (hE : Equivalence E) (hre : REPred fun p : ℕ × ℕ => E p.1 p.2) :
    ∃ f : ℕ → Mat (NSC3of (GN Rren ξRen).length), GoodFamily E f := by
  obtain ⟨u, hu, huE⟩ := exists_words hre hE
  set Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => repF2.wmat (zW ξRen (u i)) with hZdef
  have hZ : ∀ i, (Z i).det = 1 := fun i => repF2.det_wmat _
  have hZp : Primrec fun i => (Z i : Fin 2 → Fin 2 → ℤ) := (primrec_wmat_zW ξRen).comp hu
  have hΦ : Function.Injective (frameW Rren ξRen) := fun _ _ h => frameW_inj Rren ξRen h
  have hΦp := primrec_frameW Rren ξRen
  set f := padF (frameW Rren ξRen) Z
  -- each `f i` is a padded word frame
  have hf : ∀ i, ∃ n, f i = frameWord Rren ξRen (rPow n ++ zW ξRen (u i)) := fun i => by
    obtain ⟨n, hn⟩ := padF_eq (Φ := frameW Rren ξRen) Z i
    exact ⟨n, hn.trans (frameW_rPow Rren ξRen n _)⟩
  have hft : ∀ i, MutEquiv (f i) (tgtN3 Rren ξRen (u i)) := fun i => by
    obtain ⟨n, hn⟩ := padF_eq (Φ := frameW Rren ξRen) Z i
    rw [show f i = _ from hn]
    exact (mutEquiv_pad Rren ξRen Rren_odd n _).symm
  have hcls : ∀ i B, MutEquiv (f i) B ↔ MutEquiv (tgtN3 Rren ξRen (u i)) B := fun i B =>
    ⟨fun h => (hft i).symm.trans h, fun h => (hft i).trans h⟩
  refine ⟨f, primrec_padF hΦp hZp, padF_injective hΦ hZ, primrecPred_range_padF hΦp hΦ hZ hZp,
    ⟨decF (frameW Rren ξRen) Z, primrec_decF hΦp hZp, decF_padF hΦ hZ⟩, fun i => ?_, fun i a b => ?_, fun i a b => ?_, fun i j => ?_, fun i => ⟨?_, fun A hA => ?_⟩⟩
  · obtain ⟨n, hn⟩ := padF_eq (Φ := frameW Rren ξRen) Z i
    rw [show f i = _ from hn]
    exact quiverOfSC3E_skew _ (frameHyp_vN Rren ξRen) (admE_EN Rren ξRen) _
  · obtain ⟨n, hn⟩ := hf i
    rw [hn]
    exact frameWord_conn Rren ξRen _ a b
  · obtain ⟨n, hn⟩ := padF_eq (Φ := frameW Rren ξRen) Z i
    rw [show f i = _ from hn]
    exact frameW_even Rren ξRen _ a b
  · rw [hcls, ← huE i j, ← tgt_pair]
    exact ⟨fun h => h.trans (hft j), fun h => h.trans (hft j).symm⟩
  · exact (rePred_mutEquiv (f i))
  · obtain ⟨g, hg, hiff⟩ := tgt_complete (u i) A hA
    exact ⟨g, hg, fun n => (hiff n).trans (hcls i _).symm⟩

/-- **Theorem (§3).** Every c.e. equivalence relation `E` on `ℕ` is the restriction of mutation
equivalence to a primitive recursive, injectively indexed family of skew, connected, all-even
`38 × 38` matrices with primitive recursive range and primitive recursive decoding (so `i ↦ f i` is a
computable isomorphism onto the range); every class `[f i]` is c.e. and many-one complete. -/
theorem ce_equivalence_family (E : ℕ → ℕ → Prop) (hE : Equivalence E)
    (hre : REPred fun p : ℕ × ℕ => E p.1 p.2) :
    ∃ f : ℕ → Mat 38, Primrec f ∧ Function.Injective f ∧ PrimrecPred (· ∈ Set.range f) ∧
      (∃ dec : Mat 38 → ℕ, Primrec dec ∧ ∀ i, dec (f i) = i) ∧
      (∀ i, IsSkew (f i)) ∧
      (∀ i a b, Relation.ReflTransGen (fun x y => f i x y ≠ 0) a b) ∧
      (∀ i a b, Even (f i a b)) ∧
      (∀ i j, MutEquiv (f i) (f j) ↔ E i j) ∧
      ∀ i, REPred (MutEquiv (f i)) ∧ ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (MutEquiv (f i)) := by
  obtain ⟨f, hf⟩ := good_frame E hE hre
  exact good_cast Rren_size hf

end CEFam
