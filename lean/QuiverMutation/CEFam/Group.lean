import QuiverMutation.Ren.Main
import QuiverMutation.Ren.Computability
import QuiverMutation.Ren.UniversalGroup.Higman.Theorem
import QuiverMutation.Ren.UniversalGroup.Computability.Enumerable

/-!
# A c.e. equivalence relation as equality of conjugates in a universal group

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3 (proof of the theorem, group part).

For a c.e. equivalence relation `E` on `ℕ` form the recursively presented group
`L = ⟨a, b, t | b_i t b_i⁻¹ = b_j t b_j⁻¹ (i E j)⟩`, `b_i = aⁱ b a⁻ⁱ`.

* `cElt_eq_iff`: the conjugates `c_i = b_i t b_i⁻¹` are equal in `L` **iff** `i E j`.
  The separating model is a permutation group: `Ω = ℤ ⊕ (ℤ × Set ℕ)`, `a` the shift,
  `b` the involution swapping `inl (-i)` with `inr (-i, [i])`, all acting on `Ω × Bool`, and `t` the
  transposition of the two points over `inl 0`. Then `b_i t b_i⁻¹` is the transposition over `inr (0, [i])`.
* `exists_words`: Higman's embedding theorem (Ren port) and universality of the fixed two-generator,
  three-relator universal group `Pren` give a primitive recursive `u : ℕ → Word 2` with
  `u i = u j` in `Pren.Group` iff `i E j`.
-/

namespace CEFam

open Ren Ren.SmallPresentationStatements
open Ren.UniversalGroup (RecursivePresentation)

/-! ### Words in `a = 0`, `b = 1`, `t = 2` -/

/-- `aⁱ`. -/
def aPow (i : ℕ) : Word 3 := List.replicate i ((0 : Fin 3), true)

/-- `b_i = aⁱ b a⁻ⁱ`. -/
def bW (i : ℕ) : Word 3 := aPow i ++ Word.gen 1 ++ Word.inverse (aPow i)

/-- `c_i = b_i t b_i⁻¹`. -/
def cW (i : ℕ) : Word 3 := bW i ++ Word.gen 2 ++ Word.inverse (bW i)

/-- The defining relator `c_i c_j⁻¹`. -/
def relW (p : ℕ × ℕ) : Word 3 := cW p.1 ++ Word.inverse (cW p.2)

theorem primrec_aPow : Primrec aPow := by
  have h : Primrec (Nat.rec ([] : Word 3) fun _ (acc : Word 3) => ((0 : Fin 3), true) :: acc) :=
    Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const (((0 : Fin 3), true) : Fin 3 × Bool)) Primrec.snd)
  refine h.of_eq fun i => ?_
  induction i with
  | zero => rfl
  | succ i ih => simp only [aPow, List.replicate_succ] at ih ⊢; rw [← ih]

theorem primrec_bW : Primrec bW :=
  Primrec.list_append.comp (Primrec.list_append.comp primrec_aPow (Primrec.const _))
    (Word.inverse_primrec.comp primrec_aPow)

theorem primrec_cW : Primrec cW :=
  Primrec.list_append.comp (Primrec.list_append.comp primrec_bW (Primrec.const _))
    (Word.inverse_primrec.comp primrec_bW)

theorem primrec_relW : Primrec relW :=
  Primrec.list_append.comp (primrec_cW.comp Primrec.fst)
    (Word.inverse_primrec.comp (primrec_cW.comp Primrec.snd))

section Eval

variable {G : Type*} [Group G] (f : Fin 3 → G)

theorem eval_aPow (i : ℕ) : Word.eval f (aPow i) = f 0 ^ i := by
  induction i with
  | zero => simp [aPow]
  | succ i ih =>
    rw [aPow, List.replicate_succ, Word.eval_cons, ← aPow, ih, pow_succ']
    simp

theorem eval_bW (i : ℕ) : Word.eval f (bW i) = f 0 ^ i * f 1 * (f 0 ^ i)⁻¹ := by
  simp [bW, eval_aPow, mul_assoc]

theorem eval_cW (i : ℕ) :
    Word.eval f (cW i) = Word.eval f (bW i) * f 2 * (Word.eval f (bW i))⁻¹ := by
  simp [cW, mul_assoc]

theorem eval_relW (p : ℕ × ℕ) : Word.eval f (relW p) = Word.eval f (cW p.1) * (Word.eval f (cW p.2))⁻¹ := by
  simp [relW]

end Eval

/-! ### The recursively presented group `L` -/

variable (E : ℕ → ℕ → Prop)

/-- The relator set `{c_i c_j⁻¹ : i E j}`. -/
def Lrels : Set (Word 3) := {w | ∃ p : ℕ × ℕ, E p.1 p.2 ∧ relW p = w}

theorem Lrels_re (hre : REPred fun p : ℕ × ℕ => E p.1 p.2) : REPred fun w => w ∈ Lrels E := by
  have h1 : REPred fun z : Word 3 × (ℕ × ℕ) => E z.2.1 z.2.2 :=
    UniversalGroup.RecursiveEnumerable.comp hre Computable.snd
  have h2 : REPred fun z : Word 3 × (ℕ × ℕ) => relW z.2 = z.1 :=
    ComputablePred.to_re (PrimrecPred.computablePred
      (Primrec.eq.comp (primrec_relW.comp Primrec.snd) Primrec.fst))
  exact (UniversalGroup.RecursiveEnumerable.exists_re (UniversalGroup.RecursiveEnumerable.and h1 h2)).of_eq fun w => Iff.rfl

/-- `L` as a recursive presentation on three generators. -/
def Lpres (hre : REPred fun p : ℕ × ℕ => E p.1 p.2) : RecursivePresentation (Fin 3) where
  relators := Lrels E
  enumerable := Lrels_re E hre

/-! ### The separating permutation model -/

section Model

open Classical

/-- The model set. -/
abbrev Om := ℤ ⊕ (ℤ × Set ℕ)

/-- The class of `i`. -/
def cls (i : ℕ) : Set ℕ := {k | E i k}

/-- Swap `inl (-i)` with `inr (-i, [i])` for `i ∈ ℕ`. -/
noncomputable def bFun : Om → Om
  | Sum.inl n => if n ≤ 0 then Sum.inr (n, cls E (-n).toNat) else Sum.inl n
  | Sum.inr p => if p.1 ≤ 0 ∧ p.2 = cls E (-p.1).toNat then Sum.inl p.1 else Sum.inr p

theorem bFun_invol : Function.Involutive (bFun E) := by
  intro x
  rcases x with n | ⟨n, c⟩
  · by_cases h : n ≤ 0
    · simp [bFun, h]
    · simp [bFun, h]
  · by_cases h : n ≤ 0 ∧ c = cls E (-n).toNat
    · obtain ⟨h1, rfl⟩ := h
      simp [bFun, h1]
    · simp only [bFun, h, if_false]

/-- The shift of the integer coordinate. -/
def shiftBy (z : ℤ) : Om → Om := Sum.map (· + z) (Prod.map (· + z) id)

/-- `a` on `Ω × Bool`. -/
def alphaP : Equiv.Perm (Om × Bool) :=
  Equiv.prodCongr (Equiv.sumCongr (Equiv.addRight 1)
    (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))) (Equiv.refl _)

/-- `b` on `Ω × Bool`. -/
noncomputable def betaP : Equiv.Perm (Om × Bool) :=
  Equiv.prodCongr ((bFun_invol E).toPerm _) (Equiv.refl _)

/-- `t`: the transposition over `inl 0`. -/
noncomputable def tauP : Equiv.Perm (Om × Bool) := Equiv.swap (Sum.inl 0, false) (Sum.inl 0, true)

/-- The generator images. -/
noncomputable def gens : Fin 3 → Equiv.Perm (Om × Bool) := ![alphaP, betaP E, tauP]

theorem alphaP_pow_apply (i : ℕ) (x : Om) (b : Bool) : (alphaP ^ i) (x, b) = (shiftBy i x, b) := by
  induction i generalizing x with
  | zero =>
    rcases x with n | ⟨n, c⟩ <;> simp [shiftBy]
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    rcases x with n | ⟨n, c⟩
    · have : alphaP (Sum.inl n, b) = (Sum.inl (n + 1), b) := rfl
      rw [this, ih]; simp [shiftBy]; ring
    · have : alphaP (Sum.inr (n, c), b) = (Sum.inr (n + 1, c), b) := rfl
      rw [this, ih]; simp [shiftBy]; ring

theorem alphaP_pow_inv_apply (i : ℕ) (x : Om) (b : Bool) :
    (alphaP ^ i)⁻¹ (x, b) = (shiftBy (-i) x, b) := by
  rw [Equiv.Perm.inv_eq_iff_eq, alphaP_pow_apply]
  rcases x with n | ⟨n, c⟩ <;> simp [shiftBy]

/-- `b_i` maps the base point over `inl 0` to the point over `inr (0, [i])`. -/
theorem gI_apply (i : ℕ) (b : Bool) :
    (alphaP ^ i * betaP E * (alphaP ^ i)⁻¹) (Sum.inl 0, b) = (Sum.inr (0, cls E i), b) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, alphaP_pow_inv_apply]
  have h1 : betaP E (shiftBy (-(i : ℤ)) (Sum.inl 0), b) = (Sum.inr (-(i : ℤ), cls E i), b) := by
    have hle : (0 : ℤ) + -(i : ℤ) ≤ 0 := by omega
    simp [betaP, shiftBy, bFun]
  rw [h1, alphaP_pow_apply]
  simp [shiftBy]

theorem eval_cW_model (i : ℕ) :
    Word.eval (gens E) (cW i) = Equiv.swap (Sum.inr (0, cls E i), false) (Sum.inr (0, cls E i), true) := by
  rw [eval_cW, eval_bW]
  simp only [gens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [tauP, ← gI_apply E i false, ← gI_apply E i true, Equiv.swap_apply_apply]

theorem swap_pair_inj {x y : Om} (h : Equiv.swap (x, false) (x, true) = Equiv.swap (y, false) (y, true)) :
    x = y := by
  by_contra hxy
  have h1 := congrArg (fun σ => σ (x, false)) h
  simp only [Equiv.swap_apply_left] at h1
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [hxy]) (by simp [hxy])] at h1
  simp at h1

end Model

variable {E}

theorem cls_eq_iff (hE : Equivalence E) (i j : ℕ) : cls E i = cls E j ↔ E i j := by
  constructor
  · intro h
    have : j ∈ cls E j := hE.refl j
    rw [← h] at this
    exact this
  · intro h
    ext k
    exact ⟨fun hk => hE.trans (hE.symm h) hk, fun hk => hE.trans h hk⟩

variable (hre : REPred fun p : ℕ × ℕ => E p.1 p.2)

/-- The model satisfies the relations of `L`. -/
noncomputable def toModel (hE : Equivalence E) : (Lpres E hre).Group →* Equiv.Perm (Om × Bool) :=
  PresentedGroup.toGroup (f := gens E) (by
    rintro _ ⟨w, ⟨p, hp, rfl⟩, rfl⟩
    change Word.eval (gens E) (relW p) = 1
    rw [eval_relW, eval_cW_model, eval_cW_model, (cls_eq_iff hE _ _).2 hp, mul_inv_cancel])

theorem toModel_mk (hE : Equivalence E) (w : Word 3) :
    toModel hre hE (PresentedGroup.mk _ (FreeGroup.mk w)) = Word.eval (gens E) w := by
  have : (toModel hre hE).comp (PresentedGroup.mk (Lpres E hre).relSet) = FreeGroup.lift (gens E) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show toModel hre hE (PresentedGroup.of i) = _
    rw [toModel, PresentedGroup.toGroup.of, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun this (FreeGroup.mk w)

/-- The conjugate `c_i` in `L`. -/
def cElt (i : ℕ) : (Lpres E hre).Group := PresentedGroup.mk _ (FreeGroup.mk (cW i))

/-- **Separation**: `c_i = c_j` in `L` iff `i E j`. -/
theorem cElt_eq_iff (hE : Equivalence E) (i j : ℕ) : cElt hre i = cElt hre j ↔ E i j := by
  constructor
  · intro h
    have h2 := congrArg (toModel hre hE) h
    rw [cElt, cElt, toModel_mk, toModel_mk, eval_cW_model, eval_cW_model] at h2
    have h3 := swap_pair_inj h2
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h3
    exact (cls_eq_iff hE i j).1 h3
  · intro h
    have hr : FreeGroup.mk (relW (i, j)) ∈ (Lpres E hre).relSet := ⟨_, ⟨(i, j), h, rfl⟩, rfl⟩
    have h1 := PresentedGroup.one_of_mem hr
    rw [relW, ← FreeGroup.mul_mk] at h1
    rw [cElt, cElt, ← mul_inv_eq_one]
    convert h1 using 1
    rw [map_mul]
    congr 1
    have : FreeGroup.mk (Word.inverse (cW j)) = (FreeGroup.mk (cW j))⁻¹ := by
      have := Word.eval_inverse FreeGroup.of (cW j)
      simpa [Word.eval, FreeGroup.lift_of_eq_id] using this
    rw [this, map_inv]

/-! ### Into the fixed universal group -/

/-- Ren's universal two-generator, three-relator presentation (as in `universal_pairs38`). -/
noncomputable def Pren : FP 2 3 := Classical.choose exists_two_three_universal_with_abelianization_Z

theorem Pren_universal : IsUniversal Pren.Group :=
  (Classical.choose_spec exists_two_three_universal_with_abelianization_Z).1

/-- **Higman + universality**: `L` embeds in `Pren.Group`. -/
theorem exists_embedding_L : ∃ ι : (Lpres E hre).Group →* Pren.Group, Function.Injective ι := by
  obtain ⟨a, b, P, ⟨e⟩⟩ := UniversalGroup.higman_embedding (Lpres E hre)
  obtain ⟨g, hg⟩ := Pren_universal a b ⟨P.relator⟩
  exact ⟨g.comp e.hom, hg.comp e.injective⟩

theorem eval_of_L (w : Word 3) :
    Word.eval (PresentedGroup.of (rels := (Lpres E hre).relSet)) w =
      PresentedGroup.mk (Lpres E hre).relSet (FreeGroup.mk w) := by
  have h : FreeGroup.lift (PresentedGroup.of (rels := (Lpres E hre).relSet)) =
      PresentedGroup.mk (Lpres E hre).relSet := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h _

include hre in
/-- **Group part of §3**: a primitive recursive list of words whose equality in the universal group
`Pren.Group` is exactly `E`. -/
theorem exists_words (hE : Equivalence E) :
    ∃ u : ℕ → Word 2, Primrec u ∧ ∀ i j,
      PresentedGroup.mk Pren.relSet (FreeGroup.mk (u i)) =
        PresentedGroup.mk Pren.relSet (FreeGroup.mk (u j)) ↔ E i j := by
  obtain ⟨ι, hι⟩ := exists_embedding_L hre
  choose wd hwd using fun x : Fin 3 => Pren.exists_word (ι (PresentedGroup.of x))
  refine ⟨fun i => Word.subst wd (cW i), (Word.subst_primrec wd).comp primrec_cW, fun i j => ?_⟩
  have key : ∀ i, PresentedGroup.mk Pren.relSet (FreeGroup.mk (Word.subst wd (cW i))) =
      ι (cElt hre i) := by
    intro i
    rw [← FP.eval_of, Word.eval_subst, cElt, ← eval_of_L, Word.map_eval]
    simp only [hwd]
  rw [key, key, hι.eq_iff, cElt_eq_iff hre hE]

end CEFam
