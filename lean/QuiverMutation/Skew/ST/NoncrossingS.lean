import QuiverMutation.Skew.ST.MutationS
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Noncrossing families for species (port of `ST/Noncrossing.lean`)

Species changes: Gram matrices are upper triangular with diagonal `d([E a]) = dim End(E a)` (`GramTri`,
`reflProdS_eq_coxeter_of_gram`); the simple representations are exceptional with `End(S_i) = F_i`
(`isExcS_simpleRepS`); the skew form is `Om d B0 = D B0` (`bil_om_cls`); the class matrix has nonzero
determinant (`det_colMat_ne_zero`). The original header follows.


[ST, §1.1, §8 "only if"], [ST, L 6.1]; BLUEPRINT §2.4(D), §2.5(c), Appendix A; descent.md §2.

* **Sorting.** `exists_perm_lt_iff_of_injective` (sort by an injective key, via Mathlib's
  `Tuple.sort`), `exists_perm_of_acyclic` (topological sort of an acyclic relation on `Fin m`),
  `acyclic_of_lt`, `isExcSeq_comp_perm` (a reordering that respects every nonzero `Hom`/`Ext¹`
  between the terms is again exceptional), its converse `IsExcSeqS.symm_lt_of_ne_zero`, and the
  combination `exists_isExcSeq_of_acyclic` (for [ST, L 4.18], step 1).
* **Shifts and signs.** `SRepS.cls_shift`, `IsExcSeqS.shift`; `SRepS.cls_nonneg_or_nonpos`
  (classes of shifted modules are sign-coherent), `SRepS.cls_ne_zero` (nonzero for exceptional
  objects).
* **The skew form.** `skew_eq_companion` (copy), `bil_skew_eq` (`ω(x, y) = χ(y, x) - χ(x, y)`),
  `bil_skew_cls` (`ω` on classes in terms of `Hom`/`Ext¹`).
* **Noncrossing families.** The unwound conditions (NC1)/(NC2)
  `IsNoncrossingS.homDim_eq_zero_of_s_eq` and (NC3) `IsNoncrossingS.homDim_eq_zero_of_neg_pos`, the
  constructor `isNoncrossing_of` / `isNoncrossing_iff`, `IsNoncrossingS.comp_perm`, the sign
  dictionary `IsNoncrossingS.nonneg_cls_iff` / `nonpos_cls_iff` / `sameSign_iff` / `sign_cls`.
* **Positives first** ([ST, L 6.1]): `IsNoncrossingS.exists_posFirst`, and the stable version
  `IsNoncrossingS.exists_posFirst_of` (keeps a given exceptional order within each sign).
* **Main theorems.** `baseNC`, `isNoncrossing_baseNC`, `IsExcSeqS.gram_unitri` (any complete
  exceptional sequence; `IsExcSeqS.gram_dimv_unitri` for dimension vectors),
  `IsExcSeqS.reflProd_eq_coxeter`, `IsNoncrossingS.gram_unitri`, `IsNoncrossingS.conditions`
  (conditions (1)–(3) of [ST, Thm 1.4]; pieces `bil_cartan_nonpos`, `exists_coxeter`).
* **Linear independence** (descent.md §2 (LI), §5): `IsNoncrossingS.det_colMat`
  (`det = ±1`), `IsNoncrossingS.linearIndependent`, `IsNoncrossingS.smul_add_smul_eq_zero`, and the
  consequences `smul_eq_smul` (non-parallel), `cls_ne`, `cls_ne_neg`, `cls_injective`,
  `add_smul_ne_self`, `add_smul_ne_neg`, `add_smul_ne_zero`, `dimv_ne`.

Conventions as in `ST/Rep.lean`: `SRepS.ext A B r = dim Ext^r(A, B)` (exponent `r - A.s + B.s`);
a noncrossing family has shifts in `{0, -1}` ("positive" / "negative" terms).
-/

namespace QuiverMutation.Skew

open Module Matrix
open QuiverMutation.ST (colMat colMat_mulVec_simple transpose_colMat_mul_mul_apply bil_mulVec_mulVec
  eq_zero_of_det_mul)

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n} {d : Fin n → ℤ} {B0 : Mat n}

/-! ### Linear extensions and reorderings -/

section LinExt

/-- **Sorting by an injective key**: some permutation `σ` makes `f ∘ σ` strictly increasing. -/
theorem exists_perm_lt_iff_of_injective {m : ℕ} {α : Type*} [LinearOrder α] (f : Fin m → α)
    (hf : Function.Injective f) : ∃ σ : Equiv.Perm (Fin m), ∀ a b, f (σ a) < f (σ b) ↔ a < b :=
  ⟨Tuple.sort f, fun _ _ =>
    ((Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)).lt_iff_lt⟩

/-- **Topological sort**: an acyclic relation on `Fin m` has a linear extension, given as a
permutation `σ` (position `a` holds index `σ a`) with `R (σ a) (σ b) → a < b`. -/
theorem exists_perm_of_acyclic {m : ℕ} (R : Fin m → Fin m → Prop)
    (hR : ∀ a, ¬ Relation.TransGen R a a) :
    ∃ σ : Equiv.Perm (Fin m), ∀ a b, R (σ a) (σ b) → a < b := by
  classical
  let p : Fin m → ℕ := fun a => (Finset.univ.filter fun b => Relation.TransGen R b a).card
  let f : Fin m → ℕ := fun a => p a * m + a
  have hp : ∀ a b, Relation.TransGen R a b → p a < p b := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [hab], by simp [hR a]⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.trans hab
  have hlt : ∀ a b : Fin m, p a < p b → f a < f b := by
    intro a b h
    have h1 : (p a + 1) * m ≤ p b * m := Nat.mul_le_mul_right _ h
    have h2 := a.isLt
    simp only [f]
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hf : Function.Injective f := by
    intro a b h
    rcases lt_trichotomy (p a) (p b) with h' | h' | h'
    · exact absurd h (hlt a b h').ne
    · simp only [f, h'] at h
      exact Fin.ext (by omega)
    · exact absurd h (hlt b a h').ne'
  obtain ⟨σ, hσ⟩ := exists_perm_lt_iff_of_injective f hf
  exact ⟨σ, fun a b h => (hσ a b).1 (hlt _ _ (hp _ _ (.single h)))⟩

/-- A relation with a strictly increasing potential is acyclic. -/
lemma acyclic_of_lt {m : ℕ} {R : Fin m → Fin m → Prop} (f : Fin m → ℕ)
    (hf : ∀ a b, R a b → f a < f b) : ∀ a, ¬ Relation.TransGen R a a := by
  have : ∀ a b, Relation.TransGen R a b → f a < f b := by
    intro a b h
    induction h with
    | single h => exact hf _ _ h
    | tail _ h ih => exact ih.trans (hf _ _ h)
  exact fun a h => lt_irrefl _ (this a a h)

/-- **Reordering an exceptional family**: if the terms are exceptional and the order `σ` puts `a`
before `b` whenever `Hom(E a, E b) ≠ 0` or `Ext¹(E a, E b) ≠ 0`, then `E ∘ σ` is exceptional. -/
theorem isExcSeq_comp_perm {m : ℕ} {E : Fin m → SRepS S} (hE : ∀ a, IsExcS (E a).X)
    (σ : Equiv.Perm (Fin m))
    (h : ∀ a b, a ≠ b → (homDimS (E a).X (E b).X ≠ 0 ∨ extDimS (E a).X (E b).X ≠ 0) →
      σ.symm a < σ.symm b) :
    IsExcSeqS (E ∘ σ) := by
  refine ⟨fun a => hE (σ a), fun p q hpq => ?_⟩
  by_contra hc
  rw [not_and_or] at hc
  have hne : σ q ≠ σ p := fun he => (ne_of_gt hpq) (σ.injective he)
  have := h (σ q) (σ p) hne hc
  simp only [Equiv.symm_apply_apply] at this
  exact absurd hpq (not_lt.2 this.le)

/-- Converse of `isExcSeq_comp_perm`: an exceptional order puts `a` before `b` whenever there is a
nonzero `Hom` or `Ext¹` from `E a` to `E b`. -/
theorem IsExcSeqS.symm_lt_of_ne_zero {m : ℕ} {E : Fin m → SRepS S} {τ : Equiv.Perm (Fin m)}
    (hE : IsExcSeqS (E ∘ τ)) {a b : Fin m} (hab : a ≠ b)
    (h : homDimS (E a).X (E b).X ≠ 0 ∨ extDimS (E a).X (E b).X ≠ 0) : τ.symm a < τ.symm b := by
  rcases lt_trichotomy (τ.symm a) (τ.symm b) with h' | h' | h'
  · exact h'
  · exact absurd (τ.symm.injective h') hab
  · have := hE.2 _ _ h'
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rcases h with h | h
    · exact absurd this.1 h
    · exact absurd this.2 h

/-- **Topological sort preserving exceptionality** (for [ST, L 4.18], step 1): if `R` is acyclic
and contains every nonzero `Hom`/`Ext¹` arrow between the (exceptional) terms, some linear extension
`σ` of `R` is an exceptional order. -/
theorem exists_isExcSeq_of_acyclic {m : ℕ} {E : Fin m → SRepS S} (hE : ∀ a, IsExcS (E a).X)
    (R : Fin m → Fin m → Prop) (hR : ∀ a, ¬ Relation.TransGen R a a)
    (hext : ∀ a b, a ≠ b → (homDimS (E a).X (E b).X ≠ 0 ∨ extDimS (E a).X (E b).X ≠ 0) → R a b) :
    ∃ σ : Equiv.Perm (Fin m), IsExcSeqS (E ∘ σ) ∧ ∀ a b, R (σ a) (σ b) → a < b := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_acyclic R hR
  refine ⟨σ, isExcSeq_comp_perm hE σ fun a b hab h => hσ _ _ ?_, hσ⟩
  simpa using hext a b hab h

end LinExt

/-! ### Shifts and signs of classes -/

section Signs

lemma neg_one_pow_natAbs_add (s t : ℤ) :
    (-1 : ℤ) ^ (s + t).natAbs = (-1 : ℤ) ^ s.natAbs * (-1 : ℤ) ^ t.natAbs := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, neg_one_pow_natAbs_add_one, neg_one_pow_natAbs_add_one, ih]; ring
  | pred i ih =>
    rw [show s + (-(i : ℤ) - 1) = (s + -(i : ℤ)) - 1 by ring, neg_one_pow_natAbs_sub_one,
      neg_one_pow_natAbs_sub_one, ih]; ring

/-- `[A[t]] = (-1)^t [A]`. -/
lemma SRepS.cls_shift (A : SRepS S) (t : ℤ) : (A.shift t).cls = (-1 : ℤ) ^ t.natAbs • A.cls := by
  simp only [SRepS.cls, SRepS.shift_s, SRepS.shift_X, neg_one_pow_natAbs_add, smul_smul, mul_comm]

lemma SRepS.cls_shift_neg_one (A : SRepS S) : (A.shift (-1)).cls = -A.cls := by
  simp [SRepS.cls_shift]

/-- `IsExcSeqS` is invariant under arbitrary termwise shifts. -/
lemma IsExcSeqS.shift {m : ℕ} {E : Fin m → SRepS S} (hE : IsExcSeqS E) (t : Fin m → ℤ) :
    IsExcSeqS fun a => (E a).shift (t a) :=
  hE.of_X_eq fun _ => rfl

lemma RepS.dimv_nonneg (X : RepS S) : Nonneg X.dimv := fun i => by
  simp only [RepS.dimv]; exact Int.natCast_nonneg _

lemma SRepS.dimv_eq_smul_cls (A : SRepS S) : A.X.dimv = (-1 : ℤ) ^ A.s.natAbs • A.cls := by
  rw [SRepS.cls, smul_smul, neg_one_pow_natAbs_mul_self, one_smul]

lemma SRepS.cls_of_s_eq_zero {A : SRepS S} (h : A.s = 0) : A.cls = A.X.dimv := by
  simp [SRepS.cls, h]

lemma SRepS.cls_of_s_eq_neg_one {A : SRepS S} (h : A.s = -1) : A.cls = -A.X.dimv := by
  simp [SRepS.cls, h]

/-- Classes of shifted modules are sign-coherent. -/
lemma SRepS.cls_nonneg_or_nonpos (A : SRepS S) : Nonneg A.cls ∨ Nonpos A.cls := by
  rcases neg_one_pow_eq_or ℤ A.s.natAbs with h | h
  · left; intro i; simp only [SRepS.cls, h, one_smul]; exact A.X.dimv_nonneg i
  · right; intro i
    simp only [SRepS.cls, h, neg_smul, one_smul, Pi.neg_apply]
    exact neg_nonpos.2 (A.X.dimv_nonneg i)

lemma SRepS.nonneg_cls_of_s_eq_zero {A : SRepS S} (h : A.s = 0) : Nonneg A.cls := by
  rw [SRepS.cls_of_s_eq_zero h]; exact A.X.dimv_nonneg

lemma SRepS.nonpos_cls_of_s_eq_neg_one {A : SRepS S} (h : A.s = -1) : Nonpos A.cls := by
  rw [SRepS.cls_of_s_eq_neg_one h]; intro i; exact neg_nonpos.2 (A.X.dimv_nonneg i)

/-- Classes of exceptional objects are nonzero. -/
lemma SRepS.cls_ne_zero {A : SRepS S} (h : IsExcS A.X) : A.cls ≠ 0 := by
  intro h0
  apply h.dimv_ne_zero
  rw [SRepS.dimv_eq_smul_cls, h0, smul_zero]

lemma eq_zero_of_nonneg_of_nonpos {v : Vec n} (h1 : Nonneg v) (h2 : Nonpos v) : v = 0 :=
  funext fun i => le_antisymm (h2 i) (h1 i)

end Signs

/-! ### The skew form `ω(x, y) = xᵀ (D B0) y` on classes -/

section Omega

/-- `ω(x, y) = χ(y, x) - χ(x, y)` with `ω = Om d B0 = D B0`. -/
lemma bil_om_eq (h : SignCohSym.IsSymz d B0) (x y : Vec n) :
    bil (SignCohSym.Om d B0) x y = bil (companionS d B0) y x - bil (companionS d B0) x y := by
  rw [← transpose_sub_companionS h]
  simp only [bil, sub_mulVec, dotProduct_sub]
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- `ω([A], [B]) = (-1)^{a+b} (χ(Y, X) - χ(X, Y))` for `A = X[a]`, `B = Y[b]`. -/
lemma bil_om_cls (hR : RealS S d B0) (A B : SRepS S) :
    bil (SignCohSym.Om d B0) A.cls B.cls = (-1 : ℤ) ^ A.s.natAbs * (-1 : ℤ) ^ B.s.natAbs *
      (((homDimS B.X A.X : ℤ) - extDimS B.X A.X) - ((homDimS A.X B.X : ℤ) - extDimS A.X B.X)) := by
  rw [bil_om_eq hR.1, bil_companionS_cls hR, bil_companionS_cls hR]
  ring

end Omega

/-! ### Noncrossing families: unwinding the definition -/

section NoncrossingAPI

variable {V : Fin n → SRepS S}

/-- Constructor for `IsNoncrossingS` from the unwound conditions (NC1)–(NC3) of descent.md §2. -/
theorem isNoncrossing_of (hs : ∀ a, (V a).s = 0 ∨ (V a).s = -1)
    (hE : ∃ τ : Equiv.Perm (Fin n), IsExcSeqS (V ∘ τ))
    (h12 : ∀ a b, a ≠ b → (V a).s = (V b).s → homDimS (V a).X (V b).X = 0)
    (h3 : ∀ a b, (V a).s = -1 → (V b).s = 0 →
      homDimS (V a).X (V b).X = 0 ∧ extDimS (V a).X (V b).X = 0) :
    IsNoncrossingS V := by
  refine ⟨hs, hE, fun a b hab => ?_⟩
  rcases hs a with ha | ha <;> rcases hs b with hb | hb
  · have := h12 a b hab (by rw [ha, hb])
    exact ⟨by rw [SRepS.ext_eq_homDim (by omega)]; exact this,
      SRepS.ext_of_ne _ _ _ (by omega) (by omega)⟩
  · exact ⟨SRepS.ext_of_ne _ _ _ (by omega) (by omega), SRepS.ext_of_ne _ _ _ (by omega) (by omega)⟩
  · have := h3 a b ha hb
    exact ⟨by rw [SRepS.ext_eq_extDim1 (by omega)]; exact this.2,
      by rw [SRepS.ext_eq_homDim (by omega)]; exact this.1⟩
  · have := h12 a b hab (by rw [ha, hb])
    exact ⟨by rw [SRepS.ext_eq_homDim (by omega)]; exact this,
      SRepS.ext_of_ne _ _ _ (by omega) (by omega)⟩

namespace IsNoncrossingS

variable (hV : IsNoncrossingS V)
include hV

lemma s_eq (a : Fin n) : (V a).s = 0 ∨ (V a).s = -1 := hV.1 a

/-- (EX) every term is exceptional. -/
lemma isExc (a : Fin n) : IsExcS (V a).X := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  simpa using hτ.1 (τ.symm a)

/-- (NC1)/(NC2): no `Hom` between distinct terms of the same sign. -/
lemma homDimS_eq_zero_of_s_eq {a b : Fin n} (hab : a ≠ b) (hs : (V a).s = (V b).s) :
    homDimS (V a).X (V b).X = 0 := by
  have := (hV.2.2 a b hab).1
  rwa [SRepS.ext_eq_homDim (by omega)] at this

/-- (NC3): no `Hom` and no `Ext¹` from a negative term `N[-1]` to a positive term `X`. -/
lemma homDimS_eq_zero_of_neg_pos {a b : Fin n} (ha : (V a).s = -1) (hb : (V b).s = 0) :
    homDimS (V a).X (V b).X = 0 ∧ extDimS (V a).X (V b).X = 0 := by
  have hab : a ≠ b := by rintro rfl; omega
  have h := hV.2.2 a b hab
  refine ⟨?_, ?_⟩
  · have := h.2; rwa [SRepS.ext_eq_homDim (by omega)] at this
  · have := h.1; rwa [SRepS.ext_eq_extDim1 (by omega)] at this

/-- (NC3) in shifted form: `Ext^•(N[-1], X) = 0`. -/
lemma forall_ext_eq_zero_of_neg_pos {a b : Fin n} (ha : (V a).s = -1) (hb : (V b).s = 0) :
    ∀ r, (V a).ext (V b) r = 0 :=
  (SRepS.forall_ext_eq_zero_iff _ _).2 (hV.homDimS_eq_zero_of_neg_pos ha hb)

/-- [ST, L 4.1] for a positive term `X` and a negative term `N[-1]`: `Hom(X, N) = 0` or
`Ext¹(X, N) = 0` (descent.md Lemma 0). -/
lemma hom_eq_zero_or_ext_eq_zero_of_pos_neg {a b : Fin n} (ha : (V a).s = 0) (hb : (V b).s = -1) :
    homDimS (V a).X (V b).X = 0 ∨ extDimS (V a).X (V b).X = 0 :=
  hom_eq_zero_or_ext_eq_zero (hV.isExc a) (hV.isExc b) (hV.homDimS_eq_zero_of_neg_pos hb ha)

/-- Reindexing a noncrossing family. -/
lemma comp_perm (σ : Equiv.Perm (Fin n)) : IsNoncrossingS (V ∘ σ) := by
  obtain ⟨hs, ⟨τ, hτ⟩, hnc⟩ := hV
  refine ⟨fun a => hs (σ a), ⟨σ.symm * τ, ?_⟩, fun a b hab => hnc (σ a) (σ b) (σ.injective.ne hab)⟩
  have : (V ∘ σ) ∘ ⇑(σ.symm * τ) = V ∘ τ := by
    funext a; simp
  rwa [this]

lemma cls_ne_zero (a : Fin n) : (V a).cls ≠ 0 := SRepS.cls_ne_zero (hV.isExc a)

lemma nonneg_cls_iff (a : Fin n) : Nonneg (V a).cls ↔ (V a).s = 0 := by
  refine ⟨fun h => ?_, SRepS.nonneg_cls_of_s_eq_zero⟩
  rcases hV.1 a with ha | ha
  · exact ha
  · exact absurd (eq_zero_of_nonneg_of_nonpos h (SRepS.nonpos_cls_of_s_eq_neg_one ha))
      (hV.cls_ne_zero a)

lemma nonpos_cls_iff (a : Fin n) : Nonpos (V a).cls ↔ (V a).s = -1 := by
  refine ⟨fun h => ?_, SRepS.nonpos_cls_of_s_eq_neg_one⟩
  rcases hV.1 a with ha | ha
  · exact absurd (eq_zero_of_nonneg_of_nonpos (SRepS.nonneg_cls_of_s_eq_zero ha) h)
      (hV.cls_ne_zero a)
  · exact ha

/-- The sign `ε` of `cmut` (BLUEPRINT §5 M6): `ε = (-1)^{|s|}`. -/
lemma sign_cls (a : Fin n) :
    (if Nonneg (V a).cls then (1 : ℤ) else -1) = (-1 : ℤ) ^ (V a).s.natAbs := by
  rcases hV.1 a with ha | ha
  · rw [if_pos ((hV.nonneg_cls_iff a).2 ha), ha]; rfl
  · rw [if_neg (fun h => by have := (hV.nonneg_cls_iff a).1 h; omega), ha]; rfl

/-- Two classes have the same sign iff the terms have the same shift. -/
lemma sameSign_iff (a b : Fin n) : SameSign (V a).cls (V b).cls ↔ (V a).s = (V b).s := by
  unfold SameSign
  rw [hV.nonneg_cls_iff, hV.nonneg_cls_iff, hV.nonpos_cls_iff, hV.nonpos_cls_iff]
  rcases hV.1 a with ha | ha <;> rcases hV.1 b with hb | hb <;> simp [ha, hb]

end IsNoncrossingS

/-- `IsNoncrossingS` in unwound form ((NC1)–(NC3) and (EX) of descent.md §2). -/
theorem isNoncrossing_iff :
    IsNoncrossingS V ↔ (∀ a, (V a).s = 0 ∨ (V a).s = -1) ∧
      (∃ τ : Equiv.Perm (Fin n), IsExcSeqS (V ∘ τ)) ∧
      (∀ a b, a ≠ b → (V a).s = (V b).s → homDimS (V a).X (V b).X = 0) ∧
      (∀ a b, (V a).s = -1 → (V b).s = 0 →
        homDimS (V a).X (V b).X = 0 ∧ extDimS (V a).X (V b).X = 0) :=
  ⟨fun hV => ⟨hV.1, hV.2.1, fun _ _ hab hs => hV.homDimS_eq_zero_of_s_eq hab hs,
      fun _ _ ha hb => hV.homDimS_eq_zero_of_neg_pos ha hb⟩,
    fun h => isNoncrossing_of h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end NoncrossingAPI

/-! ### Positives first ([ST, L 6.1]) -/

/-- **Stable partition "positives first"**: given an exceptional order `τ` of a noncrossing family,
there is an exceptional order `σ` in which every positive term precedes every negative term and
which keeps the relative order of `τ` within each sign. -/
theorem IsNoncrossingS.exists_posFirst_of {V : Fin n → SRepS S} (hV : IsNoncrossingS V)
    {τ : Equiv.Perm (Fin n)} (hτ : IsExcSeqS (V ∘ τ)) :
    ∃ σ : Equiv.Perm (Fin n), IsExcSeqS (V ∘ σ) ∧
      (∀ a b, a < b → ¬ ((V (σ a)).s = -1 ∧ (V (σ b)).s = 0)) ∧
      ∀ a b, (V a).s = (V b).s → (σ.symm a < σ.symm b ↔ τ.symm a < τ.symm b) := by
  let f : Fin n → ℕ := fun a => (if (V a).s = 0 then 0 else n) + (τ.symm a : ℕ)
  have hf : Function.Injective f := by
    intro a b h
    simp only [f] at h
    have ha := (τ.symm a).isLt
    have hb := (τ.symm b).isLt
    have : τ.symm a = τ.symm b := by
      apply Fin.ext
      split_ifs at h <;> omega
    exact τ.symm.injective this
  obtain ⟨σ, hσ⟩ := exists_perm_lt_iff_of_injective f hf
  have hσ' : ∀ a b, f a < f b ↔ σ.symm a < σ.symm b := fun a b => by
    simpa using hσ (σ.symm a) (σ.symm b)
  have key : ∀ a b, a ≠ b → (homDimS (V a).X (V b).X ≠ 0 ∨ extDimS (V a).X (V b).X ≠ 0) →
      f a < f b := by
    intro a b hab hne
    have hlt := Fin.lt_def.1 (hτ.symm_lt_of_ne_zero hab hne)
    have hb' := (τ.symm b).isLt
    have ha' := (τ.symm a).isLt
    rcases hV.1 a with ha | ha <;> rcases hV.1 b with hb | hb
    · simp only [f, ha, hb, if_true]; omega
    · simp only [f, ha, hb]; norm_num; omega
    · exfalso
      have := hV.homDimS_eq_zero_of_neg_pos ha hb
      rcases hne with h | h
      · exact h this.1
      · exact h this.2
    · simp only [f, ha, hb]; norm_num; omega
  refine ⟨σ, isExcSeq_comp_perm hV.isExc σ (fun a b hab hne => (hσ' a b).1 (key a b hab hne)),
    ?_, fun a b hs => ?_⟩
  · rintro a b hab ⟨ha, hb⟩
    have := (hσ a b).2 hab
    have h1 := (τ.symm (σ a)).isLt
    have h2 := (τ.symm (σ b)).isLt
    simp only [f, ha, hb] at this
    norm_num at this
    omega
  · rw [← hσ', Fin.lt_def]
    simp only [f, hs]
    omega

/-- **Positives first** ([ST, L 6.1]): a noncrossing family has an exceptional order in which every
positive term precedes every negative term. -/
theorem IsNoncrossingS.exists_posFirst {V : Fin n → SRepS S} (hV : IsNoncrossingS V) :
    ∃ τ : Equiv.Perm (Fin n), IsExcSeqS (V ∘ τ) ∧
      ∀ a b, a < b → ¬ ((V (τ a)).s = -1 ∧ (V (τ b)).s = 0) := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  obtain ⟨σ, hσ, hpos, -⟩ := hV.exists_posFirst_of hτ
  exact ⟨σ, hσ, hpos⟩

/-! ### The base family and the Gram matrix -/

/-- A nonzero endomorphism of a one-dimensional space is bijective. -/
lemma bijective_of_finrank_eq_one {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (h1 : Module.finrank F M = 1) (f : M →ₗ[F] M) (hf : f ≠ 0) :
    Function.Bijective f := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    have hlt : LinearMap.ker f ≠ ⊤ := fun h => hf (LinearMap.ker_eq_top.1 h)
    have := Submodule.finrank_lt hlt
    rw [h1] at this
    exact Submodule.finrank_eq_zero.1 (by omega)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- `End(S_i) = F_i` is a division ring. -/
theorem endDivS_simpleRepS (i : Fin n) : EndDivS (simpleRepS S i) := by
  intro f hf
  have hfi : f.1 i ≠ 0 := by
    intro h0
    apply hf
    refine HomSpS.ext' fun j x => ?_
    by_cases hj : j = i
    · subst hj; rw [h0]; rfl
    · have : Subsingleton ((simpleRepS S i).V j) := by
        change Subsingleton (Fin (if j = i then 1 else 0) → S.F j)
        rw [if_neg hj]; infer_instance
      exact Subsingleton.elim _ _
  have hb : ∀ j, Function.Bijective (f.1 j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact bijective_of_finrank_eq_one (by rw [finrank_simpleRepS, if_pos rfl]) _ hfi
    · have : Subsingleton ((simpleRepS S i).V j) := by
        change Subsingleton (Fin (if j = i then 1 else 0) → S.F j)
        rw [if_neg hj]; infer_instance
      exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  let g : HomSpS (simpleRepS S i) (simpleRepS S i) :=
    ⟨fun j => (LinearEquiv.ofBijective (f.1 j) (hb j)).symm.toLinearMap,
      mem_HomSpS.2 fun p => by
        change (0 : _ →ₗ[_] _) ∘ₗ _ = _ ∘ₗ (0 : _ →ₗ[_] _)
        rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩
  refine ⟨g, HomSpS.ext' fun j x => ?_, HomSpS.ext' fun j x => ?_⟩
  · exact (LinearEquiv.ofBijective (f.1 j) (hb j)).symm_apply_apply x
  · exact (LinearEquiv.ofBijective (f.1 j) (hb j)).apply_symm_apply x

/-- `dim Ext¹(S_i, S_j) = d_i (b⁰_ij)₊` for a realizing species. -/
lemma extDimS_simple_eq (hS : Realizes S d B0) (i j : Fin n) :
    (extDimS (simpleRepS S i) (simpleRepS S j) : ℤ) = d i * ((B0 i j).toNat : ℤ) := by
  rw [extDimS_simple]; push_cast; exact hS.2 i j

/-- The simple representations are exceptional. -/
theorem isExcS_simpleRepS (hR : RealS S d B0) (i : Fin n) : IsExcS (simpleRepS S i) := by
  refine ⟨by rw [dimv_simpleRepS]; exact Pi.single_ne_zero_iff.2 one_ne_zero,
    endDivS_simpleRepS i, ?_⟩
  have h := extDimS_simple_eq hR.2.2 i i
  rw [hR.1.diag i] at h
  simp only [Int.toNat_zero, Nat.cast_zero, mul_zero] at h
  exact_mod_cast h

/-- The base noncrossing family `(S_1, …, S_n)`. -/
noncomputable def baseNC : Fin n → SRepS S := fun i => ⟨simpleRepS S i, 0⟩

@[simp] lemma baseNC_X (i : Fin n) : (baseNC (S := S) i).X = simpleRepS S i := rfl
@[simp] lemma baseNC_s (i : Fin n) : (baseNC (S := S) i).s = 0 := rfl

lemma baseNC_cls (i : Fin n) : (baseNC (S := S) i).cls = simple i := by
  rw [SRepS.cls_of_s_eq_zero rfl, baseNC_X, dimv_simpleRepS]

/-- `(S_1, …, S_n)` is an exceptional sequence. -/
theorem isExcSeq_baseNC (hR : RealS S d B0) :
    IsExcSeqS (baseNC (S := S)) := by
  refine ⟨fun a => isExcS_simpleRepS hR a, fun a b hab => ?_⟩
  simp only [baseNC_X]
  rw [homDimS_simple, if_neg (ne_of_gt hab)]
  refine ⟨rfl, ?_⟩
  have h := extDimS_simple_eq hR.2.2 b a
  have h1 := hR.2.1 a b hab
  have h2 := hR.1.2 a b
  have hpa := hR.1.pos a
  have hpb := hR.1.pos b
  have hba : B0 b a ≤ 0 := by nlinarith
  rw [Int.toNat_of_nonpos hba] at h
  simp only [Nat.cast_zero, mul_zero] at h
  exact_mod_cast h

theorem isNoncrossing_baseNC (hR : RealS S d B0) :
    IsNoncrossingS (baseNC (S := S)) := by
  refine isNoncrossing_of (fun a => Or.inl rfl) ⟨1, by simpa using isExcSeq_baseNC hR⟩
    (fun a b hab _ => ?_) (fun a b ha _ => absurd ha (by simp))
  simp only [baseNC_X]
  rw [homDimS_simple, if_neg hab]

/-- **Gram lemma input**: for any complete exceptional sequence the Euler Gram matrix
`(χ([E a], [E b]))` of the classes is upper triangular with diagonal `dim End(E a) = d([E a])`. -/
theorem IsExcSeqS.gram_tri (hR : RealS S d B0)
    {E : Fin n → SRepS S} (hE : IsExcSeqS E) : GramTri d B0 fun a => (E a).cls where
  lower a b hba := by
    rw [transpose_colMat_mul_mul_apply, bil_companionS_cls hR, (hE.2 b a hba).1,
      (hE.2 b a hba).2]
    simp
  diag a := by
    rw [transpose_colMat_mul_mul_apply, bil_companionS_cls hR, (hE.1 a).2.2,
      neg_one_pow_natAbs_mul_self, rootLen_cls hR (hE.1 a)]
    simp
  pos a := by
    rw [rootLen_cls hR (hE.1 a)]
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self (hE.1 a).1)
  dvd a j := by rw [rootLen_cls hR (hE.1 a)]; exact dvd_vecMul_symz_cls hR (hE.1 a) j

/-- The same for dimension vectors: `(χ(dim E a, dim E b))` is upper triangular with diagonal
`dim End(E a)` (shifts play no role). -/
theorem IsExcSeqS.gram_dimv_tri (hR : RealS S d B0)
    {E : Fin n → SRepS S} (hE : IsExcSeqS E) :
    (∀ a b, b < a → ((colMat fun a => (E a).X.dimv)ᵀ * companionS d B0 *
      colMat fun a => (E a).X.dimv) a b = 0) ∧
    ∀ a, ((colMat fun a => (E a).X.dimv)ᵀ * companionS d B0 * colMat fun a => (E a).X.dimv) a a =
      homDimS (E a).X (E a).X := by
  refine ⟨fun a b hba => ?_, fun a => ?_⟩
  · rw [transpose_colMat_mul_mul_apply, ← eulerS hR.1 hR.2.1 hR.2.2, (hE.2 b a hba).1,
      (hE.2 b a hba).2]
    simp
  · rw [transpose_colMat_mul_mul_apply, ← eulerS hR.1 hR.2.1 hR.2.2, (hE.1 a).2.2]
    simp

/-- Every complete exceptional sequence gives a Coxeter factorization. -/
theorem IsExcSeqS.reflProd_eq_coxeter (hR : RealS S d B0)
    {E : Fin n → SRepS S} (hE : IsExcSeqS E) :
    reflProdS d B0 (fun a => (E a).cls) = coxeter B0 :=
  reflProdS_eq_coxeter_of_gram hR.1 hR.2.1 _ (hE.gram_tri hR)

section Main

variable {V : Fin n → SRepS S}

/-- An exceptional order of a noncrossing family with positives first; its Euler Gram matrix is
upper triangular with diagonal `d`. -/
theorem IsNoncrossingS.gram_tri (hR : RealS S d B0)
    (hV : IsNoncrossingS V) :
    ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ ((V (τ a)).s = -1 ∧ (V (τ b)).s = 0)) ∧
      GramTri d B0 fun a => (V (τ a)).cls := by
  obtain ⟨τ, hτ, hpos⟩ := hV.exists_posFirst
  exact ⟨τ, hpos, hτ.gram_tri hR⟩

/-- Condition (2) of [ST, Thm 1.4]: `(v_a, v_b) = -dim Ext¹(X_a, X_b) - dim Ext¹(X_b, X_a) ≤ 0`
for distinct terms of the same sign. -/
theorem IsNoncrossingS.bil_symz_nonpos (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {a b : Fin n} (hab : a ≠ b) (hs : SameSign (V a).cls (V b).cls) :
    bil (symz d B0) (V a).cls (V b).cls ≤ 0 := by
  have hs' := (hV.sameSign_iff a b).1 hs
  rw [bil_symz_cls hR, hV.homDimS_eq_zero_of_s_eq hab hs',
    hV.homDimS_eq_zero_of_s_eq hab.symm hs'.symm, hs', neg_one_pow_natAbs_mul_self]
  have := Int.natCast_nonneg (extDimS (V a).X (V b).X)
  have := Int.natCast_nonneg (extDimS (V b).X (V a).X)
  push_cast
  linarith

/-- Condition (3) of [ST, Thm 1.4]: positives first, and the product of the reflections is the
Coxeter element. -/
theorem IsNoncrossingS.exists_coxeter (hR : RealS S d B0)
    (hV : IsNoncrossingS V) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ a b, a < b → ¬ (Nonpos (V (τ a)).cls ∧ Nonneg (V (τ b)).cls)) ∧
        reflProdS d B0 (fun a => (V (τ a)).cls) = coxeter B0 := by
  obtain ⟨τ, hpos, hW⟩ := hV.gram_tri hR
  exact ⟨τ, fun a b hab ⟨h1, h2⟩ =>
    hpos a b hab ⟨(hV.nonpos_cls_iff _).1 h1, (hV.nonneg_cls_iff _).1 h2⟩,
    reflProdS_eq_coxeter_of_gram hR.1 hR.2.1 _ hW⟩

/-- **The conditions of [ST, Thm 1.4]** for the classes of a noncrossing family ((1) is assumed:
it is tracked along the induction). -/
theorem IsNoncrossingS.conditions (hR : RealS S d B0)
    (hV : IsNoncrossingS V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) :
    let v := fun a => (V a).cls
    (∀ a, IsRealRoot (cartan B0) (v a)) ∧
    (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (symz d B0) (v a) (v b) ≤ 0) ∧
    (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
      reflProdS d B0 (v ∘ τ) = coxeter B0) :=
  ⟨hroot, fun _ _ hab hs => hV.bil_symz_nonpos hR hab hs,
    hV.exists_coxeter hR⟩

end Main

/-! ### Linear independence of the classes (descent.md §2 (LI), §5) -/

section LinIndep

variable {V : Fin n → SRepS S}

/-- The class matrix of a noncrossing family is invertible over `ℚ` (its determinant is nonzero). -/
theorem IsNoncrossingS.det_colMat_ne_zero (hR : RealS S d B0)
    (hV : IsNoncrossingS V) : (colMat fun a => (V a).cls).det ≠ 0 := by
  obtain ⟨τ, -, hW⟩ := hV.gram_tri hR
  have h1 := hW.det_ne_zero hR.1
  have hperm : (colMat fun a => (V (τ a)).cls) = (colMat fun a => (V a).cls).submatrix id τ := by
    ext i a; simp [colMat]
  rw [hperm, det_permute'] at h1
  intro h0; rw [h0, mul_zero] at h1; exact h1 rfl

/-- **(LI)** The classes of a noncrossing family are linearly independent. -/
theorem IsNoncrossingS.linearIndependent (hR : RealS S d B0)
    (hV : IsNoncrossingS V) : LinearIndependent ℤ fun a => (V a).cls := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd := hV.det_colMat_ne_zero hR
  have e : (colMat fun a => (V a).cls) *ᵥ g = ∑ a, g a • (V a).cls := by
    ext i; simp [colMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have := Matrix.eq_zero_of_mulVec_eq_zero hd (e.trans hg)
  intro i; simp [this]

/-- Two distinct classes are linearly independent. -/
theorem IsNoncrossingS.smul_add_smul_eq_zero (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {j l : Fin n} (hjl : j ≠ l) {p q : ℤ}
    (h : p • (V j).cls + q • (V l).cls = 0) : p = 0 ∧ q = 0 := by
  have hinj : Function.Injective ![j, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have h2 : LinearIndependent ℤ ![(V j).cls, (V l).cls] := by
    have := (hV.linearIndependent hR).comp ![j, l] hinj
    convert this using 1
    funext a; fin_cases a <;> rfl
  exact LinearIndependent.pair_iff.1 h2 p q h

/-- Distinct classes are not parallel. -/
theorem IsNoncrossingS.smul_eq_smul (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {j l : Fin n} (hjl : j ≠ l) {p q : ℤ}
    (h : p • (V j).cls = q • (V l).cls) : p = 0 ∧ q = 0 := by
  have := hV.smul_add_smul_eq_zero hR hjl (p := p) (q := -q) (by rw [h, neg_smul,
    add_neg_cancel])
  exact ⟨this.1, neg_eq_zero.1 this.2⟩

theorem IsNoncrossingS.cls_ne (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {j l : Fin n} (hjl : j ≠ l) : (V j).cls ≠ (V l).cls := by
  intro h
  have := hV.smul_eq_smul hR hjl (p := 1) (q := 1) (by rw [one_smul, one_smul, h])
  exact one_ne_zero this.1

theorem IsNoncrossingS.cls_ne_neg (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {j l : Fin n} (hjl : j ≠ l) : (V j).cls ≠ -(V l).cls := by
  intro h
  have := hV.smul_eq_smul hR hjl (p := 1) (q := -1) (by rw [one_smul, neg_smul, one_smul, h])
  exact one_ne_zero this.1

/-- `c_j + h c_l ≠ c_j` for `h ≠ 0` (any `j`, `l`; only `c_l ≠ 0` is used). -/
theorem IsNoncrossingS.add_smul_ne_self (hV : IsNoncrossingS V) (j l : Fin n) {h : ℤ}
    (hh : h ≠ 0) : (V j).cls + h • (V l).cls ≠ (V j).cls := by
  intro e
  rw [add_eq_left, smul_eq_zero] at e
  rcases e with e | e
  · exact hh e
  · exact hV.cls_ne_zero l e

/-- `c_j + h c_l ≠ -c_j` for `j ≠ l` and any `h`. -/
theorem IsNoncrossingS.add_smul_ne_neg (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {j l : Fin n} (hjl : j ≠ l) (h : ℤ) :
    (V j).cls + h • (V l).cls ≠ -(V j).cls := by
  intro e
  have := hV.smul_add_smul_eq_zero hR hjl (p := 2) (q := h) (by
    rw [two_smul, add_assoc, e, add_neg_cancel])
  exact two_ne_zero this.1

/-- `c_j + h c_l ≠ 0` for `j ≠ l` and any `h`. -/
theorem IsNoncrossingS.add_smul_ne_zero (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {j l : Fin n} (hjl : j ≠ l) (h : ℤ) :
    (V j).cls + h • (V l).cls ≠ 0 := by
  intro e
  have := hV.smul_add_smul_eq_zero hR hjl (p := 1) (q := h) (by rw [one_smul, e])
  exact one_ne_zero this.1

theorem IsNoncrossingS.cls_injective (hR : RealS S d B0)
    (hV : IsNoncrossingS V) : Function.Injective fun a => (V a).cls := fun j l h => by
  by_contra hjl; exact hV.cls_ne hR hjl h

/-- Distinct terms have distinct dimension vectors (e.g. `x ≠ n` for a Hom-pair `(X, N)`,
descent.md Lemma 0). -/
theorem IsNoncrossingS.dimv_ne (hR : RealS S d B0)
    (hV : IsNoncrossingS V) {j l : Fin n} (hjl : j ≠ l) : (V j).X.dimv ≠ (V l).X.dimv := by
  intro e
  rw [SRepS.dimv_eq_smul_cls, SRepS.dimv_eq_smul_cls] at e
  have := (hV.smul_eq_smul hR hjl e).1
  rcases neg_one_pow_eq_or ℤ (V j).s.natAbs with h | h <;> rw [h] at this <;> norm_num at this

end LinIndep

end QuiverMutation.Skew
