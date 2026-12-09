import QuiverMutation.Skew.ST.Ext1S
import QuiverMutation.Skew.ST.PrelimS

/-!
# Mutation of exceptional pairs in shifted form, for species (port of `ST/Mutation.lean`)

Species changes: the multiplicities are `End`-ranks (`pairMultL = mIn | mR`, `pairMultR = mOut | mL`); the
mutated objects have division-ring endomorphism algebras (`endDivS_of_corr`); classes transform by the
reflections with coroots (`reflMatS_cls`: `s_{[A]} x = x - (([A], x)/dim End A) [A]`), under
`RealS S d B0` (`S` realizes the upper labelled skew-symmetrizable `B⁰`).


[ST, §4.1, Lemmas 4.3, 4.6, 4.7]; [CB92, Lemmas 6, 8]; [HK, §4]; [BRT2, Lemma 3.3].

Let `(A, B)` be an exceptional pair of shifted objects: `A.X`, `B.X` exceptional and
`Ext^•(B, A) = 0`. By [ST, L 4.1] there is at most one degree `κ = A.deg B` with
`Ext^κ(A, B) ≠ 0`; let `h = dim Ext^κ(A, B)` (`pairMult A.X B.X`).

* `lmutD A B` (= `L_A B`, [ST]'s `μ_i^{-1}` applied to `(A, B)` gives `(lmutD A B, A)`) is the cone
  of the universal map `A[-κ]^h → B`. Triangle `lmutD_tri : IsTriS (lmutSrc A B) B (lmutD A B)` with
  `lmutSrc A B = A[-κ]^h`.
* `rmutD A B` (= `R_B A`, [ST]'s `μ_i` applied to `(A, B)` gives `(B, rmutD A B)`) is the cocone of
  the universal map `A → B[κ]^h`. Triangle `rmutD_tri : IsTriS (rmutD A B) A (rmutTgt A B)` with
  `rmutTgt A B = B[κ]^h`.

Module cases (`X = A.X`, `Y = B.X`), with the shifts forced by the triangles:

| case | `lmutD A B` | `rmutD A B` |
|---|---|---|
| `Hom(X,Y) ≠ 0`, universal map mono | `⟨coker (X^h → Y), B.s⟩` | `⟨coker (X → Y^h), A.s - 1⟩` |
| `Hom(X,Y) ≠ 0`, universal map epi | `⟨ker (X^h → Y), B.s + 1⟩` | `⟨ker (X → Y^h), A.s⟩` |
| `Hom = 0 ≠ Ext¹(X,Y)` | `⟨U, B.s⟩`, `0 → Y → U → X^e → 0` | `⟨U, A.s⟩`, `0 → Y^e → U → X → 0` |
| `Ext^•(A, B) = 0` | `B` | `A` |

Main results: `lmutD_spec`, `rmutD_spec` (exceptional, `∀ r` vanishing, class = reflection),
`ext_lmutD_lmutD` / `ext_rmutD_rmutD` ([ST, L 4.6], both braiding directions),
`ext_lmutD_right_eq_zero` etc. ([ST, L 4.7], with the degree bookkeeping made explicit; the
`_of_one` versions are [ST]'s statement, valid when `κ = 1`; for `κ ≠ 1` [ST]'s literal statement
fails, e.g. in type `A₃` with `A = S₁[-1]`, `B = S₂[-1]`, `C = S₃`, `r = 0`), `IsExcSeqS.lmut_adj`,
`IsExcSeqS.rmut_adj`, and the block versions `IsExcSeqS.lmut_block`, `IsExcSeqS.rmut_block` (one term
braided over a run of consecutive terms, as in [ST, L 4.18]).

Conventions: `SRepS.ext A B r = dim Ext^r(A, B)`; an exceptional pair `(A, B)` means
`hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0`. Every statement about `lmutD A B` / `rmutD A B`
takes `hp` in this form.
-/

namespace QuiverMutation.Skew

open Module Matrix

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n} {d : Fin n → ℤ} {B0 : Mat n}

/-! ### Vanishing of all `Ext^r` between shifted objects -/

section Vanish

/-- All `Ext^r(A, B)` vanish iff `Hom` and `Ext¹` of the underlying modules vanish. -/
lemma SRepS.forall_ext_eq_zero_iff (A B : SRepS S) :
    (∀ r, A.ext B r = 0) ↔ homDimS A.X B.X = 0 ∧ extDimS A.X B.X = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h (A.s - B.s)
      rwa [SRepS.ext_eq_homDim (by ring)] at this
    · have := h (A.s - B.s + 1)
      rwa [SRepS.ext_eq_extDim1 (by ring)] at this
  · rintro ⟨h0, h1⟩ r
    simp only [SRepS.ext]
    split_ifs <;> simp [h0, h1]

/-- `Ext^•(X^p[t], W) = 0` if `Ext^•(X[s], W) = 0`. -/
lemma SRepS.forall_ext_pow_left_eq_zero {A W : SRepS S} (h : ∀ r, A.ext W r = 0) (p : ℕ)
    (t : ℤ) : ∀ r, (⟨A.X.pow p, t⟩ : SRepS S).ext W r = 0 := by
  rw [SRepS.forall_ext_eq_zero_iff] at h ⊢
  simp only [homDimS_pow_left, extDimS_pow_left, h.1, h.2, mul_zero, and_self]

/-- `Ext^•(W, X^p[t]) = 0` if `Ext^•(W, X[s]) = 0`. -/
lemma SRepS.forall_ext_pow_right_eq_zero {W A : SRepS S} (h : ∀ r, W.ext A r = 0) (p : ℕ)
    (t : ℤ) : ∀ r, W.ext (⟨A.X.pow p, t⟩ : SRepS S) r = 0 := by
  rw [SRepS.forall_ext_eq_zero_iff] at h ⊢
  simp only [homDimS_pow_right, extDimS_pow_right, h.1, h.2, mul_zero, and_self]

/-- An exceptional object has no self-extensions in nonzero degrees. -/
lemma SRepS.ext_self_eq_zero {A : SRepS S} (hA : IsExcS A.X) {r : ℤ} (hr : r ≠ 0) :
    A.ext A r = 0 := by
  simp only [SRepS.ext]
  split_ifs with h0 h1
  · omega
  · exact hA.2.2
  · rfl

/-- Positions in an exceptional sequence: all `Ext^r` from a later to an earlier term vanish. -/
lemma IsExcSeqS.ext_eq_zero {m : ℕ} {E : Fin m → SRepS S} (hE : IsExcSeqS E) {a b : Fin m}
    (hab : a < b) : ∀ r, (E b).ext (E a) r = 0 :=
  (SRepS.forall_ext_eq_zero_iff _ _).2 (hE.2 a b hab)

end Vanish

/-! ### The degree `κ` of a pair ([ST, L 4.1] in degree form) -/

section Degree

/-- The module degree of a pair: `0` if `Hom ≠ 0`, `1` if `Hom = 0 ≠ Ext¹`, `0` if both vanish. -/
noncomputable def pairDeg (X Y : RepS S) : ℤ :=
  if homDimS X Y ≠ 0 then 0 else if extDimS X Y ≠ 0 then 1 else 0

/-- The multiplicity `h = dim Ext^κ` of a pair (`0` if `Ext^•` vanishes). -/
noncomputable def pairMult (X Y : RepS S) : ℕ :=
  if homDimS X Y ≠ 0 then homDimS X Y else extDimS X Y

open Classical in
/-- The multiplicity of the left mutation: the `End X`-rank of `Ext^κ(X, Y)` (`mIn` or `mR`). -/
noncomputable def pairMultL (X Y : RepS S) : ℕ :=
  if homDimS X Y ≠ 0 then mIn X Y else mR X Y

open Classical in
/-- The multiplicity of the right mutation: the `End Y`-rank of `Ext^κ(X, Y)` (`mOut` or `mL`). -/
noncomputable def pairMultR (X Y : RepS S) : ℕ :=
  if homDimS X Y ≠ 0 then mOut X Y else mL X Y

open Classical in
lemma mR_eq_zero_of {X Y : RepS S} (h : extDimS X Y = 0) : mR X Y = 0 := by
  rw [mR, h, Nat.findGreatest_zero]

open Classical in
lemma mL_eq_zero_of {X Y : RepS S} (h : extDimS X Y = 0) : mL X Y = 0 := by
  rw [mL, h, Nat.findGreatest_zero]

open Classical in
lemma pairMultL_le (X Y : RepS S) : pairMultL X Y ≤ pairMult X Y := by
  unfold pairMultL pairMult
  split_ifs
  · exact Nat.findGreatest_le _
  · exact Nat.findGreatest_le _

open Classical in
lemma pairMultR_le (X Y : RepS S) : pairMultR X Y ≤ pairMult X Y := by
  unfold pairMultR pairMult
  split_ifs
  · exact Nat.findGreatest_le _
  · exact Nat.findGreatest_le _

/-- The degree `κ` of the pair `(A, B)`: the unique `r` with `Ext^r(A, B) ≠ 0` if there is one
(`SRepS.eq_deg_of_ext_ne_zero`); `A.ext B (A.deg B) = pairMult A.X B.X` always. -/
noncomputable def SRepS.deg (A B : SRepS S) : ℤ := A.s - B.s + pairDeg A.X B.X

lemma SRepS.ext_deg (A B : SRepS S) : A.ext B (A.deg B) = pairMult A.X B.X := by
  simp only [SRepS.deg, pairDeg, pairMult]
  by_cases h0 : homDimS A.X B.X = 0
  · by_cases h1 : extDimS A.X B.X = 0
    · rw [if_neg (not_not.2 h0), if_neg (not_not.2 h1), if_neg (not_not.2 h0), h1]
      rw [SRepS.ext_eq_homDim (by ring), h0]
    · rw [if_neg (not_not.2 h0), if_pos h1, if_neg (not_not.2 h0)]
      exact SRepS.ext_eq_extDim1 (by ring)
  · rw [if_pos h0, if_pos h0]
    exact SRepS.ext_eq_homDim (by ring)

lemma SRepS.ext_deg_ne_zero_of_L {A B : SRepS S} (hm : pairMultL A.X B.X ≠ 0) :
    A.ext B (A.deg B) ≠ 0 := by
  rw [SRepS.ext_deg]; have := pairMultL_le A.X B.X; omega

lemma SRepS.ext_deg_ne_zero_of_R {A B : SRepS S} (hm : pairMultR A.X B.X ≠ 0) :
    A.ext B (A.deg B) ≠ 0 := by
  rw [SRepS.ext_deg]; have := pairMultR_le A.X B.X; omega

/-- **[ST, L 4.1]** in degree form: for an exceptional pair `(A, B)`, `Ext^r(A, B) ≠ 0` forces
`r = A.deg B`. -/
theorem SRepS.eq_deg_of_ext_ne_zero {A B : SRepS S}
    (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) {r : ℤ} (h : A.ext B r ≠ 0) :
    r = A.deg B := by
  have L41 := hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1 ((SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2)
  simp only [SRepS.deg, pairDeg]
  simp only [SRepS.ext] at h
  split_ifs at h <;> split_ifs <;> omega

/-- **[ST, L 4.1]**: at most one degree `r` has `Ext^r(A, B) ≠ 0`. -/
theorem SRepS.deg_unique {A B : SRepS S} (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0)
    {r r' : ℤ} (h : A.ext B r ≠ 0) (h' : A.ext B r' ≠ 0) : r = r' :=
  (SRepS.eq_deg_of_ext_ne_zero hp h).trans (SRepS.eq_deg_of_ext_ne_zero hp h').symm

end Degree

/-! ### Trivial short exact sequences -/

section ZeroSES

/-- `0 → Y → Y` when `Z` vanishes at every vertex. -/
noncomputable def sesZeroLeft (Z Y : RepS S) (hZ : ∀ i, Subsingleton (Z.V i)) : SESS Z Y Y where
  f := 0
  g := HomSpS.id Y
  inj i := fun x y _ => @Subsingleton.elim _ (hZ i) x y
  surj i := fun y => ⟨y, rfl⟩
  exact i := by
    intro y
    constructor
    · intro hy
      exact ⟨0, by simpa using hy.symm⟩
    · rintro ⟨z, rfl⟩
      simp

/-- `Y → Y → 0` when `Z` vanishes at every vertex. -/
noncomputable def sesZeroRight (Y Z : RepS S) (hZ : ∀ i, Subsingleton (Z.V i)) : SESS Y Y Z where
  f := HomSpS.id Y
  g := 0
  inj i := fun x y h => h
  surj i := fun z => ⟨0, @Subsingleton.elim _ (hZ i) _ _⟩
  exact i := by
    intro y
    constructor
    · intro _
      exact ⟨y, rfl⟩
    · rintro ⟨z, rfl⟩
      simp

lemma pow_zero_subsingleton (X : RepS S) (i : Fin n) : Subsingleton ((X.pow 0).V i) := by
  change Subsingleton (Fin 0 → X.V i)
  infer_instance

end ZeroSES

/-! ### The constructions -/

section Defs

open Classical in
/-- `L_A B`: the cone of the universal map `A[-κ]^h → B` ([ST, §4.1], `μ_i^{-1}`). -/
noncomputable def lmutD (A B : SRepS S) : SRepS S :=
  if homDimS A.X B.X ≠ 0 then
    if ∀ i, Function.Injective ((univMapInS A.X B.X).1 i) then
      ⟨cokerRepS (univMapInS A.X B.X), B.s⟩
    else ⟨kerRepS (univMapInS A.X B.X), B.s + 1⟩
  else if extDimS A.X B.X ≠ 0 then ⟨univExtRObj A.X B.X, B.s⟩
  else B

/-- `A[-κ]^h`, the first term of the triangle of `lmutD A B`. -/
noncomputable def lmutSrc (A B : SRepS S) : SRepS S :=
  ⟨A.X.pow (pairMultL A.X B.X), B.s - pairDeg A.X B.X⟩

open Classical in
/-- `R_B A`: the cocone of the universal map `A → B[κ]^h` ([ST, §4.1], `μ_i`). -/
noncomputable def rmutD (A B : SRepS S) : SRepS S :=
  if homDimS A.X B.X ≠ 0 then
    if ∀ i, Function.Injective ((univMapOutS A.X B.X).1 i) then
      ⟨cokerRepS (univMapOutS A.X B.X), A.s - 1⟩
    else ⟨kerRepS (univMapOutS A.X B.X), A.s⟩
  else if extDimS A.X B.X ≠ 0 then ⟨univExtLObj A.X B.X, A.s⟩
  else A

/-- `B[κ]^h`, the third term of the triangle of `rmutD A B`. -/
noncomputable def rmutTgt (A B : SRepS S) : SRepS S :=
  ⟨B.X.pow (pairMultR A.X B.X), A.s + pairDeg A.X B.X⟩

variable {A B : SRepS S}

lemma lmutD_of_mono (hh : homDimS A.X B.X ≠ 0)
    (hm : ∀ i, Function.Injective ((univMapInS A.X B.X).1 i)) :
    lmutD A B = ⟨cokerRepS (univMapInS A.X B.X), B.s⟩ := by
  rw [lmutD, if_pos hh, if_pos hm]

lemma lmutD_of_not_mono (hh : homDimS A.X B.X ≠ 0)
    (hm : ¬ ∀ i, Function.Injective ((univMapInS A.X B.X).1 i)) :
    lmutD A B = ⟨kerRepS (univMapInS A.X B.X), B.s + 1⟩ := by
  rw [lmutD, if_pos hh, if_neg hm]

lemma lmutD_of_ext (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X ≠ 0) :
    lmutD A B = ⟨univExtRObj A.X B.X, B.s⟩ := by
  rw [lmutD, if_neg (not_not.2 hh), if_pos he]

lemma lmutD_of_zero (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X = 0) : lmutD A B = B := by
  rw [lmutD, if_neg (not_not.2 hh), if_neg (not_not.2 he)]

/-- Commutation: if `Ext^•(A, B) = 0` then `L_A B = B`. -/
lemma lmutD_eq_self (h : ∀ r, A.ext B r = 0) : lmutD A B = B :=
  lmutD_of_zero ((SRepS.forall_ext_eq_zero_iff A B).1 h).1 ((SRepS.forall_ext_eq_zero_iff A B).1 h).2

lemma rmutD_of_mono (hh : homDimS A.X B.X ≠ 0)
    (hm : ∀ i, Function.Injective ((univMapOutS A.X B.X).1 i)) :
    rmutD A B = ⟨cokerRepS (univMapOutS A.X B.X), A.s - 1⟩ := by
  rw [rmutD, if_pos hh, if_pos hm]

lemma rmutD_of_not_mono (hh : homDimS A.X B.X ≠ 0)
    (hm : ¬ ∀ i, Function.Injective ((univMapOutS A.X B.X).1 i)) :
    rmutD A B = ⟨kerRepS (univMapOutS A.X B.X), A.s⟩ := by
  rw [rmutD, if_pos hh, if_neg hm]

lemma rmutD_of_ext (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X ≠ 0) :
    rmutD A B = ⟨univExtLObj A.X B.X, A.s⟩ := by
  rw [rmutD, if_neg (not_not.2 hh), if_pos he]

lemma rmutD_of_zero (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X = 0) : rmutD A B = A := by
  rw [rmutD, if_neg (not_not.2 hh), if_neg (not_not.2 he)]

/-- Commutation: if `Ext^•(A, B) = 0` then `R_B A = A`. -/
lemma rmutD_eq_self (h : ∀ r, A.ext B r = 0) : rmutD A B = A :=
  rmutD_of_zero ((SRepS.forall_ext_eq_zero_iff A B).1 h).1 ((SRepS.forall_ext_eq_zero_iff A B).1 h).2

lemma lmutSrc_of_hom (hh : homDimS A.X B.X ≠ 0) :
    lmutSrc A B = ⟨A.X.pow (mIn A.X B.X), B.s⟩ := by
  simp only [lmutSrc, pairMultL, pairDeg]
  rw [if_pos hh, if_pos hh, sub_zero]

lemma lmutSrc_of_ext (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X ≠ 0) :
    lmutSrc A B = ⟨A.X.pow (mR A.X B.X), B.s - 1⟩ := by
  simp only [lmutSrc, pairMultL, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he]

lemma lmutSrc_of_zero (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X = 0) :
    lmutSrc A B = ⟨A.X.pow 0, B.s⟩ := by
  simp only [lmutSrc, pairMultL, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), mR_eq_zero_of he, sub_zero]

lemma rmutTgt_of_hom (hh : homDimS A.X B.X ≠ 0) :
    rmutTgt A B = ⟨B.X.pow (mOut A.X B.X), A.s⟩ := by
  simp only [rmutTgt, pairMultR, pairDeg]
  rw [if_pos hh, if_pos hh, add_zero]

lemma rmutTgt_of_ext (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X ≠ 0) :
    rmutTgt A B = ⟨B.X.pow (mL A.X B.X), A.s + 1⟩ := by
  simp only [rmutTgt, pairMultR, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he]

lemma rmutTgt_of_zero (hh : homDimS A.X B.X = 0) (he : extDimS A.X B.X = 0) :
    rmutTgt A B = ⟨B.X.pow 0, A.s⟩ := by
  simp only [rmutTgt, pairMultR, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), mL_eq_zero_of he, add_zero]

/-- `Ext^r(W, A[-κ]^h) = h · Ext^{r-κ}(W, A)`. -/
lemma ext_lmutSrc_right (W : SRepS S) (r : ℤ) :
    W.ext (lmutSrc A B) r = pairMultL A.X B.X * W.ext A (r - A.deg B) := by
  rw [lmutSrc, SRepS.ext_pow_right]
  have e : (⟨A.X, B.s - pairDeg A.X B.X⟩ : SRepS S) = A.shift (-(A.deg B)) := by
    simp only [SRepS.shift, SRepS.deg, SRepS.mk.injEq, true_and]; ring
  rw [e, SRepS.ext_shift_right, ← sub_eq_add_neg]

/-- `Ext^r(A[-κ]^h, W) = h · Ext^{r+κ}(A, W)`. -/
lemma ext_lmutSrc_left (W : SRepS S) (r : ℤ) :
    (lmutSrc A B).ext W r = pairMultL A.X B.X * A.ext W (r + A.deg B) := by
  rw [lmutSrc, SRepS.ext_pow_left]
  have e : (⟨A.X, B.s - pairDeg A.X B.X⟩ : SRepS S) = A.shift (-(A.deg B)) := by
    simp only [SRepS.shift, SRepS.deg, SRepS.mk.injEq, true_and]; ring
  rw [e, SRepS.ext_shift_left, sub_neg_eq_add]

/-- `Ext^r(W, B[κ]^h) = h · Ext^{r+κ}(W, B)`. -/
lemma ext_rmutTgt_right (W : SRepS S) (r : ℤ) :
    W.ext (rmutTgt A B) r = pairMultR A.X B.X * W.ext B (r + A.deg B) := by
  rw [rmutTgt, SRepS.ext_pow_right]
  have e : (⟨B.X, A.s + pairDeg A.X B.X⟩ : SRepS S) = B.shift (A.deg B) := by
    simp only [SRepS.shift, SRepS.deg, SRepS.mk.injEq, true_and]; ring
  rw [e, SRepS.ext_shift_right]

/-- `Ext^r(B[κ]^h, W) = h · Ext^{r-κ}(B, W)`. -/
lemma ext_rmutTgt_left (W : SRepS S) (r : ℤ) :
    (rmutTgt A B).ext W r = pairMultR A.X B.X * B.ext W (r - A.deg B) := by
  rw [rmutTgt, SRepS.ext_pow_left]
  have e : (⟨B.X, A.s + pairDeg A.X B.X⟩ : SRepS S) = B.shift (A.deg B) := by
    simp only [SRepS.shift, SRepS.deg, SRepS.mk.injEq, true_and]; ring
  rw [e, SRepS.ext_shift_left]

/-- Shift of `L_A B`: `B.s` or `B.s + 1`. -/
lemma lmutD_s (A B : SRepS S) : (lmutD A B).s = B.s ∨ (lmutD A B).s = B.s + 1 := by
  unfold lmutD
  split_ifs <;> simp

/-- Shift of `R_B A`: `A.s` or `A.s - 1`. -/
lemma rmutD_s (A B : SRepS S) : (rmutD A B).s = A.s ∨ (rmutD A B).s = A.s - 1 := by
  unfold rmutD
  split_ifs <;> simp

end Defs

/-! ### The triangles -/

section Triangles

variable {A B : SRepS S}

/-- The triangle `A[-κ]^h → B → L_A B → A[1-κ]^h`. -/
theorem lmutD_tri (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    IsTriS (lmutSrc A B) B (lmutD A B) := by
  have hBA := (SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDimS A.X B.X = 0
  · by_cases he : extDimS A.X B.X = 0
    · rw [lmutD_of_zero hh he, lmutSrc_of_zero hh he]
      exact IsTriS.ses (sesZeroLeft _ B.X (pow_zero_subsingleton A.X)) B.s
    · rw [lmutD_of_ext hh he, lmutSrc_of_ext hh he]
      exact IsTriS.ses_rot2 (univExtR A.X B.X) (by ring)
  · by_cases hm : ∀ i, Function.Injective ((univMapInS A.X B.X).1 i)
    · rw [lmutD_of_mono hh hm, lmutSrc_of_hom hh]
      exact IsTriS.ses (cokerSESS _ hm) B.s
    · have he := (univMapInS_mono_or_epi hp.2.1 hBA).resolve_left hm
      rw [lmutD_of_not_mono hh hm, lmutSrc_of_hom hh]
      exact IsTriS.ses_rot1 (kerSESS _ he) rfl

/-- The triangle `R_B A → A → B[κ]^h → R_B A[1]`. -/
theorem rmutD_tri (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    IsTriS (rmutD A B) A (rmutTgt A B) := by
  have hBA := (SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDimS A.X B.X = 0
  · by_cases he : extDimS A.X B.X = 0
    · rw [rmutD_of_zero hh he, rmutTgt_of_zero hh he]
      exact IsTriS.ses (sesZeroRight A.X _ (pow_zero_subsingleton B.X)) A.s
    · rw [rmutD_of_ext hh he, rmutTgt_of_ext hh he]
      exact IsTriS.ses_rot1 (univExtL A.X B.X) rfl
  · by_cases hm : ∀ i, Function.Injective ((univMapOutS A.X B.X).1 i)
    · rw [rmutD_of_mono hh hm, rmutTgt_of_hom hh]
      exact IsTriS.ses_rot2 (cokerSESS _ hm) (by ring)
    · have he := (univMapOutS_mono_or_epi hp.1 hBA).resolve_left hm
      rw [rmutD_of_not_mono hh hm, rmutTgt_of_hom hh]
      exact IsTriS.ses (kerSESS _ he) A.s

end Triangles

/-! ### Division rings of endomorphisms, exactness helpers -/

section EndDiv

/-- A division ring of endomorphisms has no zero divisors. -/
lemma EndDivS.eq_zero_or_eq_zero {D : RepS S} (hD : EndDivS D) {a b : HomSpS D D}
    (h : HomSpS.comp a b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · obtain ⟨c, hc, -⟩ := hD a ha
    refine Or.inr ?_
    rw [← HomSpS.id_comp b, ← hc, HomSpS.comp_assoc, h, HomSpS.comp_zero]

/-- A (finite-dimensional) endomorphism algebra without zero divisors is a division ring. -/
lemma endDivS_of_noZeroDiv {C : RepS S}
    (h : ∀ a b : HomSpS C C, HomSpS.comp a b = 0 → a = 0 ∨ b = 0) : EndDivS C := by
  intro f hf
  have hL : Function.Injective (HomSpS.compL C C C f) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    rw [HomSpS.compL_apply] at hg
    exact (h f g hg).resolve_left hf
  have hR : Function.Injective ((HomSpS.compL C C C).flip f) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    rw [LinearMap.flip_apply, HomSpS.compL_apply] at hg
    exact (h g f hg).resolve_right hf
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective hL (HomSpS.id C)
  obtain ⟨g', hg'⟩ := LinearMap.surjective_of_injective hR (HomSpS.id C)
  rw [HomSpS.compL_apply] at hg
  rw [LinearMap.flip_apply, HomSpS.compL_apply] at hg'
  have e : g' = g := by
    rw [← HomSpS.comp_id g', ← hg, ← HomSpS.comp_assoc, hg', HomSpS.id_comp]
  exact ⟨g, e ▸ hg', hg⟩

/-- If `End C` corresponds multiplicatively and faithfully to the division ring `End D`, then `End C` is a
division ring. -/
lemma endDivS_of_corr {C D : RepS S} (hD : EndDivS D) (R : HomSpS C C → HomSpS D D → Prop)
    (h1 : ∀ φ, ∃ ψ, R φ ψ)
    (h2 : ∀ φ₁ φ₂ ψ₁ ψ₂, R φ₁ ψ₁ → R φ₂ ψ₂ → R (HomSpS.comp φ₁ φ₂) (HomSpS.comp ψ₁ ψ₂))
    (h3 : ∀ φ, R φ 0 → φ = 0) (h4 : ∀ ψ, R 0 ψ → ψ = 0) : EndDivS C := by
  refine endDivS_of_noZeroDiv fun a b hab => ?_
  obtain ⟨ψa, ha⟩ := h1 a
  obtain ⟨ψb, hb⟩ := h1 b
  have hc := h2 a b ψa ψb ha hb
  rw [hab] at hc
  rcases hD.eq_zero_or_eq_zero (h4 _ hc) with h | h
  · exact Or.inl (h3 a (h ▸ ha))
  · exact Or.inr (h3 b (h ▸ hb))

lemma dimv_ne_zero_of_homDimS_self {C : RepS S} (h : homDimS C C ≠ 0) : C.dimv ≠ 0 := by
  intro h0
  obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero h
  apply hf
  refine HomSpS.ext' fun i x => ?_
  have hi : (finrank (S.F i) (C.V i) : ℤ) = 0 := congrFun h0 i
  haveI := Module.finrank_zero_iff.1 (by exact_mod_cast hi : finrank (S.F i) (C.V i) = 0)
  exact Subsingleton.elim _ _

namespace SESS

variable {A B C : RepS S} (E : SESS A B C) (M : RepS S)

lemma homPost_g_surj_of (h : extDimS M A = 0) : Function.Surjective (homPostS M E.g) := fun f =>
  (E.exact_homPost_connPost M f).1 (extDimS_eq_zero_iff.1 h _)

lemma homPost_g_inj_of (h : homDimS M A = 0) : Function.Injective (homPostS M E.g) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨a, rfl⟩ := (E.exact_homPost M f).1 hf
  rw [homDimS_eq_zero_iff.1 h a, map_zero]

lemma homPost_f_surj_of (h : homDimS M C = 0) : Function.Surjective (homPostS M E.f) := fun f =>
  (E.exact_homPost M f).1 (homDimS_eq_zero_iff.1 h _)

lemma homPre_f_surj_of (h : extDimS C M = 0) : Function.Surjective (homPreS M E.f) := fun f =>
  (E.exact_homPre_connPre M f).1 (extDimS_eq_zero_iff.1 h _)

lemma homPre_f_inj_of (h : homDimS C M = 0) : Function.Injective (homPreS M E.f) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨a, rfl⟩ := (E.exact_homPre M f).1 hf
  rw [homDimS_eq_zero_iff.1 h a, map_zero]

lemma homPre_g_surj_of (h : homDimS A M = 0) : Function.Surjective (homPreS M E.g) := fun f =>
  (E.exact_homPre M f).1 (homDimS_eq_zero_iff.1 h _)

lemma connPost_inj_of (h : homDimS M B = 0) : Function.Injective (connPostS E M) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨a, rfl⟩ := (E.exact_homPost_connPost M f).1 hf
  rw [homDimS_eq_zero_iff.1 h a, map_zero]

lemma connPost_surj_of (h : extDimS M B = 0) : Function.Surjective (connPostS E M) := fun e =>
  (E.exact_connPost_extPost M e).1 (extDimS_eq_zero_iff.1 h _)

lemma connPre_inj_of (h : homDimS B M = 0) : Function.Injective (connPreS E M) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨a, rfl⟩ := (E.exact_homPre_connPre M f).1 hf
  rw [homDimS_eq_zero_iff.1 h a, map_zero]

lemma connPre_surj_of (h : extDimS B M = 0) : Function.Surjective (connPreS E M) := fun e =>
  (E.exact_connPre_extPre M e).1 (extDimS_eq_zero_iff.1 h _)

end SESS

end EndDiv

/-! ### The six module cases

`X`, `Y` exceptional with `Hom(Y, X) = Ext¹(Y, X) = 0`. Dimension chases with Euler additivity
(`SESS.euler_post/pre`), the 6-term inequalities and `omega` give the vanishing, `Ext¹(C, C) = 0` and
`dim End C = dim End Y` (resp. `dim End X`); `End C` is a division ring because it corresponds
multiplicatively and faithfully to `End Y` (resp. `End X`) (`endDivS_of_corr`). -/

section ModuleCases

variable {X Y : RepS S} (hX : IsExcS X) (hY : IsExcS Y) (hYX : homDimS Y X = 0 ∧ extDimS Y X = 0)
include hX hY hYX

/-- `L_A B`, mono case `0 → X^m → Y → C → 0`. -/
lemma lmono_spec (hh : homDimS X Y ≠ 0) (hm : ∀ i, Function.Injective ((univMapInS X Y).1 i)) :
    homDimS X (cokerRepS (univMapInS X Y)) = 0 ∧ extDimS X (cokerRepS (univMapInS X Y)) = 0 ∧
      IsExcS (cokerRepS (univMapInS X Y)) := by
  have hext : extDimS X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  let S := cokerSESS (univMapInS X Y) hm
  have e1 := S.euler_post X
  have r1 := S.extDim1_post_C X
  have p1 : homDimS X (X.pow (mIn X Y)) = homDimS X Y := by
    rw [homDimS_pow_right, homDimS_eq_mIn X Y hX.1 hX.2.1]
  have p2 : extDimS X (X.pow (mIn X Y)) = 0 := by rw [extDimS_pow_right, hX.2.2, mul_zero]
  have h1 : extDimS X (cokerRepS (univMapInS X Y)) = 0 := by omega
  have h0 : homDimS X (cokerRepS (univMapInS X Y)) = 0 := by omega
  have e2 := S.euler_post Y
  have e3 := S.euler_pre (cokerRepS (univMapInS X Y))
  have r2 := S.extDim1_pre_C (cokerRepS (univMapInS X Y))
  have r3 := S.extDim1_post_C Y
  have q1 : homDimS Y (X.pow (mIn X Y)) = 0 := by rw [homDimS_pow_right, hYX.1, mul_zero]
  have q2 : extDimS Y (X.pow (mIn X Y)) = 0 := by rw [extDimS_pow_right, hYX.2, mul_zero]
  have q3 : homDimS (X.pow (mIn X Y)) (cokerRepS (univMapInS X Y)) = 0 := by
    rw [homDimS_pow_left, h0, mul_zero]
  have q4 : extDimS (X.pow (mIn X Y)) (cokerRepS (univMapInS X Y)) = 0 := by
    rw [extDimS_pow_left, h1, mul_zero]
  have := hY.2.2
  have hCC : homDimS (cokerRepS (univMapInS X Y)) (cokerRepS (univMapInS X Y)) = homDimS Y Y := by
    omega
  have eCC : extDimS (cokerRepS (univMapInS X Y)) (cokerRepS (univMapInS X Y)) = 0 := by omega
  have hdiv : EndDivS (cokerRepS (univMapInS X Y)) := by
    refine endDivS_of_corr hY.2.1 (fun φ ψ => HomSpS.comp S.g ψ = HomSpS.comp φ S.g)
      (fun φ => S.homPost_g_surj_of Y q2 (HomSpS.comp φ S.g)) ?_ ?_ ?_
    · intro φ₁ φ₂ ψ₁ ψ₂ h₁ h₂
      simp only at h₁ h₂ ⊢
      rw [← HomSpS.comp_assoc, h₁, HomSpS.comp_assoc, h₂, ← HomSpS.comp_assoc]
    · intro φ h
      apply S.homPre_injective
      simp only at h
      rw [map_zero, homPreS_apply, ← h, HomSpS.comp_zero]
    · intro ψ h
      apply S.homPost_g_inj_of Y q1
      simp only at h
      rw [map_zero, homPostS_apply, h, HomSpS.zero_comp]
  exact ⟨h0, h1, dimv_ne_zero_of_homDimS_self (by rw [hCC]; exact Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hY.1)),
    hdiv, eCC⟩

/-- `L_A B`, epi case `0 → K → X^m → Y → 0`. -/
lemma lepi_spec (hh : homDimS X Y ≠ 0) (he : ∀ i, Function.Surjective ((univMapInS X Y).1 i)) :
    homDimS X (kerRepS (univMapInS X Y)) = 0 ∧ extDimS X (kerRepS (univMapInS X Y)) = 0 ∧
      IsExcS (kerRepS (univMapInS X Y)) := by
  have hext : extDimS X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  let S := kerSESS (univMapInS X Y) he
  have h0 : homDimS X (kerRepS (univMapInS X Y)) = 0 := by
    rw [homDimS_eq_zero_iff]
    intro f
    apply S.homPost_injective X
    apply (homPostS_univMapInS_bijective X Y hX.1 hX.2.1).1
    rw [map_zero, map_zero]
    exact (S.exact_homPost X).apply_apply_eq_zero f
  have e1 := S.euler_post X
  have p1 : homDimS X (X.pow (mIn X Y)) = homDimS X Y := by
    rw [homDimS_pow_right, homDimS_eq_mIn X Y hX.1 hX.2.1]
  have p2 : extDimS X (X.pow (mIn X Y)) = 0 := by rw [extDimS_pow_right, hX.2.2, mul_zero]
  have h1 : extDimS X (kerRepS (univMapInS X Y)) = 0 := by omega
  have e2 := S.euler_pre (kerRepS (univMapInS X Y))
  have e3 := S.euler_post Y
  have q1 : homDimS (X.pow (mIn X Y)) (kerRepS (univMapInS X Y)) = 0 := by
    rw [homDimS_pow_left, h0, mul_zero]
  have q2 : extDimS (X.pow (mIn X Y)) (kerRepS (univMapInS X Y)) = 0 := by
    rw [extDimS_pow_left, h1, mul_zero]
  have q3 : homDimS Y (X.pow (mIn X Y)) = 0 := by rw [homDimS_pow_right, hYX.1, mul_zero]
  have q4 : extDimS Y (X.pow (mIn X Y)) = 0 := by rw [extDimS_pow_right, hYX.2, mul_zero]
  have r1 := S.extDim1_pre_A (kerRepS (univMapInS X Y))
  have := hY.2.2
  have hCC : homDimS (kerRepS (univMapInS X Y)) (kerRepS (univMapInS X Y)) = homDimS Y Y := by omega
  have eCC : extDimS (kerRepS (univMapInS X Y)) (kerRepS (univMapInS X Y)) = 0 := by omega
  have hdiv : EndDivS (kerRepS (univMapInS X Y)) := by
    refine endDivS_of_corr hY.2.1
      (fun φ ψ => extPostS Y φ S.extClass = extPreS (kerRepS (univMapInS X Y)) ψ S.extClass)
      (fun φ => ?_) ?_ ?_ ?_
    · obtain ⟨ψ, hψ⟩ := S.connPost_surj_of Y q4 (extPostS Y φ S.extClass)
      exact ⟨ψ, hψ.symm.trans (S.connPost_eq Y ψ)⟩
    · intro φ₁ φ₂ ψ₁ ψ₂ h₁ h₂
      simp only at h₁ h₂ ⊢
      rw [extPostS_comp, LinearMap.comp_apply, h₂, extPreS_comp, LinearMap.comp_apply, ← h₁]
      exact (LinearMap.congr_fun (extPreS_comp_extPost ψ₂ φ₁) S.extClass).symm
    · intro φ h
      apply S.connPre_inj_of _ q1
      simp only at h
      rw [map_zero, S.connPre_eq, h, extPreS_zero, LinearMap.zero_apply, neg_zero]
    · intro ψ h
      apply S.connPost_inj_of Y q3
      simp only at h
      rw [map_zero, S.connPost_eq, ← h, extPostS_zero, LinearMap.zero_apply]
  exact ⟨h0, h1, dimv_ne_zero_of_homDimS_self (by rw [hCC]; exact Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hY.1)),
    hdiv, eCC⟩

/-- `L_A B`, extension case `0 → Y → U → X^m → 0`. -/
lemma lext_spec (hh : homDimS X Y = 0) :
    homDimS X (univExtRObj X Y) = 0 ∧ extDimS X (univExtRObj X Y) = 0 ∧
      IsExcS (univExtRObj X Y) := by
  let S := univExtR X Y
  have h0 : homDimS X (univExtRObj X Y) = 0 := by rw [homDimS_univExtR, hh]
  have h1 : extDimS X (univExtRObj X Y) = 0 := by
    rw [extDimS_univExtR X Y hX.1 hX.2.1, hX.2.2, mul_zero]
  have e1 := S.euler_pre (univExtRObj X Y)
  have e2 := S.euler_post Y
  have r1 := S.extDim1_pre_B (univExtRObj X Y)
  have r2 := S.extDim1_post_B Y
  have q1 : homDimS (X.pow (mR X Y)) (univExtRObj X Y) = 0 := by
    rw [homDimS_pow_left, h0, mul_zero]
  have q2 : extDimS (X.pow (mR X Y)) (univExtRObj X Y) = 0 := by
    rw [extDimS_pow_left, h1, mul_zero]
  have q3 : homDimS Y (X.pow (mR X Y)) = 0 := by rw [homDimS_pow_right, hYX.1, mul_zero]
  have q4 : extDimS Y (X.pow (mR X Y)) = 0 := by rw [extDimS_pow_right, hYX.2, mul_zero]
  have := hY.2.2
  have hCC : homDimS (univExtRObj X Y) (univExtRObj X Y) = homDimS Y Y := by omega
  have eCC : extDimS (univExtRObj X Y) (univExtRObj X Y) = 0 := by omega
  have hdiv : EndDivS (univExtRObj X Y) := by
    refine endDivS_of_corr hY.2.1 (fun φ ψ => HomSpS.comp S.f ψ = HomSpS.comp φ S.f)
      (fun φ => S.homPost_f_surj_of Y q3 (HomSpS.comp φ S.f)) ?_ ?_ ?_
    · intro φ₁ φ₂ ψ₁ ψ₂ h₁ h₂
      simp only at h₁ h₂ ⊢
      rw [← HomSpS.comp_assoc, h₁, HomSpS.comp_assoc, h₂, ← HomSpS.comp_assoc]
    · intro φ h
      apply S.homPre_f_inj_of _ q1
      simp only at h
      rw [map_zero, homPreS_apply, ← h, HomSpS.comp_zero]
    · intro ψ h
      apply S.homPost_injective Y
      simp only at h
      rw [map_zero, homPostS_apply, h, HomSpS.zero_comp]
  exact ⟨h0, h1, dimv_ne_zero_of_homDimS_self (by rw [hCC]; exact Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hY.1)),
    hdiv, eCC⟩

/-- `R_B A`, mono case `0 → X → Y^m → C → 0`. -/
lemma rmono_spec (hh : homDimS X Y ≠ 0) (hm : ∀ i, Function.Injective ((univMapOutS X Y).1 i)) :
    homDimS (cokerRepS (univMapOutS X Y)) Y = 0 ∧ extDimS (cokerRepS (univMapOutS X Y)) Y = 0 ∧
      IsExcS (cokerRepS (univMapOutS X Y)) := by
  have hext : extDimS X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  let S := cokerSESS (univMapOutS X Y) hm
  have h0 : homDimS (cokerRepS (univMapOutS X Y)) Y = 0 := by
    rw [homDimS_eq_zero_iff]
    intro f
    apply S.homPre_injective Y
    apply (homPreS_univMapOutS_bijective X Y hY.1 hY.2.1).1
    rw [map_zero, map_zero]
    exact (S.exact_homPre Y).apply_apply_eq_zero f
  have e1 := S.euler_pre Y
  have p1 : homDimS (Y.pow (mOut X Y)) Y = homDimS X Y := by
    rw [homDimS_pow_left, homDimS_eq_mOut X Y hY.1 hY.2.1]
  have p2 : extDimS (Y.pow (mOut X Y)) Y = 0 := by rw [extDimS_pow_left, hY.2.2, mul_zero]
  have h1 : extDimS (cokerRepS (univMapOutS X Y)) Y = 0 := by omega
  have e2 := S.euler_pre X
  have e3 := S.euler_post (cokerRepS (univMapOutS X Y))
  have r1 := S.extDim1_post_C (cokerRepS (univMapOutS X Y))
  have q1 : homDimS (Y.pow (mOut X Y)) X = 0 := by rw [homDimS_pow_left, hYX.1, mul_zero]
  have q2 : extDimS (Y.pow (mOut X Y)) X = 0 := by rw [extDimS_pow_left, hYX.2, mul_zero]
  have q3 : homDimS (cokerRepS (univMapOutS X Y)) (Y.pow (mOut X Y)) = 0 := by
    rw [homDimS_pow_right, h0, mul_zero]
  have q4 : extDimS (cokerRepS (univMapOutS X Y)) (Y.pow (mOut X Y)) = 0 := by
    rw [extDimS_pow_right, h1, mul_zero]
  have := hX.2.2
  have hCC : homDimS (cokerRepS (univMapOutS X Y)) (cokerRepS (univMapOutS X Y)) = homDimS X X := by
    omega
  have eCC : extDimS (cokerRepS (univMapOutS X Y)) (cokerRepS (univMapOutS X Y)) = 0 := by omega
  have hdiv : EndDivS (cokerRepS (univMapOutS X Y)) := by
    refine endDivS_of_corr hX.2.1
      (fun φ ψ => extPreS X φ S.extClass = extPostS (cokerRepS (univMapOutS X Y)) ψ S.extClass)
      (fun φ => ?_) ?_ ?_ ?_
    · obtain ⟨ψ, hψ⟩ := S.connPre_surj_of X q2 (-(extPreS X φ S.extClass))
      exact ⟨ψ, (neg_inj.1 ((S.connPre_eq X ψ).symm.trans hψ)).symm⟩
    · intro φ₁ φ₂ ψ₁ ψ₂ h₁ h₂
      simp only at h₁ h₂ ⊢
      rw [extPreS_comp, LinearMap.comp_apply, h₁, extPostS_comp, LinearMap.comp_apply, ← h₂]
      exact LinearMap.congr_fun (extPreS_comp_extPost φ₂ ψ₁) S.extClass
    · intro φ h
      apply S.connPost_inj_of _ q3
      simp only at h
      rw [map_zero, S.connPost_eq, h, extPostS_zero, LinearMap.zero_apply]
    · intro ψ h
      apply S.connPre_inj_of X q1
      simp only at h
      rw [map_zero, S.connPre_eq, ← h, extPreS_zero, LinearMap.zero_apply, neg_zero]
  exact ⟨h0, h1, dimv_ne_zero_of_homDimS_self (by rw [hCC]; exact Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hX.1)),
    hdiv, eCC⟩

/-- `R_B A`, epi case `0 → K → X → Y^m → 0`. -/
lemma repi_spec (hh : homDimS X Y ≠ 0) (he : ∀ i, Function.Surjective ((univMapOutS X Y).1 i)) :
    homDimS (kerRepS (univMapOutS X Y)) Y = 0 ∧ extDimS (kerRepS (univMapOutS X Y)) Y = 0 ∧
      IsExcS (kerRepS (univMapOutS X Y)) := by
  have hext : extDimS X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  let S := kerSESS (univMapOutS X Y) he
  have r1 := S.extDim1_pre_A Y
  have e1 := S.euler_pre Y
  have p1 : homDimS (Y.pow (mOut X Y)) Y = homDimS X Y := by
    rw [homDimS_pow_left, homDimS_eq_mOut X Y hY.1 hY.2.1]
  have p2 : extDimS (Y.pow (mOut X Y)) Y = 0 := by rw [extDimS_pow_left, hY.2.2, mul_zero]
  have h1 : extDimS (kerRepS (univMapOutS X Y)) Y = 0 := by omega
  have h0 : homDimS (kerRepS (univMapOutS X Y)) Y = 0 := by omega
  have e2 := S.euler_pre X
  have e3 := S.euler_post (kerRepS (univMapOutS X Y))
  have r2 := S.extDim1_post_A (kerRepS (univMapOutS X Y))
  have r3 := S.extDim1_pre_A X
  have q1 : homDimS (Y.pow (mOut X Y)) X = 0 := by rw [homDimS_pow_left, hYX.1, mul_zero]
  have q2 : extDimS (Y.pow (mOut X Y)) X = 0 := by rw [extDimS_pow_left, hYX.2, mul_zero]
  have q3 : homDimS (kerRepS (univMapOutS X Y)) (Y.pow (mOut X Y)) = 0 := by
    rw [homDimS_pow_right, h0, mul_zero]
  have q4 : extDimS (kerRepS (univMapOutS X Y)) (Y.pow (mOut X Y)) = 0 := by
    rw [extDimS_pow_right, h1, mul_zero]
  have := hX.2.2
  have hCC : homDimS (kerRepS (univMapOutS X Y)) (kerRepS (univMapOutS X Y)) = homDimS X X := by omega
  have eCC : extDimS (kerRepS (univMapOutS X Y)) (kerRepS (univMapOutS X Y)) = 0 := by omega
  have hdiv : EndDivS (kerRepS (univMapOutS X Y)) := by
    refine endDivS_of_corr hX.2.1 (fun φ ψ => HomSpS.comp ψ S.f = HomSpS.comp S.f φ)
      (fun φ => S.homPre_f_surj_of X q2 (HomSpS.comp S.f φ)) ?_ ?_ ?_
    · intro φ₁ φ₂ ψ₁ ψ₂ h₁ h₂
      simp only at h₁ h₂ ⊢
      rw [HomSpS.comp_assoc, h₂, ← HomSpS.comp_assoc, h₁, HomSpS.comp_assoc]
    · intro φ h
      apply S.homPost_injective
      simp only at h
      rw [map_zero, homPostS_apply, ← h, HomSpS.zero_comp]
    · intro ψ h
      apply S.homPre_f_inj_of X q1
      simp only at h
      rw [map_zero, homPreS_apply, h, HomSpS.comp_zero]
  exact ⟨h0, h1, dimv_ne_zero_of_homDimS_self (by rw [hCC]; exact Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hX.1)),
    hdiv, eCC⟩

/-- `R_B A`, extension case `0 → Y^m → U → X → 0`. -/
lemma rext_spec (hh : homDimS X Y = 0) :
    homDimS (univExtLObj X Y) Y = 0 ∧ extDimS (univExtLObj X Y) Y = 0 ∧
      IsExcS (univExtLObj X Y) := by
  let S := univExtL X Y
  have h0 : homDimS (univExtLObj X Y) Y = 0 := by rw [homDimS_univExtL, hh]
  have h1 : extDimS (univExtLObj X Y) Y = 0 := by
    rw [extDimS_univExtL X Y hY.1 hY.2.1, hY.2.2, mul_zero]
  have e1 := S.euler_post (univExtLObj X Y)
  have e2 := S.euler_pre X
  have r1 := S.extDim1_post_B (univExtLObj X Y)
  have r2 := S.extDim1_pre_B X
  have q1 : homDimS (univExtLObj X Y) (Y.pow (mL X Y)) = 0 := by
    rw [homDimS_pow_right, h0, mul_zero]
  have q2 : extDimS (univExtLObj X Y) (Y.pow (mL X Y)) = 0 := by
    rw [extDimS_pow_right, h1, mul_zero]
  have q3 : homDimS (Y.pow (mL X Y)) X = 0 := by rw [homDimS_pow_left, hYX.1, mul_zero]
  have q4 : extDimS (Y.pow (mL X Y)) X = 0 := by rw [extDimS_pow_left, hYX.2, mul_zero]
  have := hX.2.2
  have hCC : homDimS (univExtLObj X Y) (univExtLObj X Y) = homDimS X X := by omega
  have eCC : extDimS (univExtLObj X Y) (univExtLObj X Y) = 0 := by omega
  have hdiv : EndDivS (univExtLObj X Y) := by
    refine endDivS_of_corr hX.2.1 (fun φ ψ => HomSpS.comp ψ S.g = HomSpS.comp S.g φ)
      (fun φ => S.homPre_g_surj_of X q3 (HomSpS.comp S.g φ)) ?_ ?_ ?_
    · intro φ₁ φ₂ ψ₁ ψ₂ h₁ h₂
      simp only at h₁ h₂ ⊢
      rw [HomSpS.comp_assoc, h₂, ← HomSpS.comp_assoc, h₁, HomSpS.comp_assoc]
    · intro φ h
      apply S.homPost_g_inj_of _ q1
      simp only at h
      rw [map_zero, homPostS_apply, ← h, HomSpS.zero_comp]
    · intro ψ h
      apply S.homPre_injective X
      simp only at h
      rw [map_zero, homPreS_apply, h, HomSpS.comp_zero]
  exact ⟨h0, h1, dimv_ne_zero_of_homDimS_self (by rw [hCC]; exact Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hX.1)),
    hdiv, eCC⟩

end ModuleCases

/-! ### Classes -/

section Classes

lemma neg_one_pow_natAbs_sub_one (s : ℤ) :
    (-1 : ℤ) ^ (s - 1).natAbs = -(-1 : ℤ) ^ s.natAbs := by
  have := neg_one_pow_natAbs_add_one (s - 1)
  rw [sub_add_cancel] at this
  rw [this, neg_neg]

lemma neg_one_pow_natAbs_mul_self (s : ℤ) : (-1 : ℤ) ^ s.natAbs * (-1 : ℤ) ^ s.natAbs = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

variable (S) in
/-- The standing hypotheses of the species port: `S` realizes the upper labelled skew-symmetrizable `B⁰`
(symmetrizer `d`). -/
def RealS (d : Fin n → ℤ) (B0 : Mat n) : Prop :=
  SignCohSym.IsSymz d B0 ∧ UpperLabelled B0 ∧ Realizes S d B0

/-- The symmetrized form on classes of shifted objects:
`([A], [B]) = (-1)^{a+b} (χ(X, Y) + χ(Y, X))`. -/
lemma bil_symz_cls (hR : RealS S d B0) (A B : SRepS S) :
    bil (symz d B0) A.cls B.cls = (-1 : ℤ) ^ A.s.natAbs * (-1 : ℤ) ^ B.s.natAbs *
      (((homDimS A.X B.X : ℤ) - extDimS A.X B.X) + ((homDimS B.X A.X : ℤ) - extDimS B.X A.X)) := by
  rw [eulerS hR.1 hR.2.1 hR.2.2, eulerS hR.1 hR.2.1 hR.2.2, symz_eq_companionS_add hR.1 hR.2.1]
  have e : A.X.dimv ⬝ᵥ ((companionS d B0)ᵀ *ᵥ B.X.dimv) =
      B.X.dimv ⬝ᵥ (companionS d B0 *ᵥ A.X.dimv) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [bil, SRepS.cls, add_mulVec, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, e]
  ring

/-- The Euler form on classes of shifted objects: `χ([A], [B]) = (-1)^{a+b} χ(X, Y)`. -/
lemma bil_companionS_cls (hR : RealS S d B0) (A B : SRepS S) :
    bil (companionS d B0) A.cls B.cls = (-1 : ℤ) ^ A.s.natAbs * (-1 : ℤ) ^ B.s.natAbs *
      ((homDimS A.X B.X : ℤ) - extDimS A.X B.X) := by
  rw [eulerS hR.1 hR.2.1 hR.2.2]
  simp only [bil, SRepS.cls, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The length of the class of an exceptional object is `dim End X`. -/
lemma rootLen_cls (hR : RealS S d B0) {A : SRepS S} (hA : IsExcS A.X) :
    rootLen d B0 A.cls = homDimS A.X A.X := by
  rw [rootLen, bil_symz_cls hR, hA.2.2, neg_one_pow_natAbs_mul_self]
  omega

/-- `dim End X` divides `([X], e_j)`. -/
lemma dvd_vecMul_symz_cls (hR : RealS S d B0) {A : SRepS S} (hA : IsExcS A.X) (j : Fin n) :
    (homDimS A.X A.X : ℤ) ∣ (A.cls ᵥ* symz d B0) j := by
  rw [vecMul_symz_apply]
  have hT : (⟨simpleRepS S j, 0⟩ : SRepS S).cls = simple j := by
    simp [SRepS.cls, dimv_simpleRepS]
  rw [← hT, bil_symz_cls hR]
  refine Dvd.dvd.mul_left ?_ _
  have h1 := homDimS_eq_mIn A.X (simpleRepS S j) hA.1 hA.2.1
  have h2 := extDimS_eq_mR A.X (simpleRepS S j) hA.1 hA.2.1
  have h3 := homDimS_eq_mOut (simpleRepS S j) A.X hA.1 hA.2.1
  have h4 := extDimS_eq_mL (simpleRepS S j) A.X hA.1 hA.2.1
  simp only at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  exact ⟨(mIn A.X (simpleRepS S j) : ℤ) - mR A.X (simpleRepS S j) + mOut (simpleRepS S j) A.X -
    mL (simpleRepS S j) A.X, by push_cast; ring⟩

/-- The reflection in the class of an exceptional object (with its coroot `d([X])⁻¹ ([X], -)`). -/
lemma reflMatS_cls (hR : RealS S d B0) {A : SRepS S} (hA : IsExcS A.X) (x : Vec n) :
    reflMatS d B0 A.cls *ᵥ x = x - (bil (symz d B0) A.cls x / homDimS A.X A.X) • A.cls := by
  have hpos : rootLen d B0 A.cls ≠ 0 := by
    rw [rootLen_cls hR hA]; exact_mod_cast Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hA.1)
  rw [reflMatS_mulVec_of_dvd hpos (fun j => by rw [rootLen_cls hR hA]; exact dvd_vecMul_symz_cls hR hA j),
    rootLen_cls hR hA]

/-- Class formula from a triangle `A'^p[t] → B → L` with `p (-1)^t dim End A = (-1)^b χ(A, B)`. -/
lemma cls_of_tri_left (hR : RealS S d B0) {A B L : SRepS S} {p : ℕ} {t : ℤ} (hA : IsExcS A.X)
    (hBA : homDimS B.X A.X = 0 ∧ extDimS B.X A.X = 0)
    (htri : IsTriS ⟨A.X.pow p, t⟩ B L)
    (hpt : (p : ℤ) * (-1 : ℤ) ^ t.natAbs * homDimS A.X A.X =
      (-1 : ℤ) ^ B.s.natAbs * ((homDimS A.X B.X : ℤ) - extDimS A.X B.X)) :
    L.cls = reflMatS d B0 A.cls *ᵥ B.cls := by
  have hc := htri.cls
  rw [SRepS.cls_pow] at hc
  have sq := neg_one_pow_natAbs_mul_self A.s
  have sqB := neg_one_pow_natAbs_mul_self B.s
  have hh0 : (homDimS A.X A.X : ℤ) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hA.1)
  have hq : bil (symz d B0) A.cls B.cls / homDimS A.X A.X =
      (-1 : ℤ) ^ A.s.natAbs * p * (-1 : ℤ) ^ t.natAbs := by
    rw [bil_symz_cls hR, hBA.1, hBA.2]
    rw [show (-1 : ℤ) ^ A.s.natAbs * (-1 : ℤ) ^ B.s.natAbs *
        (((homDimS A.X B.X : ℤ) - extDimS A.X B.X) + (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) =
        ((-1 : ℤ) ^ A.s.natAbs * p * (-1 : ℤ) ^ t.natAbs) * homDimS A.X A.X by
      linear_combination (-1 : ℤ) ^ A.s.natAbs * hpt.symm]
    exact Int.mul_ediv_cancel _ hh0
  rw [reflMatS_cls hR hA, hq]
  ext i
  have hci := congrFun hc i
  simp only [SRepS.cls, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
  simp only [SRepS.cls, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -hci + (p : ℤ) * (-1 : ℤ) ^ t.natAbs * A.X.dimv i * sq

/-- Class formula from a triangle `R → A → B'^p[t]` with `p (-1)^t dim End B = (-1)^a χ(A, B)`. -/
lemma cls_of_tri_right (hR : RealS S d B0) {A B R : SRepS S} {p : ℕ} {t : ℤ} (hB : IsExcS B.X)
    (hBA : homDimS B.X A.X = 0 ∧ extDimS B.X A.X = 0)
    (htri : IsTriS R A ⟨B.X.pow p, t⟩)
    (hpt : (p : ℤ) * (-1 : ℤ) ^ t.natAbs * homDimS B.X B.X =
      (-1 : ℤ) ^ A.s.natAbs * ((homDimS A.X B.X : ℤ) - extDimS A.X B.X)) :
    R.cls = reflMatS d B0 B.cls *ᵥ A.cls := by
  have hc := htri.cls
  rw [SRepS.cls_pow] at hc
  have sq := neg_one_pow_natAbs_mul_self B.s
  have hh0 : (homDimS B.X B.X : ℤ) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (one_le_homDimS_self hB.1)
  have hq : bil (symz d B0) B.cls A.cls / homDimS B.X B.X =
      (-1 : ℤ) ^ B.s.natAbs * p * (-1 : ℤ) ^ t.natAbs := by
    rw [bil_symz_cls hR, hBA.1, hBA.2]
    rw [show (-1 : ℤ) ^ B.s.natAbs * (-1 : ℤ) ^ A.s.natAbs *
        ((((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) + ((homDimS A.X B.X : ℤ) - extDimS A.X B.X)) =
        ((-1 : ℤ) ^ B.s.natAbs * p * (-1 : ℤ) ^ t.natAbs) * homDimS B.X B.X by
      linear_combination (-1 : ℤ) ^ B.s.natAbs * hpt.symm]
    exact Int.mul_ediv_cancel _ hh0
  rw [reflMatS_cls hR hB, hq]
  ext i
  have hci := congrFun hc i
  simp only [SRepS.cls, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
  simp only [SRepS.cls, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -hci + (p : ℤ) * (-1 : ℤ) ^ t.natAbs * B.X.dimv i * sq

end Classes

/-! ### `lmutD_spec`, `rmutD_spec` -/

section Spec

variable {A B : SRepS S}

/-- Module form of the vanishing part of `lmutD_spec`. -/
theorem lmutD_mod (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    IsExcS (lmutD A B).X ∧ homDimS A.X (lmutD A B).X = 0 ∧ extDimS A.X (lmutD A B).X = 0 := by
  have hBA := (SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDimS A.X B.X = 0
  · by_cases he : extDimS A.X B.X = 0
    · rw [lmutD_of_zero hh he]
      exact ⟨hp.2.1, hh, he⟩
    · rw [lmutD_of_ext hh he]
      obtain ⟨h0, h1, h2⟩ := lext_spec hp.1 hp.2.1 hBA hh
      exact ⟨h2, h0, h1⟩
  · by_cases hm : ∀ i, Function.Injective ((univMapInS A.X B.X).1 i)
    · rw [lmutD_of_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := lmono_spec hp.1 hp.2.1 hBA hh hm
      exact ⟨h2, h0, h1⟩
    · have he := (univMapInS_mono_or_epi hp.2.1 hBA).resolve_left hm
      rw [lmutD_of_not_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := lepi_spec hp.1 hp.2.1 hBA hh he
      exact ⟨h2, h0, h1⟩

/-- `L_A B` is exceptional. -/
theorem lmutD_isExc (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) : IsExcS (lmutD A B).X :=
  (lmutD_mod hp).1

/-- `(L_A B, A)` is an exceptional pair: `Ext^•(A, L_A B) = 0`. -/
theorem ext_lmutD_eq_zero (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    ∀ r, A.ext (lmutD A B) r = 0 :=
  (SRepS.forall_ext_eq_zero_iff _ _).2 (lmutD_mod hp).2

/-- [ST, L 4.3] for `L_A B`: `[L_A B] = s_{[A]} [B]`. -/
theorem lmutD_cls (hR : RealS S d B0)
    (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    (lmutD A B).cls = reflMatS d B0 A.cls *ᵥ B.cls := by
  have hBA := (SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2
  refine cls_of_tri_left hR hp.1 hBA (lmutD_tri hp) ?_
  have L41 := hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1 hBA
  simp only [pairMultL, pairDeg]
  by_cases hh : homDimS A.X B.X = 0
  · by_cases he : extDimS A.X B.X = 0
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), mR_eq_zero_of he, he, hh]
      simp
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he, neg_one_pow_natAbs_sub_one, hh,
        extDimS_eq_mR A.X B.X hp.1.1 hp.1.2.1]
      push_cast; ring
  · have he : extDimS A.X B.X = 0 := L41.resolve_left hh
    rw [if_pos hh, if_pos hh, sub_zero, he, homDimS_eq_mIn A.X B.X hp.1.1 hp.1.2.1]
    push_cast; ring

/-- **`lmutD_spec`** ([ST, §4.1, L 4.3]): for an exceptional pair `(A, B)`, `(L_A B, A)` is an
exceptional pair and `[L_A B] = s_{[A]} [B]`. -/
theorem lmutD_spec (hR : RealS S d B0)
    (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    IsExcS (lmutD A B).X ∧ (∀ r, A.ext (lmutD A B) r = 0) ∧
      (lmutD A B).cls = reflMatS d B0 A.cls *ᵥ B.cls :=
  ⟨lmutD_isExc hp, ext_lmutD_eq_zero hp, lmutD_cls hR hp⟩

/-- Module form of the vanishing part of `rmutD_spec`. -/
theorem rmutD_mod (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    IsExcS (rmutD A B).X ∧ homDimS (rmutD A B).X B.X = 0 ∧ extDimS (rmutD A B).X B.X = 0 := by
  have hBA := (SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDimS A.X B.X = 0
  · by_cases he : extDimS A.X B.X = 0
    · rw [rmutD_of_zero hh he]
      exact ⟨hp.1, hh, he⟩
    · rw [rmutD_of_ext hh he]
      obtain ⟨h0, h1, h2⟩ := rext_spec hp.1 hp.2.1 hBA hh
      exact ⟨h2, h0, h1⟩
  · by_cases hm : ∀ i, Function.Injective ((univMapOutS A.X B.X).1 i)
    · rw [rmutD_of_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := rmono_spec hp.1 hp.2.1 hBA hh hm
      exact ⟨h2, h0, h1⟩
    · have he := (univMapOutS_mono_or_epi hp.1 hBA).resolve_left hm
      rw [rmutD_of_not_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := repi_spec hp.1 hp.2.1 hBA hh he
      exact ⟨h2, h0, h1⟩

/-- `R_B A` is exceptional. -/
theorem rmutD_isExc (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) : IsExcS (rmutD A B).X :=
  (rmutD_mod hp).1

/-- `(B, R_B A)` is an exceptional pair: `Ext^•(R_B A, B) = 0`. -/
theorem ext_rmutD_eq_zero (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    ∀ r, (rmutD A B).ext B r = 0 :=
  (SRepS.forall_ext_eq_zero_iff _ _).2 (rmutD_mod hp).2

/-- [ST, L 4.3] for `R_B A`: `[R_B A] = s_{[B]} [A]`. -/
theorem rmutD_cls (hR : RealS S d B0)
    (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    (rmutD A B).cls = reflMatS d B0 B.cls *ᵥ A.cls := by
  have hBA := (SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2
  refine cls_of_tri_right hR hp.2.1 hBA (rmutD_tri hp) ?_
  have L41 := hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1 hBA
  simp only [pairMultR, pairDeg]
  by_cases hh : homDimS A.X B.X = 0
  · by_cases he : extDimS A.X B.X = 0
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), mL_eq_zero_of he, he, hh]
      simp
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he, neg_one_pow_natAbs_add_one, hh,
        extDimS_eq_mL A.X B.X hp.2.1.1 hp.2.1.2.1]
      push_cast; ring
  · have he : extDimS A.X B.X = 0 := L41.resolve_left hh
    rw [if_pos hh, if_pos hh, add_zero, he, homDimS_eq_mOut A.X B.X hp.2.1.1 hp.2.1.2.1]
    push_cast; ring

/-- **`rmutD_spec`** ([ST, §4.1, L 4.3]): for an exceptional pair `(A, B)`, `(B, R_B A)` is an
exceptional pair and `[R_B A] = s_{[B]} [A]`. -/
theorem rmutD_spec (hR : RealS S d B0)
    (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0) :
    IsExcS (rmutD A B).X ∧ (∀ r, (rmutD A B).ext B r = 0) ∧
      (rmutD A B).cls = reflMatS d B0 B.cls *ᵥ A.cls :=
  ⟨rmutD_isExc hp, ext_rmutD_eq_zero hp, rmutD_cls hR hp⟩

/-- In the extension case the shift of `L_A B` is that of `B`. -/
theorem lmutD_s_of_ext (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0)
    (he : extDimS A.X B.X ≠ 0) : (lmutD A B).s = B.s := by
  have hh := (hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1
    ((SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2)).resolve_right he
  rw [lmutD_of_ext hh he]

/-- In the extension case the shift of `R_B A` is that of `A`. -/
theorem rmutD_s_of_ext (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0)
    (he : extDimS A.X B.X ≠ 0) : (rmutD A B).s = A.s := by
  have hh := (hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1
    ((SRepS.forall_ext_eq_zero_iff B A).1 hp.2.2)).resolve_right he
  rw [rmutD_of_ext hh he]

end Spec

/-! ### [ST, L 4.7]: vanishing passes to the mutated object

[ST] state: if `Ext^r(W, A) = Ext^r(W, B) = 0` then `Ext^r(W, L_A B) = 0`. The triangle
`A[-κ]^h → B → L_A B → A[1-κ]^h` only gives this with `Ext^{r+1-κ}(W, A)` in place of
`Ext^r(W, A)`, i.e. [ST]'s statement is right for `κ = 1`, the only case used in [ST, L 4.18]
(`J_2`). We prove the general form and the `κ = 1` form (`_of_one`). The position of `W` in the
sequence plays no role. -/

section Vanishing

variable {A B W : SRepS S} (hp : IsExcS A.X ∧ IsExcS B.X ∧ ∀ r, B.ext A r = 0)
include hp

/-- `Ext^r(W, L_A B) = 0` if `Ext^r(W, B) = 0` and `Ext^{r+1-κ}(W, A) = 0`. -/
theorem ext_lmutD_right_eq_zero {r : ℤ} (hA : ∀ κ, A.ext B κ ≠ 0 → W.ext A (r + 1 - κ) = 0)
    (hB : W.ext B r = 0) : W.ext (lmutD A B) r = 0 := by
  have h3 := ((lmutD_tri hp).ext_left W r).2.2
  rw [ext_lmutSrc_right] at h3
  by_cases hm : pairMultL A.X B.X = 0
  · rw [hm, zero_mul] at h3
    omega
  · rw [hA (A.deg B) (SRepS.ext_deg_ne_zero_of_L hm), mul_zero] at h3
    omega

/-- `Ext^r(L_A B, W) = 0` if `Ext^r(B, W) = 0` and `Ext^{r-1+κ}(A, W) = 0`. -/
theorem ext_lmutD_left_eq_zero {r : ℤ} (hA : ∀ κ, A.ext B κ ≠ 0 → A.ext W (r - 1 + κ) = 0)
    (hB : B.ext W r = 0) : (lmutD A B).ext W r = 0 := by
  have h3 := ((lmutD_tri hp).ext_right W r).2.2
  rw [ext_lmutSrc_left] at h3
  by_cases hm : pairMultL A.X B.X = 0
  · rw [hm, zero_mul] at h3
    omega
  · rw [hA (A.deg B) (SRepS.ext_deg_ne_zero_of_L hm), mul_zero] at h3
    omega

/-- `Ext^r(W, R_B A) = 0` if `Ext^r(W, A) = 0` and `Ext^{r-1+κ}(W, B) = 0`. -/
theorem ext_rmutD_right_eq_zero {r : ℤ} (hA : W.ext A r = 0)
    (hB : ∀ κ, A.ext B κ ≠ 0 → W.ext B (r - 1 + κ) = 0) : W.ext (rmutD A B) r = 0 := by
  have h2 := ((rmutD_tri hp).ext_left W r).2.1
  rw [ext_rmutTgt_right] at h2
  by_cases hm : pairMultR A.X B.X = 0
  · rw [hm, zero_mul] at h2
    omega
  · rw [hB (A.deg B) (SRepS.ext_deg_ne_zero_of_R hm), mul_zero] at h2
    omega

/-- `Ext^r(R_B A, W) = 0` if `Ext^r(A, W) = 0` and `Ext^{r+1-κ}(B, W) = 0`. -/
theorem ext_rmutD_left_eq_zero {r : ℤ} (hA : A.ext W r = 0)
    (hB : ∀ κ, A.ext B κ ≠ 0 → B.ext W (r + 1 - κ) = 0) : (rmutD A B).ext W r = 0 := by
  have h2 := ((rmutD_tri hp).ext_right W r).2.1
  rw [ext_rmutTgt_left] at h2
  by_cases hm : pairMultR A.X B.X = 0
  · rw [hm, zero_mul] at h2
    omega
  · rw [hB (A.deg B) (SRepS.ext_deg_ne_zero_of_R hm), mul_zero] at h2
    omega

/-- **[ST, L 4.7]** (second argument, `κ = 1`). -/
theorem ext_lmutD_right_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : W.ext A r = 0)
    (hB : W.ext B r = 0) : W.ext (lmutD A B) r = 0 :=
  ext_lmutD_right_eq_zero hp
    (fun κ hκ => by rw [SRepS.deg_unique hp hκ h1, add_sub_cancel_right]; exact hA) hB

/-- **[ST, L 4.7]** (first argument, `κ = 1`). -/
theorem ext_lmutD_left_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : A.ext W r = 0)
    (hB : B.ext W r = 0) : (lmutD A B).ext W r = 0 :=
  ext_lmutD_left_eq_zero hp
    (fun κ hκ => by rw [SRepS.deg_unique hp hκ h1, sub_add_cancel]; exact hA) hB

/-- **[ST, L 4.7]** for `R` (second argument, `κ = 1`). -/
theorem ext_rmutD_right_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : W.ext A r = 0)
    (hB : W.ext B r = 0) : W.ext (rmutD A B) r = 0 :=
  ext_rmutD_right_eq_zero hp hA
    (fun κ hκ => by rw [SRepS.deg_unique hp hκ h1, sub_add_cancel]; exact hB)

/-- **[ST, L 4.7]** for `R` (first argument, `κ = 1`). -/
theorem ext_rmutD_left_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : A.ext W r = 0)
    (hB : B.ext W r = 0) : (rmutD A B).ext W r = 0 :=
  ext_rmutD_left_eq_zero hp hA
    (fun κ hκ => by rw [SRepS.deg_unique hp hκ h1, add_sub_cancel_right]; exact hB)

/-- `Ext^•(W, A) = Ext^•(W, B) = 0` gives `Ext^•(W, L_A B) = 0`. -/
theorem ext_lmutD_right_eq_zero_of_forall (hA : ∀ r, W.ext A r = 0) (hB : ∀ r, W.ext B r = 0) :
    ∀ r, W.ext (lmutD A B) r = 0 :=
  fun r => ext_lmutD_right_eq_zero hp (fun _ _ => hA _) (hB r)

/-- `Ext^•(A, W) = Ext^•(B, W) = 0` gives `Ext^•(L_A B, W) = 0`. -/
theorem ext_lmutD_left_eq_zero_of_forall (hA : ∀ r, A.ext W r = 0) (hB : ∀ r, B.ext W r = 0) :
    ∀ r, (lmutD A B).ext W r = 0 :=
  fun r => ext_lmutD_left_eq_zero hp (fun _ _ => hA _) (hB r)

/-- `Ext^•(W, A) = Ext^•(W, B) = 0` gives `Ext^•(W, R_B A) = 0`. -/
theorem ext_rmutD_right_eq_zero_of_forall (hA : ∀ r, W.ext A r = 0) (hB : ∀ r, W.ext B r = 0) :
    ∀ r, W.ext (rmutD A B) r = 0 :=
  fun r => ext_rmutD_right_eq_zero hp (hA r) (fun _ _ => hB _)

/-- `Ext^•(A, W) = Ext^•(B, W) = 0` gives `Ext^•(R_B A, W) = 0`. -/
theorem ext_rmutD_left_eq_zero_of_forall (hA : ∀ r, A.ext W r = 0) (hB : ∀ r, B.ext W r = 0) :
    ∀ r, (rmutD A B).ext W r = 0 :=
  fun r => ext_rmutD_left_eq_zero hp (hA r) (fun _ _ => hB _)

/-- `Ext^r(L_A B, A) = 0` unless `r = 1 - κ` (for `κ = 1`: only `Hom(L_A B, A)` survives). -/
theorem ext_lmutD_self_eq_zero {r : ℤ} (hr : ∀ κ, A.ext B κ ≠ 0 → r + κ ≠ 1) :
    (lmutD A B).ext A r = 0 := by
  have h3 := ((lmutD_tri hp).ext_right A r).2.2
  rw [ext_lmutSrc_left, hp.2.2 r] at h3
  by_cases hm : pairMultL A.X B.X = 0
  · rw [hm, zero_mul] at h3
    omega
  · have := hr (A.deg B) (SRepS.ext_deg_ne_zero_of_L hm)
    have h0 := SRepS.ext_self_eq_zero hp.1 (r := r - 1 + A.deg B) (by omega)
    rw [h0, mul_zero] at h3
    omega

/-- `Ext^r(B, R_B A) = 0` unless `r = 1 - κ` (for `κ = 1`: only `Hom(B, R_B A)` survives). -/
theorem ext_rmutD_self_eq_zero {r : ℤ} (hr : ∀ κ, A.ext B κ ≠ 0 → r + κ ≠ 1) :
    B.ext (rmutD A B) r = 0 := by
  have h2 := ((rmutD_tri hp).ext_left B r).2.1
  rw [ext_rmutTgt_right, hp.2.2 r] at h2
  by_cases hm : pairMultR A.X B.X = 0
  · rw [hm, zero_mul] at h2
    omega
  · have := hr (A.deg B) (SRepS.ext_deg_ne_zero_of_R hm)
    have h0 := SRepS.ext_self_eq_zero hp.2.1 (r := r - 1 + A.deg B) (by omega)
    rw [h0, mul_zero] at h2
    omega

end Vanishing

/-! ### [ST, L 4.6]: braiding preserves `Ext` (both directions) -/

section Braid

/-- **[ST, L 4.6]**, `L`-version (the form used in [ST, L 4.18], case 3a): passing `X` over `A`
and `B` preserves `Ext^r(A, B)`. Only needs `(X, A)`, `(X, B)` exceptional pairs. -/
theorem ext_lmutD_lmutD_of {X A B : SRepS S} (hXA : IsExcS X.X ∧ IsExcS A.X ∧ ∀ r, A.ext X r = 0)
    (hXB : IsExcS X.X ∧ IsExcS B.X ∧ ∀ r, B.ext X r = 0) (r : ℤ) :
    (lmutD X A).ext (lmutD X B) r = A.ext B r := by
  have hW := ext_lmutD_eq_zero hXB
  have t1 := (lmutD_tri hXA).ext_right (lmutD X B) r
  have t2 := (lmutD_tri hXB).ext_left A r
  have a1 : (lmutSrc X A).ext (lmutD X B) r = 0 := by rw [ext_lmutSrc_left, hW, mul_zero]
  have a2 : (lmutSrc X A).ext (lmutD X B) (r - 1) = 0 := by rw [ext_lmutSrc_left, hW, mul_zero]
  have a3 : A.ext (lmutSrc X B) r = 0 := by rw [ext_lmutSrc_right, hXA.2.2, mul_zero]
  have a4 : A.ext (lmutSrc X B) (r + 1) = 0 := by rw [ext_lmutSrc_right, hXA.2.2, mul_zero]
  omega

/-- **[ST, L 4.6]**, `L`-version: for an exceptional sequence `(X, A, B)`,
`Ext^r(L_X A, L_X B) = Ext^r(A, B)`. -/
theorem ext_lmutD_lmutD {X A B : SRepS S} (h : IsExcSeqS ![X, A, B]) (r : ℤ) :
    (lmutD X A).ext (lmutD X B) r = A.ext B r := by
  have h01 : ∀ r, A.ext X r = 0 := h.ext_eq_zero (show (0 : Fin 3) < 1 by decide)
  have h02 : ∀ r, B.ext X r = 0 := h.ext_eq_zero (show (0 : Fin 3) < 2 by decide)
  have e0 : IsExcS X.X := h.1 0
  have e1 : IsExcS A.X := h.1 1
  have e2 : IsExcS B.X := h.1 2
  exact ext_lmutD_lmutD_of ⟨e0, e1, h01⟩ ⟨e0, e2, h02⟩ r

/-- **[ST, L 4.6]**, `R`-version ([ST]'s own form, `μ_1 μ_2`; used in [ST, L 4.18], case 3b):
passing `X` to the left over `A` and `B` preserves `Ext^r(A, B)`. -/
theorem ext_rmutD_rmutD_of {A B X : SRepS S} (hAX : IsExcS A.X ∧ IsExcS X.X ∧ ∀ r, X.ext A r = 0)
    (hBX : IsExcS B.X ∧ IsExcS X.X ∧ ∀ r, X.ext B r = 0) (r : ℤ) :
    (rmutD A X).ext (rmutD B X) r = A.ext B r := by
  have hW := ext_rmutD_eq_zero hAX
  have t1 := (rmutD_tri hAX).ext_right B r
  have t2 := (rmutD_tri hBX).ext_left (rmutD A X) r
  have a1 : (rmutD A X).ext (rmutTgt B X) r = 0 := by rw [ext_rmutTgt_right, hW, mul_zero]
  have a2 : (rmutD A X).ext (rmutTgt B X) (r - 1) = 0 := by rw [ext_rmutTgt_right, hW, mul_zero]
  have a3 : (rmutTgt A X).ext B r = 0 := by rw [ext_rmutTgt_left, hBX.2.2, mul_zero]
  have a4 : (rmutTgt A X).ext B (r + 1) = 0 := by rw [ext_rmutTgt_left, hBX.2.2, mul_zero]
  omega

/-- **[ST, L 4.6]**: for an exceptional sequence `(A, B, X)`,
`Ext^r(R_X A, R_X B) = Ext^r(A, B)`. -/
theorem ext_rmutD_rmutD {A B X : SRepS S} (h : IsExcSeqS ![A, B, X]) (r : ℤ) :
    (rmutD A X).ext (rmutD B X) r = A.ext B r := by
  have h02 : ∀ r, X.ext A r = 0 := h.ext_eq_zero (show (0 : Fin 3) < 2 by decide)
  have h12 : ∀ r, X.ext B r = 0 := h.ext_eq_zero (show (1 : Fin 3) < 2 by decide)
  have e0 : IsExcS A.X := h.1 0
  have e1 : IsExcS B.X := h.1 1
  have e2 : IsExcS X.X := h.1 2
  exact ext_rmutD_rmutD_of ⟨e0, e2, h02⟩ ⟨e1, e2, h12⟩ r

end Braid

/-! ### Mutating an adjacent pair of an exceptional sequence -/

section Adjacent

variable {m : ℕ} {E : Fin m → SRepS S}

/-- **`IsExcSeqS.lmut_adj`**: replacing the adjacent terms `(E i, E j)` (`j = i + 1`) by
`(L_{E i} E j, E i)` gives an exceptional sequence ([ST]'s `μ_i^{-1}`). If `Ext^•(E i, E j) = 0`
this is a commutation (`lmutD_eq_self`). -/
theorem IsExcSeqS.lmut_adj (hE : IsExcSeqS E) {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    IsExcSeqS (fun c => if c = i then lmutD (E i) (E j) else if c = j then E i else E c) := by
  have hij' : i < j := Fin.lt_def.2 (by omega)
  have hp : IsExcS (E i).X ∧ IsExcS (E j).X ∧ ∀ r, (E j).ext (E i) r = 0 :=
    ⟨hE.1 i, hE.1 j, hE.ext_eq_zero hij'⟩
  refine ⟨fun c => ?_, fun a b hab => ?_⟩
  · dsimp only
    split_ifs
    · exact lmutD_isExc hp
    · exact hE.1 i
    · exact hE.1 c
  · rw [← SRepS.forall_ext_eq_zero_iff]
    have hab' := Fin.lt_def.1 hab
    dsimp only
    by_cases hbi : b = i
    · have hbi' := congrArg Fin.val hbi
      have hai : a ≠ i := fun h => by have := congrArg Fin.val h; omega
      have haj : a ≠ j := fun h => by have := congrArg Fin.val h; omega
      simp only [if_pos hbi, if_neg hai, if_neg haj]
      exact ext_lmutD_left_eq_zero_of_forall hp (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
        (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
    have hbi' : (b : ℕ) ≠ i := fun h => hbi (Fin.ext h)
    by_cases hbj : b = j
    · have hbj' := congrArg Fin.val hbj
      simp only [if_neg hbi, if_pos hbj]
      by_cases hai : a = i
      · simp only [if_pos hai]
        exact ext_lmutD_eq_zero hp
      · have hai' : (a : ℕ) ≠ i := fun h => hai (Fin.ext h)
        have haj : a ≠ j := fun h => by have := congrArg Fin.val h; omega
        simp only [if_neg hai, if_neg haj]
        exact hE.ext_eq_zero (Fin.lt_def.2 (by omega))
    have hbj' : (b : ℕ) ≠ j := fun h => hbj (Fin.ext h)
    simp only [if_neg hbi, if_neg hbj]
    by_cases hai : a = i
    · have hai' := congrArg Fin.val hai
      simp only [if_pos hai]
      exact ext_lmutD_right_eq_zero_of_forall hp (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
        (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
    by_cases haj : a = j
    · have haj' := congrArg Fin.val haj
      simp only [if_neg hai, if_pos haj]
      exact hE.ext_eq_zero (Fin.lt_def.2 (by omega))
    simp only [if_neg hai, if_neg haj]
    exact hE.ext_eq_zero hab

/-- **`IsExcSeqS.rmut_adj`**: replacing the adjacent terms `(E i, E j)` (`j = i + 1`) by
`(E j, R_{E j} E i)` gives an exceptional sequence ([ST]'s `μ_i`). If `Ext^•(E i, E j) = 0`
this is a commutation (`rmutD_eq_self`). -/
theorem IsExcSeqS.rmut_adj (hE : IsExcSeqS E) {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    IsExcSeqS (fun c => if c = i then E j else if c = j then rmutD (E i) (E j) else E c) := by
  have hij' : i < j := Fin.lt_def.2 (by omega)
  have hp : IsExcS (E i).X ∧ IsExcS (E j).X ∧ ∀ r, (E j).ext (E i) r = 0 :=
    ⟨hE.1 i, hE.1 j, hE.ext_eq_zero hij'⟩
  refine ⟨fun c => ?_, fun a b hab => ?_⟩
  · dsimp only
    split_ifs
    · exact hE.1 j
    · exact rmutD_isExc hp
    · exact hE.1 c
  · rw [← SRepS.forall_ext_eq_zero_iff]
    have hab' := Fin.lt_def.1 hab
    dsimp only
    by_cases hbi : b = i
    · have hbi' := congrArg Fin.val hbi
      have hai : a ≠ i := fun h => by have := congrArg Fin.val h; omega
      have haj : a ≠ j := fun h => by have := congrArg Fin.val h; omega
      simp only [if_pos hbi, if_neg hai, if_neg haj]
      exact hE.ext_eq_zero (Fin.lt_def.2 (by omega))
    have hbi' : (b : ℕ) ≠ i := fun h => hbi (Fin.ext h)
    by_cases hbj : b = j
    · have hbj' := congrArg Fin.val hbj
      simp only [if_neg hbi, if_pos hbj]
      by_cases hai : a = i
      · simp only [if_pos hai]
        exact ext_rmutD_eq_zero hp
      · have hai' : (a : ℕ) ≠ i := fun h => hai (Fin.ext h)
        have haj : a ≠ j := fun h => by have := congrArg Fin.val h; omega
        simp only [if_neg hai, if_neg haj]
        exact ext_rmutD_left_eq_zero_of_forall hp (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
          (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
    have hbj' : (b : ℕ) ≠ j := fun h => hbj (Fin.ext h)
    simp only [if_neg hbi, if_neg hbj]
    by_cases hai : a = i
    · have hai' := congrArg Fin.val hai
      simp only [if_pos hai]
      exact hE.ext_eq_zero (Fin.lt_def.2 (by omega))
    by_cases haj : a = j
    · have haj' := congrArg Fin.val haj
      simp only [if_neg hai, if_pos haj]
      exact ext_rmutD_right_eq_zero_of_forall hp (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
        (hE.ext_eq_zero (Fin.lt_def.2 (by omega)))
    simp only [if_neg hai, if_neg haj]
    exact hE.ext_eq_zero hab

/-- `IsExcSeqS` only sees the underlying modules: shifts can be changed freely. -/
theorem IsExcSeqS.of_X_eq (hE : IsExcSeqS E) {F : Fin m → SRepS S} (h : ∀ c, (F c).X = (E c).X) :
    IsExcSeqS F :=
  ⟨fun c => h c ▸ hE.1 c, fun a b hab => by rw [h a, h b]; exact hE.2 a b hab⟩

/-- **Braiding a term to the right over a block** ([ST, L 4.18], step 2): if `F` agrees with `E`
outside `[p, q]`, `F q = E p`, and `F c = L_{E p} E (c + 1)` for `p ≤ c < q`, then `F` is
exceptional. (Terms with `Ext^•(E p, E d) = 0` are just commuted: `lmutD_eq_self`.) A matching
permutation is Mathlib's `Fin.cycleIcc p q` (`c ↦ c + 1` on `[p, q)`, `q ↦ p`). -/
theorem IsExcSeqS.lmut_block (hE : IsExcSeqS E) {p q : Fin m} (hpq : p ≤ q) {F : Fin m → SRepS S}
    (hout : ∀ c, c < p ∨ q < c → F c = E c) (hq : F q = E p)
    (hin : ∀ c d : Fin m, p ≤ c → c < q → (d : ℕ) = c + 1 → F c = lmutD (E p) (E d)) :
    IsExcSeqS F := by
  obtain ⟨t, ht⟩ : ∃ t, (q : ℕ) = p + t := ⟨q - p, by rw [Fin.le_def] at hpq; omega⟩
  induction t generalizing q F with
  | zero =>
    have hqp : q = p := Fin.ext (by omega)
    subst hqp
    have : F = E := by
      funext c
      by_cases hc : c = q
      · rw [hc, hq]
      · exact hout c (lt_or_gt_of_ne hc)
    rw [this]
    exact hE
  | succ t ih =>
    have hqm := q.isLt
    set q' : Fin m := ⟨p + t, by omega⟩ with hq'
    have hq'q : (q : ℕ) = q' + 1 := by simp only [q']; omega
    have hq'_ne : q' ≠ q := fun h => by have := congrArg Fin.val h; omega
    have hF' : IsExcSeqS (fun c => if c = q' then E p else if c = q then E q else F c) := by
      refine ih (q := q') (Fin.le_def.2 (by simp only [q']; omega)) (fun c hc => ?_) (by simp)
        (fun c d hc1 hc2 hd => ?_) (by simp only [q'])
      · have hq'v : (q' : ℕ) = p + t := rfl
        have hcq' : c ≠ q' := fun h => by
          rw [h, Fin.lt_def, Fin.lt_def] at hc; omega
        simp only [if_neg hcq']
        split_ifs with hcq
        · rw [hcq]
        · refine hout c ?_
          rcases hc with h | h
          · exact Or.inl h
          · right
            rw [Fin.lt_def] at h ⊢
            have : (c : ℕ) ≠ q := fun h' => hcq (Fin.ext h')
            simp only [q'] at h
            omega
      · have hcq' : c ≠ q' := ne_of_lt hc2
        have hcq : c ≠ q := fun h => by
          rw [h, Fin.lt_def] at hc2; simp only [q'] at hc2; omega
        simp only [if_neg hcq', if_neg hcq]
        exact hin c d hc1 (lt_trans hc2 (Fin.lt_def.2 (by omega))) hd
    have h := hF'.lmut_adj hq'q
    simp only [if_true, if_false, hq'_ne, hq'_ne.symm] at h
    convert h using 1
    funext c
    by_cases hc1 : c = q'
    · rw [if_pos hc1, hc1]
      exact hin q' q (Fin.le_def.2 (by simp only [q']; omega)) (Fin.lt_def.2 (by omega)) hq'q
    · rw [if_neg hc1]
      by_cases hc2 : c = q
      · rw [if_pos hc2, hc2, hq]
      · rw [if_neg hc2, if_neg hc1, if_neg hc2]

/-- **Braiding a term to the left over a block** ([ST, L 4.18], case 3b, step 2): if `F` agrees
with `E` outside `[p, q]`, `F p = E q`, and `F c = R_{E q} E (c - 1)` for `p < c ≤ q`, then `F` is
exceptional. A matching permutation is `(Fin.cycleIcc p q)⁻¹`. -/
theorem IsExcSeqS.rmut_block (hE : IsExcSeqS E) {p q : Fin m} (hpq : p ≤ q) {F : Fin m → SRepS S}
    (hout : ∀ c, c < p ∨ q < c → F c = E c) (hp : F p = E q)
    (hin : ∀ c d : Fin m, p < c → c ≤ q → (c : ℕ) = d + 1 → F c = rmutD (E d) (E q)) :
    IsExcSeqS F := by
  obtain ⟨t, ht⟩ : ∃ t, (q : ℕ) = p + t := ⟨q - p, by rw [Fin.le_def] at hpq; omega⟩
  induction t generalizing p F with
  | zero =>
    have hqp : p = q := Fin.ext (by omega)
    subst hqp
    have : F = E := by
      funext c
      by_cases hc : c = p
      · rw [hc, hp]
      · exact hout c (lt_or_gt_of_ne hc)
    rw [this]
    exact hE
  | succ t ih =>
    have hqm := q.isLt
    set p' : Fin m := ⟨p + 1, by omega⟩ with hp'
    have hpp' : (p' : ℕ) = p + 1 := rfl
    have hp_ne : p ≠ p' := fun h => by have := congrArg Fin.val h; omega
    have hF' : IsExcSeqS (fun c => if c = p then E p else if c = p' then E q else F c) := by
      refine ih (p := p') (Fin.le_def.2 (by omega)) (fun c hc => ?_) (by simp [hp_ne.symm])
        (fun c d hc1 hc2 hd => ?_) (by omega)
      · split_ifs with hcp hcp'
        · rw [hcp]
        · rw [hcp'] at hc
          rcases hc with h | h
          · exact absurd h (lt_irrefl _)
          · exact absurd (Fin.lt_def.1 h) (by omega)
        · refine hout c ?_
          rcases hc with h | h
          · left
            rw [Fin.lt_def] at h ⊢
            have : (c : ℕ) ≠ p := fun h' => hcp (Fin.ext h')
            omega
          · exact Or.inr h
      · have hcp : c ≠ p := fun h => by rw [h, Fin.lt_def] at hc1; omega
        have hcp' : c ≠ p' := ne_of_gt hc1
        simp only [if_neg hcp, if_neg hcp']
        exact hin c d (lt_trans (Fin.lt_def.2 (by omega)) hc1) hc2 hd
    have h := hF'.rmut_adj hpp'
    simp only [if_true, if_false, hp_ne, hp_ne.symm] at h
    convert h using 1
    funext c
    by_cases hc1 : c = p
    · rw [if_pos hc1, hc1, hp]
    · rw [if_neg hc1]
      by_cases hc2 : c = p'
      · rw [if_pos hc2, hc2]
        exact hin p' p (Fin.lt_def.2 (by omega)) (Fin.le_def.2 (by omega)) hpp'
      · rw [if_neg hc2, if_neg hc1, if_neg hc2]

end Adjacent

end QuiverMutation.Skew
