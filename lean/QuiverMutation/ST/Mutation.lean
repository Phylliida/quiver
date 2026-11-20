import QuiverMutation.ST.Ext1

/-!
# Mutation of exceptional pairs in shifted form (milestone M4)

[ST, §4.1, Lemmas 4.3, 4.6, 4.7]; [CB92, Lemmas 6, 8]; [HK, §4]; [BRT2, Lemma 3.3].

Let `(A, B)` be an exceptional pair of shifted objects: `A.X`, `B.X` exceptional and
`Ext^•(B, A) = 0`. By [ST, L 4.1] there is at most one degree `κ = A.deg B` with
`Ext^κ(A, B) ≠ 0`; let `h = dim Ext^κ(A, B)` (`pairMult A.X B.X`).

* `lmutD A B` (= `L_A B`, [ST]'s `μ_i^{-1}` applied to `(A, B)` gives `(lmutD A B, A)`) is the cone
  of the universal map `A[-κ]^h → B`. Triangle `lmutD_tri : IsTri (lmutSrc A B) B (lmutD A B)` with
  `lmutSrc A B = A[-κ]^h`.
* `rmutD A B` (= `R_B A`, [ST]'s `μ_i` applied to `(A, B)` gives `(B, rmutD A B)`) is the cocone of
  the universal map `A → B[κ]^h`. Triangle `rmutD_tri : IsTri (rmutD A B) A (rmutTgt A B)` with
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
fails, e.g. in type `A₃` with `A = S₁[-1]`, `B = S₂[-1]`, `C = S₃`, `r = 0`), `IsExcSeq.lmut_adj`,
`IsExcSeq.rmut_adj`, and the block versions `IsExcSeq.lmut_block`, `IsExcSeq.rmut_block` (one term
braided over a run of consecutive terms, as in [ST, L 4.18]).

Conventions: `SRep.ext A B r = dim Ext^r(A, B)`; an exceptional pair `(A, B)` means
`hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0`. Every statement about `lmutD A B` / `rmutD A B`
takes `hp` in this form.
-/

namespace QuiverMutation.ST

open Module Matrix

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Vanishing of all `Ext^r` between shifted objects -/

section Vanish

/-- All `Ext^r(A, B)` vanish iff `Hom` and `Ext¹` of the underlying modules vanish. -/
lemma SRep.forall_ext_eq_zero_iff (A B : SRep k B0) :
    (∀ r, A.ext B r = 0) ↔ homDim A.X B.X = 0 ∧ extDim1 A.X B.X = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h (A.s - B.s)
      rwa [SRep.ext_eq_homDim (by ring)] at this
    · have := h (A.s - B.s + 1)
      rwa [SRep.ext_eq_extDim1 (by ring)] at this
  · rintro ⟨h0, h1⟩ r
    simp only [SRep.ext]
    split_ifs <;> simp [h0, h1]

/-- `Ext^•(X^p[t], W) = 0` if `Ext^•(X[s], W) = 0`. -/
lemma SRep.forall_ext_pow_left_eq_zero {A W : SRep k B0} (h : ∀ r, A.ext W r = 0) (p : ℕ)
    (t : ℤ) : ∀ r, (⟨A.X.pow p, t⟩ : SRep k B0).ext W r = 0 := by
  rw [SRep.forall_ext_eq_zero_iff] at h ⊢
  simp only [homDim_pow_left, extDim1_pow_left, h.1, h.2, mul_zero, and_self]

/-- `Ext^•(W, X^p[t]) = 0` if `Ext^•(W, X[s]) = 0`. -/
lemma SRep.forall_ext_pow_right_eq_zero {W A : SRep k B0} (h : ∀ r, W.ext A r = 0) (p : ℕ)
    (t : ℤ) : ∀ r, W.ext (⟨A.X.pow p, t⟩ : SRep k B0) r = 0 := by
  rw [SRep.forall_ext_eq_zero_iff] at h ⊢
  simp only [homDim_pow_right, extDim1_pow_right, h.1, h.2, mul_zero, and_self]

/-- An exceptional object has no self-extensions in nonzero degrees. -/
lemma SRep.ext_self_eq_zero {A : SRep k B0} (hA : IsExc A.X) {r : ℤ} (hr : r ≠ 0) :
    A.ext A r = 0 := by
  simp only [SRep.ext]
  split_ifs with h0 h1
  · omega
  · exact hA.2
  · rfl

/-- Positions in an exceptional sequence: all `Ext^r` from a later to an earlier term vanish. -/
lemma IsExcSeq.ext_eq_zero {m : ℕ} {E : Fin m → SRep k B0} (hE : IsExcSeq E) {a b : Fin m}
    (hab : a < b) : ∀ r, (E b).ext (E a) r = 0 :=
  (SRep.forall_ext_eq_zero_iff _ _).2 (hE.2 a b hab)

end Vanish

/-! ### The degree `κ` of a pair ([ST, L 4.1] in degree form) -/

section Degree

/-- The module degree of a pair: `0` if `Hom ≠ 0`, `1` if `Hom = 0 ≠ Ext¹`, `0` if both vanish. -/
noncomputable def pairDeg (X Y : Rep k B0) : ℤ :=
  if homDim X Y ≠ 0 then 0 else if extDim1 X Y ≠ 0 then 1 else 0

/-- The multiplicity `h = dim Ext^κ` of a pair (`0` if `Ext^•` vanishes). -/
noncomputable def pairMult (X Y : Rep k B0) : ℕ :=
  if homDim X Y ≠ 0 then homDim X Y else extDim1 X Y

/-- The degree `κ` of the pair `(A, B)`: the unique `r` with `Ext^r(A, B) ≠ 0` if there is one
(`SRep.eq_deg_of_ext_ne_zero`); `A.ext B (A.deg B) = pairMult A.X B.X` always. -/
noncomputable def SRep.deg (A B : SRep k B0) : ℤ := A.s - B.s + pairDeg A.X B.X

lemma SRep.ext_deg (A B : SRep k B0) : A.ext B (A.deg B) = pairMult A.X B.X := by
  simp only [SRep.deg, pairDeg, pairMult]
  by_cases h0 : homDim A.X B.X = 0
  · by_cases h1 : extDim1 A.X B.X = 0
    · rw [if_neg (not_not.2 h0), if_neg (not_not.2 h1), if_neg (not_not.2 h0), h1]
      rw [SRep.ext_eq_homDim (by ring), h0]
    · rw [if_neg (not_not.2 h0), if_pos h1, if_neg (not_not.2 h0)]
      exact SRep.ext_eq_extDim1 (by ring)
  · rw [if_pos h0, if_pos h0]
    exact SRep.ext_eq_homDim (by ring)

/-- **[ST, L 4.1]** in degree form: for an exceptional pair `(A, B)`, `Ext^r(A, B) ≠ 0` forces
`r = A.deg B`. -/
theorem SRep.eq_deg_of_ext_ne_zero {A B : SRep k B0}
    (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) {r : ℤ} (h : A.ext B r ≠ 0) :
    r = A.deg B := by
  have L41 := hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1 ((SRep.forall_ext_eq_zero_iff B A).1 hp.2.2)
  simp only [SRep.deg, pairDeg]
  simp only [SRep.ext] at h
  split_ifs at h <;> split_ifs <;> omega

/-- **[ST, L 4.1]**: at most one degree `r` has `Ext^r(A, B) ≠ 0`. -/
theorem SRep.deg_unique {A B : SRep k B0} (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0)
    {r r' : ℤ} (h : A.ext B r ≠ 0) (h' : A.ext B r' ≠ 0) : r = r' :=
  (SRep.eq_deg_of_ext_ne_zero hp h).trans (SRep.eq_deg_of_ext_ne_zero hp h').symm

end Degree

/-! ### Trivial short exact sequences -/

section ZeroSES

/-- `0 → Y → Y` when `Z` vanishes at every vertex. -/
def sesZeroLeft (Z Y : Rep k B0) (hZ : ∀ i, Subsingleton (Z.V i)) : SES Z Y Y where
  f := 0
  g := HomSp.id Y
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
def sesZeroRight (Y Z : Rep k B0) (hZ : ∀ i, Subsingleton (Z.V i)) : SES Y Y Z where
  f := HomSp.id Y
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

lemma pow_zero_subsingleton (X : Rep k B0) (i : Fin n) : Subsingleton ((X.pow 0).V i) := by
  change Subsingleton (Fin 0 → X.V i)
  infer_instance

end ZeroSES

/-! ### The constructions -/

section Defs

open Classical in
/-- `L_A B`: the cone of the universal map `A[-κ]^h → B` ([ST, §4.1], `μ_i^{-1}`). -/
noncomputable def lmutD (A B : SRep k B0) : SRep k B0 :=
  if homDim A.X B.X ≠ 0 then
    if ∀ i, Function.Injective ((univMapIn A.X B.X).1 i) then
      ⟨cokerRep (univMapIn A.X B.X), B.s⟩
    else ⟨kerRep (univMapIn A.X B.X), B.s + 1⟩
  else if extDim1 A.X B.X ≠ 0 then ⟨univExtRObj A.X B.X, B.s⟩
  else B

/-- `A[-κ]^h`, the first term of the triangle of `lmutD A B`. -/
noncomputable def lmutSrc (A B : SRep k B0) : SRep k B0 :=
  ⟨A.X.pow (pairMult A.X B.X), B.s - pairDeg A.X B.X⟩

open Classical in
/-- `R_B A`: the cocone of the universal map `A → B[κ]^h` ([ST, §4.1], `μ_i`). -/
noncomputable def rmutD (A B : SRep k B0) : SRep k B0 :=
  if homDim A.X B.X ≠ 0 then
    if ∀ i, Function.Injective ((univMapOut A.X B.X).1 i) then
      ⟨cokerRep (univMapOut A.X B.X), A.s - 1⟩
    else ⟨kerRep (univMapOut A.X B.X), A.s⟩
  else if extDim1 A.X B.X ≠ 0 then ⟨univExtLObj A.X B.X, A.s⟩
  else A

/-- `B[κ]^h`, the third term of the triangle of `rmutD A B`. -/
noncomputable def rmutTgt (A B : SRep k B0) : SRep k B0 :=
  ⟨B.X.pow (pairMult A.X B.X), A.s + pairDeg A.X B.X⟩

variable {A B : SRep k B0}

lemma lmutD_of_mono (hh : homDim A.X B.X ≠ 0)
    (hm : ∀ i, Function.Injective ((univMapIn A.X B.X).1 i)) :
    lmutD A B = ⟨cokerRep (univMapIn A.X B.X), B.s⟩ := by
  rw [lmutD, if_pos hh, if_pos hm]

lemma lmutD_of_not_mono (hh : homDim A.X B.X ≠ 0)
    (hm : ¬ ∀ i, Function.Injective ((univMapIn A.X B.X).1 i)) :
    lmutD A B = ⟨kerRep (univMapIn A.X B.X), B.s + 1⟩ := by
  rw [lmutD, if_pos hh, if_neg hm]

lemma lmutD_of_ext (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X ≠ 0) :
    lmutD A B = ⟨univExtRObj A.X B.X, B.s⟩ := by
  rw [lmutD, if_neg (not_not.2 hh), if_pos he]

lemma lmutD_of_zero (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X = 0) : lmutD A B = B := by
  rw [lmutD, if_neg (not_not.2 hh), if_neg (not_not.2 he)]

/-- Commutation: if `Ext^•(A, B) = 0` then `L_A B = B`. -/
lemma lmutD_eq_self (h : ∀ r, A.ext B r = 0) : lmutD A B = B :=
  lmutD_of_zero ((SRep.forall_ext_eq_zero_iff A B).1 h).1 ((SRep.forall_ext_eq_zero_iff A B).1 h).2

lemma rmutD_of_mono (hh : homDim A.X B.X ≠ 0)
    (hm : ∀ i, Function.Injective ((univMapOut A.X B.X).1 i)) :
    rmutD A B = ⟨cokerRep (univMapOut A.X B.X), A.s - 1⟩ := by
  rw [rmutD, if_pos hh, if_pos hm]

lemma rmutD_of_not_mono (hh : homDim A.X B.X ≠ 0)
    (hm : ¬ ∀ i, Function.Injective ((univMapOut A.X B.X).1 i)) :
    rmutD A B = ⟨kerRep (univMapOut A.X B.X), A.s⟩ := by
  rw [rmutD, if_pos hh, if_neg hm]

lemma rmutD_of_ext (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X ≠ 0) :
    rmutD A B = ⟨univExtLObj A.X B.X, A.s⟩ := by
  rw [rmutD, if_neg (not_not.2 hh), if_pos he]

lemma rmutD_of_zero (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X = 0) : rmutD A B = A := by
  rw [rmutD, if_neg (not_not.2 hh), if_neg (not_not.2 he)]

/-- Commutation: if `Ext^•(A, B) = 0` then `R_B A = A`. -/
lemma rmutD_eq_self (h : ∀ r, A.ext B r = 0) : rmutD A B = A :=
  rmutD_of_zero ((SRep.forall_ext_eq_zero_iff A B).1 h).1 ((SRep.forall_ext_eq_zero_iff A B).1 h).2

lemma lmutSrc_of_hom (hh : homDim A.X B.X ≠ 0) :
    lmutSrc A B = ⟨A.X.pow (homDim A.X B.X), B.s⟩ := by
  simp only [lmutSrc, pairMult, pairDeg]
  rw [if_pos hh, if_pos hh, sub_zero]

lemma lmutSrc_of_ext (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X ≠ 0) :
    lmutSrc A B = ⟨A.X.pow (extDim1 A.X B.X), B.s - 1⟩ := by
  simp only [lmutSrc, pairMult, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he]

lemma lmutSrc_of_zero (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X = 0) :
    lmutSrc A B = ⟨A.X.pow 0, B.s⟩ := by
  simp only [lmutSrc, pairMult, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), he, sub_zero]

lemma rmutTgt_of_hom (hh : homDim A.X B.X ≠ 0) :
    rmutTgt A B = ⟨B.X.pow (homDim A.X B.X), A.s⟩ := by
  simp only [rmutTgt, pairMult, pairDeg]
  rw [if_pos hh, if_pos hh, add_zero]

lemma rmutTgt_of_ext (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X ≠ 0) :
    rmutTgt A B = ⟨B.X.pow (extDim1 A.X B.X), A.s + 1⟩ := by
  simp only [rmutTgt, pairMult, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he]

lemma rmutTgt_of_zero (hh : homDim A.X B.X = 0) (he : extDim1 A.X B.X = 0) :
    rmutTgt A B = ⟨B.X.pow 0, A.s⟩ := by
  simp only [rmutTgt, pairMult, pairDeg]
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), he, add_zero]

/-- `Ext^r(W, A[-κ]^h) = h · Ext^{r-κ}(W, A)`. -/
lemma ext_lmutSrc_right (W : SRep k B0) (r : ℤ) :
    W.ext (lmutSrc A B) r = pairMult A.X B.X * W.ext A (r - A.deg B) := by
  rw [lmutSrc, SRep.ext_pow_right]
  have e : (⟨A.X, B.s - pairDeg A.X B.X⟩ : SRep k B0) = A.shift (-(A.deg B)) := by
    simp only [SRep.shift, SRep.deg, SRep.mk.injEq, true_and]; ring
  rw [e, SRep.ext_shift_right, ← sub_eq_add_neg]

/-- `Ext^r(A[-κ]^h, W) = h · Ext^{r+κ}(A, W)`. -/
lemma ext_lmutSrc_left (W : SRep k B0) (r : ℤ) :
    (lmutSrc A B).ext W r = pairMult A.X B.X * A.ext W (r + A.deg B) := by
  rw [lmutSrc, SRep.ext_pow_left]
  have e : (⟨A.X, B.s - pairDeg A.X B.X⟩ : SRep k B0) = A.shift (-(A.deg B)) := by
    simp only [SRep.shift, SRep.deg, SRep.mk.injEq, true_and]; ring
  rw [e, SRep.ext_shift_left, sub_neg_eq_add]

/-- `Ext^r(W, B[κ]^h) = h · Ext^{r+κ}(W, B)`. -/
lemma ext_rmutTgt_right (W : SRep k B0) (r : ℤ) :
    W.ext (rmutTgt A B) r = pairMult A.X B.X * W.ext B (r + A.deg B) := by
  rw [rmutTgt, SRep.ext_pow_right]
  have e : (⟨B.X, A.s + pairDeg A.X B.X⟩ : SRep k B0) = B.shift (A.deg B) := by
    simp only [SRep.shift, SRep.deg, SRep.mk.injEq, true_and]; ring
  rw [e, SRep.ext_shift_right]

/-- `Ext^r(B[κ]^h, W) = h · Ext^{r-κ}(B, W)`. -/
lemma ext_rmutTgt_left (W : SRep k B0) (r : ℤ) :
    (rmutTgt A B).ext W r = pairMult A.X B.X * B.ext W (r - A.deg B) := by
  rw [rmutTgt, SRep.ext_pow_left]
  have e : (⟨B.X, A.s + pairDeg A.X B.X⟩ : SRep k B0) = B.shift (A.deg B) := by
    simp only [SRep.shift, SRep.deg, SRep.mk.injEq, true_and]; ring
  rw [e, SRep.ext_shift_left]

/-- Shift of `L_A B`: `B.s` or `B.s + 1`. -/
lemma lmutD_s (A B : SRep k B0) : (lmutD A B).s = B.s ∨ (lmutD A B).s = B.s + 1 := by
  unfold lmutD
  split_ifs <;> simp

/-- Shift of `R_B A`: `A.s` or `A.s - 1`. -/
lemma rmutD_s (A B : SRep k B0) : (rmutD A B).s = A.s ∨ (rmutD A B).s = A.s - 1 := by
  unfold rmutD
  split_ifs <;> simp

end Defs

/-! ### The triangles -/

section Triangles

variable {A B : SRep k B0}

/-- The triangle `A[-κ]^h → B → L_A B → A[1-κ]^h`. -/
theorem lmutD_tri (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsTri (lmutSrc A B) B (lmutD A B) := by
  have hBA := (SRep.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDim A.X B.X = 0
  · by_cases he : extDim1 A.X B.X = 0
    · rw [lmutD_of_zero hh he, lmutSrc_of_zero hh he]
      exact IsTri.ses (sesZeroLeft _ B.X (pow_zero_subsingleton A.X)) B.s
    · rw [lmutD_of_ext hh he, lmutSrc_of_ext hh he]
      exact IsTri.ses_rot2 (univExtR A.X B.X) (by ring)
  · by_cases hm : ∀ i, Function.Injective ((univMapIn A.X B.X).1 i)
    · rw [lmutD_of_mono hh hm, lmutSrc_of_hom hh]
      exact IsTri.ses (cokerSES _ hm) B.s
    · have he := (univMapIn_mono_or_epi hp.1 hp.2.1 hBA).resolve_left hm
      rw [lmutD_of_not_mono hh hm, lmutSrc_of_hom hh]
      exact IsTri.ses_rot1 (kerSES _ he) rfl

/-- The triangle `R_B A → A → B[κ]^h → R_B A[1]`. -/
theorem rmutD_tri (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsTri (rmutD A B) A (rmutTgt A B) := by
  have hBA := (SRep.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDim A.X B.X = 0
  · by_cases he : extDim1 A.X B.X = 0
    · rw [rmutD_of_zero hh he, rmutTgt_of_zero hh he]
      exact IsTri.ses (sesZeroRight A.X _ (pow_zero_subsingleton B.X)) A.s
    · rw [rmutD_of_ext hh he, rmutTgt_of_ext hh he]
      exact IsTri.ses_rot1 (univExtL A.X B.X) rfl
  · by_cases hm : ∀ i, Function.Injective ((univMapOut A.X B.X).1 i)
    · rw [rmutD_of_mono hh hm, rmutTgt_of_hom hh]
      exact IsTri.ses_rot2 (cokerSES _ hm) (by ring)
    · have he := (univMapOut_mono_or_epi hp.1 hp.2.1 hBA).resolve_left hm
      rw [rmutD_of_not_mono hh hm, rmutTgt_of_hom hh]
      exact IsTri.ses (kerSES _ he) A.s

end Triangles

/-! ### The six module cases

`X`, `Y` exceptional with `Hom(Y, X) = Ext¹(Y, X) = 0`. Dimension chases with Euler additivity
(`SES.euler_post/pre`), the 6-term inequalities of M2 and `omega`. -/

section ModuleCases

variable {X Y : Rep k B0} (hX : IsExc X) (hY : IsExc Y) (hYX : homDim Y X = 0 ∧ extDim1 Y X = 0)
include hX hY hYX

/-- `L_A B`, mono case `0 → X^h → Y → C → 0`. -/
lemma lmono_spec (hh : homDim X Y ≠ 0) (hm : ∀ i, Function.Injective ((univMapIn X Y).1 i)) :
    homDim X (cokerRep (univMapIn X Y)) = 0 ∧ extDim1 X (cokerRep (univMapIn X Y)) = 0 ∧
      IsExc (cokerRep (univMapIn X Y)) := by
  have hext : extDim1 X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  have S := cokerSES (univMapIn X Y) hm
  have e1 := S.euler_post X
  have r1 := S.extDim1_post_C X
  have p1 : homDim X (X.pow (homDim X Y)) = homDim X Y := by rw [homDim_pow_right, hX.1, mul_one]
  have p2 : extDim1 X (X.pow (homDim X Y)) = 0 := by rw [extDim1_pow_right, hX.2, mul_zero]
  have h1 : extDim1 X (cokerRep (univMapIn X Y)) = 0 := by omega
  have h0 : homDim X (cokerRep (univMapIn X Y)) = 0 := by omega
  have e2 := S.euler_post Y
  have e3 := S.euler_pre (cokerRep (univMapIn X Y))
  have r2 := S.extDim1_pre_C (cokerRep (univMapIn X Y))
  have r3 := S.extDim1_post_C Y
  have q1 : homDim Y (X.pow (homDim X Y)) = 0 := by rw [homDim_pow_right, hYX.1, mul_zero]
  have q2 : extDim1 Y (X.pow (homDim X Y)) = 0 := by rw [extDim1_pow_right, hYX.2, mul_zero]
  have q3 : homDim (X.pow (homDim X Y)) (cokerRep (univMapIn X Y)) = 0 := by
    rw [homDim_pow_left, h0, mul_zero]
  have q4 : extDim1 (X.pow (homDim X Y)) (cokerRep (univMapIn X Y)) = 0 := by
    rw [extDim1_pow_left, h1, mul_zero]
  have := hY.1
  have := hY.2
  exact ⟨h0, h1, by omega, by omega⟩

/-- `L_A B`, epi case `0 → K → X^h → Y → 0` (the M3 probe). -/
lemma lepi_spec (hh : homDim X Y ≠ 0) (he : ∀ i, Function.Surjective ((univMapIn X Y).1 i)) :
    homDim X (kerRep (univMapIn X Y)) = 0 ∧ extDim1 X (kerRep (univMapIn X Y)) = 0 ∧
      IsExc (kerRep (univMapIn X Y)) := by
  have hext : extDim1 X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  let S := kerSES (univMapIn X Y) he
  have h0 : homDim X (kerRep (univMapIn X Y)) = 0 := by
    rw [homDim_eq_zero_iff]
    intro f
    apply S.homPost_injective X
    apply (homPost_univMapIn_bijective X Y hX.1).1
    rw [map_zero, map_zero]
    exact (S.exact_homPost X).apply_apply_eq_zero f
  have e1 := S.euler_post X
  have p1 : homDim X (X.pow (homDim X Y)) = homDim X Y := by rw [homDim_pow_right, hX.1, mul_one]
  have p2 : extDim1 X (X.pow (homDim X Y)) = 0 := by rw [extDim1_pow_right, hX.2, mul_zero]
  have h1 : extDim1 X (kerRep (univMapIn X Y)) = 0 := by omega
  have e2 := S.euler_pre (kerRep (univMapIn X Y))
  have e3 := S.euler_post Y
  have q1 : homDim (X.pow (homDim X Y)) (kerRep (univMapIn X Y)) = 0 := by
    rw [homDim_pow_left, h0, mul_zero]
  have q2 : extDim1 (X.pow (homDim X Y)) (kerRep (univMapIn X Y)) = 0 := by
    rw [extDim1_pow_left, h1, mul_zero]
  have q3 : homDim Y (X.pow (homDim X Y)) = 0 := by rw [homDim_pow_right, hYX.1, mul_zero]
  have q4 : extDim1 Y (X.pow (homDim X Y)) = 0 := by rw [extDim1_pow_right, hYX.2, mul_zero]
  have r1 := S.extDim1_pre_A (kerRep (univMapIn X Y))
  have := hY.1
  have := hY.2
  exact ⟨h0, h1, by omega, by omega⟩

/-- `L_A B`, extension case `0 → Y → U → X^e → 0`. -/
lemma lext_spec (hh : homDim X Y = 0) :
    homDim X (univExtRObj X Y) = 0 ∧ extDim1 X (univExtRObj X Y) = 0 ∧
      IsExc (univExtRObj X Y) := by
  have h0 : homDim X (univExtRObj X Y) = 0 := by rw [homDim_univExtR X Y hX.1, hh]
  have h1 : extDim1 X (univExtRObj X Y) = 0 := by rw [extDim1_univExtR, hX.2, mul_zero]
  have e1 := (univExtR X Y).euler_pre (univExtRObj X Y)
  have e2 := (univExtR X Y).euler_post Y
  have r1 := (univExtR X Y).extDim1_pre_B (univExtRObj X Y)
  have r2 := (univExtR X Y).extDim1_post_B Y
  have q1 : homDim (X.pow (extDim1 X Y)) (univExtRObj X Y) = 0 := by
    rw [homDim_pow_left, h0, mul_zero]
  have q2 : extDim1 (X.pow (extDim1 X Y)) (univExtRObj X Y) = 0 := by
    rw [extDim1_pow_left, h1, mul_zero]
  have q3 : homDim Y (X.pow (extDim1 X Y)) = 0 := by rw [homDim_pow_right, hYX.1, mul_zero]
  have q4 : extDim1 Y (X.pow (extDim1 X Y)) = 0 := by rw [extDim1_pow_right, hYX.2, mul_zero]
  have := hY.1
  have := hY.2
  exact ⟨h0, h1, by omega, by omega⟩

/-- `R_B A`, mono case `0 → X → Y^h → C → 0`. -/
lemma rmono_spec (hh : homDim X Y ≠ 0) (hm : ∀ i, Function.Injective ((univMapOut X Y).1 i)) :
    homDim (cokerRep (univMapOut X Y)) Y = 0 ∧ extDim1 (cokerRep (univMapOut X Y)) Y = 0 ∧
      IsExc (cokerRep (univMapOut X Y)) := by
  have hext : extDim1 X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  let S := cokerSES (univMapOut X Y) hm
  have h0 : homDim (cokerRep (univMapOut X Y)) Y = 0 := by
    rw [homDim_eq_zero_iff]
    intro f
    apply S.homPre_injective Y
    apply (homPre_univMapOut_bijective X Y hY.1).1
    rw [map_zero, map_zero]
    exact (S.exact_homPre Y).apply_apply_eq_zero f
  have e1 := S.euler_pre Y
  have p1 : homDim (Y.pow (homDim X Y)) Y = homDim X Y := by rw [homDim_pow_left, hY.1, mul_one]
  have p2 : extDim1 (Y.pow (homDim X Y)) Y = 0 := by rw [extDim1_pow_left, hY.2, mul_zero]
  have h1 : extDim1 (cokerRep (univMapOut X Y)) Y = 0 := by omega
  have e2 := S.euler_pre X
  have e3 := S.euler_post (cokerRep (univMapOut X Y))
  have r1 := S.extDim1_post_C (cokerRep (univMapOut X Y))
  have q1 : homDim (Y.pow (homDim X Y)) X = 0 := by rw [homDim_pow_left, hYX.1, mul_zero]
  have q2 : extDim1 (Y.pow (homDim X Y)) X = 0 := by rw [extDim1_pow_left, hYX.2, mul_zero]
  have q3 : homDim (cokerRep (univMapOut X Y)) (Y.pow (homDim X Y)) = 0 := by
    rw [homDim_pow_right, h0, mul_zero]
  have q4 : extDim1 (cokerRep (univMapOut X Y)) (Y.pow (homDim X Y)) = 0 := by
    rw [extDim1_pow_right, h1, mul_zero]
  have := hX.1
  have := hX.2
  exact ⟨h0, h1, by omega, by omega⟩

/-- `R_B A`, epi case `0 → K → X → Y^h → 0`. -/
lemma repi_spec (hh : homDim X Y ≠ 0) (he : ∀ i, Function.Surjective ((univMapOut X Y).1 i)) :
    homDim (kerRep (univMapOut X Y)) Y = 0 ∧ extDim1 (kerRep (univMapOut X Y)) Y = 0 ∧
      IsExc (kerRep (univMapOut X Y)) := by
  have hext : extDim1 X Y = 0 := (hom_eq_zero_or_ext_eq_zero hX hY hYX).resolve_left hh
  have S := kerSES (univMapOut X Y) he
  have r1 := S.extDim1_pre_A Y
  have e1 := S.euler_pre Y
  have p1 : homDim (Y.pow (homDim X Y)) Y = homDim X Y := by rw [homDim_pow_left, hY.1, mul_one]
  have p2 : extDim1 (Y.pow (homDim X Y)) Y = 0 := by rw [extDim1_pow_left, hY.2, mul_zero]
  have h1 : extDim1 (kerRep (univMapOut X Y)) Y = 0 := by omega
  have h0 : homDim (kerRep (univMapOut X Y)) Y = 0 := by omega
  have e2 := S.euler_pre X
  have e3 := S.euler_post (kerRep (univMapOut X Y))
  have r2 := S.extDim1_post_A (kerRep (univMapOut X Y))
  have r3 := S.extDim1_pre_A X
  have q1 : homDim (Y.pow (homDim X Y)) X = 0 := by rw [homDim_pow_left, hYX.1, mul_zero]
  have q2 : extDim1 (Y.pow (homDim X Y)) X = 0 := by rw [extDim1_pow_left, hYX.2, mul_zero]
  have q3 : homDim (kerRep (univMapOut X Y)) (Y.pow (homDim X Y)) = 0 := by
    rw [homDim_pow_right, h0, mul_zero]
  have q4 : extDim1 (kerRep (univMapOut X Y)) (Y.pow (homDim X Y)) = 0 := by
    rw [extDim1_pow_right, h1, mul_zero]
  have := hX.1
  have := hX.2
  exact ⟨h0, h1, by omega, by omega⟩

/-- `R_B A`, extension case `0 → Y^e → U → X → 0`. -/
lemma rext_spec (hh : homDim X Y = 0) :
    homDim (univExtLObj X Y) Y = 0 ∧ extDim1 (univExtLObj X Y) Y = 0 ∧
      IsExc (univExtLObj X Y) := by
  have h0 : homDim (univExtLObj X Y) Y = 0 := by rw [homDim_univExtL X Y hY.1, hh]
  have h1 : extDim1 (univExtLObj X Y) Y = 0 := by rw [extDim1_univExtL, hY.2, mul_zero]
  have e1 := (univExtL X Y).euler_post (univExtLObj X Y)
  have e2 := (univExtL X Y).euler_pre X
  have r1 := (univExtL X Y).extDim1_post_B (univExtLObj X Y)
  have r2 := (univExtL X Y).extDim1_pre_B X
  have q1 : homDim (univExtLObj X Y) (Y.pow (extDim1 X Y)) = 0 := by
    rw [homDim_pow_right, h0, mul_zero]
  have q2 : extDim1 (univExtLObj X Y) (Y.pow (extDim1 X Y)) = 0 := by
    rw [extDim1_pow_right, h1, mul_zero]
  have q3 : homDim (Y.pow (extDim1 X Y)) X = 0 := by rw [homDim_pow_left, hYX.1, mul_zero]
  have q4 : extDim1 (Y.pow (extDim1 X Y)) X = 0 := by rw [extDim1_pow_left, hYX.2, mul_zero]
  have := hX.1
  have := hX.2
  exact ⟨h0, h1, by omega, by omega⟩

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

/-- The symmetric form on classes of shifted objects:
`([A], [B]) = (-1)^{a+b} (χ(X, Y) + χ(Y, X))`. -/
lemma bil_cartan_cls (hskew : IsSkew B0) (hup : UpperLabelled B0) (A B : SRep k B0) :
    bil (cartan B0) A.cls B.cls = (-1 : ℤ) ^ A.s.natAbs * (-1 : ℤ) ^ B.s.natAbs *
      (((homDim A.X B.X : ℤ) - extDim1 A.X B.X) + ((homDim B.X A.X : ℤ) - extDim1 B.X A.X)) := by
  rw [euler hskew hup, euler hskew hup, cartan_eq_companion_add hskew hup]
  have e : A.X.dimv ⬝ᵥ ((companion B0)ᵀ *ᵥ B.X.dimv) = B.X.dimv ⬝ᵥ (companion B0 *ᵥ A.X.dimv) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [bil, SRep.cls, add_mulVec, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, e]
  ring

/-- The Euler form on classes of shifted objects: `χ([A], [B]) = (-1)^{a+b} χ(X, Y)`. -/
lemma bil_companion_cls (hskew : IsSkew B0) (hup : UpperLabelled B0) (A B : SRep k B0) :
    bil (companion B0) A.cls B.cls = (-1 : ℤ) ^ A.s.natAbs * (-1 : ℤ) ^ B.s.natAbs *
      ((homDim A.X B.X : ℤ) - extDim1 A.X B.X) := by
  rw [euler hskew hup]
  simp only [bil, SRep.cls, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Class formula from a triangle `A'^p[t] → B → L` with `p (-1)^t = (-1)^b χ(A, B)`. -/
lemma cls_of_tri_left (hskew : IsSkew B0) (hup : UpperLabelled B0) {A B L : SRep k B0} {p : ℕ}
    {t : ℤ} (hBA : homDim B.X A.X = 0 ∧ extDim1 B.X A.X = 0)
    (htri : IsTri ⟨A.X.pow p, t⟩ B L)
    (hpt : (p : ℤ) * (-1 : ℤ) ^ t.natAbs =
      (-1 : ℤ) ^ B.s.natAbs * ((homDim A.X B.X : ℤ) - extDim1 A.X B.X)) :
    L.cls = reflMat (cartan B0) A.cls *ᵥ B.cls := by
  have hc := htri.cls
  rw [SRep.cls_pow] at hc
  rw [reflMat_mulVec, bil_cartan_cls hskew hup, hBA.1, hBA.2]
  have sq := neg_one_pow_natAbs_mul_self A.s
  ext i
  have hci := congrFun hc i
  simp only [SRep.cls, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
  simp only [SRep.cls, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -hci - A.X.dimv i * hpt +
    (-1 : ℤ) ^ B.s.natAbs * ((homDim A.X B.X : ℤ) - extDim1 A.X B.X) * A.X.dimv i * sq

/-- Class formula from a triangle `R → A → B'^p[t]` with `p (-1)^t = (-1)^a χ(A, B)`. -/
lemma cls_of_tri_right (hskew : IsSkew B0) (hup : UpperLabelled B0) {A B R : SRep k B0} {p : ℕ}
    {t : ℤ} (hBA : homDim B.X A.X = 0 ∧ extDim1 B.X A.X = 0)
    (htri : IsTri R A ⟨B.X.pow p, t⟩)
    (hpt : (p : ℤ) * (-1 : ℤ) ^ t.natAbs =
      (-1 : ℤ) ^ A.s.natAbs * ((homDim A.X B.X : ℤ) - extDim1 A.X B.X)) :
    R.cls = reflMat (cartan B0) B.cls *ᵥ A.cls := by
  have hc := htri.cls
  rw [SRep.cls_pow] at hc
  rw [reflMat_mulVec, bil_cartan_cls hskew hup, hBA.1, hBA.2]
  have sq := neg_one_pow_natAbs_mul_self B.s
  ext i
  have hci := congrFun hc i
  simp only [SRep.cls, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
  simp only [SRep.cls, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -hci - B.X.dimv i * hpt +
    (-1 : ℤ) ^ A.s.natAbs * ((homDim A.X B.X : ℤ) - extDim1 A.X B.X) * B.X.dimv i * sq

end Classes

/-! ### `lmutD_spec`, `rmutD_spec` -/

section Spec

variable {A B : SRep k B0}

/-- Module form of the vanishing part of `lmutD_spec`. -/
theorem lmutD_mod (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsExc (lmutD A B).X ∧ homDim A.X (lmutD A B).X = 0 ∧ extDim1 A.X (lmutD A B).X = 0 := by
  have hBA := (SRep.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDim A.X B.X = 0
  · by_cases he : extDim1 A.X B.X = 0
    · rw [lmutD_of_zero hh he]
      exact ⟨hp.2.1, hh, he⟩
    · rw [lmutD_of_ext hh he]
      obtain ⟨h0, h1, h2⟩ := lext_spec hp.1 hp.2.1 hBA hh
      exact ⟨h2, h0, h1⟩
  · by_cases hm : ∀ i, Function.Injective ((univMapIn A.X B.X).1 i)
    · rw [lmutD_of_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := lmono_spec hp.1 hp.2.1 hBA hh hm
      exact ⟨h2, h0, h1⟩
    · have he := (univMapIn_mono_or_epi hp.1 hp.2.1 hBA).resolve_left hm
      rw [lmutD_of_not_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := lepi_spec hp.1 hp.2.1 hBA hh he
      exact ⟨h2, h0, h1⟩

/-- `L_A B` is exceptional. -/
theorem lmutD_isExc (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) : IsExc (lmutD A B).X :=
  (lmutD_mod hp).1

/-- `(L_A B, A)` is an exceptional pair: `Ext^•(A, L_A B) = 0`. -/
theorem ext_lmutD_eq_zero (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    ∀ r, A.ext (lmutD A B) r = 0 :=
  (SRep.forall_ext_eq_zero_iff _ _).2 (lmutD_mod hp).2

/-- [ST, L 4.3] for `L_A B`: `[L_A B] = s_{[A]} [B]`. -/
theorem lmutD_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    (lmutD A B).cls = reflMat (cartan B0) A.cls *ᵥ B.cls := by
  have hBA := (SRep.forall_ext_eq_zero_iff B A).1 hp.2.2
  refine cls_of_tri_left hskew hup hBA (lmutD_tri hp) ?_
  have L41 := hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1 hBA
  simp only [pairMult, pairDeg]
  by_cases hh : homDim A.X B.X = 0
  · by_cases he : extDim1 A.X B.X = 0
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), he, hh]
      simp
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he, neg_one_pow_natAbs_sub_one,
        hh]
      ring
  · have he : extDim1 A.X B.X = 0 := L41.resolve_left hh
    rw [if_pos hh, if_pos hh, sub_zero, he]
    ring

/-- **`lmutD_spec`** ([ST, §4.1, L 4.3]): for an exceptional pair `(A, B)`, `(L_A B, A)` is an
exceptional pair and `[L_A B] = s_{[A]} [B]`. -/
theorem lmutD_spec (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsExc (lmutD A B).X ∧ (∀ r, A.ext (lmutD A B) r = 0) ∧
      (lmutD A B).cls = reflMat (cartan B0) A.cls *ᵥ B.cls :=
  ⟨lmutD_isExc hp, ext_lmutD_eq_zero hp, lmutD_cls hskew hup hp⟩

/-- Module form of the vanishing part of `rmutD_spec`. -/
theorem rmutD_mod (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsExc (rmutD A B).X ∧ homDim (rmutD A B).X B.X = 0 ∧ extDim1 (rmutD A B).X B.X = 0 := by
  have hBA := (SRep.forall_ext_eq_zero_iff B A).1 hp.2.2
  by_cases hh : homDim A.X B.X = 0
  · by_cases he : extDim1 A.X B.X = 0
    · rw [rmutD_of_zero hh he]
      exact ⟨hp.1, hh, he⟩
    · rw [rmutD_of_ext hh he]
      obtain ⟨h0, h1, h2⟩ := rext_spec hp.1 hp.2.1 hBA hh
      exact ⟨h2, h0, h1⟩
  · by_cases hm : ∀ i, Function.Injective ((univMapOut A.X B.X).1 i)
    · rw [rmutD_of_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := rmono_spec hp.1 hp.2.1 hBA hh hm
      exact ⟨h2, h0, h1⟩
    · have he := (univMapOut_mono_or_epi hp.1 hp.2.1 hBA).resolve_left hm
      rw [rmutD_of_not_mono hh hm]
      obtain ⟨h0, h1, h2⟩ := repi_spec hp.1 hp.2.1 hBA hh he
      exact ⟨h2, h0, h1⟩

/-- `R_B A` is exceptional. -/
theorem rmutD_isExc (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) : IsExc (rmutD A B).X :=
  (rmutD_mod hp).1

/-- `(B, R_B A)` is an exceptional pair: `Ext^•(R_B A, B) = 0`. -/
theorem ext_rmutD_eq_zero (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    ∀ r, (rmutD A B).ext B r = 0 :=
  (SRep.forall_ext_eq_zero_iff _ _).2 (rmutD_mod hp).2

/-- [ST, L 4.3] for `R_B A`: `[R_B A] = s_{[B]} [A]`. -/
theorem rmutD_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    (rmutD A B).cls = reflMat (cartan B0) B.cls *ᵥ A.cls := by
  have hBA := (SRep.forall_ext_eq_zero_iff B A).1 hp.2.2
  refine cls_of_tri_right hskew hup hBA (rmutD_tri hp) ?_
  have L41 := hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1 hBA
  simp only [pairMult, pairDeg]
  by_cases hh : homDim A.X B.X = 0
  · by_cases he : extDim1 A.X B.X = 0
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_neg (not_not.2 he), he, hh]
      simp
    · rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), if_pos he, neg_one_pow_natAbs_add_one,
        hh]
      ring
  · have he : extDim1 A.X B.X = 0 := L41.resolve_left hh
    rw [if_pos hh, if_pos hh, add_zero, he]
    ring

/-- **`rmutD_spec`** ([ST, §4.1, L 4.3]): for an exceptional pair `(A, B)`, `(B, R_B A)` is an
exceptional pair and `[R_B A] = s_{[B]} [A]`. -/
theorem rmutD_spec (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsExc (rmutD A B).X ∧ (∀ r, (rmutD A B).ext B r = 0) ∧
      (rmutD A B).cls = reflMat (cartan B0) B.cls *ᵥ A.cls :=
  ⟨rmutD_isExc hp, ext_rmutD_eq_zero hp, rmutD_cls hskew hup hp⟩

/-- In the extension case the shift of `L_A B` is that of `B`. -/
theorem lmutD_s_of_ext (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0)
    (he : extDim1 A.X B.X ≠ 0) : (lmutD A B).s = B.s := by
  have hh := (hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1
    ((SRep.forall_ext_eq_zero_iff B A).1 hp.2.2)).resolve_right he
  rw [lmutD_of_ext hh he]

/-- In the extension case the shift of `R_B A` is that of `A`. -/
theorem rmutD_s_of_ext (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0)
    (he : extDim1 A.X B.X ≠ 0) : (rmutD A B).s = A.s := by
  have hh := (hom_eq_zero_or_ext_eq_zero hp.1 hp.2.1
    ((SRep.forall_ext_eq_zero_iff B A).1 hp.2.2)).resolve_right he
  rw [rmutD_of_ext hh he]

end Spec

/-! ### [ST, L 4.7]: vanishing passes to the mutated object

[ST] state: if `Ext^r(W, A) = Ext^r(W, B) = 0` then `Ext^r(W, L_A B) = 0`. The triangle
`A[-κ]^h → B → L_A B → A[1-κ]^h` only gives this with `Ext^{r+1-κ}(W, A)` in place of
`Ext^r(W, A)`, i.e. [ST]'s statement is right for `κ = 1`, the only case used in [ST, L 4.18]
(`J_2`). We prove the general form and the `κ = 1` form (`_of_one`). The position of `W` in the
sequence plays no role. -/

section Vanishing

variable {A B W : SRep k B0} (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0)
include hp

/-- `Ext^r(W, L_A B) = 0` if `Ext^r(W, B) = 0` and `Ext^{r+1-κ}(W, A) = 0`. -/
theorem ext_lmutD_right_eq_zero {r : ℤ} (hA : ∀ κ, A.ext B κ ≠ 0 → W.ext A (r + 1 - κ) = 0)
    (hB : W.ext B r = 0) : W.ext (lmutD A B) r = 0 := by
  have h3 := ((lmutD_tri hp).ext_left W r).2.2
  rw [ext_lmutSrc_right] at h3
  by_cases hm : pairMult A.X B.X = 0
  · rw [hm, zero_mul] at h3
    omega
  · rw [hA (A.deg B) (by rw [SRep.ext_deg]; exact hm), mul_zero] at h3
    omega

/-- `Ext^r(L_A B, W) = 0` if `Ext^r(B, W) = 0` and `Ext^{r-1+κ}(A, W) = 0`. -/
theorem ext_lmutD_left_eq_zero {r : ℤ} (hA : ∀ κ, A.ext B κ ≠ 0 → A.ext W (r - 1 + κ) = 0)
    (hB : B.ext W r = 0) : (lmutD A B).ext W r = 0 := by
  have h3 := ((lmutD_tri hp).ext_right W r).2.2
  rw [ext_lmutSrc_left] at h3
  by_cases hm : pairMult A.X B.X = 0
  · rw [hm, zero_mul] at h3
    omega
  · rw [hA (A.deg B) (by rw [SRep.ext_deg]; exact hm), mul_zero] at h3
    omega

/-- `Ext^r(W, R_B A) = 0` if `Ext^r(W, A) = 0` and `Ext^{r-1+κ}(W, B) = 0`. -/
theorem ext_rmutD_right_eq_zero {r : ℤ} (hA : W.ext A r = 0)
    (hB : ∀ κ, A.ext B κ ≠ 0 → W.ext B (r - 1 + κ) = 0) : W.ext (rmutD A B) r = 0 := by
  have h2 := ((rmutD_tri hp).ext_left W r).2.1
  rw [ext_rmutTgt_right] at h2
  by_cases hm : pairMult A.X B.X = 0
  · rw [hm, zero_mul] at h2
    omega
  · rw [hB (A.deg B) (by rw [SRep.ext_deg]; exact hm), mul_zero] at h2
    omega

/-- `Ext^r(R_B A, W) = 0` if `Ext^r(A, W) = 0` and `Ext^{r+1-κ}(B, W) = 0`. -/
theorem ext_rmutD_left_eq_zero {r : ℤ} (hA : A.ext W r = 0)
    (hB : ∀ κ, A.ext B κ ≠ 0 → B.ext W (r + 1 - κ) = 0) : (rmutD A B).ext W r = 0 := by
  have h2 := ((rmutD_tri hp).ext_right W r).2.1
  rw [ext_rmutTgt_left] at h2
  by_cases hm : pairMult A.X B.X = 0
  · rw [hm, zero_mul] at h2
    omega
  · rw [hB (A.deg B) (by rw [SRep.ext_deg]; exact hm), mul_zero] at h2
    omega

/-- **[ST, L 4.7]** (second argument, `κ = 1`). -/
theorem ext_lmutD_right_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : W.ext A r = 0)
    (hB : W.ext B r = 0) : W.ext (lmutD A B) r = 0 :=
  ext_lmutD_right_eq_zero hp
    (fun κ hκ => by rw [SRep.deg_unique hp hκ h1, add_sub_cancel_right]; exact hA) hB

/-- **[ST, L 4.7]** (first argument, `κ = 1`). -/
theorem ext_lmutD_left_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : A.ext W r = 0)
    (hB : B.ext W r = 0) : (lmutD A B).ext W r = 0 :=
  ext_lmutD_left_eq_zero hp
    (fun κ hκ => by rw [SRep.deg_unique hp hκ h1, sub_add_cancel]; exact hA) hB

/-- **[ST, L 4.7]** for `R` (second argument, `κ = 1`). -/
theorem ext_rmutD_right_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : W.ext A r = 0)
    (hB : W.ext B r = 0) : W.ext (rmutD A B) r = 0 :=
  ext_rmutD_right_eq_zero hp hA
    (fun κ hκ => by rw [SRep.deg_unique hp hκ h1, sub_add_cancel]; exact hB)

/-- **[ST, L 4.7]** for `R` (first argument, `κ = 1`). -/
theorem ext_rmutD_left_eq_zero_of_one {r : ℤ} (h1 : A.ext B 1 ≠ 0) (hA : A.ext W r = 0)
    (hB : B.ext W r = 0) : (rmutD A B).ext W r = 0 :=
  ext_rmutD_left_eq_zero hp hA
    (fun κ hκ => by rw [SRep.deg_unique hp hκ h1, add_sub_cancel_right]; exact hB)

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
  by_cases hm : pairMult A.X B.X = 0
  · rw [hm, zero_mul] at h3
    omega
  · have := hr (A.deg B) (by rw [SRep.ext_deg]; exact hm)
    have h0 := SRep.ext_self_eq_zero hp.1 (r := r - 1 + A.deg B) (by omega)
    rw [h0, mul_zero] at h3
    omega

/-- `Ext^r(B, R_B A) = 0` unless `r = 1 - κ` (for `κ = 1`: only `Hom(B, R_B A)` survives). -/
theorem ext_rmutD_self_eq_zero {r : ℤ} (hr : ∀ κ, A.ext B κ ≠ 0 → r + κ ≠ 1) :
    B.ext (rmutD A B) r = 0 := by
  have h2 := ((rmutD_tri hp).ext_left B r).2.1
  rw [ext_rmutTgt_right, hp.2.2 r] at h2
  by_cases hm : pairMult A.X B.X = 0
  · rw [hm, zero_mul] at h2
    omega
  · have := hr (A.deg B) (by rw [SRep.ext_deg]; exact hm)
    have h0 := SRep.ext_self_eq_zero hp.2.1 (r := r - 1 + A.deg B) (by omega)
    rw [h0, mul_zero] at h2
    omega

end Vanishing

/-! ### [ST, L 4.6]: braiding preserves `Ext` (both directions) -/

section Braid

/-- **[ST, L 4.6]**, `L`-version (the form used in [ST, L 4.18], case 3a): passing `X` over `A`
and `B` preserves `Ext^r(A, B)`. Only needs `(X, A)`, `(X, B)` exceptional pairs. -/
theorem ext_lmutD_lmutD_of {X A B : SRep k B0} (hXA : IsExc X.X ∧ IsExc A.X ∧ ∀ r, A.ext X r = 0)
    (hXB : IsExc X.X ∧ IsExc B.X ∧ ∀ r, B.ext X r = 0) (r : ℤ) :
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
theorem ext_lmutD_lmutD {X A B : SRep k B0} (h : IsExcSeq ![X, A, B]) (r : ℤ) :
    (lmutD X A).ext (lmutD X B) r = A.ext B r := by
  have h01 : ∀ r, A.ext X r = 0 := h.ext_eq_zero (show (0 : Fin 3) < 1 by decide)
  have h02 : ∀ r, B.ext X r = 0 := h.ext_eq_zero (show (0 : Fin 3) < 2 by decide)
  have e0 : IsExc X.X := h.1 0
  have e1 : IsExc A.X := h.1 1
  have e2 : IsExc B.X := h.1 2
  exact ext_lmutD_lmutD_of ⟨e0, e1, h01⟩ ⟨e0, e2, h02⟩ r

/-- **[ST, L 4.6]**, `R`-version ([ST]'s own form, `μ_1 μ_2`; used in [ST, L 4.18], case 3b):
passing `X` to the left over `A` and `B` preserves `Ext^r(A, B)`. -/
theorem ext_rmutD_rmutD_of {A B X : SRep k B0} (hAX : IsExc A.X ∧ IsExc X.X ∧ ∀ r, X.ext A r = 0)
    (hBX : IsExc B.X ∧ IsExc X.X ∧ ∀ r, X.ext B r = 0) (r : ℤ) :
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
theorem ext_rmutD_rmutD {A B X : SRep k B0} (h : IsExcSeq ![A, B, X]) (r : ℤ) :
    (rmutD A X).ext (rmutD B X) r = A.ext B r := by
  have h02 : ∀ r, X.ext A r = 0 := h.ext_eq_zero (show (0 : Fin 3) < 2 by decide)
  have h12 : ∀ r, X.ext B r = 0 := h.ext_eq_zero (show (1 : Fin 3) < 2 by decide)
  have e0 : IsExc A.X := h.1 0
  have e1 : IsExc B.X := h.1 1
  have e2 : IsExc X.X := h.1 2
  exact ext_rmutD_rmutD_of ⟨e0, e2, h02⟩ ⟨e1, e2, h12⟩ r

end Braid

/-! ### Mutating an adjacent pair of an exceptional sequence -/

section Adjacent

variable {m : ℕ} {E : Fin m → SRep k B0}

/-- **`IsExcSeq.lmut_adj`**: replacing the adjacent terms `(E i, E j)` (`j = i + 1`) by
`(L_{E i} E j, E i)` gives an exceptional sequence ([ST]'s `μ_i^{-1}`). If `Ext^•(E i, E j) = 0`
this is a commutation (`lmutD_eq_self`). -/
theorem IsExcSeq.lmut_adj (hE : IsExcSeq E) {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    IsExcSeq (fun c => if c = i then lmutD (E i) (E j) else if c = j then E i else E c) := by
  have hij' : i < j := Fin.lt_def.2 (by omega)
  have hp : IsExc (E i).X ∧ IsExc (E j).X ∧ ∀ r, (E j).ext (E i) r = 0 :=
    ⟨hE.1 i, hE.1 j, hE.ext_eq_zero hij'⟩
  refine ⟨fun c => ?_, fun a b hab => ?_⟩
  · dsimp only
    split_ifs
    · exact lmutD_isExc hp
    · exact hE.1 i
    · exact hE.1 c
  · rw [← SRep.forall_ext_eq_zero_iff]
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

/-- **`IsExcSeq.rmut_adj`**: replacing the adjacent terms `(E i, E j)` (`j = i + 1`) by
`(E j, R_{E j} E i)` gives an exceptional sequence ([ST]'s `μ_i`). If `Ext^•(E i, E j) = 0`
this is a commutation (`rmutD_eq_self`). -/
theorem IsExcSeq.rmut_adj (hE : IsExcSeq E) {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    IsExcSeq (fun c => if c = i then E j else if c = j then rmutD (E i) (E j) else E c) := by
  have hij' : i < j := Fin.lt_def.2 (by omega)
  have hp : IsExc (E i).X ∧ IsExc (E j).X ∧ ∀ r, (E j).ext (E i) r = 0 :=
    ⟨hE.1 i, hE.1 j, hE.ext_eq_zero hij'⟩
  refine ⟨fun c => ?_, fun a b hab => ?_⟩
  · dsimp only
    split_ifs
    · exact hE.1 j
    · exact rmutD_isExc hp
    · exact hE.1 c
  · rw [← SRep.forall_ext_eq_zero_iff]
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

/-- `IsExcSeq` only sees the underlying modules: shifts can be changed freely. -/
theorem IsExcSeq.of_X_eq (hE : IsExcSeq E) {F : Fin m → SRep k B0} (h : ∀ c, (F c).X = (E c).X) :
    IsExcSeq F :=
  ⟨fun c => h c ▸ hE.1 c, fun a b hab => by rw [h a, h b]; exact hE.2 a b hab⟩

/-- **Braiding a term to the right over a block** ([ST, L 4.18], step 2): if `F` agrees with `E`
outside `[p, q]`, `F q = E p`, and `F c = L_{E p} E (c + 1)` for `p ≤ c < q`, then `F` is
exceptional. (Terms with `Ext^•(E p, E d) = 0` are just commuted: `lmutD_eq_self`.) A matching
permutation is Mathlib's `Fin.cycleIcc p q` (`c ↦ c + 1` on `[p, q)`, `q ↦ p`). -/
theorem IsExcSeq.lmut_block (hE : IsExcSeq E) {p q : Fin m} (hpq : p ≤ q) {F : Fin m → SRep k B0}
    (hout : ∀ c, c < p ∨ q < c → F c = E c) (hq : F q = E p)
    (hin : ∀ c d : Fin m, p ≤ c → c < q → (d : ℕ) = c + 1 → F c = lmutD (E p) (E d)) :
    IsExcSeq F := by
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
    have hF' : IsExcSeq (fun c => if c = q' then E p else if c = q then E q else F c) := by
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
theorem IsExcSeq.rmut_block (hE : IsExcSeq E) {p q : Fin m} (hpq : p ≤ q) {F : Fin m → SRep k B0}
    (hout : ∀ c, c < p ∨ q < c → F c = E c) (hp : F p = E q)
    (hin : ∀ c d : Fin m, p < c → c ≤ q → (c : ℕ) = d + 1 → F c = rmutD (E d) (E q)) :
    IsExcSeq F := by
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
    have hF' : IsExcSeq (fun c => if c = p then E p else if c = p' then E q else F c) := by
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

end QuiverMutation.ST
