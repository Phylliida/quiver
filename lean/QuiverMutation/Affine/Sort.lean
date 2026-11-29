import QuiverMutation.Affine.Roots

/-!
# Sorting plays and their extended action (core lemmas (c) and (d))

A *word* is a list of nodes. Playing a word from a functional `q` fires its letters in order (`playG`); the
play is *positive* if every fired value is positive (`PosPlay`), and a *sort* if moreover it ends with all
coordinates nonpositive (`Sorted`).

The *extended action* of a word records the functional and the per-node fired totals: the pair of integer
matrices `mats A w = (S, R)` with `q ↦ q S` (`actS`) and fired totals `q R` (`actR`), composed in the monoid
`EMat`. Each letter is an involution (`letter_sq`); uncoupled letters commute (`letter_comm`); letters with
coupling `-1` satisfy the braid relation (`letter_braid`).

* `Sorted.ncard`: a sort of `q` has length `|N(q)|`; `exists_sorted`: a sort exists when `N(q)` is finite.
* **(c) `sorted_unique`**: at negative level, all sorts of `q` have the same extended action.
* `isAct_word`: **signed preliminary words**: for a regular functional, any word followed by a sort of the
  transformed functional has the extended action of a sort of the original one.
* **(d) `posPlay_mono`**: if `N(q) ⊆ N(q')`, every positive play of `q` is a positive play of `q'`; with
  `exists_sorted_extend`, sorts of `q` are prefixes of sorts of `q'` (the prefix property).
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℤ} {δ : ι → ℤ}
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-! ### Plays -/

/-- Playing a word. -/
def playG (A : Matrix ι ι ℤ) (q : ι → G) : List ι → ι → G
  | [] => q
  | i :: w => playG A (fireG A q i) w

/-- A positive play: every fired value is positive. -/
def PosPlay (A : Matrix ι ι ℤ) : (ι → G) → List ι → Prop
  | _, [] => True
  | q, i :: w => 0 < q i ∧ PosPlay A (fireG A q i) w

/-- A sort: a positive play ending with all coordinates nonpositive. -/
def Sorted (A : Matrix ι ι ℤ) (q : ι → G) (w : List ι) : Prop :=
  PosPlay A q w ∧ ∀ j, playG A q w j ≤ 0

@[simp] lemma playG_nil (q : ι → G) : playG A q [] = q := rfl
@[simp] lemma playG_cons (q : ι → G) (i : ι) (w : List ι) :
    playG A q (i :: w) = playG A (fireG A q i) w := rfl

lemma playG_append (q : ι → G) (w w' : List ι) : playG A q (w ++ w') = playG A (playG A q w) w' := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => exact ih _

@[simp] lemma posPlay_nil (q : ι → G) : PosPlay A q [] := trivial
@[simp] lemma posPlay_cons (q : ι → G) (i : ι) (w : List ι) :
    PosPlay A q (i :: w) ↔ 0 < q i ∧ PosPlay A (fireG A q i) w := Iff.rfl

lemma posPlay_append (q : ι → G) (w w' : List ι) :
    PosPlay A q (w ++ w') ↔ PosPlay A q w ∧ PosPlay A (playG A q w) w' := by
  induction w generalizing q with
  | nil => simp
  | cons i w ih => simp [ih, and_assoc]

/-- The level is invariant along any word. -/
lemma evG_play_delta (hA : AffData A δ) (q : ι → G) (w : List ι) :
    evG (playG A q w) δ = evG q δ := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => rw [playG_cons, ih, evG_fire_delta hA]

/-- **Count.** Along a positive play, `|N|` drops by one per letter. -/
lemma PosPlay.ncard (hA : AffData A δ) {q : ι → G} {w : List ι} (hw : PosPlay A q w)
    (hf : (Nset A q).Finite) :
    (Nset A (playG A q w)).Finite ∧ (Nset A (playG A q w)).ncard + w.length = (Nset A q).ncard := by
  induction w generalizing q with
  | nil => exact ⟨hf, by simp⟩
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := hw
    have hf' := (Nset_fire_finite_iff hA hi).2 hf
    obtain ⟨h1, h2⟩ := ih hw' hf'
    refine ⟨h1, ?_⟩
    have := Nset_fire_ncard hA hi hf
    simp only [playG_cons, List.length_cons] at h1 h2 ⊢
    omega

/-- A sort of `q` has length `|N(q)|`, and `N(q)` is finite. -/
lemma Sorted.ncard (hA : AffData A δ) {q : ι → G} {w : List ι} (hw : Sorted A q w) :
    (Nset A q).Finite ∧ (Nset A q).ncard = w.length := by
  obtain ⟨hp, hend⟩ := hw
  induction w generalizing q with
  | nil =>
    have := (Nset_eq_empty_iff hA.gcm q).2 hend
    rw [this]; exact ⟨Set.finite_empty, by simp⟩
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := hp
    obtain ⟨h1, h2⟩ := ih hw' hend
    have hf := (Nset_fire_finite_iff hA hi).1 h1
    refine ⟨hf, ?_⟩
    have := Nset_fire_ncard hA hi hf
    simp only [List.length_cons]; omega

/-- A positive play of length `|N(q)|` is a sort. -/
lemma PosPlay.sorted_of_length (hA : AffData A δ) {q : ι → G} {w : List ι} (hw : PosPlay A q w)
    (hf : (Nset A q).Finite) (hl : w.length = (Nset A q).ncard) : Sorted A q w := by
  obtain ⟨h1, h2⟩ := hw.ncard hA hf
  have h0 : (Nset A (playG A q w)).ncard = 0 := by omega
  have he : Nset A (playG A q w) = ∅ := (Set.ncard_eq_zero h1).1 h0
  exact ⟨hw, (Nset_eq_empty_iff hA.gcm _).1 he⟩

/-- **Sorts exist** when `N(q)` is finite. -/
lemma exists_sorted (hA : AffData A δ) : ∀ (k : ℕ) (q : ι → G), (Nset A q).Finite →
    (Nset A q).ncard = k → ∃ w, Sorted A q w := by
  intro k
  induction k with
  | zero =>
    intro q hf hk
    have he : Nset A q = ∅ := (Set.ncard_eq_zero hf).1 hk
    exact ⟨[], trivial, (Nset_eq_empty_iff hA.gcm q).1 he⟩
  | succ k ih =>
    intro q hf hk
    have hne : Nset A q ≠ ∅ := by
      intro h; rw [h] at hk; simp at hk
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra h; push Not at h
      exact hne ((Nset_eq_empty_iff hA.gcm q).2 h)
    have hf' := (Nset_fire_finite_iff hA hi).2 hf
    have hk' := Nset_fire_ncard hA hi hf
    obtain ⟨w, hw⟩ := ih (fireG A q i) hf' (by omega)
    exact ⟨i :: w, ⟨hi, hw.1⟩, hw.2⟩

lemma exists_sorted' (hA : AffData A δ) {q : ι → G} (hf : (Nset A q).Finite) : ∃ w, Sorted A q w :=
  exists_sorted hA _ q hf rfl

/-- Every positive play extends to a sort when `N(q)` is finite. -/
lemma exists_sorted_extend (hA : AffData A δ) {q : ι → G} {w : List ι} (hw : PosPlay A q w)
    (hf : (Nset A q).Finite) : ∃ w', Sorted A q (w ++ w') ∧ Sorted A (playG A q w) w' := by
  obtain ⟨h1, -⟩ := hw.ncard hA hf
  obtain ⟨w', hw'⟩ := exists_sorted' hA h1
  refine ⟨w', ⟨(posPlay_append q w w').2 ⟨hw, hw'.1⟩, ?_⟩, hw'⟩
  rw [playG_append]; exact hw'.2

/-! ### The extended action -/

/-- Extended matrices: the functional part `S` and the register part `R`. -/
@[ext] structure EMat (ι : Type*) where
  S : Matrix ι ι ℤ
  R : Matrix ι ι ℤ

instance : Mul (EMat ι) := ⟨fun X Y => ⟨X.S * Y.S, X.S * Y.R + X.R⟩⟩
instance : One (EMat ι) := ⟨⟨1, 0⟩⟩

@[simp] lemma EMat.mul_S (X Y : EMat ι) : (X * Y).S = X.S * Y.S := rfl
@[simp] lemma EMat.mul_R (X Y : EMat ι) : (X * Y).R = X.S * Y.R + X.R := rfl
@[simp] lemma EMat.one_S : (1 : EMat ι).S = 1 := rfl
@[simp] lemma EMat.one_R : (1 : EMat ι).R = 0 := rfl

instance : Monoid (EMat ι) where
  mul_assoc X Y Z := by
    ext1
    · simp [Matrix.mul_assoc]
    · simp only [EMat.mul_R, EMat.mul_S, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  one_mul X := by ext1 <;> simp
  mul_one X := by ext1 <;> simp

/-- The functional part of the action: `q ↦ q S`. -/
def actS (X : EMat ι) (q : ι → G) : ι → G := fun j => ∑ k, X.S k j • q k

/-- The register part of the action: the fired totals `q R`. -/
def actR (X : EMat ι) (q : ι → G) : ι → G := fun j => ∑ k, X.R k j • q k

lemma actS_one (q : ι → G) : actS (1 : EMat ι) q = q := by
  funext j; simp [actS, Matrix.one_apply]

lemma actR_one (q : ι → G) : actR (1 : EMat ι) q = 0 := by
  funext j; simp [actR]

lemma actS_mul (X Y : EMat ι) (q : ι → G) : actS (X * Y) q = actS Y (actS X q) := by
  funext j
  simp only [actS, EMat.mul_S, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

lemma actR_mul (X Y : EMat ι) (q : ι → G) : actR (X * Y) q = actR X q + actR Y (actS X q) := by
  funext j
  simp only [actR, actS, EMat.mul_R, Matrix.add_apply, Matrix.mul_apply, add_smul,
    Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul, Pi.add_apply]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

/-- Equality of extended matrices from their integer actions. -/
lemma EMat.ext_act {X Y : EMat ι} (hS : ∀ q : ι → ℤ, actS X q = actS Y q)
    (hR : ∀ q : ι → ℤ, actR X q = actR Y q) : X = Y := by
  have key : ∀ (M N : Matrix ι ι ℤ), (∀ q : ι → ℤ, (fun j => ∑ k, M k j • q k) = fun j => ∑ k, N k j • q k)
      → M = N := by
    intro M N h
    ext a b
    have := congr_fun (h (Pi.single a 1)) b
    simpa [Pi.single_apply] using this
  ext1
  · exact key _ _ hS
  · exact key _ _ hR

/-- The extended matrix of one letter. -/
def letter (A : Matrix ι ι ℤ) (i : ι) : EMat ι :=
  ⟨fun k j => (if k = j then 1 else 0) - (if k = i then A j i else 0),
   fun k j => if k = i ∧ j = i then 1 else 0⟩

lemma actS_letter (i : ι) (q : ι → G) : actS (letter A i) q = fireG A q i := by
  funext j
  simp only [actS, letter, fireG, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma actR_letter (i : ι) (q : ι → G) : actR (letter A i) q = Pi.single i (q i) := by
  funext j
  simp only [actR, letter, ite_smul, one_smul, zero_smul]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- The extended matrix of a word. -/
def mats (A : Matrix ι ι ℤ) : List ι → EMat ι
  | [] => 1
  | i :: w => letter A i * mats A w

@[simp] lemma mats_nil : mats A ([] : List ι) = 1 := rfl
@[simp] lemma mats_cons (i : ι) (w : List ι) : mats A (i :: w) = letter A i * mats A w := rfl

lemma mats_append (w w' : List ι) : mats A (w ++ w') = mats A w * mats A w' := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih, mul_assoc]

/-- The fired totals of a word. -/
def regG (A : Matrix ι ι ℤ) (q : ι → G) : List ι → ι → G
  | [] => 0
  | i :: w => Pi.single i (q i) + regG A (fireG A q i) w

lemma actS_mats (q : ι → G) (w : List ι) : actS (mats A w) q = playG A q w := by
  induction w generalizing q with
  | nil => exact actS_one q
  | cons i w ih => rw [mats_cons, actS_mul, actS_letter, ih]; rfl

lemma actR_mats (q : ι → G) (w : List ι) : actR (mats A w) q = regG A q w := by
  induction w generalizing q with
  | nil => exact actR_one q
  | cons i w ih => rw [mats_cons, actR_mul, actR_letter, actS_letter, ih]; rfl

/-! ### Relations between letters -/

lemma letter_sq (hA : GCM A) (i : ι) : letter A i * letter A i = 1 := by
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · rw [actS_mul, actS_letter, actS_letter, fireG_fireG hA, actS_one]
  · rw [actR_mul, actR_letter, actR_letter, actS_letter, fireG_apply_self hA, actR_one]
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

lemma letter_comm (hA : GCM A) {i j : ι} (hij : A i j = 0) :
    letter A i * letter A j = letter A j * letter A i := by
  by_cases h : i = j
  · rw [h]
  have hji : A j i = 0 := by rw [hA.symm]; exact hij
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · simp only [actS_mul, actS_letter]
    funext c; simp only [fireG, hij, hji, smul_eq_mul]; ring
  · simp only [actR_mul, actR_letter, actS_letter]
    funext c
    simp only [fireG, hij, hji, smul_eq_mul, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp_all

lemma letter_braid (hA : GCM A) {i j : ι} (hij : A i j = -1) :
    letter A i * letter A j * letter A i = letter A j * letter A i * letter A j := by
  have hne : i ≠ j := by
    rintro rfl; rw [hA.diag] at hij; norm_num at hij
  have hji : A j i = -1 := by rw [hA.symm]; exact hij
  have hii := hA.diag i
  have hjj := hA.diag j
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · simp only [actS_mul, actS_letter]
    funext c; simp only [fireG, hij, hji, hii, hjj, smul_eq_mul]; ring
  · simp only [actR_mul, actR_letter, actS_mul, actS_letter]
    funext c
    simp only [fireG, hij, hji, hii, hjj, smul_eq_mul, Pi.add_apply, Pi.single_apply]
    by_cases hci : c = i
    · subst hci; simp [hne]; ring
    · by_cases hcj : c = j
      · subst hcj; simp [hne.symm]; ring
      · simp [hci, hcj]

lemma fireG_comm (hA : GCM A) {i j : ι} (hij : A i j = 0) (q : ι → G) :
    fireG A (fireG A q i) j = fireG A (fireG A q j) i := by
  rw [← actS_letter, ← actS_letter, ← actS_letter (A := A) j, ← actS_letter (A := A) i,
    ← actS_mul, ← actS_mul, letter_comm hA hij]

lemma fireG_three (a b c : ι) (q : ι → G) :
    fireG A (fireG A (fireG A q a) b) c = actS (letter A a * letter A b * letter A c) q := by
  simp only [actS_mul, actS_letter]

lemma fireG_braid (hA : GCM A) {i j : ι} (hij : A i j = -1) (q : ι → G) :
    fireG A (fireG A (fireG A q i) j) i = fireG A (fireG A (fireG A q j) i) j := by
  rw [fireG_three, fireG_three, letter_braid hA hij]

/-! ### Uniqueness of the sorting action -/

/-- A coupling `-2` and two positive coordinates are impossible at negative level. -/
lemma not_both_pos_of_neg_two (hA : AffData A δ) {i j : ι} (hij : i ≠ j) (h2 : A i j = -2)
    {q : ι → G} (hlev : evG q δ < 0) (hi : 0 < q i) (hj : 0 < q j) : False := by
  have hG := hA.gcm
  have hQ : Q A (e i + e j) (e i + e j) = 0 := by
    rw [Q_add_self hG, Q_e_e hG, Q_e_e hG, Q_e_e', h2]; norm_num
  have hne : e i + e j ≠ 0 := by
    intro h
    have := congr_fun h i
    simp [e, hij] at this
  have hall : ∀ k, k = i ∨ k = j := by
    by_contra hk; push Not at hk
    obtain ⟨k, hki, hkj⟩ := hk
    have := hA.proper _ hne ⟨k, by simp [e, hki, hkj]⟩
    omega
  have hsum : ∀ f : ι → ℤ, ∑ k, f k = f i + f j := fun f =>
    Fintype.sum_eq_add i j hij fun k hk => absurd (hall k) (by tauto)
  have hrow := hA.null i
  rw [hsum, hG.diag, h2] at hrow
  have hδ : δ i = δ j := by linarith
  have hsumG : ∀ f : ι → G, ∑ k, f k = f i + f j := fun f =>
    Fintype.sum_eq_add i j hij fun k hk => absurd (hall k) (by tauto)
  unfold evG at hlev
  rw [hsumG, ← hδ, ← smul_add] at hlev
  have : 0 < δ i • (q i + q j) := zsmul_pos (add_pos hi hj) (hA.pos i)
  exact absurd hlev (not_lt.2 this.le)

/-- **(c) Uniqueness of the sorting action.** At negative level, any two sorts of `q` have the same
extended action (the matrices of the functional and of the per-node fired totals). -/
theorem sorted_unique (hA : AffData A δ) :
    ∀ (k : ℕ) (q : ι → G), evG q δ < 0 → (Nset A q).Finite → (Nset A q).ncard = k →
      ∀ w w', Sorted A q w → Sorted A q w' → mats A w = mats A w' := by
  have hG := hA.gcm
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q hlev hf hk w w' hw hw'
  match w, w', hw, hw' with
  | [], [], _, _ => rfl
  | [], j :: _, hw, hw' => exact absurd (hw.2 j) (not_le.2 hw'.1.1)
  | i :: _, [], hw, hw' => exact absurd (hw'.2 i) (not_le.2 hw.1.1)
  | i :: w₁, j :: w₂, hw, hw' =>
    have hi : 0 < q i := hw.1.1
    have hj : 0 < q j := hw'.1.1
    have hw₁ : Sorted A (fireG A q i) w₁ := ⟨hw.1.2, hw.2⟩
    have hw₂ : Sorted A (fireG A q j) w₂ := ⟨hw'.1.2, hw'.2⟩
    have hfi := (Nset_fire_finite_iff hA hi).2 hf
    have hfj := (Nset_fire_finite_iff hA hj).2 hf
    have hki := Nset_fire_ncard hA hi hf
    have hkj := Nset_fire_ncard hA hj hf
    have hlevi : evG (fireG A q i) δ < 0 := by rw [evG_fire_delta hA]; exact hlev
    have hlevj : evG (fireG A q j) δ < 0 := by rw [evG_fire_delta hA]; exact hlev
    by_cases hij : i = j
    · subst hij
      rw [mats_cons, mats_cons, ih _ (by omega) (fireG A q i) hlevi hfi rfl w₁ w₂ hw₁ hw₂]
    have hle : -2 ≤ A i j := neg_two_le hA i j
    have hoff : A i j ≤ 0 := hG.off i j hij
    have hji : A j i = A i j := hG.symm j i
    rcases (show A i j = 0 ∨ A i j = -1 ∨ A i j = -2 by omega) with h0 | h1 | h2
    · -- commuting letters
      have hj' : 0 < fireG A q i j := by simp only [fireG, hji, h0, zero_smul, sub_zero]; exact hj
      have hi' : 0 < fireG A q j i := by simp only [fireG, h0, zero_smul, sub_zero]; exact hi
      set r := fireG A (fireG A q i) j with hr
      have hr' : fireG A (fireG A q j) i = r := (fireG_comm hG h0 q).symm
      have hfr := (Nset_fire_finite_iff hA hj').2 hfi
      have hkr := Nset_fire_ncard hA hj' hfi
      obtain ⟨u, hu⟩ := exists_sorted' hA hfr
      have hs1 : Sorted A (fireG A q i) (j :: u) := ⟨⟨hj', hu.1⟩, hu.2⟩
      have hs2 : Sorted A (fireG A q j) (i :: u) := ⟨⟨hi', by rw [hr']; exact hu.1⟩,
        by simp only [playG_cons]; rw [hr']; exact hu.2⟩
      have e1 := ih _ (by omega) (fireG A q i) hlevi hfi rfl w₁ (j :: u) hw₁ hs1
      have e2 := ih _ (by omega) (fireG A q j) hlevj hfj rfl w₂ (i :: u) hw₂ hs2
      rw [mats_cons, mats_cons, e1, e2, mats_cons, mats_cons, ← mul_assoc, ← mul_assoc,
        letter_comm hG h0]
    · -- braid letters
      have hii := hG.diag i
      have hjj := hG.diag j
      have hj' : 0 < fireG A q i j := by
        simp only [fireG, hji, h1, neg_smul, one_smul, sub_neg_eq_add]; exact add_pos hj hi
      have hi'' : 0 < fireG A (fireG A q i) j i := by
        simp only [fireG, hji, h1, hii, neg_smul, one_smul, sub_neg_eq_add, smul_add, two_smul]
        convert hj using 1; abel
      have hi' : 0 < fireG A q j i := by
        simp only [fireG, h1, neg_smul, one_smul, sub_neg_eq_add]; exact add_pos hi hj
      have hj'' : 0 < fireG A (fireG A q j) i j := by
        simp only [fireG, hji, h1, hjj, neg_smul, one_smul, sub_neg_eq_add, smul_add, two_smul]
        convert hi using 1; abel
      set r := fireG A (fireG A (fireG A q i) j) i with hr
      have hr' : fireG A (fireG A (fireG A q j) i) j = r := (fireG_braid hG h1 q).symm
      have hf2 := (Nset_fire_finite_iff hA hj').2 hfi
      have hk2 := Nset_fire_ncard hA hj' hfi
      have hfr := (Nset_fire_finite_iff hA hi'').2 hf2
      have hkr := Nset_fire_ncard hA hi'' hf2
      obtain ⟨u, hu⟩ := exists_sorted' hA hfr
      have hs1 : Sorted A (fireG A q i) (j :: i :: u) := ⟨⟨hj', hi'', hu.1⟩, hu.2⟩
      have hs2 : Sorted A (fireG A q j) (i :: j :: u) := ⟨⟨hi', hj'', by rw [hr']; exact hu.1⟩,
        by simp only [playG_cons]; rw [hr']; exact hu.2⟩
      have e1 := ih _ (by omega) (fireG A q i) hlevi hfi rfl w₁ (j :: i :: u) hw₁ hs1
      have e2 := ih _ (by omega) (fireG A q j) hlevj hfj rfl w₂ (i :: j :: u) hw₂ hs2
      rw [mats_cons, mats_cons, e1, e2]
      simp only [mats_cons, ← mul_assoc]
      rw [letter_braid hG h1]
    · exact (not_both_pos_of_neg_two hA hij h2 hlev hi hj).elim

/-- The extended action of the sorts of `q`. -/
def IsAct (A : Matrix ι ι ℤ) (q : ι → G) (X : EMat ι) : Prop := ∃ w, Sorted A q w ∧ mats A w = X

lemma IsAct.unique (hA : AffData A δ) {q : ι → G} (hlev : evG q δ < 0) {X Y : EMat ι}
    (hX : IsAct A q X) (hY : IsAct A q Y) : X = Y := by
  obtain ⟨w, hw, rfl⟩ := hX
  obtain ⟨w', hw', rfl⟩ := hY
  obtain ⟨hf, -⟩ := hw.ncard hA
  exact sorted_unique hA _ q hlev hf rfl w w' hw hw'

lemma isAct_nil {q : ι → G} (hq : ∀ j, q j ≤ 0) : IsAct A q 1 := ⟨[], ⟨trivial, hq⟩, rfl⟩

/-- **One signed preliminary letter.** -/
lemma isAct_pre (hA : AffData A δ) {q : ι → G} (hlev : evG q δ < 0) {i : ι} (hi : q i ≠ 0)
    {X : EMat ι} (hX : IsAct A (fireG A q i) X) : IsAct A q (letter A i * X) := by
  have hG := hA.gcm
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · -- `q i < 0`: the letter is positive at `fireG q i`
    obtain ⟨w, hw, rfl⟩ := hX
    have hpos' : 0 < fireG A q i i := by rw [fireG_apply_self hG]; exact neg_pos.2 hneg
    obtain ⟨hf1, -⟩ := hw.ncard hA
    have hf : (Nset A q).Finite := by
      have := (Nset_fire_finite_iff hA hpos').2 hf1
      rwa [fireG_fireG hG] at this
    obtain ⟨u, hu⟩ := exists_sorted' hA hf
    have hsu : Sorted A (fireG A q i) (i :: u) :=
      ⟨⟨hpos', by rw [fireG_fireG hG]; exact hu.1⟩, by simp only [playG_cons, fireG_fireG hG]; exact hu.2⟩
    have hlev' : evG (fireG A q i) δ < 0 := by rw [evG_fire_delta hA]; exact hlev
    have := IsAct.unique hA hlev' ⟨w, hw, rfl⟩ ⟨i :: u, hsu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [this, mats_cons, ← mul_assoc, letter_sq hG, one_mul]
  · obtain ⟨w, hw, rfl⟩ := hX
    exact ⟨i :: w, ⟨⟨hpos, hw.1⟩, hw.2⟩, rfl⟩

/-- A functional is *regular* if no coordinate vanishes after any word. -/
def Regular (A : Matrix ι ι ℤ) (q : ι → G) : Prop := ∀ (w : List ι) (i : ι), playG A q w i ≠ 0

/-- **Signed preliminary words.** For a regular functional at negative level, a word `E` followed by a
sort of `q ∘ E` has the extended action of the sorts of `q`. -/
theorem isAct_word (hA : AffData A δ) {q : ι → G} (hlev : evG q δ < 0) (hreg : Regular A q) :
    ∀ (E : List ι) {X : EMat ι}, IsAct A (playG A q E) X → IsAct A q (mats A E * X) := by
  intro E
  induction E generalizing q with
  | nil => intro X hX; simpa using hX
  | cons i E ih =>
    intro X hX
    have hlev' : evG (fireG A q i) δ < 0 := by rw [evG_fire_delta hA]; exact hlev
    have hreg' : Regular A (fireG A q i) := fun w j => hreg (i :: w) j
    have h1 := ih hlev' hreg' hX
    have h2 := isAct_pre hA hlev (hreg [] i) h1
    rwa [mats_cons, mul_assoc]

/-! ### The prefix property -/

variable {G' : Type*} [AddCommGroup G'] [LinearOrder G'] [IsOrderedAddMonoid G']

/-- **(d) Monotonicity of positive plays.** If every nonnegative norm-2 vector on which `q` is positive is
also positive for `q'`, then every positive play of `q` is a positive play of `q'`. -/
theorem posPlay_mono (hA : AffData A δ) :
    ∀ (w : List ι) {q : ι → G} {q' : ι → G'}, (∀ z ∈ S A, 0 < evG q z → 0 < evG q' z) →
      PosPlay A q w → PosPlay A q' w := by
  have hG := hA.gcm
  intro w
  induction w with
  | nil => intros; trivial
  | cons i w ih =>
    intro q q' h hw
    obtain ⟨hi, hw'⟩ := hw
    have hi' : 0 < q' i := by
      have := h (e i) (e_mem hG i) (by rw [evG_e]; exact hi)
      rwa [evG_e] at this
    refine ⟨hi', ih ?_ hw'⟩
    intro z hz hpos
    rw [evG_fire hG] at hpos ⊢
    have hzi : z ≠ e i := by
      rintro rfl
      rw [refl_e hG, evG_neg, evG_e] at hpos
      exact absurd hpos (not_lt.2 (neg_nonpos.2 hi.le))
    exact h _ (refl_mem_aff hA hz hzi).1 hpos

/-- **(d) The prefix property.** If `N(q) ⊆ N(q')` and `N(q')` is finite, then every sort `w` of `q` is the
prefix of a sort of `q'`, and at negative level the action of `q'` factors through `w`. -/
theorem prefix_property (hA : AffData A δ) {q q' : ι → G}
    (h : ∀ z ∈ S A, 0 < evG q z → 0 < evG q' z) (hf : (Nset A q').Finite) {w : List ι}
    (hw : Sorted A q w) : ∃ w', Sorted A q' (w ++ w') ∧ Sorted A (playG A q' w) w' :=
  exists_sorted_extend hA (posPlay_mono hA w h hw.1) hf

theorem isAct_prefix (hA : AffData A δ) {q q' : ι → G} (hlev : evG q' δ < 0)
    (h : ∀ z ∈ S A, 0 < evG q z → 0 < evG q' z) {X Y : EMat ι} (hX : IsAct A q X)
    (hY : IsAct A q' Y) : ∃ w, Sorted A q w ∧ mats A w = X ∧ PosPlay A q' w ∧
      ∃ Z, IsAct A (playG A q' w) Z ∧ Y = X * Z := by
  obtain ⟨w, hw, rfl⟩ := hX
  obtain ⟨v, hv, rfl⟩ := hY
  obtain ⟨hf, -⟩ := hv.ncard hA
  obtain ⟨w', h1, h2⟩ := prefix_property hA h hf hw
  refine ⟨w, hw, rfl, posPlay_mono hA w h hw.1, mats A w', ⟨w', h2, rfl⟩, ?_⟩
  rw [← mats_append]
  exact sorted_unique hA _ q' hlev hf rfl v (w ++ w') hv h1

end Affine

end QuiverMutation
