import QuiverMutation.SkewUG.AffRootsS

/-!
# Sorting plays, symmetrizable form: braids of length 4 and 6 (port of `Affine/Sort.lean`)

Setting of `AffRootsS.lean`: `AffDataS A d δ` (a connected affine symmetrizable GCM in the convention of
`IsRR A`), functionals played with the template's generic `fireG` at the matrix `Aᵀ`. Plays, sorts, extended
matrices `EMat`, `letter`, `mats` are the template's generic definitions (`Affine.playG`, `Affine.Sorted`, …).

**New relations** (generic in the game matrix `M`, diagonal `2`):
* `letter_sqS`, `letter_commS` (coupling `0`), `letter_braid3S` (coupling `(-1,-1)`);
* **`letter_braid4S`**: `(ij)² = (ji)²` for couplings `(M i j, M j i) = (-2,-1)`;
* **`letter_braid6S`**: `(ij)³ = (ji)³` for couplings `(M i j, M j i) = (-3,-1)`.
In each case both alternating words are positive plays from any `q` with `q_i, q_j > 0`
(`braid3_pos`, `braid4_pos`, `braid6_pos`; fired values `x, y+x, 2x+3y, x+2y, x+3y, y` for length `6`).

**Uniqueness.** On affine data the couplings `a_ij a_ji` lie in `{0,1,2,3,4}` (`coupling_le_four`, from
positive semidefiniteness of `a e_i + 2 e_j`, `a = -a_ij`), and coupling `4` with two positive coordinates is
impossible at negative level (`not_both_pos_of_four`: the component is `{i,j}` and the level is positive).
Hence (`exists_braidS`) two positive nodes always start two positive alternating words with equal extended
matrices, and
* **`sorted_uniqueS`**: at negative level, all sorts of `q` have the same extended action;
* `isAct_wordS` (signed preliminary words), `posPlay_monoS`, `prefix_propertyS`, `isAct_prefixS`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d δ : ι → ℤ}
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-! ### Plays at the transposed matrix -/

/-- The level is invariant along any word. -/
lemma evG_play_deltaS (hnull : ∀ i, ∑ j, A i j * δ j = 0) (q : ι → G) (w : List ι) :
    evG (playG A.transpose q w) δ = evG q δ := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => rw [playG_cons, ih, evG_fire_deltaS hnull]

/-- **Count.** Along a positive play, `|N|` drops by one per letter. -/
lemma posPlay_ncardS (h : SGCM A d) {q : ι → G} {w : List ι} (hw : PosPlay A.transpose q w)
    (hf : (NsetS A q).Finite) :
    (NsetS A (playG A.transpose q w)).Finite ∧
      (NsetS A (playG A.transpose q w)).ncard + w.length = (NsetS A q).ncard := by
  induction w generalizing q with
  | nil => exact ⟨hf, by simp⟩
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := hw
    have hf' := (NsetS_fire_finite_iff h hi).2 hf
    obtain ⟨h1, h2⟩ := ih hw' hf'
    refine ⟨h1, ?_⟩
    have := NsetS_fire_ncard h hi hf
    simp only [playG_cons, List.length_cons] at h1 h2 ⊢
    omega

/-- A sort of `q` has length `|N(q)|`, and `N(q)` is finite. -/
lemma sorted_ncardS (h : SGCM A d) {q : ι → G} {w : List ι} (hw : Sorted A.transpose q w) :
    (NsetS A q).Finite ∧ (NsetS A q).ncard = w.length := by
  obtain ⟨hp, hend⟩ := hw
  induction w generalizing q with
  | nil =>
    have := (NsetS_eq_empty_iff (A := A) q).2 hend
    rw [this]; exact ⟨Set.finite_empty, by simp⟩
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := hp
    obtain ⟨h1, h2⟩ := ih hw' hend
    have hf := (NsetS_fire_finite_iff h hi).1 h1
    refine ⟨hf, ?_⟩
    have := NsetS_fire_ncard h hi hf
    simp only [List.length_cons]; omega

/-- A positive play of length `|N(q)|` is a sort. -/
lemma posPlay_sorted_of_lengthS (h : SGCM A d) {q : ι → G} {w : List ι} (hw : PosPlay A.transpose q w)
    (hf : (NsetS A q).Finite) (hl : w.length = (NsetS A q).ncard) : Sorted A.transpose q w := by
  obtain ⟨h1, h2⟩ := posPlay_ncardS h hw hf
  have h0 : (NsetS A (playG A.transpose q w)).ncard = 0 := by omega
  have he : NsetS A (playG A.transpose q w) = ∅ := (Set.ncard_eq_zero h1).1 h0
  exact ⟨hw, (NsetS_eq_empty_iff _).1 he⟩

/-- **Sorts exist** when `N(q)` is finite. -/
lemma exists_sortedS (h : SGCM A d) : ∀ (k : ℕ) (q : ι → G), (NsetS A q).Finite →
    (NsetS A q).ncard = k → ∃ w, Sorted A.transpose q w := by
  intro k
  induction k with
  | zero =>
    intro q hf hk
    have he : NsetS A q = ∅ := (Set.ncard_eq_zero hf).1 hk
    exact ⟨[], trivial, (NsetS_eq_empty_iff q).1 he⟩
  | succ k ih =>
    intro q hf hk
    have hne : NsetS A q ≠ ∅ := by
      intro h; rw [h] at hk; simp at hk
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra h; push Not at h
      exact hne ((NsetS_eq_empty_iff q).2 h)
    have hf' := (NsetS_fire_finite_iff h hi).2 hf
    have hk' := NsetS_fire_ncard h hi hf
    obtain ⟨w, hw⟩ := ih (fireG A.transpose q i) hf' (by omega)
    exact ⟨i :: w, ⟨hi, hw.1⟩, hw.2⟩

lemma exists_sortedS' (h : SGCM A d) {q : ι → G} (hf : (NsetS A q).Finite) :
    ∃ w, Sorted A.transpose q w :=
  exists_sortedS h _ q hf rfl

/-- Every positive play extends to a sort when `N(q)` is finite. -/
lemma exists_sorted_extendS (h : SGCM A d) {q : ι → G} {w : List ι} (hw : PosPlay A.transpose q w)
    (hf : (NsetS A q).Finite) :
    ∃ w', Sorted A.transpose q (w ++ w') ∧ Sorted A.transpose (playG A.transpose q w) w' := by
  obtain ⟨h1, -⟩ := posPlay_ncardS h hw hf
  obtain ⟨w', hw'⟩ := exists_sortedS' h h1
  refine ⟨w', ⟨(posPlay_append q w w').2 ⟨hw, hw'.1⟩, ?_⟩, hw'⟩
  rw [playG_append]; exact hw'.2

/-! ### Relations between letters (generic game matrix `M` with diagonal `2`) -/

section Relations

variable {M : Matrix ι ι ℤ}

lemma letter_sqS {i : ι} (hii : M i i = 2) : letter M i * letter M i = 1 := by
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · rw [actS_mul, actS_letter, actS_letter, actS_one]
    funext c; simp only [fireG, hii, smul_eq_mul]; ring
  · rw [actR_mul, actR_letter, actR_letter, actS_letter, actR_one]
    funext c; by_cases hc : c = i
    · subst hc; simp [fireG, hii]; ring
    · simp [hc]

lemma letter_commS {i j : ι} (hij : M i j = 0) (hji : M j i = 0) :
    letter M i * letter M j = letter M j * letter M i := by
  by_cases h : i = j
  · rw [h]
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · simp only [actS_mul, actS_letter]
    funext c; simp only [fireG, hij, hji, smul_eq_mul]; ring
  · simp only [actR_mul, actR_letter, actS_letter]
    funext c
    simp only [fireG, hij, hji, smul_eq_mul, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp_all

lemma letter_braid3S {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -1)
    (hji : M j i = -1) :
    letter M i * letter M j * letter M i = letter M j * letter M i * letter M j := by
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · simp only [actS_mul, actS_letter]
    funext c; simp only [fireG, hij, hji, hii, hjj, smul_eq_mul]; ring
  · simp only [actR_mul, actR_letter, actS_mul, actS_letter]
    funext c
    simp only [fireG, hij, hji, hii, hjj, smul_eq_mul, Pi.add_apply, Pi.single_apply]
    by_cases hci : c = i
    · subst hci; simp [hne]; ring
    · by_cases hcj : c = j
      · subst hcj; simp [Ne.symm hne]; ring
      · simp [hci, hcj]

/-- **Braid relation of length 4** (couplings `-2, -1`). -/
lemma letter_braid4S {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -2)
    (hji : M j i = -1) :
    letter M i * letter M j * letter M i * letter M j =
      letter M j * letter M i * letter M j * letter M i := by
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · simp only [actS_mul, actS_letter]
    funext c; simp only [fireG, hij, hji, hii, hjj, smul_eq_mul]; ring
  · simp only [actR_mul, actR_letter, actS_mul, actS_letter]
    funext c
    simp only [fireG, hij, hji, hii, hjj, smul_eq_mul, Pi.add_apply, Pi.single_apply]
    by_cases hci : c = i
    · subst hci; simp [hne]; ring
    · by_cases hcj : c = j
      · subst hcj; simp [Ne.symm hne]; ring
      · simp [hci, hcj]

/-- **Braid relation of length 6** (couplings `-3, -1`). -/
lemma letter_braid6S {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -3)
    (hji : M j i = -1) :
    letter M i * letter M j * letter M i * letter M j * letter M i * letter M j =
      letter M j * letter M i * letter M j * letter M i * letter M j * letter M i := by
  refine EMat.ext_act (fun q => ?_) (fun q => ?_)
  · simp only [actS_mul, actS_letter]
    funext c; simp only [fireG, hij, hji, hii, hjj, smul_eq_mul]; ring
  · simp only [actR_mul, actR_letter, actS_mul, actS_letter]
    funext c
    simp only [fireG, hij, hji, hii, hjj, smul_eq_mul, Pi.add_apply, Pi.single_apply]
    by_cases hci : c = i
    · subst hci; simp [hne]; ring
    · by_cases hcj : c = j
      · subst hcj; simp [Ne.symm hne]; ring
      · simp [hci, hcj]

/-! ### Positivity of the alternating words -/

lemma comb_pos {x y : G} (hx : 0 < x) (hy : 0 < y) {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h : 0 < m + n) : 0 < m • x + n • y := by
  rcases lt_or_eq_of_le hm with hm' | hm'
  · exact add_pos_of_pos_of_nonneg (zsmul_pos hx hm') (zsmul_nonneg hy.le hn)
  · subst hm'
    rw [zero_smul, zero_add]
    exact zsmul_pos hy (by omega)

/-- Positivity of a value given as a nonnegative combination. -/
lemma pos_of_eq_comb {v x y : G} (hx : 0 < x) (hy : 0 < y) (m n : ℤ) (he : v = m • x + n • y)
    (hm : 0 ≤ m := by norm_num) (hn : 0 ≤ n := by norm_num) (h : 0 < m + n := by norm_num) : 0 < v := by
  rw [he]; exact comb_pos hx hy hm hn h

lemma comm_pos {i j : ι} (hji : M j i = 0) {q : ι → G} (hx : 0 < q i) (hy : 0 < q j) :
    PosPlay M q [i, j] := by
  simp only [posPlay_cons, posPlay_nil, and_true]
  refine ⟨hx, ?_⟩
  simp only [fireG, hji, zero_smul, sub_zero]; exact hy

lemma braid3_pos {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -1)
    (hji : M j i = -1) {q : ι → G} (hx : 0 < q i) (hy : 0 < q j) : PosPlay M q [i, j, i] := by
  simp only [posPlay_cons, posPlay_nil, and_true]
  refine ⟨hx, pos_of_eq_comb hx hy 1 1 ?_, pos_of_eq_comb hx hy 0 1 ?_⟩ <;>
    · simp only [fireG, hij, hji, hii, hjj]; module

lemma braid4_pos {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -2)
    (hji : M j i = -1) {q : ι → G} (hx : 0 < q i) (hy : 0 < q j) : PosPlay M q [i, j, i, j] := by
  simp only [posPlay_cons, posPlay_nil, and_true]
  refine ⟨hx, pos_of_eq_comb hx hy 1 1 ?_, pos_of_eq_comb hx hy 1 2 ?_, pos_of_eq_comb hx hy 0 1 ?_⟩ <;>
    · simp only [fireG, hij, hji, hii, hjj]; module

lemma braid4_pos' {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -2)
    (hji : M j i = -1) {q : ι → G} (hx : 0 < q i) (hy : 0 < q j) : PosPlay M q [j, i, j, i] := by
  simp only [posPlay_cons, posPlay_nil, and_true]
  refine ⟨hy, pos_of_eq_comb hx hy 1 2 ?_, pos_of_eq_comb hx hy 1 1 ?_, pos_of_eq_comb hx hy 1 0 ?_⟩ <;>
    · simp only [fireG, hij, hji, hii, hjj]; module

lemma braid6_pos {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -3)
    (hji : M j i = -1) {q : ι → G} (hx : 0 < q i) (hy : 0 < q j) : PosPlay M q [i, j, i, j, i, j] := by
  simp only [posPlay_cons, posPlay_nil, and_true]
  refine ⟨hx, pos_of_eq_comb hx hy 1 1 ?_, pos_of_eq_comb hx hy 2 3 ?_, pos_of_eq_comb hx hy 1 2 ?_,
    pos_of_eq_comb hx hy 1 3 ?_, pos_of_eq_comb hx hy 0 1 ?_⟩ <;>
    · simp only [fireG, hij, hji, hii, hjj]; module

lemma braid6_pos' {i j : ι} (hne : i ≠ j) (hii : M i i = 2) (hjj : M j j = 2) (hij : M i j = -3)
    (hji : M j i = -1) {q : ι → G} (hx : 0 < q i) (hy : 0 < q j) : PosPlay M q [j, i, j, i, j, i] := by
  simp only [posPlay_cons, posPlay_nil, and_true]
  refine ⟨hy, pos_of_eq_comb hx hy 1 3 ?_, pos_of_eq_comb hx hy 1 2 ?_, pos_of_eq_comb hx hy 2 3 ?_,
    pos_of_eq_comb hx hy 1 1 ?_, pos_of_eq_comb hx hy 1 0 ?_⟩ <;>
    · simp only [fireG, hij, hji, hii, hjj]; module

end Relations

/-! ### Couplings on affine data -/

section Coupling

variable (hA : AffDataS A d δ)
include hA

lemma sum_two {i j : ι} (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j) {R : Type*} [AddCommMonoid R]
    (f : ι → R) : ∑ k, f k = f i + f j :=
  Fintype.sum_eq_add i j hij fun k hk => absurd (hall k) (by tauto)

/-- The test vector `a e_i + 2 e_j` (`a = -a_ij`): `(A x)_i = 0` and `Q(x,x) = 2 d_j (4 - a_ij a_ji)`. -/
lemma Q_test {i j : ι} (hij : i ≠ j) :
    Q (DA A d) ((-A i j) • UGFinite.e i + (2 : ℤ) • UGFinite.e j)
      ((-A i j) • UGFinite.e i + (2 : ℤ) • UGFinite.e j) = 2 * d j * (4 - A i j * A j i) := by
  have h := hA.sgcm
  set x := (-A i j) • UGFinite.e i + (2 : ℤ) • UGFinite.e j with hx
  have hAx : ∀ k, ∑ l, A k l * x l = -A i j * A k i + 2 * A k j := by
    intro k
    simp only [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [show (∑ l, A k l * (-A i j * UGFinite.e i l)) = -A i j * ∑ l, A k l * UGFinite.e i l by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring,
      show (∑ l, A k l * (2 * UGFinite.e j l)) = 2 * ∑ l, A k l * UGFinite.e j l by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring,
      sum_C_e, sum_C_e]
  rw [hx, Q_add_left', Q_smul_left', Q_smul_left', Q_e_left', Q_e_left', ← hx, hAx, hAx, h.diag, h.diag]
  have hs := h.sym j i
  nlinarith [hs]

lemma coupling_le_four {i j : ι} (hij : i ≠ j) : A i j * A j i ≤ 4 := by
  have h1 := hA.psd ((-A i j) • UGFinite.e i + (2 : ℤ) • UGFinite.e j)
  rw [Q_test hA hij] at h1
  have := hA.sgcm.pos j
  nlinarith

/-- Coupling `4` and two positive coordinates are impossible at negative level. -/
lemma not_both_pos_of_four {i j : ι} (hij : i ≠ j) (h4 : A i j * A j i = 4) {q : ι → G}
    (hlev : evG q δ < 0) (hi : 0 < q i) (hj : 0 < q j) : False := by
  have hQ := Q_test hA hij
  rw [h4, sub_self, mul_zero] at hQ
  set x := (-A i j) • UGFinite.e i + (2 : ℤ) • UGFinite.e j with hx
  have hxj : x j = 2 := by simp [hx, e_apply, Ne.symm hij]
  have hne : x ≠ 0 := fun h0 => by rw [h0] at hxj; simp at hxj
  have hall : ∀ k, k = i ∨ k = j := by
    by_contra hk; push Not at hk
    obtain ⟨k, hki, hkj⟩ := hk
    have := hA.proper x hne ⟨k, by simp [hx, e_apply, hki, hkj]⟩
    omega
  have hsum := sum_two hA hij hall (fun k => δ k • q k)
  unfold evG at hlev
  rw [hsum] at hlev
  have : 0 < δ i • q i + δ j • q j := add_pos (zsmul_pos hi (hA.pos i)) (zsmul_pos hj (hA.pos j))
  exact absurd hlev (not_lt.2 this.le)

/-- The couplings of two distinct nodes of an affine component. -/
lemma coupling_cases {i j : ι} (hij : i ≠ j) :
    (A i j = 0 ∧ A j i = 0) ∨ (A i j = -1 ∧ A j i = -1) ∨ (A i j = -1 ∧ A j i = -2) ∨
      (A i j = -2 ∧ A j i = -1) ∨ (A i j = -1 ∧ A j i = -3) ∨ (A i j = -3 ∧ A j i = -1) ∨
      A i j * A j i = 4 := by
  have h := hA.sgcm
  have h4 := coupling_le_four hA hij
  have ha := h.off i j hij
  have hb := h.off j i (Ne.symm hij)
  have hz := h.zero_iff i j
  by_cases h0 : A i j = 0
  · exact Or.inl ⟨h0, hz.1 h0⟩
  have hb0 : A j i ≠ 0 := fun h' => h0 (hz.2 h')
  by_cases hp : A i j * A j i = 4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))
  have h3 : A i j * A j i ≤ 3 := by omega
  have ha1 : A i j ≤ -1 := by omega
  have hb1 : A j i ≤ -1 := by omega
  have ha3 : -3 ≤ A i j := by nlinarith
  have hb3 : -3 ≤ A j i := by nlinarith
  generalize A i j = a at *
  generalize A j i = b at *
  interval_cases a <;> interval_cases b <;> simp_all

/-- **Two positive nodes start positive alternating words with equal extended matrices.** -/
lemma exists_braidS {i j : ι} (hij : i ≠ j) {q : ι → G} (hlev : evG q δ < 0) (hi : 0 < q i)
    (hj : 0 < q j) :
    ∃ P1 P2 : List ι, PosPlay A.transpose q (i :: P1) ∧ PosPlay A.transpose q (j :: P2) ∧
      mats A.transpose (i :: P1) = mats A.transpose (j :: P2) := by
  have h := hA.sgcm
  have hii : A.transpose i i = 2 := h.diag i
  have hjj : A.transpose j j = 2 := h.diag j
  have tij : A.transpose i j = A j i := rfl
  have tji : A.transpose j i = A i j := rfl
  rcases coupling_cases hA hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h4
  · refine ⟨[j], [i], comm_pos (by rw [tji, h1]) hi hj, comm_pos (by rw [tij, h2]) hj hi, ?_⟩
    simp only [mats_cons, mats_nil, mul_one]
    exact letter_commS (by rw [tij, h2]) (by rw [tji, h1])
  · refine ⟨[j, i], [i, j], braid3_pos hij hii hjj (by rw [tij, h2]) (by rw [tji, h1]) hi hj,
      braid3_pos (Ne.symm hij) hjj hii (by rw [tji, h1]) (by rw [tij, h2]) hj hi, ?_⟩
    simp only [mats_cons, mats_nil, mul_one, ← mul_assoc]
    exact letter_braid3S hij hii hjj (by rw [tij, h2]) (by rw [tji, h1])
  · refine ⟨[j, i, j], [i, j, i], braid4_pos hij hii hjj (by rw [tij, h2]) (by rw [tji, h1]) hi hj,
      braid4_pos' hij hii hjj (by rw [tij, h2]) (by rw [tji, h1]) hi hj, ?_⟩
    simp only [mats_cons, mats_nil, mul_one, ← mul_assoc]
    exact letter_braid4S hij hii hjj (by rw [tij, h2]) (by rw [tji, h1])
  · refine ⟨[j, i, j], [i, j, i],
      braid4_pos' (Ne.symm hij) hjj hii (by rw [tji, h1]) (by rw [tij, h2]) hj hi,
      braid4_pos (Ne.symm hij) hjj hii (by rw [tji, h1]) (by rw [tij, h2]) hj hi, ?_⟩
    simp only [mats_cons, mats_nil, mul_one, ← mul_assoc]
    exact (letter_braid4S (Ne.symm hij) hjj hii (by rw [tji, h1]) (by rw [tij, h2])).symm
  · refine ⟨[j, i, j, i, j], [i, j, i, j, i],
      braid6_pos hij hii hjj (by rw [tij, h2]) (by rw [tji, h1]) hi hj,
      braid6_pos' hij hii hjj (by rw [tij, h2]) (by rw [tji, h1]) hi hj, ?_⟩
    simp only [mats_cons, mats_nil, mul_one, ← mul_assoc]
    exact letter_braid6S hij hii hjj (by rw [tij, h2]) (by rw [tji, h1])
  · refine ⟨[j, i, j, i, j], [i, j, i, j, i],
      braid6_pos' (Ne.symm hij) hjj hii (by rw [tji, h1]) (by rw [tij, h2]) hj hi,
      braid6_pos (Ne.symm hij) hjj hii (by rw [tji, h1]) (by rw [tij, h2]) hj hi, ?_⟩
    simp only [mats_cons, mats_nil, mul_one, ← mul_assoc]
    exact (letter_braid6S (Ne.symm hij) hjj hii (by rw [tji, h1]) (by rw [tij, h2])).symm
  · exact (not_both_pos_of_four hA hij h4 hlev hi hj).elim

end Coupling

/-! ### Uniqueness of the sorting action -/

/-- **(c) Uniqueness of the sorting action, symmetrizable form.** At negative level, any two sorts of `q`
have the same extended action. -/
theorem sorted_uniqueS (hA : AffDataS A d δ) :
    ∀ (k : ℕ) (q : ι → G), evG q δ < 0 → (NsetS A q).Finite → (NsetS A q).ncard = k →
      ∀ w w', Sorted A.transpose q w → Sorted A.transpose q w' →
        mats A.transpose w = mats A.transpose w' := by
  have h := hA.sgcm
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
    have hw₁ : Sorted A.transpose (fireG A.transpose q i) w₁ := ⟨hw.1.2, hw.2⟩
    have hw₂ : Sorted A.transpose (fireG A.transpose q j) w₂ := ⟨hw'.1.2, hw'.2⟩
    have hfi := (NsetS_fire_finite_iff h hi).2 hf
    have hfj := (NsetS_fire_finite_iff h hj).2 hf
    have hki := NsetS_fire_ncard h hi hf
    have hkj := NsetS_fire_ncard h hj hf
    have hlevi : evG (fireG A.transpose q i) δ < 0 := by rw [evG_fire_deltaS hA.null]; exact hlev
    have hlevj : evG (fireG A.transpose q j) δ < 0 := by rw [evG_fire_deltaS hA.null]; exact hlev
    by_cases hij : i = j
    · subst hij
      rw [mats_cons, mats_cons, ih _ (by omega) (fireG A.transpose q i) hlevi hfi rfl w₁ w₂ hw₁ hw₂]
    obtain ⟨P1, P2, hP1, hP2, hPm⟩ := exists_braidS hA hij hlev hi hj
    have hend : playG A.transpose q (i :: P1) = playG A.transpose q (j :: P2) := by
      rw [← actS_mats, ← actS_mats, hPm]
    obtain ⟨hfr, -⟩ := posPlay_ncardS h hP1 hf
    obtain ⟨u, hu⟩ := exists_sortedS' h hfr
    have hs1 : Sorted A.transpose (fireG A.transpose q i) (P1 ++ u) :=
      ⟨(posPlay_append _ _ _).2 ⟨hP1.2, hu.1⟩, by rw [playG_append]; exact hu.2⟩
    have hu' : Sorted A.transpose (playG A.transpose (fireG A.transpose q j) P2) u := by
      have e : playG A.transpose (fireG A.transpose q j) P2 = playG A.transpose q (i :: P1) := hend.symm
      rw [e]; exact hu
    have hs2 : Sorted A.transpose (fireG A.transpose q j) (P2 ++ u) :=
      ⟨(posPlay_append _ _ _).2 ⟨hP2.2, hu'.1⟩, by rw [playG_append]; exact hu'.2⟩
    have e1 := ih _ (by omega) (fireG A.transpose q i) hlevi hfi rfl w₁ (P1 ++ u) hw₁ hs1
    have e2 := ih _ (by omega) (fireG A.transpose q j) hlevj hfj rfl w₂ (P2 ++ u) hw₂ hs2
    rw [mats_cons, mats_cons, e1, e2, mats_append, mats_append, ← mul_assoc, ← mul_assoc, ← mats_cons,
      ← mats_cons, hPm]

lemma IsAct.uniqueS (hA : AffDataS A d δ) {q : ι → G} (hlev : evG q δ < 0) {X Y : EMat ι}
    (hX : IsAct A.transpose q X) (hY : IsAct A.transpose q Y) : X = Y := by
  obtain ⟨w, hw, rfl⟩ := hX
  obtain ⟨w', hw', rfl⟩ := hY
  obtain ⟨hf, -⟩ := sorted_ncardS hA.sgcm hw
  exact sorted_uniqueS hA _ q hlev hf rfl w w' hw hw'

/-- **One signed preliminary letter.** -/
lemma isAct_preS (hA : AffDataS A d δ) {q : ι → G} (hlev : evG q δ < 0) {i : ι} (hi : q i ≠ 0)
    {X : EMat ι} (hX : IsAct A.transpose (fireG A.transpose q i) X) :
    IsAct A.transpose q (letter A.transpose i * X) := by
  have h := hA.sgcm
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · obtain ⟨w, hw, rfl⟩ := hX
    have hpos' : 0 < fireG A.transpose q i i := by rw [fireG_apply_selfS h]; exact neg_pos.2 hneg
    obtain ⟨hf1, -⟩ := sorted_ncardS h hw
    have hf : (NsetS A q).Finite := by
      have := (NsetS_fire_finite_iff h hpos').2 hf1
      rwa [fireG_fireGS h] at this
    obtain ⟨u, hu⟩ := exists_sortedS' h hf
    have hsu : Sorted A.transpose (fireG A.transpose q i) (i :: u) :=
      ⟨⟨hpos', by rw [fireG_fireGS h]; exact hu.1⟩, by simp only [playG_cons, fireG_fireGS h]; exact hu.2⟩
    have hlev' : evG (fireG A.transpose q i) δ < 0 := by rw [evG_fire_deltaS hA.null]; exact hlev
    have := IsAct.uniqueS hA hlev' ⟨w, hw, rfl⟩ ⟨i :: u, hsu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [this, mats_cons, ← mul_assoc, letter_sqS (M := A.transpose) (h.diag i), one_mul]
  · obtain ⟨w, hw, rfl⟩ := hX
    exact ⟨i :: w, ⟨⟨hpos, hw.1⟩, hw.2⟩, rfl⟩

/-- **Signed preliminary words.** For a regular functional at negative level, a word `E` followed by a
sort of `q ∘ E` has the extended action of the sorts of `q`. -/
theorem isAct_wordS (hA : AffDataS A d δ) {q : ι → G} (hlev : evG q δ < 0)
    (hreg : Regular A.transpose q) :
    ∀ (E : List ι) {X : EMat ι}, IsAct A.transpose (playG A.transpose q E) X →
      IsAct A.transpose q (mats A.transpose E * X) := by
  intro E
  induction E generalizing q with
  | nil => intro X hX; simpa using hX
  | cons i E ih =>
    intro X hX
    have hlev' : evG (fireG A.transpose q i) δ < 0 := by rw [evG_fire_deltaS hA.null]; exact hlev
    have hreg' : Regular A.transpose (fireG A.transpose q i) := fun w j => hreg (i :: w) j
    have h1 := ih hlev' hreg' hX
    have h2 := isAct_preS hA hlev (hreg [] i) h1
    rwa [mats_cons, mul_assoc]

/-! ### The prefix property -/

variable {G' : Type*} [AddCommGroup G'] [LinearOrder G'] [IsOrderedAddMonoid G']

/-- **(d) Monotonicity of positive plays.** If every nonnegative real root on which `q` is positive is also
positive for `q'`, then every positive play of `q` is a positive play of `q'`. -/
theorem posPlay_monoS (h : SGCM A d) :
    ∀ (w : List ι) {q : ι → G} {q' : ι → G'}, (∀ z ∈ Spos A, 0 < evG q z → 0 < evG q' z) →
      PosPlay A.transpose q w → PosPlay A.transpose q' w := by
  intro w
  induction w with
  | nil => intros; trivial
  | cons i w ih =>
    intro q q' hqq hw
    obtain ⟨hi, hw'⟩ := hw
    have hi' : 0 < q' i := by
      have := hqq (UGFinite.e i) (e_mem_Spos i) (by rw [evG_e]; exact hi)
      rwa [evG_e] at this
    refine ⟨hi', ih ?_ hw'⟩
    intro z hz hpos
    rw [evG_fireS] at hpos ⊢
    have hzi : z ≠ UGFinite.e i := by
      rintro rfl
      rw [rr_e h, evG_neg, evG_e] at hpos
      exact absurd hpos (not_lt.2 (neg_nonpos.2 hi.le))
    exact hqq _ (rr_mem_Spos h hz hzi).1 hpos

/-- **(d) The prefix property.** -/
theorem prefix_propertyS (h : SGCM A d) {q q' : ι → G}
    (hqq : ∀ z ∈ Spos A, 0 < evG q z → 0 < evG q' z) (hf : (NsetS A q').Finite) {w : List ι}
    (hw : Sorted A.transpose q w) :
    ∃ w', Sorted A.transpose q' (w ++ w') ∧ Sorted A.transpose (playG A.transpose q' w) w' :=
  exists_sorted_extendS h (posPlay_monoS h w hqq hw.1) hf

theorem isAct_prefixS (hA : AffDataS A d δ) {q q' : ι → G} (hlev : evG q' δ < 0)
    (hqq : ∀ z ∈ Spos A, 0 < evG q z → 0 < evG q' z) {X Y : EMat ι} (hX : IsAct A.transpose q X)
    (hY : IsAct A.transpose q' Y) : ∃ w, Sorted A.transpose q w ∧ mats A.transpose w = X ∧
      PosPlay A.transpose q' w ∧ ∃ Z, IsAct A.transpose (playG A.transpose q' w) Z ∧ Y = X * Z := by
  have h := hA.sgcm
  obtain ⟨w, hw, rfl⟩ := hX
  obtain ⟨v, hv, rfl⟩ := hY
  obtain ⟨hf, -⟩ := sorted_ncardS h hv
  obtain ⟨w', h1, h2⟩ := prefix_propertyS h hqq hf hw
  refine ⟨w, hw, rfl, posPlay_monoS h w hqq hw.1, mats A.transpose w', ⟨w', h2, rfl⟩, ?_⟩
  rw [← mats_append]
  exact sorted_uniqueS hA _ q' hlev hf rfl v (w ++ w') hv h1

end SkewUG

end QuiverMutation
