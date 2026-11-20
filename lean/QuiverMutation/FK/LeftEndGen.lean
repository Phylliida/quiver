import QuiverMutation.FK.RootNZ

/-!
# The left-end step for arbitrary `k` (Phase I, M2)

The algebra behind the induction step of [NZ, §3] (proof of Thm 1.2 (1.12) and Prop 1.4 (1.16)),
generalizing `LeftEnd.lean` by dropping the source hypothesis `∀ j, 0 ≤ B k j`. Throughout,
`leftE ε k R = 1 + rowE (-ε) k R = J_k + [-εR]_+^{k•}` (an `abbrev`, `LeftEnd.lean`).

* `leftE_mul_apply'`: left multiplication by `leftE ε k R` changes only row `k`.
* `offRow_iff` ([NZ, (3.8)–(3.9)]): for `C * D = 1`, column `ℓ` of `C` has a nonzero entry off
  row `k` iff column `k` of `D` has a nonzero entry off row `ℓ`.
* `sgnCol_leftE_mul` (Case 1 of [NZ, §3]): the sign of a sign-coherent column with an entry off
  row `k` is unchanged by `leftE ε k R`.
* `leftE_flip'` (Case 2, [NZ, (3.10)]), proved by NZ's identity route:
  `(1 + rowE (-s) k R) (1 + rowE s k R) = 1 + rowS (-s) k R` (`one_add_rowE_mul_one_add_rowE`,
  [NZ, (2.2)]) reduces it to `R^{k•} C = C B_t^{ℓ•}`, which is `hrowB`.
* `rowB_of_rowG` ([NZ, (3.12)]): `hrowB` from `G B_t = R C` and row `k` of `G` equal to `s e_ℓᵀ`.

For M3: `leftE_step` is the whole induction step (II_{d+1}) of [NZ, §3] with the seed data
abstracted (Cases 1 and 2 inside); `oppC_cons` is the `oppC` step used in (I_{d+1});
`cmat_mutate_singleton` is the base case `C(μ_k R, [k]) = E(1)`. Further
packaged forms: `cols_of_not_offRow`, `col_one_add_rowE_mul_of_col`, `rowB_of_col'`,
`leftE_flip_seed`, `one_add_rowE_neg`.

[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
-/

namespace QuiverMutation.FK

open Matrix

variable {n : ℕ}

/-! ### Left multiplication by `1 + rowE σ k R` -/

/-- Entries of `(1 + rowE σ k R) X`: only row `k` changes. -/
lemma one_add_rowE_mul_apply (σ : ℤ) (k : Fin n) (R X : Mat n) (i j : Fin n) :
    ((1 + rowE σ k R) * X) i j =
      if i = k then -X k j + ∑ a, (if a = k then 0 else pos (σ * R k a)) * X a j
      else X i j := by
  rw [add_mul, one_mul, add_apply, mul_apply]
  by_cases hi : i = k
  · subst hi
    have hpt : ∀ a, rowE σ i R i a * X a j = (if a = i then -2 * X i j else 0) +
        (if a = i then 0 else pos (σ * R i a)) * X a j := by
      intro a
      by_cases ha : a = i
      · subst ha; simp [rowE]
      · simp [rowE, ha]
    rw [if_pos rfl, Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  · rw [if_neg hi]
    simp [rowE, hi]

lemma one_add_rowE_mul_apply_of_ne {σ : ℤ} {k : Fin n} {R : Mat n} (X : Mat n) {i : Fin n}
    (hi : i ≠ k) (j : Fin n) : ((1 + rowE σ k R) * X) i j = X i j := by
  rw [one_add_rowE_mul_apply, if_neg hi]

/-- Rows of `E(ε) X` for arbitrary `k` (`LeftEnd.leftE_mul_apply` without the source
hypothesis). -/
lemma leftE_mul_apply' {ε : ℤ} {k : Fin n} {R : Mat n} (X : Mat n) (i j : Fin n) :
    (leftE ε k R * X) i j =
      if i = k then -X k j + ∑ a, (if a = k then 0 else pos (-ε * R k a)) * X a j
      else X i j :=
  one_add_rowE_mul_apply (-ε) k R X i j

/-- `1 + rowE ε k (-R) = E(ε)` for `R` (the right-end matrix at the root `-R`). -/
lemma one_add_rowE_neg (ε : ℤ) (k : Fin n) (R : Mat n) : 1 + rowE ε k (-R) = leftE ε k R := by
  rw [leftE, ← rowE_neg, neg_neg]

/-- If column `ℓ` of `X` is `s e_k`, column `ℓ` of `(1 + rowE σ k R) X` is `-s e_k`. -/
lemma col_one_add_rowE_mul_of_col {σ : ℤ} {k ℓ : Fin n} {R X : Mat n} {s : ℤ}
    (hcol : ∀ i, X i ℓ = if i = k then s else 0) (i : Fin n) :
    ((1 + rowE σ k R) * X) i ℓ = if i = k then -s else 0 := by
  rw [one_add_rowE_mul_apply]
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, if_pos rfl, hcol i, if_pos rfl, Finset.sum_eq_zero fun a _ => by
      by_cases ha : a = i
      · rw [if_pos ha, zero_mul]
      · simp [hcol a, ha]]
    ring
  · rw [if_neg hi, if_neg hi, hcol i, if_neg hi]

/-! ### Columns supported in one row ([NZ, (3.8)–(3.9)]) -/

/-- If `D * C = 1` and column `ℓ` of `C` vanishes off row `k`, column `k` of `D` vanishes off
row `ℓ`. -/
lemma col_supp_of_mul_eq_one {C D : Mat n} (h : D * C = 1) {k ℓ : Fin n}
    (hC : ∀ i, i ≠ k → C i ℓ = 0) : ∀ i, i ≠ ℓ → D i k = 0 := by
  have hsum : ∀ i, D i k * C k ℓ = if i = ℓ then 1 else 0 := by
    intro i
    have := congrFun (congrFun h i) ℓ
    rwa [mul_apply, Finset.sum_eq_single k (fun a _ ha => by rw [hC a ha, mul_zero])
      (by simp), one_apply] at this
  have hu : C k ℓ ≠ 0 := by
    intro h0
    have := hsum ℓ
    rw [h0, mul_zero, if_pos rfl] at this
    exact zero_ne_one this
  intro i hi
  have := hsum i
  rw [if_neg hi] at this
  exact (mul_eq_zero.1 this).resolve_right hu

/-- **[NZ, (3.8)–(3.9)]**: for `C * D = 1`, column `ℓ` of `C` has a nonzero entry off row `k` iff
column `k` of `D` has a nonzero entry off row `ℓ`. -/
lemma offRow_iff {C D : Mat n} (h : C * D = 1) (k ℓ : Fin n) :
    (∃ i, i ≠ k ∧ C i ℓ ≠ 0) ↔ (∃ i, i ≠ ℓ ∧ D i k ≠ 0) := by
  have h' : D * C = 1 := mul_eq_one_comm.1 h
  rw [← not_iff_not]
  push Not
  exact ⟨col_supp_of_mul_eq_one h', col_supp_of_mul_eq_one h⟩

/-- Case 2 data: if `C * D = 1` and column `ℓ` of `C` vanishes off row `k`, then with
`s = sgnCol C ℓ`, column `ℓ` of `C` is `s e_k` and column `k` of `D` is `s e_ℓ`. -/
lemma cols_of_not_offRow {C D : Mat n} (h : C * D = 1) {k ℓ : Fin n}
    (hno : ¬ ∃ i, i ≠ k ∧ C i ℓ ≠ 0) :
    (sgnCol C ℓ = 1 ∨ sgnCol C ℓ = -1) ∧ (∀ i, C i ℓ = if i = k then sgnCol C ℓ else 0) ∧
      ∀ i, D i k = if i = ℓ then sgnCol C ℓ else 0 := by
  push Not at hno
  have hD := col_supp_of_mul_eq_one (mul_eq_one_comm.1 h) hno
  have hkk : C k ℓ * D ℓ k = 1 := by
    have := congrFun (congrFun h k) k
    rwa [mul_apply, Finset.sum_eq_single ℓ (fun a _ ha => by rw [hD a ha, mul_zero])
      (by simp), one_apply, if_pos rfl] at this
  have key : ∀ u : ℤ, (u = 1 ∨ u = -1) → C k ℓ = u → D ℓ k = u →
      (u = 1 ∨ u = -1) ∧ (∀ i, C i ℓ = if i = k then u else 0) ∧
        ∀ i, D i k = if i = ℓ then u else 0 := by
    intro u hu hC hD'
    refine ⟨hu, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = k
      · rw [hi, if_pos rfl, hC]
      · rw [if_neg hi, hno i hi]
    · by_cases hi : i = ℓ
      · rw [hi, if_pos rfl, hD']
      · rw [if_neg hi, hD i hi]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hu, hC, hD'⟩ := key 1 (Or.inl rfl) h1 h2
    rw [sgnCol_of_col hu hC]
    exact ⟨hu, hC, hD'⟩
  · obtain ⟨hu, hC, hD'⟩ := key (-1) (Or.inr rfl) h1 h2
    rw [sgnCol_of_col hu hC]
    exact ⟨hu, hC, hD'⟩

/-! ### Case 1: the sign is kept -/

/-- Two sign-coherent columns that agree off row `k` and have a nonzero entry there have the same
sign. -/
lemma sgnCol_congr_off {X Y : Mat n} {k ℓ : Fin n}
    (hcohX : (∀ i, 0 ≤ X i ℓ) ∨ ∀ i, X i ℓ ≤ 0) (hcohY : (∀ i, 0 ≤ Y i ℓ) ∨ ∀ i, Y i ℓ ≤ 0)
    (hagree : ∀ i, i ≠ k → Y i ℓ = X i ℓ) (hoff : ∃ i, i ≠ k ∧ X i ℓ ≠ 0) :
    sgnCol Y ℓ = sgnCol X ℓ := by
  obtain ⟨i0, hi0k, hi0⟩ := hoff
  obtain ⟨hsX, hX⟩ := sgnCol_spec hcohX
  obtain ⟨hsY, hY⟩ := sgnCol_spec hcohY
  have h1 := hX i0
  have h2 := hY i0
  rw [hagree i0 hi0k] at h2
  rcases hsX with h | h <;> rcases hsY with h' | h' <;> rw [h] at h1 ⊢ <;> rw [h'] at h2 ⊢ <;>
    omega

lemma sgnCol_one_add_rowE_mul {σ : ℤ} {k ℓ : Fin n} {R X : Mat n}
    (hcohX : (∀ i, 0 ≤ X i ℓ) ∨ ∀ i, X i ℓ ≤ 0)
    (hcohY : (∀ i, 0 ≤ ((1 + rowE σ k R) * X) i ℓ) ∨ ∀ i, ((1 + rowE σ k R) * X) i ℓ ≤ 0)
    (hoff : ∃ i, i ≠ k ∧ X i ℓ ≠ 0) : sgnCol ((1 + rowE σ k R) * X) ℓ = sgnCol X ℓ :=
  sgnCol_congr_off hcohX hcohY (fun _ hi => one_add_rowE_mul_apply_of_ne X hi ℓ) hoff

/-- **Case 1 of [NZ, §3]**: only row `k` changes, so the sign of a sign-coherent column with an
entry off row `k` is kept. -/
lemma sgnCol_leftE_mul {ε : ℤ} {k ℓ : Fin n} {R X : Mat n}
    (hcohX : (∀ i, 0 ≤ X i ℓ) ∨ ∀ i, X i ℓ ≤ 0)
    (hcohY : (∀ i, 0 ≤ (leftE ε k R * X) i ℓ) ∨ ∀ i, (leftE ε k R * X) i ℓ ≤ 0)
    (hoff : ∃ i, i ≠ k ∧ X i ℓ ≠ 0) : sgnCol (leftE ε k R * X) ℓ = sgnCol X ℓ :=
  sgnCol_one_add_rowE_mul hcohX hcohY hoff

/-! ### Case 2: the sign flips ([NZ, (3.10)]) -/

/-- `s R^{k•}`: row `k` of `R` scaled by `s`, all other rows zero. -/
def rowS (s : ℤ) (k : Fin n) (R : Mat n) : Mat n := fun i j => if i = k then s * R k j else 0

lemma mul_rowS_apply (M : Mat n) (s : ℤ) (k : Fin n) (R : Mat n) (i j : Fin n) :
    (M * rowS s k R) i j = M i k * (s * R k j) := by
  rw [mul_apply, Finset.sum_eq_single k]
  · simp [rowS]
  · intro a _ ha; simp [rowS, ha]
  · simp

lemma rowS_mul_apply (s : ℤ) (k : Fin n) (R M : Mat n) (i j : Fin n) :
    (rowS s k R * M) i j = if i = k then s * ∑ a, R k a * M a j else 0 := by
  rw [mul_apply]
  by_cases hi : i = k
  · simp [rowS, hi, Finset.mul_sum, mul_assoc]
  · simp [rowS, hi]

/-- **[NZ, (2.2)]**: `(J_k + [sR]_+^{k•}) (J_k + [-sR]_+^{k•}) = I - s R^{k•}`, i.e.
`(1 + rowE (-s) k R) (1 + rowE s k R) = 1 + rowS (-s) k R`; only `R k k = 0` is needed. -/
lemma one_add_rowE_mul_one_add_rowE {R : Mat n} {k : Fin n} (hkk : R k k = 0) (s : ℤ) :
    (1 + rowE (-s) k R) * (1 + rowE s k R) = 1 + rowS (-s) k R := by
  have hE : rowE (-s) k R * rowE s k R = -2 • rowE s k R := by
    ext i j
    rw [mul_rowE_apply]
    simp only [rowE, smul_apply, smul_eq_mul]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  simp only [mul_add, add_mul, one_mul, mul_one, hE]
  ext i j
  simp only [add_apply, smul_apply, smul_eq_mul, rowE, rowS]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hkk]
  · subst hi; simp only [if_true, if_neg hj, one_apply, if_neg (Ne.symm hj)]
    unfold pos; rw [neg_mul]; omega
  · simp [hi]
  · simp [hi]

/-- **Case 2 of [NZ, §3]** ([NZ, (3.10)]; `LeftEnd.leftE_flip` without the source hypothesis),
by NZ's identity route. -/
lemma leftE_flip' {R Bt C : Mat n} {k ℓ : Fin n} (hkk : R k k = 0) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hcol : ∀ i, C i ℓ = if i = k then s else 0)
    (hrowB : ∀ j, Bt ℓ j = s * ∑ a, R k a * C a j) (hℓℓ : Bt ℓ ℓ = 0) :
    leftE s k R * (C * (1 + rowE (-s) ℓ Bt)) = leftE (-s) k R * (C * (1 + rowE s ℓ Bt)) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- `C B_t^{ℓ•} = R^{k•} C`
  have hkey : C * (1 + rowS (-s) ℓ Bt) = (1 + rowS (-s) k R) * C := by
    rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext i j
    rw [mul_rowS_apply, rowS_mul_apply, hcol i, hrowB j]
    by_cases hi : i = k
    · rw [if_pos hi, if_pos hi]
      linear_combination (-s * ∑ a, R k a * C a j) * hss
    · rw [if_neg hi, if_neg hi, zero_mul]
  have hL : leftE s k R * leftE s k R = 1 := one_add_rowE_sq R (-s) k
  have hF : (1 + rowE s ℓ Bt) * (1 + rowE s ℓ Bt) = 1 := one_add_rowE_sq Bt s ℓ
  have hFF : (1 + rowE (-s) ℓ Bt) * (1 + rowE s ℓ Bt) = 1 + rowS (-s) ℓ Bt :=
    one_add_rowE_mul_one_add_rowE hℓℓ s
  have hLL : leftE s k R * leftE (-s) k R = 1 + rowS (-s) k R := by
    rw [leftE, leftE, neg_neg]; exact one_add_rowE_mul_one_add_rowE hkk s
  calc leftE s k R * (C * (1 + rowE (-s) ℓ Bt))
      = leftE s k R * (C * ((1 + rowE (-s) ℓ Bt) * (1 + rowE s ℓ Bt)) * (1 + rowE s ℓ Bt)) := by
        rw [Matrix.mul_assoc C, Matrix.mul_assoc _ (1 + rowE s ℓ Bt), hF, Matrix.mul_one]
    _ = leftE s k R * (leftE s k R * leftE (-s) k R) * (C * (1 + rowE s ℓ Bt)) := by
        rw [hFF, hkey, hLL]; simp only [Matrix.mul_assoc]
    _ = leftE (-s) k R * (C * (1 + rowE s ℓ Bt)) := by
        rw [← Matrix.mul_assoc (leftE s k R), hL, Matrix.one_mul]

/-- **[NZ, (3.12)]**: `hrowB` from `G B_t = R C` and row `k` of `G` equal to `s e_ℓᵀ`. -/
lemma rowB_of_rowG {G Bt R C : Mat n} {k ℓ : Fin n} {s : ℤ} (hGB : G * Bt = R * C)
    (hrow : ∀ j, G k j = if j = ℓ then s else 0) (hs : s = 1 ∨ s = -1) :
    ∀ j, Bt ℓ j = s * ∑ a, R k a * C a j := by
  intro j
  have h := congrFun (congrFun hGB k) j
  rw [mul_apply, mul_apply, Finset.sum_eq_single ℓ (fun a _ ha => by
    rw [hrow a, if_neg ha, zero_mul]) (by simp), hrow ℓ, if_pos rfl] at h
  rw [← h]
  rcases hs with rfl | rfl <;> ring

/-! ### The induction step (II_{d+1}) of [NZ, §3], abstractly -/

/-- **The step (II_{d+1}) of [NZ, §3]** with all seed data abstracted. Read `C = C(R,q)`,
`D = oppC R q`, `G = gmat R q`, `Bt = B_q`; the hypotheses are (I_d) `C D = 1`, (1.11)
`Gᵀ C = 1`, (6.14) `G B_t = R C`, and sign-coherence of the four columns involved, the last two
stated for the matrices that (II_d) identifies with `C(μ_k R, k :: q)` and
`oppC R (q ++ [ℓ])`. The conclusion is (II_{d+1}):
`C(μ_k R, k :: q) F₁ = E(ε') C(R, q) F` with `F = 1 + rowE s ℓ B_t` (`s = sgnCol C ℓ`), `F₁` the
right-end matrix of the pattern rooted at `μ_k R`, and `ε'` the sign of column `k` of
`F D = oppC R (q ++ [ℓ])`. The proof splits into Case 1 (`sgnCol_leftE_mul`, `offRow_iff`) and
Case 2 (`cols_of_not_offRow`, `rowG_of_col`, `rowB_of_rowG`, `leftE_flip'`). -/
theorem leftE_step {R Bt C D G : Mat n} {k ℓ : Fin n} (hkk : R k k = 0) (hℓℓ : Bt ℓ ℓ = 0)
    (hCD : C * D = 1) (hGC : Gᵀ * C = 1) (hGB : G * Bt = R * C)
    (hcohC : (∀ i, 0 ≤ C i ℓ) ∨ ∀ i, C i ℓ ≤ 0)
    (hcohD : (∀ i, 0 ≤ D i k) ∨ ∀ i, D i k ≤ 0)
    (hcohC1 : (∀ i, 0 ≤ (leftE (sgnCol D k) k R * C) i ℓ) ∨
      ∀ i, (leftE (sgnCol D k) k R * C) i ℓ ≤ 0)
    (hcohD1 : (∀ i, 0 ≤ ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) i k) ∨
      ∀ i, ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) i k ≤ 0) :
    leftE (sgnCol D k) k R * C * (1 + rowE (sgnCol (leftE (sgnCol D k) k R * C) ℓ) ℓ Bt) =
      leftE (sgnCol ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) k) k R *
        (C * (1 + rowE (sgnCol C ℓ) ℓ Bt)) := by
  by_cases hoff : ∃ i, i ≠ k ∧ C i ℓ ≠ 0
  · -- Case 1: both signs are kept
    rw [sgnCol_leftE_mul hcohC hcohC1 hoff,
      sgnCol_one_add_rowE_mul hcohD hcohD1 ((offRow_iff hCD k ℓ).1 hoff), Matrix.mul_assoc]
  · -- Case 2: `c_ℓ = s e_k`, `d_k = s e_ℓ`, and both signs flip
    obtain ⟨hs, hcolC, hcolD⟩ := cols_of_not_offRow hCD hoff
    set s := sgnCol C ℓ
    have hneg : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> rw [h] <;> simp
    have hεD : sgnCol D k = s := sgnCol_of_col hs hcolD
    rw [hεD, sgnCol_of_col hneg (col_one_add_rowE_mul_of_col hcolC),
      sgnCol_of_col hneg (col_one_add_rowE_mul_of_col hcolD), Matrix.mul_assoc]
    exact leftE_flip' hkk hs hcolC (rowB_of_rowG hGB (rowG_of_col hGC hs hcolC) hs) hℓℓ

/-! ### Packaged for a root with `RootSC` -/

variable {R : Mat n}

/-- `hrowB` at the seed `q` of the pattern rooted at `R`, when column `ℓ` of `C_q` is `s e_k`
(`rowG_of_col` with `G_qᵀ C_q = 1`, then `rowB_of_rowG` with `G_q B_q = R C_q`). -/
theorem rowB_of_col' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) {k ℓ : Fin n} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hcol : ∀ i, (seedOf R q).C i ℓ = if i = k then s else 0) :
    ∀ j, (seedOf R q).B ℓ j = s * ∑ a, R k a * (seedOf R q).C a j :=
  rowB_of_rowG (gmat_mul_B' hR hsc q) (rowG_of_col (gmat_transpose_mul_cmat' hR hsc q) hs hcol) hs

/-- **Case 2 at a root with `RootSC`**: if column `ℓ` of `C_q` is `s e_k`, then
`E(s) C_q (1 + rowE (-s) ℓ B_q) = E(-s) C_{q ++ [ℓ]}`. -/
theorem leftE_flip_seed (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) {k ℓ : Fin n}
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hcol : ∀ i, (seedOf R q).C i ℓ = if i = k then s else 0) :
    leftE s k R * ((seedOf R q).C * (1 + rowE (-s) ℓ (seedOf R q).B)) =
      leftE (-s) k R * (seedOf R (q ++ [ℓ])).C := by
  have hkk : R k k = 0 := by have := hR k k; omega
  have hℓℓ : (seedOf R q).B ℓ ℓ = 0 := by
    have := (show IsSkew (seedOf R q).B by rw [seedOf_B]; exact mutateSeq_isSkew q hR) ℓ ℓ
    omega
  rw [cmat_append_singleton' hsc, sgnCol_of_col hs hcol]
  exact leftE_flip' hkk hs hcol (rowB_of_col' hR hsc q hs hcol) hℓℓ

/-- The right-end step at the root `-B_t` (`t` the end of `q`), read as a step of `oppC`
(step (I_{d+1}) of [NZ, §3]): `oppC (μ_k R) (k :: q) = oppC R q · E(ε)` with
`ε = sgnCol (oppC R q) k`. Under `SCBoth R`, `hsc` is `(h.negSeq q).rootSC`. -/
theorem oppC_cons (q : List (Fin n)) (k : Fin n) (hsc : RootSC (-(mutateSeq q R))) :
    oppC (mutate k R) (k :: q) = oppC R q * leftE (sgnCol (oppC R q) k) k R := by
  have h := cmat_append_singleton' hsc q.reverse k
  rw [seedOf_oppC_B, one_add_rowE_neg] at h
  unfold oppC
  rw [mutateSeq_cons, mutate_mutate, List.reverse_cons]
  exact h

/-- `rowE` only reads row `k`, and row `k` of `μ_k R` is minus row `k` of `R`. -/
lemma rowE_mutate (s : ℤ) (k : Fin n) (R : Mat n) : rowE s k (mutate k R) = rowE (-s) k R := by
  ext i j
  simp only [rowE, mutate_apply_k_left, mul_neg, neg_mul]

/-- The base case of M3: `C(μ_k R, [k]) = E(1)` for `R`. -/
theorem cmat_mutate_singleton (k : Fin n) (R : Mat n) :
    (seedOf (mutate k R) [k]).C = leftE 1 k R := by
  have h := mutate_C_eq_mul (⟨mutate k R, 1⟩ : Seed n) k (Or.inl rfl) (fun i => by
    simp only [one_mul]; rw [one_apply]; split_ifs <;> norm_num)
  rw [leftE, ← rowE_mutate]
  simpa [seedOf] using h

end QuiverMutation.FK
