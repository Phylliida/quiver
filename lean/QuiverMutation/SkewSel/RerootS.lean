import QuiverMutation.SkewSel.DualRootsS
import QuiverMutation.Comb.Reroot

/-!
# Re-rooting by a source round, for skew-symmetrizable `B⁰`

Let `IsSymz d B⁰`, `B⁰` upper labelled, `U = companionS d B⁰`, `Φ = coxeter B⁰`, `[P_i] = projClassS B⁰ i`,
and `d_a(ks) = dvecS B⁰ ks a` (the normalized Euler dual of the `c`-vectors, `DualityS.lean`).

* `oppC_mutate_row`: re-rooting at any vertex `j` acts on each row `y` of `C⁻¹ = oppC` by the tropical map
  `tauG R j y = Eᵀ y`, with `E = leftE (±1) j R` chosen by the sign of `y_j` (from `nzDualS` and the
  sign-coherence `oppC_transportedSignS`; no source hypothesis).
* `transpose_mulVec_dvecS`: `Uᵀ d_a = d_a · (row a of C⁻¹)`.
* Along the source round, `R_j` is `B⁰` with the arrows between `{0,…,j-1}` and the rest reversed, and `j` is
  a source of `R_j` (`flipS_succ`).
* **(TS)** `dvecS_revRound`: `Uᵀ d_a(srcRound.reverse ++ ks)` is `-U d_a(ks)` if `d_a(ks) ≤ 0`, and
  `-Uᵀ d_a(ks)` if `d_a(ks) = [P_i]`.
* **(TS+)** `dvecS_srcRound`: `d_a(srcRound ++ ks) = Φ d_a(ks)`, or `d_a(ks) = -[P_i]` and
  `d_a(srcRound ++ ks) = [P_i]`.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.FK

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### The re-rooting step on rows of `C⁻¹` -/

lemma leftE_transpose_mulVec_apply (s : ℤ) (j : Fin n) (R : Mat n) (y : Vec n) (i : Fin n) :
    ((leftE s j R)ᵀ *ᵥ y) i = y i + rowE (-s) j R j i * y j := by
  simp only [leftE, mulVec, dotProduct, transpose_apply, add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp [one_apply, Finset.sum_ite_eq]
  · rw [Finset.sum_eq_single j]
    · intro l _ hl; simp [rowE, hl]
    · simp

lemma leftE_transpose_mulVec_of_zero {s : ℤ} {j : Fin n} (R : Mat n) {y : Vec n} (hy : y j = 0) :
    (leftE s j R)ᵀ *ᵥ y = y := by
  funext i; rw [leftE_transpose_mulVec_apply, hy, mul_zero, add_zero]

lemma leftE_mul_self (s : ℤ) (j : Fin n) (R : Mat n) : leftE s j R * leftE s j R = 1 := by
  have hX : rowE (-s) j R * rowE (-s) j R = -2 • rowE (-s) j R := by
    ext i k
    simp only [mul_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · by_cases hi : i = j
      · subst hi; simp [rowE]
      · simp [rowE, hi]
    · intro l _ hl; simp [rowE, hl]
    · simp
  simp only [leftE]
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hX]
  ext i k
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The tropical re-rooting map** on a row `y` of `C⁻¹`: `Eᵀ y`, with the sign of `E` read off `y_j`. -/
def tauG (R : Mat n) (j : Fin n) (y : Vec n) : Vec n :=
  (leftE (if 0 ≤ y j then 1 else -1) j R)ᵀ *ᵥ y

/-- The row of `oppC`. -/
def oppRow (R : Mat n) (q : List (Fin n)) (a : Fin n) : Vec n := fun i => oppC R q a i

theorem oppC_mutate (h : IsSymz d B) (q : List (Fin n)) (j : Fin n) :
    oppC (mutate j B) (j :: q) = oppC B q * leftE (sgnCol (oppC B q) j) j B := by
  set E := leftE (sgnCol (oppC B q) j) j B
  obtain ⟨h1, h2⟩ := nzDualS h q
  have h1' := (nzDualS (h.mutate j) (j :: q)).1
  rw [h2 j] at h1'
  have hinv : oppC (mutate j B) (j :: q) * (E * (seedOf B q).C) = 1 := mul_eq_one_comm.1 h1'
  have hEE : E * E = 1 := leftE_mul_self _ _ _
  calc oppC (mutate j B) (j :: q)
      = oppC (mutate j B) (j :: q) * (E * (seedOf B q).C) * (oppC B q * E) := by
        rw [Matrix.mul_assoc (oppC (mutate j B) (j :: q)), Matrix.mul_assoc E,
          ← Matrix.mul_assoc (seedOf B q).C, h1, Matrix.one_mul, hEE, Matrix.mul_one]
    _ = oppC B q * E := by rw [hinv, Matrix.one_mul]

/-- **Re-rooting on rows of `C⁻¹`**: the row `a` of `oppC (μ_j B) (j :: q)` is `tauG B j` of the row `a`
of `oppC B q`. -/
theorem oppRow_mutate (h : IsSymz d B) (q : List (Fin n)) (j a : Fin n) :
    oppRow (mutate j B) (j :: q) a = tauG B j (oppRow B q a) := by
  have hrow : oppRow (mutate j B) (j :: q) a =
      (leftE (sgnCol (oppC B q) j) j B)ᵀ *ᵥ oppRow B q a := by
    funext i
    simp only [oppRow, oppC_mutate h q j, mul_apply, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hrow, tauG]
  by_cases hall : ∀ i, 0 ≤ oppC B q i j
  · have hs : sgnCol (oppC B q) j = 1 := if_pos hall
    rw [hs, if_pos (show 0 ≤ oppRow B q a j from hall a)]
  · have hs : sgnCol (oppC B q) j = -1 := if_neg hall
    rw [hs]
    by_cases ha : 0 ≤ oppRow B q a j
    · have hneg : ∀ i, oppC B q i j ≤ 0 :=
        (oppC_transportedSignS h q j).resolve_left hall
      have h0 : oppRow B q a j = 0 := le_antisymm (hneg a) ha
      rw [leftE_transpose_mulVec_of_zero _ h0, leftE_transpose_mulVec_of_zero _ h0]
    · rw [if_neg ha]

/-- `Uᵀ d_a = d_a · (row a of C⁻¹)`. -/
theorem transpose_mulVec_dvecS (h : IsSymz d B) (q : List (Fin n)) (a : Fin n) :
    (companionS d B)ᵀ *ᵥ dvecS B q a = d a • oppRow B q a := by
  have hDU : (dualBasisS B q)ᵀ * companionS d B = diagonal d * oppC B q := by
    have h1 := (nzDualS h q).1
    calc (dualBasisS B q)ᵀ * companionS d B
        = (dualBasisS B q)ᵀ * companionS d B * ((seedOf B q).C * oppC B q) := by
          rw [h1, Matrix.mul_one]
      _ = diagonal d * oppC B q := by
          rw [← Matrix.mul_assoc, dualBasis_specS h q]
  funext i
  have := congrFun (congrFun hDU a) i
  simp only [mul_apply, transpose_apply, diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  simp only [mulVec, dotProduct, transpose_apply, dvecS, Pi.smul_apply, smul_eq_mul, oppRow]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mulVec, dotProduct, simple, Pi.single_apply, mul_comm]

/-! ### The source round -/

/-- Mutation at a source `k` negates row and column `k`. -/
lemma mutate_of_source {R : Mat n} {k : Fin n} (hrow : ∀ m, 0 ≤ R k m) (hcol : ∀ m, R m k ≤ 0) :
    mutate k R = fun i j => if i = k ∨ j = k then -R i j else R i j := by
  ext i j
  unfold mutate
  split_ifs with hik
  · rfl
  · have h1 : pos (R i k) = 0 := by unfold pos; have := hcol i; omega
    have h2 : pos (-R k j) = 0 := by unfold pos; have := hrow j; omega
    rw [h1, h2]; ring

/-- `B⁰` with the arrows between `{0, …, k-1}` and the rest reversed. -/
def flipB (B0 : Mat n) (k : ℕ) : Mat n := fun i j => flipSign k i * flipSign k j * B0 i j

variable {B0 : Mat n}

lemma szS_nonpos (h : IsSymz d B) {a b : Fin n} (hab : 0 ≤ B a b) : B b a ≤ 0 := by
  have h1 := h.2 a b; have h2 := h.1 a; have h3 := h.1 b; nlinarith

lemma szS_diag (h : IsSymz d B) (a : Fin n) : B a a = 0 := by
  have h1 := h.2 a a; have h2 := h.1 a; nlinarith

lemma isSymz_flipB (h : IsSymz d B0) (k : ℕ) : IsSymz d (flipB B0 k) :=
  ⟨h.1, fun i j => by
    simp only [flipB]
    have := h.2 i j
    linear_combination (flipSign k i * flipSign k j) * this⟩

lemma flipB_zero (B0 : Mat n) : flipB B0 0 = B0 := by
  ext i j; simp [flipB, flipSign]

lemma flipB_row_nonneg (h : IsSymz d B0) (hup : UpperLabelled B0) {k : ℕ} (hk : k < n) (m : Fin n) :
    0 ≤ flipB B0 k ⟨k, hk⟩ m := by
  simp only [flipB, flipSign, lt_irrefl, if_false, one_mul]
  rcases lt_trichotomy (m : ℕ) k with hm | hm | hm
  · rw [if_pos hm]
    have := szS_nonpos h (hup m ⟨k, hk⟩ (Fin.lt_def.2 hm))
    linarith
  · obtain rfl : m = ⟨k, hk⟩ := Fin.ext hm
    rw [if_neg (lt_irrefl _), one_mul, szS_diag h]
  · rw [if_neg (by omega), one_mul]; exact hup ⟨k, hk⟩ m (Fin.lt_def.2 hm)

lemma flipB_succ (h : IsSymz d B0) (hup : UpperLabelled B0) {k : ℕ} (hk : k < n) :
    mutate ⟨k, hk⟩ (flipB B0 k) = flipB B0 (k + 1) := by
  have hrow := flipB_row_nonneg h hup hk
  have hcol : ∀ m, flipB B0 k m ⟨k, hk⟩ ≤ 0 := fun m =>
    szS_nonpos (isSymz_flipB h k) (hrow m)
  rw [mutate_of_source hrow hcol]
  ext i j
  simp only [flipB, flipSign, Fin.ext_iff]
  by_cases hi : (i : ℕ) = k <;> by_cases hj : (j : ℕ) = k <;>
    simp only [hi, hj, or_true, or_false, if_true, if_false] <;>
    split_ifs <;> first | omega | ring1 |
      (have hij : i = j := Fin.ext (by omega)
       subst hij; simp [szS_diag h])

lemma mutateSeq_srcPrefix (h : IsSymz d B0) (hup : UpperLabelled B0) :
    ∀ j, j ≤ n → mutateSeq (srcPrefix n j) B0 = flipB B0 j
  | 0, _ => by simp [srcPrefix, mutateSeq, flipB_zero]
  | j + 1, hj => by
    rw [srcPrefix_succ (by omega), mutateSeq_append, mutateSeq_srcPrefix h hup j (by omega)]
    exact flipB_succ h hup (by omega)

theorem mutateSeq_srcRoundS (h : IsSymz d B0) (hup : UpperLabelled B0) :
    mutateSeq (srcRound n) B0 = B0 := by
  rw [srcRound, mutateSeq_srcPrefix h hup n le_rfl]
  ext i j
  simp [flipB, flipSign, i.isLt, j.isLt]

theorem mutateSeq_srcRep'S (h : IsSymz d B0) (hup : UpperLabelled B0) (m : ℕ) :
    mutateSeq (srcRep' n m) B0 = B0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [srcRep'_succ, mutateSeq_append, mutateSeq_srcRoundS h hup, ih]

/-! ### The tropical step at a source -/

lemma tauG_smul (R : Mat n) (j : Fin n) {c : ℤ} (hc : 0 < c) (y : Vec n) :
    tauG R j (c • y) = c • tauG R j y := by
  simp only [tauG, Pi.smul_apply, smul_eq_mul, mulVec_smul]
  congr 3
  by_cases hy : 0 ≤ y j
  · rw [if_pos hy, if_pos (mul_nonneg hc.le hy)]
  · rw [if_neg hy, if_neg (fun h' => hy (nonneg_of_mul_nonneg_right (by linarith) hc))]

lemma r_transpose_mulVec_apply (S : Mat n) (j : Fin n) (z : Vec n) (i : Fin n) :
    ((Kac.r S j)ᵀ *ᵥ z) i = z i - S j i * z j := by
  simp only [Kac.r, reflMat, mulVec, dotProduct, transpose_apply, sub_apply, one_apply,
    vecMulVec_apply, simple, vecMul, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- At a source `j` of `R` with `|R j m| = |B⁰ j m|`, the step on a row with `y_j ≤ 0` is `r_jᵀ`. -/
lemma tauG_of_nonpos {R : Mat n} {j : Fin n} (hR : ∀ m, m ≠ j → R j m = -cartan B0 j m) {z : Vec n}
    (hz : z j ≤ 0) : tauG R j z = (Kac.r (cartan B0) j)ᵀ *ᵥ z := by
  funext i
  rw [tauG, leftE_transpose_mulVec_apply, r_transpose_mulVec_apply]
  rcases eq_or_lt_of_le hz with h0 | hlt
  · rw [h0]; ring
  · rw [if_neg (not_le.2 hlt)]
    by_cases hi : i = j
    · subst hi; simp [rowE, cartan]; ring
    · have hRm := hR i hi
      have hc : cartan B0 j i = -|B0 j i| := by simp [cartan, Ne.symm hi]
      have hRpos : 0 ≤ R j i := by rw [hRm, hc]; simp
      simp only [rowE, if_true, hi, if_false, neg_neg, one_mul]
      rw [pos, max_eq_left hRpos, hRm]
      ring

lemma flipB_row_eq (h : IsSymz d B0) (hup : UpperLabelled B0) {k : ℕ} (hk : k < n) (m : Fin n)
    (hm : m ≠ ⟨k, hk⟩) : flipB B0 k ⟨k, hk⟩ m = -cartan B0 ⟨k, hk⟩ m := by
  have h0 := flipB_row_nonneg h hup hk m
  have habs : |flipB B0 k ⟨k, hk⟩ m| = |B0 ⟨k, hk⟩ m| := by
    simp only [flipB, abs_mul]
    simp [flipSign]; split_ifs <;> simp
  rw [cartan, if_neg (Ne.symm hm), neg_neg, ← habs, abs_of_nonneg h0]

lemma flipB_n (B0 : Mat n) : flipB B0 n = B0 := by
  ext i j; simp [flipB, flipSign, i.isLt, j.isLt]

/-! ### The prefix products of simple reflections -/

/-- `r_0 r_1 ⋯ r_{j-1}`. -/
def prefixProd (B0 : Mat n) (j : ℕ) : Mat n := ((srcPrefix n j).map fun a => Kac.r (cartan B0) a).prod

lemma prefixProd_zero (B0 : Mat n) : prefixProd B0 0 = 1 := by simp [prefixProd, srcPrefix]

lemma prefixProd_succ (B0 : Mat n) {j : ℕ} (hj : j < n) :
    prefixProd B0 (j + 1) = prefixProd B0 j * Kac.r (cartan B0) ⟨j, hj⟩ := by
  simp [prefixProd, srcPrefix_succ hj, List.map_append, List.prod_append]

lemma prefixProd_n (B0 : Mat n) : prefixProd B0 n = coxeter B0 := by
  simp only [prefixProd, srcPrefix, List.take_of_length_le (le_of_eq (List.length_finRange)),
    coxeter, reflProd]
  rfl

/-- The truncation of `β` below `i`. -/
def truncV (i : ℕ) (β : Vec n) : Vec n := fun a => if (a : ℕ) < i then 0 else β a

lemma companion_mulVec_apply (B : Mat n) (x : Vec n) (a : Fin n) :
    (companion B *ᵥ x) a = x a - ∑ b, B a b * truncV ((a : ℕ) + 1) x b := by
  have hterm : ∀ b, companion B a b * x b =
      (if a = b then x b else 0) - B a b * truncV ((a : ℕ) + 1) x b := by
    intro b
    simp only [companion, truncV]
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hlt : a < b
      · rw [if_neg hab, if_neg hab, if_pos hlt, if_neg (by rw [Fin.lt_def] at hlt; omega)]
        ring
      · rw [if_neg hab, if_neg hab, if_neg hlt, if_pos (by
          rw [Fin.lt_def] at hlt; have : (a : ℕ) ≠ b := fun h => hab (Fin.ext h); omega)]
        ring
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _)]

lemma injClass_rec {j a : Fin n} (haj : a ≠ j) :
    injClass B0 j a = ∑ b, B0 a b * truncV ((a : ℕ) + 1) (injClass B0 j) b := by
  have h1 : companion B0 *ᵥ injClass B0 j = simple j := by
    rw [injClass, mulVec_mulVec, companion_mul_companionInv, one_mulVec]
  have h2 := congrFun h1 a
  rw [companion_mulVec_apply] at h2
  simp only [simple, Pi.single_apply, haj, if_false] at h2
  linarith

lemma kac_r_mulVec_trunc (hup : UpperLabelled B0) {j ii : Fin n} (hi : ii < j) :
    Kac.r (cartan B0) ii *ᵥ truncV ((ii : ℕ) + 1) (injClass B0 j) = truncV ii (injClass B0 j) := by
  have hsum : (cartan B0 *ᵥ truncV ((ii : ℕ) + 1) (injClass B0 j)) ii =
      -∑ b, B0 ii b * truncV ((ii : ℕ) + 1) (injClass B0 j) b := by
    simp only [mulVec, dotProduct, cartan]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (b : ℕ) < ii + 1
    · simp [truncV, hb]
    · have hlt : ii < b := Fin.lt_def.2 (by omega)
      have hne : ii ≠ b := ne_of_lt hlt
      rw [if_neg hne, abs_of_nonneg (hup ii b hlt)]
      simp [truncV, hb]
  funext a
  rw [Kac.r_mulVec, Pi.sub_apply, Pi.smul_apply, hsum]
  by_cases ha : a = ii
  · rw [ha]
    have hrec := injClass_rec (B0 := B0) (ne_of_lt hi)
    have e1 : truncV ((ii : ℕ) + 1) (injClass B0 j) ii = 0 := by simp [truncV]
    have e2 : truncV (ii : ℕ) (injClass B0 j) ii = injClass B0 j ii := by simp [truncV]
    have e3 : simple ii ii = 1 := by simp [simple]
    rw [e1, e2, e3, hrec, smul_eq_mul]; ring
  · have ha' : (a : ℕ) ≠ ii := fun h => ha (Fin.ext h)
    simp only [truncV, simple, Pi.single_apply, ha, if_false, smul_eq_mul, mul_zero, sub_zero]
    by_cases h1 : (a : ℕ) < ii
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1]

/-- `r_0 ⋯ r_{j-1} e_j = U₀⁻¹ e_j = [I_j]`. -/
theorem prefixProd_mulVec_simple (hup : UpperLabelled B0) (j : Fin n) :
    prefixProd B0 j *ᵥ simple j = injClass B0 j := by
  have key : ∀ i, i ≤ (j : ℕ) → prefixProd B0 i *ᵥ truncV i (injClass B0 j) = injClass B0 j := by
    intro i
    induction i with
    | zero => intro _; rw [prefixProd_zero, one_mulVec]; funext a; simp [truncV]
    | succ i ih =>
      intro hi
      have hlt : (⟨i, by omega⟩ : Fin n) < j := Fin.lt_def.2 (by simp; omega)
      rw [prefixProd_succ B0 (by omega), ← mulVec_mulVec, kac_r_mulVec_trunc hup hlt]
      exact ih (by omega)
  have ht : truncV (j : ℕ) (injClass B0 j) = simple j := by
    funext a
    simp only [truncV, simple, Pi.single_apply]
    by_cases h1 : (a : ℕ) < j
    · rw [if_pos h1, if_neg (fun h => by rw [h] at h1; omega)]
    · rw [if_neg h1]
      by_cases h2 : a = j
      · subst h2; rw [if_pos rfl, injClass_self]
      · rw [if_neg h2, injClass_of_lt B0 (lt_of_le_of_ne (by rw [Fin.le_def]; omega) (Ne.symm h2))]
  have := key j le_rfl
  rwa [ht] at this

lemma transpose_mulVec_apply_eq_dot (M : Mat n) (x : Vec n) (j : Fin n) :
    (Mᵀ *ᵥ x) j = x ⬝ᵥ (M *ᵥ simple j) := by
  simp only [mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma companionS_mulVec_injClass (h : IsSymz d B0) (j : Fin n) :
    companionS d B0 *ᵥ injClass B0 j = d j • simple j := by
  rw [companionS_eq_diagonal_mul, injClass, mulVec_mulVec, Matrix.mul_assoc,
    companion_mul_companionInv, Matrix.mul_one]
  funext a
  rw [mulVec_diagonal]
  simp only [simple, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

lemma mulVec_inj_of_det_ne {A : Mat n} (hA : A.det ≠ 0) {x y : Vec n} (h : A *ᵥ x = A *ᵥ y) :
    x = y := by
  have h2 := congrArg (fun v => adjugate A *ᵥ v) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h2
  funext i
  have := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hA this

/-! ### The round on rows of `C⁻¹` -/

lemma path_succ (ks : List (Fin n)) {j : ℕ} (hj : j < n) :
    (srcPrefix n (j + 1)).reverse ++ ks = (⟨j, hj⟩ : Fin n) :: ((srcPrefix n j).reverse ++ ks) := by
  rw [srcPrefix_succ hj]; simp

lemma path_zero (ks : List (Fin n)) : (srcPrefix n 0).reverse ++ ks = ks := by
  simp [srcPrefix]

/-- The round on a nonpositive Euler-dual vector acts by the prefix products of simple reflections. -/
theorem round_nonpos (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n)
    (hv : Nonpos (dvecS B0 ks a)) : ∀ j, j ≤ n →
      d a • oppRow (flipB B0 j) ((srcPrefix n j).reverse ++ ks) a =
        (prefixProd B0 j)ᵀ *ᵥ ((companionS d B0)ᵀ *ᵥ dvecS B0 ks a)
  | 0, _ => by
    rw [flipB_zero, prefixProd_zero, transpose_one, one_mulVec, path_zero,
      transpose_mulVec_dvecS h]
  | j + 1, hj => by
    have hjn : j < n := by omega
    rw [← flipB_succ h hup hjn, path_succ ks hjn, oppRow_mutate (isSymz_flipB h j),
      ← tauG_smul _ _ (h.1 a), round_nonpos h hup ks a hv j (by omega)]
    have hsign : ((prefixProd B0 j)ᵀ *ᵥ ((companionS d B0)ᵀ *ᵥ dvecS B0 ks a)) ⟨j, hjn⟩ ≤ 0 := by
      rw [transpose_mulVec_apply_eq_dot,
        show prefixProd B0 j = prefixProd B0 ((⟨j, hjn⟩ : Fin n) : ℕ) from rfl,
        prefixProd_mulVec_simple hup, mulVec_transpose, ← dotProduct_mulVec,
        companionS_mulVec_injClass h]
      simp only [dotProduct_smul, smul_eq_mul, simple, dotProduct_single, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos (h.1 _).le (hv _)
    rw [tauG_of_nonpos (fun m hm => flipB_row_eq h hup hjn m hm) hsign, prefixProd_succ B0 hjn,
      transpose_mul, mulVec_mulVec]

/-- The round on a projective Euler-dual vector `[P_i]` flips its sign at step `i`. -/
theorem round_proj (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n)
    {i : Fin n} (hv : dvecS B0 ks a = projClassS B0 i) : ∀ j, j ≤ n →
      d a • oppRow (flipB B0 j) ((srcPrefix n j).reverse ++ ks) a =
        (if (i : ℕ) < j then -1 else 1 : ℤ) • (d i • simple i)
  | 0, _ => by
    rw [flipB_zero, path_zero, ← transpose_mulVec_dvecS h, hv,
      companionS_transpose_mulVec_projClassS h]
    simp
  | j + 1, hj => by
    have hjn : j < n := by omega
    rw [← flipB_succ h hup hjn, path_succ ks hjn, oppRow_mutate (isSymz_flipB h j),
      ← tauG_smul _ _ (h.1 a), round_proj h hup ks a hv j (by omega)]
    by_cases hij : (i : ℕ) = j
    · have hi : i = ⟨j, hjn⟩ := Fin.ext hij
      subst hi
      simp only [lt_irrefl, if_false, one_smul, show j < j + 1 by omega, if_true]
      have hpos : 0 ≤ (d ⟨j, hjn⟩ • simple (⟨j, hjn⟩ : Fin n)) ⟨j, hjn⟩ := by
        simp [simple, (h.1 _).le]
      funext l
      rw [tauG, if_pos hpos, leftE_transpose_mulVec_apply]
      by_cases hl : l = ⟨j, hjn⟩
      · subst hl; simp [rowE, simple]; ring
      · have hR := flipB_row_nonneg h hup hjn l
        have h0 : pos (-(1 : ℤ) * flipB B0 j ⟨j, hjn⟩ l) = 0 := by
          unfold pos; omega
        simp only [rowE, if_true, hl, if_false, neg_neg, h0, zero_mul, add_zero]
        simp [simple, Pi.single_apply, hl]
    · have h0 : ((if (i : ℕ) < j then -1 else 1 : ℤ) • (d i • simple i)) ⟨j, hjn⟩ = 0 := by
        have : i ≠ ⟨j, hjn⟩ := fun e => hij (by rw [e])
        simp [simple, Pi.single_apply, Ne.symm this]
      rw [tauG, leftE_transpose_mulVec_of_zero _ h0]
      congr 1
      by_cases hlt : (i : ℕ) < j
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]

lemma dvecS_eq_of_seed (h : IsSymz d B0) {q q' : List (Fin n)} (hs : seedOf B0 q = seedOf B0 q')
    (a : Fin n) : dvecS B0 q a = dvecS B0 q' a := by
  apply eq_of_bil_cvecS h q'
  intro b
  rw [bil_dvec_cvecS h q', ← hs, bil_dvec_cvecS h q]

/-- **(TS)** The reversed source round on the Euler-dual vectors. -/
theorem dvecS_revRound (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n) :
    (Nonpos (dvecS B0 ks a) ∧ (companionS d B0)ᵀ *ᵥ dvecS B0 ((srcRound n).reverse ++ ks) a =
      -(companionS d B0 *ᵥ dvecS B0 ks a)) ∨
    ∃ i, dvecS B0 ks a = projClassS B0 i ∧
      dvecS B0 ((srcRound n).reverse ++ ks) a = -projClassS B0 i := by
  rcases dvec_signS h hup ks a with hn | ⟨i, hi⟩
  · left
    refine ⟨hn, ?_⟩
    have := round_nonpos h hup ks a hn n le_rfl
    rw [flipB_n, prefixProd_n, show srcPrefix n n = srcRound n from rfl] at this
    rw [transpose_mulVec_dvecS h, this, mulVec_mulVec, ← transpose_mul,
      companionS_mul_coxeter h hup, transpose_neg, transpose_transpose, neg_mulVec]
  · right
    refine ⟨i, hi, ?_⟩
    have := round_proj h hup ks a hi n le_rfl
    rw [flipB_n, show srcPrefix n n = srcRound n from rfl, if_pos i.isLt] at this
    apply mulVec_inj_of_det_ne (A := (companionS d B0)ᵀ)
      (by rw [det_transpose]; exact det_companionS_ne_zero h)
    rw [transpose_mulVec_dvecS h, this, mulVec_neg, companionS_transpose_mulVec_projClassS h]
    simp

/-- **(TS+)** A source round sends an Euler-dual vector `v` to `Φ v`, except that `-[P_i]` goes to
`[P_i]`. -/
theorem dvecS_srcRound (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n) :
    dvecS B0 (srcRound n ++ ks) a = coxeter B0 *ᵥ dvecS B0 ks a ∨
      ∃ i, dvecS B0 ks a = -projClassS B0 i ∧ dvecS B0 (srcRound n ++ ks) a = projClassS B0 i := by
  have hseed : seedOf B0 ((srcRound n).reverse ++ (srcRound n ++ ks)) = seedOf B0 ks := by
    have := seedOf_append_reverse_append B0 (srcRound n).reverse ks
    rwa [List.reverse_reverse, List.append_assoc] at this
  have hd := dvecS_eq_of_seed h hseed a
  rcases dvecS_revRound h hup (srcRound n ++ ks) a with ⟨-, he⟩ | ⟨i, hi, he⟩
  · left
    rw [hd] at he
    apply mulVec_inj_of_det_ne (det_companionS_ne_zero h)
    rw [mulVec_mulVec, companionS_mul_coxeter h hup, neg_mulVec, he, neg_neg]
  · right
    rw [hd] at he
    exact ⟨i, he, hi⟩

end QuiverMutation.SkewSel
