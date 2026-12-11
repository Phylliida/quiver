import QuiverMutation.GenSection
import QuiverMutation.SkewSel.OrderS
import QuiverMutation.SkewSel.PerronS
import QuiverMutation.SkewUG.AccDescS

/-!
# Sections and their frames for a skew-symmetrizable matrix (species `GenSection`, Lemmas 3.1–3.2)

`IsSymz d B`, `B` upper labelled. Normalized projectives `P_i = projClassS B i` (`χ(P_i, x) = d_i x_i`),
`x = (m, i) ↦ tclassS B m i = Φ^m P_i`, sections `k` (`IsSection B k`, the sign pattern of `B`).

* `projClassS_sub_outS`: `P_i − Σ_j pos(−b_ji) P_j = e_i`.
* `tmeshS` (Lemma 3.1): `Φ^{m+1}P_i + Φ^m P_i = Σ_l pos(b_li) Φ^{m+1}P_l + Σ_j pos(−b_ji) Φ^m P_j`.
* `IsMove.meshS`: at a move at `i`, `x'_i = −x_i + Σ_b |b_bi| x_b`.
* `SecFrameS d B k w`: `w ∈ W`, `χ(x_a, w e_b) = d_a δ_ab`, and the Euler Gram matrix of the `w e_a` is
  `secES d B k` (the weighted Euler matrix of the reflected quiver `secQ B k`).
* `SecFrameS.move`: a move at `i` replaces `w` by `w s_i`; `secFrameS_exists`: every section has a frame.
Reachability of sections is the skew-symmetric `section_induction` applied to the sign matrix `signMatrixS B`.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### Sign facts -/

lemma pos_iff_neg_symz (h : IsSymz d B) (i j : Fin n) : 0 < B i j ↔ B j i < 0 := by
  calc
    0 < B i j ↔ 0 < d i * B i j := (mul_pos_iff_of_pos_left (h.pos i)).symm
    _ ↔ 0 < d j * (-B j i) := by rw [h.2 i j, mul_neg]
    _ ↔ B j i < 0 := by rw [mul_pos_iff_of_pos_left (h.pos j), neg_pos]

lemma zero_iff_symz (h : IsSymz d B) (i j : Fin n) : B i j = 0 ↔ B j i = 0 := by
  have := h.2 i j
  constructor
  · intro h0; rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 (neg_eq_zero.1 this.symm)).resolve_left (h.pos j).ne'
  · intro h0; rw [h0, mul_zero, neg_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (h.pos i).ne'

lemma diag_zero_symz (h : IsSymz d B) (i : Fin n) : B i i = 0 := by
  have := h.2 i i
  have h2 : d i * B i i = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left (h.pos i).ne'

lemma abs_mul_symz (h : IsSymz d B) (i j : Fin n) : d i * |B i j| = d j * |B j i| := by
  rw [← abs_of_pos (h.pos i), ← abs_mul, h.2 i j, abs_neg, abs_mul, abs_of_pos (h.pos j)]

lemma lower_nonpos (h : IsSymz d B) (hup : UpperLabelled B) {a b : Fin n} (hab : b < a) : B a b ≤ 0 := by
  by_contra hc; push Not at hc
  have := (pos_iff_neg_symz h a b).1 hc
  have := hup b a hab; omega

/-! ### The mesh identity -/

lemma companionDual_transpose_mulVec_projClassS (B : Mat n) (j : Fin n) :
    (companion (dualExchangeS B))ᵀ *ᵥ projClassS B j = simple j := by
  rw [projClassS, mulVec_mulVec, ← transpose_mul, companionInv_mul, transpose_one, one_mulVec]

/-- `P_i − Σ_j pos(−b_ji) P_j = e_i`. -/
lemma projClassS_sub_outS (h : IsSymz d B) (hup : UpperLabelled B) (i : Fin n) :
    projClassS B i - ∑ j, pos (-B j i) • projClassS B j = simple i := by
  apply companionT_mulVec_inj (dualExchangeS B)
  rw [mulVec_sub, mulVec_sum, companionDual_transpose_mulVec_projClassS]
  simp only [mulVec_smul, companionDual_transpose_mulVec_projClassS]
  ext c
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simple, mulVec,
    dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [companion, dualExchangeS, neg_apply, transpose_apply, neg_neg]
  by_cases hc : c = i
  · subst hc; simp [diag_zero_symz h, pos]
  · rw [if_neg (Ne.symm hc), if_neg hc, zero_sub]
    rcases lt_or_gt_of_ne hc with hlt | hlt
    · rw [if_neg (not_lt.2 hlt.le)]
      have := hup c i hlt
      simp [pos, max_eq_right (by omega : -B c i ≤ 0)]
    · rw [if_pos hlt]
      have := lower_nonpos h hup hlt
      simp [pos, max_eq_left (by omega : 0 ≤ -B c i)]

lemma tclassS_succ (h : IsSymz d B) (hup : UpperLabelled B) (m : ℤ) (i : Fin n) :
    tclassS B (m + 1) i = coxeter B *ᵥ tclassS B m i := by
  unfold tclassS
  rw [mulVec_mulVec, ← coxPowS_one_eq h hup, ← coxPowS_add, add_comm]

/-- **Lemma 3.1 (mesh identity)** at the projectives:
`ΦP_i + P_i = Σ_l pos(b_li) ΦP_l + Σ_j pos(−b_ji) P_j`. -/
lemma mesh_projS (h : IsSymz d B) (hup : UpperLabelled B) (i : Fin n) :
    coxeter B *ᵥ projClassS B i + projClassS B i =
      ∑ l, pos (B l i) • (coxeter B *ᵥ projClassS B l) + ∑ j, pos (-B j i) • projClassS B j := by
  set U := companionS d B
  have hUΦ : ∀ v, U *ᵥ (coxeter B *ᵥ v) = -(Uᵀ *ᵥ v) := fun v => by
    rw [mulVec_mulVec, companionS_mul_coxeter h hup, neg_mulVec]
  have hUt : ∀ j, Uᵀ *ᵥ projClassS B j = d j • simple j := companionS_transpose_mulVec_projClassS h
  have hout := projClassS_sub_outS h hup i
  have hUe : U *ᵥ simple i = d i • simple i - ∑ l, (pos (B l i) * d l) • simple l := by
    ext c
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simple, mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, U,
      companionS]
    by_cases hc : c = i
    · subst hc; simp [diag_zero_symz h, pos]
    · rw [if_neg hc, if_neg hc, zero_sub]
      rcases lt_or_gt_of_ne hc with hlt | hlt
      · rw [if_pos hlt]
        have := hup c i hlt
        simp [Finset.sum_ite_eq, pos, max_eq_left this]; ring
      · rw [if_neg (not_lt.2 hlt.le)]
        have := lower_nonpos h hup hlt
        simp [Finset.sum_ite_eq, pos, max_eq_right this]
  have hUP : U *ᵥ projClassS B i = U *ᵥ simple i + ∑ j, pos (-B j i) • (U *ᵥ projClassS B j) := by
    rw [← hout, mulVec_sub, mulVec_sum]
    simp only [mulVec_smul]; abel
  have hL : U *ᵥ (coxeter B *ᵥ projClassS B i + projClassS B i) = -(d i • simple i) + U *ᵥ projClassS B i := by
    rw [mulVec_add, hUΦ, hUt]
  have hR : U *ᵥ (∑ l, pos (B l i) • (coxeter B *ᵥ projClassS B l) + ∑ j, pos (-B j i) • projClassS B j) =
      -∑ l, (pos (B l i) * d l) • simple l + ∑ j, pos (-B j i) • (U *ᵥ projClassS B j) := by
    rw [mulVec_add, mulVec_sum, mulVec_sum]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mulVec_smul, hUΦ, hUt, smul_neg, smul_smul]
    · exact Finset.sum_congr rfl fun j _ => mulVec_smul _ _ _
  apply eq_of_sub_eq_zero
  apply Matrix.eq_zero_of_mulVec_eq_zero (det_companionS_ne_zero h)
  rw [mulVec_sub, hL, hR, hUP, hUe]
  abel

/-- **Lemma 3.1 (mesh identity)** at level `m`. -/
lemma tmeshS (h : IsSymz d B) (hup : UpperLabelled B) (m : ℤ) (i : Fin n) :
    tclassS B (m + 1) i + tclassS B m i =
      ∑ l, pos (B l i) • tclassS B (m + 1) l + ∑ j, pos (-B j i) • tclassS B m j := by
  have hc : ∀ v, coxPowS B m *ᵥ (coxeter B *ᵥ v) = coxeter B *ᵥ (coxPowS B m *ᵥ v) := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← coxPowS_one_eq h hup, ← coxPowS_add, ← coxPowS_add, add_comm]
  simp only [tclassS_succ h hup]
  unfold tclassS
  have := congrArg (coxPowS B m *ᵥ ·) (mesh_projS h hup i)
  simp only [mulVec_add, mulVec_sum, mulVec_smul, hc] at this
  exact this

/-! ### Moves -/

lemma isSection_signMatrixS {k : Fin n → ℤ} : IsSection (signMatrixS B) k ↔ IsSection B k := by
  unfold IsSection; simp only [signMatrixS_pos_iff]

lemma isMove_signMatrixS {k k' : Fin n → ℤ} {i : Fin n} : IsMove (signMatrixS B) k k' i ↔ IsMove B k k' i := by
  unfold IsMove; rw [isSection_signMatrixS, isSection_signMatrixS]

lemma upper_signMatrixS (hup : UpperLabelled B) : UpperLabelled (signMatrixS B) := by
  intro i j hij
  have := hup i j hij
  unfold signMatrixS; split_ifs <;> omega

lemma IsMove.levelsS (h : IsSymz d B) {k k' : Fin n → ℤ} {i : Fin n} (hm : IsMove B k k' i) {b : Fin n} :
    (0 < B b i → k' b = k b ∧ (k b = k i ∧ k' i = k i - 1 ∨ k b = k i + 1 ∧ k' i = k i + 1)) ∧
    (0 < B i b → k' b = k b ∧ (k b = k i ∧ k' i = k i + 1 ∨ k b = k i - 1 ∧ k' i = k i - 1)) := by
  have := (isMove_signMatrixS.2 hm).levels (signMatrixS_skew h) (b := b)
  simpa only [signMatrixS_pos_iff] using this

/-- **The mesh at a move**: the new element is `x'_i = −x_i + Σ_b |b_bi| x_b`. -/
lemma IsMove.meshS (h : IsSymz d B) (hup : UpperLabelled B) {k k' : Fin n → ℤ} {i : Fin n}
    (hm : IsMove B k k' i) :
    tclassS B (k' i) i = -tclassS B (k i) i + ∑ b, |B b i| • tclassS B (k b) b := by
  have hterm : ∀ b, |B b i| • tclassS B (k b) b =
      if k' i = k i + 1 then pos (B b i) • tclassS B (k i + 1) b + pos (-B b i) • tclassS B (k i) b
      else pos (B b i) • tclassS B (k i) b + pos (-B b i) • tclassS B (k i - 1) b := by
    intro b
    obtain ⟨h1, h2⟩ := IsMove.levelsS h hm (b := b)
    rcases lt_trichotomy (B b i) 0 with hbi | hbi | hbi
    · have hib : 0 < B i b := (pos_iff_neg_symz h i b).2 hbi
      have hp1 : pos (-B b i) = |B b i| := by
        unfold pos; rw [max_eq_left (by omega), abs_of_neg hbi]
      have hp2 : pos (B b i) = 0 := by unfold pos; rw [max_eq_right hbi.le]
      simp only [hp1, hp2, zero_smul, zero_add]
      obtain ⟨-, hlev⟩ := h2 hib
      split_ifs with hk
      · rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
        · rw [h3]
        · omega
      · rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
        · omega
        · rw [h3]
    · simp [hbi, pos]
    · have hp1 : pos (B b i) = |B b i| := by unfold pos; rw [max_eq_left hbi.le, abs_of_pos hbi]
      have hp2 : pos (-B b i) = 0 := by unfold pos; rw [max_eq_right (by omega)]
      simp only [hp1, hp2, zero_smul, add_zero]
      obtain ⟨-, hlev⟩ := h1 hbi
      split_ifs with hk
      · rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
        · omega
        · rw [h3]
      · rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
        · rw [h3]
        · omega
  simp only [hterm]
  rcases hm.2.2 with hk | hk
  · have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
    simp only [hki, if_true, Finset.sum_add_distrib]
    rw [← tmeshS h hup]; abel
  · have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
    have hne : ¬ (k i - 1 = k i + 1) := by omega
    simp only [hki, hne, if_false, Finset.sum_add_distrib]
    have := tmeshS h hup (k i - 1) i
    rw [sub_add_cancel] at this
    rw [← this]; abel

/-! ### Frames of sections -/

/-- The weighted Euler matrix of `Q_k`. -/
def secES (d : Fin n → ℤ) (B : Mat n) (k : Fin n → ℤ) : Mat n :=
  fun a b => if a = b then d a else -(d a * pos (secQ B k a b))

/-- **A frame of the section `k`**: `w ∈ W`, `χ(x_a, w e_b) = d_a δ_ab` for `x_a = tclassS B (k a) a`, and the
Euler Gram matrix of the `w e_a` is `secES d B k`. -/
def SecFrameS (d : Fin n → ℤ) (B : Mat n) (k : Fin n → ℤ) (w : Mat n) : Prop :=
  IsW (cartan B) w ∧
    (∀ a b, bil (companionS d B) (tclassS B (k a) a) (w *ᵥ simple b) = if a = b then d a else 0) ∧
    ∀ a b, bil (companionS d B) (w *ᵥ simple a) (w *ᵥ simple b) = secES d B k a b

lemma secFrameS_zero (h : IsSymz d B) (hup : UpperLabelled B) : SecFrameS d B 0 1 := by
  refine ⟨IsW.one, fun a b => ?_, fun a b => ?_⟩
  · rw [one_mulVec, Pi.zero_apply, tclassS_zero, bil_projClassS h]
    by_cases hab : a = b
    · subst hab; simp [simple]
    · simp [simple, Pi.single_apply, hab, Ne.symm hab]
  · rw [one_mulVec, one_mulVec, bil_simple_left]
    simp only [mulVec, dotProduct, simple, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, secES, secQ, Pi.zero_apply, if_true, companionS]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg hab]
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [if_pos hlt]; unfold pos; rw [max_eq_left (hup a b hlt)]
      · rw [if_neg (not_lt.2 hlt.le)]; unfold pos; rw [max_eq_right (lower_nonpos h hup hlt)]; simp

/-- The weighted Euler matrix of `Q_k` around the vertex of a move. -/
lemma IsMove.eulerS (h : IsSymz d B) {k k' : Fin n → ℤ} {i : Fin n} (hm : IsMove B k k' i)
    {b : Fin n} (hb : b ≠ i) :
    (k' i = k i + 1 → secES d B k i b = -(d i * |B i b|) ∧ secES d B k b i = 0 ∧ secES d B k' i b = 0 ∧
      secES d B k' b i = -(d b * |B b i|)) ∧
    (k' i = k i - 1 → secES d B k i b = 0 ∧ secES d B k b i = -(d b * |B b i|) ∧
      secES d B k' i b = -(d i * |B i b|) ∧ secES d B k' b i = 0) := by
  obtain ⟨h1, h2⟩ := IsMove.levelsS h hm (b := b)
  have hib : i ≠ b := Ne.symm hb
  simp only [secES, secQ, if_neg hb, if_neg hib]
  rcases lt_trichotomy (B i b) 0 with hlt | hz | hgt
  · have hbi : 0 < B b i := (pos_iff_neg_symz h b i).2 hlt
    obtain ⟨hb', hlev⟩ := h1 hbi
    rw [hb', abs_of_neg hlt, abs_of_pos hbi]
    have e1 : pos (-B i b) = -B i b := by unfold pos; rw [max_eq_left (by omega)]
    have e2 : pos (B i b) = 0 := by unfold pos; rw [max_eq_right hlt.le]
    have e3 : pos (-B b i) = 0 := by unfold pos; rw [max_eq_right (by omega)]
    have e4 : pos (B b i) = B b i := by unfold pos; rw [max_eq_left hbi.le]
    constructor
    · intro hk'
      rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
      · omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        simp [e1, e2, e3, e4]
    · intro hk'
      rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        simp [e1, e2, e3, e4]
      · omega
  · have hbi : B b i = 0 := (zero_iff_symz h i b).1 hz
    simp [hz, hbi, pos]
  · have hbi : B b i < 0 := (pos_iff_neg_symz h i b).1 hgt
    obtain ⟨hb', hlev⟩ := h2 hgt
    rw [hb', abs_of_pos hgt, abs_of_neg hbi]
    have e1 : pos (-B i b) = 0 := by unfold pos; rw [max_eq_right (by omega)]
    have e2 : pos (B i b) = B i b := by unfold pos; rw [max_eq_left hgt.le]
    have e3 : pos (-B b i) = -B b i := by unfold pos; rw [max_eq_left (by omega)]
    have e4 : pos (B b i) = 0 := by unfold pos; rw [max_eq_right hbi.le]
    constructor
    · intro hk'
      rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        simp [e1, e2, e3, e4]
      · omega
    · intro hk'
      rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
      · omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        simp [e1, e2, e3, e4]

lemma IsMove.eulerS_of_ne {k k' : Fin n → ℤ} {i : Fin n} (hm : IsMove B k k' i) {a b : Fin n}
    (ha : a ≠ i) (hb : b ≠ i) : secES d B k' a b = secES d B k a b := by
  simp only [secES, secQ, hm.eq_of_ne ha, hm.eq_of_ne hb]

/-- **Lemma 3.2, inductive step**: a move at `i` replaces the frame `w` by `w s_i`. -/
theorem SecFrameS.move (h : IsSymz d B) (hup : UpperLabelled B) {k k' : Fin n → ℤ} {i : Fin n}
    {w : Mat n} (hw : SecFrameS d B k w) (hm : IsMove B k k' i) :
    SecFrameS d B k' (w * reflMat (cartan B) (simple i)) := by
  obtain ⟨hW, hdual, hgram⟩ := hw
  have hC : ∀ b, b ≠ i → cartan B i b = -|B i b| := fun b hb => by
    simp [cartan, Ne.symm hb]
  have hCii : cartan B i i = 2 := by simp [cartan]
  have hsym := abs_mul_symz h
  have hBii : |B i i| = 0 := by rw [diag_zero_symz h, abs_zero]
  have hx : ∀ b, bil (companionS d B) (tclassS B (k' i) i) (w *ᵥ simple b) =
      -(if i = b then d i else 0) + |B b i| * d b := by
    intro b
    rw [IsMove.meshS h hup hm, bil_add_l, bil_neg_l, bil_sum_l, hdual]
    simp only [bil_smul_l, hdual, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨hW.comp (isW_simple i), fun a b => ?_, fun a b => ?_⟩
  · rw [refl_simple_mulVec, bil_sub_r, bil_smul_r]
    by_cases ha : a = i
    · rw [ha, hx, hx, hBii]
      by_cases hb : b = i
      · subst hb; simp only [if_true, hCii, hBii]; ring
      · rw [hC b hb]; simp only [if_neg (Ne.symm hb), if_true]
        have := hsym i b
        linear_combination -this
    · rw [hm.eq_of_ne ha, hdual, hdual]; simp [ha]
  · simp only [refl_simple_mulVec, bil_sub_l, bil_sub_r, bil_smul_l, bil_smul_r, hgram]
    have hii : secES d B k i i = d i := by simp [secES]
    have hii' : secES d B k' i i = d i := by simp [secES]
    rcases hm.2.2 with hk | hk
    · have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb, hii, hii', hCii]; ring
      · rw [ha]
        obtain ⟨e1, -, e3, -⟩ := (IsMove.eulerS h hm hb).1 hki
        rw [hii, hCii, hC b hb, e1, e3]; ring
      · rw [hb]
        obtain ⟨-, e2, -, e4⟩ := (IsMove.eulerS h hm ha).1 hki
        rw [hii, hCii, hC a ha, e2, e4]
        have := hsym a i
        linear_combination this
      · obtain ⟨-, e2a, -, -⟩ := (IsMove.eulerS h hm ha).1 hki
        obtain ⟨e1b, -, -, -⟩ := (IsMove.eulerS h hm hb).1 hki
        rw [hii, hC a ha, hC b hb, e2a, e1b, IsMove.eulerS_of_ne hm ha hb]; ring
    · have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb, hii, hii', hCii]; ring
      · rw [ha]
        obtain ⟨e1, -, e3, -⟩ := (IsMove.eulerS h hm hb).2 hki
        rw [hii, hCii, hC b hb, e1, e3]; ring
      · rw [hb]
        obtain ⟨-, e2, -, e4⟩ := (IsMove.eulerS h hm ha).2 hki
        rw [hii, hCii, hC a ha, e2, e4]
        have := hsym a i
        linear_combination this
      · obtain ⟨-, e2a, -, -⟩ := (IsMove.eulerS h hm ha).2 hki
        obtain ⟨e1b, -, -, -⟩ := (IsMove.eulerS h hm hb).2 hki
        rw [hii, hC a ha, hC b hb, e2a, e1b, IsMove.eulerS_of_ne hm ha hb]
        have := hsym a i
        linear_combination (-|B i b|) * this

/-- **Induction over sections** (species): via the sign matrix. -/
theorem section_inductionS (h : IsSymz d B) (hup : UpperLabelled B)
    {P : (Fin n → ℤ) → Prop} {ks : Fin n → ℤ} (hks : IsSection B ks) (h0 : P ks)
    (hmove : ∀ k k' i, IsMove B k k' i → P k → P k') {k : Fin n → ℤ} (hk : IsSection B k) :
    P k :=
  section_induction (B := signMatrixS B) (signMatrixS_skew h) (upper_signMatrixS hup)
    (isSection_signMatrixS.2 hks) h0 (fun k k' i hm => hmove k k' i (isMove_signMatrixS.1 hm))
    (isSection_signMatrixS.2 hk)

/-- **Lemma 3.2(a)** (species): every section has a frame. -/
theorem secFrameS_exists (h : IsSymz d B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) : ∃ w, SecFrameS d B k w :=
  section_inductionS (P := fun k => ∃ w, SecFrameS d B k w) h hup (isSection_zero B)
    ⟨1, secFrameS_zero h hup⟩ (fun _ _ _ hm ⟨w, hw⟩ => ⟨_, hw.move h hup hm⟩) hk

end QuiverMutation.SkewSel
