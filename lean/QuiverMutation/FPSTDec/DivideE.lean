import QuiverMutation.FPSTDec.GQEMut
import QuiverMutation.FPSTConj2.Wiring

/-!
# Casals' canonical grading of a divide quiver and its graded Euler matrix

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §2.2.

For a scannable divide `D` (FPST Def. 13.1; `FPSTConj.ScanDivide`) the vertices of `Q(D)` are nodes and regions,
a region being `⊕` iff its level is even (FPST Def. 4.2). **Casals' grading** [C, §6.4, (canonical-divide-grading)]
gives degree `1` to the arrows `⊕ → ⊖` and `0` to all others (`dD`). `canonGQ D e` is the resulting graded quiver
(`e : D.V ≃ Fin n`).

* `quiver_skew`, `quiver_SL`: `Q(D)` is skew-symmetric without double arrows.
* `arrow_types`: every arrow is `node → ⊕`, `⊕ → ⊖` or `⊖ → node`; so with `blk = 0, 1, 2` for `⊖`, node, `⊕`
  the grading `dD` is the descent grading of the block order: `dD v w = [blk w < blk v]` on arrows.
* **`euler_canonGQ`**: `E(t) = Xᵀ - t X` with `X = 1 - (strictly block-upper part of B)` (a special case of
  EULER-NOTE Prop. 6.1 / [C, Lemma 3.19]).
* `dD_eq_level`: on arrows, `dD v w = [lvl v even ∧ lvl w odd]`, which is gauge equivalent to the level grading
  `ldeg lvl` (`gqe_dD_ldeg`).
-/

namespace QuiverMutation.FPSTDec

open FPSTConj FPST Matrix Tang LaurentPolynomial

set_option linter.unusedSectionVars false

namespace Div

variable (D : ScanDivide)

/-- The level of a vertex of `Q(D)` (of its node, resp. of its region). -/
def lv (v : D.V) : ℕ := (D.ev v.1.2).lvl

/-- `v` is a region (not a node). -/
def IsReg (v : D.V) : Prop := v.1.1 = false

instance (v : D.V) : Decidable (IsReg D v) := by unfold IsReg; infer_instance

/-- **Casals' grading** [C, §6.4]: arrows `⊕ → ⊖` have degree `1`, all other arrows degree `0`. -/
def dD (v w : D.V) : ℤ :=
  if IsReg D v ∧ lv D v % 2 = 0 ∧ IsReg D w ∧ lv D w % 2 = 1 then 1 else 0

/-- Blocks: `⊖` regions `0`, nodes `1`, `⊕` regions `2`. -/
def blk (v : D.V) : ℕ := if v.1.1 then 1 else if lv D v % 2 = 0 then 2 else 0

lemma quiver_apply (v w : D.V) : D.quiver v w = qv D.ev (v.1.1, v.1.2.1) (w.1.1, w.1.2.1) := rfl

lemma not_RR_both {e f : ℕ} (h1 : RR D.ev e f) (h2 : RR D.ev f e) : False := by
  unfold RR at h1 h2; omega

lemma quiver_skew : GIsSkew D.quiver := by
  intro v w
  rw [quiver_apply, quiver_apply]
  rcases v with ⟨⟨bv, x⟩, hv⟩; rcases w with ⟨⟨bw, y⟩, hw⟩
  cases bv <;> cases bw <;> simp only [qv] <;> (try split_ifs) <;> ring

lemma sgn_cases (l : ℕ) : sgn l = 1 ∨ sgn l = -1 := by unfold sgn; split_ifs <;> simp

lemma quiver_SL : SL D.quiver := by
  intro v w
  rw [quiver_apply]
  rcases v with ⟨⟨bv, x⟩, hv⟩; rcases w with ⟨⟨bw, y⟩, hw⟩
  cases bv <;> cases bw <;> simp only [qv]
  · by_cases h1 : RR D.ev x y <;> by_cases h2 : RR D.ev y x
    · exact absurd (not_RR_both D h1 h2) id
    · rw [if_pos h1, if_neg h2]; rcases sgn_cases (D.ev x).lvl with h | h <;> simp [h]
    · rw [if_neg h1, if_pos h2]; rcases sgn_cases (D.ev y).lvl with h | h <;> simp [h]
    · simp [h1, h2]
  · split_ifs <;> [rcases sgn_cases (D.ev x).lvl with h | h <;> simp [h]; simp]
  · split_ifs <;> [rcases sgn_cases (D.ev y).lvl with h | h <;> simp [h]; simp]
  · simp

lemma sgn_pos_iff (l : ℕ) : 0 < sgn l ↔ l % 2 = 0 := by unfold sgn; split_ifs with h <;> simp [h]

lemma sgn_neg_pos_iff (l : ℕ) : 0 < -sgn l ↔ l % 2 = 1 := by unfold sgn; split_ifs with h <;> simp <;> omega

/-- Every arrow is `node → ⊕`, `⊕ → ⊖` or `⊖ → node`. -/
lemma arrow_blk {v w : D.V} (h : 0 < D.quiver v w) :
    (blk D v = 1 ∧ blk D w = 2) ∨ (blk D v = 2 ∧ blk D w = 0) ∨ (blk D v = 0 ∧ blk D w = 1) := by
  rw [quiver_apply] at h
  rcases v with ⟨⟨bv, x⟩, hv⟩; rcases w with ⟨⟨bw, y⟩, hw⟩
  simp only [blk, lv]
  cases bv <;> cases bw <;> simp only [qv] at h
  · by_cases h1 : RR D.ev x y <;> by_cases h2 : RR D.ev y x
    · exact absurd (not_RR_both D h1 h2) id
    · rw [if_pos h1, if_neg h2, sub_zero, sgn_pos_iff] at h
      unfold RR at h1; simp only [Bool.false_eq_true, if_false]; right; left
      constructor <;> split_ifs <;> omega
    · rw [if_neg h1, if_pos h2, zero_sub, sgn_neg_pos_iff] at h
      unfold RR at h2; simp only [Bool.false_eq_true, if_false]; right; left
      constructor <;> split_ifs <;> omega
    · simp [h1, h2] at h
  · split_ifs at h with h1
    · rw [sgn_neg_pos_iff] at h; simp only [Bool.false_eq_true, if_false, if_true]
      right; right; exact ⟨by split_ifs <;> omega, trivial⟩
    · simp at h
  · split_ifs at h with h1
    · rw [sgn_pos_iff] at h; simp only [Bool.false_eq_true, if_false, if_true]
      left; exact ⟨trivial, by split_ifs <;> omega⟩
    · simp at h
  · simp at h

/-- No arrows inside a block. -/
lemma quiver_blk_eq {v w : D.V} (h : blk D v = blk D w) : D.quiver v w = 0 := by
  rcases lt_trichotomy (D.quiver v w) 0 with hl | he | hg
  · have h' : 0 < D.quiver w v := by rw [quiver_skew D v w]; omega
    rcases arrow_blk D h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · exact he
  · rcases arrow_blk D hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- On arrows, Casals' grading is the descent grading of the block order. -/
lemma dD_eq_blk {v w : D.V} (h : 0 < D.quiver v w) : dD D v w = if blk D w < blk D v then 1 else 0 := by
  have := arrow_blk D h
  rcases v with ⟨⟨bv, x⟩, hv⟩; rcases w with ⟨⟨bw, y⟩, hw⟩
  cases bv <;> cases bw <;> simp [dD, blk, IsReg, lv] at this ⊢ <;> (try split_ifs at this ⊢) <;> (try intro) <;> omega

/-- On arrows, Casals' grading only depends on levels: `dD v w = [lvl v even ∧ lvl w odd]`. -/
lemma dD_eq_level {v w : D.V} (h : 0 < D.quiver v w) :
    dD D v w = if lv D v % 2 = 0 ∧ lv D w % 2 = 1 then 1 else 0 := by
  have := arrow_blk D h
  rcases v with ⟨⟨bv, x⟩, hv⟩; rcases w with ⟨⟨bw, y⟩, hw⟩
  cases bv <;> cases bw <;> simp [dD, blk, IsReg, lv] at this ⊢ <;> (try split_ifs at this ⊢) <;> (try intro) <;> omega

end Div

/-! ### The canonical graded quiver and its Euler matrix -/

/-- The graded quiver `(Q(D), d_D)` of a scannable divide with Casals' grading [C, §6.4]. -/
def canonGQ (D : ScanDivide) {n : ℕ} (e : D.V ≃ Fin n) : GradedQuiver n :=
  toGQ D.quiver (Div.quiver_skew D) (Div.dD D) e

/-- `X = 1 - (block-upper part of B)`. -/
def Div.XD (D : ScanDivide) (v w : D.V) : ℤ :=
  if v = w then 1 else if Div.blk D v < Div.blk D w then -D.quiver v w else 0

lemma arrowPoly_toGQ_SL {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (B : Matrix ι ι ℤ) (hB : GIsSkew B)
    (hSL : SL B) (d : ι → ι → ℤ) (e : ι ≃ Fin n) (i j : Fin n) :
    arrowPoly (toGQ B hB d e).deg i j = if B (e.symm i) (e.symm j) = 1 then T (d (e.symm i) (e.symm j)) else 0 := by
  simp only [arrowPoly_apply, toGQ, Multiset.map_replicate, Multiset.sum_replicate]
  rcases hSL (e.symm i) (e.symm j) with h | h | h <;> simp [h]

/-- **`E(t) = Xᵀ - t X` for the canonical grading** of a divide quiver. -/
theorem euler_canonGQ (D : ScanDivide) {n : ℕ} (e : D.V ≃ Fin n) (i j : Fin n) :
    (canonGQ D e).euler i j =
      ((Div.XD D (e.symm j) (e.symm i) : ℤ) : Λ) - T 1 * ((Div.XD D (e.symm i) (e.symm j) : ℤ) : Λ) := by
  simp only [canonGQ, GradedQuiver.euler, gEuler, eulerMat_apply,
    arrowPoly_toGQ_SL _ _ (Div.quiver_SL D)]
  by_cases hij : i = j
  · subst hij
    have h0 : D.quiver (e.symm i) (e.symm i) = 0 := (Div.quiver_skew D).diag _
    simp [Div.XD, h0]
  set v := e.symm i; set w := e.symm j
  have hsk := Div.quiver_skew D v w
  · have hvw : v ≠ w := fun h => hij (e.symm.injective h)
    have hwv : w ≠ v := Ne.symm hvw
    simp only [if_neg hij, Div.XD, if_neg hvw, if_neg hwv, zero_sub]
    rcases Div.quiver_SL D v w with h | h | h
    · -- arrow `w → v`
      have hw : D.quiver w v = 1 := by rw [hsk, h]; norm_num
      have hd := Div.dD_eq_blk D (show 0 < D.quiver w v by omega)
      have hb : Div.blk D v ≠ Div.blk D w := fun hb => by have := Div.quiver_blk_eq D hb; omega
      rw [hd, h, hw]
      rcases Nat.lt_or_gt_of_ne hb with hlt | hlt
      · simp [hlt, Nat.lt_asymm hlt, LaurentPolynomial.invert_T]
      · simp [hlt, Nat.lt_asymm hlt, LaurentPolynomial.invert_T]
    · have hw : D.quiver w v = 0 := by rw [hsk, h]; norm_num
      rw [h, hw]; simp
    · have hw : D.quiver w v = -1 := by rw [hsk, h]
      have hd := Div.dD_eq_blk D (show 0 < D.quiver v w by omega)
      have hb : Div.blk D v ≠ Div.blk D w := fun hb => by have := Div.quiver_blk_eq D hb; omega
      rw [hd, h, hw]
      rcases Nat.lt_or_gt_of_ne hb with hlt | hlt
      · simp [hlt, Nat.lt_asymm hlt, LaurentPolynomial.invert_T]
      · have hn : ¬ Div.blk D v < Div.blk D w := Nat.lt_asymm hlt
        simp only [hlt, hn, if_true, if_false, LaurentPolynomial.invert_T]
        rw [← T_add]; norm_num

/-- Casals' grading is gauge equivalent to the level grading (`h(v) = ⌈lvl v / 2⌉`). -/
theorem gqe_dD_ldeg (D : ScanDivide) (hadj : LAdj D.quiver (Div.lv D)) :
    GQE D.quiver (Div.dD D) D.quiver (ldeg (Div.lv D)) := by
  refine GQE.of_gauge (Div.quiver_skew D) (fun v => -(((Div.lv D v + 1) / 2 : ℕ) : ℤ)) (fun v w h => ?_)
  rw [Div.dD_eq_level D h]
  dsimp only
  have := hadj v w (by omega)
  have e1 : ((Div.lv D v + 1) / 2 : ℕ) * 2 + (Div.lv D v + 1) % 2 = Div.lv D v + 1 := Nat.div_add_mod' _ _
  have e2 : ((Div.lv D w + 1) / 2 : ℕ) * 2 + (Div.lv D w + 1) % 2 = Div.lv D w + 1 := Nat.div_add_mod' _ _
  unfold ldeg
  split_ifs <;> omega

end QuiverMutation.FPSTDec
