import QuiverMutation.SkewUG.SortS
import QuiverMutation.Affine.Family

/-!
# The auxiliary family `q(t) − ε b`, symmetrizable form (port of `Affine/Family.lean`)

The definitions (`LQ`, `lexF`, `evQ`, `bdel`, `lev`, `vvec`, `qfam`, `Qfam`) are the template's generic ones.
Words act on vectors by `rrW A` (`WeylG.lean`); the positive set consists of nonnegative real roots
(`Spos A`), on which a positive `b` is positive, and real roots are sign coherent (`IsRR.sign`).

* `evG_playGS`, `playG_applyS`: the dictionary between plays (at `Aᵀ`) and the action of words on roots;
* `Qfam_regularS`: the family is regular;
* `Qfam_pos_iffS`, `Qfam_monoS` (the prefix property), `Qfam_actualS` (roots positive for `Qfam t` are
  positive for the actual positions when `ℓ ≥ 0` or `t ≤ 1/|ℓ|`).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d δ : ι → ℤ}
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]


lemma evG_playGS (q : ι → G) (w : List ι) (z : ι → ℤ) :
    evG (playG A.transpose q w) z = evG q (rrW A w z) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => rw [playG_cons, ih, evG_fireS, rrW_cons]

lemma playG_applyS (q : ι → G) (w : List ι) (i : ι) :
    playG A.transpose q w i = evG q (rrW A w (UGFinite.e i)) := by
  rw [← evG_playGS, evG_e]

/-! ### Positive vectors -/

lemma evQ_pos_of_memS (h : SGCM A d) {b : ι → ℤ} (hb : ∀ j, 0 < b j) {z : ι → ℤ} (hz : z ∈ Spos A) :
    0 < evQ (fun j => (b j : ℚ)) z := by
  obtain ⟨hzr, hz0⟩ := hz
  have hne : ∃ j, 0 < z j := by
    by_contra hc; push Not at hc
    exact hzr.ne_zero h (funext fun j => le_antisymm (hc j) (hz0 j))
  obtain ⟨j, hj⟩ := hne
  show 0 < ∑ k, (z k : ℚ) * (b k : ℚ)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => ?_) (Finset.mem_univ j))
  · exact mul_pos (by exact_mod_cast hj) (by exact_mod_cast hb j)
  · exact mul_nonneg (by exact_mod_cast hz0 k) (by exact_mod_cast (hb k).le)

lemma evQ_ne_zero_of_rr (h : SGCM A d) {b : ι → ℤ} (hb : ∀ j, 0 < b j) {z : ι → ℤ} (hz : IsRR A z) :
    evQ (fun j => (b j : ℚ)) z ≠ 0 := by
  rcases hz.sign h with h0 | h0
  · exact (evQ_pos_of_memS h hb ⟨hz, h0⟩).ne'
  · have hm : -z ∈ Spos A := ⟨hz.neg h, fun j => by simp [h0 j]⟩
    have := evQ_pos_of_memS h hb hm
    have e : evQ (fun j => (b j : ℚ)) (-z) = -evQ (fun j => (b j : ℚ)) z := by
      simp [evQ, Finset.sum_neg_distrib]
    rw [e] at this; linarith

/-! ### The family -/

section Fam

variable {p b : ι → ℤ}

lemma Qfam_pos_iffS (h : SGCM A d) (hb : ∀ j, 0 < b j) (t : ℚ) {z : ι → ℤ} (hz : z ∈ Spos A) :
    0 < evG (Qfam p b δ t) z ↔ 0 < evQ (qfam p b δ t) z := by
  rw [Qfam, evG_lexF, lex_pos_iff, evQ_neg]
  have := evQ_pos_of_memS h hb hz
  constructor
  · rintro (h' | ⟨-, h'⟩)
    · exact h'
    · linarith
  · exact Or.inl

/-- The family is regular. -/
lemma Qfam_regularS (h : SGCM A d) (hb : ∀ j, 0 < b j) (t : ℚ) :
    Regular A.transpose (Qfam p b δ t) := by
  intro w i
  rw [playG_applyS, Qfam, evG_lexF, evQ_neg]
  exact lex_ne_zero_of_snd (neg_ne_zero.2 (evQ_ne_zero_of_rr h hb ((IsRR.simple i).app w)))

lemma vpos_of_Qfam_posS (h : SGCM A d) (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {t : ℚ} (ht : 0 ≤ t)
    {z : ι → ℤ} (hz : z ∈ Spos A) (hpos : 0 < evG (Qfam p b δ t) z) : 0 < evQ (vvec p b δ) z ∧
      evQ (fun j => (b j : ℚ)) z / bdel b δ < t * evQ (vvec p b δ) z := by
  rw [Qfam_pos_iffS h hb t hz, evQ_qfam] at hpos
  have hbz := evQ_pos_of_memS h hb hz
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  have h1 : 0 < evQ (fun j => (b j : ℚ)) z / bdel b δ := div_pos hbz hbd'
  have h2 : evQ (fun j => (b j : ℚ)) z / bdel b δ < t * evQ (vvec p b δ) z := by
    rw [neg_div] at hpos; linarith
  refine ⟨?_, h2⟩
  by_contra hv; push Not at hv
  have : t * evQ (vvec p b δ) z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hv
  linarith

/-- **Monotonicity of the family** (the prefix property). -/
theorem Qfam_monoS (h : SGCM A d) (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {t t' : ℚ} (ht : 0 ≤ t)
    (htt : t ≤ t') {z : ι → ℤ} (hz : z ∈ Spos A) (hpos : 0 < evG (Qfam p b δ t) z) :
    0 < evG (Qfam p b δ t') z := by
  obtain ⟨hv, h2⟩ := vpos_of_Qfam_posS h hb hbd ht hz hpos
  rw [Qfam_pos_iffS h hb t' hz, evQ_qfam, neg_div]
  have : t * evQ (vvec p b δ) z ≤ t' * evQ (vvec p b δ) z := mul_le_mul_of_nonneg_right htt hv.le
  linarith

/-- **Actual positivity.** Roots positive for `Qfam t` are positive for the actual positions `p`, when
`ℓ ≥ 0` or `t ≤ 1/|ℓ|`. -/
theorem Qfam_actualS (h : SGCM A d) (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {t : ℚ} (ht : 0 ≤ t)
    (hU : 0 ≤ lev p δ ∨ t * (-(lev p δ : ℚ)) ≤ 1) {z : ι → ℤ} (hz : z ∈ Spos A)
    (hpos : 0 < evG (Qfam p b δ t) z) : 0 < evG p z := by
  obtain ⟨hv, h2⟩ := vpos_of_Qfam_posS h hb hbd ht hz hpos
  have hpz : ((evG p z : ℤ) : ℚ) = evQ (fun j => (p j : ℚ)) z := by
    rw [evG_int]; push_cast; rfl
  have hv' := evQ_vvec (p := p) (b := b) (δ := δ) z
  have hbz := evQ_pos_of_memS h hb hz
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  have key : (0 : ℚ) < ((evG p z : ℤ) : ℚ) := by
    rw [hpz]
    set V := evQ (vvec p b δ) z
    set P := evQ (fun j => (p j : ℚ)) z
    set Bz := evQ (fun j => (b j : ℚ)) z
    set ℓ : ℚ := (lev p δ : ℚ)
    have hP : P = V + ℓ * Bz / bdel b δ := by rw [hv']; ring
    rcases hU with hl | hl
    · have : (0 : ℚ) ≤ ℓ := by simp only [ℓ]; exact_mod_cast hl
      have : 0 ≤ ℓ * Bz / bdel b δ := div_nonneg (mul_nonneg this hbz.le) hbd'.le
      linarith
    · rcases le_or_gt 0 ℓ with hl0 | hl0
      · have : 0 ≤ ℓ * Bz / bdel b δ := div_nonneg (mul_nonneg hl0 hbz.le) hbd'.le
        linarith
      · have e1 : (-ℓ) * t * V ≤ V := by nlinarith
        have e2 : ℓ * Bz / bdel b δ = -((-ℓ) * (Bz / bdel b δ)) := by ring
        have e3 : (-ℓ) * (Bz / bdel b δ) < (-ℓ) * (t * V) := mul_lt_mul_of_pos_left h2 (by linarith)
        nlinarith
  exact_mod_cast key

end Fam

end SkewUG

end QuiverMutation
