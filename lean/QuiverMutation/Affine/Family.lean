import QuiverMutation.Affine.Classes

/-!
# The auxiliary family `q(t) − ε b` (core lemma (d) for the macro)

Functionals with an infinitesimal are functionals with values in `Lex (ℚ × ℚ)`: `toLex (q j, -b j)` stands for
`q j − ε b j`. For the actual integer positions `p` on the component, the level `ℓ = p(δ)` and a positive
integer `b`, the family is
`q(t) = −b / b(δ) + t v`, `v = p − ℓ b / b(δ)`, and `Qfam t = q(t) − ε b`.

* `Qfam_regular`: no coordinate of `Qfam t` vanishes after any word (`b` is positive on roots).
* `Qfam_level`: the level of `Qfam t` is negative.
* **`Qfam_mono`**: for `0 ≤ t ≤ t'`, `N(Qfam t) ⊆ N(Qfam t')`: by `posPlay_mono` and `isAct_prefix`, sorts of
  `Qfam t` are prefixes of sorts of `Qfam t'` (the prefix property of the family).
* **`Qfam_actual`**: if `ℓ ≥ 0`, or `ℓ < 0` and `t ≤ 1/|ℓ|`, every root positive for `Qfam t` is positive for
  `p`, so sorts of `Qfam t` are positive plays of the actual positions.
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℤ} {δ : ι → ℤ}

/-- Values `a + ε b` as lexicographic pairs (a type synonym with its own instances, so that generic lemmas
over linearly ordered groups apply without instance diamonds). -/
def LQ := Lex (ℚ × ℚ)

instance : AddCommGroup LQ := inferInstanceAs (AddCommGroup (Lex (ℚ × ℚ)))
instance : LinearOrder LQ := inferInstanceAs (LinearOrder (Lex (ℚ × ℚ)))
instance : IsOrderedAddMonoid LQ := inferInstanceAs (IsOrderedAddMonoid (Lex (ℚ × ℚ)))

/-- `a + ε b`. -/
def LQ.mk (a b : ℚ) : LQ := toLex (a, b)

/-- The two components. -/
def LQ.fst (x : LQ) : ℚ := (ofLex (show Lex (ℚ × ℚ) from x)).1
def LQ.snd (x : LQ) : ℚ := (ofLex (show Lex (ℚ × ℚ) from x)).2

@[simp] lemma LQ.fst_mk (a b : ℚ) : (LQ.mk a b).fst = a := rfl
@[simp] lemma LQ.snd_mk (a b : ℚ) : (LQ.mk a b).snd = b := rfl

lemma LQ.zero_def : (0 : LQ) = LQ.mk 0 0 := rfl

lemma LQ.mk_add (a b c d : ℚ) : LQ.mk a b + LQ.mk c d = LQ.mk (a + c) (b + d) := rfl

lemma LQ.mk_neg (a b : ℚ) : -LQ.mk a b = LQ.mk (-a) (-b) := rfl

lemma LQ.mk_sub (a b c d : ℚ) : LQ.mk a b - LQ.mk c d = LQ.mk (a - c) (b - d) := rfl

lemma LQ.mk_zsmul (z : ℤ) (a b : ℚ) : z • LQ.mk a b = LQ.mk (z * a) (z * b) := by
  show z • (toLex (a, b) : Lex (ℚ × ℚ)) = toLex ((z : ℚ) * a, (z : ℚ) * b)
  rw [← toLex_smul]; congr 1

lemma LQ.mk_lt_mk (a b c d : ℚ) : LQ.mk a b < LQ.mk c d ↔ a < c ∨ (a = c ∧ b < d) := by
  show (toLex (a, b) : Lex (ℚ × ℚ)) < toLex (c, d) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]

lemma LQ.mk_le_mk (a b c d : ℚ) : LQ.mk a b ≤ LQ.mk c d ↔ a < c ∨ (a = c ∧ b ≤ d) := by
  show (toLex (a, b) : Lex (ℚ × ℚ)) ≤ toLex (c, d) ↔ _
  rw [Prod.Lex.toLex_le_toLex]

lemma LQ.eta (x : LQ) : LQ.mk x.fst x.snd = x := rfl

lemma lex_pos_iff (a b : ℚ) : (0 : LQ) < LQ.mk a b ↔ 0 < a ∨ (a = 0 ∧ 0 < b) := by
  rw [LQ.zero_def, LQ.mk_lt_mk]; simp [eq_comm]

lemma lex_ne_zero_of_snd {a b : ℚ} (hb : b ≠ 0) : LQ.mk a b ≠ 0 := by
  intro h
  have := congr_arg LQ.snd h
  simp only [LQ.snd_mk, LQ.zero_def] at this
  exact hb this

/-- The lexicographic functional `q + ε β`. -/
def lexF (q β : ι → ℚ) : ι → LQ := fun j => LQ.mk (q j) (β j)

/-- Evaluation of a rational functional. -/
def evQ (q : ι → ℚ) (z : ι → ℤ) : ℚ := ∑ j, (z j : ℚ) * q j

lemma evG_lexF (q β : ι → ℚ) (z : ι → ℤ) : evG (lexF q β) z = LQ.mk (evQ q z) (evQ β z) := by
  unfold evG evQ
  have h : ∀ (s : Finset ι), ∑ j ∈ s, z j • lexF q β j =
      LQ.mk (∑ j ∈ s, (z j : ℚ) * q j) (∑ j ∈ s, (z j : ℚ) * β j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, lexF, LQ.mk_zsmul,
        LQ.mk_add]
  exact h Finset.univ

/-! ### Roots along a word -/

/-- The vector map of a word: `s_{w₁} ∘ ⋯ ∘ s_{w_k}`. -/
def rootW (A : Matrix ι ι ℤ) : List ι → (ι → ℤ) → ι → ℤ
  | [], z => z
  | a :: w, z => UGFinite.refl A a (rootW A w z)

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

lemma evG_playG (hA : GCM A) (q : ι → G) (w : List ι) (z : ι → ℤ) :
    evG (playG A q w) z = evG q (rootW A w z) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => rw [playG_cons, ih, evG_fire hA]; rfl

lemma playG_apply (hA : GCM A) (q : ι → G) (w : List ι) (i : ι) :
    playG A q w i = evG q (rootW A w (e i)) := by
  rw [← evG_playG hA, evG_e]

lemma Q_rootW (hA : GCM A) (w : List ι) (z : ι → ℤ) : Q A (rootW A w z) (rootW A w z) = Q A z z := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [rootW]; rw [Q_refl hA, ih]

/-! ### Positive vectors -/

lemma evQ_pos_of_mem {b : ι → ℤ} (hb : ∀ j, 0 < b j) {z : ι → ℤ} (hz : z ∈ S A) :
    0 < evQ (fun j => (b j : ℚ)) z := by
  obtain ⟨hz0, hzz⟩ := hz
  have hne : ∃ j, 0 < z j := by
    by_contra h; push Not at h
    have : z = 0 := funext fun j => le_antisymm (h j) (hz0 j)
    rw [this] at hzz; simp [Q] at hzz
  obtain ⟨j, hj⟩ := hne
  show 0 < ∑ k, (z k : ℚ) * (b k : ℚ)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => ?_) (Finset.mem_univ j))
  · exact mul_pos (by exact_mod_cast hj) (by exact_mod_cast hb j)
  · exact mul_nonneg (by exact_mod_cast hz0 k) (by exact_mod_cast (hb k).le)

lemma evQ_ne_zero_of_norm (hA : AffData A δ) {b : ι → ℤ} (hb : ∀ j, 0 < b j) {z : ι → ℤ}
    (hz : Q A z z = 2) : evQ (fun j => (b j : ℚ)) z ≠ 0 := by
  rcases sign_coherent_aff hA hz with h | h
  · exact (evQ_pos_of_mem hb ⟨h, hz⟩).ne'
  · have hm : -z ∈ S A := ⟨fun j => by simp [h j], by rw [Q_neg_left, Q_neg_right, neg_neg, hz]⟩
    have := evQ_pos_of_mem hb hm
    have e : evQ (fun j => (b j : ℚ)) (-z) = -evQ (fun j => (b j : ℚ)) z := by
      simp [evQ, Finset.sum_neg_distrib]
    rw [e] at this; linarith

/-! ### The family -/

/-- `b(δ)`. -/
def bdel (b δ : ι → ℤ) : ℤ := ∑ j, b j * δ j

/-- The level `ℓ = p(δ)`. -/
def lev (p δ : ι → ℤ) : ℤ := ∑ j, δ j * p j

/-- `v = p − ℓ b / b(δ)`. -/
def vvec (p b δ : ι → ℤ) : ι → ℚ := fun j => (p j : ℚ) - (lev p δ : ℚ) * b j / bdel b δ

/-- `q(t) = −b / b(δ) + t v`. -/
def qfam (p b δ : ι → ℤ) (t : ℚ) : ι → ℚ := fun j => -(b j : ℚ) / bdel b δ + t * vvec p b δ j

/-- `Qfam t = q(t) − ε b`. -/
def Qfam (p b δ : ι → ℤ) (t : ℚ) : ι → LQ := lexF (qfam p b δ t) (fun j => -(b j : ℚ))

section Fam

variable {p b : ι → ℤ}

lemma evQ_neg (q : ι → ℚ) (z : ι → ℤ) : evQ (fun j => -q j) z = -evQ q z := by
  simp [evQ, Finset.sum_neg_distrib]

lemma evQ_qfam (t : ℚ) (z : ι → ℤ) :
    evQ (qfam p b δ t) z = -evQ (fun j => (b j : ℚ)) z / bdel b δ + t * evQ (vvec p b δ) z := by
  simp only [evQ, qfam, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; ring

lemma evQ_vvec (z : ι → ℤ) :
    evQ (vvec p b δ) z = evQ (fun j => (p j : ℚ)) z -
      (lev p δ : ℚ) * evQ (fun j => (b j : ℚ)) z / bdel b δ := by
  simp only [evQ, vvec, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_; ring

lemma evQ_delta_b : evQ (fun j => (b j : ℚ)) δ = bdel b δ := by
  simp [evQ, bdel, mul_comm]

lemma evQ_delta_p : evQ (fun j => (p j : ℚ)) δ = lev p δ := by
  simp [evQ, lev]

lemma evG_int (p z : ι → ℤ) : evG p z = ∑ j, z j * p j := by simp [evG]

lemma Qfam_pos_iff (hb : ∀ j, 0 < b j) (t : ℚ) {z : ι → ℤ} (hz : z ∈ S A) :
    0 < evG (Qfam p b δ t) z ↔ 0 < evQ (qfam p b δ t) z := by
  rw [Qfam, evG_lexF, lex_pos_iff, evQ_neg]
  have := evQ_pos_of_mem hb hz
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · linarith
  · exact Or.inl

/-- The level of the family is negative. -/
lemma Qfam_level (hbd : 0 < bdel b δ) (t : ℚ) : evG (Qfam p b δ t) δ < 0 := by
  rw [Qfam, evG_lexF, evQ_qfam, evQ_vvec, evQ_delta_b, evQ_delta_p, LQ.zero_def, LQ.mk_lt_mk]
  left
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  field_simp
  linarith

/-- The family is regular. -/
lemma Qfam_regular (hA : AffData A δ) (hb : ∀ j, 0 < b j) (t : ℚ) : Regular A (Qfam p b δ t) := by
  intro w i
  rw [playG_apply hA.gcm, Qfam, evG_lexF, evQ_neg]
  refine lex_ne_zero_of_snd (neg_ne_zero.2 (evQ_ne_zero_of_norm hA hb ?_))
  rw [Q_rootW hA.gcm, Q_e_e hA.gcm]

lemma vpos_of_Qfam_pos (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {t : ℚ} (ht : 0 ≤ t) {z : ι → ℤ}
    (hz : z ∈ S A) (h : 0 < evG (Qfam p b δ t) z) : 0 < evQ (vvec p b δ) z ∧
      evQ (fun j => (b j : ℚ)) z / bdel b δ < t * evQ (vvec p b δ) z := by
  rw [Qfam_pos_iff hb t hz, evQ_qfam] at h
  have hbz := evQ_pos_of_mem hb hz
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  have h1 : 0 < evQ (fun j => (b j : ℚ)) z / bdel b δ := div_pos hbz hbd'
  have h2 : evQ (fun j => (b j : ℚ)) z / bdel b δ < t * evQ (vvec p b δ) z := by
    rw [neg_div] at h; linarith
  refine ⟨?_, h2⟩
  by_contra hv; push Not at hv
  have : t * evQ (vvec p b δ) z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hv
  linarith

/-- **Monotonicity of the family** (the prefix property). -/
theorem Qfam_mono (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {t t' : ℚ} (ht : 0 ≤ t) (htt : t ≤ t')
    {z : ι → ℤ} (hz : z ∈ S A) (h : 0 < evG (Qfam p b δ t) z) : 0 < evG (Qfam p b δ t') z := by
  obtain ⟨hv, h2⟩ := vpos_of_Qfam_pos hb hbd ht hz h
  rw [Qfam_pos_iff hb t' hz, evQ_qfam, neg_div]
  have : t * evQ (vvec p b δ) z ≤ t' * evQ (vvec p b δ) z := mul_le_mul_of_nonneg_right htt hv.le
  linarith

/-- **Actual positivity.** Roots positive for `Qfam t` are positive for the actual positions `p`, when
`ℓ ≥ 0` or `t ≤ 1/|ℓ|`. -/
theorem Qfam_actual (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {t : ℚ} (ht : 0 ≤ t)
    (hU : 0 ≤ lev p δ ∨ t * (-(lev p δ : ℚ)) ≤ 1) {z : ι → ℤ} (hz : z ∈ S A)
    (h : 0 < evG (Qfam p b δ t) z) : 0 < evG p z := by
  obtain ⟨hv, h2⟩ := vpos_of_Qfam_pos hb hbd ht hz h
  have hpz : ((evG p z : ℤ) : ℚ) = evQ (fun j => (p j : ℚ)) z := by
    rw [evG_int]; push_cast; rfl
  have hv' := evQ_vvec (p := p) (b := b) (δ := δ) z
  have hbz := evQ_pos_of_mem hb hz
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
      · -- `P ≥ (-ℓ) t V + ℓ Bz / b(δ) > 0`
        have e1 : (-ℓ) * t * V ≤ V := by nlinarith
        have e2 : ℓ * Bz / bdel b δ = -((-ℓ) * (Bz / bdel b δ)) := by ring
        have e3 : (-ℓ) * (Bz / bdel b δ) < (-ℓ) * (t * V) := mul_lt_mul_of_pos_left h2 (by linarith)
        nlinarith
  exact_mod_cast key

/-- At `t = 0` every coordinate is negative: the empty word sorts `Qfam 0`. -/
lemma Qfam_zero_nonpos (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) (j : ι) : Qfam p b δ 0 j ≤ 0 := by
  rw [Qfam, lexF, qfam, zero_mul, add_zero, LQ.zero_def]
  refine le_of_lt ((LQ.mk_lt_mk _ _ _ _).2 (Or.inl ?_))
  have : (0 : ℚ) < b j := by exact_mod_cast hb j
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  rw [neg_div]
  exact neg_neg_of_pos (div_pos this hbd')

end Fam

end Affine

end QuiverMutation
