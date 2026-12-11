import QuiverMutation.SkewUG.R2CorrectS

/-!
# The fast rank-2 macro is correct: the affine Euclidean jump (SKEWAFF4)

For a positive pair `x = Γ a`, `y = Γ b` with `p q = 4` (`p = ⟨x^∨, y⟩`, `q = ⟨y^∨, x⟩`), the vectors
`w = 2x − q y` and `v = p x − 2y` lie in the radical of the form on `ℤx + ℤy` (`aff_rad`), so a double move
(on `b`, then on `a`) translates the pair by `(w, v)` (`aff_id1`, `aff_id2`, `aff_step1`, `aff_step2`). If `h(w) < 0`,
all double moves while `h(x + m w), h(y + m v) ≥ 0` are lowering (`aff_reach`); their number is
`m* = min(⌊h(x)/−h(w)⌋, ⌊h(y)/−h(v)⌋)` (`aff_char`), found exactly by the binary search on `[0, R]` once
`m* ≤ Bn ≤ R` (`mstar_le`); at most two further moves end obtuse.

* **`aff_correct`**: `affC` returns an obtuse end of a rank-2 descent.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- `w = 2x − ⟨y^∨, x⟩ y`. -/
def wA (d : Fin n → ℤ) (B : Mat n) (x y : Vec n) : Vec n := (2 : ℤ) • x - cpS d B y x • y

/-- `v = ⟨x^∨, y⟩ x − 2y`. -/
def vA (d : Fin n → ℤ) (B : Mat n) (x y : Vec n) : Vec n := cpS d B x y • x - (2 : ℤ) • y

/-- The state with `Γ a = X`, `Γ b = Y`. -/
def Jst (Γ : Fin n → Vec n) (a b : Fin n) (X Y : Vec n) : Fin n → Vec n :=
  Function.update (Function.update Γ a X) b Y

lemma Jst_a {Γ : Fin n → Vec n} {a b : Fin n} (hab : a ≠ b) (X Y : Vec n) : Jst Γ a b X Y a = X := by
  rw [Jst, Function.update_of_ne hab, Function.update_self]

lemma Jst_b (Γ : Fin n → Vec n) (a b : Fin n) (X Y : Vec n) : Jst Γ a b X Y b = Y := by
  rw [Jst, Function.update_self]

lemma wA_eq (x y : Vec n) : wA d B x y = (2 : ℤ) • x + (-cpS d B y x) • y := by
  rw [wA, neg_smul, sub_eq_add_neg]

lemma vA_eq (x y : Vec n) : vA d B x y = cpS d B x y • x + (-2 : ℤ) • y := by
  rw [vA, neg_smul, sub_eq_add_neg]

lemma normPos_neg_of_pos {φ : Fin n → ℝ} {z : Vec n} (hz : 0 < ev φ z) : normPos φ (-z) = z := by
  unfold normPos; rw [if_pos (by rw [ev_neg]; linarith), neg_neg]

lemma normPos_of_pos {φ : Fin n → ℝ} {z : Vec n} (hz : 0 < ev φ z) : normPos φ z = z := by
  unfold normPos; rw [if_neg (not_lt.2 hz.le)]

section Alg

variable (h : IsSymz d B) {x y : Vec n} (rx : IsRealRoot (cartan B) x) (ry : IsRealRoot (cartan B) y)
  (h4 : cpS d B x y * cpS d B y x = 4)
include h rx ry h4

/-- **The radical**: `w` and `v` are orthogonal to `x` and `y`. -/
lemma aff_rad : bil (symz d B) (wA d B x y) x = 0 ∧ bil (symz d B) (wA d B x y) y = 0 ∧
    bil (symz d B) (vA d B x y) x = 0 ∧ bil (symz d B) (vA d B x y) y = 0 := by
  have bxx := realRoot_bil_self h rx
  have byy := realRoot_bil_self h ry
  have byx : bil (symz d B) y x = bil (symz d B) x y := bil_symz_comm h y x
  have hp := cpS_mul h rx y
  have hq := cpS_mul h ry x
  rw [byx] at hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wA_eq, bil_add_smul_left]
    linear_combination 2 * bxx - cpS d B y x * byx + cpS d B y x * hp - rootLen d B x * h4
  · rw [wA_eq, bil_add_smul_left]
    linear_combination -cpS d B y x * byy - 2 * hq
  · rw [vA_eq, bil_add_smul_left]
    linear_combination cpS d B x y * bxx - 2 * byx + 2 * hp
  · rw [vA_eq, bil_add_smul_left]
    linear_combination -2 * byy - cpS d B x y * hq + rootLen d B y * h4

lemma aff_bil (m k : ℤ) :
    bil (symz d B) (x + m • wA d B x y) (y + k • vA d B x y) = bil (symz d B) x y ∧
    bil (symz d B) (x + m • wA d B x y) (x + m • wA d B x y) = bil (symz d B) x x ∧
    bil (symz d B) (y + k • vA d B x y) (y + k • vA d B x y) = bil (symz d B) y y := by
  obtain ⟨r1, r2, r3, r4⟩ := aff_rad h rx ry h4
  have c1 : bil (symz d B) x (wA d B x y) = 0 := by rw [bil_symz_comm h]; exact r1
  have c2 : bil (symz d B) y (wA d B x y) = 0 := by rw [bil_symz_comm h]; exact r2
  have c3 : bil (symz d B) x (vA d B x y) = 0 := by rw [bil_symz_comm h]; exact r3
  have c4 : bil (symz d B) y (vA d B x y) = 0 := by rw [bil_symz_comm h]; exact r4
  have r5 : bil (symz d B) (wA d B x y) (wA d B x y) = 0 := by
    rw [wA_eq x y, bil_add_smul_right, ← wA_eq, r1, r2]; ring
  have r6 : bil (symz d B) (wA d B x y) (vA d B x y) = 0 := by
    rw [vA_eq x y, bil_add_smul_right, r1, r2]; ring
  have r7 : bil (symz d B) (vA d B x y) (vA d B x y) = 0 := by
    rw [vA_eq x y, bil_add_smul_right, ← vA_eq, r3, r4]; ring
  have e : ∀ (u z : Vec n) (t : ℤ), u + t • z = (1 : ℤ) • u + t • z := fun u z t => by rw [one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e x, e y, bil_lin, c3, r2, r6]; ring
  · rw [e x, bil_lin, c1, r1, r5]; ring
  · rw [e y, bil_lin, c4, r4, r7]; ring

lemma aff_cp (m k : ℤ) :
    cpS d B (x + m • wA d B x y) (y + k • vA d B x y) = cpS d B x y ∧
    cpS d B (y + k • vA d B x y) (x + m • wA d B x y) = cpS d B y x := by
  obtain ⟨e1, e2, e3⟩ := aff_bil h rx ry h4 m k
  unfold cpS rootLen
  rw [e1, e2, e3, bil_symz_comm h (y + _), e1, bil_symz_comm h y x]
  exact ⟨rfl, rfl⟩

omit h rx ry in
lemma aff_id1 (m : ℤ) : (y + m • vA d B x y) - cpS d B x y • (x + m • wA d B x y) =
    -(y + (m + 1) • vA d B x y) := by
  ext k
  simp only [wA, vA, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (m * y k) * h4

omit h rx ry in
lemma aff_id2 (m : ℤ) : (x + m • wA d B x y) - cpS d B y x • (y + (m + 1) • vA d B x y) =
    -(x + (m + 1) • wA d B x y) := by
  ext k
  simp only [wA, vA, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (-(m + 1) * x k) * h4

lemma aff_hv {φ : Fin n → ℝ} (hpos : 0 < bil (symz d B) x y) (hw : ev φ (wA d B x y) < 0) :
    ev φ (vA d B x y) < 0 := by
  have hq : 0 < cpS d B y x := (cpS_pos_iff h ry x).2 (by rw [bil_symz_comm h]; exact hpos)
  have hp : 0 < cpS d B x y := (cpS_pos_iff h rx y).2 hpos
  -- `p w = 2 v`
  have hpw : cpS d B x y • wA d B x y = (2 : ℤ) • vA d B x y := by
    ext k
    simp only [wA, vA, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(y k)) * h4
  have := congrArg (ev φ) hpw
  rw [ev_smul, ev_smul] at this
  have hp' : (0 : ℝ) < cpS d B x y := by exact_mod_cast hp
  push_cast at this
  nlinarith

end Alg

/-! ### The double moves -/

section Moves

variable (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {Γ : Fin n → Vec n} {a b : Fin n}
  (hab : a ≠ b) (h4 : cpS d B (Γ a) (Γ b) * cpS d B (Γ b) (Γ a) = 4)
  (hpos : 0 < bil (symz d B) (Γ a) (Γ b)) (hinv : DInvS d B φ Γ)
include h hab h4 hpos hinv

/-- The first move of a double move (on `b`). -/
lemma aff_step1 {m : ℤ} (hJ : DInvS d B φ (Jst Γ a b (Γ a + m • wA d B (Γ a) (Γ b))
      (Γ b + m • vA d B (Γ a) (Γ b))))
    (hy : 0 < ev φ (Γ b + (m + 1) • vA d B (Γ a) (Γ b))) (hv : ev φ (vA d B (Γ a) (Γ b)) < 0) :
    OneStep d B φ b a (Jst Γ a b (Γ a + m • wA d B (Γ a) (Γ b)) (Γ b + m • vA d B (Γ a) (Γ b)))
      (Jst Γ a b (Γ a + m • wA d B (Γ a) (Γ b)) (Γ b + (m + 1) • vA d B (Γ a) (Γ b))) := by
  have rx := (hinv.pos a).1; have ry := (hinv.pos b).1
  have hra := (hJ.pos a).1
  rw [Jst_a hab] at hra
  obtain ⟨e1, -, -⟩ := aff_bil h rx ry h4 m m
  obtain ⟨c1, -⟩ := aff_cp h rx ry h4 m m
  have id1 := aff_id1 h4 (d := d) (B := B) m
  refine ⟨?_, ?_, ?_⟩
  · rw [Jst_a hab, Jst_b, bil_symz_comm h, e1]; exact hpos
  · rw [Jst_a hab, Jst_b, c1, ← ev_sub_smul', id1, ev_neg, abs_neg, abs_of_pos hy]
    rw [ev_add, ev_smul] at hy ⊢; rw [ev_add, ev_smul]; push_cast at hy ⊢; nlinarith
  · rw [Jst_a hab, Jst_b, refl_eq h hra, c1, id1, normPos_neg_of_pos hy]
    simp only [Jst]; rw [Function.update_idem]

/-- The second move of a double move (on `a`). -/
lemma aff_step2 {m : ℤ} (hJ : DInvS d B φ (Jst Γ a b (Γ a + m • wA d B (Γ a) (Γ b))
      (Γ b + (m + 1) • vA d B (Γ a) (Γ b))))
    (hx : 0 < ev φ (Γ a + (m + 1) • wA d B (Γ a) (Γ b))) (hw : ev φ (wA d B (Γ a) (Γ b)) < 0) :
    OneStep d B φ a b (Jst Γ a b (Γ a + m • wA d B (Γ a) (Γ b)) (Γ b + (m + 1) • vA d B (Γ a) (Γ b)))
      (Jst Γ a b (Γ a + (m + 1) • wA d B (Γ a) (Γ b)) (Γ b + (m + 1) • vA d B (Γ a) (Γ b))) := by
  have rx := (hinv.pos a).1; have ry := (hinv.pos b).1
  have hrb := (hJ.pos b).1
  rw [Jst_b] at hrb
  obtain ⟨e1, -, -⟩ := aff_bil h rx ry h4 m (m + 1)
  obtain ⟨-, c2⟩ := aff_cp h rx ry h4 m (m + 1)
  have id2 := aff_id2 h4 (d := d) (B := B) m
  refine ⟨?_, ?_, ?_⟩
  · rw [Jst_a hab, Jst_b, e1]; exact hpos
  · rw [Jst_a hab, Jst_b, c2, ← ev_sub_smul', id2, ev_neg, abs_neg, abs_of_pos hx]
    rw [ev_add, ev_smul] at hx ⊢; rw [ev_add, ev_smul]; push_cast at hx ⊢; nlinarith
  · rw [Jst_a hab, Jst_b, refl_eq h hrb, c2, id2, normPos_neg_of_pos hx]
    simp only [Jst]; rw [Function.update_comm (Ne.symm hab), Function.update_idem]

omit h hab h4 hpos hinv in
lemma Jst_zero : Jst Γ a b (Γ a + (0 : ℤ) • wA d B (Γ a) (Γ b)) (Γ b + (0 : ℤ) • vA d B (Γ a) (Γ b)) = Γ := by
  simp only [zero_smul, add_zero, Jst, Function.update_eq_self]

include hgen in
/-- **The double moves are a rank-2 descent** while the predicted heights stay nonnegative. -/
lemma aff_reach (hw : ev φ (wA d B (Γ a) (Γ b)) < 0) :
    ∀ k : ℕ, (∀ m : ℤ, 0 ≤ m → m ≤ k → 0 ≤ ev φ (Γ a + m • wA d B (Γ a) (Γ b)) ∧
        0 ≤ ev φ (Γ b + m • vA d B (Γ a) (Γ b))) →
      R2 d B φ a b Γ (Jst Γ a b (Γ a + (k : ℤ) • wA d B (Γ a) (Γ b)) (Γ b + (k : ℤ) • vA d B (Γ a) (Γ b))) := by
  have rx := (hinv.pos a).1; have ry := (hinv.pos b).1
  have hv := aff_hv h rx ry h4 hpos hw
  intro k
  induction k with
  | zero => intro _; rw [Nat.cast_zero, Jst_zero]; exact .refl
  | succ k ih =>
    intro hP
    have hR := ih fun m h0 hm => hP m h0 (by push_cast; omega)
    have hJ := (R2.props h hgen hab hR hinv).1
    obtain ⟨-, hy0⟩ := hP (k + 1) (by omega) (by push_cast; omega)
    obtain ⟨hx0, -⟩ := hP (k + 1) (by omega) (by push_cast; omega)
    -- strict positivity by genericity: both are real roots (reflections of real roots, negated)
    have hyr : IsRealRoot (cartan B) (Γ b + ((k : ℤ) + 1) • vA d B (Γ a) (Γ b)) := by
      have := realRoot_neg h (realRoot_reflMatS h (hJ.pos a).1 (hJ.pos b).1)
      rwa [Jst_a hab, Jst_b, refl_eq h (by have := (hJ.pos a).1; rwa [Jst_a hab] at this),
        (aff_cp h rx ry h4 k k).1, aff_id1 h4, neg_neg] at this
    have hy : 0 < ev φ (Γ b + ((k : ℤ) + 1) • vA d B (Γ a) (Γ b)) :=
      lt_of_le_of_ne (by exact_mod_cast hy0) (hgen _ hyr).symm
    have s1 := aff_step1 h hab h4 hpos hinv hJ hy hv
    have hJ1 := (s1.dstep h (Ne.symm hab) hJ).inv h hgen hJ
    have hxr : IsRealRoot (cartan B) (Γ a + ((k : ℤ) + 1) • wA d B (Γ a) (Γ b)) := by
      have := realRoot_neg h (realRoot_reflMatS h (hJ1.pos b).1 (hJ1.pos a).1)
      rwa [Jst_a hab, Jst_b, refl_eq h (by have := (hJ1.pos b).1; rwa [Jst_b] at this),
        (aff_cp h rx ry h4 k (k + 1)).2, aff_id2 h4, neg_neg] at this
    have hx : 0 < ev φ (Γ a + ((k : ℤ) + 1) • wA d B (Γ a) (Γ b)) :=
      lt_of_le_of_ne (by exact_mod_cast hx0) (hgen _ hxr).symm
    have s2 := aff_step2 h hab h4 hpos hinv hJ1 hx hw
    push_cast
    exact (hR.tail (Or.inr s1)).tail (Or.inl s2)


/-- The second vector of a double move is a real root. -/
lemma aff_yroot {m : ℤ} (hJ : DInvS d B φ (Jst Γ a b (Γ a + m • wA d B (Γ a) (Γ b))
      (Γ b + m • vA d B (Γ a) (Γ b)))) : IsRealRoot (cartan B) (Γ b + (m + 1) • vA d B (Γ a) (Γ b)) := by
  have := realRoot_neg h (realRoot_reflMatS h (hJ.pos a).1 (hJ.pos b).1)
  rwa [Jst_a hab, Jst_b, refl_eq h (by have := (hJ.pos a).1; rwa [Jst_a hab] at this),
    (aff_cp h (hinv.pos a).1 (hinv.pos b).1 h4 m m).1, aff_id1 h4, neg_neg] at this

/-- The first vector of a double move is a real root. -/
lemma aff_xroot {m : ℤ} (hJ : DInvS d B φ (Jst Γ a b (Γ a + m • wA d B (Γ a) (Γ b))
      (Γ b + (m + 1) • vA d B (Γ a) (Γ b)))) : IsRealRoot (cartan B) (Γ a + (m + 1) • wA d B (Γ a) (Γ b)) := by
  have := realRoot_neg h (realRoot_reflMatS h (hJ.pos b).1 (hJ.pos a).1)
  rwa [Jst_a hab, Jst_b, refl_eq h (by have := (hJ.pos b).1; rwa [Jst_b] at this),
    (aff_cp h (hinv.pos a).1 (hinv.pos b).1 h4 m (m + 1)).2, aff_id2 h4, neg_neg] at this

end Moves

/-- `m* = min(⌊h(x)/−h(w)⌋, ⌊h(y)/−h(v)⌋)`. -/
noncomputable def mstar (φ : Fin n → ℝ) (x y w v : Vec n) : ℤ :=
  min ⌊ev φ x / -ev φ w⌋ ⌊ev φ y / -ev φ v⌋

/-- **The double moves allowed are exactly `m ≤ m*`.** -/
lemma aff_char {φ : Fin n → ℝ} {x y w v : Vec n} (hw : ev φ w < 0) (hv : ev φ v < 0) (m : ℤ) :
    (0 ≤ ev φ (x + m • w) ∧ 0 ≤ ev φ (y + m • v)) ↔ m ≤ mstar φ x y w v := by
  unfold mstar
  rw [le_min_iff, Int.le_floor, Int.le_floor, le_div_iff₀ (by linarith), le_div_iff₀ (by linarith), ev_add,
    ev_smul, ev_add, ev_smul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

section Correct

variable (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {Γ : Fin n → Vec n} {a b : Fin n}
  (hab : a ≠ b) (h4 : cpS d B (Γ a) (Γ b) * cpS d B (Γ b) (Γ a) = 4)
  (hpos : 0 < bil (symz d B) (Γ a) (Γ b)) (hinv : DInvS d B φ Γ)
include h hgen hab h4 hpos hinv

/-- **The affine jump is correct**: `affC` returns an obtuse end of a rank-2 descent, when the heights are at
most `h_min·Bn` and the search range is `R ≥ Bn`. -/
theorem aff_correct (O : Oracle φ) {R Bn : ℕ} {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (hHa : ev φ (Γ a) ≤ hmin * Bn)
    (hHb : ev φ (Γ b) ≤ hmin * Bn) (hR : Bn ≤ R)
    (hw : ev φ (wA d B (Γ a) (Γ b)) < 0) :
    R2 d B φ a b Γ (affC (symz d B) O R Γ a b).val ∧
      bil (symz d B) ((affC (symz d B) O R Γ a b).val a) ((affC (symz d B) O R Γ a b).val b) ≤ 0 := by
  have rx := (hinv.pos a).1; have ry := (hinv.pos b).1
  have hv := aff_hv h rx ry h4 hpos hw
  have hchar := aff_char (x := Γ a) (y := Γ b) hw hv
  set M := mstar φ (Γ a) (Γ b) (wA d B (Γ a) (Γ b)) (vA d B (Γ a) (Γ b)) with hMdef
  have hM0 : 0 ≤ M := (hchar 0).1 ⟨by simpa using (hinv.pos a).2.le, by simpa using (hinv.pos b).2.le⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = M := ⟨M.toNat, Int.toNat_of_nonneg hM0⟩
  have hRk := aff_reach h hgen hab h4 hpos hinv hw k (fun m _ hm' => (hchar m).2 (hk ▸ hm'))
  rw [hk] at hRk
  have hJ := (R2.props h hgen hab hRk hinv).1
  have hX := hmle _ (hJ.pos a); rw [Jst_a hab] at hX
  have hmax : ev φ (Γ a + (M + 1) • wA d B (Γ a) (Γ b)) < 0 ∨
      ev φ (Γ b + (M + 1) • vA d B (Γ a) (Γ b)) < 0 := by
    by_contra hc; push Not at hc
    have := (hchar (M + 1)).1 hc; omega
  -- `m* ≤ Bn`
  have hMB : M ≤ Bn := by
    have hMx := (hchar M).2 le_rfl
    have hY := hmle _ (hJ.pos b); rw [Jst_b] at hY
    rw [ev_add, ev_smul, ev_add, ev_smul] at hMx
    rw [ev_add, ev_smul] at hX hY
    have hM0' : (0 : ℝ) ≤ M := by exact_mod_cast hM0
    suffices (M : ℝ) ≤ Bn by exact_mod_cast this
    have e1 : (M : ℝ) * hmin ≤ Bn * hmin := by
      rcases hmax with h1 | h1
      · rw [ev_add, ev_smul] at h1; push_cast at h1
        nlinarith [mul_nonneg hM0' (show 0 ≤ -ev φ (wA d B (Γ a) (Γ b)) - hmin by linarith)]
      · rw [ev_add, ev_smul] at h1; push_cast at h1
        nlinarith [mul_nonneg hM0' (show 0 ≤ -ev φ (vA d B (Γ a) (Γ b)) - hmin by linarith)]
    exact le_of_mul_le_mul_right e1 hm
  -- the search finds `m*`
  have ew : (2 : ℤ) • Γ a - cpS d B (Γ b) (Γ a) • Γ b = wA d B (Γ a) (Γ b) := rfl
  have ev' : cpS d B (Γ a) (Γ b) • Γ a - (2 : ℤ) • Γ b = vA d B (Γ a) (Γ b) := rfl
  have hsearch : (affSearchC O.toRawO R (Γ a) (Γ b) (wA d B (Γ a) (Γ b)) (vA d B (Γ a) (Γ b))).val = M := by
    unfold affSearchC
    rw [val_floorSearchC]
    refine Exact.floorSearch_log (fun m => ?_) _ 0 R hM0 (hMB.trans (by exact_mod_cast hR)) ?_
    · simp only [Costed.val_bind, Costed.val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt,
        decide_eq_true_eq]
      exact hchar m
    · unfold sFuel
      have h1 : (R : ℤ) < 2 ^ (Nat.log 2 R + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) R
      linarith
  have cp1 := copG_symz h rx (Γ b)
  have cp2 := copG_symz h ry (Γ a)
  simp only [affC, Costed.val_bind, cp1, cp2, ew, ev', hsearch, O.lin_spec,
    sign_eq_pos_iff']
  set X := Γ a + M • wA d B (Γ a) (Γ b) with hXd
  set Y := Γ b + M • vA d B (Γ a) (Γ b) with hYd
  set J := Jst Γ a b X Y with hJd
  have hJa : J a = X := Jst_a hab X Y
  have hJb : J b = Y := Jst_b Γ a b X Y
  obtain ⟨cp1', -⟩ := aff_cp h rx ry h4 M M
  have hpJ : 0 < bil (symz d B) (J a) (J b) := by rw [hJa, hJb, (aff_bil h rx ry h4 M M).1]; exact hpos
  have hp : 0 < cpS d B (Γ a) (Γ b) := (cpS_pos_iff h rx _).2 hpos
  have hq : 0 < cpS d B (Γ b) (Γ a) := (cpS_pos_iff h ry _).2 (by rw [bil_symz_comm h]; exact hpos)
  have hXp : 0 < ev φ X := by have := (hJ.pos a).2; rwa [hJa] at this
  split_ifs with hs
  · -- the first move is a flip
    have hmv : Function.update (Function.update Γ a X) b (Y - cpS d B (Γ a) (Γ b) • X) = mv d B φ J a b := by
      rw [mv, hJa, hJb, cp1', normPos_of_pos hs]
      simp only [hJd, Jst, Function.update_idem]
    simp only [Costed.val_pure]
    rw [hmv]
    have hlow : Low d B φ J a b := by
      rw [low_iff, hJa, hJb, cp1']
      rw [ev_sub_smul'] at hs
      have : (0 : ℝ) < cpS d B (Γ a) (Γ b) := by exact_mod_cast hp
      exact ⟨mul_pos this hXp, by linarith [mul_pos this hXp]⟩
    refine ⟨hRk.tail (Or.inr (oneStep_mv h hJ hpJ hlow)), ?_⟩
    rw [mv_flip h hab (hJ.pos a).1 (by rw [hJa, hJb, cp1']; exact hs.le)]
    linarith
  · -- a continuation, then a flip
    simp only [Costed.val_bind, Costed.val_pure, val_normPosC]
    set Y' := Γ b + (M + 1) • vA d B (Γ a) (Γ b) with hY'd
    have hid1 : Y - cpS d B (Γ a) (Γ b) • X = -Y' := aff_id1 h4 M
    have hY'eq : cpS d B (Γ a) (Γ b) • X - Y = Y' := by rw [← neg_sub, hid1, neg_neg]
    rw [hY'eq]
    have hy0 : 0 ≤ ev φ Y' := by rw [hid1, ev_neg] at hs; linarith
    have hx0 : ev φ (Γ a + (M + 1) • wA d B (Γ a) (Γ b)) < 0 := hmax.resolve_right (by linarith)
    have hyr := aff_yroot h hab h4 hpos hinv hJ
    have hy : 0 < ev φ Y' := lt_of_le_of_ne hy0 (hgen _ hyr).symm
    have s1 := aff_step1 h hab h4 hpos hinv hJ hy hv
    set Jm := Jst Γ a b X Y' with hJmd
    have hJm := (s1.dstep h (Ne.symm hab) hJ).inv h hgen hJ
    have hJma : Jm a = X := Jst_a hab X Y'
    have hJmb : Jm b = Y' := Jst_b Γ a b X Y'
    obtain ⟨-, cq⟩ := aff_cp h rx ry h4 M (M + 1)
    have hid2 : X - cpS d B (Γ b) (Γ a) • Y' = -(Γ a + (M + 1) • wA d B (Γ a) (Γ b)) := aff_id2 h4 M
    have hz : 0 < ev φ (X - cpS d B (Γ b) (Γ a) • Y') := by rw [hid2, ev_neg]; linarith
    have hmv : Function.update (Function.update Γ a (normPos φ (X - cpS d B (Γ b) (Γ a) • Y'))) b Y' =
        mv d B φ Jm b a := by
      rw [mv, hJma, hJmb, cq]
      simp only [hJmd, Jst]
      rw [Function.update_comm (Ne.symm hab), Function.update_idem]
    rw [hmv]
    have hpJm : 0 < bil (symz d B) (Jm b) (Jm a) := by
      rw [hJma, hJmb, bil_symz_comm h, (aff_bil h rx ry h4 M (M + 1)).1]; exact hpos
    have hlow : Low d B φ Jm b a := by
      rw [low_iff, hJma, hJmb, cq]
      rw [ev_sub_smul'] at hz
      have : (0 : ℝ) < cpS d B (Γ b) (Γ a) := by exact_mod_cast hq
      exact ⟨mul_pos this hy, by linarith [mul_pos this hy]⟩
    refine ⟨(hRk.tail (Or.inr s1)).tail (Or.inl (oneStep_mv h hJm hpJm hlow)), ?_⟩
    rw [bil_symz_comm h, mv_flip h (Ne.symm hab) (hJm.pos b).1 (by rw [hJma, hJmb, cq]; exact hz.le)]
    linarith

end Correct

end QuiverMutation.SkewUG.AccS
