import QuiverMutation.SkewUG.AccelS

/-!
# The rank-2 descent of a pair: the math of the fast macro (SKEWAFF4)

Notation: `(·,·) = bil (symz d B)`, `c(u, x) = ⟨u^∨, x⟩ = cpS d B u x`. The move `mv Γ a b` replaces `Γ b` by
`normPos (Γ b - c(Γ a, Γ b) Γ a)` (= `OneStep b a`); it is lowering (`Low`) iff `0 < c h(Γ a) < 2 h(Γ b)`.

* A lowering move is either a **flip** (the pair becomes obtuse, `mv_flip`) or a **continuation** (`Cont`,
  `Γ b ↦ c Γ a - Γ b`), which keeps the pairing and the lengths, hence both coroot pairings (`cont_cp`).
* **Alternation** (`cont_not_low`): after a continuation on `b`, the move on `b` is not lowering.
* **Wild pairs** (`wild_decay`): if `c(x,y)c(y,x) ≥ 5`, a continuation followed by a lowering move shrinks the
  product of the heights by a factor `< 2/3`.
* **Finite pairs** (`finite_three`): if `c(x,y)c(y,x) ≤ 3`, three alternating continuations are impossible.
* **The height product of an obtuse end is minimal** (`r2_prod_le`): every state reached by a rank-2 descent
  has height product at least that of any obtuse end (forward coordinates in the end pair, nonnegative by Kac,
  linearly independent). Hence all obtuse ends have the same product (`r2_prod_eq`), and whether the thick macro
  exists is decided by any single obtuse end (`thick_iff_end`).
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The lowering condition of the move replacing `Γ b` using `Γ a`. -/
def Low (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) (Γ : Fin n → Vec n) (a b : Fin n) : Prop :=
  |ev φ (Γ b) - cpS d B (Γ a) (Γ b) * ev φ (Γ a)| < ev φ (Γ b)

/-- The move replacing `Γ b` by `normPos (Γ b - ⟨(Γ a)^∨, Γ b⟩ Γ a)`. -/
noncomputable def mv (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) (Γ : Fin n → Vec n) (a b : Fin n) :
    Fin n → Vec n :=
  Function.update Γ b (normPos φ (Γ b - cpS d B (Γ a) (Γ b) • Γ a))

/-- A continuation move on `b`: `Γ b ↦ c Γ a - Γ b`, of positive smaller height. -/
def Cont (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) (a b : Fin n) (Γ Γ' : Fin n → Vec n) : Prop :=
  Γ' = Function.update Γ b (cpS d B (Γ a) (Γ b) • Γ a - Γ b) ∧
    0 < ev φ (cpS d B (Γ a) (Γ b) • Γ a - Γ b) ∧ ev φ (cpS d B (Γ a) (Γ b) • Γ a - Γ b) < ev φ (Γ b)

lemma low_iff {φ : Fin n → ℝ} {Γ : Fin n → Vec n} {a b : Fin n} :
    Low d B φ Γ a b ↔ 0 < cpS d B (Γ a) (Γ b) * ev φ (Γ a) ∧
      cpS d B (Γ a) (Γ b) * ev φ (Γ a) < 2 * ev φ (Γ b) := by
  unfold Low; rw [abs_sub_lt_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma ev_sub_smul2 (φ : Fin n → ℝ) (x y : Vec n) (c : ℤ) : ev φ (c • x - y) = c * ev φ x - ev φ y := by
  rw [sub_eq_add_neg, ev_add, ev_smul, ev_neg]; ring

lemma oneStep_mv (h : IsSymz d B) {φ : Fin n → ℝ} {Γ : Fin n → Vec n} (hinv : DInvS d B φ Γ) {a b : Fin n}
    (hp : 0 < bil (symz d B) (Γ a) (Γ b)) (hl : Low d B φ Γ a b) : OneStep d B φ b a Γ (mv d B φ Γ a b) := by
  refine ⟨by rw [bil_symz_comm h]; exact hp, hl, ?_⟩
  rw [refl_eq h (hinv.pos a).1]; rfl

lemma pairStep_mv (h : IsSymz d B) {φ : Fin n → ℝ} {Γ : Fin n → Vec n} (hinv : DInvS d B φ Γ) {i j : Fin n}
    (hp : 0 < bil (symz d B) (Γ i) (Γ j)) :
    (Low d B φ Γ i j → PairStep d B φ i j Γ (mv d B φ Γ i j)) ∧
      (Low d B φ Γ j i → PairStep d B φ i j Γ (mv d B φ Γ j i)) := by
  have hp' : 0 < bil (symz d B) (Γ j) (Γ i) := by rw [bil_symz_comm h]; exact hp
  exact ⟨fun hl => Or.inr (oneStep_mv h hinv hp hl), fun hl => Or.inl (oneStep_mv h hinv hp' hl)⟩

/-- Bilinear expansion on two-term combinations. -/
lemma bil_lin (S : Mat n) (a b a' b' : ℤ) (x y x' y' : Vec n) :
    bil S (a • x + b • y) (a' • x' + b' • y') =
      a * a' * bil S x x' + a * b' * bil S x y' + b * a' * bil S y x' + b * b' * bil S y y' := by
  rw [bil_add_smul_left, bil_add_smul_right, bil_add_smul_right]; ring

section Moves

variable (h : IsSymz d B) {φ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} {a b : Fin n}
include h

/-- A flip: if `h(Γ b - c Γ a) ≥ 0`, the move makes the pair obtuse. -/
lemma mv_flip (hab : a ≠ b) (ha : IsRealRoot (cartan B) (Γ a))
    (hz : 0 ≤ ev φ (Γ b - cpS d B (Γ a) (Γ b) • Γ a)) :
    bil (symz d B) (mv d B φ Γ a b a) (mv d B φ Γ a b b) = -bil (symz d B) (Γ a) (Γ b) := by
  have hn : normPos φ (Γ b - cpS d B (Γ a) (Γ b) • Γ a) = Γ b - cpS d B (Γ a) (Γ b) • Γ a := by
    unfold normPos; rw [if_neg (not_lt.2 hz)]
  simp only [mv, Function.update_of_ne hab, Function.update_self, hn]
  rw [show Γ b - cpS d B (Γ a) (Γ b) • Γ a = (1 : ℤ) • Γ b + (-cpS d B (Γ a) (Γ b)) • Γ a by
    rw [one_smul, neg_smul, sub_eq_add_neg], bil_add_smul_right, ← cpS_mul h ha, realRoot_bil_self h ha]
  ring

/-- A lowering move with `h(Γ b - c Γ a) < 0` is a continuation. -/
lemma mv_cont (hl : Low d B φ Γ a b) (hz : ev φ (Γ b - cpS d B (Γ a) (Γ b) • Γ a) < 0) :
    Cont d B φ a b Γ (mv d B φ Γ a b) := by
  have he : cpS d B (Γ a) (Γ b) • Γ a - Γ b = -(Γ b - cpS d B (Γ a) (Γ b) • Γ a) := by abel
  have hn : normPos φ (Γ b - cpS d B (Γ a) (Γ b) • Γ a) = cpS d B (Γ a) (Γ b) • Γ a - Γ b := by
    unfold normPos; rw [if_pos hz, he]
  refine ⟨by rw [mv, hn], ?_, ?_⟩
  · rw [he, ev_neg]; linarith
  · rw [ev_sub_smul2]; rw [ev_sub_smul'] at hz
    have := hl; unfold Low at this; rw [abs_lt] at this; linarith [this.1]

omit h in
lemma Cont.ne (hab : a ≠ b) (hc : Cont d B φ a b Γ Γ') : Γ' a = Γ a := by
  rw [hc.1, Function.update_of_ne hab]

omit h in
lemma Cont.eq_b (hc : Cont d B φ a b Γ Γ') : Γ' b = cpS d B (Γ a) (Γ b) • Γ a - Γ b := by
  rw [hc.1, Function.update_self]

/-- A continuation keeps the pairing. -/
lemma cont_bil (hab : a ≠ b) (ha : IsRealRoot (cartan B) (Γ a)) (hc : Cont d B φ a b Γ Γ') :
    bil (symz d B) (Γ' a) (Γ' b) = bil (symz d B) (Γ a) (Γ b) := by
  rw [hc.ne hab, hc.eq_b, show cpS d B (Γ a) (Γ b) • Γ a - Γ b =
    cpS d B (Γ a) (Γ b) • Γ a + (-1 : ℤ) • Γ b by rw [neg_one_smul, sub_eq_add_neg], bil_add_smul_right,
    realRoot_bil_self h ha, ← cpS_mul h ha]
  ring

/-- A continuation keeps the length of the moved vector. -/
lemma cont_bil_self (ha : IsRealRoot (cartan B) (Γ a)) (hc : Cont d B φ a b Γ Γ') :
    bil (symz d B) (Γ' b) (Γ' b) = bil (symz d B) (Γ b) (Γ b) := by
  rw [hc.eq_b, show cpS d B (Γ a) (Γ b) • Γ a - Γ b =
    cpS d B (Γ a) (Γ b) • Γ a + (-1 : ℤ) • Γ b by rw [neg_one_smul, sub_eq_add_neg], bil_lin,
    realRoot_bil_self h ha, bil_symz_comm h (Γ b) (Γ a), ← cpS_mul h ha]
  ring

/-- A continuation keeps both coroot pairings. -/
lemma cont_cp (hab : a ≠ b) (ha : IsRealRoot (cartan B) (Γ a)) (hc : Cont d B φ a b Γ Γ') :
    cpS d B (Γ' a) (Γ' b) = cpS d B (Γ a) (Γ b) ∧ cpS d B (Γ' b) (Γ' a) = cpS d B (Γ b) (Γ a) := by
  constructor
  · unfold cpS rootLen; rw [cont_bil h hab ha hc, hc.ne hab]
  · unfold cpS rootLen
    rw [cont_bil_self h ha hc, bil_symz_comm h (Γ' b), cont_bil h hab ha hc, bil_symz_comm h (Γ a)]

/-- **Alternation**: after a continuation on `b`, the move on `b` is not lowering. -/
lemma cont_not_low (hab : a ≠ b) (ha : IsRealRoot (cartan B) (Γ a)) (hc : Cont d B φ a b Γ Γ') :
    ¬ Low d B φ Γ' a b := by
  unfold Low
  rw [(cont_cp h hab ha hc).1, hc.ne hab, hc.eq_b, ev_sub_smul2]
  have := hc.2.2; rw [ev_sub_smul2] at this
  rw [show (cpS d B (Γ a) (Γ b) : ℝ) * ev φ (Γ a) - ev φ (Γ b) - cpS d B (Γ a) (Γ b) * ev φ (Γ a) =
    -ev φ (Γ b) by ring, abs_neg]
  have h0 := hc.2.1; rw [ev_sub_smul2] at h0
  rw [abs_of_pos (by linarith)]; linarith

/-- **Wild pairs**: a continuation followed by a lowering move shrinks the height product by `2/3`. -/
lemma wild_decay (hab : a ≠ b) (ha : IsRealRoot (cartan B) (Γ a)) (hc : Cont d B φ a b Γ Γ')
    (hw : 5 ≤ cpS d B (Γ a) (Γ b) * cpS d B (Γ b) (Γ a)) (hpa : 0 < ev φ (Γ a))
    (hl : Low d B φ Γ' b a) :
    ev φ (Γ' a) * ev φ (Γ' b) < 2 / 3 * (ev φ (Γ a) * ev φ (Γ b)) := by
  rw [low_iff, (cont_cp h hab ha hc).2, hc.ne hab] at hl
  rw [hc.ne hab]
  have hb' := hc.2.1; have hlt := hc.2.2
  rw [← hc.eq_b] at hb' hlt
  have he : ev φ (Γ' b) = cpS d B (Γ a) (Γ b) * ev φ (Γ a) - ev φ (Γ b) := by rw [hc.eq_b, ev_sub_smul2]
  have hw' : (5 : ℝ) ≤ (cpS d B (Γ a) (Γ b) : ℝ) * cpS d B (Γ b) (Γ a) := by exact_mod_cast hw
  set c := (cpS d B (Γ a) (Γ b) : ℝ)
  set c' := (cpS d B (Γ b) (Γ a) : ℝ)
  have hc0 : 0 < c := by
    by_contra hc0; push Not at hc0
    have : c * ev φ (Γ a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hpa.le
    linarith
  -- `c' h(Γ'b) < 2 h(Γ a)`, so `5 h(Γ' b) ≤ c c' h(Γ' b) < 2 c h(Γ a) = 2 h(Γ b) + 2 h(Γ' b)`
  have h1 : c * (c' * ev φ (Γ' b)) < c * (2 * ev φ (Γ a)) := mul_lt_mul_of_pos_left hl.2 hc0
  have h2 : 5 * ev φ (Γ' b) ≤ c * c' * ev φ (Γ' b) := mul_le_mul_of_nonneg_right hw' hb'.le
  have h3 : 3 * ev φ (Γ' b) < 2 * ev φ (Γ b) := by nlinarith
  nlinarith

/-- **Finite pairs**: three alternating continuations are impossible when `c(x,y)c(y,x) ≤ 3`. -/
lemma finite_three (hab : a ≠ b) (ha : IsRealRoot (cartan B) (Γ a)) {Γ1 Γ2 Γ3 : Fin n → Vec n}
    (hc1 : Cont d B φ a b Γ Γ1) (hc2 : Cont d B φ b a Γ1 Γ2) (hc3 : Cont d B φ a b Γ2 Γ3)
    (hb1 : IsRealRoot (cartan B) (Γ1 b))
    (hf : cpS d B (Γ a) (Γ b) * cpS d B (Γ b) (Γ a) ≤ 3) : False := by
  have hcp1 := cont_cp h hab ha hc1
  have ha1 : IsRealRoot (cartan B) (Γ1 a) := by rw [hc1.ne hab]; exact ha
  have hcp2 := cont_cp h (Ne.symm hab) hb1 hc2
  have e1a := hc1.ne hab
  have e2b := hc2.ne (Ne.symm hab)
  have hB1 := hc1.2.2; have hB1p := hc1.2.1
  rw [← hc1.eq_b] at hB1 hB1p
  have hA2 := hc2.2.1
  rw [ev_sub_smul2, hcp1.2, e1a] at hA2
  have hB3 := hc3.2.1
  rw [ev_sub_smul2, hcp2.2, hcp1.1, hc2.eq_b, e2b, ev_sub_smul2, hcp1.2, e1a] at hB3
  have hB1e : ev φ (Γ1 b) = cpS d B (Γ a) (Γ b) * ev φ (Γ a) - ev φ (Γ b) := by
    rw [hc1.eq_b, ev_sub_smul2]
  have hf' : (cpS d B (Γ a) (Γ b) : ℝ) * cpS d B (Γ b) (Γ a) ≤ 3 := by exact_mod_cast hf
  set c := (cpS d B (Γ a) (Γ b) : ℝ)
  set c' := (cpS d B (Γ b) (Γ a) : ℝ)
  -- `h(Γ3 b) = (cc' - 2) h(Γ1 b) - h(Γ b) ≤ h(Γ1 b) - h(Γ b) < 0`
  have key : c * (c' * ev φ (Γ1 b) - ev φ (Γ a)) - ev φ (Γ1 b) =
      (c * c' - 2) * ev φ (Γ1 b) - ev φ (Γ b) := by rw [hB1e]; ring
  rw [key] at hB3
  nlinarith

end Moves

/-! ### The height product of an obtuse end is minimal -/

section EndProd

variable (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {i j : Fin n} (hij : i ≠ j)
include h hgen hij

/-- **Forward coordinates**: along a rank-2 descent, the pair stays made of real roots of the Gram GCM of an
obtuse pair `(b₁, b₂)` (written in its basis). -/
lemma r2_track_fwd {b1 b2 : Vec n} (hb1 : IsRealRoot (cartan B) b1) (hb2 : IsRealRoot (cartan B) b2)
    (hob : bil (symz d B) b1 b2 ≤ 0) {Γ Γ'' : Fin n → Vec n} (hR : R2 d B φ i j Γ Γ'')
    (hinv : DInvS d B φ Γ) {zi zj : Fin 2 → ℤ} (hzi : IsRR (C2 d B b1 b2) zi) (hzj : IsRR (C2 d B b1 b2) zj)
    (hi : Γ i = iota b1 b2 zi) (hj : Γ j = iota b1 b2 zj) :
    ∃ zi' zj', IsRR (C2 d B b1 b2) zi' ∧ IsRR (C2 d B b1 b2) zj' ∧
      Γ'' i = iota b1 b2 zi' ∧ Γ'' j = iota b1 b2 zj' := by
  induction hR with
  | refl => exact ⟨zi, zj, hzi, hzj, hi, hj⟩
  | @tail Γ1 Γ2 hR1 hs ih =>
    obtain ⟨wi, wj, hwi, hwj, hi1, hj1⟩ := ih
    have hinv1 := (R2.props h hgen hij hR1 hinv).1
    rcases hs with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · obtain ⟨ε, hε, hn⟩ := normPos_eq φ (reflMatS d B (Γ1 j) *ᵥ Γ1 i)
      obtain ⟨z, hz, hze⟩ := coord_step h hb1 hb2 hob hwi hwj hi1 hj1 (hinv1.pos j).1 hε
      refine ⟨z, wj, hz, hwj, ?_, ?_⟩
      · rw [Function.update_self, hn, hze]
      · rw [Function.update_of_ne (Ne.symm hij), hj1]
    · obtain ⟨ε, hε, hn⟩ := normPos_eq φ (reflMatS d B (Γ1 i) *ᵥ Γ1 j)
      obtain ⟨z, hz, hze⟩ := coord_step h hb1 hb2 hob hwj hwi hj1 hi1 (hinv1.pos i).1 hε
      refine ⟨wi, z, hwi, hz, ?_, ?_⟩
      · rw [Function.update_of_ne hij, hi1]
      · rw [Function.update_self, hn, hze]

/-- **Every state reached by a rank-2 descent has height product at least that of an obtuse end.** -/
theorem r2_prod_le {Γ Γ' Γ'' : Fin n → Vec n} (hinv : DInvS d B φ Γ) (hR' : R2 d B φ i j Γ Γ')
    (hob : bil (symz d B) (Γ' i) (Γ' j) ≤ 0) (hR'' : R2 d B φ i j Γ Γ'') :
    ev φ (Γ' i) * ev φ (Γ' j) ≤ ev φ (Γ'' i) * ev φ (Γ'' j) := by
  have hfin := (R2.props h hgen hij hR' hinv).1
  have hb1 := hfin.pos i
  have hb2 := hfin.pos j
  obtain ⟨zi, zj, hzi, hzj, hx, hy⟩ := r2_track h hgen hij hR' hinv hob
  obtain ⟨ai, aj, hai, haj, hx'', hy''⟩ := r2_track_fwd h hgen hij hb1.1 hb2.1 hob hR'' hinv hzi hzj hx hy
  have hinv'' := (R2.props h hgen hij hR'' hinv).1
  obtain ⟨a0n, a1n⟩ := coord_nonneg h hob hb1 hb2 hai (hx'' ▸ (hinv''.pos i).2)
  obtain ⟨b0n, b1n⟩ := coord_nonneg h hob hb1 hb2 haj (hy'' ▸ (hinv''.pos j).2)
  have hli := li_of_unimod hinv''.unimod hij
  have hx0 : Γ'' i ≠ 0 := Skew.realRoot_ne_zero h (hinv''.pos i).1
  set a0 := ai 0; set a1 := ai 1; set b0 := aj 0; set b1 := aj 1
  have hxv : Γ'' i = a0 • Γ' i + a1 • Γ' j := hx''
  have hyv : Γ'' j = b0 • Γ' i + b1 • Γ' j := hy''
  -- the cross term is at least `1`
  have hcross : 1 ≤ a0 * b1 + a1 * b0 := by
    by_contra hc
    have e1 : a0 * b1 = 0 := by nlinarith [mul_nonneg a0n b1n, mul_nonneg a1n b0n]
    have e2 : a1 * b0 = 0 := by nlinarith [mul_nonneg a0n b1n, mul_nonneg a1n b0n]
    have c1 : b1 • Γ'' i + (-a1) • Γ'' j = 0 := by
      rw [hxv, hyv]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (Γ' i k) * e1 - (Γ' i k) * e2
    have c2 : b0 • Γ'' i + (-a0) • Γ'' j = 0 := by
      rw [hxv, hyv]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (Γ' j k) * e2 - (Γ' j k) * e1
    have z1 := hli _ _ c1
    have z2 := hli _ _ c2
    exact hx0 (by rw [hxv, show a0 = 0 by omega, show a1 = 0 by omega]; simp)
  have H1 := hb1.2; have H2 := hb2.2
  rw [hxv, hyv]
  simp only [ev_add, ev_smul]
  have ha0 : (0 : ℝ) ≤ a0 := by exact_mod_cast a0n
  have ha1 : (0 : ℝ) ≤ a1 := by exact_mod_cast a1n
  have hb0' : (0 : ℝ) ≤ b0 := by exact_mod_cast b0n
  have hb1' : (0 : ℝ) ≤ b1 := by exact_mod_cast b1n
  have hc' : (1 : ℝ) ≤ a0 * b1 + a1 * b0 := by exact_mod_cast hcross
  nlinarith [mul_nonneg (mul_nonneg ha0 hb0') (mul_nonneg H1.le H1.le),
    mul_nonneg (mul_nonneg ha1 hb1') (mul_nonneg H2.le H2.le), mul_pos H1 H2]

/-- **The thick macro is decided by any obtuse end.** -/
theorem thick_iff_end {Γ Γ' : Fin n → Vec n} (hinv : DInvS d B φ Γ) (hpos : 0 < bil (symz d B) (Γ i) (Γ j))
    (hR : R2 d B φ i j Γ Γ') (hob : bil (symz d B) (Γ' i) (Γ' j) ≤ 0) :
    (∃ Γ'' : StS d B φ, ThickMove d B φ i j Γ Γ''.1) ↔
      ev φ (Γ' i) * ev φ (Γ' j) ≤ ev φ (Γ i) * ev φ (Γ j) / 2 := by
  constructor
  · rintro ⟨Γ'', -, -, hR'', hob'', hth⟩
    exact (r2_prod_le h hgen hij hinv hR hob hR'').trans hth
  · intro hth
    exact ⟨⟨Γ', (R2.props h hgen hij hR hinv).1⟩, hij, hpos, hR, hob, hth⟩

end EndProd

end QuiverMutation.SkewUG.AccS
