import QuiverMutation.NormRoute.PairN3

/-!
# Padding inside the two-row frame family

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3 (padding paragraph) and §2 (geometry).

* `rW = T⁻⁴G⁻¹T⁴G = θ(T⁴G)·T⁴G` lies in the norm subgroup `N` (`rW_mem`) and has `T`-exponent `0`.
* Its matrix `Mr = [[2305, -4096], [-35584, 63233]]` satisfies `Mr² = 65538 Mr − 1`; the `(1,1)` entries
  of its powers increase strictly, so `k ↦ Mr^k W` is injective for `det W = 1` (`mrPow_mul_inj`).
* `quiverOfSC3E E (YofP3 v W)` determines `W` (`frameW_inj`): read the two data rows at the normals
  `0` and `2`.
* every frame matrix of a word is connected and all-even (`frameWord_conn`, `frameWord_even`).
-/

namespace CEFam

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ
  Tang QuiverMutation Matrix WordProblem NormRoute NormRoute.PairN3

/-! ### The padding word -/

/-- `T⁻⁴G⁻¹T⁴G`. -/
def rW : W2 := [(0, false), (0, false), (0, false), (0, false), (1, false),
  (0, true), (0, true), (0, true), (0, true), (1, true)]

theorem rW_eq : FreeGroup.mk rW = thetaA (FreeGroup.mk t4gW) * FreeGroup.mk t4gW := by
  decide

theorem expQ_rW : expQ (0 : Fin 2) (FreeGroup.mk rW) = 1 := by
  decide

/-- The padding matrix. -/
def Mr : Matrix (Fin 2) (Fin 2) ℤ := !![2305, -4096; -35584, 63233]

theorem wmat_rW : repF2.wmat rW = Mr := by
  decide

theorem Mr_sq : Mr * Mr = 65538 • Mr - 1 := by
  decide

theorem Mr_pow_add_two (k : ℕ) : Mr ^ (k + 2) = 65538 • Mr ^ (k + 1) - Mr ^ k := by
  rw [pow_add, pow_two, Mr_sq, mul_sub, mul_one, mul_smul_comm, ← pow_succ]

/-- The `(1,1)` entries of the powers of `Mr` are positive and strictly increasing. -/
theorem Mr_pow_11 (k : ℕ) : 1 ≤ (Mr ^ k) 1 1 ∧ (Mr ^ k) 1 1 < (Mr ^ (k + 1)) 1 1 := by
  induction k with
  | zero => simp [Mr]
  | succ k ih =>
    refine ⟨by linarith [ih.1, ih.2], ?_⟩
    rw [Mr_pow_add_two]
    rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]
    push_cast
    nlinarith [ih.1, ih.2]

theorem Mr_pow_strictMono : StrictMono fun k : ℕ => (Mr ^ k) 1 1 :=
  strictMono_nat_of_lt_succ fun k => (Mr_pow_11 k).2

/-- **Injectivity of the padding**: `k ↦ Mr^k W` is injective for `det W = 1`. -/
theorem mrPow_mul_inj {W : Matrix (Fin 2) (Fin 2) ℤ} (hW : W.det = 1) {k k' : ℕ}
    (h : Mr ^ k * W = Mr ^ k' * W) : k = k' := by
  have h2 : Mr ^ k = Mr ^ k' := by
    have := congrArg (· * W.adjugate) h
    simpa only [Matrix.mul_assoc, Matrix.mul_adjugate, hW, one_smul, Matrix.mul_one] using this
  exact Mr_pow_strictMono.injective (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 1 1) h2)

/-- `r^k`. -/
def rPow (k : ℕ) : W2 := (List.replicate k rW).flatten

theorem wmat_rPow_append (k : ℕ) (z : W2) : repF2.wmat (rPow k ++ z) = Mr ^ k * repF2.wmat z := by
  induction k with
  | zero => simp [rPow]
  | succ k ih =>
    rw [rPow, List.replicate_succ, List.flatten_cons, List.append_assoc, repF2.wmat_append, ← rPow, ih,
      wmat_rW, pow_succ', Matrix.mul_assoc]

theorem mk_rPow_append (k : ℕ) (z : W2) :
    FreeGroup.mk (rPow k ++ z) = FreeGroup.mk rW ^ k * FreeGroup.mk z := by
  induction k with
  | zero => simp [rPow]
  | succ k ih =>
    rw [rPow, List.replicate_succ, List.flatten_cons, List.append_assoc, ← FreeGroup.mul_mk, ← rPow, ih,
      pow_succ', mul_assoc]

/-! ### Reading the matrix `W` back from the frame -/

section Read

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

/-- The frame matrix of a `2 × 2` matrix. -/
def frameW (W : Matrix (Fin 2) (Fin 2) ℤ) : Mat (NSC3of (GN rels ξ).length) :=
  quiverOfSC3E (EN rels ξ) (YofP3 (vN rels ξ) W)

theorem frameWord_eq (a : W2) : frameWord rels ξ a = frameW rels ξ (repF2.wmat a) := rfl

lemma frameW_data (W : Matrix (Fin 2) (Fin 2) ℤ) (c : Fin 2) (t : Fin (GN rels ξ).length × Bool) (b : Bool) :
    frameW rels ξ W (eSC3g _ (Sum.inr (Sum.inr c))) (eSC3g _ (Sum.inl (t, b))) =
      2 * (p3 (GN rels ξ).length (Sum.inr c) : ℤ) * (2 * YofP3 (vN rels ξ) W c t) := by
  simp [frameW, quiverOfSC3E_apply, scale, lamG, MSC, frSC]

/-- The normal `0`. -/
def i0 : Fin (GN rels ξ).length := ⟨0, by rw [length_GN]; omega⟩
/-- The normal `2`. -/
def i2 : Fin (GN rels ξ).length := ⟨2, by rw [length_GN]; omega⟩

lemma Y00 (W : Matrix (Fin 2) (Fin 2) ℤ) : YofP3 (vN rels ξ) W 0 (i0 rels ξ, false) = W 0 0 := by
  simp [i0, YofP3, fRow, Y3, vN0, Tang.bil, lam_Xd, adj2, vec2, I4.toMat]

lemma Y20 (W : Matrix (Fin 2) (Fin 2) ℤ) :
    YofP3 (vN rels ξ) W 0 (i2 rels ξ, false) = -7 * W 0 0 + 16 * W 1 0 := by
  simp [i2, YofP3, fRow, Y3, vN2, Tang.bil, lam_Xd, adj2, vec2, I4.toMat]
  ring

lemma Y01 (W : Matrix (Fin 2) (Fin 2) ℤ) : YofP3 (vN rels ξ) W 1 (i0 rels ξ, false) = W 0 0 + W 0 1 := by
  simp [i0, YofP3, fRow, Y3, vN0, Tang.bil, mulVec_add, lam_Xd, adj2, vec2, I4.toMat]

lemma Y21 (W : Matrix (Fin 2) (Fin 2) ℤ) :
    YofP3 (vN rels ξ) W 1 (i2 rels ξ, false) = -7 * (W 0 0 + W 0 1) + 16 * (W 1 0 + W 1 1) := by
  simp [i2, YofP3, fRow, Y3, vN2, Tang.bil, mulVec_add, lam_Xd, adj2, vec2, I4.toMat]
  ring

/-- **The frame determines `W`.** -/
theorem frameW_inj {W W' : Matrix (Fin 2) (Fin 2) ℤ} (h : frameW rels ξ W = frameW rels ξ W') : W = W' := by
  have hY : ∀ c t, YofP3 (vN rels ξ) W c t = YofP3 (vN rels ξ) W' c t := by
    intro c t
    have h1 := congrFun (congrFun h (eSC3g _ (Sum.inr (Sum.inr c)))) (eSC3g _ (Sum.inl (t, false)))
    rw [frameW_data, frameW_data] at h1
    have hp : (0 : ℤ) < p3 (GN rels ξ).length (Sum.inr c) := by exact_mod_cast p3_pos _
    have h2 : (2 * (p3 (GN rels ξ).length (Sum.inr c) : ℤ)) * 2 ≠ 0 := by positivity
    have h3 := mul_left_cancel₀ h2 (by linarith : (2 * (p3 (GN rels ξ).length (Sum.inr c) : ℤ)) * 2 *
      YofP3 (vN rels ξ) W c t = (2 * (p3 (GN rels ξ).length (Sum.inr c) : ℤ)) * 2 * YofP3 (vN rels ξ) W' c t)
    exact h3
  have e00 := hY 0 (i0 rels ξ, false)
  have e20 := hY 0 (i2 rels ξ, false)
  have e01 := hY 1 (i0 rels ξ, false)
  have e21 := hY 1 (i2 rels ξ, false)
  rw [Y00, Y00] at e00
  rw [Y20, Y20] at e20
  rw [Y01, Y01] at e01
  rw [Y21, Y21] at e21
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! ### Geometry of the frame matrices: all-even and connected -/

/-- **All entries are even.** -/
theorem frameW_even (W : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin (NSC3of (GN rels ξ).length)) :
    Even (frameW rels ξ W i j) := by
  have hE := (admE_EN rels ξ).ehyp (frameHyp_vN rels ξ)
  rw [frameW, quiverOfSC3E_apply]
  generalize (eSC3g (GN rels ξ).length).symm i = x
  generalize (eSC3g (GN rels ξ).length).symm j = y
  rcases x with a | (e | c) <;> rcases y with b | (e' | c')
  · simp only [scale, lamG_inl, MSC_mm, B0, one_mul]
    exact (hE.even _ _).mul_left _
  · exact e'.elim
  · simp only [scale, lamG_inl, lamG_inr, MSC_mf, frSC_inr, one_mul]
    exact ⟨-(2 * (p3 (GN rels ξ).length (Sum.inr c') : ℤ) * YofP3 (vN rels ξ) W c' a.1), by ring⟩
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · simp only [scale, lamG_inl, lamG_inr, MSC_fm, frSC_inr, mul_one]
    exact ⟨2 * (p3 (GN rels ξ).length (Sum.inr c) : ℤ) * YofP3 (vN rels ξ) W c b.1, by ring⟩
  · exact e'.elim
  · simp [scale, MSC_ff, F3]

/-- The data rows of a word frame are `≡ 1 (mod 4)` before the sign. -/
lemma bil_mod4 (w : W2) (c : Fin 2) (i : Fin (GN rels ξ).length) :
    ((bil (Lam (repF2.wmat w) 1 *ᵥ Y3 c) (vN rels ξ i) : ℤ) : ZMod 4) = 1 := by
  have hL := repF2.lamJ_mod4 w
  have hv : ∀ q, ((vN rels ξ i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4) :=
    repF2.vJ_mod4 (GN rels ξ) i
  have hx : ∀ q, (((Lam (repF2.wmat w) 1 *ᵥ Y3 c) q : ℤ) : ZMod 4) = ((Y3 c q : ℤ) : ZMod 4) := by
    intro q
    have h1 : (((Lam (repF2.wmat w) 1 *ᵥ Y3 c) q : ℤ) : ZMod 4) =
        (red4 (Lam (repF2.wmat w) 1) *ᵥ fun p => ((Y3 c p : ℤ) : ZMod 4)) q := by
      simp [mulVec, dotProduct, red4_apply]
    rw [h1, hL, one_mulVec]
  have h1 := bil_Y3_one c
  have h2 : ((bil (Y3 c) (vec2 1) : ℤ) : ZMod 4) = 1 := by rw [h1]; simp
  rw [← h2]
  simp only [Tang.bil]
  push_cast
  rw [hx, hx, hx, hx, hv, hv, hv, hv]

lemma data_ne_zero (w : W2) (c : Fin 2) (t : Fin (GN rels ξ).length × Bool) :
    YofP3 (vN rels ξ) (repF2.wmat w) c t ≠ 0 := by
  intro h
  have h1 := bil_mod4 rels ξ w c t.1
  simp only [YofP3, fRow] at h
  have hs : sgn t.2 ≠ 0 := by cases t.2 <;> simp [sgn]
  have h0 : bil (Lam (repF2.wmat w) 1 *ᵥ Y3 c) (vN rels ξ t.1) = 0 := by
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hs
    · exact h'
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- **Every word frame is connected**: each vertex is joined to the data vertex `0`. -/
theorem frameWord_conn (w : W2) (i j : Fin (NSC3of (GN rels ξ).length)) :
    Relation.ReflTransGen (fun a b => frameWord rels ξ w a b ≠ 0) i j := by
  set e := eSC3g (GN rels ξ).length
  set B := frameWord rels ξ w
  have hB : ∀ x y, B (e x) (e y) =
      scale (lamG (p3 (GN rels ξ).length)) (MSC (EN rels ξ) (noMark _) (YofP3 (vN rels ξ) (repF2.wmat w)) F3)
        x y := by
    intro x y
    simp [B, frameWord, quiverOfSC3E_apply, e]
  have hp : ∀ c : Fin 2, (0 : ℤ) < p3 (GN rels ξ).length (Sum.inr c) := fun c => by
    exact_mod_cast p3_pos _
  -- the hub and its neighbours
  have hc : ∀ (c : Fin 2) (a : Kp (Fin (GN rels ξ).length × Bool)),
      B (e (Sum.inr (Sum.inr c))) (e (Sum.inl a)) ≠ 0 ∧ B (e (Sum.inl a)) (e (Sum.inr (Sum.inr c))) ≠ 0 := by
    intro c a
    rw [hB, hB]
    simp only [scale, lamG_inl, lamG_inr, MSC_fm, MSC_mf, frSC_inr, one_mul, mul_one]
    have hd := data_ne_zero rels ξ w c a.1
    have hp' : p3 (GN rels ξ).length (Sum.inr c) ≠ 0 := (p3_pos _).ne'
    constructor <;> simp [hd, hp']
  let hub := e (Sum.inr (Sum.inr 0))
  let a0 : Kp (Fin (GN rels ξ).length × Bool) := ((i0 rels ξ, false), false)
  have toHub : ∀ x, Relation.ReflTransGen (fun a b => B a b ≠ 0) x hub ∧
      Relation.ReflTransGen (fun a b => B a b ≠ 0) hub x := by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with a | (f | c)
    · exact ⟨Relation.ReflTransGen.single (hc 0 a).2, Relation.ReflTransGen.single (hc 0 a).1⟩
    · exact f.elim
    · fin_cases c
      · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · refine ⟨Relation.ReflTransGen.head (hc 1 a0).1 (Relation.ReflTransGen.single (hc 0 a0).2),
          Relation.ReflTransGen.head (hc 0 a0).1 (Relation.ReflTransGen.single (hc 1 a0).2)⟩
  exact (toHub i).1.trans (toHub j).2

end Read

end CEFam
