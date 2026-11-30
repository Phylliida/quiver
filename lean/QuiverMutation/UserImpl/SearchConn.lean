import QuiverMutation.UserImpl.SearchCong

/-!
# Candidates are connected and wild (SEARCH-RULE-BLUEPRINT C3)

For a candidate `(N, S)` of an input in the program's domain (`EigenOK`, `EigenCheck`, `ψ = beaconOfR U s v₊ v₋`):
* `cand_eigline_p`, `cand_eigline_m`: the left `λ₊`- and `λ₋`-eigenspaces of `c_B` are the lines of
  `ℓ₊ = v₊ S⁻¹` and `ℓ₋ = v₋' S⁻¹` (transport of the eigenspace check along `S c_U = c_B S`);
* `cand_wild`: `quivN N` is wild (`λ₊` is a root of its Coxeter polynomial, `|λ₊| > 1`);
* `cand_connected`: `quivN N` is connected. If not, `c_B` and `B⁻¹` are block diagonal for a component `P`; the masks
  of `ℓ±` are eigenvectors, so each of `ℓ±` lives on `P` or off `P`. Both on one side contradicts `d = sℓ₊ + s⁻¹ℓ₋ > 0`;
  on opposite sides, `J = ψ U⁻¹ ψᵀ = d B⁻¹ dᵀ` vanishes (isotropy of `v±`, block-diagonal `B⁻¹`), while
  `d B⁻¹ dᵀ ≥ Σ d² > 0`;
* `cand_rho`: the spectral radius of `quivN N` is `λ₊`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

lemma toReal_inv_of_unit {S : Mat n} (hS : IsUnit S.det) : toReal S⁻¹ = (toReal S)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← toReal_mul, mul_nonsing_inv S hS, toReal_one])).symm

lemma toReal_mul_inv {S : Mat n} (hS : IsUnit S.det) : toReal S * toReal S⁻¹ = 1 := by
  rw [← toReal_mul, mul_nonsing_inv S hS, toReal_one]

lemma toReal_inv_mul {S : Mat n} (hS : IsUnit S.det) : toReal S⁻¹ * toReal S = 1 := by
  rw [← toReal_mul, nonsing_inv_mul S hS, toReal_one]

lemma vmS_eig {U : Mat n} {lm : ℝ} {vm : Fin n → ℝ} (vp : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (h : vm ᵥ* M = lm • vm) : vmS U vp vm ᵥ* M = lm • vmS U vp vm := by
  rcases vmS_cases U vp vm with e | e <;> rw [e]
  · exact h
  · rw [neg_vecMul, h, smul_neg]

section Cand

variable {U : Mat n} {ψ : Fin n → ℝ} {N S : Mat n}

lemma cand_conjR (hU : IsUnitri U) (h : IsCand U ψ N S) :
    toReal (coxeter (quivN N)) = toReal S * coxR U * toReal S⁻¹ := by
  rw [cand_conj' hU h, toReal_mul, toReal_mul]; rfl

/-- Left eigenvectors of `c_U` give left eigenvectors of `c_B`. -/
lemma cand_left_eig (hU : IsUnitri U) (h : IsCand U ψ N S) {v : Fin n → ℝ} {l : ℝ}
    (hv : v ᵥ* coxR U = l • v) :
    (v ᵥ* toReal S⁻¹) ᵥ* toReal (coxeter (quivN N)) = l • (v ᵥ* toReal S⁻¹) := by
  rw [cand_conjR hU h, vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, toReal_inv_mul h.2.2.1,
    Matrix.one_mul, ← vecMul_vecMul, hv, smul_vecMul]

/-- Left eigenvectors of `c_B` give left eigenvectors of `c_U`. -/
lemma cand_left_eig_back (hU : IsUnitri U) (h : IsCand U ψ N S) {w : Fin n → ℝ} {l : ℝ}
    (hw : w ᵥ* toReal (coxeter (quivN N)) = l • w) : (w ᵥ* toReal S) ᵥ* coxR U = l • (w ᵥ* toReal S) := by
  have e : toReal S * coxR U = toReal (coxeter (quivN N)) * toReal S := by
    rw [cand_conjR hU h, Matrix.mul_assoc, Matrix.mul_assoc, toReal_inv_mul h.2.2.1, Matrix.mul_one]
  rw [vecMul_vecMul, e, ← vecMul_vecMul, hw, smul_vecMul]

lemma cand_line {w v : Fin n → ℝ} {a : ℝ} (h : IsCand U ψ N S) (hw : w ᵥ* toReal S = a • v) :
    w = a • (v ᵥ* toReal S⁻¹) := by
  rw [← smul_vecMul, ← hw, vecMul_vecMul, toReal_mul_inv h.2.2.1, vecMul_one]

/-- **The `λ₊`-eigenline of `c_B`.** -/
theorem cand_eigline_p (hU : IsUnitri U) (h : IsCand U ψ N S) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (hchk : EigenLines U lp lm vp vm) {w : Fin n → ℝ} (hw : w ᵥ* toReal (coxeter (quivN N)) = lp • w) :
    ∃ a : ℝ, w = a • (vp ᵥ* toReal S⁻¹) := by
  obtain ⟨a, ha⟩ := hchk.1 _ (cand_left_eig_back hU h hw)
  exact ⟨a, cand_line h ha⟩

/-- **The `λ₋`-eigenline of `c_B`.** -/
theorem cand_eigline_m (hU : IsUnitri U) (h : IsCand U ψ N S) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (hchk : EigenLines U lp lm vp vm) {w : Fin n → ℝ} (hw : w ᵥ* toReal (coxeter (quivN N)) = lm • w) :
    ∃ a : ℝ, w = a • (vmS U vp vm ᵥ* toReal S⁻¹) := by
  obtain ⟨a, ha⟩ := hchk.2 _ (cand_left_eig_back hU h hw)
  rcases vmS_cases U vp vm with e | e
  · exact ⟨a, by rw [e]; exact cand_line h ha⟩
  · refine ⟨-a, ?_⟩
    rw [e, cand_line h ha, neg_vecMul, smul_neg, neg_smul, neg_neg]

lemma eigOK_vp {lp lm : ℝ} {vp vm : Fin n → ℝ} (hU : IsUnitri U) (he : EigenOK U lp lm vp vm) :
    vp ᵥ* coxR U = lp • vp := by
  have := he.2.1; rw [coxQ_real hU] at this; exact this

lemma eigOK_vm {lp lm : ℝ} {vp vm : Fin n → ℝ} (hU : IsUnitri U) (he : EigenOK U lp lm vp vm) :
    vm ᵥ* coxR U = lm • vm := by
  have := he.2.2.2.1; rw [coxQ_real hU] at this; exact this

/-- **Candidates are wild.** -/
theorem cand_wild (hU : IsUnitri U) (h : IsCand U ψ N S) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) : IsWild (quivN N) :=
  ⟨lp, isRoot_of_left_eig (cand_charpoly hU h).symm he.1 (eigOK_vp hU he),
    by rw [Complex.norm_real, Real.norm_eq_abs]; exact (eig_bounds hU he).1⟩

/-- **The spectral radius of a candidate is `λ₊`.** -/
theorem cand_rho (hU : IsUnitri U) (h : IsCand U ψ N S) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) (sd : SpectralData (quivN N)) : sd.ρ = lp := by
  have hcp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter (quivN N)).charpoly := (cand_charpoly hU h).symm
  have hroot : aeval (sd.ρ : ℂ) (coxQ U).charpoly = 0 :=
    (aeval_charpoly_coxQ hU hcp _).2 (isRoot_complex_of_real sd.isRoot)
  have hlp := isRoot_of_left_eig (cand_charpoly hU h).symm he.1 (eigOK_vp hU he)
  have hmax := sd.maximal _ hlp
  rw [Complex.norm_real, Real.norm_eq_abs] at hmax
  have hρ := sd.one_lt
  by_contra hne
  have hdom := he.2.2.2.2.2.1 (sd.ρ : ℂ) hroot (by exact_mod_cast hne)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hdom
  linarith

/-! ### Connectedness -/

/-- `M` has no entries between `P` and its complement. -/
def BlockZ (P : Set (Fin n)) (M : Mat n) : Prop := ∀ a b, a ∈ P → b ∉ P → M a b = 0 ∧ M b a = 0

lemma blockZ_mul {P : Set (Fin n)} {M M' : Mat n} (h : BlockZ P M) (h' : BlockZ P M') : BlockZ P (M * M') := by
  intro a b ha hb
  constructor
  · rw [mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ P
    · rw [(h' c b hc hb).1, mul_zero]
    · rw [(h a c ha hc).1, zero_mul]
  · rw [mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ P
    · rw [(h c b hc hb).2, zero_mul]
    · rw [(h' a c ha hc).2, mul_zero]

lemma blockZ_one (P : Set (Fin n)) : BlockZ P (1 : Mat n) := fun a b ha hb => by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  exact ⟨Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)⟩

lemma blockZ_pow {P : Set (Fin n)} {M : Mat n} (h : BlockZ P M) (k : ℕ) : BlockZ P (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact blockZ_one P
  | succ k ih => rw [pow_succ]; exact blockZ_mul ih h

lemma blockZ_sum {P : Set (Fin n)} (s : Finset ℕ) {M : ℕ → Mat n} (h : ∀ k, BlockZ P (M k)) :
    BlockZ P (∑ k ∈ s, M k) := fun a b ha hb => by
  simp only [Matrix.sum_apply]
  exact ⟨Finset.sum_eq_zero fun k _ => (h k a b ha hb).1, Finset.sum_eq_zero fun k _ => (h k a b ha hb).2⟩

lemma blockZ_transpose {P : Set (Fin n)} {M : Mat n} (h : BlockZ P M) : BlockZ P Mᵀ := fun a b ha hb =>
  ⟨(h a b ha hb).2, (h a b ha hb).1⟩

lemma blockZ_sub {P : Set (Fin n)} {M M' : Mat n} (h : BlockZ P M) (h' : BlockZ P M') : BlockZ P (M - M') :=
  fun a b ha hb => by simp [(h a b ha hb).1, (h' a b ha hb).1, (h a b ha hb).2, (h' a b ha hb).2]

lemma blockZ_neg {P : Set (Fin n)} {M : Mat n} (h : BlockZ P M) : BlockZ P (-M) :=
  fun a b ha hb => by simp [(h a b ha hb).1, (h a b ha hb).2]

open Classical in
/-- The restriction of a covector to `P`. -/
noncomputable def maskP (P : Set (Fin n)) (ℓ : Fin n → ℝ) : Fin n → ℝ := fun k => if k ∈ P then ℓ k else 0

lemma mask_eig {P : Set (Fin n)} {M : Mat n} (hM : BlockZ P M) {ℓ : Fin n → ℝ} {l : ℝ}
    (h : ℓ ᵥ* toReal M = l • ℓ) : maskP P ℓ ᵥ* toReal M = l • maskP P ℓ := by
  classical
  funext b
  have hb := congrFun h b
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hb ⊢
  by_cases hbP : b ∈ P
  · simp only [maskP, if_pos hbP]
    rw [← hb]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases haP : a ∈ P
    · rw [if_pos haP]
    · rw [if_neg haP, zero_mul, toReal, Matrix.map_apply, (hM b a hbP haP).2]; simp
  · simp only [maskP, if_neg hbP, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases haP : a ∈ P
    · rw [if_pos haP, toReal, Matrix.map_apply, (hM a b haP hbP).1]; simp
    · rw [if_neg haP, zero_mul]

/-- A covector whose mask is a multiple of itself lives on `P` or off `P`. -/
lemma mask_dichotomy {P : Set (Fin n)} {ℓ : Fin n → ℝ} {a : ℝ} (h : maskP P ℓ = a • ℓ) :
    (∀ k, k ∉ P → ℓ k = 0) ∨ ∀ k, k ∈ P → ℓ k = 0 := by
  classical
  by_cases ha : a = 0
  · right; intro k hk
    have := congrFun h k
    simp only [maskP, if_pos hk, Pi.smul_apply, smul_eq_mul, ha, zero_mul] at this
    exact this
  · left; intro k hk
    have := congrFun h k
    simp only [maskP, if_neg hk, Pi.smul_apply, smul_eq_mul] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact absurd h1 ha
    · exact h1

/-- The bilinear form `J(x, y) = x U⁻¹ y`. -/
noncomputable def jForm (U : Mat n) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ ((toReal U)⁻¹ *ᵥ y)

lemma cand_X (h : IsCand U ψ N S) : (toReal (1 - N))⁻¹ = toReal (companionInv (quivN N)) := by
  refine (Matrix.inv_eq_left_inv ?_)
  rw [← toReal_mul, ← companion_quivN h, companionInv_mul, toReal_one]

/-- **Transport of `J`.** -/
lemma jForm_transport (h : IsCand U ψ N S) (x y : Fin n → ℝ) :
    jForm U x y = (x ᵥ* toReal S⁻¹) ⬝ᵥ (toReal (companionInv (quivN N)) *ᵥ (y ᵥ* toReal S⁻¹)) := by
  have hU' : toReal U = (toReal S)ᵀ * toReal (1 - N) * toReal S := by
    rw [← h.2.2.2.1, toReal_mul, toReal_mul, toReal_transpose']
  unfold jForm
  rw [hU', Matrix.mul_inv_rev, Matrix.mul_inv_rev, cand_X h, ← transpose_nonsing_inv,
    ← toReal_inv_of_unit h.2.2.1, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]

lemma jForm_self_eq_bform (U : Mat n) (x : Fin n → ℝ) : jForm U x x = bform U x x := by
  show x ⬝ᵥ ((toReal U)⁻¹ *ᵥ x) = x ⬝ᵥ (((toReal U)ᵀ)⁻¹ *ᵥ x)
  rw [← transpose_nonsing_inv, mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

lemma jForm_iso (hU : IsUnitri U) {v : Fin n → ℝ} {l : ℝ} (hv : v ᵥ* coxR U = l • v) (hl : l ^ 2 ≠ 1) :
    jForm U v v = 0 := by
  rw [jForm_self_eq_bform]; exact bform_isotropic hU hv hl

/-- **Candidates are connected.** -/
theorem cand_connected (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ} (he : EigenOK U lp lm vp vm)
    (hchk : EigenLines U lp lm vp vm) {s : ℝ} (hs : 0 < s) (hψ : ψ = beaconOfR U s vp vm)
    (h : IsCand U ψ N S) : IsConnected (quivN N) := by
  classical
  by_contra hc
  simp only [IsConnected, not_forall] at hc
  obtain ⟨i, j, hij⟩ := hc
  set P : Set (Fin n) := {k | Relation.ReflTransGen (Adj (quivN N)) i k}
  have hiP : i ∈ P := Relation.ReflTransGen.refl
  have hjP : j ∉ P := hij
  -- block structure
  have hQ : ∀ a b, a ∈ P → b ∉ P → quivN N a b = 0 := fun a b ha hb => by
    by_contra hne; exact hb (Relation.ReflTransGen.tail ha hne)
  have hNb : BlockZ P N := fun a b ha hb => by
    have h1 := hQ a b ha hb
    have h2 : quivN N b a = 0 := by rw [quivN_skew N a b, h1, neg_zero]
    constructor
    · rcases lt_or_ge a b with hab | hab
      · rwa [quivN_apply_lt h hab] at h1
      · exact h.2.1 a b hab
    · rcases lt_or_ge b a with hab | hab
      · rwa [quivN_apply_lt h hab] at h2
      · exact h.2.1 b a hab
  have hsu : strictUpper (quivN N) = N := by
    ext a b
    simp only [strictUpper]
    split_ifs with hab
    · exact quivN_apply_lt h hab
    · exact (h.2.1 a b (not_lt.1 hab)).symm
  set X := companionInv (quivN N)
  have hXb : BlockZ P X := by
    simp only [X, companionInv, hsu]; exact blockZ_sum _ fun k => blockZ_pow hNb k
  have hcB : coxeter (quivN N) = -(X * (1 - N)ᵀ) := by
    calc coxeter (quivN N) = X * (1 - N) * coxeter (quivN N) := by
          rw [← companion_quivN h, companionInv_mul, Matrix.one_mul]
      _ = -(X * (1 - N)ᵀ) := by rw [Matrix.mul_assoc, cand_B_mul_cox h, Matrix.mul_neg]
  have hcBb : BlockZ P (coxeter (quivN N)) := by
    rw [hcB]; exact blockZ_neg (blockZ_mul hXb (blockZ_transpose (blockZ_sub (blockZ_one P) hNb)))
  -- the eigencovectors
  set lpS := vp ᵥ* toReal S⁻¹
  set lmS := vmS U vp vm ᵥ* toReal S⁻¹
  have hep : lpS ᵥ* toReal (coxeter (quivN N)) = lp • lpS := cand_left_eig hU h (eigOK_vp hU he)
  have hem : lmS ᵥ* toReal (coxeter (quivN N)) = lm • lmS :=
    cand_left_eig hU h (vmS_eig vp (eigOK_vm hU he))
  have dp : (∀ k, k ∉ P → lpS k = 0) ∨ ∀ k, k ∈ P → lpS k = 0 := by
    obtain ⟨a, ha⟩ := cand_eigline_p hU h hchk (mask_eig hcBb hep)
    exact mask_dichotomy ha
  have dm : (∀ k, k ∉ P → lmS k = 0) ∨ ∀ k, k ∈ P → lmS k = 0 := by
    obtain ⟨a, ha⟩ := cand_eigline_m hU h hchk (mask_eig hcBb hem)
    exact mask_dichotomy ha
  -- `d = s ℓ₊ + s⁻¹ ℓ₋ > 0`
  have hd : ∀ k, 0 < s * lpS k + s⁻¹ * lmS k := by
    intro k
    have := h.2.2.2.2 k
    rw [hψ, beaconOfR_eq_pen, pen, add_vecMul, smul_vecMul, smul_vecMul] at this
    exact this
  -- `J > 0`
  set d : Fin n → ℝ := fun k => s * lpS k + s⁻¹ * lmS k
  have hdψ : ψ ᵥ* toReal S⁻¹ = d := by
    rw [hψ, beaconOfR_eq_pen, pen, add_vecMul, smul_vecMul, smul_vecMul]; rfl
  have hJpos : 0 < jForm U ψ ψ := by
    rw [jForm_transport h, hdψ]
    have hX0 : ∀ a b, (0 : ℝ) ≤ toReal X a b := fun a b => by
      simp only [toReal, Matrix.map_apply, Int.coe_castRingHom]
      exact_mod_cast companionInv_nonneg (quivN_upper h) a b
    have hX1 : ∀ a, toReal X a a = 1 := fun a => by
      simp only [toReal, Matrix.map_apply, X, companionInv_diag]; simp
    simp only [dotProduct, mulVec, Finset.mul_sum]
    have hterm : ∀ a, d a * (toReal X a a * d a) ≤ ∑ b, d a * (toReal X a b * d b) := fun a =>
      Finset.single_le_sum (f := fun b => d a * (toReal X a b * d b))
        (fun b _ => mul_nonneg (hd a).le (mul_nonneg (hX0 a b) (hd b).le)) (Finset.mem_univ a)
    calc (0 : ℝ) < d i * (toReal X i i * d i) := by rw [hX1, one_mul]; exact mul_pos (hd i) (hd i)
      _ ≤ ∑ a, d a * (toReal X a a * d a) :=
          Finset.single_le_sum (f := fun a => d a * (toReal X a a * d a))
            (fun a _ => by simp only [hX1, one_mul]; exact mul_self_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ a, ∑ b, d a * (toReal X a b * d b) := Finset.sum_le_sum fun a _ => hterm a
  -- `J` in terms of the cross pairing
  obtain ⟨hlp2, hlm2⟩ := eig_sq_ne_one hU he
  have hiso_p : jForm U vp vp = 0 := jForm_iso hU (eigOK_vp hU he) hlp2
  have hiso_m : jForm U (vmS U vp vm) (vmS U vp vm) = 0 := jForm_iso hU (vmS_eig vp (eigOK_vm hU he)) hlm2
  have hJ : jForm U ψ ψ = jForm U vp (vmS U vp vm) + jForm U (vmS U vp vm) vp := by
    have hs0 : s ≠ 0 := hs.ne'
    rw [hψ, beaconOfR_eq_pen, pen]
    unfold jForm at hiso_p hiso_m ⊢
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hiso_p, hiso_m]
    field_simp
    ring
  have hcross : ∀ x y : Fin n → ℝ, (∀ k, k ∉ P → x k = 0) → (∀ k, k ∈ P → y k = 0) →
      x ⬝ᵥ (toReal X *ᵥ y) = 0 ∧ y ⬝ᵥ (toReal X *ᵥ x) = 0 := by
    intro x y hx hy
    have hXr : ∀ a b, a ∈ P → b ∉ P → toReal X a b = 0 ∧ toReal X b a = 0 := fun a b ha hb => by
      simp only [toReal, Matrix.map_apply, (hXb a b ha hb).1, (hXb a b ha hb).2]; simp
    constructor
    · simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases ha : a ∈ P
      · by_cases hb : b ∈ P
        · rw [hy b hb]; ring
        · rw [(hXr a b ha hb).1]; ring
      · rw [hx a ha]; ring
    · simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b ∈ P
      · by_cases ha : a ∈ P
        · rw [hy a ha]; ring
        · rw [(hXr b a hb ha).2]; ring
      · rw [hx b hb]; ring
  have hJ0 : (∀ k, k ∉ P → lpS k = 0) → (∀ k, k ∈ P → lmS k = 0) → jForm U ψ ψ = 0 := by
    intro h1 h2
    obtain ⟨c1, c2⟩ := hcross lpS lmS h1 h2
    rw [hJ, jForm_transport h, jForm_transport h]
    rw [c1, c2, add_zero]
  have hJ0' : (∀ k, k ∉ P → lmS k = 0) → (∀ k, k ∈ P → lpS k = 0) → jForm U ψ ψ = 0 := by
    intro h1 h2
    obtain ⟨c1, c2⟩ := hcross lmS lpS h1 h2
    rw [hJ, jForm_transport h, jForm_transport h]
    rw [c1, c2, add_zero]
  rcases dp with hp | hp <;> rcases dm with hm | hm
  · have := hd j; rw [hp j hjP, hm j hjP] at this; simp at this
  · linarith [hJ0 hp hm]
  · linarith [hJ0' hm hp]
  · have := hd i; rw [hp i hiP, hm i hiP] at this; simp at this

end Cand

end QuiverMutation.UserImpl
