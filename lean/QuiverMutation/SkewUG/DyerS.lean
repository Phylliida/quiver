import QuiverMutation.SkewUG.AccelRunS

/-!
# Canonical simple systems for skew-symmetrizable `B` (Deodhar–Dyer, the case `W' = W`) (SKEWAFF3)

* `eq_one_of_nonnegS`: a product of simple reflections of `cartan B` (`IsSymz d B`) sending every simple root to a
  nonnegative vector is `1`. Proof by unfolding to the symmetric GCM `At d B` (`Skew/UnfoldS.lean`): the lifted word
  sends every simple root to a nonnegative root (signs are constant on rotation orbits, and the orbit sums are
  the coordinates of the original images), so it is `1` by `Kac.eq_one_of_nonneg`; `phi` is injective.
* `dyer_simple_systemS` ([Dy90, Thm 4.4] for `W' = W`, bases): `n` real roots in `P = wΔ⁺` forming a basis of
  `ℤⁿ`, pairwise obtuse and whose reflections generate `W` are the simple system `w e_1, …, w e_n`. As in
  `Axioms/Dyer.lean`, with the Gram coroot matrix `⟨γ_a^∨, γ_b⟩` (a symmetrizable GCM, `= cartan (gramB Γ)`) in place
  of the symmetric Gram matrix.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- **Kac**: a word in the simple reflections of a symmetrizable `cartan B` sending every simple root to a
nonnegative vector is trivial. -/
theorem eq_one_of_nonnegS (h : IsSymz d B) (l : List (Fin n))
    (hl : ∀ i, Nonneg (Kac.prod (cartan B) l *ᵥ simple i)) : Kac.prod (cartan B) l = 1 := by
  set W := Kac.prod (At d B) (liftW d l) with hW
  have hsign : ∀ a, Nonneg (W *ᵥ simple a) ∨ Nonpos (W *ᵥ simple a) := fun a =>
    Kac.realRoot_sign (isCartanLike_At h) At_neg (Kac.prod_isRealRoot _ a)
  have hrot : ∀ a, W *ᵥ simple (Rr d a) = Pvec (W *ᵥ simple a) := fun a => by
    rw [← Pvec_simple, hW, liftW_Pvec h]
  have htrans : ∀ (i : Fin n) (w : Skew.UV d), w.1 = i →
      (Nonneg (W *ᵥ simple (eqv d w)) ↔ Nonneg (W *ᵥ simple (eqv d ⟨i, ⟨0, Skew.dn_pos h i⟩⟩))) ∧
      (Nonpos (W *ᵥ simple (eqv d w)) ↔ Nonpos (W *ᵥ simple (eqv d ⟨i, ⟨0, Skew.dn_pos h i⟩⟩))) := by
    rintro i ⟨j, ⟨k, hk⟩⟩ hj
    simp only at hj
    subst hj
    induction k with
    | zero => exact ⟨Iff.rfl, Iff.rfl⟩
    | succ k ih =>
      have hk' : k < Skew.dn d j := by omega
      have hstep : eqv d ⟨j, ⟨k + 1, hk⟩⟩ = Rr d (eqv d ⟨j, ⟨k, hk'⟩⟩) := by
        rw [Rr_eqv]
        congr 1
        show (⟨j, ⟨k + 1, hk⟩⟩ : Skew.UV d) = ⟨j, finRotate (Skew.dn d j) ⟨k, hk'⟩⟩
        congr 1
        ext
        rw [finRotate_val]
        exact (Nat.mod_eq_of_lt hk).symm
      rw [hstep, hrot, nonneg_Pvec, nonpos_Pvec]
      exact ih hk'
  have hall : ∀ a, Nonneg (W *ᵥ simple a) := by
    intro a
    rcases hsign a with hp | hn
    · exact hp
    · exfalso
      set i := orb (d := d) a
      have hall' : ∀ b ∈ (Lst d i).toFinset, Nonpos (W *ᵥ simple b) := by
        intro b hb
        have hb' : orb b = i := mem_Lst.mp (List.mem_toFinset.mp hb)
        have h1 := htrans i ((eqv d).symm b) hb'
        have h2 := htrans i ((eqv d).symm a) rfl
        simp only [Equiv.apply_symm_apply] at h1 h2
        exact h1.2.2 (h2.2.1 hn)
      have hphi : phi (d := d) (Kac.prod (cartan B) l *ᵥ simple i) =
          ∑ b ∈ (Lst d i).toFinset, W *ᵥ simple b := by
        rw [← prod_liftW_phi h, phi_simple, Matrix.mulVec_sum]
      have hz : Kac.prod (cartan B) l *ᵥ simple i = 0 := by
        funext j
        have := congrFun hphi (eqv d ⟨j, ⟨0, Skew.dn_pos h j⟩⟩)
        rw [Finset.sum_apply] at this
        have e : phi (d := d) (Kac.prod (cartan B) l *ᵥ simple i) (eqv d ⟨j, ⟨0, Skew.dn_pos h j⟩⟩) =
            (Kac.prod (cartan B) l *ᵥ simple i) j := by simp [phi, orb_eqv]
        rw [e] at this
        have hle : (Kac.prod (cartan B) l *ᵥ simple i) j ≤ 0 := by
          rw [this]; exact Finset.sum_nonpos fun b hb => hall' b hb _
        exact le_antisymm hle (hl i j)
      exact Skew.realRoot_ne_zero h (realRoot_prod l (.simple i)) hz
  have hW1 : W = 1 := Kac.eq_one_of_nonneg (isCartanLike_At h) At_neg _ hall
  refine mat_ext_mulVec fun x => ?_
  have hp := prod_liftW_phi h l x
  rw [← hW, hW1, one_mulVec] at hp
  funext j
  have := congrFun hp (eqv d ⟨j, ⟨0, Skew.dn_pos h j⟩⟩)
  simp [phi, orb_eqv] at this
  rw [one_mulVec]; exact this.symm

/-! ### The Gram coroot matrix of a family -/

/-- `A'_{ab} = ⟨γ_a^∨, γ_b⟩`. -/
def gramA (d : Fin n → ℤ) (B : Mat n) (Γ : Fin n → Vec n) : Mat n := fun a b => cpS d B (Γ a) (Γ b)

/-- A skew-symmetrizable matrix with `cartan (gramB Γ) = gramA Γ` (for obtuse families of real roots). -/
def gramB (d : Fin n → ℤ) (B : Mat n) (Γ : Fin n → Vec n) : Mat n := fun a b =>
  if a < b then -gramA d B Γ a b else if b < a then gramA d B Γ a b else 0

section Gram

variable (h : IsSymz d B) {Γ : Fin n → Vec n} (hroot : ∀ a, IsRealRoot (cartan B) (Γ a))
include h hroot

lemma isSymz_gramB : IsSymz (fun a => rootLen d B (Γ a)) (gramB d B Γ) := by
  refine ⟨fun a => realRoot_rootLen_pos h (hroot a), fun a b => ?_⟩
  have e1 := cpS_mul h (hroot a) (Γ b)
  have e2 := cpS_mul h (hroot b) (Γ a)
  have hc := bil_symz_comm h (Γ a) (Γ b)
  simp only [gramB, gramA]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_pos hab, if_neg (not_lt.2 hab.le), if_pos hab]; linarith
  · simp
  · rw [if_neg (not_lt.2 hab.le), if_pos hab, if_pos hab]; linarith

lemma cartan_gramB (hobt : ∀ a b, a ≠ b → bil (symz d B) (Γ a) (Γ b) ≤ 0) :
    cartan (gramB d B Γ) = gramA d B Γ := by
  funext a b
  by_cases hab : a = b
  · subst hab; simp [cartan, gramA, cpS_self h (hroot a)]
  · have hneg : gramA d B Γ a b ≤ 0 := (cpS_nonpos_iff h (hroot a) _).2 (hobt a b hab)
    simp only [cartan, if_neg hab, gramB]
    rcases lt_trichotomy a b with h1 | h1 | h1
    · rw [if_pos h1, abs_neg, abs_of_nonpos hneg, neg_neg]
    · exact absurd h1 hab
    · rw [if_neg (not_lt.2 h1.le), if_pos h1, abs_of_nonpos hneg, neg_neg]

lemma cpS_colMat (a : Fin n) (x : Vec n) :
    cpS d B (Γ a) (colMat Γ *ᵥ x) = (gramA d B Γ *ᵥ x) a := by
  have hl := realRoot_rootLen_pos h (hroot a)
  refine mul_left_cancel₀ hl.ne' ?_
  have e1 : bil (symz d B) (Γ a) (colMat Γ *ᵥ x) = ∑ b, x b * bil (symz d B) (Γ a) (Γ b) := by
    rw [mulVec_eq_sum_simple (colMat Γ) x]
    simp only [colMat_mulVec_simple, bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
  rw [cpS_mul h (hroot a), e1]
  simp only [mulVec, dotProduct, gramA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← cpS_mul h (hroot a) (Γ b)]; ring

/-- `s_{γ_a} P = P r'_a` for `P = colMat Γ` and the simple reflections `r'` of `gramA`. -/
lemma refl_colMat (a : Fin n) :
    reflMatS d B (Γ a) * colMat Γ = colMat Γ * Kac.r (gramA d B Γ) a := by
  refine mat_ext_mulVec fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, Kac.r_mulVec, refl_eq h (hroot a), mulVec_sub, mulVec_smul,
    colMat_mulVec_simple, cpS_colMat h hroot]

end Gram

/-- `M s_v M⁻¹ = s_{Mv}` for `M ∈ W`. -/
lemma reflMatS_conjW (h : IsSymz d B) {M N : Mat n} (hM : IsW (cartan B) M)
    (hMN : M * N = 1) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    reflMatS d B (M *ᵥ v) = M * reflMatS d B v * N := by
  have hMv : IsRealRoot (cartan B) (M *ᵥ v) := hM.isRealRoot hv
  refine mat_ext_mulVec fun x => ?_
  have hx : x = M *ᵥ (N *ᵥ x) := by rw [mulVec_mulVec, hMN, one_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, refl_eq h hMv, refl_eq h hv, mulVec_sub, mulVec_smul, ← hx]
  congr 2
  unfold cpS rootLen
  conv_lhs => rw [hx]
  rw [isW_symz h hM, isW_symz h hM]

/-- The case `w = 1`: every simple root occurs among the `γ_a`. -/
theorem dyer_simple_auxS (h : IsSymz d B) (Γ : Fin n → Vec n) (hroot : ∀ a, IsRealRoot (cartan B) (Γ a))
    (hnn : ∀ a, Nonneg (Γ a)) (hobt : ∀ a b, a ≠ b → bil (symz d B) (Γ a) (Γ b) ≤ 0)
    (hgen : ∀ k, IsWgenS d B Γ (rS B k)) (hdet : IsUnit (colMat Γ).det) (j : Fin n) :
    ∃ a, Γ a = simple j := by
  by_contra hcon
  push Not at hcon
  set P := colMat Γ
  have hB' := isSymz_gramB h hroot
  have hcart := cartan_gramB h hroot hobt
  have hword : ∀ M, IsWgenS d B Γ M → ∃ l, M * P = P * Kac.prod (cartan (gramB d B Γ)) l := by
    intro M hM
    induction hM with
    | one => exact ⟨[], by simp [Kac.prod]⟩
    | @mul a M _ ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨a :: l, ?_⟩
      rw [Kac.prod_cons, Matrix.mul_assoc, hl, ← Matrix.mul_assoc, refl_colMat h hroot, hcart,
        Matrix.mul_assoc]
  obtain ⟨l, hl⟩ := hword _ (hgen j)
  have hPinv : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
  have hPnn : ∀ k m, 0 ≤ P k m := fun k m => by
    simp only [P, colMat, Matrix.of_apply]; exact hnn m k
  have hall : ∀ a, Nonneg (Kac.prod (cartan (gramB d B Γ)) l *ᵥ simple a) := by
    intro a
    have e : rS B j *ᵥ Γ a = P *ᵥ (Kac.prod (cartan (gramB d B Γ)) l *ᵥ simple a) := by
      rw [← colMat_mulVec_simple Γ a, mulVec_mulVec, hl, ← mulVec_mulVec]
    have hL : Nonneg (rS B j *ᵥ Γ a) := reflSimple_nonneg_of_neS h (hroot a) (hnn a) (hcon a)
    have hr := realRoot_prod (B := gramB d B Γ) l (.simple a)
    rcases realRootS_sign hB' hr with hp | hn
    · exact hp
    · exfalso
      set v := Kac.prod (cartan (gramB d B Γ)) l *ᵥ simple a
      have hPv : P *ᵥ v = 0 := by
        ext k
        have h1 := hL k
        rw [e] at h1
        have h2 : (P *ᵥ v) k ≤ 0 := by
          simp only [mulVec, dotProduct]
          exact Finset.sum_nonpos fun m _ => mul_nonpos_of_nonneg_of_nonpos (hPnn k m) (hn m)
        simp only [Pi.zero_apply]; exact le_antisymm h2 h1
      have hv0 : v = 0 := by
        have := congrArg (P⁻¹ *ᵥ ·) hPv
        simpa only [mulVec_mulVec, hPinv, one_mulVec, mulVec_zero] using this
      exact Skew.realRoot_ne_zero hB' hr hv0
  have h1 := eq_one_of_nonnegS hB' l hall
  rw [h1, Matrix.mul_one] at hl
  have : rS B j = 1 := by
    calc rS B j = rS B j * (P * P⁻¹) := by rw [mul_nonsing_inv P hdet, Matrix.mul_one]
      _ = P * P⁻¹ := by rw [← Matrix.mul_assoc, hl]
      _ = 1 := mul_nonsing_inv P hdet
  have hj := congrArg (· *ᵥ simple j) this
  simp only [one_mulVec] at hj
  rw [rS_mulVec, cartan_mulVec_simple_self] at hj
  have := congrFun hj j
  simp [simple] at this

/-- **Deodhar–Dyer** (symmetrizable, `W' = W`, bases; [Dy90, Thm 4.4]). -/
theorem dyer_simple_systemS (h : IsSymz d B) {w : Mat n} (hw : IsW (cartan B) w)
    (Γ : Fin n → Vec n) (hroot : ∀ a, IsRealRoot (cartan B) (Γ a)) (hpos : ∀ a, Γ a ∈ WPos B w)
    (hobt : ∀ a b, a ≠ b → bil (symz d B) (Γ a) (Γ b) ≤ 0)
    (hgen : ∀ k, IsWgenS d B Γ (rS B k)) (hdet : IsUnit (colMat Γ).det) :
    ∃ π : Equiv.Perm (Fin n), ∀ a, Γ a = w *ᵥ simple (π a) := by
  obtain ⟨N, hN, hNw, hwN⟩ := isW_inv hw
  set Γ' : Fin n → Vec n := fun a => N *ᵥ Γ a
  have hΓ'nn : ∀ a, Nonneg (Γ' a) := by
    intro a
    obtain ⟨u, ⟨-, hu⟩, hΓu⟩ := hpos a
    simp only [Γ', hΓu, mulVec_mulVec, hNw, one_mulVec]; exact hu
  have hΓ'root : ∀ a, IsRealRoot (cartan B) (Γ' a) := fun a => hN.isRealRoot (hroot a)
  have hΓ'obt : ∀ a b, a ≠ b → bil (symz d B) (Γ' a) (Γ' b) ≤ 0 := by
    intro a b hab; simp only [Γ']; rw [isW_symz h hN]; exact hobt a b hab
  have hWgen : ∀ M, IsW (cartan B) M → IsWgenS d B Γ M := by
    intro M hM
    induction hM with
    | one => exact .one
    | mul k _ ih => exact (hgen k).comp ih
  have hconj : ∀ M, IsWgenS d B Γ M → IsWgenS d B Γ' (N * M * w) := by
    intro M hM
    induction hM with
    | one => rw [Matrix.mul_one, hNw]; exact .one
    | @mul a M _ ih =>
      have e : N * (reflMatS d B (Γ a) * M) * w = reflMatS d B (Γ' a) * (N * M * w) := by
        rw [show Γ' a = N *ᵥ Γ a from rfl, reflMatS_conjW h hN hNw (hroot a)]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc w N, hwN, Matrix.one_mul]
      rw [e]; exact .mul a ih
  have hΓ'gen : ∀ k, IsWgenS d B Γ' (rS B k) := by
    intro k
    have h1 := hconj _ (hWgen _ ((hw.comp (isW_simple k)).comp hN))
    have e : N * (w * reflMat (cartan B) (simple k) * N) * w = rS B k := by
      simp only [Matrix.mul_assoc]
      rw [hNw, Matrix.mul_one, ← Matrix.mul_assoc, hNw, Matrix.one_mul]; rfl
    rwa [e] at h1
  have hΓ'det : IsUnit (colMat Γ').det := by
    have : colMat Γ' = N * colMat Γ := by
      ext r c; simp [Γ', colMat, mulVec, dotProduct, mul_apply]
    rw [this, det_mul]
    have hNdet : IsUnit N.det := by
      have := congrArg det hNw; rw [det_mul, det_one] at this
      exact IsUnit.of_mul_eq_one _ this
    exact hNdet.mul hdet
  have hex := dyer_simple_auxS h Γ' hΓ'root hΓ'nn hΓ'obt hΓ'gen hΓ'det
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro j j' hjj
    have := (hf j).symm.trans ((congrArg Γ' hjj).trans (hf j'))
    by_contra hne
    have := congrFun this j
    simp [simple, Pi.single_apply, hne] at this
  set σ := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨σ.symm, fun a => ?_⟩
  have h1 : Γ' (σ (σ.symm a)) = simple (σ.symm a) := hf _
  rw [Equiv.apply_symm_apply] at h1
  calc Γ a = w *ᵥ (N *ᵥ Γ a) := by rw [mulVec_mulVec, hwN, one_mulVec]
    _ = w *ᵥ simple (σ.symm a) := by rw [← h1]

end QuiverMutation.SkewUG.AccS
