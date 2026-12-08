import QuiverMutation.SignCoh.LogS

/-!
# The parallel part (MI.md §B)

Fix a nonzero exponent vector `v`. `G₀ = G B S⁰` for the functional `ω(·, v)` (`zfun B v`).
* `projR v`: the projection on the monomials parallel to `v`;
* `parT v Φ m = projR v (log U_m)` is additive on `G₀` (`parT_mul`), vanishes on subgroups supported away from the
  ray of `v` (`parT_eq_zero`), and on `G B (raySet S v)` it is `E_m (log Φ)` (`parT_ray`), hence injective there.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-- `a` is parallel to `v`. -/
def Par (v a : Fin n →₀ ℕ) : Prop := ∀ i j, (a i : ℤ) * v j = a j * v i

/-- The ray of `v` in `S`. -/
def raySet (S : Set (Fin n →₀ ℕ)) (v : Fin n →₀ ℕ) : Set (Fin n →₀ ℕ) := {a | a ∈ S ∧ a ≠ 0 ∧ Par v a}

lemma Par.add {v a b : Fin n →₀ ℕ} (ha : Par v a) (hb : Par v b) : Par v (a + b) := fun i j => by
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul]; rw [ha i j, hb i j]

lemma Par.zero (v : Fin n →₀ ℕ) : Par v 0 := fun i j => by simp

lemma AddClosed.ray {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (v : Fin n →₀ ℕ) : AddClosed (raySet S v) :=
  fun a b ha hb => ⟨hS a b ha.1 hb.1, fun h => ha.2.1 (by
    ext i; have := congrArg (· i) h; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega), ha.2.2.add hb.2.2⟩

/-- The functional `ω(·, v)`. -/
def zfun (B : Mat n) (v : Fin n →₀ ℕ) : Fin n → ℤ := B.mulVec (toL v)

lemma zval_zfun (B : Mat n) (v a : Fin n →₀ ℕ) : zval (zfun B v) a = om B a v := by
  simp only [zval, zfun, om, Matrix.mulVec, dotProduct, toL_apply, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If `a ∥ v` and `ω(b, v) = 0` then `ω(b, a) = 0`. -/
lemma om_eq_zero_of_par {B : Mat n} {v a b : Fin n →₀ ℕ} (hv : v ≠ 0) (ha : Par v a) (hb : om B b v = 0) :
    om B b a = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h; push_neg at h; exact hv (Finsupp.ext h)
  have e : (v k : ℤ) * om B b a = (a k : ℤ) * om B b v := by
    simp only [om, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := ha j k
    linear_combination (b i : ℤ) * B i j * this
  rw [hb, mul_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · exact absurd (by exact_mod_cast h) hk
  · exact h

lemma om_self_par {B : Mat n} (hB : IsSkew B) {v a : Fin n →₀ ℕ} (hv : v ≠ 0) (ha : Par v a) :
    om B a v = 0 := by
  have h1 : om B v v = 0 := om_self B hB v
  have := om_eq_zero_of_par (B := B) hv ha (b := v) h1
  rw [om_swap B hB] at this; simpa using this

/-- The projection on the ray of `v`. -/
noncomputable def projR (v : Fin n →₀ ℕ) (F : PS n) : PS n := restr {a | a ≠ 0 ∧ Par v a} F

lemma projR_add (v : Fin n →₀ ℕ) (F G : PS n) : projR v (F + G) = projR v F + projR v G := by
  classical
  ext c; simp only [projR, coeff_restr, map_add]; split_ifs <;> simp

open Classical in
lemma coeff_projR (v : Fin n →₀ ℕ) (F : PS n) (c : Fin n →₀ ℕ) :
    coeff c (projR v F) = if c ≠ 0 ∧ Par v c then coeff c F else 0 := by
  rw [projR, coeff_restr]
  by_cases h : c ≠ 0 ∧ Par v c
  · rw [if_pos (show c ∈ {a | a ≠ 0 ∧ Par v a} from h), if_pos h]
  · rw [if_neg (show c ∉ {a | a ≠ 0 ∧ Par v a} from h), if_neg h]

variable {B : Mat n}

/-- `{h, ·}` (weight 0) has no component along the ray of `v` when `h ⊆ ω(·,v)^⊥`. -/
lemma coeff_ham_ray (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) {h : PS n}
    (hh : ∀ a, coeff a h ≠ 0 → om B a v = 0) (F : PS n) {c : Fin n →₀ ℕ} (hc : Par v c) :
    coeff c (ham B h 0 F) = 0 := by
  rw [ham_apply, coeff_wbr]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  by_cases h1 : coeff p.1 h = 0
  · simp [h1]
  · have : om B p.1 p.2 = 0 := by
      have e := om_add_right B p.1 p.1 p.2
      rw [hp, om_self B hB, zero_add] at e
      rw [← e]; exact om_eq_zero_of_par hv hc (hh _ h1)
    simp [this]

lemma projR_opExp (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) {h : PS n}
    (hh : ∀ a, coeff a h ≠ 0 → om B a v = 0) (F : PS n) :
    projR v (opExp (ham B h 0) F) = projR v F := by
  classical
  ext c
  rw [coeff_projR, coeff_projR]
  split_ifs with hc
  · rw [opExp_apply, coeff_dsum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [coeff_smul, pow_succ', Module.End.mul_apply, coeff_ham_ray hB hv hh _ hc.2, mul_zero]
    · intro h0; exact absurd (mem_range.2 (Nat.succ_pos _)) h0
  · rfl

lemma IsGElt.U_zero {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) : Φ 0 1 = 1 := by
  have e := h.mult 0 0 1 1
  rw [add_zero, mul_one] at e
  have hu := isUnit_of_coeff_zero_one (h.coeff_one_zero 0)
  exact hu.mul_left_cancel (b := Φ 0 1) (c := 1) (by rw [mul_one, ← e])

/-- The parallel part of a group element: `projR v (log U_m)`. -/
noncomputable def parT (v : Fin n →₀ ℕ) (Φ : OpFam n) (m : Wt n) : PS n := projR v (logS (Φ m 1))

variable (hB : IsSkew B) {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) {v : Fin n →₀ ℕ} (hv : v ≠ 0)

include hB hS hv in
lemma projR_apply_zero {Φ : OpFam n} (hΦ : IsGElt B (Szero (zfun B v) S) Φ) (F : PS n) :
    projR v (Φ 0 F) = projR v F := by
  obtain ⟨h0, hs, he⟩ := log_exists hB (hS.zero _) hΦ
  rw [← he]
  refine projR_opExp hB hv (fun a ha => ?_) F
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have := (hs a ha0 ha).2; rwa [zval_zfun] at this

include hB hS hv in
/-- `parT` is additive on `G₀`. -/
theorem parT_mul {Φ Ψ : OpFam n} (hΦ : IsGElt B (Szero (zfun B v) S) Φ)
    (hΨ : IsGElt B (Szero (zfun B v) S) Ψ) (m : Wt n) :
    parT v (Φ * Ψ) m = parT v Φ m + parT v Ψ m := by
  have e : (Φ * Ψ) m 1 = Φ m 1 * Φ 0 (Ψ m 1) := by
    show Φ m (Ψ m 1) = _
    have := hΦ.mult m 0 1 (Ψ m 1)
    rw [add_zero, one_mul] at this; exact this
  have hU : DegGe tdeg 1 (Φ m 1 - 1) := by simpa using (hΦ.unip m 0 1 (DegGe.of_zero 1)).neg
  have hV : DegGe tdeg 1 (Ψ m 1 - 1) := by simpa using (hΨ.unip m 0 1 (DegGe.of_zero 1)).neg
  have hV' : DegGe tdeg 1 (Φ 0 (Ψ m 1) - 1) := by
    have e2 : Φ 0 (Ψ m 1) - 1 = Φ 0 (Ψ m 1 - 1) := by rw [map_sub, hΦ.U_zero]
    rw [e2]; exact hΦ.cont 0 _ _ hV
  rw [parT, e, logS_mul hU hV', projR_add,
    logS_map (hΦ.cont 0) (fun F G => by simpa using hΦ.mult 0 0 F G) hΦ.U_zero hV,
    projR_apply_zero hB hS hv hΦ]
  rfl

/-- `parT` vanishes on subgroups supported away from the ray. -/
lemma parT_eq_zero {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTv : ∀ a ∈ T, ¬ Par v a)
    {Φ : OpFam n} (hΦ : IsGElt B T Φ) (m : Wt n) : parT v Φ m = 0 := by
  have hU : DegGe tdeg 1 (Φ m 1 - 1) := by simpa using (hΦ.unip m 0 1 (DegGe.of_zero 1)).neg
  have hs := SuppIn.logS hT (hΦ.supp m) hU
  ext c
  rw [parT, coeff_projR, map_zero]
  split_ifs with hc
  · by_contra hne; exact hTv c (hs c hc.1 hne) hc.2
  · rfl

/-- `{f, ·}` acts by multiplication by `E_m f` on series supported on the ray. -/
lemma ham_ray_mul (hB' : IsSkew B) (hv' : v ≠ 0) {f G : PS n} (hf : ∀ a, coeff a f ≠ 0 → Par v a)
    (hG : ∀ b, coeff b G ≠ 0 → Par v b) (m : Wt n) : ham B f m G = euler m f * G := by
  classical
  ext c
  rw [ham_apply, coeff_wbr, coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : coeff p.1 f = 0
  · simp [h1]
  by_cases h2 : coeff p.2 G = 0
  · simp [h2]
  have : om B p.1 p.2 = 0 := by
    rw [om_swap B hB']
    simp [om_eq_zero_of_par hv' (hf _ h1) (om_self_par hB' hv' (hG _ h2))]
  rw [coeff_euler, this, pair_zero_left]; push_cast; ring

include hB hv in
/-- On the ray subgroup, `parT` is `E_m (log Φ)`. -/
theorem parT_ray {Φ : OpFam n} (hΦ : IsGElt B (raySet S v) Φ) (hSr : AddClosed (raySet S v)) (m : Wt n) :
    parT v Φ m = euler m (logG B Φ) := by
  obtain ⟨h0, hs, he⟩ := log_exists hB hSr hΦ
  set f := logG B Φ
  have hf : ∀ a, coeff a f ≠ 0 → Par v a := fun a ha => by
    by_cases ha0 : a = 0
    · subst ha0; exact Par.zero v
    · exact (hs a ha0 ha).2.2
  have hEf : ∀ a, coeff a (euler m f) ≠ 0 → Par v a := fun a ha => hf a (by
    intro h; apply ha; rw [coeff_euler, h, mul_zero])
  have hpow : ∀ k, (ham B f m ^ k) 1 = (euler m f) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ham_ray_mul hB hv hf ?_ m, pow_succ']
      intro b hb
      have hpk : ∀ j, ∀ b, coeff b ((euler m f) ^ j) ≠ 0 → Par v b := by
        intro j
        induction j with
        | zero => intro b hb; by_cases hb0 : b = 0
                  · subst hb0; exact Par.zero v
                  · exfalso; apply hb; classical simp [coeff_one, hb0]
        | succ j ihj =>
          intro b hb
          rw [pow_succ, coeff_mul] at hb
          obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
          rw [mem_antidiagonal] at hp
          rw [← hp]; exact (ihj _ (left_ne_zero_of_mul hne)).add (hEf _ (right_ne_zero_of_mul hne))
      exact hpk k b hb
  have hU : Φ m 1 = expS (euler m f) := by
    rw [← he]; show opExp (ham B f m) 1 = _
    rw [opExp_apply, expS]; congr 1; ext1 k; rw [hpow]
  have hd : DegGe tdeg 1 (euler m f) := (degGe_one_of_coeff_zero h0).euler m
  rw [parT, hU, logS_expS hd]
  ext c
  rw [coeff_projR]
  split_ifs with hc
  · rfl
  · by_contra hne
    apply hc
    refine ⟨fun h => ?_, hEf c (Ne.symm hne)⟩
    subst h; exact hne (by rw [coeff_euler]; simp)

end QuiverMutation.SignCoh
