import QuiverMutation.SignCoh.Kappa

/-!
# The exponential is a bijection (MI.md §A)

`log_exists`/`expG_injective`: every `Φ ∈ G B S` is `exp {h,·}` for a unique `h` without constant term supported in
`S`. Proof order by order with the leading Hamiltonian `κ` (`Kappa.lean`) and the "BCH-lite" congruence
`exp {h+k,·} ≡ exp {h,·} ∘ exp {k,·}` modulo degree `> d` when `k` has degree `≥ d` (`expG_add_eqUpTo`).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-! ### Units of the structure group -/

section Units

variable {B : Mat n} {S T : Set (Fin n →₀ ℕ)}

lemma G_mono (hS : AddClosed S) (hT : AddClosed T) (hST : S ⊆ T) : G B S hS ≤ G B T hT :=
  fun _ hu => IsGElt.mono hu hST

lemma inv_val_eq {u : (OpFam n)ˣ} (hu : IsGElt B S u.val) : (u⁻¹).val = fun m => nInv (u.val m) := by
  have e : toUnit hu = u := Units.ext rfl
  have e2 : u⁻¹ = (toUnit hu)⁻¹ := by rw [e]
  rw [e2]; rfl

lemma val_inv_apply (u : (OpFam n)ˣ) (m : Wt n) (F : PS n) : u.val m ((u⁻¹).val m F) = F := by
  have := congrFun u.val_inv m
  exact LinearMap.congr_fun this F

lemma inv_val_apply (u : (OpFam n)ˣ) (m : Wt n) (F : PS n) : (u⁻¹).val m (u.val m F) = F := by
  have := congrFun u.inv_val m
  exact LinearMap.congr_fun this F

@[simp] lemma units_mul_val_apply (u v : (OpFam n)ˣ) (m : Wt n) (F : PS n) :
    (u * v).val m F = u.val m (v.val m F) := rfl

/-- Two group elements are equal if their `U_m` agree. -/
lemma IsGElt.ext {Φ Ψ : OpFam n} (hΦ : IsGElt B S Φ) (hΨ : IsGElt B T Ψ) (h : ∀ m, Φ m 1 = Ψ m 1) :
    Φ = Ψ := by
  funext m; ext1 F; ext c
  rw [hΦ.coeff_apply, hΨ.coeff_apply]
  simp only [h]

lemma units_eq_one {u : (OpFam n)ˣ} (hu : IsGElt B S u.val) (h : ∀ m, u.val m 1 = 1) : u = 1 :=
  Units.ext (hu.ext (IsGElt.one (S := S)) (by simpa using h))

/-- **Comparison.** If the `U_m` of `u, v` agree up to degree `d`, then `u⁻¹ v ∈ G B (S ∩ {deg ≥ d+1})`. -/
lemma inv_mul_mem_geS (hS : AddClosed S) {u v : (OpFam n)ˣ} (hu : u ∈ G B S hS) (hv : v ∈ G B S hS)
    {d : ℕ} (h : ∀ m, EqUpTo d (u.val m 1) (v.val m 1)) : u⁻¹ * v ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  have hm : u⁻¹ * v ∈ G B S hS := (G B S hS).mul_mem ((G B S hS).inv_mem hu) hv
  refine IsGElt.geS_of hm fun m => ?_
  have hc : IsCont ((u⁻¹).val m) := ((G B S hS).inv_mem hu).cont m
  rw [units_mul_val_apply]
  have e : (u⁻¹).val m (v.val m 1) - 1 = (u⁻¹).val m (v.val m 1 - u.val m 1) := by
    rw [map_sub, inv_val_apply]
  rw [e]
  exact hc _ _ (h m).symm.degGe

lemma mem_G_of_mem_geS (hS : AddClosed S) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {u : (OpFam n)ˣ}
    (hu : u ∈ G B (geS S f d) (hS.geS f d)) : u ∈ G B S hS :=
  G_mono _ hS (fun _ ha => ha.1) hu

end Units

/-! ### Exponentials up to a degree -/

lemma EqUpTo.mono {N M : ℕ} {F G : PS n} (h : EqUpTo N F G) (hMN : M ≤ N) : EqUpTo M F G :=
  fun a ha => h a (ha.trans hMN)

/-- `exp(A + B) F ≡ exp(A) F + B F` modulo degree `> d` when `B` raises the degree by `d ≥ 1`. -/
lemma opExp_add_eqUpTo {A Bo : PS n →ₗ[ℚ] PS n} (hA : IsRaise A) {d : ℕ} (hd : 1 ≤ d)
    (hB : ∀ e F, DegGe tdeg e F → DegGe tdeg (e + d) (Bo F)) (F : PS n) :
    EqUpTo d (opExp (A + Bo) F) (opExp A F + Bo F) := by
  have hAB : IsRaise (A + Bo) := fun e G hG => by
    rw [LinearMap.add_apply]
    exact (hA e G hG).add ((hB e G hG).mono (by omega))
  -- `(A+B)^j F ≡ A^j F + [j = 1] B F` modulo degree `> d`
  have hj : ∀ j, DegGe tdeg (d + 1) (((A + Bo) ^ j) F - (A ^ j) F - (if j = 1 then Bo F else 0)) := by
    intro j
    induction j with
    | zero => simpa using (DegGe.zero : DegGe tdeg (d + 1) (0 : PS n))
    | succ j ih =>
      set R := ((A + Bo) ^ j) F - (A ^ j) F - (if j = 1 then Bo F else 0)
      have e : ((A + Bo) ^ (j + 1)) F - (A ^ (j + 1)) F - (if j + 1 = 1 then Bo F else 0) =
          (A + Bo) R + (A + Bo) (if j = 1 then Bo F else 0) +
            (Bo ((A ^ j) F) - (if j + 1 = 1 then Bo F else 0)) := by
        simp only [R, pow_succ', Module.End.mul_apply, map_sub, LinearMap.add_apply]
        abel
      rw [e]
      refine ((DegGe.mono (e := d + 1) (hAB (d + 1) _ ih) (by omega)).add ?_).add ?_
      · split_ifs with h1
        · exact hAB d _ (by simpa using hB 0 F (DegGe.of_zero F))
        · simpa using (DegGe.zero : DegGe tdeg (d + 1) (0 : PS n))
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa using (DegGe.zero : DegGe tdeg (d + 1) (0 : PS n))
        · rw [if_neg (by omega), sub_zero]
          exact (hB _ _ ((hA.pow j 0 F (DegGe.of_zero F)))).mono (by omega)
  refine (opExp_eqUpTo hAB d F).trans (EqUpTo.trans ?_ ((opExp_eqUpTo hA d F).add (EqUpTo.refl _)).symm)
  apply EqUpTo.of_degGe
  have e : expPart (A + Bo) d F - (expPart A d F + Bo F) =
      ∑ j ∈ range (d + 1), ((j.factorial : ℚ)⁻¹) •
        (((A + Bo) ^ j) F - (A ^ j) F - (if j = 1 then Bo F else 0)) := by
    have e1 : ∑ j ∈ range (d + 1), ((j.factorial : ℚ)⁻¹) • (if j = 1 then Bo F else 0) = Bo F := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj; rw [if_neg hj, smul_zero]
      · intro h1; exact absurd (mem_range.2 (by omega)) h1
    simp only [smul_sub, Finset.sum_sub_distrib, e1, expPart]; abel
  rw [e]
  exact DegGe.sum _ _ fun j _ => (hj j).smul _

/-- `ham` is additive in the Hamiltonian. -/
lemma ham_add (B : Mat n) (h k : PS n) (m : Wt n) : ham B (h + k) m = ham B h m + ham B k m := by
  simp [ham]

lemma ham_raise_d (B : Mat n) {k : PS n} {d : ℕ} (hk : DegGe tdeg d k) (m : Wt n) :
    ∀ e F, DegGe tdeg e F → DegGe tdeg (e + d) (ham B k m F) := fun e F hF => by
  rw [add_comm]; exact DegGe.wbr B 0 m hk hF

lemma ham_one (B : Mat n) (h : PS n) (m : Wt n) : ham B h m 1 = euler m h := by
  rw [ham_apply, wbr_one_right]

/-- **BCH-lite.** For `k` of degree `≥ d ≥ 1`, the `U_m` of `exp {h+k,·}` and of `exp {h,·} ∘ exp {k,·}` agree up
to degree `d`. -/
lemma expG_add_eqUpTo (B : Mat n) {h k : PS n} (hh : DegGe tdeg 1 h) {d : ℕ} (hd : 1 ≤ d)
    (hk : DegGe tdeg d k) (m : Wt n) :
    EqUpTo d (expG B (h + k) m 1) (expG B h m (expG B k m 1)) := by
  have hrh := ham_isRaise B hh m
  -- `exp {k,·} 1 ≡ 1 + E_m k`
  have h1 : EqUpTo d (expG B k m 1) (1 + euler m k) := by
    have := opExp_add_eqUpTo (A := 0) (Bo := ham B k m) (fun e F _ => by simpa using DegGe.zero) hd
      (ham_raise_d B hk m) 1
    simp only [zero_add] at this
    refine this.trans ?_
    rw [ham_one]
    have e0 : opExp (0 : PS n →ₗ[ℚ] PS n) 1 = 1 := by
      ext c; simp only [opExp_apply, coeff_dsum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; rw [zero_pow hj]; simp
      · intro h0; exact absurd (mem_range.2 (Nat.succ_pos _)) h0
    rw [e0]; exact EqUpTo.refl _
  -- `exp {h,·} (1 + X) ≡ exp {h,·} 1 + X` for `X` of degree `≥ d`
  have h2 : EqUpTo d (expG B h m (1 + euler m k)) (expG B h m 1 + euler m k) := by
    rw [map_add]
    refine (EqUpTo.refl _).add (EqUpTo.of_degGe ?_)
    have := (opExp_sub_isRaise hrh) d (euler m k) (hk.euler m)
    simpa [expG] using this
  -- `exp {h+k,·} 1 ≡ exp {h,·} 1 + E_m k`
  have h3 : EqUpTo d (expG B (h + k) m 1) (expG B h m 1 + euler m k) := by
    have := opExp_add_eqUpTo (A := ham B h m) (Bo := ham B k m) hrh hd (ham_raise_d B hk m) 1
    rw [ham_one] at this
    simpa [expG, ham_add] using this
  exact h3.trans ((((opExp_isCont hrh).eqUpTo h1).trans h2).symm)

/-- `exp {h,·}` only depends on `h` up to degree `d` in degrees `≤ d`. -/
lemma expG_eqUpTo_of (B : Mat n) {h h' : PS n} (hh : DegGe tdeg 1 h) {d : ℕ}
    (hd : DegGe tdeg (d + 1) (h' - h)) (m : Wt n) (F : PS n) :
    EqUpTo d (expG B h' m F) (expG B h m F) := by
  have := opExp_add_eqUpTo (A := ham B h m) (Bo := ham B (h' - h) m) (ham_isRaise B hh m)
    (Nat.succ_pos d) (ham_raise_d B hd m) F
  rw [← ham_add, add_sub_cancel] at this
  refine EqUpTo.trans ?_ (EqUpTo.refl _)
  have h2 : EqUpTo d (expG B h m F + ham B (h' - h) m F) (expG B h m F) := by
    apply EqUpTo.of_degGe
    simpa using ham_raise_d B hd m 0 F (DegGe.of_zero F)
  exact (this.mono (Nat.le_succ d)).trans h2

/-! ### Exponential units -/

section ExpUnits

variable {B : Mat n} (hB : IsSkew B) {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S)

/-- `exp {h,·}` as a unit. -/
noncomputable def expU {h : PS n} (h0 : coeff 0 h = 0) (hh : SuppIn S h) : (OpFam n)ˣ :=
  toUnit (isGElt_expG B hB hS h0 hh)

include hB in
lemma expU_val {h : PS n} (h0 : coeff 0 h = 0) (hh : SuppIn S h) : (expU hB hS h0 hh).val = expG B h := rfl

lemma expU_mem {h : PS n} (h0 : coeff 0 h = 0) (hh : SuppIn S h) : expU hB hS h0 hh ∈ G B S hS :=
  isGElt_expG B hB hS h0 hh

lemma suppIn_geS {h : PS n} (hh : SuppIn S h) {d : ℕ} (hd : DegGe tdeg d h) : SuppIn (geS S tdeg d) h :=
  fun a ha hc => ⟨hh a ha hc, hd a hc⟩

lemma expU_mem_geS {h : PS n} (h0 : coeff 0 h = 0) (hh : SuppIn S h) {d : ℕ} (hd : DegGe tdeg d h) :
    expU hB hS h0 hh ∈ G B (geS S tdeg d) (hS.geS _ _) :=
  isGElt_expG B hB (hS.geS _ _) h0 (suppIn_geS hh hd)

end ExpUnits

lemma kap_one {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) : kap f d (1 : OpFam n) = 0 := by
  rw [kap]
  have : (fun m => hpart f d ((1 : OpFam n) m 1)) = fun _ => 0 := by
    funext m; simp [hpart_one hd]
  rw [this]; ext a; simp [coeff_hamOf]

/-- `κ` of an inverse. -/
lemma kap_inv {B : Mat n} {S : Set (Fin n →₀ ℕ)} {hS : AddClosed S} {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ}
    (hSd : ∀ a ∈ S, d ≤ f a) (hd : 1 ≤ d) {u : (OpFam n)ˣ} (hu : u ∈ G B S hS) :
    kap f d (u⁻¹).val = -kap f d u.val := by
  have h1 := IsGElt.kap_mul ((G B S hS).inv_mem hu) hu hSd hd
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, kap_one hd] at h1
  linear_combination -h1

/-- The degree-`d` part of `U_m` of `exp {δ,·}` for `δ` of degree `≥ d`. -/
lemma hpart_expG_one' (B : Mat n) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {δ : PS n}
    (hδ : DegGe f d δ) (m : Wt n) : hpart f d (expG B δ m 1) = euler m (hpart f d δ) := by
  classical
  ext c
  rw [coeff_hpart, coeff_euler, coeff_hpart]
  split_ifs with hfc
  · have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hfc; omega
    have htd : 1 ≤ tdeg c := by
      by_contra h0
      exact hc0 ((Finsupp.degree_eq_zero_iff c).1 (by simp only [tdeg] at h0 ⊢; omega))
    rw [expG, opExp_apply, coeff_dsum, Finset.sum_eq_single 1]
    · simp [ham_apply, wbr_one_right]
    · intro k _ hk1
      rcases Nat.lt_or_ge k 2 with hk | hk
      · have : k = 0 := by omega
        subst this; simp [coeff_one, hc0]
      · rw [coeff_smul]
        have := ham_pow_degGe_f B hδ m k c
        by_cases hz : coeff c ((ham B δ m ^ k) 1) = 0
        · rw [hz, mul_zero]
        · have := this hz
          exfalso; nlinarith
    · intro h1; exact absurd (mem_range.2 (by omega)) h1
  · simp

lemma euler_injective_off_const {X : PS n} (hX : ∀ m, euler m X = 0) (h0 : coeff 0 X = 0) : X = 0 := by
  ext a
  by_cases ha : a = 0
  · subst ha; simpa using h0
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hall; push_neg at hall; exact ha (Finsupp.ext hall)
  have := congrArg (coeff a) (hX (Pi.single i 1))
  rw [coeff_euler, pair_single, map_zero] at this
  simp only [map_zero]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hi
  · exact h

/-! ### Existence and uniqueness of the logarithm -/

section Log

variable {B : Mat n} (hB : IsSkew B) {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S)

/-- The approximations of the logarithm. -/
noncomputable def logSeq (B : Mat n) (Φ : OpFam n) : ℕ → PS n
  | 0 => 0
  | d + 1 => logSeq B Φ d + kap tdeg (d + 1) ((fun m => nInv (expG B (logSeq B Φ d) m)) * Φ)

lemma expG_zero (B : Mat n) : expG B 0 = 1 := by
  funext m; ext1 F; ext c
  simp only [expG, ham, map_zero, opExp_apply, coeff_dsum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [zero_pow hj]; simp
  · intro h0; exact absurd (mem_range.2 (Nat.succ_pos _)) h0

/-- The invariant of `logSeq`. -/
structure LogInv (B : Mat n) (S : Set (Fin n →₀ ℕ)) (Φ : OpFam n) (d : ℕ) (h : PS n) : Prop where
  c0 : coeff 0 h = 0
  supp : SuppIn S h
  low : ∀ a, coeff a h ≠ 0 → tdeg a ≤ d
  rest : IsGElt B (geS S tdeg (d + 1)) ((fun m => nInv (expG B h m)) * Φ)

include hB hS in
theorem logSeq_inv {Φ : OpFam n} (hΦ : IsGElt B S Φ) (d : ℕ) : LogInv B S Φ d (logSeq B Φ d) := by
  induction d with
  | zero =>
    refine ⟨by simp [logSeq], fun a _ h => by simp [logSeq] at h, fun a h => by simp [logSeq] at h, ?_⟩
    have e : ((fun m => nInv (expG B (logSeq B Φ 0) m)) * Φ) = Φ := by
      simp only [logSeq, expG_zero]
      funext m; ext1 F
      simp only [Pi.mul_apply, Module.End.mul_apply, Pi.one_apply]
      have := nInv_left (T := (1 : Module.End ℚ (PS n))) (by
        intro e F _; simpa using (DegGe.zero : DegGe tdeg (e + 1) (0 : PS n)))
      rw [mul_one] at this
      rw [this]; rfl
    rw [e]
    exact hΦ.geS_of fun m => by simpa using hΦ.unip m 0 1 (DegGe.of_zero 1) |>.neg
  | succ d ih =>
    obtain ⟨c0, supp, low, rest⟩ := ih
    set h := logSeq B Φ d
    set R := (fun m => nInv (expG B h m)) * Φ
    have hSd1 : ∀ a ∈ geS S tdeg (d + 1), d + 1 ≤ tdeg a := geS_ge
    set k := kap tdeg (d + 1) R with hk
    have hkc : ∀ a, coeff a k ≠ 0 → tdeg a = d + 1 ∧ a ∈ geS S tdeg (d + 1) :=
      fun a ha => rest.coeff_kap_ne_zero (Nat.succ_pos d) ha
    have k0 : coeff 0 k = 0 := rest.kap_coeff_zero (Nat.succ_pos d)
    have ksupp : SuppIn S k := fun a _ ha => (hkc a ha).2.1
    have kdeg : DegGe tdeg (d + 1) k := fun a ha => (hkc a ha).1.ge
    have hdeg1 : DegGe tdeg 1 h := degGe_one_of_coeff_zero c0
    have e1 : logSeq B Φ (d + 1) = h + k := rfl
    refine ⟨by rw [e1, map_add, c0, k0, add_zero], ?_, ?_, ?_⟩
    · intro a ha hc
      rw [e1, map_add] at hc
      by_cases h1 : coeff a h = 0
      · rw [h1, zero_add] at hc; exact ksupp a ha hc
      · exact supp a ha h1
    · intro a hc
      rw [e1, map_add] at hc
      by_cases h1 : coeff a k = 0
      · rw [h1, add_zero] at hc; have := low a hc; omega
      · exact (hkc a h1).1.le
    · -- units
      have hhk0 : coeff 0 (h + k) = 0 := by rw [map_add, c0, k0, add_zero]
      have hhks : SuppIn S (h + k) := fun a ha hc => by
        rw [map_add] at hc
        by_cases h1 : coeff a h = 0
        · rw [h1, zero_add] at hc; exact ksupp a ha hc
        · exact supp a ha h1
      set E := expU hB hS c0 supp
      set K := expU hB hS k0 ksupp
      set E' := expU hB hS hhk0 hhks
      set φ := toUnit hΦ
      have hφ : φ ∈ G B S hS := hΦ
      have hRval : (E⁻¹ * φ).val = R := by
        rw [Units.val_mul, inv_val_eq (expU_mem hB hS c0 supp)]; rfl
      have hR : E⁻¹ * φ ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
        show IsGElt _ _ (E⁻¹ * φ).val; rw [hRval]; exact rest
      -- `E'⁻¹ (E K) ∈ G^{≥ d+2}`
      have h1 : E'⁻¹ * (E * K) ∈ G B (geS S tdeg (d + 2)) (hS.geS _ _) :=
        inv_mul_mem_geS hS (expU_mem hB hS hhk0 hhks)
          ((G B S hS).mul_mem (expU_mem hB hS c0 supp) (expU_mem hB hS k0 ksupp))
          (fun m => expG_add_eqUpTo B hdeg1 (Nat.succ_pos d) kdeg m)
      -- `K⁻¹ (E⁻¹ φ) ∈ G^{≥ d+2}`
      have hK : K ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := expU_mem_geS hB hS k0 ksupp kdeg
      have h2mem : K⁻¹ * (E⁻¹ * φ) ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) :=
        (G B _ _).mul_mem ((G B _ _).inv_mem hK) hR
      have hkap : kap tdeg (d + 1) (K⁻¹ * (E⁻¹ * φ)).val = 0 := by
        rw [Units.val_mul, IsGElt.kap_mul ((G B _ _).inv_mem hK) hR hSd1 (Nat.succ_pos d),
          kap_inv hSd1 (Nat.succ_pos d) hK, hRval, expU_val,
          kap_expG B (Nat.succ_pos d) k0 (fun a ha => (hkc a ha).1), ← hk]
        ring
      have h2 : K⁻¹ * (E⁻¹ * φ) ∈ G B (geS S tdeg (d + 2)) (hS.geS _ _) := by
        have := IsGElt.isGElt_geS_of_kap_eq_zero (show IsGElt _ _ _ from h2mem) hSd1
          (Nat.succ_pos d) hkap
        exact this.mono fun a ha => ⟨ha.1.1, ha.2⟩
      have h3 : E'⁻¹ * φ ∈ G B (geS S tdeg (d + 2)) (hS.geS _ _) := by
        have := (G B _ _).mul_mem h1 h2
        rwa [show E'⁻¹ * (E * K) * (K⁻¹ * (E⁻¹ * φ)) = E'⁻¹ * φ by group] at this
      have hval : (E'⁻¹ * φ).val = (fun m => nInv (expG B (logSeq B Φ (d + 1)) m)) * Φ := by
        rw [Units.val_mul, inv_val_eq (expU_mem hB hS hhk0 hhks)]; rfl
      rw [← hval]; exact h3

include hB hS in
lemma logSeq_stable {Φ : OpFam n} (hΦ : IsGElt B S Φ) (a : Fin n →₀ ℕ) :
    ∀ d, tdeg a ≤ d → coeff a (logSeq B Φ d) = coeff a (logSeq B Φ (tdeg a)) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    rw [← ih]
    show coeff a (logSeq B Φ d + kap tdeg (d + 1) _) = _
    rw [map_add]
    have hk := (logSeq_inv hB hS hΦ d).rest
    by_cases hz : coeff a (kap tdeg (d + 1) ((fun m => nInv (expG B (logSeq B Φ d) m)) * Φ)) = 0
    · rw [hz, add_zero]
    · have := (hk.coeff_kap_ne_zero (Nat.succ_pos d) hz).1; omega

/-- The logarithm. -/
noncomputable def logG (B : Mat n) (Φ : OpFam n) : PS n := fun a => coeff a (logSeq B Φ (tdeg a))

include hB hS in
theorem log_exists {Φ : OpFam n} (hΦ : IsGElt B S Φ) :
    coeff 0 (logG B Φ) = 0 ∧ SuppIn S (logG B Φ) ∧ expG B (logG B Φ) = Φ := by
  have hc0 : coeff 0 (logG B Φ) = 0 := (logSeq_inv hB hS hΦ _).c0
  have hsupp : SuppIn S (logG B Φ) := fun a ha hc => (logSeq_inv hB hS hΦ _).supp a ha hc
  refine ⟨hc0, hsupp, ?_⟩
  have hd : ∀ d, DegGe tdeg (d + 1) (logSeq B Φ d - logG B Φ) := by
    intro d a ha
    by_contra hlt
    apply ha
    rw [map_sub, sub_eq_zero]
    exact (logSeq_stable hB hS hΦ a d (by omega))
  set L := expU hB hS hc0 hsupp
  set φ := toUnit hΦ
  have hφ : φ ∈ G B S hS := hΦ
  have hall : ∀ d, L⁻¹ * φ ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
    intro d
    obtain ⟨c0, supp, _, rest⟩ := logSeq_inv hB hS hΦ d
    set E := expU hB hS c0 supp
    have h1 : L⁻¹ * E ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) :=
      inv_mul_mem_geS hS (expU_mem hB hS hc0 hsupp) (expU_mem hB hS c0 supp)
        (fun m => (expG_eqUpTo_of B (degGe_one_of_coeff_zero hc0) (hd d) m 1).symm)
    have h2 : E⁻¹ * φ ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
      show IsGElt _ _ (E⁻¹ * φ).val
      rw [Units.val_mul, inv_val_eq (expU_mem hB hS c0 supp)]; exact rest
    have := (G B _ _).mul_mem h1 h2
    rwa [show L⁻¹ * E * (E⁻¹ * φ) = L⁻¹ * φ by group] at this
  have hone : L⁻¹ * φ = 1 := by
    refine units_eq_one (S := S) ((G B S hS).mul_mem ((G B S hS).inv_mem (expU_mem hB hS hc0 hsupp)) hφ)
      fun m => ?_
    ext c
    have := (IsGElt.degGe_U (hall (tdeg c)) (f := tdeg) geS_ge m) c
    by_contra hne
    have h' := this (by rw [map_sub, sub_ne_zero]; exact hne)
    omega
  have : L = φ := by
    have := congrArg (L * ·) hone
    simpa using this.symm
  exact congrArg Units.val this

include hB hS in
/-- Injectivity of the exponential. -/
theorem expG_injective {h h' : PS n} (h0 : coeff 0 h = 0) (h0' : coeff 0 h' = 0) (hh : SuppIn S h)
    (hh' : SuppIn S h') (he : expG B h = expG B h') : h = h' := by
  have key : ∀ d, DegGe tdeg (d + 1) (h' - h) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      by_contra hlt
      have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
      subst this; apply ha; rw [map_sub, h0, h0', sub_zero]
    | succ d ih =>
      set δ := h' - h
      have hδ0 : coeff 0 δ = 0 := by show coeff 0 (h' - h) = 0; rw [map_sub, h0, h0', sub_zero]
      have hδs : SuppIn S δ := fun a ha hc => by
        simp only [δ, map_sub] at hc
        by_cases h1 : coeff a h' = 0
        · rw [h1, zero_sub, neg_ne_zero] at hc; exact hh a ha hc
        · exact hh' a ha h1
      -- `exp {δ,·} ∈ G^{≥ d+2}`
      have hc1 : ∀ m, EqUpTo (d + 1) (expG B h m (expG B δ m 1)) (expG B h m 1) := by
        intro m
        have := expG_add_eqUpTo B (degGe_one_of_coeff_zero h0) (Nat.succ_pos d) ih m
        rw [show h + δ = h' by simp [δ], ← he] at this
        exact this.symm
      set E := expU hB hS h0 hh
      set D := expU hB hS hδ0 hδs
      have hmem : (E * D)⁻¹ * E ∈ G B (geS S tdeg (d + 2)) (hS.geS _ _) :=
        inv_mul_mem_geS hS ((G B S hS).mul_mem (expU_mem hB hS h0 hh) (expU_mem hB hS hδ0 hδs))
          (expU_mem hB hS h0 hh) (fun m => hc1 m)
      have hD : D ∈ G B (geS S tdeg (d + 2)) (hS.geS _ _) := by
        have := (G B _ _).inv_mem hmem
        rwa [show ((E * D)⁻¹ * E)⁻¹ = D by group] at this
      have hpz : ∀ m, hpart tdeg (d + 1) (expG B δ m 1) = 0 := by
        intro m
        have := (IsGElt.degGe_U hD (f := tdeg) geS_ge m)
        rw [← hpart_eq_zero_of_degGe this, hpart_sub, hpart_one (Nat.succ_pos d), sub_zero]; rfl
      have hhp : hpart tdeg (d + 1) δ = 0 := by
        refine euler_injective_off_const (fun m => ?_) (by simp [coeff_hpart])
        rw [← hpart_expG_one' B (Nat.succ_pos d) ih m]; exact hpz m
      exact degGe_succ_of_hpart ih hhp
  ext a
  have := key (tdeg a) a
  by_contra hne
  have := this (by rw [map_sub]; exact sub_ne_zero.2 (Ne.symm hne))
  omega

end Log

end QuiverMutation.SignCoh
