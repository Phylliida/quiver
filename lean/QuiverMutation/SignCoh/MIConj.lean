import QuiverMutation.SignCoh.MISupp

/-!
# Conjugation of exponentials and the `f`-graded BCH-lite (MI-LEAN.md §2)

* `opExp_conj`, `conj_expU`: `u ∘ exp {h,·} ∘ u⁻¹ = exp {u₀ h, ·}` for `u ∈ G B S`; `logG_conj`.
* `opExp_add_degGe`, `expG_add_degGe`: `exp {h+δ,·} ≡ exp {h,·} ∘ exp {δ,·}` modulo `f`-degree `> d` when `δ` has
  `f`-degree `≥ d`; `kap_expU_inv_mul`: `κ_d(exp {h,·}⁻¹ exp {h+δ,·}) = (δ)_d`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n}

/-- Conjugation of an exponential by an invertible continuous operator. -/
lemma opExp_conj {T T' D : PS n →ₗ[ℚ] PS n} (hT : IsCont T) (hTT' : ∀ F, T (T' F) = F)
    (hT'T : ∀ F, T' (T F) = F) (hD : IsRaise D) (hD' : IsRaise (T ∘ₗ D ∘ₗ T')) (F : PS n) :
    T (opExp D (T' F)) = opExp (T ∘ₗ D ∘ₗ T') F := by
  have hpow : ∀ k G, ((T ∘ₗ D ∘ₗ T') ^ k) G = T ((D ^ k) (T' G)) := by
    intro k
    induction k with
    | zero => intro G; simp [hTT']
    | succ k ih =>
      intro G
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.comp_apply, LinearMap.comp_apply, hT'T,
        pow_succ', Module.End.mul_apply]
  refine eq_of_eqUpTo fun N => ?_
  refine (hT.eqUpTo (opExp_eqUpTo hD N (T' F))).trans (EqUpTo.trans ?_ (opExp_eqUpTo hD' N F).symm)
  simp only [expPart, map_sum, map_smul, hpow]
  exact EqUpTo.refl _

variable {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hB : IsSkew B)

lemma coeff_zero_apply_of_mem {u : (OpFam n)ˣ} (hu : u ∈ G B S hS) {h : PS n} (h0 : coeff 0 h = 0) :
    coeff 0 (u.val 0 h) = 0 := by
  by_contra hne
  obtain ⟨b, e, hbe, hb, _⟩ := (show IsGElt _ _ _ from hu).exists_of_coeff 0 h hne
  have : b = 0 := by
    ext i; have := congrArg (· i) hbe; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  subst this; exact hb h0

lemma suppIn_apply_of_mem {u : (OpFam n)ˣ} (hu : u ∈ G B S hS) {h : PS n} (hh : SuppIn S h) :
    SuppIn S (u.val 0 h) := (show IsGElt _ _ _ from hu).suppIn_apply hS 0 hh

include hB in
/-- **Conjugation of an exponential.** -/
theorem conj_expU {u : (OpFam n)ˣ} (hu : u ∈ G B S hS) {h : PS n} (h0 : coeff 0 h = 0) (hh : SuppIn S h) :
    u * expU hB hS h0 hh * u⁻¹ =
      expU hB hS (coeff_zero_apply_of_mem hS hu h0) (suppIn_apply_of_mem hS hu hh) := by
  apply Units.ext
  funext m
  ext1 F
  simp only [Units.val_mul, Pi.mul_apply, Module.End.mul_apply, expU_val]
  have hiu := (G B S hS).inv_mem hu
  have hcomp : (u.val m) ∘ₗ ham B h m ∘ₗ ((u⁻¹).val m) = ham B (u.val 0 h) m := by
    ext1 G
    simp only [LinearMap.comp_apply, ham_apply]
    have := (show IsGElt _ _ _ from hu).poisson 0 m h ((u⁻¹).val m G)
    rw [zero_add] at this
    rw [this, val_inv_apply]
  have hr := ham_isRaise B (degGe_one_of_coeff_zero h0) m
  have hr' := ham_isRaise B (degGe_one_of_coeff_zero (coeff_zero_apply_of_mem hS hu h0)) m
  show u.val m (opExp (ham B h m) ((u⁻¹).val m F)) = opExp (ham B (u.val 0 h) m) F
  rw [opExp_conj ((show IsGElt _ _ _ from hu).cont m) (val_inv_apply u m) (inv_val_apply u m) hr
    (by rw [hcomp]; exact hr'), hcomp]

include hB in
lemma logG_conj {u x : (OpFam n)ˣ} (hu : u ∈ G B S hS) (hx : x ∈ G B S hS) :
    logG B (u * x * u⁻¹).val = u.val 0 (logG B x.val) := by
  obtain ⟨h0, hh, he⟩ := log_exists hB hS hx
  have ex : x = expU hB hS h0 hh := Units.ext he.symm
  conv_lhs => rw [ex]
  rw [conj_expU hS hB hu h0 hh, expU_val]
  exact logG_expG hB hS (coeff_zero_apply_of_mem hS hu h0) (suppIn_apply_of_mem hS hu hh)

/-! ### The `f`-graded BCH-lite -/

lemma opExp_sub_one_degGe {f : (Fin n →₀ ℕ) →+ ℕ} {D : PS n →ₗ[ℚ] PS n} (hD : IsRaise D)
    (hDf : ∀ e F, DegGe f e F → DegGe f (e + 1) (D F)) {e : ℕ} {X : PS n} (hX : DegGe f e X) :
    DegGe f (e + 1) (opExp D X - X) := by
  have eq : opExp D X - X = dsum fun j => if j = 0 then 0 else ((j.factorial : ℚ)⁻¹) • (D ^ j) X := by
    ext c
    simp only [map_sub, opExp_apply, coeff_dsum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  rw [eq]
  refine DegGe.dsum_f fun j => ?_
  split_ifs with hj
  · exact DegGe.zero
  · have hp : ∀ i, DegGe f (e + i) ((D ^ i) X) := by
      intro i
      induction i with
      | zero => simpa using hX
      | succ i ih => rw [pow_succ', Module.End.mul_apply, ← add_assoc]; exact hDf _ _ ih
    exact ((hp j).mono (by omega)).smul _

/-- `exp(A + B) F ≡ exp(A) F + B F` modulo `f`-degree `> d`. -/
lemma opExp_add_degGe {f : (Fin n →₀ ℕ) →+ ℕ} {A Bo : PS n →ₗ[ℚ] PS n} (hA : IsRaise A) (hBo : IsRaise Bo)
    (hAf : ∀ e F, DegGe f e F → DegGe f (e + 1) (A F)) {d : ℕ} (hd : 1 ≤ d)
    (hBf : ∀ e F, DegGe f e F → DegGe f (e + d) (Bo F)) (F : PS n) :
    DegGe f (d + 1) (opExp (A + Bo) F - opExp A F - Bo F) := by
  have hAB : IsRaise (A + Bo) := fun e G hG => by
    rw [LinearMap.add_apply]; exact (hA e G hG).add (hBo e G hG)
  have hABf : ∀ e G, DegGe f e G → DegGe f (e + 1) ((A + Bo) G) := fun e G hG => by
    rw [LinearMap.add_apply]; exact (hAf e G hG).add ((hBf e G hG).mono (by omega))
  have hj : ∀ j, DegGe f (d + 1) (((A + Bo) ^ j) F - (A ^ j) F - (if j = 1 then Bo F else 0)) := by
    intro j
    induction j with
    | zero => simpa using (DegGe.zero : DegGe f (d + 1) (0 : PS n))
    | succ j ih =>
      set R := ((A + Bo) ^ j) F - (A ^ j) F - (if j = 1 then Bo F else 0)
      have e : ((A + Bo) ^ (j + 1)) F - (A ^ (j + 1)) F - (if j + 1 = 1 then Bo F else 0) =
          (A + Bo) R + (A + Bo) (if j = 1 then Bo F else 0) +
            (Bo ((A ^ j) F) - (if j + 1 = 1 then Bo F else 0)) := by
        simp only [R, pow_succ', Module.End.mul_apply, map_sub, LinearMap.add_apply]
        abel
      rw [e]
      refine ((DegGe.mono (e := d + 1) (hABf (d + 1) _ ih) (by omega)).add ?_).add ?_
      · split_ifs with h1
        · exact hABf d _ (by simpa using hBf 0 F (DegGe.of_zero F))
        · simpa using (DegGe.zero : DegGe f (d + 1) (0 : PS n))
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa using (DegGe.zero : DegGe f (d + 1) (0 : PS n))
        · rw [if_neg (by omega), sub_zero]
          have hp : ∀ i, DegGe f i ((A ^ i) F) := by
            intro i
            induction i with
            | zero => exact DegGe.of_zero _
            | succ i ih2 => rw [pow_succ', Module.End.mul_apply]; exact hAf _ _ ih2
          exact (hBf _ _ (hp j)).mono (by omega)
  have hBo1 : DegGe tdeg 1 (Bo F) := by simpa using hBo 0 F (DegGe.of_zero F)
  have eq : opExp (A + Bo) F - opExp A F - Bo F = dsum fun j => ((j.factorial : ℚ)⁻¹) •
      (((A + Bo) ^ j) F - (A ^ j) F - (if j = 1 then Bo F else 0)) := by
    conv_lhs => rw [← dsum_single_one hBo1]
    rw [opExp_apply, opExp_apply, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℚ (dsum _),
      ← neg_one_smul ℚ (dsum (fun k => if k = 1 then Bo F else 0)), ← dsum_smul, ← dsum_smul,
      ← dsum_add, ← dsum_add]
    congr 1; ext1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
    by_cases h1 : j = 1
    · subst h1
      simp only [if_true, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, neg_one_smul]; abel
    · simp only [if_neg h1, smul_zero, neg_one_smul, sub_zero, neg_zero, add_zero]; abel
  rw [eq]
  exact DegGe.dsum_f fun j => (hj j).smul _

lemma degGe_f_one_of_supp {f : (Fin n →₀ ℕ) →+ ℕ} (hSf : ∀ a ∈ S, 1 ≤ f a) {h : PS n}
    (h0 : coeff 0 h = 0) (hh : SuppIn S h) : DegGe f 1 h := fun a ha => by
  by_cases ha0 : a = 0
  · subst ha0; exact absurd h0 ha
  · exact hSf a (hh a ha0 ha)

lemma ham_raise_f {f : (Fin n →₀ ℕ) →+ ℕ} {h : PS n} {d : ℕ} (hh : DegGe f d h) (m : Wt n) :
    ∀ e F, DegGe f e F → DegGe f (e + d) (ham B h m F) := fun e F hF => by
  rw [add_comm]; exact DegGe.wbr B 0 m hh hF

include hB in
/-- **`f`-graded BCH-lite.** -/
theorem expG_add_degGe {f : (Fin n →₀ ℕ) →+ ℕ} (hSf : ∀ a ∈ S, 1 ≤ f a) {h δ : PS n}
    (h0 : coeff 0 h = 0) (hh : SuppIn S h) (δ0 : coeff 0 δ = 0) {d : ℕ} (hd : 1 ≤ d) (hδd : DegGe f d δ)
    (m : Wt n) : DegGe f (d + 1) (expG B (h + δ) m 1 - expG B h m (expG B δ m 1)) := by
  have hhf := degGe_f_one_of_supp hSf h0 hh
  have hA := ham_isRaise B (degGe_one_of_coeff_zero h0) m
  have hBo := ham_isRaise B (degGe_one_of_coeff_zero δ0) m
  have hAf : ∀ e F, DegGe f e F → DegGe f (e + 1) (ham B h m F) := ham_raise_f hhf m
  have hBf := ham_raise_f (B := B) hδd m
  -- (c)
  have hc := opExp_add_degGe hA hBo hAf hd hBf 1
  rw [← ham_add, ham_one] at hc
  -- (a)
  have h00 : coeff 0 (0 : PS n) = 0 := by simp
  have ha := opExp_add_degGe (ham_isRaise B (degGe_one_of_coeff_zero h00) m) hBo
    (ham_raise_f (B := B) (DegGe.zero (d := 1)) m) hd hBf 1
  rw [← ham_add, zero_add, ham_one] at ha
  have e0 : opExp (ham B 0 m) 1 = 1 := by
    have := congrFun (expG_zero B) m
    simp only [expG] at this; rw [this]; rfl
  rw [e0] at ha
  -- (b)
  have hEδ : DegGe f d (euler m δ) := hδd.euler m
  have hb := opExp_sub_one_degGe (f := f) hA hAf hEδ
  -- combine
  set R := opExp (ham B δ m) 1 - 1 - euler m δ
  have hR : DegGe f (d + 1) (expG B h m R) := by
    have := opExp_sub_one_degGe (f := f) hA hAf ha
    simpa using (this.mono (Nat.le_succ _)).add ha
  have e : expG B (h + δ) m 1 - expG B h m (expG B δ m 1) =
      (opExp (ham B (h + δ) m) 1 - opExp (ham B h m) 1 - euler m δ) -
        (opExp (ham B h m) (euler m δ) - euler m δ) - expG B h m R := by
    have : expG B δ m 1 = 1 + euler m δ + R := by simp [R, expG]
    rw [this, map_add, map_add]; simp only [expG]; abel
  rw [e]
  exact (hc.sub hb).sub hR

include hB in
/-- `κ_d(exp {h,·}⁻¹ exp {h + δ,·}) = (δ)_d`. -/
theorem kap_expU_inv_mul {f : (Fin n →₀ ℕ) →+ ℕ} (hSf : ∀ a ∈ S, 1 ≤ f a) {h δ : PS n}
    (h0 : coeff 0 h = 0) (hh : SuppIn S h) (δ0 : coeff 0 δ = 0) (hδ : SuppIn S δ)
    (hx0 : coeff 0 (h + δ) = 0) (hx : SuppIn S (h + δ)) {d : ℕ} (hd : 1 ≤ d) (hδd : DegGe f d δ) :
    (expU hB hS h0 hh)⁻¹ * expU hB hS hx0 hx ∈ G B (geS S f d) (hS.geS _ _) ∧
      kap f d ((expU hB hS h0 hh)⁻¹ * expU hB hS hx0 hx).val = hpart f d δ := by
  set E := expU hB hS h0 hh
  set D := expU hB hS δ0 hδ
  set X := expU hB hS hx0 hx
  have hDd : D ∈ G B (geS S f d) (hS.geS _ _) :=
    isGElt_expG B hB (hS.geS _ _) δ0 (fun a ha hc => ⟨hδ a ha hc, hδd a hc⟩)
  have hED : E * D ∈ G B S hS := (G B S hS).mul_mem (expU_mem hB hS h0 hh) (expU_mem hB hS δ0 hδ)
  have hr : (E * D)⁻¹ * X ∈ G B (geS S f (d + 1)) (hS.geS _ _) :=
    inv_mul_mem_geS_f hS hED (expU_mem hB hS hx0 hx) fun m => by
      have := expG_add_degGe hB hSf h0 hh δ0 hd hδd m
      simpa [units_mul_val_apply, E, D, X, expU_val] using this
  have hrd : (E * D)⁻¹ * X ∈ G B (geS S f d) (hS.geS _ _) :=
    G_mono (hS.geS _ _) (hS.geS _ _) (fun a ha => ⟨ha.1, le_trans (Nat.le_succ d) ha.2⟩) hr
  have eq : E⁻¹ * X = D * ((E * D)⁻¹ * X) := by group
  have hSd : ∀ a ∈ geS S f d, d ≤ f a := geS_ge
  refine ⟨by rw [eq]; exact (G B _ _).mul_mem hDd hrd, ?_⟩
  rw [eq, Units.val_mul, IsGElt.kap_mul hDd hrd hSd hd, kap_eq_zero_of_geS_f hS hd hr, add_zero]
  rw [kap]
  have : (fun m => hpart f d (D.val m 1)) = fun m => euler m (hpart f d δ) := by
    funext m; exact hpart_expG_one' B hd hδd m
  rw [this]
  exact hamOf_euler _ (by rw [coeff_hpart, map_zero, if_neg (by omega)])

end QuiverMutation.SignCoh
