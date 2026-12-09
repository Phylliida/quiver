import QuiverMutation.Positivity.Incoming

/-!
# Abelian zero parts (`docs/formalization-survey/pos/CSDPOS.md` A8)

* `opExp_add_of_commute`: `exp(A + B) = exp A ∘ exp B` for commuting degree-raising operators.
* `expG_add_of_br`: `exp{h₁ + h₂,·} = exp{h₁,·} exp{h₂,·}` when `{h₁, h₂} = 0`.
* **`zeroPart_abel`**: if `ω` vanishes on `T`, the middle factor of `x ∈ G_T` at `q` is
  `exp{(log x)|_{q^⊥}, ·}`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

lemma degGe_mul_pow {A Bo : PS n →ₗ[ℚ] PS n} (hA : IsRaise A) (hB : IsRaise Bo) (i j : ℕ) (F : PS n) :
    DegGe tdeg (i + j) ((A ^ i * Bo ^ j) F) := by
  rw [Module.End.mul_apply]
  have h1 := hB.pow_degGe j F
  have := hA.pow i j _ h1
  simpa [add_comm] using this

/-- `exp(A + B) = exp A ∘ exp B` for commuting raising operators. -/
theorem opExp_add_of_commute {A Bo : PS n →ₗ[ℚ] PS n} (hA : IsRaise A) (hB : IsRaise Bo)
    (hc : A * Bo = Bo * A) (F : PS n) : opExp (A + Bo) F = opExp A (opExp Bo F) := by
  have hAB : IsRaise (A + Bo) := fun e G hG => by
    rw [LinearMap.add_apply]; exact (hA e G hG).add (hB e G hG)
  refine eq_of_eqUpTo fun N => ?_
  have h1 := opExp_eqUpTo hAB N F
  have h2 : EqUpTo N (opExp A (opExp Bo F)) (expPart A N (expPart Bo N F)) :=
    ((opExp_isCont hA).eqUpTo (opExp_eqUpTo hB N F)).trans (opExp_eqUpTo hA N _)
  refine h1.trans (EqUpTo.trans ?_ h2.symm)
  set f : ℕ → ℕ → PS n := fun i j => (((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹)) • (A ^ i * Bo ^ j) F
  have eL : expPart (A + Bo) N F = ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1 - i), f i j := by
    rw [expPart, ← Finset.sum_range_diag_flip]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(Commute.add_pow (show Commute A Bo from hc) k), LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [f]
    rw [show (A ^ i * Bo ^ (k - i) * (k.choose i : Module.End ℚ (PS n))) =
        (k.choose i : ℚ) • (A ^ i * Bo ^ (k - i)) by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]]
    rw [LinearMap.smul_apply, smul_smul]
    congr 1
    have hf := Nat.choose_mul_factorial_mul_factorial hik
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hi' : (i.factorial : ℚ) ≠ 0 := by positivity
    have hki : ((k - i).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    exact_mod_cast hf
  have eR : expPart A N (expPart Bo N F) = ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), f i j := by
    simp only [expPart, map_sum, map_smul, Finset.smul_sum, smul_smul, f, Module.End.mul_apply]
  rw [eL, eR]
  apply EqUpTo.sum
  intro i hi
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← Finset.sum_range_add_sum_Ico _ (show N + 1 - i ≤ N + 1 by omega)]
  conv_lhs => rw [← add_zero (∑ j ∈ range (N + 1 - i), f i j)]
  refine EqUpTo.add (EqUpTo.refl _) (EqUpTo.symm (EqUpTo.zero_of_degGe ?_))
  apply DegGe.sum
  intro j hj
  have hj' := (Finset.mem_Ico.1 hj).1
  exact ((degGe_mul_pow hA hB i j F).smul _).mono (by omega)


variable {B : Mat n} (hB : IsSkew B)

lemma wbr_zero_left' (m : Wt n) (F : PS n) : wbr B 0 m 0 F = 0 := by
  ext c; simp [coeff_wbr]

include hB in
lemma ham_comm_of_br {h₁ h₂ : PS n} (hbr : wbr B 0 0 h₁ h₂ = 0) (m : Wt n) :
    ham B h₁ m * ham B h₂ m = ham B h₂ m * ham B h₁ m := by
  ext1 F
  have key := ham_wbr B hB 0 m h₁ h₂ F
  simp only [zero_add] at key
  have h0 : wbr B 0 m (ham B h₁ 0 h₂) F = 0 := by rw [ham_apply, hbr, wbr_zero_left']
  rw [h0, zero_add] at key
  exact key

include hB in
/-- `exp{h₁ + h₂, ·} = exp{h₁, ·} exp{h₂, ·}` when `{h₁, h₂} = 0`. -/
lemma expG_add_of_br {h₁ h₂ : PS n} (h0₁ : coeff 0 h₁ = 0) (h0₂ : coeff 0 h₂ = 0)
    (hbr : wbr B 0 0 h₁ h₂ = 0) : expG B (h₁ + h₂) = expG B h₁ * expG B h₂ := by
  funext m; ext1 F
  simp only [expG, ham_add, Pi.mul_apply, Module.End.mul_apply]
  exact opExp_add_of_commute (ham_isRaise B (degGe_one_of_coeff_zero h0₁) m)
    (ham_isRaise B (degGe_one_of_coeff_zero h0₂) m) (ham_comm_of_br hB hbr m) F

lemma wbr_eq_zero_of_supp {T : Set (Fin n →₀ ℕ)} (hab : ∀ a ∈ T, ∀ b ∈ T, om B a b = 0) {X Y : PS n}
    (hX : SuppIn T X) (hY : SuppIn T Y) (hX0 : coeff 0 X = 0) (hY0 : coeff 0 Y = 0) :
    wbr B 0 0 X Y = 0 := by
  ext c
  rw [coeff_wbr, map_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : coeff p.1 X = 0
  · simp [h1]
  by_cases h2 : coeff p.2 Y = 0
  · simp [h2]
  have hp1 : p.1 ≠ 0 := fun h => h1 (by rw [h, hX0])
  have hp2 : p.2 ≠ 0 := fun h => h2 (by rw [h, hY0])
  rw [hab _ (hX _ hp1 h1) _ (hY _ hp2 h2)]
  simp

section Abel
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma restr_coeff_zero {T' : Set (Fin n →₀ ℕ)} {F : PS n} (hF : coeff 0 F = 0) : coeff 0 (restr T' F) = 0 := by
  classical
  rw [coeff_restr]; split_ifs <;> simp [hF]

lemma restr_suppIn {T T' : Set (Fin n →₀ ℕ)} (hTT' : ∀ a ∈ T, a ∈ T' → a ∈ T') {F : PS n} (hF : SuppIn T F) :
    SuppIn (T ∩ T') (restr T' F) := by
  classical
  intro a ha hc
  rw [coeff_restr] at hc
  split_ifs at hc with h
  · exact ⟨hF a ha hc, h⟩
  · exact absurd rfl hc

include hB in
/-- **A8**: in an abelian `G_T`, the middle factor at `q` is the exponential of the restriction of the log. -/
theorem zeroPart_abel {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    (hab : ∀ a ∈ T, ∀ b ∈ T, om B a b = 0) {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) (q : Fin n → Γ) :
    (zeroPart B T hT q x).val = expG B (restr (Szero q T) (logG B x.val)) := by
  classical
  obtain ⟨h0, hs, he⟩ := log_exists hB hT hx
  set L := logG B x.val
  set Lp := restr (Spos q T) L
  set L0 := restr (Szero q T) L
  set Lm := restr (Sneg q T) L
  have hsplit : L = Lp + L0 + Lm := by
    ext a
    simp only [map_add, Lp, L0, Lm, coeff_restr, Spos, Szero, Sneg, Set.mem_setOf_eq]
    by_cases ha : a ∈ T
    · rcases lt_trichotomy (zval q a) 0 with h | h | h
      · simp [ha, h, h.ne, not_lt.2 h.le]
      · simp [ha, h]
      · simp [ha, h, h.ne', not_lt.2 h.le]
    · have : coeff a L = 0 := by
        by_contra hc
        by_cases ha0 : a = 0
        · exact hc (ha0 ▸ h0)
        · exact ha (hs a ha0 hc)
      simp [ha, this]
  have sub : ∀ (T' : Set (Fin n →₀ ℕ)), SuppIn (T ∩ T') (restr T' L) := fun T' =>
    restr_suppIn (fun _ _ h => h) hs
  have suppT : ∀ T', SuppIn T (restr T' L) := fun T' a ha hc => ((sub T') a ha hc).1
  have c0 : ∀ T', coeff 0 (restr T' L) = 0 := fun T' => restr_coeff_zero h0
  have hpm : expG B L = expG B Lp * expG B L0 * expG B Lm := by
    rw [hsplit, expG_add_of_br hB (by rw [map_add, c0, c0, add_zero]) (c0 _), expG_add_of_br hB (c0 _) (c0 _)]
    · exact wbr_eq_zero_of_supp hab (suppT _) (suppT _) (c0 _) (c0 _)
    · have hs' : SuppIn T (Lp + L0) := fun a ha hc => by
        rw [map_add] at hc
        by_cases h1 : coeff a Lp = 0
        · rw [h1, zero_add] at hc; exact suppT _ a ha hc
        · exact suppT _ a ha h1
      exact wbr_eq_zero_of_supp hab hs' (suppT _) (by rw [map_add, c0, c0, add_zero]) (c0 _)
  have mp : expU hB (hT.pos q) (c0 _) (fun a ha hc => (sub _ a ha hc).2) ∈ G B (Spos q T) (hT.pos q) :=
    expU_mem _ _ _ _
  have m0 : expU hB (hT.zero q) (c0 _) (fun a ha hc => (sub _ a ha hc).2) ∈ G B (Szero q T) (hT.zero q) :=
    expU_mem _ _ _ _
  have mm : expU hB (hT.neg q) (c0 _) (fun a ha hc => (sub _ a ha hc).2) ∈ G B (Sneg q T) (hT.neg q) :=
    expU_mem _ _ _ _
  have hxe : x = expU hB (hT.pos q) (c0 _) (fun a ha hc => (sub _ a ha hc).2) *
      expU hB (hT.zero q) (c0 _) (fun a ha hc => (sub _ a ha hc).2) *
      expU hB (hT.neg q) (c0 _) (fun a ha hc => (sub _ a ha hc).2) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, expU_val, expU_val, expU_val, ← hpm]
    exact he.symm
  have := zeroPart_eq hT hT0 q (g := x) ⟨m0, _, mp, _, mm, hxe⟩
  rw [this, expU_val]

end Abel

end QuiverMutation.Positivity
