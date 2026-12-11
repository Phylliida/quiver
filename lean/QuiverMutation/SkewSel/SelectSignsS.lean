import QuiverMutation.SkewSel.CapsS

/-!
# Exact Perron signs at an order, for skew-symmetrizable `B'`

At an order `o` of `B'` (`IsSymz d B'`), `Φ_o = coxeterAtS B' o` is an integer matrix computed from `B'` alone.
If `Φ_o` is integrally conjugate to `Φ = coxeter B⁰` (connected wild upper labelled `B⁰`), then:
* `seed_oracle_inputsS`: the hypotheses of the exact oracle hold for `Φ_o` at `ρ` (as `OracleData`, for any
  integer matrix conjugate to `Φ`);
* `perronSignS B' o r` (computable, no `d` needed) is the sign vector of a nonzero Perron vector of `o`:
  `U = D_o · companion(B'_o)`, so `U⁻ᵀ λ = D_o⁻¹ · companionInv(B'_o)ᵀ λ` has the signs of
  `companionInv(B'_o)ᵀ λ` for the first nonzero row `λ` of `adj(ρI − Φ_o)` (`perronSignS_spec`).
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ}

section Oracle

variable {B : Mat n} (sd : SpectralData B)

/-- **The inputs of `mkOracle`** for an integer matrix `A` integrally conjugate to `Φ`. -/
theorem seed_oracle_inputsS {L A : Mat n} (hdetL : IsUnit L.det) (hcox : coxeter B * L = L * A)
    {q : ℕ} (hq : 0 < q) {t : ℝ} (htq : t ^ q = sd.ρ) :
    (Exact.realPoly (LinAlg.berk n A)).Monic ∧
      (Exact.realPoly (LinAlg.berk n A)).natDegree = n ∧
      (Exact.realPoly (LinAlg.berk n A)).IsRoot sd.ρ ∧
      (∀ μ : ℂ, aeval μ (Exact.realPoly (LinAlg.berk n A)) = 0 → μ.re ≤ sd.ρ) ∧
      (∃ w : Fin n → ℝ, w ≠ 0 ∧ (A.map (algebraMap ℤ ℝ)) *ᵥ w = sd.ρ • w) ∧
      (1 : ℚ) ≤ rowS A ∧
      (∀ k, ∑ l, (|A k l| : ℝ) ≤ ((rowS A : ℚ) : ℝ)) ∧
      t < ((rowS A : ℚ) : ℝ) := by
  have hcp : (toReal A).charpoly = coxPoly ℝ B := by
    rw [← charpoly_toReal_coxeter, toReal, toReal, Matrix.charpoly_map, Matrix.charpoly_map,
      charpoly_eq_of_conj hdetL hcox]
  have hreal : Exact.realPoly (LinAlg.berk n A) = coxPoly ℝ B := by rw [realPoly_berk, hcp]
  set P := toReal L
  have hdetP : IsUnit P.det := by
    rw [show P.det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hQP : P⁻¹ * P = 1 := nonsing_inv_mul P hdetP
  have hconj : toReal (coxeter B) * P = P * toReal A := by
    have h := congrArg toReal hcox; rwa [toReal_mul, toReal_mul] at h
  set w := P⁻¹ *ᵥ sd.yp
  have hPw : P *ᵥ w = sd.yp := by simp only [w, mulVec_mulVec, mul_nonsing_inv P hdetP, one_mulVec]
  have hw : (A.map (algebraMap ℤ ℝ)) *ᵥ w = sd.ρ • w := by
    have hΦ : A.map (algebraMap ℤ ℝ) = toReal A := rfl
    have h2 : toReal A = P⁻¹ * toReal (coxeter B) * P := by
      calc toReal A = P⁻¹ * (P * toReal A) := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
        _ = P⁻¹ * toReal (coxeter B) * P := by rw [← hconj, Matrix.mul_assoc]
    rw [hΦ, h2, ← mulVec_mulVec, ← mulVec_mulVec, hPw, sd.yp_eig, mulVec_smul]
  have hw0 : w ≠ 0 := by
    intro h0
    have := hPw
    rw [h0, mulVec_zero] at this
    exact vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos this.symm
  have hρ1 := sd.one_lt
  have hρS : sd.ρ ≤ (rowS A : ℝ) - 1 := eig_le_rowS hw0 hw
  have ht1 : t ≤ sd.ρ := by
    rcases le_or_gt t 1 with h | h
    · linarith
    · calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ q := pow_le_pow_right₀ h.le hq
        _ = sd.ρ := htq
  refine ⟨?_, ?_, ?_, ?_, ⟨w, hw0, hw⟩, ?_, ?_, ?_⟩
  · rw [realPoly_berk]; exact Matrix.charpoly_monic _
  · rw [realPoly_berk]; simp [Matrix.charpoly_natDegree_eq_dim (toReal A)]
  · rw [hreal]; exact sd.isRoot
  · intro μ hμ
    rw [hreal] at hμ
    have hroot : (coxPoly ℂ B).IsRoot μ := by
      rw [← coxPoly_map_complex, IsRoot, eval_map]; exact hμ
    exact (Complex.re_le_norm μ).trans (sd.maximal μ hroot)
  · have : (1 : ℕ) ≤ rowS A := by unfold rowS; omega
    exact_mod_cast this
  · intro k; push_cast; linarith [rowsum_le_rowS A k]
  · push_cast; linarith

/-- `sgnAt` is exact for an integer matrix integrally conjugate to `Φ`. -/
theorem sgnAt_specS {L A : Mat n} (hdetL : IsUnit L.det) (hcox : coxeter B * L = L * A) (G : List ℤ) :
    Sel.sgnAt A G = SignType.sign (LP.eval sd.ρ G) := by
  obtain ⟨hmon, hdeg, hρ, hdom, ⟨w, hw0, hw⟩, hS1, hc, ht⟩ :=
    seed_oracle_inputsS sd hdetL hcox (q := 1) one_pos (t := sd.ρ) (pow_one _)
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  exact Exact.signOf_spec one_pos hmon hdeg hρ hdom hρ0 (pow_one _) _ hw0 hw hS1 hc le_rfl
    (by push_cast; exact hρ0.le) ht le_rfl G (M := 0) (by rw [pow_zero, one_mul])

end Oracle

/-- **The exact Perron signs at the order `o` of `B'`** (`r` is a default row). Computable from `B'`. -/
def perronSignS (B' : Mat n) (o : Equiv.Perm (Fin n)) (r : Fin n) (x : Fin n) : SignType :=
  Sel.sgnAt (coxeterAtS B' o) (Sel.zPoly (LinAlg.adjC n (coxeterAtS B' o)).val
    (companionInv (relabel o B')) (Sel.goodRow (coxeterAtS B' o) r) (o.symm x))

/-- **`perronSignS` is the sign vector of a nonzero Perron vector** of `o` for `ρ`, at any order whose
Coxeter matrix is integrally conjugate to `Φ = coxeter B⁰` for a connected wild acyclic `B⁰`. -/
theorem perronSignS_spec {B' : Mat n} (hB' : IsSymz d B') {B0 : Mat n} {d0 : Fin n → ℤ}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) {o : Equiv.Perm (Fin n)} {L : Mat n} (hdetL : IsUnit L.det)
    (hcox : coxeter B0 * L = L * coxeterAtS B' o) (r : Fin n) :
    ∃ z : Fin n → ℝ, IsPerronVecS d B' o sd.ρ z ∧ z ≠ 0 ∧
      ∀ x, perronSignS B' o r x = SignType.sign (z x) := by
  set c := coxeterAtS B' o with hcdef
  set U := companionAtS d B' o with hUdef
  have hsgn := sgnAt_specS sd hdetL hcox
  set M := scalar (Fin n) sd.ρ - toReal c
  -- the row
  obtain ⟨rp, ap, hap⟩ := exists_nonzero_rowS h0 hup hconn hwild sd hdetL hcox
  set rr := Sel.goodRow c r with hrdef
  have hr : ∃ a, adjugate M rr a ≠ 0 := by
    have hfind : ((List.finRange n).find? fun r =>
        (List.finRange n).any fun a => Sel.sgnAt c (Sel.adjEntry (LinAlg.adjC n c).val r a) != 0).isSome := by
      rw [List.find?_isSome]
      refine ⟨rp, List.mem_finRange _, ?_⟩
      rw [List.any_eq_true]
      refine ⟨ap, List.mem_finRange _, ?_⟩
      rw [hsgn, Sel.eval_adjEntry, bne_iff_ne, ne_eq, sign_eq_zero_iff]
      exact hap
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hfind
    have hrr : rr = r' := by rw [hrdef, Sel.goodRow, hr']; rfl
    have hp := List.find?_some hr'
    rw [List.any_eq_true] at hp
    obtain ⟨a, -, ha⟩ := hp
    rw [hsgn, Sel.eval_adjEntry, bne_iff_ne, ne_eq, sign_eq_zero_iff] at ha
    exact ⟨a, hrr ▸ ha⟩
  -- the left eigenvector `λ`
  set lam : Fin n → ℝ := fun a => adjugate M rr a
  obtain ⟨-, -, -, -, ⟨w, hw0, hw⟩, -⟩ :=
    seed_oracle_inputsS sd hdetL hcox (q := 1) one_pos (t := sd.ρ) (pow_one _)
  have hdet : M.det = 0 := CertStage.det_eq_zero_of_eig hw hw0
  have heig : ∀ v : Fin n → ℝ, lam ⬝ᵥ (toReal c *ᵥ v) = sd.ρ * (lam ⬝ᵥ v) :=
    fun v => CertStage.adj_row_eig hdet rr v
  -- `z = U⁻ᵀ λ = D⁻¹ Ciᵀ λ`
  set Ci := companionInv (relabel o B')
  have hCi : Ci * companion (relabel o B') = 1 := companionInv_mul _
  set zp : Fin n → ℝ := (toReal Ci)ᵀ *ᵥ lam
  have hdpos : ∀ i, (0 : ℝ) < d (o i) := fun i => by exact_mod_cast hB'.1 (o i)
  set zt : Fin n → ℝ := fun i => zp i / d (o i)
  have hUt : (toReal U)ᵀ *ᵥ zt = lam := by
    have hU : U = diagonal (d ∘ o) * companion (relabel o B') := by
      rw [hUdef, companionAtS, companionS_eq_diagonal_mul]
    have hdiag : (toReal (diagonal (d ∘ o)))ᵀ = diagonal (fun i => ((d (o i) : ℤ) : ℝ)) := by
      ext i j
      simp only [toReal, transpose_apply, Matrix.map_apply, diagonal_apply]
      split_ifs with hij hji hji
      · subst hij; simp
      · exact absurd hij.symm hji
      · exact absurd hji.symm hij
      · simp
    have hDz : (toReal (diagonal (d ∘ o)))ᵀ *ᵥ zt = zp := by
      rw [hdiag]
      funext i
      rw [mulVec_diagonal]
      simp only [zt]
      field_simp [(hdpos i).ne']
    rw [hU, toReal_mul, transpose_mul, ← mulVec_mulVec, hDz, mulVec_mulVec, ← transpose_mul,
      ← toReal_mul, hCi]
    simp [toReal]
  have hz : ∀ v : Fin n → ℝ, chiR U zt v = lam ⬝ᵥ v := by
    intro v
    simp only [chiR]
    rw [dotProduct_mulVec, ← mulVec_transpose, hUt]
  have hP := isPerronVec_of_chiS hB' o heig hz
  refine ⟨fun x => zt (o.symm x), hP, ?_, fun x => ?_⟩
  · intro h0
    obtain ⟨a, ha⟩ := hr
    apply ha
    have hzt : zt = 0 := by
      funext i
      have := congrFun h0 (o i)
      simpa using this
    have : lam = 0 := by rw [← hUt, hzt, mulVec_zero]
    exact congrFun this a
  · show Sel.sgnAt c _ = _
    rw [hsgn, Sel.eval_zPoly]
    have e : ∑ a, (Ci a (o.symm x) : ℝ) * adjugate (scalar (Fin n) sd.ρ - toReal c) rr a =
        zp (o.symm x) := by
      simp only [zp, mulVec, dotProduct, transpose_apply, toReal, Matrix.map_apply, lam, M]
      rfl
    rw [e]
    simp only [zt]
    have hd := hdpos (o.symm x)
    rcases lt_trichotomy (zp (o.symm x)) 0 with hn | h0 | hp
    · rw [sign_neg hn, sign_neg (div_neg_of_neg_of_pos hn hd)]
    · rw [h0, zero_div]
    · rw [sign_pos hp, sign_pos (div_pos hp hd)]

end QuiverMutation.SkewSel
