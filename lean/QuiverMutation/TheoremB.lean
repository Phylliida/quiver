import QuiverMutation.Certexists
import QuiverMutation.SignStable
import QuiverMutation.Genericity
import QuiverMutation.ConnMut

/-!
# Theorem B (completeness of Algorithm 1), assuming Lemma `tau-shift`

Writeup Theorem `completeness`, in the corrected form of erratum E3: the idealized algorithm need
not terminate at orders that are not seed orders, so we prove that **some order succeeds**.

Let `B` be mutation equivalent to a connected wild upper labelled acyclic quiver `B⁰`. Then there is
an order `σ` of the vertices of `B` such that, with `U = U(B, σ)` and `c = c_U`:
* `c` has the Coxeter polynomial of `B⁰` (so `Spectral` returns `wild`);
* for every choice of left eigenvectors `λ_±` of `c` for `ρ^{±1}` normalized as in `Spectral`,
  `λ₋` has no zero entry and passes the sign test;
* for every set `S` of `n + 1` positive rationals there is `s ∈ S` such that every run of
  `Descent(U, sλ₊ + s⁻¹λ₋)` terminates, and every terminal basis has a triangular Gram matrix with
  connected quiver, at which `Certify` succeeds (the data required by Theorem A).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma ev_neg_fun (ψ : Fin n → ℝ) (v : Vec n) : ev (-ψ) v = -ev ψ v := by
  simp [ev, Finset.sum_neg_distrib]

lemma normPos_neg_fun (ψ : Fin n → ℝ) (v : Vec n) : normPos (-ψ) (-v) = -normPos ψ v := by
  unfold normPos
  rw [ev_neg_fun, ev_neg, neg_neg]
  split_ifs <;> simp

/-- Negating the functional negates the descent. -/
lemma dstep_neg {S : Mat n} {ψ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} (h : DStep S ψ Γ Γ') :
    DStep S (-ψ) (fun i => -Γ i) (fun i => -Γ' i) := by
  cases h with
  | step i j hij hα hdec =>
    have hb : bil S (-Γ i) (-Γ j) = bil S (Γ i) (Γ j) := by
      simp [bil, mulVec_neg, dotProduct_neg]
    have e : (fun l => -Function.update Γ i (normPos ψ (Γ i - bil S (Γ i) (Γ j) • Γ j)) l) =
        Function.update (fun l => -Γ l) i
          (normPos (-ψ) (-Γ i - bil S (-Γ i) (-Γ j) • -Γ j)) := by
      ext1 l
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self, Function.update_self, hb,
          show -Γ l - bil S (Γ l) (Γ j) • -Γ j = -(Γ l - bil S (Γ l) (Γ j) • Γ j) by
            rw [smul_neg]; abel, normPos_neg_fun]
      · simp [Function.update_of_ne hl]
    rw [e]
    refine .step _ i j hij (by rw [hb]; exact hα) ?_
    simp only [hb, ev_neg_fun, ev_neg, neg_neg]
    exact hdec

lemma rho_le_of_coxPoly_eq {B B' : Mat n} (h : coxPoly ℂ B = coxPoly ℂ B') (sd : SpectralData B)
    (sd' : SpectralData B') : sd.ρ ≤ sd'.ρ := by
  have hroot : (coxPoly ℂ B').IsRoot (sd.ρ : ℂ) := by
    rw [← h, ← coxPoly_map_complex, Polynomial.IsRoot.def, Polynomial.eval_map]
    rw [show (sd.ρ : ℂ) = Complex.ofRealHom sd.ρ from rfl, Polynomial.eval₂_at_apply,
      sd.isRoot.eq_zero, map_zero]
  have := sd'.maximal _ hroot
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [sd.one_lt])] at this

lemma rho_eq_of_coxPoly_eq {B B' : Mat n} (h : coxPoly ℂ B = coxPoly ℂ B') (sd : SpectralData B)
    (sd' : SpectralData B') : sd.ρ = sd'.ρ :=
  le_antisymm (rho_le_of_coxPoly_eq h sd sd') (rho_le_of_coxPoly_eq h.symm sd' sd)

/-- Conjugate integer matrices have the same characteristic polynomial. -/
lemma charpoly_eq_of_conj {X Y P : Mat n} (hP : IsUnit P.det) (h : X * P = P * Y) :
    X.charpoly = Y.charpoly := by
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have hX : X = P * (Y * P⁻¹) := by
    calc X = X * (P * P⁻¹) := by rw [hPP, Matrix.mul_one]
      _ = P * (Y * P⁻¹) := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  rw [hX, Matrix.charpoly_mul_comm, Matrix.mul_assoc, nonsing_inv_mul P hP, Matrix.mul_one]

lemma coxPoly_eq_of_charpoly {B B' : Mat n} (h : (coxeter B).charpoly = (coxeter B').charpoly)
    (R : Type*) [CommRing R] : coxPoly R B = coxPoly R B' := by
  simp only [coxPoly, h]

lemma isWild_of_coxPoly_eq {B B' : Mat n} (h : coxPoly ℂ B = coxPoly ℂ B') (hw : IsWild B) :
    IsWild B' := by
  obtain ⟨μ, hμ, h1⟩ := hw; exact ⟨μ, h ▸ hμ, h1⟩

lemma det_isUnit_of_gram {L V W : Mat n} (hV : IsUnitri V) (hW : IsUnitri W)
    (h : Lᵀ * V * L = W) : IsUnit L.det := by
  have h1 : W.det = 1 := det_eq_one_of_unitri hW
  rw [← h, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hV, mul_one] at h1
  exact IsUnit.of_mul_eq_one _ h1


/-- The Euler Gram matrix of a family in a given order. -/
def gramOf (U : Mat n) (Γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)) : Mat n :=
  (colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)

/-- `Certify` succeeds for the basis `Γ` (in the order `π`) at the order `σ` of `B`: the data
required by Theorem A. -/
def CertifyOK (B : Mat n) (σ π : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n) : Prop :=
  ∃ (m g' : ℤ) (r : Fin n → Vec n), (g' = 1 ∨ g' = -1) ∧
    (∀ k, colMat (Γ ∘ π) *ᵥ r k = g' • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) ∧
    (∀ k, r k ≠ 0) ∧ (∀ k, Nonneg (r k) ∨ Nonpos (r k)) ∧
    StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1)

lemma isWgen_of_list {S : Mat n} {gs : Fin n → Vec n} (L : List (Fin n)) :
    IsWgen S gs ((L.map fun a => reflMat S (gs a)).prod) := by
  induction L with
  | nil => exact .one
  | cons a L ih => simpa using IsWgen.mul a ih

lemma gramOf_neg (U : Mat n) (Γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)) :
    gramOf U (fun i => -Γ i) π = gramOf U Γ π := by
  have : colMat ((fun i => -Γ i) ∘ π) = -colMat (Γ ∘ π) := by ext; simp [colMat]
  simp [gramOf, this]

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

include D in
/-- **Theorem B** (writeup Theorem `completeness`, wild case, in the form of erratum E3; uses the
flagged axiom `tauShift`). -/
theorem theoremB {B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) (sd : SpectralData B0) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
      ∀ (lp lm x0 : Fin n → ℝ),
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
          sd.ρ * (lp ⬝ᵥ x)) →
        (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
          sd.ρ⁻¹ * (lm ⬝ᵥ x)) →
        (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B σ) x0 z) → 0 < chiR (companionAt B σ) x0 x0 →
        (∀ k, lm k ≠ 0) ∧
        (∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk (companionAt B σ) (fun k => g * sgnZ (lm k))) ∧
        ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
          (∀ chain : ℕ → (Fin n → Vec n),
            chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
            ¬ ∀ k, DStep (companionAt B σ + (companionAt B σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
              (chain k) (chain (k + 1))) ∧
          ∀ Γ, Relation.ReflTransGen
              (DStep (companionAt B σ + (companionAt B σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
              (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ →
            (∀ Γ', ¬ DStep (companionAt B σ + (companionAt B σ)ᵀ)
              ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ Γ') →
            ∃ π' : Equiv.Perm (Fin n), IsUnitri (gramOf (companionAt B σ) Γ π') ∧
              (∀ a b, a < b → gramOf (companionAt B σ) Γ π' a b ≤ 0) ∧
              IsConnected (quiverOfGram (gramOf (companionAt B σ) Γ π')) ∧
              CertifyOK B σ π' Γ := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd⟩⟩
  -- a sign-stable seed and its seed order
  obtain ⟨ks1, π1, hB1, hsign⟩ := D.signstable hskew0 hup0 hconn0 hwild0 sd i0 ks
  set t := seedOf B0 ks1
  have htB : t.B = relabel (π1.trans π) B := by
    rw [hB1, seedOf_B, hks, relabel_relabel]
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hskew0 hup0 ks1
  set σ := σ0.trans (π1.trans π)
  have hU : companionAt t.B σ0 = companionAt B σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B σ
  set w : Fin n → Vec n := fun a => t.cvec (σ0 a)
  set L := colMat w
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion B0 * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hskew0 hup0 hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri B0) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B0).charpoly :=
    (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨σ, hcharp, fun lp lm x0 hlp hlm hx0 hpos => ?_⟩
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    D.transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have hκm : κm ≠ 0 := fun h => by rw [h, mul_zero] at hκ; exact lt_irrefl _ hκ
  have hLe : ∀ k, toReal L *ᵥ (Pi.single k 1 : Fin n → ℝ) = vR (w k) := by
    intro k
    rw [show (Pi.single k 1 : Fin n → ℝ) = vR (simple k) by
      ext j; simp [vR, simple, Pi.single_apply], toReal_mulVec, colMat_mulVec_simple]
  have hlmk : ∀ k, lm k = -κm * ev (qF sd) (w k) := by
    intro k
    have := hlm' (Pi.single k 1)
    rw [dotProduct_single, mul_one, hLe] at this
    rw [this, ev_eq_dotProduct, qF, neg_dotProduct]; ring
  have hq0 : ∀ k, ev (qF sd) (w k) ≠ 0 :=
    fun k => D.ev_qF_ne_zero hskew0 hup0 hconn0 hwild0 sd i0 (hroot0 k)
  have hlm0 : ∀ k, lm k ≠ 0 := fun k => by
    rw [hlmk]; exact mul_ne_zero (neg_ne_zero.2 hκm) (hq0 k)
  -- the sign test
  have hεq : ∀ k, (if Nonneg (w k) then (1 : ℤ) else -1) = sgnZ (ev (qF sd) (w k)) := by
    intro k
    have := hsign (σ0 k)
    by_cases h : Nonneg (w k)
    · rw [if_pos h]
      have hq : 0 < ev (qF sd) (w k) := this.1 h
      simp only [sgnZ, if_pos hq]
    · rw [if_neg h]; simp only [sgnZ]; rw [if_neg (fun h' => h (this.2 h'))]
  have hgsq : sgnZ (-κm) * sgnZ (-κm) = 1 := by
    rcases sgnZ_pm (-κm) with h | h <;> rw [h] <;> norm_num
  have hstok : StOk U (fun k => sgnZ (-κm) * sgnZ (lm k)) := by
    have : (fun k => sgnZ (-κm) * sgnZ (lm k)) = fun k => if Nonneg (w k) then 1 else -1 := by
      funext k
      rw [hlmk, sgnZ_mul (neg_ne_zero.2 hκm) (hq0 k), ← mul_assoc, hgsq, one_mul, hεq]
    rw [this, ← hU]; exact hst0
  refine ⟨hlm0, ⟨sgnZ (-κm), sgnZ_pm _, hstok⟩, fun S hS hSpos => ?_⟩
  -- a generic value of `s`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  obtain ⟨s, hsS, hsgen⟩ := D.exists_generic_s hskew0 hup0 sd hA S hS hSpos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  obtain ⟨hu, hψ⟩ := transport_axis sd hκ hlp' hlm' hs0
  have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
    simp only [A]; field_simp
  rw [huA] at hu hψ
  refine ⟨s, hsS, ?_⟩
  set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
  set u := A / (s : ℝ) ^ 2
  have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd u) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
  have hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a) := fun a => by
    rw [colMat_mulVec_simple]; exact hroot0 a
  have hgenL : ∀ k, IsWgen (cartan B0) (fun a => L *ᵥ simple a) (reflMat (cartan B0) (simple k)) := by
    intro k
    obtain ⟨l, hl⟩ := hgen0 k
    rw [hl]
    have : (fun a => L *ᵥ simple a) = fun a => t.cvec (σ0 a) := by
      funext a; exact colMat_mulVec_simple w a
    rw [this]; exact isWgen_of_list l
  have hφgen := D.phiU_generic hskew0 hup0 hconn0 hwild0 sd hu i0 hsgen
  have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
    intro a; rw [hψv]
    exact mul_ne_zero (mul_ne_zero hs0.ne' hκp) (hφgen _ (hroots a))
  -- the final step: certificates at the output
  have hfinish : ∀ (Γ : Fin n → Vec n) (π' : Equiv.Perm (Fin n)),
      IsUnitri (gramOf U Γ π') → (∀ a b, a < b → gramOf U Γ π' a b ≤ 0) →
      (∃ (ks' : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
        mutateSeq ks' B0 = relabel π0 (quiverOfGram (gramOf U Γ π'))) →
      IsConnected (quiverOfGram (gramOf U Γ π')) ∧ CertifyOK B σ π' Γ := by
    intro Γ π' hG1 hG2 ⟨ks', π0, hmut⟩
    set G := gramOf U Γ π'
    have hconnQ : IsConnected (quiverOfGram G) := isConnected_of_mutateSeq_eq hconn0 hmut
    have hQskew := quiverOfGram_isSkew G
    have hQup := quiverOfGram_upper hG2
    have hcoxQ : reflProd (U + Uᵀ) simple * colMat (Γ ∘ π') =
        colMat (Γ ∘ π') * coxeter (quiverOfGram G) := by
      have := coxeter_conj_of_gram hUunit hG1 rfl
      rwa [coxeter, cartan_eq_companion_add hQskew hQup, companion_quiverOfGram hG1]
    have hdetP := det_isUnit_of_gram hUunit hG1 rfl
    have hcpQ : (coxeter (quiverOfGram G)).charpoly = (coxeter B0).charpoly := by
      rw [← charpoly_eq_of_conj hdetP hcoxQ, hcharp]
    have hpolyQ : coxPoly ℂ B0 = coxPoly ℂ (quiverOfGram G) :=
      coxPoly_eq_of_charpoly hcpQ.symm ℂ
    have hwildQ := isWild_of_coxPoly_eq hpolyQ hwild0
    obtain ⟨sdQ⟩ := spectralData_nonempty hQskew hQup hconnQ hwildQ
    have hρ : sd.ρ = sdQ.ρ := rho_eq_of_coxPoly_eq hpolyQ sd sdQ
    refine ⟨hconnQ, ?_⟩
    exact certexists_minus σ π' rfl hG1 hG2 hconnQ hwildQ sdQ (lam := lm)
      (fun x => by rw [hlm x, hρ]) hlm0 (sgnZ_pm _) hstok
  rcases lt_or_gt_of_ne hκp with hneg | hposκ
  · -- `η < 0`: run the descent for `-ψ` and negate
    have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd u) (L *ᵥ v) := by
      intro v; rw [ev_neg_fun, hψv]; ring
    obtain ⟨hterm, hout⟩ := D.prop_descent hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL (η := -((s : ℝ) * κp)) (by nlinarith) hu hsgen hψ'
    have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
      funext a
      unfold normPos
      rw [ev_neg_fun]
      rcases lt_or_gt_of_ne (hψe a) with h | h
      · rw [if_pos h, if_neg (by linarith), neg_neg]
      · rw [if_neg (by linarith), if_pos (by linarith)]
    refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hΓterm => ?_⟩
    · refine hterm (fun k i => -chain k i) ?_ (fun k => dstep_neg (hchain k))
      rw [← hΓ0]; funext a; simp [h0]
    · have hreach' : Relation.ReflTransGen (DStep (U + Uᵀ) (-ψ))
          (fun a => normPos (-ψ) (simple a)) (fun i => -Γ i) := by
        rw [← hΓ0]
        clear hΓterm
        induction hreach with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (dstep_neg hstep)
      have hterm' : ∀ Γ', ¬ DStep (U + Uᵀ) (-ψ) (fun i => -Γ i) Γ' := by
        intro Γ' h
        have := dstep_neg h
        simp only [neg_neg] at this
        exact hΓterm _ this
      obtain ⟨π', hG1, hG2, hmut⟩ := hout _ hreach' hterm'
      rw [show (colMat ((fun i => -Γ i) ∘ π'))ᵀ * U * colMat ((fun i => -Γ i) ∘ π') =
        gramOf U Γ π' from gramOf_neg U Γ π'] at hG1 hG2 hmut
      exact ⟨π', hG1, hG2, hfinish Γ π' hG1 hG2 hmut⟩
  · obtain ⟨hterm, hout⟩ := D.prop_descent hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL (η := (s : ℝ) * κp) (mul_pos hs0 hposκ) hu hsgen hψv
    refine ⟨hterm, fun Γ hreach hΓterm => ?_⟩
    obtain ⟨π', hG1, hG2, hmut⟩ := hout Γ hreach hΓterm
    exact ⟨π', hG1, hG2, hfinish Γ π' hG1 hG2 hmut⟩

end DerivedModel

end QuiverMutation
