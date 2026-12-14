import QuiverMutation.DyadicDecide.Basic
import QuiverMutation.E2E.A_TwoCert
import QuiverMutation.SelectSigns

/-!
# Dyadic decision procedure: the YES certificate (writeup page 3, step 3; DYAD2)

`wild_yes`: let `U = U(B, σ)` and `Φ = reflProd (U + Uᵀ) simple` (the Coxeter matrix `-U⁻¹Uᵀ`). Suppose
* the descent returned `V` with the conclusion of `DyadicDescent.SoundStmt` (`V` upper unitriangular, obtuse, and
  `Lᵀ V L = U` with every column `L e_k` a real root of `V + Vᵀ`);
* `sym V = V + Vᵀ` is connected (`isConnectedB`, Python `is_connected(sym(V))`);
* `charpoly Φ` has a real root `> 1` (the type check `'wild'` at the selected order);
* the sign test `lamTest` (Python `sign_test(selected, selected.lp)`) passes on the computed signs
  `sgnAt Φ (adj(XI − Φ)_{r,k})` of some row `r`.

Then `B` is mutation-acyclic. Proof: `Q = quiverOfGram V` is skew, upper labelled, connected, with
`companion Q = V` and `cartan Q = V + Vᵀ`, so `L` is a frame of `(U, Q)`; `coxeter Q` is conjugate to `Φ`, so the
root `> 1` makes `Q` wild; then the oracle `sgnAt` is exact at the Perron root of `Q` (`sgnAt_spec`), the computed
row is a nonzero left `ρ`-eigenrow of `Φ`, and the two-test criterion (`signTest_iff`, `two_test_mutationAcyclic`)
concludes.
-/

namespace QuiverMutation.Dyadic

open Matrix Frames

variable {n : ℕ}

/-- The Coxeter matrix `Φ = s₁ ⋯ sₙ = -U⁻¹Uᵀ` of an Euler matrix `U`. -/
abbrev phiU (U : Mat n) : Mat n := reflProd (U + Uᵀ) simple

/-- The computed signs of row `r` of `adj(ρI − Φ)`. -/
def rowSigns (U : Mat n) (r : Fin n) : Fin n → SignType :=
  fun k => Sel.sgnAt (phiU U) (Sel.adjEntry (LinAlg.adjC n (phiU U)).val r k)

lemma companion_quiverOfGram' {V : Mat n} (hV : IsUnitri V) : companion (quiverOfGram V) = V :=
  companion_quiverOfGram hV

lemma cartan_quiverOfGram {V : Mat n} (hV : IsUnitri V) (hob : ∀ i j, i < j → V i j ≤ 0) :
    cartan (quiverOfGram V) = V + Vᵀ := by
  rw [cartan_eq_companion_add (quiverOfGram_isSkew V) (quiverOfGram_upper hob), companion_quiverOfGram hV]

/-- Off the diagonal, `V + Vᵀ` and `quiverOfGram V` have the same support. -/
lemma support_sym {V : Mat n} (hV : IsUnitri V) (i j : Fin n) (hij : i ≠ j) :
    ((V + Vᵀ) i j ≠ 0 ↔ quiverOfGram V i j ≠ 0) := by
  simp only [add_apply, transpose_apply, quiverOfGram]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, hV.lower j i h, add_zero, neg_ne_zero]
  · rw [if_neg (not_lt_of_gt h), if_pos h, hV.lower i j h, zero_add]

lemma isConnected_of_sym {V : Mat n} (hV : IsUnitri V) (h : isConnectedB (V + Vᵀ) = true) :
    IsConnected (quiverOfGram V) := by
  have hsym : ∀ i j, (V + Vᵀ) i j ≠ 0 → (V + Vᵀ) j i ≠ 0 := fun i j h => by
    simpa [add_apply, transpose_apply, add_comm] using h
  exact isConnected_congr (fun i j hij => support_sym hV i j hij) ((isConnectedB_iff hsym).1 h)

/-- A real root `> 1` of `charpoly Φ`, with `Φ` conjugate to `coxeter Q`, makes `Q` wild. -/
lemma isWild_of_root {Q L U : Mat n} (hdet : IsUnit L.det) (hcox : coxeter Q * L = L * phiU U)
    {r : ℝ} (hr1 : 1 < r) (hr : (toReal (phiU U)).charpoly.IsRoot r) : IsWild Q := by
  have hcp : (coxeter Q).charpoly = (phiU U).charpoly := charpoly_eq_of_conj hdet hcox
  refine ⟨(r : ℂ), ?_, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hr1⟩
  have hR : (toReal (phiU U)).charpoly = (phiU U).charpoly.map (Int.castRingHom ℝ) := by
    rw [show toReal (phiU U) = (phiU U).map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map]
  rw [hR, Polynomial.IsRoot.def, Polynomial.eval_map] at hr
  unfold coxPoly
  rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_map]
  have : ((Polynomial.eval₂ (Int.castRingHom ℝ) r (phiU U).charpoly : ℝ) : ℂ) =
      Polynomial.eval₂ (Int.castRingHom ℂ) (r : ℂ) (phiU U).charpoly := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    push_cast; rfl
  rw [← this, hr, Complex.ofReal_zero]

/-- **The YES certificate of the wild branch.** -/
theorem wild_yes {B : Mat n} (hB : IsSkew B) (σ : Equiv.Perm (Fin n)) {V L : Mat n}
    (hV : IsUnitri V) (hob : ∀ i j, i < j → V i j ≤ 0) (hgram : Lᵀ * V * L = companionAt B σ)
    (hroots : ∀ k, IsRealRoot (V + Vᵀ) (L *ᵥ simple k)) (hconn : isConnectedB (V + Vᵀ) = true)
    (hroot : ∃ r : ℝ, 1 < r ∧ (toReal (phiU (companionAt B σ))).charpoly.IsRoot r)
    (r : Fin n) (hlam : E2E.A.lamTest (companionAt B σ) (rowSigns (companionAt B σ) r) = true) :
    MutationAcyclic B := by
  set U := companionAt B σ with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  set Q := quiverOfGram V with hQdef
  have hQs : IsSkew Q := quiverOfGram_isSkew V
  have hQup : UpperLabelled Q := quiverOfGram_upper hob
  have hCQ : companion Q = V := companion_quiverOfGram hV
  have hgram' : Lᵀ * companion Q * L = U := by rw [hCQ]; exact hgram
  have hroots' : ∀ k, IsRealRoot (cartan Q) (L *ᵥ simple k) := by
    rw [cartan_quiverOfGram hV hob]; exact hroots
  have hL : IsFrame U Q L := ⟨hgram', hroots'⟩
  have hQconn : IsConnected Q := isConnected_of_sym hV hconn
  have hcox := E2E.A.cox_of_gram hQs hQup hU hgram'
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri Q) hU hgram'
  obtain ⟨ρ0, hρ1, hρroot⟩ := hroot
  have hQwild : IsWild Q := isWild_of_root hdetL hcox hρ1 hρroot
  obtain ⟨sd⟩ := spectralData_nonempty hQs hQup hQconn hQwild
  -- the computed signs are exact
  set lp : Fin n → ℝ := fun k => adjugate (scalar (Fin n) sd.ρ - toReal (phiU U)) r k with hlpdef
  have hsig : ∀ k, rowSigns U r k = SignType.sign (lp k) := fun k => by
    simp only [rowSigns]
    rw [Sel.sgnAt_spec sd hgram' hU hcox, Sel.eval_adjEntry]
  simp only [E2E.A.lamTest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hlam
  obtain ⟨hnz, hst⟩ := hlam
  have hne : ∀ k, lp k ≠ 0 := fun k h0 => hnz k (by rw [hsig k, h0, sign_zero])
  have hn : 0 < n := pos_of_spectralData sd
  have hlp0 : lp ≠ 0 := fun h => hne ⟨0, hn⟩ (by rw [h]; rfl)
  have hdet : (scalar (Fin n) sd.ρ - toReal (phiU U)).det = 0 := by
    obtain ⟨-, -, hroot, -⟩ := seed_oracle_inputs sd hgram' hU hcox (q := 1) one_pos (t := sd.ρ) (pow_one _)
    rw [realPoly_berk, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
    exact hroot
  have hlp : ∀ x, lp ⬝ᵥ (toReal (phiU U) *ᵥ x) = sd.ρ * (lp ⬝ᵥ x) := CertStage.adj_row_eig hdet r
  have hεk : ∀ k, E2E.A.sgnOf (rowSigns U r k) = sgnZ (lp k) :=
    fun k => E2E.A.sgnOf_eq (hsig k) (hnz k)
  have hUform : (∀ k, lp k ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ StOk U (fun k => η * sgnZ (lp k)) := by
    refine ⟨hne, ?_⟩
    rcases hst with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      convert h using 2 with k; rw [hεk k, one_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      convert h using 2 with k; rw [hεk k, neg_one_mul]
  obtain ⟨-, η, hη, hst'⟩ := (signTest_iff hQs hQup sd hL hlp0 hlp).2 hUform
  exact two_test_mutationAcyclic hQs hQup hQconn hQwild sd hB hL hη hst'

end QuiverMutation.Dyadic
