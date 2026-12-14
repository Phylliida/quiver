import QuiverMutation.DyadicDecide.HeightsPos
import QuiverMutation.UserImpl.Cap.CapSetup
import QuiverMutation.DominantLimit

/-!
# From Python's eigenrows to Sage's beacon (DYAD2)

At a transported order with `ExactOrder` data `e`: Python's rows `λ₊ = lpRow e`, `λ₋ = lmRow e` (with the relative
sign `ε`) are left eigenrows of `c = Φ` for `ρ`, `ρ⁻¹` (`lamP_eig`, `lamM_eig`), hence nonzero multiples of Sage's
echelonized eigenvectors.
-/

namespace QuiverMutation.Dyadic

open Matrix Polynomial

variable {n : ℕ}

lemma find?_finRange_lt {p : Fin n → Bool} {b : Fin n} (h : (List.finRange n).find? p = some b) :
    ∀ a, a < b → p a = false := by
  rw [List.find?_eq_some_iff_append] at h
  obtain ⟨-, as, bs, hl, has⟩ := h
  intro a ha
  have hmem : a ∈ List.finRange n := List.mem_finRange a
  have hpw := List.pairwise_lt_finRange n
  rw [hl] at hmem hpw
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  rcases List.mem_append.1 hmem with h | h
  · simpa using has a h
  · rcases List.mem_cons.1 h with rfl | h
    · exact absurd ha (lt_irrefl _)
    · exact absurd ha (not_lt.2 (hpw.2.1.1 a h).le)

lemma firstNZ_lt {U : Mat n} {P : Fin n → List ℤ} {i : Fin n} (h : firstNZ U P = some i) :
    ∀ j, j < i → sgnR U (P j) = 0 := by
  intro j hj
  have := find?_finRange_lt h j hj
  simpa using this

/-- Python's `λ₊` at `ρ`. -/
noncomputable def lamP (e : EO n) (ρ : ℝ) : Fin n → ℝ := fun k => LP.eval ρ (lpRow e k)

/-- Python's `λ₋` (with the relative sign) at `ρ`. -/
noncomputable def lamM (e : EO n) (ρ : ℝ) : Fin n → ℝ := fun k => LP.eval ρ (lmRow e k)

section Bridge

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
  (sd : SpectralData B0) {L : Mat n} {e : EO n} (hgram : Lᵀ * companion B0 * L = e.U) (hU : IsUnitri e.U)

include hskew hup hgram hU in
lemma det_rho : (scalar (Fin n) sd.ρ - toReal (phiU e.U)).det = 0 := by
  obtain ⟨-, -, hroot, -⟩ := seed_oracle_inputs sd hgram hU (coxP hskew hup hgram hU) (q := 1) one_pos
    (t := sd.ρ) (pow_one _)
  rw [realPoly_berk, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  exact hroot

include hskew hup hgram hU in
lemma det_rho_inv : (scalar (Fin n) sd.ρ⁻¹ - toReal (phiU e.U)).det = 0 := by
  have hcp := charpoly_phiU hskew hup hgram hU
  have hym0 : sd.ym ≠ 0 := vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos
  have := isRoot_of_realEig hym0 sd.ym_eig
  rw [charpoly_toReal_coxeter, ← hcp, Polynomial.IsRoot.def, Matrix.eval_charpoly] at this
  exact this

include hskew hup hgram hU in
lemma lamP_eig : lamP e sd.ρ ᵥ* toReal (phiU e.U) = sd.ρ • lamP e sd.ρ := by
  have h := CertStage.adj_row_eig (det_rho hskew hup sd hgram hU) e.rp
  funext x
  have hx := h (Pi.single x 1)
  simp only [mulVec_single, dotProduct_single, mul_one] at hx
  have e1 : lamP e sd.ρ = fun a => adjugate (scalar (Fin n) sd.ρ - toReal (phiU e.U)) e.rp a := by
    funext a; exact lp_eval sd _ _
  rw [e1]
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [← hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

include hskew hup hgram hU in
lemma lamM_eig : lamM e sd.ρ ᵥ* toReal (phiU e.U) = sd.ρ⁻¹ • lamM e sd.ρ := by
  have h := CertStage.adj_row_eig (det_rho_inv hskew hup sd hgram hU) e.rm
  set N := (LinAlg.adjC n (phiU e.U)).val.length - 1
  have e1 : lamM e sd.ρ = ((e.eps : ℝ) * sd.ρ ^ N) •
      fun a => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (phiU e.U)) e.rm a := by
    funext a; simp only [lamM, lmRow, Pi.smul_apply, smul_eq_mul]
    rw [lp_eval_scale, lm_eval sd]; ring
  rw [e1, smul_vecMul, smul_comm]
  congr 1
  funext x
  have hx := h (Pi.single x 1)
  simp only [mulVec_single, dotProduct_single, mul_one] at hx
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [← hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

end Bridge

end QuiverMutation.Dyadic
