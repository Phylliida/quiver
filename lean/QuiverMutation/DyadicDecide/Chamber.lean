import QuiverMutation.DyadicDecide.RootPerm
import QuiverMutation.UserImpl.Cap.CapMain
import QuiverMutation.AdjDescent.Slice
import QuiverMutation.SkewUG.AccDescS
import QuiverMutation.DyadicDescent.Spec

/-!
# A chamber of the descent from the cap setup (DYAD2)

`chamber_of_capSetup`: from the cap setup bundle `S` (for `U = U(B, σ)`) and a frame `w` of a section `k` of `S.B0`,
the frame vectors `±g_v = ±L⁻¹(ε₀ w e_v)` in the topological order `τ` of the section quiver form a chamber of the
descent (DYAD1's `Chamber U φ`) for every real covector `φ` positive on them.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

theorem chamber_of_capSetup {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : UserImpl.CapSetup B σ ψ)
    {k : Fin n → ℤ} {w : Mat n} (hk : IsSection S.B0 k) (hw : SecFrame S.B0 k w) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {φ : Fin n → ℝ} (hφ : ∀ v, 0 < ev φ (s • S.gvec w v)) :
    Nonempty (DyadicDescent.Chamber (companionAt B σ) φ) := by
  set U := companionAt B σ with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  set τ := Tuple.sort (secKey k) with hτ
  obtain ⟨⟨hW, hunit, hobt, -⟩, hQeq⟩ := SecFrame.sliceChamber S.hskew0 S.hup0 hk hw
  set Pw := colMat fun a => w *ᵥ simple (τ a) with hPw
  set A := companion S.B0 with hA
  set Q0 := quiverOfGram (Pwᵀ * A * Pw) with hQ0
  have hQs : IsSkew Q0 := quiverOfGram_isSkew _
  have hQup : UpperLabelled Q0 := quiverOfGram_upper hobt
  have hCQ : companion Q0 = Pwᵀ * A * Pw := companion_quiverOfGram hunit
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hee : S.ε0 * S.ε0 = 1 := S.ε0_mul_self
  set c : ℤ := s * S.ε0 with hc
  have hcc : c * c = 1 := by rw [hc]; linear_combination S.ε0 * S.ε0 * hss + hee
  set G := colMat fun a => s • S.gvec w (τ a) with hG
  have hGeq : G = c • (S.L⁻¹ * Pw) := by
    ext i a
    simp only [hG, hPw, colMat, of_apply, UserImpl.CapSetup.gvec, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.mul_apply, mulVec, dotProduct, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hLL : S.L * S.L⁻¹ = 1 := mul_nonsing_inv _ S.hdetL
  have hgram : S.Lᵀ * A * S.L = U := S.hgram
  have hGram : Gᵀ * U * G = companion Q0 := by
    rw [hCQ, hGeq, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hcc, one_smul,
      ← hgram, transpose_mul]
    calc Pwᵀ * S.L⁻¹ᵀ * (S.Lᵀ * A * S.L) * (S.L⁻¹ * Pw)
        = Pwᵀ * (S.L * S.L⁻¹)ᵀ * A * (S.L * S.L⁻¹) * Pw := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Pwᵀ * A * Pw := by rw [hLL]; simp
  have hdetG : IsUnit G.det := det_isUnit_of_gram hU (companion_isUnitri Q0) hGram
  have hGG : G * G⁻¹ = 1 := mul_nonsing_inv _ hdetG
  -- connectedness of the section quiver
  have hQrel : Q0 = relabel τ (secQ S.B0 k) := hQeq
  have hQconn : IsConnected Q0 := by
    rw [hQrel]
    refine isConnected_relabel (isConnected_congr (fun a b _ => ?_) S.hconn0) τ
    simp only [secQ]; split_ifs <;> simp
  -- the frame
  refine ⟨⟨Q0, hQs, hQup, hQconn, G⁻¹, ?_, fun j => ?_, fun v => ?_⟩⟩
  · rw [← hGram]
    calc G⁻¹ᵀ * (Gᵀ * U * G) * G⁻¹ = (G * G⁻¹)ᵀ * U * (G * G⁻¹) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = U := by rw [hGG]; simp
  · -- `G⁻¹ e_j = c ((N L e_j) ∘ τ)` with `N = w⁻¹`
    obtain ⟨N, hN, -, hwN⟩ := SkewUG.AccS.isW_inv (B := S.B0) hW
    have hroot0 : IsRealRoot (cartan S.B0) (N *ᵥ (S.L *ᵥ simple j)) := hN.isRealRoot (S.hL.2.1 j)
    set y : Vec n := (c • (N *ᵥ (S.L *ᵥ simple j))) ∘ τ with hy
    have hGy : G *ᵥ y = simple j := by
      have hsm : ∀ (M : Mat n) (x : Vec n), (c • M) *ᵥ x = c • (M *ᵥ x) := fun M x => by
        ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hGeq, hsm, ← mulVec_mulVec]
      have hPy : Pw *ᵥ y = c • (S.L *ᵥ simple j) := by
        have : Pw *ᵥ y = w *ᵥ (c • (N *ᵥ (S.L *ᵥ simple j))) := by
          rw [hPw, hy]
          ext i
          simp only [colMat, mulVec, dotProduct, of_apply, Function.comp_apply]
          rw [← Equiv.sum_comp τ (fun x => w i x * (c • (N *ᵥ (S.L *ᵥ simple j))) x)]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [simple, Pi.single_apply, mulVec, dotProduct]
        rw [this, mulVec_smul, mulVec_mulVec, hwN, one_mulVec]
      rw [hPy, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ S.hdetL, one_mulVec, smul_smul, hcc, one_smul]
    have hyroot : IsRealRoot (cartan Q0) y := by
      rw [hQrel, AdjDescent.cartan_relabel_secQ]
      apply isRealRoot_submatrix
      have hcl := isCartanLike_cartan S.hskew0
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hcc with h | h
      · rw [h, one_smul]; exact hroot0
      · rw [h, neg_one_smul]; exact hroot0.neg hcl
    have : G⁻¹ *ᵥ simple j = y := by rw [← hGy, mulVec_mulVec, nonsing_inv_mul _ hdetG, one_mulVec]
    rw [this]; exact hyroot
  · rw [Matrix.nonsing_inv_nonsing_inv _ hdetG, hG, colMat_mulVec_simple]
    exact hφ (τ v)

end QuiverMutation.Dyadic
