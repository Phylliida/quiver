import QuiverMutation.FiniteType.DynkinPD
import QuiverMutation.FiniteType.Connect
import QuiverMutation.UnitRad
import QuiverMutation.FPSTData.CartanInv

/-!
# Dynkin quivers are 2-finite; the Dynkin type is unique (FZFT, milestone M3)

* `twoFinite_of_posDef`: an acyclic quiver `Q₀` whose Cartan form is positive definite is 2-finite. At every
  seed the Gram matrix of the c-vectors (`cGram`) is an admissible companion (`cGram_admissible`), so
  `|b_ij| = |S_ij|`; it is positive definite (the c-vectors are linearly independent, `cvec_indep`), and a
  positive definite form with diagonal `2` has off-diagonal entries in `[-1, 1]`.
* `DynkinFamily.twoFinite`: the Dynkin quivers are 2-finite ([FZII, Thm 1.8 (iv) ⇒ (iii)] for quivers).
* `DynkinFamily.eq_of_mutEquiv`: mutation equivalent Dynkin quivers of the same rank have the same type,
  by the invariance of `det (cartan Q)` on acyclic quivers (`FPSTData.cartan_det_eq_of_mutEquiv`):
  `det = n + 1, 4, 9 − n` for `A_n, D_n, E_n`.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- On a positive definite form with diagonal `2`, off-diagonal entries are in `[-1, 1]`. -/
lemma abs_le_one_of_posDef {S : Mat n} (hsym : ∀ i j, S i j = S j i) (hdiag : ∀ i, S i i = 2)
    (hpd : PosDef S) (i j : Fin n) (hij : i ≠ j) : |S i j| ≤ 1 := by
  have hs : ∀ p q, simple p ⬝ᵥ (S *ᵥ simple q) = S p q := fun p q => by
    simp [simple, mulVec, dotProduct, Pi.single_apply]
  have key : ∀ e : ℤ, e * e = 1 → 0 < 4 + 2 * e * S i j := fun e he => by
    have hne : simple i + e • simple j ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [simple, hij] at this
    have h := hpd _ hne
    unfold bil at h
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, hs, hs, hs, hs, hdiag, hdiag, hsym j i] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [abs_le]; constructor <;> omega

/-- **Acyclic quivers with positive definite Cartan form are 2-finite.** -/
theorem twoFinite_of_posDef {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hpd : PosDef (cartan Q0)) : TwoFinite Q0 := by
  intro ks i j
  rw [← seedOf_B]
  obtain ⟨hdiag, habs, -⟩ := cGram_admissible hskew hup ks
  by_cases hij : i = j
  · subst hij
    have hB : IsSkew (seedOf Q0 ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
    have := hB i i; rw [show (seedOf Q0 ks).B i i = 0 by omega]; norm_num
  · have hsym : ∀ a b, cGram Q0 ks a b = cGram Q0 ks b a := fun a b => by
      simp only [cGram]; exact bil_comm (isCartanLike_cartan hskew) _ _
    have hpdS : PosDef (cGram Q0 ks) := fun x hx => by
      rw [bil_cGram]
      exact hpd _ fun h => hx (cvec_indep hskew hup ks x h)
    rw [← habs i j hij]
    exact abs_le_one_of_posDef hsym hdiag hpdS i j hij

/-- **The Dynkin quivers are 2-finite.** -/
theorem DynkinFamily.twoFinite {X : DynkinFamily} {n : ℕ} (hX : X.Valid n) : TwoFinite (X.quiver n) :=
  twoFinite_of_posDef (X.quiver_isSkew n) (X.quiver_upper n) (X.posDef_cartan hX)

lemma DynkinFamily.det_cartan {X : DynkinFamily} {n : ℕ} (hX : X.Valid n) :
    (cartan (X.quiver n)).det = match X with
      | .A => (n : ℤ) + 1
      | .D => 4
      | .E => 9 - (n : ℤ) := by
  cases X
  · exact FPSTData.det_cartan_dynA n
  · exact FPSTData.det_cartan_dynD n hX
  · rcases hX with rfl | rfl | rfl <;>
      simpa using FPSTData.det_cartan_dynE _ (by norm_num)

/-- **Uniqueness of the Dynkin type**: mutation equivalent Dynkin quivers have the same type. -/
theorem DynkinFamily.eq_of_mutEquiv {X Y : DynkinFamily} {n : ℕ} (hX : X.Valid n) (hY : Y.Valid n)
    (h : MutEquiv (X.quiver n) (Y.quiver n)) : X = Y := by
  have hdet := FPSTData.cartan_det_eq_of_mutEquiv (X.quiver_isSkew n) (X.quiver_upper n).isAcyclic
    (Y.quiver_isSkew n) (Y.quiver_upper n).isAcyclic h
  rw [X.det_cartan hX, Y.det_cartan hY] at hdet
  cases X <;> cases Y <;> simp only [DynkinFamily.Valid] at hX hY hdet ⊢ <;> omega

end FiniteType

end QuiverMutation
