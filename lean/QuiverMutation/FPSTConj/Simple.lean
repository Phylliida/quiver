import QuiverMutation.FPSTConj.LemmaE

/-!
# The `ADE` divide quivers of `FPSTData` are quivers of scannable divides

Corollaries of Lemmas A, D, E: the matrices used by FPC's `FPSTData.IsSimpleDivideQuiver` (and hence in
`FPSTData.fpst_main_simple`, the Main Conjecture for simple singularities) are the quivers `Q(D)` (FPST Def. 4.2) of
the scannable divides `chain` (`A_n`), `dDiv` (`D_n`) and the seven `E`-type divides, up to relabelling and global
reversal (FPST Def. 4.1).
-/

namespace QuiverMutation.FPSTConj

open FPSTData

/-- `D_n` divides whose line cuts a region satisfy `IsSimpleDivideQuiver (D n)`. -/
theorem dDiv_isSimpleDivideQuiver {K : ℕ} {EL ER : Bool} {j : ℕ} (hj : j ≤ K) (hreg : 1 ≤ EL.toNat + j)
    (hreg' : j + 1 ≤ K + ER.toNat) :
    IsSimpleDivideQuiver (.D (DDiv.nD K EL ER))
      ((dDiv K EL ER j).quiver.submatrix (DDiv.equivD K EL ER j hj hreg hreg')
        (DDiv.equivD K EL ER j hj hreg hreg') : Mat (DDiv.nD K EL ER)) := by
  have h0 := Chain.toNat_le EL
  have h1 := Chain.toNat_le ER
  refine ⟨rfl, by unfold DDiv.nD; omega, 1, Or.inl ⟨EL.toNat + 2 * j - 1, by unfold DDiv.nD; omega, ?_⟩⟩
  rw [DDiv.quiver_eq hj hreg hreg', relabel_one]
  ext a b
  simp only [dq, dqN, DDiv.nD]
  congr 1

/-- Right-tails `D_n` divides satisfy `IsSimpleDivideQuiver (D n)`. -/
theorem dDiv_tailsR_isSimpleDivideQuiver {K : ℕ} {EL : Bool} (hK : 1 ≤ K) :
    IsSimpleDivideQuiver (.D (DDiv.nD K EL false))
      ((dDiv K EL false K).quiver.submatrix (DDiv.equivR K EL hK) (DDiv.equivR K EL hK) :
        Mat (DDiv.nD K EL false)) := by
  refine ⟨rfl, by unfold DDiv.nD; omega, 1, Or.inr ?_⟩
  rw [DDiv.quiver_eq_tailsR hK, relabel_one]

/-- Left-tails `D_n` divides: the reversed quiver satisfies `IsSimpleDivideQuiver (D n)` (FPST quivers are
defined up to global reversal). -/
theorem dDiv_tailsL_isSimpleDivideQuiver {K : ℕ} {ER : Bool} (hK : 1 ≤ K) :
    IsSimpleDivideQuiver (.D (DDiv.nD K false ER))
      (-(dDiv K false ER 0).quiver.submatrix (DDiv.equivL K ER hK) (DDiv.equivL K ER hK) :
        Mat (DDiv.nD K false ER)) := by
  refine ⟨rfl, by unfold DDiv.nD; omega, 1, Or.inr ?_⟩
  rw [DDiv.quiver_eq_tailsL hK, neg_neg, relabel_one]

end QuiverMutation.FPSTConj
