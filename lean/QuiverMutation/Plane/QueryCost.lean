import QuiverMutation.Plane.Poly

/-! # Individual sign evaluation costs

The existing `Exact.signCost` model charges the real-root sign test given its
coefficient list. This does *not* charge constructing matrices, forming the
query list, or producing a bounded argument vector. Those are separate costs.
-/
namespace QuiverMutation.Plane
open Matrix Dyadic Exact
variable {n : ℕ}

def costedSign (U : Mat n) (a : Fin n) (v : Vec n) : Costed SignType :=
  let S := (rowS (Dyadic.phiU U) : ℚ)
  ⟨oracle U a v, Exact.signCost n 1 S 0 S (1*n-1) (queryPoly U a v)⟩

@[simp] theorem costedSign_val (U : Mat n) (a : Fin n) (v : Vec n) :
    (costedSign U a v).val = oracle U a v := rfl

/-- `w` bounds argument bit length, not the magnitude of a coordinate. -/
def signPoly (n s w : ℕ) :=
  SelC.sigB n (n*(n*n)) (1*n-1) (SelC.aS n s) (w + normExp n s)

theorem costedSign_poly (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n)
    {x : Vec n} {w : ℕ} (hx : ∀ i, |x i| ≤ ((2^w : ℕ):ℤ)) :
    (costedSign (companionAt B σ) a x).cost ≤ signPoly n (maxAbs B).size w := by
  let U := companionAt B σ
  let S := rowS (Dyadic.phiU U)
  have hS : (1:ℚ) ≤ S := by exact_mod_cast (show 1 ≤ S by unfold S rowS; omega)
  have hu := DecideW.abs_companionAt_le B σ
  have hb := SelC.betaW_le_two_pow B
  have hS' : S ≤ 2 ^ SelC.aS n (maxAbs B).size :=
    (DecideW.rowS_Phi_le hu).trans (SelC.Sb_le_two_pow hb)
  obtain ⟨hl,hn⟩ := query_bounds U a x hx
  have hN : 2^w * totalNorm (heightPoly U a) ≤ 2 ^ (w + normExp n (maxAbs B).size) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ (totalNorm_le hu hb a)
  rw [← Nat.cast_mul] at hn
  refine (Exact.signCost_le n 1 (1*n-1) _ hS (by linarith : (0:ℚ) ≤ S)
    (hl.trans (row_bounds hu a).1) hn).trans ?_
  exact SelC.signCostB_le_sigB _ _ _ hS' hN

/-- The polynomial applies in particular to signs of all accepted stored columns. -/
theorem stored_sign_poly (B : Mat n) (σ : Equiv.Perm (Fin n)) (a i : Fin n)
    {b : Basis n} (h : inBox (box n (maxAbs B)) b = true) :
    (costedSign (companionAt B σ) a (b.X i)).cost ≤
      signPoly n (maxAbs B).size (boxExp n (maxAbs B).size) := by
  simp only [inBox, decide_eq_true_eq] at h
  apply costedSign_poly
  intro j
  exact (h i j).trans (Int.ofNat_le.mpr (box_le _ _))

end QuiverMutation.Plane
