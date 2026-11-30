import QuiverMutation.Tang.Q6Shared
import QuiverMutation.Tang.InstanceS

/-!
# The slim instance with two shared triangles (size reduction, trim T2, milestone 3)

`docs/size-reduction/TRIM.md`, §T2 and the Lean plan (`InstanceT`, part 1). The instance of
`Tang/InstanceS.lean` with the two shared triangles of `Tang/UnfreezeShared.lean` and
`Tang/Q6Shared.lean` instead of two triangles per frozen index:

* the explicit computable numbering `eTTg m : I7S2 (Fin m × Bool) V4 (PG m) ≃ Fin (NTTof m)`
  (from `finSumFinEquiv`, `finProdFinEquiv`, `finTwoEquiv.symm` only),
  **`NTTof_eq : NTTof m = 38 m + 34`**;
* the anchor scale `QT rels = K* + 2 (2 mT + 4) + 1`, just above the range of the frozen scales `pT`
  (`QT_gt`, `pT_ne_QT`);
* `quiverOfS2 rels d : Mat (NTS2 rels)` (computable), `quiverOfS2_skew`, and
  **`isTrivial_iff_mutEquivS2`**: `u = 1` in the presented group iff `quiverOfS2 rels (XT rels)` and
  `quiverOfS2 rels (YT rels u)` are mutation equivalent;
* sizes: `⟨a | ⟩` `262` (slim `352`, full `1160`), `S₃` `1250` (slim `1652`, full `19100`).
-/

namespace Tang

open QuiverMutation Matrix

/-! ### The numbering, with `m` as an argument -/

/-- The final index type with two shared triangles. -/
abbrev I7S2 (K R P : Type*) := I6S K R P ⊕ Anc

/-- The six anchor vertices. -/
def eAnc : Anc ≃ Fin (2 * 3) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv

section Numbering

variable (m : ℕ)

/-- The size of the slim quiver with two shared triangles, for `m` normals (the literal arithmetic
expression of `eTTg`'s type): main component, slim gadgets, frozen indices, anchors. -/
def NTTof : ℕ := ((m * 2 * 2 + (m * 2 * (2 * 2) + 6) * 4) + (m * 2 + 2 * 2)) + 2 * 3

/-- **The size**: `38 m + 34`. -/
theorem NTTof_eq : NTTof m = 38 * m + 34 := by unfold NTTof; ring

/-- The numbering `I7S2 (Fin m × Bool) V4 (PG m) ≃ Fin (NTTof m)` (computable, `O(1)`
arithmetic). -/
def eTTg : I7S2 (Fin m × Bool) V4 (PG m) ≃ Fin (NTTof m) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr ((Equiv.sumCongr (eKpTm m) (eGadSm m)).trans finSumFinEquiv)
      (eFrTm m)).trans finSumFinEquiv)
    eAnc).trans finSumFinEquiv

end Numbering

/-! ### The instance of a presentation -/

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- The anchor scale: the integer just above the range `[Pb, Pb + 2 mT + 4)` of the frozen
scales. -/
def QT : ℕ := Kstar (ET rels) + 2 * (2 * mT rels + 4) + 1

theorem QT_gt : Kstar (ET rels) < QT rels := by unfold QT; omega

theorem pT_ne_QT (f : Fr (KT rels) V4) : pT rels f ≠ QT rels := by
  have := idxFr_lt rels f
  simp only [pT, QT]
  omega

/-- The size of the instance. -/
def NTS2 : ℕ := NTTof (mT rels)

theorem NTS2_eq : NTS2 rels = 38 * mT rels + 34 := NTTof_eq _

/-- The numbering of the instance. -/
def eTS2 : I7S2 (KT rels) V4 (PT rels) ≃ Fin (NTS2 rels) := eTTg (mT rels)

/-- The quiver of the instance with data rows `d` (computable). -/
def quiverOfS2 (d : V4 → KT rels → ℤ) : Mat (NTS2 rels) :=
  Matrix.reindex (eTS2 rels) (eTS2 rels) (M7S2 (slimT rels) (ET rels) (pT rels) (QT rels) d)

theorem quiverOfS2_skew (d : V4 → KT rels → ℤ) : IsSkew (quiverOfS2 rels d) := by
  intro i j
  have hE := ehyp_Emat (vT rels) (frameHyp_vT rels)
  have h6 : GIsSkew (M6S (slimT rels) (ET rels) d) := fun x y => M6_skew hE.skew d _ _
  simp only [quiverOfS2, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact attach2_skew (scale_skew h6 (pT rels)) _ _ _ _

/-- **Tang's reduction with slim gadgets and two shared triangles** for the presentation `rels`. -/
theorem isTrivial_iff_mutEquivS2 (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfS2 rels (XT rels)) (quiverOfS2 rels (YT rels u)) := by
  have hv := frameHyp_vT rels
  have hf := frame_iff (vT rels) hv (LT rels u) (Lam (adj2 (wmat (commW u))) 1)
    (LT_mul_inv rels u) (LT_inv_mul rels u)
  have hr := rowOrbit_iff_mutEquivS2_Kstar (slimT rels) (ehyp_Emat (vT rels) hv)
    (phyp_pT rels).inj (phyp_pT rels).big (QT_gt rels) (pT_ne_QT rels) (eTS2 rels)
    (XT rels) (YT rels u)
  rw [isTrivial_iff_refl rels u, ← hf, Dmat_eq_Dof (vT rels) hv]
  exact hr

/-! ### Sizes -/

/-- `⟨a | ⟩`: `262` vertices (slim `352`, full `1160`). -/
example : NTS2 ([] : List (WordProblem.Word 1)) = 262 := rfl

/-- `S₃ = ⟨a, b | a², b², (ab)³⟩`: `1250` vertices (slim `1652`, full `19100`). -/
example : NTS2 s3Rels = 1250 := rfl

/- `(262, 352, 1160)` -/
#eval (NTS2 ([] : List (WordProblem.Word 1)), NTS ([] : List (WordProblem.Word 1)),
  NT ([] : List (WordProblem.Word 1)))
/- `(1250, 1652, 19100)` -/
#eval (NTS2 s3Rels, NTS s3Rels, NT s3Rels)

end Tang

/-
Smoke test (`lean/scratch-ST/AxiomsI.lean`, 2026-11-30), `rels = ([] : List (Word 1))`, `NTS2 = 262`:
main block entry `quiverOfS2 _ (XT _) 0 4 = 8198` (as for `quiverOf`, `quiverOfS`); anchors are the
last 6 indices (`(false, i)` at `256 + i`, `(true, i)` at `259 + i`): `4 Q = 41124` from `256` to `257`
(`QT = 10281`), `-4 p_f Q = -422137860` from the marker `240` (`p_f = 10265`) to `(false, 0)` and
`+422137860` to `(true, 0)`.

Axiom check (same file): `eTTg`, `quiverOfS2`, `quiverOfS2_skew`, `isTrivial_iff_mutEquivS2` depend
on [propext, Classical.choice, Quot.sound]; `NTTof_eq` on [propext].
-/
