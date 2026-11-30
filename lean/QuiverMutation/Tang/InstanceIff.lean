import QuiverMutation.Tang.Instance
import QuiverMutation.Tang.Membership

/-!
# The reduction for an arbitrary presentation (Q11, final equivalence)

`docs/tang-undecidability/BLUEPRINT-Q.md`, §2.9.1 and the Q11 entry of §3:
the word `u` is trivial in the presented group iff the instance quivers `quiverOf rels (XT rels)` and
`quiverOf rels (YT rels u)` are mutation equivalent. The chain is
eq. (membership) (`isTrivial_iff_refl`, Q9) → eq. (frame) (`frame_iff`, Q7) → `Dmat = Dof Emat` (Q7)
→ the row-orbit reduction (`rowOrbit_iff_mutEquiv`, Q6) with `ehyp_Emat` and `phyp_pT`.
-/

namespace Tang

open QuiverMutation

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- **Tang's reduction** for the presentation `rels`. -/
theorem isTrivial_iff_mutEquiv (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔ MutEquiv (quiverOf rels (XT rels)) (quiverOf rels (YT rels u)) := by
  have hv := frameHyp_vT rels
  have hf := frame_iff (vT rels) hv (LT rels u) (Lam (adj2 (wmat (commW u))) 1)
    (LT_mul_inv rels u) (LT_inv_mul rels u)
  have hr := rowOrbit_iff_mutEquiv (ehyp_Emat (vT rels) hv) (phyp_pT rels) (eT rels) (XT rels)
    (YT rels u)
  rw [isTrivial_iff_refl rels u, ← hf, Dmat_eq_Dof (vT rels) hv]
  exact hr

end Tang

/-
Axiom check (`lean/scratch-Q12/Axioms.lean`, 2026-11-29): `isTrivial_iff_mutEquiv` depends on
[propext, Classical.choice, Quot.sound].
-/
