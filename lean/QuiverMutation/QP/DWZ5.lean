import QuiverMutation.QP.InvolThm
import QuiverMutation.QP.DWZ

/-!
# DWZ I, §5 in DWZ's own setting (condition (4.2) imposed)

DWZ's QPs satisfy (4.1) (no loops) and (4.2) (`NoCycRepeats`); their mutation is ungraded, which is the case of
the zero grading with `r = ra = rb = 0` of the graded statements (AO §6.3). DWZ define `μ̃_k` for `S` satisfying (5.2)
(no cyclic path of `S` starts at `k`); here `μ̃_v` first rotates such paths (`rotOff`), which replaces `S` by a
cyclically equivalent potential satisfying (5.2), exactly as DWZ prescribe.

`GQP.IsMut P v h2 ra rb hr P₁` : `P₁` is a mutation of `P` (DWZ Def. 5.5; AO Def. 6.8 for `(ra, rb) = (r, 0)`):
`P₁` is reduced and `μ̃_v P ≅ P₁ ⊕ T` with `T` trivial.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]
  {r : G} {v : V}

/-- DWZ Def. 5.5 (with constants `ra + rb = r` for the degrees of the starred arrows). -/
def GQP.IsMut (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r)
    (P₁ : GQP V k G r) : Prop :=
  P₁.IsReduced ∧ ∃ T : GQP V k G r, T.IsTrivial ∧ GRightEquiv (P.preMut v h2 ra rb hr) (P₁.sum T)

/-- **DWZ Theorem 5.2** in DWZ's setting: for QPs satisfying (4.1), (4.2), (5.1), the right-equivalence class of
`μ̃_v(A, S)` is determined by the right-equivalence class of `(A, S)` (graded: AO §6.3). -/
theorem GQP.preMut_rightEquiv_DWZ {P P' : GQP V k G r} (_h42 : NoCycRepeats P.S) (_h42' : NoCycRepeats P'.S)
    (h2 : P.Q.NoTwoCycleAt v) (h2' : P'.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) (h : GRightEquiv P P') :
    GRightEquiv (P.preMut v h2 ra rb hr) (P'.preMut v h2' ra rb hr) :=
  h.preMut v h2 h2' ra rb hr

/-- **DWZ Corollary 5.4 / Definition 5.5** in DWZ's setting: every QP satisfying (4.1), (4.2), (5.1) has a mutation
satisfying (4.2), and any two mutations of right-equivalent QPs are right-equivalent. -/
theorem GQP.mutation_DWZ (P : GQP V k G r) (_h42 : NoCycRepeats P.S) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G)
    (hr : ra + rb = r) :
    (∃ P₁ : GQP V k G r, NoCycRepeats P₁.S ∧ P.IsMut v h2 ra rb hr P₁) ∧
    (∀ (P' P₁ P₁' : GQP V k G r) (h2' : P'.Q.NoTwoCycleAt v), GRightEquiv P P' → P.IsMut v h2 ra rb hr P₁ →
      P'.IsMut v h2' ra rb hr P₁' → GRightEquiv P₁ P₁') := by
  refine ⟨?_, fun P' P₁ P₁' h2' h ⟨hr₁, T, hT, e⟩ ⟨hr₁', T', hT', e'⟩ => ?_⟩
  · obtain ⟨Pt, Pr, hPt, hPr, e⟩ := GQP.exists_split (P.preMut v h2 ra rb hr)
    exact ⟨Pr.canonize, Pr.canonize_noCycRepeats, hPr.canonize, Pt, hPt,
      e.trans ((GRightEquiv.sum_comm _ _).trans (Pr.rightEquiv_canonize.sum (GRightEquiv.refl Pt)))⟩
  · have e2 : GRightEquiv (T.sum P₁) (T'.sum P₁') :=
      (GRightEquiv.sum_comm _ _).trans (e.symm.trans ((h.preMut v h2 h2' ra rb hr).trans
        (e'.trans (GRightEquiv.sum_comm _ _))))
    exact (GQP.split_unique hT hr₁ hT' hr₁' e2).2

/-- **DWZ Theorem 5.7** in DWZ's setting: mutation is an involution on right-equivalence classes of reduced QPs
satisfying (4.1), (4.2), (5.1): if `P₁` is a mutation of `P` at `v` then `P₁` satisfies (5.1) at `v`, and every
mutation `P₂` of `P₁` at `v` (with the constants swapped, which is no change in DWZ's ungraded case
`ra = rb = 0`) is right-equivalent to `P`. -/
theorem GQP.mutation_involutive_DWZ {P P₁ : GQP V k G r} (_h42 : NoCycRepeats P.S) (hP : P.IsReduced)
    (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) (hr' : rb + ra = r)
    (h : P.IsMut v h2 ra rb hr P₁) :
    ∃ h21 : P₁.Q.NoTwoCycleAt v, ∀ P₂ : GQP V k G r, P₁.IsMut v h21 rb ra hr' P₂ → GRightEquiv P₂ P := by
  obtain ⟨h₁, T₁, hT₁, e₁⟩ := h
  exact ⟨noTwoCycleAt_of_mut h2 e₁, fun P₂ ⟨h₂, T₂, hT₂, e₂⟩ =>
    mutation_involutive_raw h2 ra rb hr hr' hP h₁ hT₁ e₁ _ h₂ hT₂ e₂⟩

end QuiverMutation.QP
