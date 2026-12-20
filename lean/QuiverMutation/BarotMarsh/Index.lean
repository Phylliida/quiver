import QuiverMutation.BarotMarsh.Main

/-!
# Index of `BarotMarsh/` — the Barot–Marsh theorem, quiver case (BM, 2026-12-20)

M. Barot, R. J. Marsh, *Reflection group presentations arising from cluster algebras*, Trans. Amer. Math.
Soc. 367 (2015), 1945–1967, arXiv:1112.2300 (source `docs/papers/barot-marsh-1112.2300/weyl130301.tex`).
Skew-symmetric (quiver) case: all diagram weights are `1`, `m_ij ∈ {2, 3}`, only relations (R3)(a).
Axiom check: `BarotMarsh/CheckAxioms.lean` (only `propext`, `Classical.choice`, `Quot.sound`).

Files: `Defs` (the group `W(B)`, `coxMat`, `weylGroup`), `Words` (cycle words, periodic cycles `PCyc`,
Lemma 4.1), `Key` (Lemma 2.4), `MutRel` (`t_i`, (R1), (R2)), `MutCyc` (cycle relations, Lemma 2.5 cases),
`Invariance` (Prop. 5.2, Theorem 5.4 (a), relabelling, mutation equivalence), `Main` (Remark 3.1, Theorem A).
-/

open QuiverMutation QuiverMutation.BarotMarsh

/-! ## §3 The group of a diagram -/
-- `m_ij` and the cycle element `r(i_0, i_1) = s_{i_0} ⋯ s_{i_{d-1}} ⋯ s_{i_1}`
#check @mB
#check @cycleWord
-- chordless cycles with weight-one arrows; relations (R1), (R2), (R3)(a); the group `W_Γ`
#check @IsCycle1
#check @rels
#check @W
#check @W.s
#check @IsRep
#check @IsRep.lift
#check @W.isRep
-- Remark 3.1: for an acyclic quiver, `W` is the Coxeter group of the underlying graph
#check @coxMat
#check @weylGroup
#check @coxeterEquiv

/-! ## §2 Diagrams of finite type -/
-- Prop. 2.1 [FZ II, Prop. 9.7]: library `FiniteType.TwoFinite.chordless_oriented`
-- Lemma 2.4 (key lemma): a vertex off a chordless cycle has at most two neighbours on it, adjacent
#check @arc
#check @key
#check @two_nbrs

/-! ## §4 Cyclic symmetry -/
-- Lemma 4.1: one rotation of a cycle relation implies all
#check @rot_step
#check @rot_all

/-! ## §5 Invariance under mutation -/
-- the elements `t_i`; Lemma 5.1 and Prop. 5.2 (cases (a), (b) of Cor. 2.3; cycles of Lemma 2.5)
#check @tGen
#check @tGen_sq
#check @tGen_r2
#check @r3_on
#check @r3_few
#check @r3_two
#check @tGen_r3
#check @isRep_tGen
-- Prop. 5.3 (as the conjugate by `s'_k` of the `t`-elements of `μ_k B`) and Theorem 5.4 (a)
#check @psiHom
#check @phiHom
#check @mutateEquiv
-- Theorem 5.4 (b): invariance along mutation equivalence (and relabelling)
#check @relabelEquiv
#check @nonempty_equiv_of_mutEquiv

/-! ## Theorem A -/
#check @barotMarsh
#check @barotMarsh_acyclic
#check @barotMarsh_connected
#check @barotMarsh_twoFinite
#check @barotMarsh_A
