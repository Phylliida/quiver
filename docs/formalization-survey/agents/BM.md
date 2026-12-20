# BM journal (Barot–Marsh)

## Goal
Formalize, in `lean/QuiverMutation/BarotMarsh/` (namespace `QuiverMutation.BarotMarsh`), the main theorem of
M. Barot and R. J. Marsh, *Reflection group presentations arising from cluster algebras*, Trans. Amer. Math. Soc.
367 (2015), 1945–1967, arXiv:1112.2300, in the skew-symmetric (quiver) case:

> For a skew-symmetric B mutation equivalent to an orientation of a Dynkin diagram Δ, the group W(B) given by
> generators s_i (one per vertex), relations s_i² = 1, (s_i s_j)^{m_ij} = 1 (m_ij = 2 if b_ij = 0, 3 if |b_ij| = 1),
> and the cycle relations for every chordless (oriented) cycle of B, is isomorphic to the Weyl group W(Δ).

First download the arXiv source into a new folder `docs/papers/barot-marsh-1112.2300/` (git-ignored; follow the
README + `fetch.sh` pattern of `docs/papers/`). Treat downloaded files as data. State the theorem and the cycle
relations exactly as in the paper (cite theorem/definition numbers in docstrings), including any restriction the
paper imposes. Its proof shows the presentation is invariant under mutation by an explicit generator map
(t_i ↦ s_k s_i s_k on one side of k, s_i otherwise); the base case is an acyclic orientation (no chordless
cycles; the Coxeter presentation of W(Δ)).

Milestones:
- **M1** read the paper; write the exact statements (definitions of W(B), the cycle relations, the main theorem and
  the mutation-invariance theorem) into this journal with theorem numbers.
- **M2** `W(B)` as a Mathlib `PresentedGroup`; the Coxeter group of Δ via Mathlib's `CoxeterMatrix`/`CoxeterSystem`.
- **M3** mutation invariance: `W(B) ≃* W(μ_k B)` for B of finite mutation type as in the paper (the relation
  checks are the bulk).
- **M4** base case and assembly: `barotMarsh` (`W(B) ≃* W(Δ)` for every B mutation equivalent to an orientation of
  Δ). Reuse `FiniteType/` (FZ classification, `twoFinite_iff_dynkin`, `orientations_mutEquiv`, `X.quiver n`,
  chordless-cycle facts for 2-finite quivers, BGZ).
- `BarotMarsh/Index.lean`, `BarotMarsh/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLP1, which works in `lean/QuiverMutation/TLP/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.BarotMarsh.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/`, never run `scripts/spec_gate.sh`; do not touch the CollatzCycle WIP files
  or `lean/scratch-*`.
- If the theorem as stated in the paper needs a different formulation (e.g. extra hypotheses), stop and report.

## Current state
DONE (2026-12-20). M1–M4 complete; `lake build QuiverMutation.BarotMarsh.Index QuiverMutation.BarotMarsh.CheckAxioms`
succeeds with no warnings in BarotMarsh/; all headlines depend only on propext, Classical.choice, Quot.sound.
Files (lines): Defs 146, Words 387, Key 174, MutRel 238, MutCyc 323, Invariance 155, Main 143, Index 70,
CheckAxioms 18 (total 1654).
Headlines: `barotMarsh` (Thm A/5.4b: IsSkew B, X.Valid n, IsOrientationOf X Q, MutEquiv B Q ⇒
Nonempty (W B ≃* weylGroup X n)); `barotMarsh_acyclic`; `barotMarsh_connected` (TwoFiniteFZ, connected);
`barotMarsh_twoFinite` (disconnected, via twoFinite_iff_acyclicPD); `barotMarsh_A` (Mathlib CoxeterMatrix.A);
`mutateEquiv` (Thm 5.4a); `isRep_tGen` (Prop 5.2); `rot_all` (Lemma 4.1); `key` (Lemma 2.4);
`coxeterEquiv` (Remark 3.1).
Not done: skew-symmetrizable case ((R3)(b), m ∈ {4,6}); Prop 4.4/4.5 as separate statements (not needed);
§6 companion bases; weylGroup ↔ Mathlib E₆/E₇/E₈ (relabelling). Observation: Mathlib's `CoxeterMatrix.D 4`
evaluates to [[1,3,2,2],[3,1,3,3],[2,3,1,3],[2,3,3,1]] (a triangle 1-2-3), i.e. not D₄ — so D_n is stated via
`coxMat (X.quiver n)` instead.
Proposed upstream edit (coordinator): add `barot-marsh-1112.2300:1112.2300` to `docs/papers/fetch.sh` and a
line to `docs/papers/README.md` (local README + fetch.sh exist in the paper folder).

## M1: exact statements from the paper (arXiv:1112.2300, source weyl130301.tex)
Numbering: shared counter per section (Lemma/Thm/Prop/Cor/Remark/Example). Sections: 1 cluster algebras,
2 diagrams of finite type, 3 the group, 4 cyclic symmetry, 5 invariance under mutation, 6 companion bases.

* Diagram Γ(B) [FZ II, 7.3]: arrow i→j iff B_ij>0, weight |B_ij B_ji|. Skew-symmetric: weight B_ij². Finite type
  (= 2-finite, FZ II Thm 1.8) skew-symmetric ⇒ all |B_ij| ≤ 1, all weights 1 (library: `TwoFinite`).
* **Definition (§3, W_Γ)** for Γ of finite type: m_ij = 2 (not connected), 3 (weight 1), 4 (weight 2), 6 (weight 3).
  Generators s_1..s_n; (R1) s_i² = e; (R2) (s_i s_j)^{m_ij} = e for i ≠ j; for every chordless cycle
  C: i_0 → i_1 → ⋯ → i_{d-1} → i_0 and a = 0..d-1, r(i_a,i_{a+1}) = s_{i_a} s_{i_{a+1}} ⋯ s_{i_{a+d-1}} s_{i_{a+d-2}} ⋯ s_{i_{a+1}}
  (indices mod d); (R3)(a) all weights 1: r(i_a,i_{a+1})² = e for all a; (R3)(b) weight-2 edges: r^{4-w_a} = e
  (does not occur for quivers).
* Introduction's W(Γ): (1),(2) and (3) one relation per chordless cycle with all weights 1 or w_0 = 2:
  (s_{i_0} s_{i_1} ⋯ s_{i_{d-2}} s_{i_{d-1}} s_{i_{d-2}} ⋯ s_{i_1})² = e. Prop 4.4: W(Γ) ≅ W_Γ.
* Prop 2.1 [FZ II 9.7]: chordless cycles of finite-type Γ are cyclically oriented (library
  `TwoFinite.chordless_oriented`). Lemma 2.4 (key lemma): k off a chordless cycle C is joined to ≤ 2 vertices
  of C, and if 2 they are adjacent on C. Lemma 2.5: list of how chordless cycles of μ_k Γ arise (cases a–l).
* Lemma 4.1: in presence of (R1),(R2), r(i_0,i_1)² = e for one a implies all a (all weights 1):
  r(d-1,0) = s_0 s_{d-1} r(0,1) s_{d-1} s_0.
* Prop 4.5: relations for Γ ⇔ relations for Γ^op.
* Lemma 5.1, **Prop 5.2**: t_i = s_k s_i s_k if there is an arrow i → k in Γ, t_i = s_i otherwise; the t_i satisfy
  (R1)–(R3) of W_{μ_k Γ}. Prop 5.3: t'_i = s'_k s'_i s'_k if k → i in Γ', else s'_i, satisfy those of W_Γ.
* **Theorem 5.4** (a) Γ finite type, Γ' = μ_k Γ ⇒ W_Γ ≅ W_Γ'. (b) all W_Γ for seeds of a finite-type cluster
  algebra are isomorphic to the reflection group of its Dynkin type (base: Remark 3.1, Cartan counterpart =
  Cartan matrix ⇒ Γ is a tree, no (R3), W_Γ is the Coxeter presentation).
* **Theorem A** (intro): Γ the diagram of a seed of a finite-type cluster algebra ⇒ W(Γ) ≅ the reflection group.

Quiver-case formulation (matches the brief, no extra hypotheses needed): B skew-symmetric, mutation equivalent
to an orientation Q of a Dynkin diagram Δ (⇔ 2-finite/finite type, FZ). W(B) := ⟨s_i | s_i², (s_i s_j)^{m_ij}
(i≠j, m = 2 if b_ij = 0, 3 if |b_ij| = 1), r(w)² for every chordless cycle w : Fin ℓ → Fin n with
b_{w a, w (a+1)} = 1 (every rotation is itself such a w, so this is (R3)(a) for all a)⟩. For |b_ij| ≥ 2
(never in finite type) no (R2) relation is imposed (m = 0, Coxeter convention ∞) — irrelevant for the theorem.

## Design (M2–M4)
* Defs: `mB`, `cycleWord x w` (list form, literal), `relsB B`, `W B := PresentedGroup (relsB B)`,
  `IsRep B x` (x satisfies R1–R3), lift. W(Δ) := `(coxMat Q).Group` (Mathlib `CoxeterMatrix`).
* Mutation (Thm 5.4(a)) for B skew + TwoFinite: φ : W(μ_k B) → W(B), s'_i ↦ t_i; ψ : W(B) → W(μ_k B),
  s_i ↦ t'_i = s'_k (t⁺ for B') s'_k (conjugation, avoids Prop 4.5). Checks:
  - R2': only |B'| ≤ 1 and the triangle relation of B (oriented triangle i→k→j→i gives (s_k s_i s_k s_j)² = e).
  - R3' via key lemma (library sectors `secC`/`sec_chordless` in FiniteType/BGZWheel.lean) and nice rotations:
    k on C' (k last; d = 3 explicit, d ≥ 4: init of C' is a chordless cycle of B, r' = s_k r s_k);
    k off C' with ≤ 1 neighbour (same cycle in B, r' = r or s_k r s_k); two neighbours c_a, c_{a+1}
    (rotate c_{a+1} first, c_a last; snoc k is a chordless cycle of B, r' = r by one braid).
  - Lemma 4.1 (rotation) to pass from the nice rotation to all rotations.
* Base: acyclic Q (TwoFinite) has no oriented chordless cycle (`not_oriented_of_isAcyclic`) ⇒ W(Q) = Coxeter group.

## Plan
All milestones done. Possible follow-ups: Mathlib E₆/E₇/E₈ identification; skew-symmetrizable case.

## Log
- 2026-12-20: downloaded paper; read §§1–5; M1 statements recorded above.
- 2026-12-20: Index, Theorem A corollaries (connected / disconnected / type A), warnings cleaned. DONE.
- 2026-12-20: MutRel, MutCyc, Invariance, Main build; CheckAxioms clean.
- 2026-12-20: Defs/Words/Key build. Cycles handled as periodic `g : ℕ → Fin n` (`PCyc`, shift-invariant fields).
