# FPDEC blueprint: decidability of mutation equivalence on the Lissajous/wiring quivers of x^a + y^b

Target (open goal, unconditional): for a, b, a', b' ≥ 1 and divides D ∈ QHDivide a b, D' ∈ QHDivide a' b'
(`FPSTConj.QHDivide`, `FPSTConj2/Wiring.lean`):

    QEquiv D.quiver D'.quiver ↔ ({a,b} = {a',b'} ∨ ((a-1)(b-1) = 0 ∧ (a'-1)(b'-1) = 0)),

with a computable decider. (⇐) is `FPSTConj.qh_qequiv` plus the symmetry (a,b) ~ (b,a) (via the square grid,
§3 below).

## 1. Step (1) of the original route (Casals' canonical gradings): research-level
Casals' invariance of det E(t) on the mutation class uses CasalsGao Prop 3.7/3.11 (non-degeneracy of the
plabic-fence potential), Ladkani Thm 4.6, CasalsGao Lemma 3.13 and graded straightening; none is in the library
and no combinatorial replacement is known (for gcd(a,b) = 1 every congruence invariant of B is trivial:
det B = Δ(1) = ±1). Replaced by the elementary tropical-loop invariant of astraprover (§3).

## 2. Graded results (done, parked)
* `FPSTDec.isBrieskorn_kronE`: det(Xᵀ - tX)·(1-t^a)(1-t^b) = (1-t^L)^g(1-t) for X = U_{a-1} ⊗ U_{b-1}
  (bipartite path matrices) — the Thom–Sebastiani structure of the Lissajous quivers.
* `FPSTDec.lemmaB`: this polynomial determines {a,b} (exponent uniqueness ∏(1-t^m), no cyclotomics).
* Graded framework: `GQE` (graded mutation equivalence), `GQE.of_mut_level` (level gradings lift along mutations
  satisfying local conditions H3/H4; numerically all FPCONJ braid/square moves satisfy them),
  `euler_canonGQ` (E = Xᵀ - tX for Casals' divide grading), Lissajous grid equivalence `gridEquiv`.
  Not done: the grid identity `grid_arith` (verified numerically; draft in lean/old/FPSTDec/LissArith.lean),
  graded lifts of the FPCONJ chains.

## 3. Theorem S route (in progress) — see THEOREM-S-PLAN.md and agents/FPDEC.md "REMAINING"
Done: tropical maps and C-matrix linearity (`Trop.lean`), path maps (`Loops.lean`), conjugation lemma and the
invariant `HasOrd` with uniqueness and mutation invariance (`Order.lean`), the odd–even transposition sort
(`ChainE.lean`), row decoupling of the square-grid belt `fwd_formula`, `fwd_end` (M_{0,a} = -R_i on P),
`fwd_neg`, backward `bwd_end` (M_{0,-b} = -R_j), reflection equivariance (`GridDyn.lean`, `GridSym.lean`),
simultaneous batches `tropSeq_batch` (`Batch.lean`).
Remaining: grid quiver on Fin n + stage lemma, order computation, rank, fence → grid sequence, recovery, assembly.
