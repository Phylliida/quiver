# PAPA journal — paper §1.2, §2, §5 (draft 4)

## Goal
Formalize every statement of §1.2, §2 and §5 of "Recognizing mutation-acyclic quivers in polynomial time"
(draft 4, `quiver-writeups/.../manuscript/final/`), names `Paper.<kind>_<num>`, in
`lean/QuiverMutation/Paper/Cert/` and `lean/QuiverMutation/Paper/Descent/`. Deliver `Index.lean` +
`CheckAxioms.lean` in each. Alg 5.2 without guard/counter/cap. Lemmas 5.5–5.7 on every input.

## Current state
- 2026-12-18: ALL DONE. §1.2, §2, §5 formalized; all headlines `#print axioms` = [propext, Classical.choice,
  Quot.sound] (def_2_1 etc. even fewer). Build:
  `lake build QuiverMutation.Paper.Cert.CheckAxioms QuiverMutation.Paper.Descent.CheckAxioms` (succeeds).
- Files: Paper/Cert/{Defs,Coxeter,Exchange,DescentFrame,Certificate,Intro,Example,Index,CheckAxioms}.lean,
  Paper/Descent/{Defs,Table,Sound,Anatomy,Run,NoRepeat,Fuel,Thm58,NegW,Complete,Example,Index,CheckAxioms}.lean
  (5529 lines).
- Edited only own files (Sound.lean refactor: dstep_crossCand).
- Reported to main: Lemma 5.9 "in particular a≠b" not implied by the inequality for c=1 (true via s_u(v)=v−u).

## Plan
1. Survey library: Basic, Roots, AnyClass, ST/Main, TheoremA, Tang/GMat, DyadicDescent.
2. Cert: defs (companion, obtuse, chi, G, coxeter, reflection), Lemma 2.2, Prop 2.3, Lemma 2.4, Def 2.5,
   Thm 2.7, Prop 2.6, Ex 2.8, Lemma 2.9. §1.2 identities.
3. Descent: Def 5.1 + Alg 5.2 as small-step relation / function; Ex 5.3; 5.4–5.12.

## Log
- Complete.lean plan: HypH U w := ∃ E L ψ, IsFrame U E L ∧ ψ>0 ∧ (w = ψL ∨ w = −ψL) (as ev ψ (col L j)).
  Invariant: IsRealRoot S x → IsRealRoot (E+Eᵀ) (L x) by induction (transport L reflMat S y x =
  reflMat (E+Eᵀ) (Ly) (Lx), Lᵀ(E+Eᵀ)L = S). Reached states: famOf DStep-reachable → MoveInv.root.
  Need dstep for crossCand without positivity (generalize dstep_cross to gapOK). Route at sweep start
  (γ_a = L (famOf st0 a)), then SInv (con st t z = con st0 t z). Endpoint: copy DyadicDescent endpoint_perm
  matrix argument (unitri_block_inv_nonneg, unitri_inv_diag from Comb/DualSign).
- 2026-12-18 start. Library: seedOrder (SeedOrder.lean) gives Prop 2.6 "only if"; theoremA_core gives "if".
  speyerThomas' gives Thm 2.7 (cartan (Eᵀ-E) = E+Eᵀ, coxeter = cox E via mul_reflProd_simple).
- DyadicDescent differs from paper Alg 5.2: sweepD runs shorterD (gap test!) on (x,y) at sweep start; paper
  step 3 only fails on equal heights. So Paper/Descent defines its own algorithm (vectors by label + slot perm).
- Ex 2.8 real roots: r_m=(m+1,m,2m) = s3 s2 s1 (m+3,m+2,0); (j+1,j,0),(j,j+1,0) real by induction (s2,s1).
  col2 = -r_{m+1}, col1 = e3. Φ = [[3,6,-4],[2,3,-2],[0,2,-1]]; -ΦL = frame via frame_coxPow k=1, ε=-1.
- Ex 5.3 trace (all m≥1): y=2 unless m=2^k-1 (then y=3); t=1 always; crossing refl height 2m+3 (bit loss),
  slots 2,1,3; pair (1,3) refl height 2m+1 (bit loss) slots 2,3,1; then pair {2,3} c=2, t=3 (h=2m+1),
  division k=m, heights 1,1,1, slots 3,2,1. Output W_m.

## HANDOFF
- Faithfulness notes: Thm 5.8 drops the paper's `ū ≥ 1` (not needed). Lemma 5.10 drops "basis of ℤⁿ" (implied
  by unitriangular χ-matrix). Lemma 5.6 takes `0 < h_ℓ` (and `(v_x,v_x)=2` for c(x,y)=−c) as hypotheses on the
  start state; both hold along every run (`reach_inv`). Prop 5.12 is stated for w = ψL (paper's normalization);
  `prop_5_12_neg` gives LW = −P for w = −ψL. Alg 5.2 = labelled small-step relation `Step` (deterministic:
  `step_det`; terminating: `terminates`); no fuelled computable version was written (not required).
- Counting ghost: `RunC` (sweeps s, moves m, moves k in current sweep) — not part of the algorithm.
- Possible follow-ups: computable fuelled `descent` with fuel Ω(n+1)+1 and agreement proof.
