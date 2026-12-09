# POS journal (positivity theorem for skew-symmetric cluster algebras)

## Goal
Lean, standard axioms, unconditional: every cluster variable, as a Laurent polynomial in any seed's variables
(principal coefficients and coefficient-free), has nonnegative integer coefficients (Lee–Schiffler Ann. Math. 2015,
skew-symmetric; GHKK JAMS 2018 Cor 0.4). Also FZ IV Conj 5.5 if it falls out.
Lean dir: lean/QuiverMutation/Positivity/. Docs: docs/formalization-survey/pos/.

## Current state
2026-12-08: Phase 1 DONE: pos/BLUEPRINT.md written (Route A' chosen: curve-free GHKK). Message to main sent.
Phase 2 next: write pos/CSDPOS.md (precise proofs of §2.2), then Line/Monoid modules.

## Plan
Follow pos/BLUEPRINT.md §3 order: Line/Lex -> Monoid -> GCSD/Abel/Trunc -> Pent/Scale/Integral -> Joint/Pos
(milestone GHKK Thm 1.13) -> Ext/Theta -> Transport/FInit -> Main (T1-T4). Pin conventions (§4) first.

## Log
- 2026-12-08: journal created, dirs created.
- 2026-12-08: read SC BLUEPRINT/MI/MI-LEAN, SC journal (SC complete: rootSC_of_isSkew, MI rho_As, W-transport).
  Downloaded LS 1306.2415 into docs/papers/lee-schiffler-1306.2415/ (src/main.tex, paper.pdf). LS = very intricate
  (rank-3 analysis, floor-of-ratio sums, depends on LS3 = 4 long theorems); Route B judged high-risk, ~30k+.
  GHKK App. C (rank-2 positivity via affine perturbation, geometric); Nakanishi III §4 Ordering Algorithm (algebraic,
  nested pentagon rewriting, informal termination), §4.3 joints (topological), §7 broken lines + CPS transitivity (geometric).
- KEY IDEAS (Route A', curve-free; written 2026-12-08):
  (1) THETA VIA EXTENDED SEED: add vertex f, Bhat = [[B, -mu],[mu^T,0]]-ish (f-row = -mu^T). ghat = csd(Bhat).
      P(Q) := lift(g_-^Q) ghat^{-1} lift(g_+^Q) (Q generic functional on N). Mod f-degree>=2 it is pure f-linear
      (V = y^f*PS n, abelian). TRANSITIVITY IS A TRIVIAL IDENTITY: P(Q') = lift(th) P(Q) lift(th)^{-1}, th = g_-^{Q'}(g_-^Q)^{-1}.
      Conjugation on V = weight-w action (w = f-column of Bhat): theta_Q := y^f * F_Q(y), F_{Q'} = th_w(F_Q).
      POSITIVITY: P(Q) = product of f-linear parts of ghat wall elements at (Q,s) on hyperplanes (n,1)^perp (vertical
      line), each positive by CSD positivity for Bhat (size n+1). No broken lines, no CPS.
      Source/sink: if f-row <= 0 on N+ then ghat = lift(g)*Psi[f] and P(Q_+) = -y^f (monomial). FK 6.3(e): f-row -g_{l;t}
      evolves (never mutating f) like -(g-vector wrt mutated initial seed); at seed t it is -e_l (sign-coherent).
  (2) CSD POSITIVITY ALGEBRAICALLY (joint walk): z generic on n^perp, p = om(.,n), z_t = z + t p. For t>>0
      W(z_t) = psi_n(g). Critical t: rank-2 perpendicular joints L, J = g_0^{z_tc} in G_{Sigma cap L};
      W(z_{tc+eps}) = J_0^{p} = psi_n(J) (incoming), W(z_{tc-eps}) = J_0^{-p} (outgoing). J = pi_*(ghat'') by
      CHANGE OF MONOID pi: Z^k -> Z^n (one generator per incoming direction, data on coordinate rays,
      B'' = pi^* omega) via psi-bijection; outgoing = pi_* of abelian zero part = product of walls of g'' at generic
      points (order decreases unless both generators are basis vectors e_i,e_j -> rank-2 base R2).
      R2 base: change of lattice iota (f1->t e1, f2->t' e2) + scaling sigma (rank 2 nondegenerate, faithful on weight 0)
      to unimodular form with integer multiplicities, split (change of monoid) -> pentagon joints. Integrality by
      peeling an ordered product (rank-2 path-ordered structure). Induction: Q(d) <= Q(d-1) & R2(d); R2(d) <= Q_1(d);
      Q_1(d) <= Q(d-1) & pentagon. Positivity notion: W = prod_t Psi[t n]^{c_t/t}, c_t in N.
  (3) CHAMBERS: U_{g_{l;t}}(theta_{C+<-C_t}) = F_{l;t} via decomposition transport (generalize W-transport to +/-
      parts) along the path, or via initial-seed-mutation of F-polynomials.
- 2026-12-08: BLUEPRINT.md written; route A' (curve-free GHKK, ~18-28k lines). Messaging main.
