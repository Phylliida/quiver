# MIRA2 journal

## Goal
Computable family of quiver pairs (Q_n, Q'_n) from "halt at the (n+1)-th beep" wrappers around Mira-Cult Stair26,
compiled by our TM->quiver pipeline; (1) every pair MutEquiv (Lean, unconditional); (2) the Pi_2 arithmetization of
"forall n, Q_n ~ Q'_n" is not provable in PA (Lean, our own PA syntax/provability). User rule: use Mira-Cult skeleton,
rewrite everything ourselves, cite. Phase 1: blueprint docs/formalization-survey/mira2/BLUEPRINT.md + message main
with plan/size before Phase 2.

## Current state
2026-12-08: Phase 1 DONE: BLUEPRINT.md written (docs/formalization-survey/mira2/). Plan+estimate sent to main.
Next: Phase 2 file 1 Syntax.lean (PA half is needed by every option).

## Plan
1. Survey Mira-Cult repo structure (pa-independent-beepers, tmlib, pa-logic, l2-logic, buchholz-ordinals).
2. Survey our pipeline (Exec/PerProgramSC2, PerProgramC, StdMachines, CollatzCycle).
3. Write blueprint; message main.

## Log
- 2026-12-07 survey. Mira-Cult Stair26 package uses only tmlib (3.2k) + own 34.7k lines; pa-logic/l2/buchholz are
  for the hydra beeper (NOT needed). Their PA: Spec.lean (Hilbert calculus, Form with eq/lt/imp/neg/all, ind schema),
  CutElim/{InfForm,InfProof,PAEmbed,Bounding} (~2.2k) + Ordinal(623)+OrdinalProps(1444)+PAOrdinalAnalysis(677):
  PA |- forall x exists y Sigma1 => witnesses <= F_alpha(x). Stair26 dynamics+worm/Hardy growth ~20k lines
  (Machine26Stair/*, Worm/*, Stair26/*).
- KEY FINDING (crux): PA-unprovability of "forall n, Q_n ~ Q'_n" via witness bounding needs a LOWER BOUND on mutation
  certificate size (quantitative soundness of the compiler); per-component PA equivalences do not transfer to the
  uniform sentence. Our AC+Tang soundness proofs (Mathlib HNN, Britton) are qualitative -> quantitative version is
  research-level. WAY OUT: recursion theorem. Tang/Main.lean has tangQuiver c n (universal, Computable2,
  tangQuiver_spec: (c.eval n).Dom <-> MutEquiv tangB0 (tangQuiver c n)); KDesc/BusyBeaver.lean has
  computablePred_within. Self-referential program c (Mathlib fixed_point2): on n, for t=0,1,..: if
  MutEquivWithin t tangB0 (tangQuiver c n) then loop; elif Stair26 has n+1 beeps by t then halt. Then c halts on
  every n (guard never fires, else soundness contradiction) and every certificate has length > T_n.
- PA formula: generic Sigma1-representability of Nat.Primrec graphs (+ Mathlib evaln primrec) gives Def/Chk;
  robust theorem "for EVERY Sigma1 definition of the family map and checker".
- Option F: replace Stair26 by Wainer F_eps0 (saves ~20k lines; quiver size unchanged since tangN is fixed).
- Design decided (see BLUEPRINT.md): generic theorem over a "growth source" (computable stage predicate whose
  first-success time T(n) eventually exceeds every F_alpha); instance F = Hardy iteration H_{tau_{n+1}}(n) on our own
  CNF ordinals (cheap); instance S = Stair26 (needs rewrite of their ~18k lines of dynamics+worm engine).
  PA side: own Hilbert PA (named vars, like Mira-Cult Spec), own E0 + F, normed infinitary calculus + cut elim +
  Sigma1 bounding (Mira-Cult CutElim skeleton), semantic-only representability of Nat.Primrec (Mathlib Nat.beta).
  Main theorem quantifies over EVERY Sigma1 formula defining the certificate predicate + existence of one.
- 2026-12-08 session restarted; BLUEPRINT.md written; messaging main.
