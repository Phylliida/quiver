# MIRA1 journal

## Goal
16-state Collatz-cycle machine (Mira-Cult/math, adapted from Reams) `1RP1LA_0LC0LC_0RD1LC_1RP1RE_1LB0RF_1LG1RF_0RI0LH_1RE1LH_0LA0LJ_1LK1LJ_0RN0RL_1RM1RL_0LA1RI_0RO1RN_0RZ1LB_0LC1RP`.
1. `cycle16TM : StdTM` (StdTM.ofList 16 2, halt entry O0=0RZ written as `---`), prove
   `cycle16_halts_iff : cycle16TM.Halts [] ↔ ∃ n k, 0 < n ∧ 0 < k ∧ collatz^[k] n = n ∧ n ∉ {1,2,4}` (Collatz.collatz from Collatz/Map.lean). Own proof.
2. SC2 pipeline: `collatzCycle_iff_mutEquiv`, size 192*17*3+76 = 9868.
3. NOTE.md in docs/formalization-survey/mira1/, wiki paragraph.

## Current state
Started 2026-12-07. Read COMMON.md, StdMachines.lean, PerProgramSC2.lean, StdTM.lean, Collatz/Map.lean.

- Machine.lean BUILDS: cycle16Std (O0 = none), cycle16Std_parse, cycle16TM, ACfg/astep (h:ℤ, t:ℤ→ℕ),
  `halts_iff_aeval : T.Halts [] ↔ (eval (astep T) ⟨0,0,fun _=>0⟩).Dom` (generic, via tr_eval_dom/corr_respects).

- Arith.lean BUILDS (2026-12-07): sc (shortcut), mstep, `mstep_dom_iff : (eval mstep (some (2,2))).Dom ↔ ShortcutCycle`,
  `shortcutCycle_iff : ShortcutCycle ↔ NontrivialCollatzCycle` (∃ n k, 0<n ∧ 0<k ∧ collatz^[k] n = n ∧ n≠1 ∧ n≠2 ∧ n≠4).

- Sim.lean BUILDS (2026-12-07): holes, cfgC, tailC/fromP/fromA, phase1_step/even/odd, phase2, Out, astep_cfgC(_one), round.
  Next: Main.lean (MTr, mstep_respects, init 4 steps, cycle16_halts_iff, SC2).

- Main.lean BUILDS (2026-12-07): mstep_respects, init_reaches, cycle16_halts_iff(_shortcut), cycle16SC2_halts_iff,
  cycle16SC2_N = 9868, collatzCycle_iff_mutEquiv; variants SC1 9871, M 24670, S 164452, C (sizes 126106130540).
- DONE (2026-12-07): cycle16Z_halts_iff (literal 0RZ table, StdTM.ofList 26 2, ZTr refinement), CheckAxioms.lean
  (all headline theorems: [propext, Classical.choice, Quot.sound]), lint clean, strings checked byte-for-byte vs .tm,
  NOTE.md (docs/formalization-survey/mira1/NOTE.md) with wiki paragraph. TASK COMPLETE; final report sent.

## Plan
- Arithmetic part (shortcut T, rounds, least cycle max) - file CollatzCycle/Arith.lean
- Machine part: tape encodings, macro lemmas - CollatzCycle/Machine.lean
- Main + SC2 - CollatzCycle/Main.lean

## Log
- README idea: C(M,v): state D, head 0, ones on [0,M-1] except hole at v-1. init reaches C(2,2) in 4 steps.
  v=1 -> C(M+1,M+1); v=2k -> C(M,k); v=2k+1,k>=1, y=3k+2: y<M -> C(M,y), y=M halts, y>M -> C(M+1,M+1).
- Machine analysis (own sim /tmp/mira1/sim.py): tapes holes M a b = 1 on [0,M) minus {a,b}.
  S1(p,b)=<E,p,hole b>, 1<=p<=b<M: p=b -> C(M,p) [E 1LB, B 0LC, C run to -1, 0RD]; p+1=b -> S2(p,p+1) [E 0RF,F 1LG at b, G reads 0 0RI];
  else -> S1(p+1,b-1) [E 0RF, F run, 1LG, G 0LH, H run left to p, 1RE]. From C(M,v), v>=2: D 1RE -> S1(1,v-1).
  S2(a,p)=<I,p,hole a>, 0<=a<p<=M: outcome by p+2a+1 vs M: <M -> C(M,p+2a+1); =M halt (O at M reads 0); >M -> C(M+1,M+1).
  Induction on a: p=M: I 0LA, A run left to a, 1RP, P run to M, 0LC, C run -> full. p<M: I 0LJ, J run left to a, 1LK, K at a-1:
  a=0: 0RN, N run to p, 0RO, O at p+1: M -> halt; else 1LB, B 0LC, C run -> C(M,p+1). a>=1: 0RL, L run to p, 1RM, M at p+1:
  =M -> 0LA overflow; else 1RI -> S2(a-1,p+2).
- Proof chain: Halts <-> eval astep init <-> eval astep C(2,2) <-> eval mstep (some(2,2)) [tr_eval_dom, mtr none c := astep c = none]
  <-> shortcut cycle (least cycle max, pigeonhole) <-> ordinary cycle.
- Sim.lean design: RR := Reaches (astep cycle16TM); rstep' h' t' (hs: t h = s) (hδ rfl) (hh) (ht) ; holes M a b : ℤ→ℕ;
  Out M y c := (y<M → RR c ⟨3,0,holes M (y-1)(y-1)⟩) ∧ (y=M → ∃c', RR c c' ∧ astep c' = none) ∧ (M<y → RR c ⟨3,0,holes M (-1)(-1)⟩).
  Lemmas: tailC, fromP, fromA, phase1_step/even/odd (ℤ positions, generalized by equations), phase2 (induction on a:ℕ),
  round (v≥2): Out M (sc v) ⟨4,1,holes M (v-1)(v-1)⟩ ; D-step separately (for Reaches₁ via TransGen.head').
