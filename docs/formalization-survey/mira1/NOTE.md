# MIRA1: a 16-state machine and a 9868-vertex quiver pair for nontrivial Collatz cycles

All theorems in this note are in Lean (`lean/QuiverMutation/CollatzCycle/`). They are unconditional and use only the
standard axioms `[propext, Classical.choice, Quot.sound]`; see `CollatzCycle/CheckAxioms.lean`.
Build: `cd lean && lake build QuiverMutation.CollatzCycle.CheckAxioms`.

## Statements

Write **NCC** for "there is a nontrivial positive Collatz cycle":

    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4

Here `Collatz.collatz` is the library's map from `Collatz/Map.lean` (`n ↦ n/2` for even n, `3n+1` for odd n).

| Lean | file | statement |
|---|---|---|
| `cycle16_halts_iff` | `Main.lean` | `cycle16TM.Halts [] ↔ NCC` |
| `cycle16_halts_iff_shortcut` | `Main.lean` | `cycle16TM.Halts [] ↔ ∃ n k, 3 ≤ n ∧ 0 < k ∧ T^[k] n = n`, with T(n) = n/2 for even n and (3n+1)/2 for odd n (`sc`) |
| `cycle16Z_halts_iff`, `cycle16Z_halts_iff_collatz` | `Machine.lean`, `Main.lean` | the literal table with the halting state `Z` halts iff `cycle16TM` halts, iff NCC |
| **`collatzCycle_iff_mutEquiv`** | `Main.lean` | `NCC ↔ MutEquiv (srcQuiverSC2 cycle16TM) (tgtQuiverSC2 cycle16TM [])` |
| **`cycle16SC2_N`** | `Main.lean` | these quivers have `9868` vertices (`192·(16+1)·(2+1) + 76`) |
| `collatzCycle_iff_mutEquivSC1`, `cycle16SC1_N` | `Main.lean` | stage 1: 9871 vertices |
| `collatzCycle_iff_mutEquivM`, `cycle16M_N` | `Main.lean` | mirrored: 24670 vertices |
| `collatzCycle_iff_mutEquivS`, `cycle16S_N` | `Main.lean` | (A)+(B)+(C): 164452 vertices |
| `collatzCycle_iff_mutEquivC`, `cycle16_sizesC` | `Main.lean` | (C) alone: 126,106,130,540 vertices |

The quivers are explicit, computable definitions: `Exec.srcQuiverSC2`, `Exec.tgtQuiverSC2` from
`Exec/PerProgramSC2.lean`, applied to the standard machine `cycle16TM`.

## Provenance and licensing

- **Machine.** The 16-state binary "Collatz cycle detector" comes from `github.com/Mira-Cult/math`,
  `src/turing-machines/collatz/cycle16/collatz-cycle16.tm`:
  `1RP1LA_0LC0LC_0RD1LC_1RP1RE_1LB0RF_1LG1RF_0RI0LH_1RE1LH_0LA0LJ_1LK1LJ_0RN0RL_1RM1RL_0LA1RI_0RO1RN_0RZ1LB_0LC1RP`.
  That repository credits Charlie Reams's 23-state weak-Collatz construction (`github.com/calr3/tinycryptids`,
  `weakcollatz`, commit `c73bbd5`) for the maximum-search strategy and the unary-hole encoding.
- **Licence.** The Mira-Cult repository has no licence, so only the table (data) is transcribed here, with
  citation. `cycle16Std_parse` and `cycle16ZStd_parse` check our list against the bbchallenge string by `decide`.
  The strings were also compared byte for byte with the `.tm` file. We did not use, copy, or run their Lean files.
  The proof here is our own. The only things taken from their README are the idea of the canonical configurations
  and the round macros.
- **Halting entry.** The only transition into `Z` is `O0 = 0RZ`. In `cycle16TM` (16 states) it is the halting entry
  `---`, as for Antihydra in the library. `cycle16Z_halts_iff` proves that the literal table halts iff `cycle16TM`
  halts. The literal table is `StdTM.ofList 26 2`, where `Z` is label 25 and has no transitions.

## Proof outline

1. **Tape model** (`Machine.lean`). `halts_iff_aeval` holds for every standard machine. It moves to configurations
   with an absolute head `h : ℤ` and tape `t : ℤ → ℕ`, via the one-step refinement `corr_respects` with Mathlib's
   `Turing.Tape`.
2. **Simulation** (`Sim.lean`).
   - The tape `holes M a b` has ones on `[0, M)` except at cells `a` and `b`.
   - The round configuration is `cfgC M v`: state D, head 0, one hole at `v − 1`.
   - **Phase 1** (states E F G H): the two holes move towards each other.
   - **Phase 2** (states I J K L M): the left hole moves left by one and the right hole moves right by two.
   - The round ends in one of three ways. With `y = T v`: if `y < M`, the machine reaches round `(M, y)`. If
     `y = M`, it halts, because O reads the blank at M. If `y > M`, the A/P sweep fills the tape and the machine
     reaches round `(M+1, M+1)`. Round `(M, 1)` goes to `(M+1, M+1)`.
   - Every phase is proved for all positions by induction. `phase2` is proved by induction on the left hole.
3. **Rounds** (`Main.lean`).
   - `mstep_respects` shows that rounds refine the machine.
   - From the blank tape, four steps reach `cfgC 2 2`.
   - Hence `cycle16TM` halts iff the rounds from `(2, 2)` halt.
4. **Arithmetic** (`Arith.lean`).
   - *Halting gives a cycle.* The invariant is `v = T^j M`, with the earlier iterates below M and different from 1.
     So when the machine halts, M is T-periodic and M ≥ 3.
   - *A cycle makes the machine halt.* Let m be the least maximum of a nontrivial T-cycle. Every round M < m ends.
     The orbit cannot loop below M without hitting 1, because pigeonhole would give a smaller cycle maximum. It
     cannot return to M either, since that would make M a smaller cycle maximum. Round m then halts.
   - *Shortcut and ordinary cycles agree.* The T-orbit is a subsequence of the ordinary orbit (`sc_iterate_eq`), and
     it passes through every odd point of that orbit (`sc_hits_odd`). Also, 4 is not T-periodic, and every ordinary
     cycle has an odd point.

## Paragraph for `docs/wiki/COLLATZ.md`

> **Nontrivial Collatz cycles as one mutation-equivalence question (verified, 2026-12-07).** Statement:
> `collatzCycle_iff_mutEquiv : (∃ n k, 0 < n ∧ 0 < k ∧ collatz^[k] n = n ∧ n ∉ {1,2,4}) ↔ MutEquiv (srcQuiverSC2
> cycle16TM) (tgtQuiverSC2 cycle16TM [])`. The two quivers are fixed, explicit and computable, with **9868 vertices**
> (`cycle16SC2_N`). The theorem is in `CollatzCycle/Main.lean`; it is unconditional and uses only the standard
> axioms. `cycle16TM` is the 16-state binary cycle detector of Mira-Cult/math (adapted from C. Reams's weak-Collatz
> machine). We transcribed the table and wrote our own proof: `cycle16_halts_iff`, simulation in
> `CollatzCycle/Sim.lean`, least-cycle-maximum argument in `CollatzCycle/Arith.lean`. The same holds through the
> stage-1 (9871), mirrored (24670) and (A)+(B)+(C) (164452) pipelines. This is a single pair of quivers, not a
> family indexed by n. It covers only cycles: divergent orbits are not detected. Compare the reach-1 family above,
> which has 54 vertices per n.
