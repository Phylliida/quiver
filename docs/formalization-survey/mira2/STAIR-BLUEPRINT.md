# STAIR blueprint: Stair26 as a `GrowthSource` (agent MIRA2S)

Agent MIRA2S, 2026-12-08. Lean directory `lean/QuiverMutation/PAIndepStair/` (imports the committed `PAIndep/`
modules read-only). Journal `docs/formalization-survey/agents/MIRA2S.md`.

**Sources (cited; no code copied).**
* Mira-Cult/math, `turing-machines/pa-independent-beepers/` (no licence): the Stair26 table
  `machines/M26/machine.tm` (data, transcribed with citation), the written proof `machines/M26/PROOF.md`, and
  their Lean `lean/BeeperPA/{Machine26Stair,Stair26,Worm}/` (read for structure only).
* A. Kapila, *The 51-state beeper M51* (hexagon:2611.00281v1; LaTeX source saved in
  `docs/papers/kapila-2611.00281/src/`): §6.6 (plays, Thm 6.14), §6.7 (Lemmas 6.17, 6.18), §6.8 (Thm 6.19,
  the Hardy bound for plays). Background: Buchholz–Wainer fundamental sequences (already `PAIndep/E0.lean`).

**Target** (`PAIndep/Family.lean:35`): `stairSource : GrowthSource` with
`stage n t := (number of marked transitions among the first t+1 configurations of the blank run) ≥ n+1`;
`computable : Computable₂ stage`; `total`; `dominates : ∀ α K, ∃ n ≥ K, ∀ t ≤ F α n, stage n t = false`.
Then `stair_family_mutEquiv`, `stair_independence` exactly as in `PAIndep/Main.lean`.

## 0. The machine and the word process (checked against an own simulator, 3·10⁶ steps, 1694 settles)

Stair26: 26 states, binary, blank 0, start state 0, head 0; the *mark* is the transition (state 11, read 0).
Tape = glyphs (T,V): `X=10, U=11, O=01, G=00`. A chronological word `W=(w_1..w_d)` has glyph string
`X^{w_1} U X^{w_2} U … U X^{w_d}`. **Settled(W)**: state 0 on a 0 cell, next cell 0, then the reversed glyph
string, then `U U`, blank elsewhere (zipper form: left part blank). Word process:
* `cost W = Σ (w_i+1)`; *smooth*: `w_1 ≤ 1`, `w_{i+1} ≤ w_i+1`.
* Positive `W = Y 0^z`, `Y = U c`, `c>0`: `B` = suffix of `U (c-1)` after the last earlier digit `< c` (implicit
  leading 0); `cutW W = U (c-1) ++ clip (B^∞) (z+2)` where `clip` takes digits while the budget allows and clips
  the last one to the remaining budget − 1. Cost +1. No marks.
* All-zero `0^ζ` → `stair (ζ+2)` (longest prefix of 1,2,3,… of cost ζ+2, last digit clipped). Exactly 2 marks.
* Blank start → Settled((0)) at time 40, marks at times 11, 15.

## 1. Machine half (PROOF.md §2, our own phase lemmas)

Configurations are the library's `Turing.TM0.Cfg ℕ ℕ` (`WordProblem.StdTM.step` of `stairTM`), tapes
`Tape.mk' L R` with `ListBlank` (blank-insensitive equalities). A phase lemma has the form
`Ph c c' n m : run n c = c' ∧ marks n c = m`, composed additively. Phases (historical names of PROOF.md):
1. opening (10 steps, makes the coupon O at h); collector loop `U → O` over the trailing zeros;
2. head digit: owed O at e, `X^{c-1} → G^{c-1}` (loans);
3. comparator: nested loop (spend one loan per candidate X; low branch = digit `c-1` accepted, restore tested
   G's; high branch = keep `c-1` G's of the candidate as the new loan, move the boundary right);
4. delayed delimiter: backward U path to the owed O, `O → U`, forward return;
5. copy loop (FIFO): source mark moves one glyph left per iteration; backward X path (Q15/Q16/Q49/Q38) or
   U path (Q17/Q18/Q46) to the frontier coupon, publish, forward scan Q12/Q13, restore source; invariant: the
   segment read leftward from the accepted separator is `π ++ π^∞[0,k)` (π = period of B, ending with the
   restored U at e) with the source at index k and `z+1-k` coupons left;
6. cutoff: exterior probe Q78/Q79 (no publication) until Q14/0 at the left exterior settles at h−2;
7. restart (all-zero): collector over `U^{ζ+1}`, the marked cluster (2 marks), terminal FIFO morphism
   `f(U)=UX, f(X)=X` producing the staircase; blank base case (40 explicit steps).
Result `CutLaw.lean`: `∀ W smooth, W ≠ [] → ∃ Δ ≥ 1, Ph (settled W) (settled (nextW W)) Δ (if allZero W then 2 else 0)`
and `Ph init (settled [0]) 40 2`.

## 2. Ordinal half (own design, replaces Kapila §§6.2–6.5 / PROOF.md §3 by one map σ)

* `σ : E0 → List ℕ` (smoothed canonical worm) by recursion on CNF: `σ 0 = []`; finite `m ↦ 0^m`; otherwise
  `σ(ω^{e_1}+…+ω^{e_k}) = blk e_1 ++ (0 :: blk e_2) ++ … `, `blk e = σ(e)⁺` (all digits +1), with an extra
  leading 1 if `σ e` starts with 1. `SF := range σ`. Facts (all checked numerically for cost ≤ 19):
  (a) σ is strictly monotone (CNF order → lexicographic order); hence on SF, lex order = rank order;
  (b) SF is closed under prefixes and under lowering the last digit; staircases are in SF and
      `σ(τ_{k+1}) = (1,…,k)`, so `rank(stair r) ≥ τ_{k+1}` for height k;
  (c) cut structure / cofinality: for `σ λ = U c` (λ limit) the words `U (c-1) B^m` are `σ λ_m` with
      `λ_m < λ` cofinal (induction on the last CNF term: finite exponent / successor exponent / limit exponent,
      the last case lifting the statement for the exponent);
  (d) **greedy** (Kapila Prop 6.12 analogue): `σβ <lex σλ`, `cost σβ ≤ cost σλ + n` ⇒ `σβ ≤lex cutW_n(σλ)`
      (lex case split; a word exceeding `B^∞` would sit above all `σ λ_m`, contradicting (c); `clip` is the
      lex-largest word of cost ≤ n+1 not exceeding `B^∞`); `cutW` maps SF to SF and lowers the rank
      (termination of every battle by well-foundedness of `E0`).
* Norm `‖α‖ := cost (σ α)` satisfies Kapila's Lemma 6.5 facts used in §6.7–6.8: `‖γ+K‖ = ‖γ‖+K`,
  `‖ρ+ζ‖ = ‖ρ‖+1+‖ζ‖` (normal sums, ζ ≥ ω), `‖ω‖=2`, `‖ω·k‖ = 3k−1`, `‖ω²‖ = 4`, `‖λ[y]‖ ≤ (y+1)‖λ‖`
  (checked numerically). So **Kapila's Lemmas 6.17, 6.18 and Theorem 6.19 hold verbatim for ‖·‖**
  (`Play α t T` inductive, König-free): a play from `(α,t)`, `t ≥ 8‖α‖²+1000`, ends at time
  `≥ H_α(⌊t/(8‖α‖)⌋)`.
* Battle comparison (Stair26 grows the size by exactly 1 per step, so Kapila's virtual descent is replaced by
  limit markers `ω²δ + ω·r`, r = R..0 with R = 6(t+1); `‖ω²δ+ω r‖ ≤ 5‖δ‖+3r`): if a play from `(δ,t)` exists,
  `rank(W_i) ≥ ω²δ` and `size(W_i) ≥ 3t²+50`, then the battle runs ≥ (play length) more steps (greedy (d),
  markers are limits so trailing zeros never matter).
* Growth: fix α; pick j with `α+5 < τ_j`. For large r, the battle from `stair r` (height k ≥ j+2) is longer than
  `F_{τ_j}(⌊t/c_j⌋) − t ≥ F α (2r)` with `t ≈ √(r/3)` (H_{τ_{j+1}} = F_{τ_j} by `PAIndep.E0.H_opow`).

## 3. Assembly

Settle times `T_0 = 40`, `T_{i+1} = T_i + Δ_i`, words `W_0=(0)`, `W_{i+1} = nextW W_i` (all in SF). Marks: 2 before
`T_0`, 2 in each restart. Restart b produces marks `2b+2, 2b+3` at times `≥ ℓ_b` (index of the b-th all-zero
word) `≥` length of battle b−1 `> F α (2 r_{b-1}) ≥ F α (2b+2)`. `stage` is computed by a list-zipper
simulation (Primrec via `Nat.iterate`) proved equal to the `StdTM` run. `never_stops_beeping` = totality.

## 4. Files and size estimate

| file | content | est. lines |
|---|---|---|
| Table | transcription, own parser for the `machine.tm` text, `decide` check, `stairTM` | 150 |
| Word | cost, smooth, clip, cutW, stair, nextW | 300 |
| Tape, Phases*, CutLaw | semantics, step lemmas, phase lemmas 1–7, cut law | 3000–4000 |
| Sigma, Greedy | σ, (a)–(d), norm facts | 1500–2000 |
| Plays, Battle | Kapila 6.17–6.19 for ‖·‖, markers, growth | 1300–1600 |
| Source, Main, CheckAxioms | run decomposition, stage, Primrec, stairSource, headlines | 600 |

Total about 7–9k lines (their Stair26 half is about 18.6k lines without Mathlib). The two halves meet only in
`Word.lean` (`nextW`, `smooth`, `stair`), so they can be formalized independently (possible split: one agent per
half). MIRA2S starts with Word + the ordinal half, then the machine half, unless the coordinator splits.

## STATUS (2026-12-08, MIRA2S)
Ordinal half DONE in `lean/QuiverMutation/PAIndepStair/` (Table, Word, Sigma, Closure, Cut, Greedy, Battle,
PlayOrd, PlayNorm, Plays, PlayHardy, Markers, StairGrowth; ~3200 lines; axioms standard):
`stairStd_parse` (transcription checked by `decide +kernel` against the literal `machine.tm` text), `greedy`
(Prop 6.12 analogue), `battle_terminates`, `battle_long` (comparison principle), `play_hardy` (Kapila Thm 6.19
for the zero-led size norm), `stair_battle_long` (battles from `stair r` outlast `F_α(2r)` for large r).
Design change vs §2: the norm is `nz α = cost (sz α)` of the zero-led canonical word (additive on normal sums);
Kapila's Lemmas 6.17/6.18/Thm 6.19 were re-proved for it, so no quadratic smoothing loss.
Machine half and assembly DONE (MIRA2S2, 2026-12-08): `cut_law`, `blank_law` (StairCutLaw), `stairSource`
(StairSource), headlines `stair_never_stops_beeping`, `stair_beeps_slowly`, `stair_family_mutEquiv`,
`stair_family_computable`, `stair_independence`, `stair_pa_independent` (StairMain). Design differences vs §1:
the copy loop is an abstract queue on glyph lists (positive/terminal FIFO proved block by block); the
comparator uses that smoothness forces every tested digit ≥ c−1 (so each test spends exactly c−1 loans);
step counts are existential (`Go`), with ≥1 step per cut from `settled_ne`.
