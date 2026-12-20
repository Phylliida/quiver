# TLP2 journal

## Goal
Second part of the TLP formalization, in `lean/QuiverMutation/TLP/` (namespace `QuiverMutation.TLP`), building on
TLP1's committed files `TLP/Defs.lean` (definitions: `LWEquiv`, `PlusAt`, `MinusAt`, `LinProper`, `mutPlus`,
`mutMinus`, `LStep`, `LRun`, `TLP`, `TLPOnline`, `cutDeg`), `TLP/Cyclic.lean`, `TLP/L2.lean`, `TLP/Polytope.lean`.
TLP1 is still working in `TLP/` on `TLP/Projection.lean`: **do not edit any existing TLP file**; create only new
files named `TLP/Seed*.lean`, `TLP/Acyc*.lean`, `TLP/Star*.lean`, and your own `TLP/CheckAxiomsSeed.lean`.

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, section "Acyclic quivers, stars and the count
(L1)" (Proposition, Necessity, Sufficiency, stars); status in `P10-RESULTS.md` items 1, 2, 4. Neville–Thomas
definitions/theorems: repo root `spth.tex` (Thm 5.1, Thm 5.2).

Milestones (each headline unconditional apart from problem hypotheses such as `IsSkew`, `UpperLabelled`):
- **M1 seed orders are linearly proper and propagate (NT Thm 5.2)** (`TLP/Seed.lean`): for an acyclic initial
  B⁰ (upper labelled) and any mutation word, the noncrossing order of the c-vectors of the seed (positive columns
  first, Gram matrix CᵀEC upper unitriangular) is linearly proper for the seed's exchange matrix, and a proper
  mutation with the sign of c_k carries it to the seed order of the next seed. Reuse `SeedOrder.lean`
  (`seedGram`, `seedOrder`, `cvec_generate`), `ProperOrders.lean` (`thmP`), `Paper/Order/Compatible.lean`
  (`IsSeedOrder`), `Swap.lean` (`SeedOrderProps`), NZ/ST sign-coherence. Consequences: **seed orders are TLP**
  (`seedOrder_tlp`, even `TLPOnline`), and **NT Thm 5.1**: every mutation-acyclic B has a TLP order
  (`exists_tlp_of_mutationAcyclic`).
- **M2 acyclic characterization** (`TLP/Acyc.lean`): for acyclic B, an order is TLP iff on each connected component
  the cut degrees are d(i → j) = h_j − h_i with h ∈ {0,1}, i.e. iff it is (up to linear wiggles) a tearing of a
  topological order (`tlp_acyclic_iff`). Sufficiency: tearings are seed orders (P10-PROOF, reverse arrows between
  prefix and suffix, mutate the prefix as sinks). Necessity: induced-path obstruction, TLP restricts to induced
  subquivers.
- **M3 stars and NT Cor 1.31** (`TLP/Star.lean`): for the star with k incoming leaves and one outgoing leaf (any
  positive weights), the TLP wiggle classes are exactly 2^k + 1 (`star_tlp_card`); for k = 2 (weights 2) no cyclic
  ordering has all five TLP classes among its tearings (`nt_cor_1_31_false`).
- `TLP/CheckAxiomsSeed.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLP1). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLP.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/`, never run `scripts/spec_gate.sh`; do not touch the CollatzCycle WIP files
  or `lean/scratch-*`.
- If a statement is false as written, stop and report with evidence (do not weaken silently).

## Current state
**M1 DONE** (2026-12-20): `TLP/Seed.lean` (~620 lines, no sorry, no warnings), `TLP/CheckAxiomsSeed.lean`; all
headlines depend only on propext, Classical.choice, Quot.sound. Build:
`lake build QuiverMutation.TLP.CheckAxiomsSeed`.
Headlines: `gram_plus`, `gram_minus`, `lwEquiv_iff_vgram`, `SeedGram.linProper`, `SeedGram.step`,
`isStrategy_seedOrd`, `SeedOrd.tlpOnline`, `exists_tlp_of_mutationAcyclic` (NT Thm 5.1, skew-symm.),
`exists_tlpOnline_of_mutationAcyclic`, `nt_thm_5_2`, `isGramOrder_linProper`, `isGramOrder_plus/minus`,
`isGramOrder_lwEquiv_iff`, `isGramOrder_tlpOnline`, `seedOrder_tlp`.
**M2 DONE** (2026-12-20): `TLP/Acyc.lean` (~690 lines): `IsTear`, `seedGram_of_tear`, `tlpOnline_of_tear`
(sufficiency), `TLP.forced_plus`, `Obs`, `not_tlp_of_obs`, `IsWalk`, `height_range` (minimal bad walk ⇒ Obs),
`exists_height_of_tlp`, `Conn`, `exists_tear_of_height`, **`tlp_acyclic_iff`**, `tlpOnline_iff_tlp_of_acyclic`,
**`tlp_acyclic_iff_tearing`** (LW-equiv to `rotBy o₀ (· < m)`, o₀ topological). Axioms clean.
**M3 DONE** (2026-12-20): `TLP/Star.lean` (~375 lines): `cutPat`, `cutPat_eq_iff` (pattern = LW class),
`exists_order_of_height`, `star`, `star_isSkew/isAcyclic/pos_iff`, `patS`, `pat1`, `starPats`, `card_starPats`,
`star_tlp_pats`, **`star_tlp_card`** (ncard of TLP patterns = 2^k+1), `rot_iterate_period/mod`, `NTCor131`, `starNT`,
**`nt_cor_1_31_false`**, `not_ntCor131`. CheckAxiomsSeed imports Star; 33 checks, all [propext, Classical.choice,
Quot.sound]. ALL MILESTONES DONE.
Tactic tip: sign case splits closed by `simp only [pos, max_def, ...] <;> (try split_ifs) <;> first | ring1 |
(exfalso; omega)` (omega handles → and ↔ hyps; `ring` would fall back to ring_nf, use `ring1`).

## Plan
M1 (`TLP/Seed.lean`):
- `vgram B o i j := if i = j then 1 else if opos o i < opos o j then -B i j else 0` (vertex-indexed
  companion). `gram_plus`/`gram_minus` (pure algebra): if `bil E (c i) (c j) = vgram B o i j` and `PlusAt B o k`,
  then with `c' j = c j + [b_kj]₊ c_k`, `c' k = -c k`, the Gram is `vgram (mutate k B) (mutPlus B o k)`;
  minus: `[-b_kj]₊`, `MinusAt`, `mutMinus`. Case analysis (P10-PROOF Sufficiency para 2).
- `vgram` determines orientation on joined pairs ⇒ Gram orders form one LW class; LW-closed.
- `SeedOrd B o := ∃ Q0 ks π, IsSkew Q0 ∧ UpperLabelled Q0 ∧ mutateSeq ks Q0 = relabel π B ∧
  ∀ i j, bil (companion Q0) (c i) (c j) = vgram B o i j` with `c i = (seedOf Q0 ks).cvec (π.symm i)`
  (π needed for NT Thm 5.1 via `exists_acyclic_seed`).
- Facts: InLambda (thmP + `InLambda.of_relabel`); cut arrow i→j ⇒ c_j nonneg ∧ ¬nonneg c_i (from `seedOrder`
  σ: StOk + positives first; transported by same orientation); hence no cut-cut ⇒ LinProper
  (`linProper_iff_not_cut_cut`). Sign of c_k (`NZ.cvec_signCoherent`) chooses ±: positive k ⇒ no outgoing cut,
  and LinProper gives a wiggle with PlusAt (MinusAt impossible if an incoming cut exists, else IsLinProperAt).
- Strategy `S := SeedOrd` ⇒ `TLPOnline`, `TLP`; `exists_tlp_of_mutationAcyclic` (NT Thm 5.1).
M2 (`TLP/Acyc.lean`), M3 (`TLP/Star.lean`) after M1.

## Log
- 2026-12-20: read brief, COMMON, P10-PROOF L1 section, TLP/Defs, Cyclic, L2 headers, SeedOrder, Swap,
  Compatible. Plan above.
- M1 finished: Seed.lean + CheckAxiomsSeed.lean build; axioms clean.
- M2 finished: Acyc.lean builds; CheckAxiomsSeed now imports Acyc; axioms clean.
- M3 finished: Star.lean builds; all 33 axiom checks clean. Final report sent.
