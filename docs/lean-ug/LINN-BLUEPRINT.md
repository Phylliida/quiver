# Blueprint: Lean formalization of Theorem N (descent in 3·10⁷·n⁶·(X+1) macro-steps) — 2026-11-30

Sources:
* `prover-logs/reduce-n-power.txt` (the proof, §1–§10; checked by hand, INSIGHTS "RN");
* `docs/adjacent-descent/PROVER-PROMPT-NEXPONENT.md` (setting §1, macro-steps and tools §2, the R28 strategy §4);
* `docs/lean-ug/LIN28-BLUEPRINT.md` (the R28 local layer and the Accel/UG framework).

Ownership:
* **This helper ("linN")**: `lean/QuiverMutation/LinN/*.lean`, namespace `QuiverMutation.LinN`; this file;
  journal `docs/lean-ug/linN-journal.md`.
* **Lin28 global agent**: `lean/QuiverMutation/Lin28/*` (read-only here). The final assembly of Theorem N needs
  the strategy and termination layer (`Lin28/Strategy.lean`, `Lin28/Final.lean`) adapted to batched folding;
  the pieces below are stated so that this adaptation only has to discharge their hypotheses.

## 0. What is reused, what is new

| reduce-n-power | reused Lean | new (LinN) |
|---|---|---|
| (P) pattern lemma | `UGPattern.pattern_lemma`, `Lin28.PatOK` | — |
| (PE)(ii) `P_K(y) ≤ 2309` | `Lin28.pe_bound`, `PK_lt_wired` (`LocalPE`, `LocalWired`) | — |
| (D) dominance, §2.4 imaginary direction | `dominance_height`, `imaginary_direction_wired` | — |
| firings seen from `K` | `Lin28.KRun`, `PK_step`, `pair_fire_self`, `pair_mono`, `pair_ge_last` | — |
| nonneg norm-2 vectors, `N₊` drops by one per firing | `UGFinite.S`, `N_fire`, `play_length` (bound `(s+1)³`) | **Lemma 2.1 count `4s²`** |
| PSD components finite/affine, null vectors | `Affine.Q_eq_zero_of_psd`, `Q_abs_le`, `proper_of_conn`, `affData_of_not_pd` | Lemma 2.2 |
| UG phases (one pivot per selection) | `UGStrategy`, `UGRel.Step` | **batched** step relation (§1.1) |
| causal chain `n + 1 + ΔL` | `Lin28.CausalHyp`, `causal_chain_*` | Lemma 3.1 (`1 + 2ΔL`) |
| R28 deficit `F_K`, episodes | `Lin28/Count.lean` (not used by Theorem N) | `U_K`, `Q_ℓ`, groups, certificates |

## 1. Lemma 2.1 (finite firing bound) — `LinN/Roots*.lean`

**Statement.** `A` a symmetric GCM on a finite type `ι` (`UGFinite.GCM`), positive definite on integer vectors
(`UGFinite.PosDefZ`). Then `|S A| ≤ 4·|ι|²`, where `S A` = nonnegative integer vectors of norm 2 (= `Φ⁺`), and
every play firing only positive positions has length `≤ 4·|ι|²` (`play_length_sq`; the firing half is the existing
`UGFinite.N_fire`).

**Approach (chosen; classification-light).** No classification-free `O(r²)` bound was found (polynomial methods
give `(r+1)³`, which is the existing `card_le`; 60°/90° line systems are bounded quadratically only through root
systems). We use as little of the classification as possible:
1. *Support-restricted roots.* For `U : Finset ι`, `RS A U` = elements of `S A` vanishing off `U`. Strong
   induction on `|U|`, inside the fixed `ι` (no subtypes).
2. *`|U| ≤ 8`: mod 2.* Distinct `x, y ∈ RS A U` are distinct mod 2: `Q(x−y) = 4 − 2(x,y) ≤ 6` (from
   `Q(x+y) ≥ 2`), while `x − y = 2z ≠ 0` gives `Q = 4Q(z) ≥ 8`; and `x ≢ 0`. So `|RS A U| ≤ 2^|U| − 1 ≤ 4|U|²`
   (`255 ≤ 256` at `|U| = 8`). **This covers E₆, E₇, E₈: no E₈ lattice count is needed.**
3. *Disconnected `U`*: `U = V ⊔ W` with `A = 0` across; a root lives on `V` or on `W` (else `Q ≥ 4`).
4. *Connected `U`, `|U| ≥ 9`*: off-diagonal entries are `0, −1`; take a longest path `p_0 … p_L` in `U`.
   Forbidden configurations (a nonzero `δ ≥ 0` with `Q ≤ 0` on an injective image): chord/cycle, D̃₄ (degree 4),
   D̃_m (two branch points on `P`), Ẽ₆ = (2,2,2), Ẽ₇ = (1,3,3), Ẽ₈ = (1,2,5). The case analysis (off-path vertex at
   `p_j`, `j ≤ L − j`: `j ≥ 3` ⇒ Ẽ₇; `j = 2` ⇒ Ẽ₈ if `L ≥ 7`, else a second off-path vertex gives Ẽ₆, D̃₄ or D̃_m;
   `j = 1` ⇒ any further vertex gives a longer path, D̃₄ or D̃_m) shows `U = P` (type A) or `U = P ∪ {u}`, `u ~ p_1`
   only (type D).
5. *Counting A and D*: embed `ℤ^U → ℤ^{|U|+1}` isometrically, `e_{p_k} ↦ f_{k+1} − f_k`, `e_u ↦ f_1 + f_0`; roots go
   injectively to norm-2 vectors, of which there are `2N(N−1)` in `ℤ^N`. With `N = r + 1`: `2r(r+1) ≤ 4r²`.

## 2. §1.1 and Lemma 1.1 (batched witnessed folding, fairness) — `LinN/Batched.lean`

Pairing-level model in the style of `UGRel.Step` (nodes `ι` = the lower set `S`, `A` its Gram matrix, `p` the
pairings of `y`, `h` its height, `hα` the node heights). Configuration: `p, h, I` (PSD set), the remaining batch
`B` and a flag `rst` (the batch is a reset batch). Steps:
* *round* (`B = ∅`, no positive node of `I`, not a T-position): `J = {σ : p σ > 0}`; if `I ∪ J` is PSD then
  `I := I ∪ J`, `B := J`, `rst := false`, else `B := J`, `rst := true` (pattern chosen by `pattern_lemma`);
* *batch firing*: fire the least element of `B`, remove it; when a reset batch empties, `I := ∅` (completed reset);
* *fold firing*: `B = ∅`, fire a positive node of `I` (affine macro-firings are runs of such firings).
Lemma 1.1: firings are allowed until a T-position; `I ∩ J = ∅` at each round; every node of `I ∪ J` (hence of
the pattern) fired in the phase; **fairness**: every node positive at the start of a completed phase fires in its
first batch.

## 3. Lemma 2.2 (phase cost `6n²`) — `LinN/PhaseCost.lean`

PSD theory: components of a PSD GCM are finite (PD) or affine (`affData_of_not_pd`); an affine component gains no
neighbour in a PSD enlargement (null vector extended by zero is in the kernel, `Q_eq_zero_of_psd`); proper subsets
of an affine component are PD (`proper_of_conn`). Count: per finite component `C` of the final PSD set, the
firings on `C` are one positive play over `C` (`≤ 4|C|²` by Lemma 2.1); per affine component, `4|C|² + |C| + 1`;
plus the final batch `≤ n`. Total `4n² + 3n ≤ 6n²`. Macro-steps: batch firings, finite-component firings, one per
affine macro-firing.

## 4. Lemmas 4.1–4.3 (discounted budget) — `LinN/Budget.lean`

`U_K(y) = 6930 − P_K(y)`. Abstract integer/real statements, wired to the Lin28 local layer:
* 4.1 `U_ge`: `P_K ≤ 2309` (`PK_lt_wired`) ⇒ `U ≥ 4621`; `U_step`: along a `KRun`, `U` drops by `≥` the amplitude at
  `K` (`PK_step`).
* 4.2 `U_sign_reversal` (`P ≤ μP'`, `μ ≥ 1`, both `≤ 2309` ⇒ `U' ≤ 2U`), `U_compression_short`
  (`P_K(a) ≥ P_K(x)`), `U_compression_tall` (`P_K(x) ≤ 0` ⇒ `U(b) ≤ (k+1)U(y)`); inputs from
  `imaginary_direction_wired` exactly as for `FK_sign_reversal_wired`, `FK_compression_*`. `Q_ℓ` telescoping
  `Σ log₂ Q_ℓ ≤ E + nX` is global.
* 4.3 `U_end_le`: every node of `K` fired, `T_j = max` ⇒ `U(y_end) ≤ 9240·T_j`; `future_budget`: along a run on which
  `U/Q` is nonincreasing and drops by `a/Q` at each firing at `j`, `Σ a/Q ≤ 9240·T_j/Q(R)`.

## 5. Lemma 6.2 (fairness-based certificate propagation) — `LinN/Certificate.lean`

Abstract: phases `[s_a, t_a)`, `a = 1..m`, a firing record (`fired t : Option ι`, `amp t > 0`), pairings `p t u`
of the tracked root with position `u`, patterns `K_a ∋ i` (anchor), connected of size `≤ 10` with adjacency
`⟨γ_u, γ_v⟩ ≤ −1`. Hypotheses (from the strategy): after a firing at `u`, `p_u = −a`; firings at other pivots and
non-firing operations do not lower `p_u` for `u` certified (fixed and below `y`); firings at a pattern
neighbour `v` raise `p_u` by `≥ a` after `s_b`; fairness at phase starts; anchor total `≤ M`. Conclusion: at most
`9n + 11` phases have some `v ∈ K_a` with `T_v(R_a) > 4⁹M`.

## 6. Lemma 7.1 (geometric count) — `LinN/Geometric.lean`

Real lemma: `u_1 … u_m > 0`, `Σ_{r>k} u_r ≤ 9240 u_k`, `u_1 ≤ 4⁹M/Q₀`, `u_m ≥ 1/Q₁` ⇒
`m ≤ 9241(32 + log₂ M + log₂(Q₁/Q₀)) + 1 ≤ 300000(1 + log₂ M + q)`.

## 7. Lemma 3.1 and §5, §8, §9 (if time permits) — `LinN/CausalN.lean`, `LinN/Count.lean`

* 3.1: `log₂(H/h_i(t₀)) ≤ 1 + 2ΔL`; abstract over the `Lin28.CausalHyp` shape, with partner height `≤ h` except at
  compressions (`≤ 2h`), each compression lowering `L` by `> 2`.
* 5.1–5.3, 6.1, §8, §9: counting arithmetic (`g ≤ 3n³(X+1)`, `Σ log₂ M_G ≤ 6n³(X+1)`, `Σ q_G ≤ 2n²(X+1)`,
  `N_reset ≤ 4·10⁶n⁴(X+1)`, `N_macro ≤ 3·10⁷n⁶(X+1)`).

## Status (2026-11-30): priorities 1–5 formalized, standard axioms, strict closure clean

All files: `lean/QuiverMutation/LinN/`. Every theorem below is hypothesis-free in the sense of the rules: the
abstract lemmas (§5–§7) take, as named hypotheses bundled in a structure (`SegHyp`, `CausalHypN`, `Portion`,
`KRun`), exactly the properties the strategy must supply; nothing is assumed beyond that. Total: 13 files, ~3430 lines (Lemma 2.1: ~1100).

| item | declarations (file) | status |
|---|---|---|
| Lemma 2.1 count | `card_S_le`, `card_RS_le`, `card_RS_of_conn`, `card_le_two_pow`, `split_mem` (`RootBasic`, `RootCount`); `structure_AD`, `main_case`, `e6_false`/`e7_false`/`e8_false` (`RootStruct`); `chord_false`, `cycle_u_false`, `dtilde_false`, `config_false` (`RootConfig`); `card_le_of_emb`, `card_typeA`, `card_typeD` (`RootCount`) | done, unconditional |
| Lemma 2.1 firing bound | `play_length_sq` (`RootCount`), `stutter_play` (`PSDComp`) | done, unconditional |
| §1.1 model | `BCfg`, `Kind`, `BStep`, `BRun`, `IsMacro`, `Good` (`Batched`) | done |
| Lemma 1.1 | `good_step`, `step_pos`, `round_disjoint`, `batch_fires`, `fairness`, `fired_inv` (`Batched`) | done |
| PSD facts | `PDon`, `pd_of_proper`, `pdOn_of_ssubset`, `compOf*` (`PSDComp`) | done |
| Lemma 2.2 | `phase_cost` (`4n² + 3n`), `phase_cost_six` (`6n²`, `n ≥ 2`), `Portion.cost_comp`, `Portion.cost`, `firings_le` (`PhaseCost`) | done; counts **every macro-step of a phase** (batch firings, finite-component firings, one per affine block) |
| Lemmas 4.1–4.3 | `UK`, `UK_ge(_wired)`, `UK_step`, `UK_end_le`, `UK_sign_reversal(_wired)`, `UK_compression_short(_wired)`, `UK_compression_tall`, `disc_step`, `disc_telescope`, `future_budget` (`Budget`) | done (geometric inputs via Lin28 `PK_lt_wired`, `imaginary_direction_wired`) |
| Lemma 6.2 / n⁵ Lemma 5.2 | `SegHyp`, `propagate` (`4C_d`), `cert_count` (`≤ 10n + 10` bad resets per segment; anchors may vary per reset) (`Certificate`) | done (abstract) |
| Lemma 7.1 / n⁵ §6 | `geometric_count`, `geometric_count'` (`Geometric`) | done |
| Lemma 3.1 | `CausalHypN`, `causal_chain_auxN`, `prod_drop`, `causal_chain_N` (`CausalN`) | done (abstract; reuses `Lin28.heightPot`) |
| §5, §7–§9 arithmetic | `overlap_telescope`, `good_sum`, `reset_total_n5`, `macro_total_n5` (`3·10⁷n⁵(X+1)`), `reset_total_n6`, `macro_total_n6` (`Count`) | done |

### Deviations from reduce-n-power (all harmless)
* Lemma 2.1: classification-light route (mod 2 for `r ≤ 8`, types A/D for `r ≥ 9`); no E₈ lattice count.
  The bound `4r²` is the paper's.
* §1.1 model: a batch fires its members in any order (the paper: index order), and fold firings may use any positive
  node of a finite component (the paper: least index). Both are generalizations. A round puts `J` into `I` before
  firing the batch (the paper fires, then sets `I ← I ∪ J`); the sets are the same at every round.
* Lemma 6.2: the formalized statement is the multi-anchor one of the n⁵ part (bound `10n + 10`), which implies the
  n⁶ one (`9n + 11`), both `≤ 20n`.
* Lemma 3.1: the proof gives `1 + (3/2)ΔL`; stated as `1 + 2ΔL`. Compression is assumed to divide the height product
  by `≥ 4` (the paper: `> 4`).
* No mathematical gap found in the formalized lemmas.

### Assembly: exact status and next steps (handoff, 2026-11-30)

**Status:** **all steps A–G are done** (2026-11-30). A–D: agent A–D (`StrategyN`, `ProjectN`, `EpochN`,
`CausalWire`, ~1900 lines). E–G: agent E–G (`GroupsN`, `BudgetWire`, `TotalEG`, `WireCoreEG`, `WireSegEG`,
`WireBudEG`, `FinalN`, ~2700 lines). **`linN_main` and `linN_main_simple` are proved** (`LinN/FinalN.lean`), with
exactly the target shape below, no hypotheses beyond the descent setting, standard axioms only (17 + 19 assembly checks
in `Tests/Axioms5.lean`), strict closure clean (153 modules, no forbidden module).
Target (coordinator): `linN_main` with the same shape as
`Lin28.lin28_main` (Final.lean:1410), i.e.

```
theorem linN_main (hs : Setting B φ w0 hmin) (hn : 1 ≤ n) (Γ₀ : St B φ) {H0 : ℝ} (hH0 : ∀ k, ev φ (Γ₀.1 k) ≤ H0) :
    ∃ (T : ℕ) (g : ℕ → CfgN B φ), g 0 = initN Γ₀ ∧ RunN hmin g T ∧ (∀ c', ¬ LStepN hmin (g T) c') ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, (g T).st.1 i = w0 *ᵥ simple (π i)) ∧
      ((((range T).filter fun t => CountedN hmin (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
        3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (H0 / hmin) + 1)
```
plus a `linN_main_simple` wrapper as `lin28_main_simple` (Final.lean:1426). `CountedN` = batch firings,
finite-component firings, `affStart` (one per affine block), `blocked`, `within` — every primitive step except
rounds (no state change) and `affCont` (inside an affine macro-firing), matching `LinN.IsMacro`.

**A. `LinN/StrategyN.lean` — the batched strategy on Accel states.**
* `CfgN B φ`: `st : St B φ`, `cur : Option (Fin n)`, `I B : Finset (Fin n)`, `rst : Bool`, `aff : Option (Finset (Fin n))`.
* Reuse unchanged from `Lin28/Strategy.lean`: `pr`, `lg`, `bin`, `Bad`, `WBad`, `Clean`, `FoldRoot`, `Blocked`,
  `low`, `PSDsel` (PSD test on `gram Γ (low y)`), `fireV`, `moveV`, `Setting`, `FireStep`, `MoveStep`,
  `blocked_move`, `fire_of_noblock`, `fire_ht_le`, `fire_ht_lt`, `move_ht_le`, `move_binsum_lt`, `clean_obtuse`,
  the bin lemmas (`lt_of_floor_lt`, `half_lt_of_floor_le`, `floor_sum_lt`, …), `binsum`, `binsum_le`.
* `LStepN` constructors: `blocked`, `within` (as in `LStep`, clearing `cur/I/B/aff`), and the fold steps of `y`
  (`FoldRoot y`, no blocked pair), each the image of a `LinN.BStep` constructor on the nodes `S = low y`
  (subtype), `A = gram Γ S`, `p σ = pr Γ y σ`, `h = ev φ (Γ.1 y)`, `hα σ = ev φ (Γ.1 σ)`: `round` (state
  unchanged; `B := posSet`, `I := I ∪ J` or reset flag), `batch`, `fold`, `affStart`, `affCont`. A fold step that
  lowers a bin clears `cur/I/B/aff` (as `selNext`/`macNext`); a step for a new root (`cur ≠ some y`) starts from
  `I = B = ∅`.
* Prove `step_shapeN` (every non-round step is a `FireStep` of a fold root at a lower position, or a `MoveStep`;
  rounds keep `st`). Then port `step_ht_le`, `step_bin_le`, `step_partner`, `noncalm_binsum`, `noncalm_card`,
  `frozen`, `never_return`, `fresh_sep` (their Lin28 proofs only use `step_shape`, plus the control facts).
* Termination/halting: port `progress` (Strategy.lean:520), `halt_pi` (:631), `exists_halt` (:646). Rounds keep
  `meas` but are followed by a batch firing (the batch is nonempty: not a T-position), so use the measure
  `2·meas + [B = ∅]` or prove "no two consecutive rounds".
* **Done** (`StrategyN.lean`). What was built differs from the plan above in four ways.
  * The batch field is `bat`.
  * There are no subtypes: the nodes are all of `Fin n`. `AS Γ y` is the Gram matrix on `S` extended by the
    identity (`AS_gcm`), `pS Γ y` is the pairings extended by 0 (`pS_fire`), and `hαS Γ y` is the heights (1
    outside `S`).
  * The view is `bcfg c y`: the control if `cur = some y` and `GoodN` holds, fresh otherwise. Along runs it is
    always the actual control (`bcfg_of_fold`).
  * A fold step is `FoldStep c c' y k σ`, and `LStepN` has the constructors `blocked | within | fold`.
  Also defined: `CountedN`, `RunN`, `CalmN`, `epochN`, `CalmFold`, `FiresAt`, `PhaseStart`, `ResetDone`,
  `CallStart`, `phStart`, `lastRound`, `testSet` and `resetPat`. The ported results are `step_shapeN`,
  `step_ht_leN`, `step_bin_leN`, `noncalm_cardN`, `noncalm_leN`, `frozenN`, `never_returnN`, `calmFold_of_cur`,
  `call_sepN` (from `fresh_sep`), `progressN`, `halt_piN`, `no_round_round` and `exists_haltN`.

**B. Projection (`LinN/ProjectN.lean`).** In a calm window where `y` is the fold root, `S = low y` is frozen
(`frozen`), so the images form a `LinN.BRun` (model: `Lin28.krun_of_firings`, Final.lean:415;
`AccelReduceProof.step_of_fire`). Deduce: `Good` along the run; `phase_cost_six` per phase; `fairness`,
`fired_inv` (pattern members fired). The pattern of a completed reset: `pattern_lemma` on `I ∪ J` (adapt
`Lin28.reset_pattern`/`pattAt`/`charged_props`, Final.lean:296–386).
**Done** (`ProjectN.lean`).
* `brun_window`: a window of calm fold steps of `ℓ` is a `BRun` with the matrix `AS (g s).st ℓ` fixed. The
  supporting lemmas are `window_frozen`, `fold_kind_unique` and `counted_kind`.
* `phase_costN`: a phase has `≤ 6n²` counted steps.
* `phase_back` and `phStart_eq`: every calm fold step lies in a phase.
* `reset_data`: every `ResetDone` at step `t` yields `ResetData` for `s = phStart` and `r = lastRound`. This gives
  the phase `[s, t+1)` with frozen lower roots, the reset round with `¬PSDsel` on `testSet`, the pattern
  `resetPat` (`Lin28.PattProps`), every tested node fired (`FiresAt`), and fairness.
* `firesAt_unique` and `firesAt_data`.

**C. Epochs and phases.** `E ≤ nX + 1` (`noncalm_card` + `binsum_le`); `blocked`/`within` steps are not calm
(`move_binsum_lt`), so `≤ E` of them; at most `n` fold calls per epoch (`never_return`/`fresh_sep` analogue), so
`N_phase ≤ N_reset + nE`; `phase_cost_six` gives `N_counted ≤ 6n² N_phase + E` (`macro_total_n5` input).
**Done** (`EpochN.lean`).
* `counted_le`: `#CountedN ≤ 6n²·#PhaseStart + #non-calm`.
* `phases_le`: `#PhaseStart ≤ #ResetDone + n(#non-calm + 1)`.
* `noncalm_leN` (in StrategyN): `#non-calm ≤ nX`.
* `counted_total`: for runs with `(g 0).cur = none`, the bound `#ResetDone ≤ 4·10⁶ n³ (X+1)` implies
  `#CountedN ≤ 3·10⁷ n⁵ (X+1)`.

**D. `CausalHypN` from the strategy.** `Pos = (0 < pr)`, `Comp t` = step `t` is a compression (the `α = 2`,
`h(y) < 2h(x)` branch of `macroNew`). Partner: fire pivots are shorter (`FireStep`: `p·h(σ) < h(y)`, `p ≥ 1`); a
sign reversal or `p = 1` move changes only the taller root (partner shorter); a compression changes both, the
shorter one with the taller partner (`< 2h`). `comp_drop` from `Lin28.compression_height` (LocalHeights).
Apply `causal_chain_N` from `t_G` (n⁵ Lemma 4.2).
**Done** (`CausalWire.lean`).
* `CompN g t`: a `MoveStep` with `⟨γ_j, γ_i⟩ = 2` and `h(j) < 2h(i)`.
* `step_partnerN` and `comp_dropN`.
* `causalHypN_of_run`: `CausalHypN (rootsN g) (ev φ) (0 < bil ·  ·) (CompN g) t₀ t₁` on every window of a run.
* `causal_chain_stateN`: `log₂(H/h_i(t₀)) ≤ 1 + 2(L(t₀) − L(t₁))`.

**E. Groups (n⁵ §3–§5, `LinN/GroupsN.lean`).** Per tracked `ℓ` and completed reset `R` (pattern `K_R`): failure
event `f_R` (first change of a member of `K_R` or bin crossing); reference time `t_G` = end of the last completed
reset of `ℓ` before `f_R` (terminal group otherwise); anchor `i_R`. Prove: `≤ E + 1` groups per `ℓ` (a valid
witness cannot fail between two completed resets of one fold call: `frozen`); overlap `≤ n` (distinct first
anchors); `log₂ M_G = 1 + d_G + 2λ_G`; sums by `LinN.overlap_telescope`; segments (split at sign reversals /
compressions of `ℓ`) `s ≤ 4n²(X+1)`. Instantiate `LinN.SegHyp` per segment: `self_fire`/`other`/`nbr` from the
step facts (lower set obtuse, `clean_obtuse`; within-bin pivots folded), `anchor` from `M_G`
(`h(y)` drops by `amp·h(anchor)` per anchor firing), BFS data from `Lin28.exists_conn_witness`/`ConnData`
(Strategy.lean:842–892). Then `cert_count`: `≤ 20n` bad resets per segment.

**Done** (agent E–G). Abstract layer `GroupsN.lean` (`RunCore`, `Resets`, `SegData`): `fail` (first failure of a
pattern member at a step `≥ st R`, failures = change or bin crossing, `FailPos`), `anc`, `ref`, `key` (`none` =
terminal), `ref_mem_Lst`, `card_grps` (`≤ |Lst|+1`), `overlap_le` (first-anchor injectivity; no "strictness" needed
with the convention "ref = last reset end `≤ fail`" and validity from the phase start), `overlap_lam`,
`anchor_ratio` (`log₂ M_G = 1 + d_G + 2λ_G` via `causal_chain_N` at `t_G`; bin-crossing case `≤ 1 + λ_G`; terminal
`M_G = H₀/h_min`), `sum_overlap`, `sum_dG`, `sum_lamG`, `sum_logM`, `card_segs`, `sum_segs` (segments indexed by the
number of exceptional steps before the phase), `segHyp` (the `SegHyp` instance of a segment; `M = ⌊M_G⌋`),
`seg_bad` (`≤ 10n+10`). Wiring: `WireCoreEG.lean` (`coreN`, `resetsN` from `reset_data`; `Lst` = resets not followed
quietly by a further completed reset, `Lst_card_le` `≤ #non-calm + 1` via `never_returnN`; `ExN` = steps changing
`ℓ` that are not fold steps of `ℓ`, `sum_ExN_le` `≤ 2·#non-calm`), `WireSegEG.lean` (`segN`).

**F. Budget.** Per good reset `R ∈ G` charged to `j` (max `T_j`): `UK_end_le` on the `KRun` of its phase,
discount `Q_ℓ` (`×2` at sign reversals: `UK_sign_reversal_wired`; `×h_old/h_new` at compressions:
`UK_compression_short_wired`/`UK_compression_tall` with `k+1 ≤ h(y)/h(b)` from `compression_height`), positive
steps via `UK_step`, telescoped by `future_budget`: `Σ_{r>k} u_r ≤ 9240 u_k`. `geometric_count'` gives
`m ≤ 300000(1 + log₂ M_G + q_G)`; `Σ log₂ Q_ℓ ≤ E + nX` (`overlap_telescope`).

**Done** (agent E–G). Abstract: `BudgetWire.lean` (`BudData`, `tail` = n⁵ (6.1) via `disc_telescope`,
`good_count` via `geometric_count'`, `sum_qG`, `bad_group`, `good_group`, `resets_pos`). Wiring: `WireBudEG.lean`.
Deviation: the discount is multiplied by `2·h_old/h_new` at **every** Euclidean step on `ℓ` (not only `×2` at sign
reversals and `×h_old/h_new` at compressions), so `Σ_ℓ log₂ Q_ℓ ≤ 2E + nX` instead of `E + nX`; the final
arithmetic (`TotalEG.total_resets`) still gives `4·10⁶ n³(X+1)`. `UK_move` (after `Lin28.pot_step`) handles all
Euclidean steps; `krunN` is the `KRun` of a phase (for `UK_end_le`); `budN` is the instance; `sum_logQ`.

**G. Final.** `good_sum`, `reset_total_n5`, `macro_total_n5`, then `linN_main` from `exists_haltN`, `halt_piN`.

**Done** (agent E–G). `TotalEG.lean`: `RunDataN`, `total_resets` (`Σ_ℓ |Rs_ℓ| ≤ 4·10⁶ n³ (X+1)`; groups
`≤ n²X + 2n`, `Σ log₂ M_G ≤ g + 3n²X + nX`, `Σ q_G ≤ 3n²X + 2n`, segments `≤ 4n²(X+1)`, bad resets `≤ (10n+10)` per
segment). `FinalN.lean`: `runDataN`, `resets_le` (the reset bound for runs from `cur = none`), `linN_main`,
`linN_main_simple`. Nothing conditional remains.

Size estimate: Lin28's global layer is ~3300 lines; this assembly needs a comparable strategy/termination layer
(A, C) plus groups and wiring (B, D–F), so roughly 4000–6000 lines.
