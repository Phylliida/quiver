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

### Assembly checklist (what remains for an unconditional Theorem N, n⁵ form)
1. **State-level batched strategy**: replace `Lin28.LStep`'s `select`/`macroFire` by the batched round / batch
   firing / finite-component firing / affine block steps (keep `blocked`, `within`, bins, epochs). Reuse
   `Lin28.progress`, `halt_pi`, `exists_halt`, `frozen`.
2. **Projection to `BStep`**: during a fold of `y` over `S = low y` (fixed in an epoch), the pairings of `y` with `S`
   and its height form a `BRun` (as `Lin28.krun_of_firings`, `AccelReduceProof.step_of_fire`). Then `phase_cost_six`
   bounds each phase, and `fairness`/`fired_inv` give `SegHyp.fair`/`pat_fired`.
3. **Groups and segments** (n⁵ §3–§5): reference times, failure events, anchors; `g ≤ 2n²(X+1)`, overlap `≤ n`,
   `log₂ M_G = 1 + d_G + 2λ_G` via `causal_chain_N` at `t_G`, segment count `s ≤ 4n²(X+1)`; sums by
   `overlap_telescope`.
4. **`CausalHypN` from the strategy**: refine `Lin28.step_partner` (partner not taller except at compressions) and
   use `compression_height` for `comp_drop`.
5. **`SegHyp` per segment**: `self_fire`/`other`/`nbr` from the step facts (pivots obtuse to certified roots),
   `anchor` from `M_G`.
6. **Tail inequality for Lemma 7.1**: `UK_end_le` at each good reset plus `future_budget` along the group interval
   (discount `Q_ℓ` with `UK_sign_reversal_wired`, `UK_compression_*`).
7. **Totals**: `good_sum`, `cert_count`, `reset_total_n5`, `macro_total_n5`.
