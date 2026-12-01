# Blueprint: Lean formalization of prover log 28 (linear accelerated descent) — 2026-11-30

Sources:
* `prover-logs/prover-logs-28.txt` (the proof, §1–§10);
* `docs/adjacent-descent/prover-runs/PROVER-PROMPT-DESCENT-V12.md` (V12: setting §1, states and macro-steps §2,
  tools §2.4, Lemma PE §6.10, dominance §6.18).

Ownership:
* **Local layer** (helper "local"): `lean/QuiverMutation/Lin28/Local*.lean`.
* **Global layer** (other agent): `Lin28/Causal.lean`, `Lin28/Strategy.lean`, `Lin28/Count.lean`, `Lin28/Final.lean`.

Namespace: `QuiverMutation.Lin28`. Journals: `docs/lean-ug/lin28-journal.md` (local); the global agent keeps its own.

## 0. Existing Lean infrastructure, and what is missing

| log 28 / V12 notion | existing Lean | remark |
|---|---|---|
| form `⟨x,y⟩ = xᵀAy`, real roots, `W` | `bil (cartan B)`, `IsRealRoot`, `IsW` | the Accel files use `A = cartan B` for a skew `B` |
| functional `φ`, heights `h = φ` | `ev φ` | genericity and `P = PosSys B φ` (`Functional.lean`) |
| state: basis of roots in `P` | `Accel.St B φ` = `{Γ // DInv B φ Γ}` (`AccelConcrete.lean`) | `DInv` also asks the reflections to generate `W`; this is harmless (moves preserve it) |
| move / Euclidean macro-move | `Accel.macroNew`, `divK` (`AccelConcrete.lean`) | the `α = 2`, `h(y) < 2h(x)` branch is the dihedral compression of log 28 §5.4 |
| firing, allowed firing, T-position | `Accel.Fire`, `UGStrategy.TPos`, `UGRel.Step` | `UGRel.Step` is the pairing-level form used below |
| affine macro-firing | `affM` (`AccelReduce.lean`), `Affine/*` | a composition of allowed firings (only this is used) |
| PSD folding (F), phases, resets | `AccelReduce`, `AccelRel.red_rel`, `UGRel.IsReset`, `UGFinite.play_length` | phase cost `(|S|+1)^3` per PSD macro |
| pattern lemma (P) | `UGPattern.pattern_lemma` (`|K| ≤ 10`, `v ≤ 231`) | gives `UGCharge.Witness A K v 231` |
| `P_K(y) = ⟨y, z_K⟩` | `UGCharge.L K v p` (`p` = pairings of `y` with the nodes) | `L_fire_ge`, `L_fire_ge_add`: monotone, gain `≥` amplitude |
| `Π_φ`, obtuse state | `AccelRun.halts_at_pi` (obtuse ⇒ `Π_φ`) | |
| bins `⌊log₂(h/h_min)⌋`, `L(t)` | none | new, global layer |
| **dominance lemma** (V12 §6.18: `y ≥ μ_p x` in target coordinates) | **not in Lean** | input (I1) below |
| **Lemma PE(i)** (V12 §6.10) | **not in Lean** | input (I2) below |
| **dihedral rescaled limit** (log 28 §5.2) | **not in Lean** | input (I3) below |

### Framework mismatches (noted, none fatal)
* **Pairing-level vs state-level.** Log 28 tracks one position `ℓ` (root `y`) against a fixed pattern `K` of other
  positions over *several* phases and epochs, while the lower firing set `S` changes between epochs. `UGRel`
  fixes one matrix `A` (the Gram matrix of one `S`). The local layer therefore works with a *pattern-relative*
  step relation `KStep` (below): only the pairings of `y` with `K` and the pivot's pairings with `K` matter, and
  the pivot is either a node of `K` or obtuse to `K`.
* **Citation of PE(i) in log 28 §3 and §5.2.** PE(i) is applied with the functional `λ = h∘s_y` (or `h∘s_ρ`). V12
  states PE(i) for roots that are positive at the current frame; members `σ_i ∈ K` with `⟨y,σ_i⟩ > 0` and
  `h(σ_i) ≤ h(y)` are `λ`-negative, so the statement as written does not apply. The conclusion
  `h(s_ρ z_K) > 0` still holds by the imaginary-cone form of the same theory: `K` is a simple system of `W_K`
  (Dyer), `z_K` is `W_K`-antidominant, so `s_ρ z_K` lies in the imaginary cone, where `h > 0` (V12 §1). This is a
  citation mismatch, not a gap; it is input (I2).
* **Within-bin pairings.** Two roots in one bin have pairing `1` or `2` (pairing `≥ 3` gives
  `h(y) ≥ μ_3 h(x) > 2h(x)` by dominance). Local lemma `same_bin_pairing_le_two`.

### Inputs not in Lean (stated as hypotheses of the local lemmas; labels as used by the coordinator)
* **(I1) Dominance.** For target-positive independent roots `x, y` with `h(x) < h(y)` and `p = ⟨x,y⟩ ≥ 2`:
  `y ≥ μ_p x` coordinatewise in `Π_φ`; used through heights: `μ_p h(x) ≤ h(y)`.
* **(I2) PE bound (imaginary-cone form).** For a pattern `K` (obtuse, witness `v`) and every target-positive real
  root `ρ`: `h(s_ρ z_K) > 0`, i.e. `⟨ρ, z_K⟩ · h(ρ) < h(z_K)`. In particular, if `h(y) ≥ max_K h(σ_i)` then
  `P_K(y) < Σ_K v_i ≤ 2310`, so `P_K(y) ≤ 2309` (integers).
* **(I3) Imaginary direction.** With (I2): for `u, v` as in (I1) (`h(v) > h(u)`, `q = ⟨u,v⟩ ≥ 2`),
  `⟨v − μ_q u, z_K⟩ ≤ 0`. The local layer proves the analytic step (`limit_pairing_nonpos`); the dihedral
  sequence of positive roots `ρ_m` with `ρ_m/B_m → v − μ_q u` is part of (I1)'s proof.

## 1. Local layer (`Lin28/Local*.lean`) — the interface

Fixed data for a pattern: `κ` a finite index type (positions), `G : Matrix κ κ ℤ` (Gram matrix of the pattern's
roots, `G i i = 2`, off-diagonal `≤ 0` on `K`), `K : Finset κ`, `v` with `UGCharge.Witness G K v 231`
(`|K| ≤ 10`). The moving root `y` is seen through its pairings `p : κ → ℤ`, `p i = ⟨y, σ_i⟩`.

Definitions:
* `PK K v p : ℤ := UGCharge.L K v p` — the charge `P_K(y)`.
* `defK (P : ℤ) : ℤ := max 1 (2310 − P)` — the deficit `D_K`.
* `FK (P : ℤ) : ℝ := Real.logb 2 (defK P + 4620)` — the potential `F_K`.
* `KStep G K p a c p'` — one firing of `y` seen from `K`: `p' = p − a • c`, `0 < a`, and either
  (`∃ j ∈ K, c = fun i => G i j ∧ a = p j`) (a firing at a pattern node, amplitude `a`) or
  (`∀ i ∈ K, c i ≤ 0`) (the pivot is outside `K` and obtuse to `K`). Runs: `p : ℕ → κ → ℤ`, firing data
  `jj : ℕ → Option κ`, amplitudes `aa : ℕ → ℤ`.

Interface statements (names final unless noted; `[§]` = log 28 section):

1. **[§5.1] `PK_mono`** : `KStep … p a c p' → PK K v p ≤ PK K v p'`; and **`PK_gain`**: a firing at `j ∈ K` with
   amplitude `a` gives `PK K v p + a ≤ PK K v p'`. Consequently `FK` is nonincreasing along `KStep` runs
   (`FK_mono`).
2. **[§3] `reset_contraction`** (deficit contraction per completed reset):
   `1 ≤ T → P_s + T ≤ P_e → −2310 * T ≤ P_e → P_e < 2310 → 1/7200 ≤ FK P_s − FK P_e` (the coarser `−2310 T`
   suffices: factor `1 + 1/9240`).
   **`phase_reset_contraction`**: for a `KStep` run on `[s, e)` in which every node of `K` fires, with `T` the total
   amplitude of firings at `K`, the three run hypotheses hold (`P_e ≥ −Σ_K v_i a_i^{last} ≥ −231 T`), so with
   the PE bound `P_e < 2310` (from (I2)) the contraction follows.
3. **[§4] `amp_le_neighbors`**: in a `KStep` run, a firing at `i` (amplitude `a`) at time `t`, a neighbour `j`
   (`G j i ≤ −1`), the last firing at `j` before `t` (amplitude `b₋`) and the first after `t` (amplitude `b₊`):
   `a ≤ b₋ + b₊`.
   **`amplitude_propagation`**: `K` connected with `r = |K|`; phase boundaries `b_0 < … < b_{2r−1}`, each phase
   containing a firing at every node of `K`; every firing at a fixed `i* ∈ K` in `[b_0, b_{2r−1})` has amplitude
   `< C` (in the application `C = H/H_K`: `h(y) − a·H_K > 0`, `h(y) ≤ H`). Then every firing in the central phase
   `[b_{r−1}, b_r)` has amplitude `≤ 2^{r−1} C`, and at time `b_r`:
   `defK (PK K v (p b_r)) ≤ 2310 + 2310 * 2^(r−1) * C`, hence **`FK_after_central ≤ 21 + log₂ C`** (for `C ≥ 1`;
   for `C < 1` the bound `FK ≤ 21` holds as well).
4. **[§1] Elementary height bounds** (real arithmetic; dominance enters as the hypothesis `μ_p h(x) ≤ h(y)`):
   * `sign_reversal_height`: `p ≥ 3`, `0 < h(x)`, `μ_p h(x) ≤ h(y)` ⇒ `p h(x) − h(y) < h(y)/4`;
   * `compression_height`: `0 < h(x) < h(y) < 2h(x)`, `δ = h(y) − h(x)`, `k = ⌊h(x)/δ⌋`,
     `h(a) = h(x) − kδ ≥ 0`, `h(b) = (k+1)δ − h(x) ≥ 0` ⇒ `4·h(a)·h(b) < h(x)·h(y)`, and `k + 1 ≤ h(y)/h(b)`
     when `h(b) > 0`;
   * `within_bin_halving`: `0 < h(x) < h(y) < 2h(x)` ⇒ `h(y) − h(x) < h(y)/2`;
   * `same_bin_pairing_le_two`: `p ≥ 3`, `μ_p h(x) ≤ h(y)`, `0 < h(x)` ⇒ `h(y) > 2h(x)`.
5. **[§5.3] `FK_sign_reversal`**: integers `P, P'`, real `μ ≥ 1`, `P ≤ μ · P'` (from (I3) with `q = p² − 2`,
   `μ_q = μ_p²`: `P_K(y') ≥ P_K(y)/μ_p²`) ⇒ `FK P' − FK P ≤ 12` (in fact `≤ 1`).
6. **[§5.4] `FK_compression_short`**: `P_K(δ) ≤ 0` (from (I3) with `q = 2`) ⇒ `FK (P_K x − k P_K δ) ≤ FK (P_K x)`;
   **`FK_compression_tall`**: `P_K(x) ≤ 0` (the pivot is obtuse to `K`), `0 ≤ k`, `(k+1) ≤ h(y)/h(b)` ⇒
   `FK ((k+1) P_K y − (k+2) P_K x) − FK (P_K y) ≤ log₂ (h(y)/h(b))` (via `defK_b ≤ (k+1)·defK_y`).
7. **[§5.2] `limit_pairing_nonpos`** (analytic step of the imaginary-direction comparison), as described in (I3).

### Status (2026-11-30): implemented and committed
* `Lin28/Local.lean`: `PatOK`, `PK`, `defK`, `FK`, `KRun` (fields `pos`, `fireK`, `out`), `ampK`, `PK_step`,
  `PK_run`, `pair_fire_self`, `pair_step_ge`, `pair_mono`, `pair_ge_last`, `reset_contraction`,
  `phase_reset_contraction` (hyps: `PatOK`, `KRun` on `[s,e)`, every node of `K` fires, `K` nonempty,
  `PK (p e) < 2310`), `amp_le_neighbors`, `PropData` (phases `b`, distance `d`, neighbours `nb`, bound `C` at `i*`),
  `amplitude_propagation`, `defK_after_central`, `FK_after_central` (`R ≤ 9`, `1 ≤ C`).
* `Lin28/LocalHeights.lean`: `muP`, `sign_reversal_height`, `same_bin_pairing`, `within_bin_halving`,
  `compression_height` (returns `0 ≤ h(a)`, `0 < h(b)`, `4h(a)h(b) < h(x)h(y)`, `1 ≤ k`, `(k+1)h(b) ≤ h(y)`),
  `limit_pairing_nonpos`, `FK_anti`, `FK_sign_reversal` (`1 ≤ μ`, `P ≤ μ P'`), `FK_compression_short`,
  `FK_compression_tall` (`P_K(x) ≤ 0`, `k + 1 ≤ ratio`).
* The global layer must supply `PropData` from connectivity of `K` (a BFS distance function to `i*`).

### Inputs, status (2026-11-30)
* (I1) dominance: **done**, `Lin28/LocalDihedral.lean` `dominance_height` (Accel chains, `chain_not_allpos`).
* (I3) imaginary direction: **done**, `imaginary_direction` (hypothesis: the PE bound for `z`, i.e. I2).
* (I2) PE bound: **done** (commit b6548c53), `Lin28/LocalPE.lean` `pe_bound`: `⟨ρ, z_K⟩ h(ρ) < h(z_K)` for every
  real root ρ. More generally `pe_bound_W` gives `0 < h(g z_K)` for every `g ∈ W`. The proof is the numbers-game
  induction on the inversion set; no Dyer theory is needed, and neither is injectivity of `L`.
* **The local layer is free of I1–I3:** `Lin28/LocalWired.lean` restates it under the Accel setting only.
  * Theorems: `sign_reversal_height_wired`, `same_bin_pairing_wired`, `PK_lt_wired`,
    `phase_reset_contraction_wired`, `imaginary_direction_wired`, `FK_sign_reversal_wired`,
    `FK_compression_short_wired`.
  * `FK_compression_tall` is left unwired on purpose: its hypothesis `P_K(x) ≤ 0` comes from the strategy.
  * Checks (main session, 2026-11-30): standard axioms only; strict closure 44 modules.
* Note: `Accel.f2_bound` (existing) already gives log 28 §1's sign-reversal bound `h(αx − y) ≤ h(y)/4` for states.

## 2. Global layer (other agent) — what it consumes and must build

* **States and the strategy (§1, §2)** — `Lin28/Strategy.lean`: bins `B_i = ⌊log₂(h(γ_i)/h_min)⌋`, epochs (end
  when a bin decreases), the bin-ordered witnessed folding with delayed within-bin moves, phases and completed
  resets; phase cost `2(n+1)^4` from (F) (`UGFinite.play_length`, `AccelReduce`). The number of epochs
  `E_0 ≤ nX + 1` uses §1 (every blocked/within-bin operation ends an epoch: `sign_reversal_height`,
  `compression_height`, `within_bin_halving`).
* **Causal-chain lemma (§6)** — `Lin28/Causal.lean`: `L(t) = Σ log₂(h(γ_i)/h_min)` nonincreasing; first
  modification of a position of an obtuse set needs an outside or already-changed partner with
  `h(γ_j) ≤ 2h(γ_i)`; chain bound `log₂(H/h(γ_i(t₁))) ≤ n + 1 + L(t₀) − L(t₁)`. Purely global.
* **Episodes and counting (§7, §8, §9)** — `Lin28/Count.lean`: episode ratios
  `Σ log₂ R_ε ≤ (n+1)X + (n+1)B`, `B ≤ E_0`; per-episode reset count
  `20(E_ε+1) + 7200(21 + log₂ R_ε + 12E_ε + C_ε)` from local items 2, 3, 5, 6 (contraction `1/7200`,
  `FK ≤ 21 + log₂ R_ε` after `2r−1` resets, increases `≤ 12` per sign reversal and `≤ log₂(h_old/h_new)` per
  compression, monotone otherwise); `N_{ℓ,K} ≤ 10^6(n+1)^2(X+1)`; total `≤ 10^{13} n^{17} (X+1)`.
* **Final theorem (§9–§10)** — `Lin28/Final.lean`.

The global layer applies the local lemmas by instantiating `κ` with the positions, `G` with the Gram matrix of the
current pattern roots, and `p` with the pairings of the tracked root; it must check the `KStep` side conditions
(pivot in `K` or obtuse to `K`), which is exactly log 28 §5.1 (lower firing set obtuse and containing `K`;
within-bin pivots already folded over the lower bins; affine macro-firings decomposed into allowed firings).

## 3. Checks and rules

* `python3 lean/scripts/check_closure.py QuiverMutation.Lin28.Local` must be clean (no Wide/Cap/Term).
* Standard axioms; `#print axioms` lines go to `Tests/Axioms5.lean`.
* Inputs (I1)–(I3) appear only as hypotheses of local lemmas; whether they are proved in Lean (dominance and
  PE(i) need the dihedral-root sequences and Dyer's reflection-subgroup theory) is a separate decision.
