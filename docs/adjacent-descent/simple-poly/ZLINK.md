# ZLINK: from the descents' height size Z to the input size

Agent ZLINK, 2026-12-24. Scoping note. No Lean was written or changed. Wording convention: **(Lean)** means a
theorem in the library, cited by name. **(paper)** means a proof in a written note or manuscript. **(estimate)**
means my own unproved calculation, given so the plan can be judged. Notation: `n` is the rank, `β ≥ 1` bounds
`|b_ij|`, `λ = size(n(β+2))` (Paper/Time), and `s = (maxAbs B).size` (cap-free). Both `λ` and `s+1` are
`Θ(log(nβ))` up to the `log n` term.

## 0. Answers in brief

1. **Caller.** Only the paper's Algorithm 8.1, step 6, fits the interface. Its run "Algorithm 5.2 on `(U, w_j)`"
   can be replaced by `descendEvWK` on `(U, w_j)` (LEVICT, budgeted). Hypothesis (H) implies `Valid U w_j P` with
   `P = L'⁻¹`. Two of the three fields of `Valid` are immediate. The third, `MoveInv`, follows from the formalized
   Igusa–Schiffler Hurwitz transitivity, but the connecting lemma is missing. The cap-free solver cannot call the
   descents as it is. Its heights are real numbers evaluated at `ρ`, on purpose on a wall, and real roots of height 0
   occur. With a trial-row layer added, it reduces to the paper's step 6.
2. **Z.** With the paper's heights, `Z ≤ 29 n⁴ λ` **(Lean)**. The cap-free solver's own height range is
   `27n(n(s+1)+2) = O(n² s)` levels **(Lean)**. That range is not a `Z` for these descents, because its heights are not
   integers positive on a simple system. Trial rows built with the cap-free margins should give `Z ≈ 50 n²(s+1)`
   **(estimate; missing mathematics, §2.3)**.
3. **Operations** (unit cost). One trial costs `≤ 2⁵² n⁴ Z` **(Lean, every input)**, and there are `n+1` trials.
   - With the paper's heights: `O(n⁹λ)` for an indefinite `S`, plus `O(n¹⁰ log n)` from the paper's PSD branch.
   - With the sharpened heights: `O(n⁷λ)` and `O(n⁸ log n)` respectively.
   - The step-6 descents dominate the operation count. `O(n⁶λ)` is out of reach: it would need either `O(1)` trials
     or `Z = O(nλ)`.
   - For comparison, `rational_seven` already gives `O(n⁷(s+1))` blocks for the whole cap-free solver **(Lean)**.
   - Bit operations are estimates only (§3). With a new size cutoff they come to `O(n¹⁷λ³)` with schoolbook
     arithmetic and the paper's heights, against the paper's proved `O(n²⁶λ⁴)`.
4. **Plan.** Phase 1 is about 1300 Lean lines, glue only, with no new mathematics. It yields a decider with an iff
   theorem and a unit-cost bound on step 6. Phase 2 (`Z = O(n²λ)`) needs a written proof first. Bit costs are not
   recommended for now (§4).

## 1. Which decider can call the descents, and whether `Valid` matches

**Descent interface (Lean, `SimpleDesc/`).**
- `Valid U h₀ P` (`Valid.lean:145`) has three fields:
  - `mv : MoveInv (U+Uᵀ) (col P)`: the columns are real roots, they generate `W(U+Uᵀ)`, and every `e_k` is `±w·π_l`
    (`Moves.lean:75`);
  - `obtuse`: `(π_a, π_b) ≤ 0` for `a ≠ b`;
  - `pos`: `h₀·π_a > 0`.
- The extra hypotheses of the theorems are `U i i = 1`, `|h₀ j| < 2^Z` and `1 ≤ Z`.
- `descendEvW_valid` (`EvictRepMain.lean:82`): on valid input the run is not `.rejected`, and an `.ok E h` output has
  `E = MtᵀUMt` with `col Mt j = col P (σ j)`.
- `descendEvW_evFuel`: no `.outOfFuel` at the standard fuels.
- `descendEvWK_valid_std` (`EvictCostWMain.lean:72`): the budgeted rule equals `descendEvW` on valid input.
- `descendEvWKC_val_std` and `descendEvWKC_cost_le` (`:114`): on every input, the costed run computes `descendEvWK`
  and costs at most `2⁵² n⁴ Z`.
- PHASE has the same interface (`descendPhKL_phaseFuel_valid`), but its budgeted cost is `2.7·10¹⁰ n⁶ Z`
  (`PhaseCostKMain.lean`). LEVICT is therefore the descent to use.

**Paper, Algorithm 8.1 step 6** (`Paper/Main/Alg.lean`, `Step6`). The step runs Algorithm 5.2 on `U = companionAt B o`
and on the trial rows `w_j = round(𝓜(x − t_j y))` for `j = 1..n+1` (`trialRow`). It answers yes iff some run outputs
`W` with `GoodV (WᵀUW)`. What is known at the start of step 6 is the existence of a good `j`.
`thm_6_3_frame` (`Heights/Thm63Frame.lean:410`) supplies, for some `j`:
- a frame `(E', L')` (`Paper.IsFrame`: `E'` Euler, `U = L'ᵀE'L'`, columns of `L'` real roots of `E'+E'ᵀ`);
- a real row `ψ` with `ψ_i ≥ 𝓗^{2n+3}` and `w_j = ψL'` exactly (the sign is absorbed into `L'`);
- bounds `|L'⁻¹| ≤ 𝓗^{2n+3}` and `|E'| ≤ D`.

`thm_6_3_input` (`Heights/Setting.lean:70`) gives the same fact as `HypH` (`Descent/Complete.lean:276`) for the
input quiver.

**Field-by-field match, with `h₀ = w_j` and `P = L'⁻¹`** (`Π` is the simple basis `f_i` of the appendix proof,
written in input coordinates):

| `Valid` field | known at step 6? | how |
|---|---|---|
| `pos` | yes | `w_j·L'⁻¹e_a = ψ_a > 0`; cast from the real identity `w_j = ψL'`. If `HypH` is used with `w = −ψL`, take `P = −L⁻¹`; `MoveInv` and `obtuse` are invariant under `P ↦ −P` (`moveInv_negate`). |
| `obtuse` | yes | `L'⁻ᵀ(U+Uᵀ)L'⁻¹ = E'+E'ᵀ` (`frame_iso`), and `E'` is obtuse (`IsEuler`). |
| `mv` | **not stated, derivable** | `IsFrame` does not say that the reflections in the columns of `L'` generate `W(E')`. See below. |
| `U i i = 1`, `|w_j i| < 2^Z`, `1 ≤ Z` | yes | `companionAt_isUnitri`; `thm_6_3_input` gives `|w_j i| ≤ 3𝓗^{4n+6}`. |

**`mv` from the frame.** Use `frame_reflProd` (`Paper/Cert/Certificate.lean:62`): the reflections in the columns of
`L'` multiply to `cox E'`. Together with `IsEuler.skew/upper/cartan_eq/coxeter_eq`, this is exactly the hypothesis
of `ST.hurwitz_transitive` (`ST/Hurwitz.lean:810`, Igusa–Schiffler Thm 1.4). The resulting braid word turns
`(e_k)` into `(±col L' k)`.

A Hurwitz letter is `MoveInv.move` followed by a swap (`moveInv_comp_perm`), so `MoveInv (E'+E'ᵀ) (col L')` holds
by induction from `moveInv_init` and `moveInv_negate`. Then `MoveInv.isWgen_iff` gives `W' = W(E')`. Conjugating by
`L'` (as in `Valid.trW`, `reflMat_transport`) gives `MoveInv (U+Uᵀ) (col L'⁻¹)`.

`IsTransport` (AnyClass; the cap-free solver's frame) contains the generation clause but not "every orbit of simple
roots is met". With multiple edges, distinct simple roots can lie in distinct `W`-orbits, so that clause is needed
too. The Hurwitz route gives both clauses. **No such lemma exists in the library** (grep: `hurwitz_transitive` is
used only inside `ST/`, `Skew/ST/`, `CK/`).

**Converse.** `HypH ⇒ Valid` is what the decider needs. The converse is not needed: `Valid` does not force `PᵀUP`
to be triangular in any order. I did not check whether it can fail.

**What replaces the paper's descent theorems.**
- Completeness and endpoint (`thm_5_11`, `prop_5_12`): replaced by `descendEvWK_valid_std` + `descendEvW_valid` +
  `descendEvW_evFuel`. These give an `.ok V h` output with `V = relabel σ E'`. `GoodV V` then follows as in
  `Main/Complete.lean:328–360` (`indefinite_congr`, `isConnected_of_frame`).
- Termination and cost (`thm_5_8`, `rowBound`): replaced by `descendEvWKC_cost_le` and `descendEvWKC_val_std`.
- Soundness on every input (`prop_5_4`, then `lemma_2_9`, then `prop_4_6` in `Main/Sound.lean:87`): **two missing
  pieces.**
  1. `descendEvWK_sound` does not exist. Only `descendEvW_sound` exists, and the budgets add rejections only.
  2. The output `V = MtᵀUMt` is obtuse with unit diagonal, but it is **not necessarily upper triangular**. The
     simple descents use general column operations, not slot exchanges. The decider must find an acyclic order `τ`
     of `V`'s quiver (`O(n²)`) and reject if none exists. Then `(relabel τ V, (Mt∘τ)⁻¹)` is a `Paper.IsFrame`:
     `descendEvW_sound` gives `e_k = ±W·col Mt l` with `W` generated by the columns of `Mt`, and transport by
     `Mt⁻¹` makes the columns of `Mt⁻¹` real roots of `V+Vᵀ`. On valid trials `τ = σ⁻¹` always exists.

**Cap-free solver** (`Plane/Free`, `rational_seven`). Its descent uses the real height `h = A + F` at `ρ`
(stop-free `short.tex` §1). This row is on a wall by design: its §1 example has two real roots of height 0. The
descent is instead guarded by the window and mass tests (`Correct.bounds`, `Periods`). So `pos` fails in general,
and `h₀` is not even an integer row. The simple descents reject a zero height at the start.

To call them, one must add the paper's §6 layer: `n+1` off-wall rows `A + t_jF` (paper: `x − t_jy`), scaled and
rounded. At that point the call is the paper's step 6 with the cap-free selector, front end and PSD game. Phase 2
of §4 describes this variant. It is not a separate interface.

## 2. Z in terms of the input

### 2.1 Paper heights (proved)
- `thm_6_3_input` / `thm_6_3`: `|w_j i| ≤ 3𝓗^{4n+6}`, with `𝓗 = (nD)^{2n²}` and `D = n!(β+2)ⁿ+1` **(Lean)**.
- `thm_6_3_bits`: `size|w_j i| ≤ 2 + (4n+6)·2n²(n+1)(size n + size β + 2)` **(Lean)**.
- `size_Hn_le` (`Paper/Time/Arith.lean:126`): `size 𝓗 ≤ 4n³λ`. `Zrow_le` (`:156`): `Zrow n β ≤ 29 n⁴ λ` for
  `n ≥ 2`, where `Zrow = size(2𝓗^{4n+6})` is the bound used by Paper/Time for the trial rows.

So `Z = Zrow n β + 1 ≤ 29n⁴λ + 1 = O(n⁴λ)`.

### 2.2 Cap-free heights (proved, but not usable as Z)
- `sharp_start` (`Plane/Free/SharpScale.lean:65`): every initial height is at most `2^{sharpK n s}·δ`, with
  `sharpK = 27n·(n(s+1)+2)` **(Lean)**.
- `Words.sample_certificate` (`RationalWords.lean:132`): grid exponents `≤ 3·10⁶ n⁵(s+1)` **(Lean)**.

`sharpK = O(n²s)` is the log-range of real heights, measured above a floor `δ`. Columns below `δ` may have height 0.
It plays the role of `Z` in the cap-free epoch count, but it is not an integer `h₀` satisfying `Valid`.

### 2.3 Trial rows with cap-free margins (estimate; missing mathematics)
Rerun the appendix proof of Thm 6.3 with the cap-free lower bounds in place of the Liouville bound 6.2(b). Let
`D_c = 2^{n(s+1)+2}` (seven.tex).

- **Margin input.** The appendix gives `X_iY_i = −|K(U)₁₁|·K(E')_ii`.
  - `K(U)₁₁ = κ(Le₁)` and `K(E')_ii = κ(f_i)` are values of `κ(v) = vᵀK v` on real roots. The congruence
    `K(U) = LᵀK(E)L` holds because `det L = ±1`.
  - `Correct.bounds` (`Plane/Free/Correct.lean:69`, from `cofactor`, `space_bounds`) gives `|massK v| ≥ τ²` on real
    roots **(Lean)**.
  - `mass_eq` (`Geometry.lean:105`) gives `A·F = q·massK(Lv)`.
  - Hence `|X_iY_i| ≥ τ⁴`, with `τ = (ρ−1)/(1+ρ)^{2n+2} ≥ D_c^{-8n}` (seven.tex; `SharpScale.tight_scale`).
- **The rest of the appendix argument** (my constants):
  - `δ̂ ≥ D_c^{-4n-1}`, from `ρ−1 ≥ D_c^{-4n}`;
  - `p_i ≥ δ̂τ²/(2D_c) ≥ D_c^{-20n-3}`;
  - columns of `L'` have entry sum `≤ D_c^{5n}·D_c²/p_i`, using `|K| ≤ D_c^{5n}` from `pencil_bound`;
  - `Λ ≤ D_c^{25n+8}`, using `U⁻¹` row sums `≤ D_c` and `|E'| ≤ D_c`;
  - `𝓜 ≈ 2nΛ/min p ≈ D_c^{45n+12}`;
  - `|w_j| ≤ D_c^{50n+14}`.
- **Result.** `Z ≈ (50n+14)(n(s+1)+2) = O(n²λ)`. The precision of `ρ̂` needed is `≈ D_c^{-5n}`.

**Missing before this is a result:**
- a written proof with exact constants;
- the identification of the paper's rows `x, y` (anchor 1) and `K(E')` with the cap-free `A, F`, `massK` and
  `SpectralData` normalization (`mass_eq` covers the congruence);
- `|E'| ≤ D_c` for the simple basis `E' = FᵀEF`. The paper proves this with its own `D` (Lemma 6.2(a), trace
  argument), and the same argument works with `D_c`.

No new deep mathematics is needed: every ingredient above is formalized. Note that Liouville alone with the sharper
conjugate bound `D_c^{5n}` gives only `Z = O(n³λ)`, because the norm costs a factor `n`. The structural bound
`τ²` is what removes that factor.

## 3. End-to-end counts

Unit cost means one exact integer or rational operation (the `Costed` model of `descendEvWKC`). Let `T(Z) = 2⁵²n⁴Z`
be the cost of one budgeted LEVICT run on every input **(Lean)**. Step 6 costs `(n+1)·T(Z)` plus `n+1` checks of
`O(n³)` each (acyclic order, connectivity, and indefiniteness: if some `|V_ij| ≥ 3` then `V` is indefinite; otherwise
eliminate).

| variant | Z | step 6, unit ops | whole decider, unit ops |
|---|---|---|---|
| Alg 8.1 + LEVICT, paper heights | `29n⁴λ` (Lean) | `(n+1)2⁵²n⁴Z ≤ 2⁵⁸n⁹λ` (arithmetic from Lean bounds) | `O(n⁹λ + n¹⁰ log n)` |
| same, sharpened heights (§2.3) | `≈50n²λ` (estimate) | `O(n⁷λ)` | `O(n⁷λ + n⁸ log n)`; `O(n⁷λ)` with the cap-free PSD game |
| cap-free `rationalC` (reference) | n/a | n/a | `≤ 1.26·10⁸ n⁷(s+1)` blocks (Lean) |
| paper Alg 8.1 as proved | `29n⁴λ` | (bits) `rowBound ≤ 10¹²n²⁵λ⁴` | (bits) `≤ 6·10²¹ n²⁷λ⁴` (Lean `thm_8_3`) |

**What dominates.** The step-6 descents. The front end (steps 1, 3–5) takes about `O(n⁶λ)` unit operations by my
estimate: `O(n⁴λ)` bisections at `O(n²)` each, plus `O(n⁴)` for adjugates and interpolation. This is not bounded
in Lean in a unit model, because Paper/Time charges bits.

**The PSD branch.** It runs steps 1, 3–6 on `n` quivers `B̂_v` of rank `n+1`. Since `|b_ij| ≤ 2` there, `λ` is
`O(log n)` (proof of Thm 8.3), which gives the `n¹⁰ log n` and `n⁸ log n` terms.

**Why `n⁷` and not `n⁶`.** The total is `(n+1)·n⁴·Z`. In the trial-row analysis `Z` is `Θ(n²λ)` because
`log(1/τ) ≈ (2n+2)·log(1+ρ)`, and `log ρ` can be `Θ(nλ)`. Interleaving the trials does not help in the worst case:
negative inputs run all of them. So the simple descents match `rational_seven`'s exponent but do not beat it in
operation count.

**Bit operations (estimates, nothing formalized).**
- *Size bound on valid trials.* Every column of a valid run is a positive real root with height `≤ H₀`, so its
  `Π`-coordinates sum to `≤ H₀`. Entries of `E` are then `≤ H₀²·D`. Inside a call, `‖U_call‖₁ < 3H₀/2`
  (PHASE-PROOF §11), and fold rationals have denominators dividing `det G_FF ≤ (m+1)^m`. So all numbers have
  `O(Z + nλ + n log n) = O(Z)` bits. This is my observation and is not in PHASE or LEVICT.
- *Validity-free bound.* PHASE-PROOF §11 gives only `O(log s + n²Z²)` bits. Using it makes the result worse than
  the paper: `O(n²⁹λ⁵)` with schoolbook arithmetic.
- *Needed rule change.* Add a size cutoff (reject when a number exceeds `c·Z` bits), and prove it never fires on
  valid runs.
- *Totals with the cutoff.*
  - Schoolbook, `O(n⁵Z³)`: `O(n¹⁷λ³)` with paper heights. The paper's front end is `ndBill ≤ 2·10¹² n¹⁵λ³` (Lean),
    so this total is `O(n¹⁷λ³)`, plus `O(n¹⁸ log³n)` for the PSD branch, against the paper's `O(n²⁶λ⁴)`.
  - Sharpened heights give `O(n¹¹λ³)` for step 6. The paper's front end, `n¹⁵λ³`, would then dominate. Its
    precision `O(n⁴λ)` is set by the Liouville margins of steps 3–5, so it would also have to be replaced.
  - Fast multiplication: `Õ(n⁵Z²)`, which is `Õ(n¹³λ²)` or `Õ(n⁹λ²)`. The cap-free estimate in RUNTIME.md is
    `Õ(n¹⁰b²)`, also unformalized.

## 4. Lean plan

**Phase 1: Alg 8.1 with LEVICT, paper heights.** Directory proposal: `lean/QuiverMutation/Paper/Simple/`. No new
mathematics; every step reuses cited theorems.

| file | content | lines |
|---|---|---|
| `FrameMoveInv.lean` | `moveInv_of_frame : IsUnitri U → IsFrame U E L → MoveInv (U+Uᵀ) (col L⁻¹)`, via `frame_reflProd`, `hurwitz_transitive`, `MoveInv.move`/`moveInv_comp_perm`/`moveInv_negate`, `MoveInv.isWgen_iff`, `L`-conjugation | 200 |
| `HypValid.lean` | `valid_of_frame_row : IsFrame U E L → (w = ψL, ψ>0) → Valid U w L⁻¹`. Also `valid_output`: an `.ok V h` output equals `relabel σ E` | 150 |
| `EvWKSound.lean` | `descendEvWK_sound` on every input (the budgeted rule only adds rejections; adapt `descendEvR_sound` through `descendEvL3Run`) | 150–250 |
| `OutFrame.lean` | computable `eulerOrder? : Mat n → Option Perm` (topological sort; reuse `someExt`/order code if suitable) with spec; `isFrame_of_output`: sound output + order `τ` gives `IsFrame U (relabel τ V) (Mt∘τ)⁻¹` | 200 |
| `Alg.lean` | `Step6S` / `runCoreS` / `alg81S`: `Alg.lean` with step 6 = `descendEvWK (evFuel n Z) U w_j (outerFuel n Z) …` at `Z = Zrow n β + 1`, then `eulerOrder?` and `GoodV` | 120 |
| `Sound.lean`, `Complete.lean`, `Thm.lean` | `runCoreS_sound`: copy of `Main/Sound` with `OutFrame` in place of `prop_5_4`. `runCoreS_complete`: copy of `Main/Complete:328–360` with `thm_6_3_frame` + `HypValid` + `descendEvWK_valid_std` in place of `thm_5_11`/`prop_5_4`. `thm_8_2_simple`: `alg81S C B = true ↔ MutationAcyclic B` | 350 |
| `Cost.lean` | step-6 unit bound `≤ (n+2)(2⁵² n⁴ (Zrow n β+1) + c n³) ≤ 2⁵⁹ n⁹ λ` from `descendEvWKC_cost_le`, `Zrow_le`; `#print axioms` file | 100 |

Total about 1300–1400 lines.

The only real proof work is `FrameMoveInv` and `EvWKSound`. Everything else is restating proved facts.

Caveat on the cost theorem: Phase 1 bounds step 6 only. An end-to-end unit-cost theorem would need a unit-cost
recosting of Paper/Time's front end (`ndBill`), whose bills charge bit lengths even for additions (about 1000+
lines). Alternatively, swap in the cap-free front end, which is already costed in blocks.

**Phase 2: sharpened heights (`Z = O(n²λ)`).**
- First, a written proof of §2.3, as a paper note (`thm_6_3_sharp`): rows `w_j = round(𝓜_c(x − t_j y))` with
  `𝓜_c = D_c^{O(n)}` and precision `D_c^{-O(n)}`, at least one `j` giving (H), and `|w_j| ≤ D_c^{O(n)}`.
- Then Lean, about 600–900 lines: reuse the `thm_6_3_frame` skeleton, `Correct.bounds`, `mass_eq`, `pencil_bound`
  and the `SharpScale` estimates.
- Result: step 6 in `O(n⁷λ)` unit operations.
- Combined with the cap-free PSD game and front end instead of the paper's step 2, the whole decider would be
  `O(n⁷λ)`. That equals `rational_seven`'s exponent but uses a different descent; there is no asymptotic gain.

**Phase 3: bit costs (not recommended now).** This needs:
- the valid-run size lemma of §3 (new, but short on paper);
- a size cutoff in `descendEvWK`, with proof that it never fires on valid runs;
- a bill-parametric costed LEVICT carrying bit lengths of `E`, `h`, `U_call`, the base vectors and the fold
  rationals.

LEVICT-PROOF §0.3 itself calls this bookkeeping "not a candidate for formalization". Estimate: 3000+ lines.

**Missing mathematics, summarized.**
- Phase 1: none (glue only).
- Phase 2: the sharpened Thm 6.3 of §2.3 (unproved here; sketch only).
- Phase 3: the `O(Z)`-bit valid-run lemma, plus the cutoff rule.
