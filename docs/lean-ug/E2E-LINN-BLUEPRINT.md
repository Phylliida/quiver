# E2E-LINN blueprint: deciding mutation-acyclicity with the n⁵ descent, end to end

Owner files: `lean/QuiverMutation/E2E/*.lean` (namespace `QuiverMutation.E2E`), this file, `e2e-journal.md`.

## 0. Survey: how `decidePoly` is proved (the parts LinN must replace)

`decidePoly = decideP unitDecider` (`DecideFinal.lean`). `Comp.decideCompC` splits off the component of vertex 0
(`Comp.closure`, `Comp.subM`), answers it with `decideConnC` (= `decideUnitC B || decidePW' B`), and recurses on the
rest (`mutationAcyclic_iff_split`). `decideConnC_iff`: an acyclic seed `Q₀` of a YES input is connected; PSD Cartan
⇒ `compSys_of` ⇒ `decideUnitC_complete`; otherwise `isWild_of_not_psd`, `spectralData_nonempty`,
`decidePW'_complete`.

`decidePW' B' = anyL (candidates B') (runSeed' B')` (`DecideWildRoot.lean`), `val_decidePW'` reduces to
`DecideW.decidePW` (`DecideWild.lean`). For `σ ∈ candidates B'` (SELECT, one order `Sel.plusOrder B'`),
`U = companionAt B' σ`, `Φ = reflProd (U+Uᵀ) simple`, and for each of the `4n²(2n+1)` grid choices
`ch = (r₊, r₋, sg, ε, j) ∈ choices n`, `runOne`: exact oracle of `ψ = sg • psiF (adjC Φ) r₊ r₋ ε (2n+1) j t`
(`t^{2n+1} = ρ`), start `Γ₀ = normPos ψ ∘ e`, computable ACCEL-R `Accel.accelC` with budget `budW`, then
`certStageC` on the output (triangular order, Gram matrix, Neumann inverse, doubling search `m = 2^i ≤ 2^fuelW`
with cap `capW`, `checkC` against `Uᵀ − U`).

* **Soundness** (`decidePW_sound`) uses only the final certificate: `certStageC_sound` ⇒ `Accepts U` ⇒
  `Certificate.mutationAcyclic_of_check` on `Uᵀ − U = relabel σ B'` (`transpose_sub_companionAt`). The run is
  irrelevant for soundness.
* **Completeness** (`decidePW_complete`): `select_stage` gives `σ ∈ candidates B'`, transport `L` with
  `SeedHyps` (`hgram : Lᵀ (companion B₀) L = U`, `hU`, `hcox`, `hroots`, `hgenL`) and the λ₊ test `PassPlus`.
  Then `cert_stage_alg` (`DecideWildCert.lean:452`), whose proof is the template here:
  (i) **start state**: `TF.descent_start_inv` gives `DInv B₀ φ_u (L ∘ normPos ψ ∘ e)` (real roots, unimodular,
      reflections generate `W`), from `hψall : ev ψ v = η · ev (phiU sd u) (L v)` (`psiF_phiU`) and genericity of
      `u` (`exists_good_grid`, `hugen`);
  (ii) **beacon / chamber**: `gstar` gives `w₀` with `IsW (cartan B₀) w₀`, `PosSys B₀ φ_u = WPos B₀ w₀` and the
      simple-root floor `g ≤ φ_u(w₀ e_v)/√u`, `g = min δ 2 · √(ν_low |ℓ⁺·y⁺|)`;
  (iii) **caps**: `Caps.caps_closed` + `Accel.caps_height`: `|ψ(e_a)| ≤ H := η √u g · BnC n β`. So in ψ-units
      every positive root has height `≥ η√u g = H/BnC`, and `X = log₂(H₀/h_min) ≤ log₂ BnC ≤ size BnC ≤
      103 (n+1)⁵ (size β + 1)` (`size_BnC`);
  (iv) **budget/certificate**: `accel_input_affineF_at` runs ACCEL-R (cost ≤ `budW`, `le_budW`) and returns `Γ''`
      with `L Γ''_i = w₀ e_{π i}`; from this alone the proof derives `CertFactsAlg` (`chamber_order`, `gset_core`,
      the λ₊ dominance `hbig`/`hpat`), and `decidePW_complete` finishes with the doubling-search level
      `i ≤ fuelW`, the caps `hcaps`, `certStageC_complete`.

ACCEL-R computes in the input frame (`U + Uᵀ`, `ψ`); `AccelTransport.lean` (`FrameChange`, `accelC_tr`) shows the
loop commutes with `Γ ↦ L ∘ Γ`. LinN (`LinN.LStepN`, relational, on `St B φ`) has no input-frame version yet.

Key observation for LinN: `LStepN hmin` depends on the state only through `bil (cartan B)` (pairings, `AS`,
`pS`, `PSDon`), `ev φ` (heights, bins `⌊log₂(h/h_min)⌋`, `hαS`, `Blocked`, `macroNew`, `divK`, `IsThick`,
`normPos`) and linear operations. With the **target functional `φ_t := η • φ_u`** (instead of `φ_u`) the frame
change has `η = 1`: `ev ψ v = ev φ_t (L v)`, `bil (cartan B₀) (L x) (L y) = bil (U+Uᵀ) x y`, so every ingredient
is literally equal and no scaling lemma for `BStep` is needed. `PosSys B₀ φ_t = PosSys B₀ φ_u`, so the chamber
`w₀` and `DInv` carry over.

**`h_min` in the input frame.** LinN's bins need `h_min`; the true minimum is hidden. Take the intrinsic
`hminU n β ψ := (Σ_a |ψ(e_a)|) / (n · BnC n β)`. Then `hminU ≤ H/BnC ≤ φ_t(w₀ e_i)` (caps), `hminU > 0`, the start
heights are `≤ H₀ := Σ_a |ψ(e_a)|`, and `log₂(H₀/hminU) = log₂(n · BnC n β)`.

**`ρ` in the input frame.** `rhoU U := sSup {x : ℝ | (realPoly (berk n Φ)).IsRoot x}`; for YES inputs it is
`sd.ρ` (`seed_oracle_inputs`: `sd.ρ` is a root and dominates all complex roots). `tU U := rhoU U ^ (1/(2n+1))`.

**Acceptance.** "Reaching an acyclic Gram matrix" alone is not a certificate (Gram congruence does not imply
mutation equivalence). The halted state is accepted iff `certStageC` passes on it: the triangular order exists
(acyclic Gram matrix) and Theorem A's test passes at some `m = 2^i ≤ 2^fuelW`. This is sound for any state, and
complete for the chamber basis `Π_φ`, which is where every halted LinN run ends (`halt_piN`).

## 1. Target (B): step-level end-to-end theorem

### Definitions (`E2E/Strategy.lean`, `E2E/Decide.lean`)

* `GCfg n` (raw state `st : Fin n → Vec n` + the LinN control fields), and the **generic batched strategy**
  `GStep A φ hmin`, `GCounted A φ hmin`, `GRun`, `GHalted` over an arbitrary symmetric integer form `A`: a
  verbatim copy of `LinN.StrategyN` / `Lin28.Strategy` definitions (`gpr, gbin, GBad, GWBad, GClean, GFoldRoot,
  GBlocked, glow, gfireV, gmacroNew, gIsThick, gmoveV, gAS, gpS, ghαS, gview, gfresh, gbcfg, GFoldStep`), with
  `bil (cartan B)` replaced by `bil A`. `LinN.BStep`, `BCfg`, `Kind`, `IsMacro`, `GoodN` are reused (already
  pairing-level).
* `beaconN U ch`, `startU ψ := normPos ψ ∘ e`, `hminU n β ψ`, `rhoU`, `tU` as above;
* `NN n s := 4·10⁹ · (n+1)¹⁰ · (s+2)` (counted-step budget, `s = size (maxAbs B')`);
* `RunAcceptsN U β N ch :=` ∃ `T g`, `g 0 = ginit (startU ψ)`, `GRun (U+Uᵀ) ψ (hminU n β ψ) g T`, `g T` halted,
  `#{t < T | GCounted …} ≤ N`, and `(certStageC U Φ (capW n β) (fuelW n β) (g T).st).val = true`;
* `WildYesN B' := ∃ σ ∈ candidates B', ∃ ch ∈ choices n, RunAcceptsN (companionAt B' σ) (betaW B')
  (NN n (size (maxAbs B'))) ch`;
* `ConnYesN B := n = 0 ∨ (decideUnitC B).val = true ∨ WildYesN B`;
* `YesN : (n : ℕ) → Mat n → Prop` (component of 0 by `ConnYesN`, rest recursively; as `ReadableYesAll`).

### Theorems

* `yesN_iff : IsSkew B → (YesN n B ↔ MutationAcyclic B)` (main, standard axioms, no hypotheses).
* `wild_every_run`: if `B'` is skew, connected and `mutateSeq ks B₀ = relabel π B'` with `B₀` upper labelled,
  connected, wild, then for `σ ∈ candidates B'` and some `ch ∈ choices n`, **every** run `g` of `GStep` from
  `ginit (startU ψ)` has `≤ NN n s` counted steps, and if it halts, `certStageC` passes on its end state.

### Why relational (∃ halted run within budget) plus an every-run theorem

LinN is a nondeterministic relation over real heights; it has no computable implementation yet (that is (A)).
The `∃ run` rule is the exact analogue of `FramesYes`/`ReadableYes`, is correct in both directions, and isolates
the descent. The every-run theorem makes it implementation-independent: any deterministic procedure that follows
`GStep` (any batch order / firing node), aborts after `NN` counted steps and runs `certStageC` on the halted state
is correct (sound by the certificate; complete at the SELECT order and the good grid point). A computable
wrapper would need the exact oracle plumbing of (A) first.

### Proof plan and reused lemmas

1. **Bridge** (`E2E/Strategy.lean`): `raw : CfgN B φ → GCfg n`; `gstep_raw_iff : GStep (cartan B) φ hmin (raw c)
   (raw c') ↔ LStepN hmin c c'`, same for `GCounted`/`CountedN` (definitional, plus `Subtype.ext` for `c'.st = c.st`).
   **Lift** `gstep_lift (hs : Setting …) : GStep (cartan B) φ hmin (raw c) c'r → ∃ c', raw c' = c'r ∧ LStepN …`
   (validity via `macro_valid`, `fire_valid`, `step_pos`, `bcfg_goodN`, `pS_pos`, `Lin28.bin_lt_ht`, as in
   `progressN`).
2. **Transport** (`E2E/Transport.lean`): `trC L c`; with `Lᵀ A L = A'`, `ev ψ = ev φ ∘ L`, `IsUnit L.det`:
   `gstep_tr_iff : GStep A' ψ hmin c c' ↔ GStep A φ hmin (trC L c) (trC L c')`, same for `GCounted`.
   Uses `Accel.bil_mulVec`, injectivity of `L *ᵥ ·`.
3. **Wild core** (`E2E/Wild.lean`): copy of the `cert_stage_alg` proof up to `gstar`, then: `Setting B₀ φ_t w₀
   hminU` (`height_ge_of_simple`), start `St` from `TF.descent_start_inv`, `LinN.linN_main` (∃) and
   `LinN.linN_every_run_init` (∀), transported by 1–2 with `L⁻¹`; `CertFactsAlg` for any `Γ` with
   `L Γ_i = w₀ e_{π i}` (copy of the second half of `cert_stage_alg`; inputs `chamber_order`, `gset_core`,
   `rows_facts`, `separate`, `sum_le_cap`, `pattern_smul`, `pos_iff_of_big`, `sigma_sgn`).
4. **Decision** (`E2E/Decide.lean`): soundness = `certStageC_sound` + `transpose_sub_companionAt` +
   `Certificate.mutationAcyclic_of_check`; completeness = `select_stage` + wild core + `rhoU = sd.ρ` + the tail
   of `decidePW_complete` (`certStageC_complete`, `hcaps`); budget: `size_BnC`, `size_betaW_le`,
   `logb_le_size`; components as `readableYesAll_iff` (`Comp.mutationAcyclic_iff_split`); connected case as
   `decideConnC_iff` (`decideUnitC_sound/complete`, `compSys_of`, `exists_acyclic_seed`).

Estimates: Strategy 300, Transport 200, Wild 500, Decide 300 lines (≈ 1300).

## 2. Target (A): cost-level `decidePolyN`

`decidePolyN = decideP unitDeciderN` with `decidePW'` replaced by `decidePWN'`: same SELECT, `runSeed'` with
`runOneN` = exact oracle, **computable LinN** `linNC O (U+Uᵀ) …` with counted budget `NN`, then `certStageC'`.

Missing pieces:
1. `linNC`: deterministic implementation of `GStep` with the exact oracle (`Accel.RawO`): bins = sign tests
   `ψ(x) − 2^k hminU` (linear in ψ, coefficients from `Σ_a |ψ e_a|`), `Blocked`/`TPos` (linear), `IsThick` and
   `divK` (reuse `Accel.macroNewC`, `cDiv`), PSD tests on Gram submatrices (`psdCost`), batch bookkeeping.
   ~1200–1800 lines incl. `val` = a `GStep` run (`linNC_spec`).
2. Entry caps along runs (state entries ≤ `eW`-type bound from heights ≤ H₀ and finiteness, as `capOK`): reuse
   ACCEL-R's cap argument, ~200 lines.
3. **Uncounted steps** (rounds, `affCont`): rounds ≤ non-round steps + 1 (`no_round_round`); `affCont` chains need
   a new bound, or execute each affine block with ACCEL-R's fueled `Affine.affMacroF` (cost `CFPS ≤ Z^160`) and
   prove it realizes the `affStart/affCont` chain. New proof, ~400–800 lines.
4. Cost wiring as `DecideWildRoot`/`DecideWildPoly`/`DecideP`: ~400 lines.

Exponent estimate (`Z = n + size β + 2 ≤ n+s+3`): per counted step ≤ `Z^161` (one affine block / one Euclidean
`cDiv ≤ Z^142` times `n` oracle sweeps), counted steps ≤ `NN ≤ Z^12`, grid `Z^6`: wild branch ≈ `Z^179`
(vs `Z^262·Z^6` now), root tests `Z^122` unchanged. Expected `cost ≤ (n+s+3)^{≈185}` vs `272`. Total (A)
≈ 2500–3500 lines; the uncounted-step bound is the only new mathematics.

### (A) status — owned by helper "A" (files `E2E/A_*.lean`, namespace `QuiverMutation.E2E.A`)

Updated 2026-11-30 (session 1). Journal: `docs/lean-ug/e2e-A-journal.md`. All declarations below build, use only
standard axioms (`Tests/Axioms5.lean`), no sorry.

**Item 3 (uncounted affine steps): solved by a closed-form jump, not by a count.** `affCont` chains are genuinely
exponential (positive level: ~`2^b` firings inside one bin), and the relational block also ends at a **bin drop**
of `y`, which `affMacroF` does not know. Solution (`A_Ext.lean`): a *phantom node*. In dimension `n+2`, lift
`y ↦ (Γy,1,1)`, `k ↦ (Γk,0,0)`, form `extA A = A ⊕ [[2,0],[0,0]]`, functional `extφ = (φ, θ/2, −θ/2)` and add
`ζ = (0,1,0)` to `S`: pairings/heights of real positions are unchanged, `⟨y,ζ⟩ = 2` is invariant, so the T-test at
`ζ` is exactly `h(y) ≤ θ`. With `θ = 2^b h_min = ev φ w / D` the extended oracle costs one original query.
* `A_Ext.lean`: `affJump` (= `affMacroF` on the lifted state), **`affJump_spec`** (returns the end of a floored
  legal play `TReach` stopping at a blocked pair, `h(y) ≤ θ`, or exhaustion: `EndT`), **`cost_affJump_le`**
  (`≤ CFP (n+2) (max a 2) (size (max E 1)) (X+1) Co`, oracle queries on entries `≤ 2V(D+W)`), `reach_back`,
  `extOracle`.
* `A_Fold.lean`: `GPath c c' k` (paths of `GStep` with `≥ k` counted steps), frozen-data lemmas
  (`glow_agree`, `gAS_agree`, `gfoldRoot_agree`, `gpS_fire`), `affCont_step`, `affCont_chain`,
  **`cont_spec`**: affine jump + at most one boundary firing (`fixCfg`) = a path of `affCont` steps to a
  configuration admitting **no** `affCont` step (`NoCont`), i.e. the endpoint of a maximal continuation.

**Deterministic macro-step and the total step bound (`A_Jump.lean`).** `jumpN A φ h_min O D w X : GCfg n →
Option (GCfg n)` (noncomputable spec; classical decisions, deterministic choices `firstOf`/`firstPair`): blocked or
within move; batch firing; round + first batch firing; fold firing; `affStart` + continuation; continuation.
* **`jumpN_halt`** (no hypotheses): `jumpN c = none → GHalted c` (the HaltSpec).
* **`jumpN_spec`** (under `JHyp`: symmetric form, `0 < h_min = ev φ w / D`; and `Inv c`: `⟨γ_k,γ_k⟩ = 2`,
  `h_min ≤ h(γ_k) ≤ h_min 2^X`): `jumpN c = some c'` ⇒ `GPath c c' k`, `k ≥ 1` if `NoCont c`, `NoCont c'`.
* **`jtrace_run`, `jtrace_halts`**: `gtrace jumpN c₀` unfolds into a `GRun` from `c₀` with `#jumps ≤ gcount + 1`;
  if every run from `c₀` has `gcount ≤ N` (`EveryRunOK`) and the ends of runs from `c₀` satisfy `Inv`, the trace
  halts (`GHalted`) after `T ≤ N + 1` jumps, at the end of a run from `c₀` (so `certStageC` passes there).
  So **total jumps ≤ NN + 2**, each jump = O(1) primitive operations + at most one affine jump.

**Item 2 (entry caps, `A_Bits.lean`).** `coord_bound`, **`cone_coord_bound`**, `tuple_coord_bound`: if
`P (M_a) = s_a e_a` (`s_a = ±1`, `M ≥ 0`; `π_k = P e_k` the chamber simple roots in run coordinates,
`φ(π_k) ≥ h_min`, `φ(s_a e_a) ≤ H₀`), every nonnegative combination `x = P c` with `φ(x) ≤ H` has
`|x_a| ≤ n!·B^n` for `H₀, H ≤ h_min B` (Cramer via `Affine.cramer_bound`). With `B = n·BnC` (caps:
`log₂(H₀/hminU) = log₂(n BnC)`) this is `size ≤ n·size(n·BnC) + n log n`, polynomial.

**Item 1 (costed primitives, partial, `A_Prims.lean`).** `binC`/`binsC` (bins by binary search, one sign query
`D ψ(v) − 2^j ψ(w)` per step; **`val_binC`**, `val_binsC` = `gbin` for heights in `[h_min, h_min 2^{K+1})`;
`cost_binC_le ≤ (size K + 1)(Co + 2n)`), `tabC` (costed tables), bin-parametrized `BadB/WBadB/CleanB/FoldRootB/
lowB/ASB/pSB` (decidable, equal to the relational ones at `bn = gbin` by `rfl`: `gFoldRoot_iff`, `gAS_eq`,
`gpS_eq`), `foldRootC` (`val_foldRootC = firstOf GFoldRoot`, cost `4n³(n²+1)`), `blockedC`
(`val_blockedC = decide GBlocked`, cost `≤ Co + 2n`), `val_gmacroNewC`/`val_gthickC` (ACCEL-R's `macroNewC`/
`thickC` compute `gmacroNew`/`GIsThick` for any form; costs: generic `Accel.cost_macroNewC/cost_thickC`),
`psdTest_gAS` (the round's PSD test is exact: `UGTest.psdTest_iff` + `gcm_gAS`).
The rest of the computable step (PD test, `compOf`, `GoodN`, within search, `jumpC`): item 2 below, DONE.

**What remains for `decidePolyN` (exact list).**
1. *Validity along input-frame runs*: **DONE** (2026-11-30, `E2E/A_Wild.lean`, 705 lines, ~300 copied from
   `wild_core`; builds, standard axioms (`Tests/Axioms5.lean`), strict closure clean). `wU ψ` (sign vector,
   `wU ψ a • e_a = normPos ψ e_a`), `DW n β = n·BnC n β`, `XW n β = size (DW n β) + 1`; structure
   **`RunsValid U β ψ`**: `jhyp : JHyp (U+Uᵀ) ψ (hminU n β ψ) (DW n β) (wU ψ)`; `inv`: `Inv … (XW n β) (g T)` for
   every `GRun g T` from `ginit (startU ψ)`; `cone`: `P = L⁻¹ w₀`, `M ≥ 0`, `P M_a = wU ψ a • e_a`,
   `hminU ≤ ψ(P e_k)`, `ψ(wU ψ a • e_a) ≤ hminU·DW`, every run state in the cone with heights `≤ hminU·DW`
   (exactly the hypotheses of `tuple_coord_bound` with `B = DW n β`). Corollaries `RunsValid.inv_all`,
   `RunsValid.entry_cap` (`|(g T).st i a| ≤ n!·DW^n`). Proof: `wild_frame` (first half of `wild_core`),
   `frame_runs`, `runsValid_of_frame`, `wildRunFacts_of_frame`, `wild_core_valid`, `wild_every_run_valid`,
   **`every_run_of_yes'`** = conclusion of `every_run_of_yes` `∧ RunsValid (companionAt B' σ) (betaW B')
   (beaconN (companionAt B' σ) ch)`.
2. *Costed implementation*: **DONE** (2026-11-30, `E2E/A_Step.lean` 424 lines, `A_StepJ.lean` 837,
   `A_StepCost.lean` 384; builds, standard axioms (`Tests/Axioms5.lean`), strict closure clean, 211 modules).
   * `A_Step.lean`: `compOfC` (closure iterated `n` times), **`compOfC_eq`** (`= LinN.compOf`, no hypothesis);
     `pdTest M C` (play from the indicator of `C`, least positive node, `4n²` firings), **`pdTest_iff`** (`GCM M`,
     `Conn M C`, `PSDon M C` ⇒ `pdTest = true ↔ PDon M C`; PD: `play_length_sq` on `subM`; not PD: null vector
     `z > 0` on `C` via `pd_of_proper`, invariant `Σ z_i p_i > 0`); `goodNB`, **`goodNB_iff`** (= `GoodN`, for a GCM).
   * `A_StepJ.lean`: **`jumpC A O D w X E : GCfg n → Costed (Option (GCfg n))`** (`O : RawO n`; `E` = range of the
     Euclidean quotients, as ACCEL-R) = `binsC`, `foldRootC`, blocked scan, `blockedMoveC` / `restC` (view control
     `ctlOf` via `goodNB`; batch / continuation `contC` = `affJump` + `fixC` / finite-component (`pdTest`) /
     affine start + `afterStartC` / round (`psdTest`) with `fireOutC` = firing + one bin test) / `withinC`.
     **`val_jumpC`**: `(jumpC A O D w X E c).val = jumpN A φ hmin O D w X c` under `JHyp`, `Inv c` and
     **`GDivOK A φ E c.st`** (Euclidean quotients of positive pairs in `[0, 2E+1]`: the analogue of ACCEL-R's
     `Accel.DivOK`, needed because `divKC` is a bounded search; not implied by `Inv`). Pieces: `val_blockedMoveC`,
     `val_withinC`, `val_fireOutC`, `val_noBlkC`, `cont_reach`, `val_fixC`, `val_contC`, `gbcfg_eq`,
     `start_block`, `restN`/`jumpN_eq` (`rfl`), `val_restC`.
   * `A_StepCost.lean`: **`cost_jumpC_le`**: on every input with `|c.st i a| ≤ E`, `|A i j| ≤ a`, `|w i| ≤ W`,
     oracle calls (`lin`, `quad`) on vectors with entries `≤ V` costing `≤ Co`, and `VJ n a E X D W ≤ V`:
     `(jumpC A O D w X E c).cost ≤ cJump n a E X Co` = `cBins` (`n(size X+1)(Co+2n)`) + `4n³(n²+1)` + `cBlk`
     (`n(Co+2n) + n(Co+2n+cMac n Co E+Co) + cMac`) + `cRest` (`cCtl n` (two `psdCost n` + `O(n⁴)`) + `cFire` +
     `CFP (n+2) (max a 2) (size (max E1 1)) (X+1) Co + cFix`) + `cWithin` (`n²(cWB n + Co+n + cMac+Co) + cMac`).
     Entry bounds inside a call: `E1 = E + n²aE³` (fired), `Ee = max E1 1·(2^{X+1}+1)` (affine-jump output,
     `small_affJump` from `Affine.WB`), `E2 = Ee + n²aEe³`; `VJ = D·E2 + 2^X W + qV n a E + E2 + 2D·V1 + 2V1·2^X W`,
     `V1 = Vq (n+2) (max a 2) (max E1 1) (X+1)`.
   * Left for item 3: (a) discharge `GDivOK (U+Uᵀ) ψ E (g T).st` along runs (Euclid remainder
     `x − k(y−x)` is a positive root of height `≤ h(x)`: `Accel.euclid_root` in the `B₀` frame, transported with
     `Transport.divK_tr`; it lies in the cone, so its entries are `≤ n!·DW^n` like `RunsValid.entry_cap`, and
     `|k|·1 ≤ 2E` as in `Accel.divOK_of_entries`); (b) instantiate `cost_jumpC_le` with `E = n!·DW n β ^ n`
     (`RunsValid.entry_cap`), `D = DW`, `W = 1` (`wU ψ`), `X = XW`, `a` = entry bound of `U+Uᵀ`, the exact
     oracle's cost on entries `≤ VJ`; (c) total `≤ (NN+2)·cJump` (`jtrace_halts`) + `certStageC`.
   * Item 3(a) **DONE** (2026-11-30, `E2E/A_Div.lean`, 227 lines; builds, standard axioms (`Tests/Axioms5.lean`),
     strict closure clean, 297 modules). `GDivOK` does not follow from `RunsValid` alone (the remainder is not a run
     state), so the structure **`RunsDiv U β ψ`** extends `RunsValid` with the field **`RunsDiv.gdivok`**:
     `∀ T g, g 0 = ginit (startU ψ) → GRun (U+Uᵀ) ψ (hminU n β ψ) g T → ∀ t ≤ T, GDivOK (U+Uᵀ) ψ
     (n.factorial * DW n β ^ n) (g t).st` (the same `E` as `RunsValid.entry_cap`). Pieces: `gdiv_of_caps`,
     `frame_entry` (cone `L⁻¹w₀`), `gdivok_of_frame`, `runsDiv_of_frame`, copies `wild_core_div`,
     `wild_every_run_div`, **`every_run_of_yes''`** (= `every_run_of_yes'` with `RunsDiv` in place of `RunsValid`).
3. *Cost per jump*: entries `≤ E = n!·(n BnC)^n` (item 2), so pairings `≤ n²aE²`; oracle queries on vectors with
   entries `≤ 2V(D+W)`, `V = Vq (n+2) (max a 2) (max E 1) (X+1)`; per jump `≤ CFP (n+2) … + O(n^4·Co + psdCost n)`.
   Exponent: `CFP` is the `Z^≈160` term of ACCEL-R; with `NN + 2 ≤ Z^12` jumps and the `Z^6` grid, the wild
   branch stays ≈ `Z^179` as estimated in §2.
4. *Wiring*: `decidePWN'` = SELECT × grid × `runOneN` (`gtrace (jumpC…)` with fuel `NN+2`, accept iff it halted and
   `certStageC` passes); soundness from `certStageC_sound` (run-independent); completeness from
   `every_run_of_yes'` + `jtrace_halts` + `jumpN_halt`; then `decideP` as `DecideFinal`.
   * Items 3(b), 3(c), 4 **DONE** (2026-11-30, A_Decide agent; files `E2E/A_Decide.lean`, `A_DecideYes.lean`,
     `A_DecideCost.lean`, `A_DecidePoly.lean`, `A_DecideFinal.lean`; build, standard axioms (30 lines in
     `Tests/Axioms5.lean`), strict closure clean (303 modules)). **`QuiverMutation.mutationAcyclic_in_P_N`**:
     `((decidePolyN B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN B).cost ≤ (n + size (maxAbs B) + 3)^118`
     for every skew `B`, no other hypothesis (`GDivOK` discharged by `RunsDiv`). Pieces:
     - `runWildC` (fuel `fuelN n s = NN n s + 2`, an `irreducible_def`: otherwise the kernel unfolds the literal
       `4·10⁹` of `NN` through `runWildC`'s structural recursion, "deep recursion"); entry check `≤ EW = n!·DW^n`
       before every `jumpC`, so `cost_jumpC_le`-type bounds hold on every input; `runWildC_sound` (run-independent),
       `runWildC_complete` (`val_jumpC` + `jtrace_halts`), `cost_runWildC_le`;
     - `runOneN` (start `normPosC`, `w` = diagonal of the start = `wU ψ`, `certStageC'`), `runSeedN`, `decidePWN'`,
       `decideConnN` (answers `true` for `n ≤ 2`: `mutationAcyclic_of_le_two`; so the wild branch runs only for
       `n ≥ 3`), `decideCompN`; `wild_every_run_oracle` (copy of `wild_every_run_div` + the exact oracle of
       `decidePW_complete` at the same `(σ, ch)`), `decidePWN'_complete`, `decideConnN_iff`, `decideCompN_iff`;
     - cost: `cost_jumpC_le` charges the affine jump with `CFP (n+2) (max a 2) …`, **linear in `a = 2β`**
       (exponential in the input size); `cost_affJump_leS`/`cost_jumpC_leS` re-derive it with
       `CFPS (n+2) (size (max a 2)) …` (`Affine.CF_le_CFPS`). Oracle on bigger vectors: `CoV n β V`.
     - bounds (`Z = n + s + 3 ≥ 6`, coefficients tracked, `pw6`): `size VN ≤ 1030 Z⁷`, `CoN ≤ 289·10⁹ Z³³`,
       `CFPS (n+2) … ≤ 7 Z⁶³`, `cJumpS ≤ 9 Z⁶³`, one run `≤ 38 Z¹¹⁰`, `cost_decidePWN'_poly ≤ Z¹¹⁷` (`n ≥ 3`), total
       `Z¹¹⁸`. The descent itself costs `≤ Z⁸⁸` per run; the dominant term is now the certificate stage
       (`RP_capW_le : RP ≤ Z¹⁰⁵`, i.e. `cCert' ≤ 37 Z¹¹⁰`). A sharp bit-size bound for `capW` (instead of the
       `2^(Z^14)` style of `DecideWildPoly.capW_le`) would bring `k` to about 100.

## 3. Status

(updated at the end of each session; see `e2e-journal.md`)

- 2026-11-30: survey and blueprint done.
- 2026-11-30: **(B) done.** Files `E2E/Strategy.lean` (generic `GStep`/`GCounted`/`GRun`/`GHalted`/`gcount`,
  `ginit`, bridge `gstep_raw_iff`/`gcounted_raw_iff`, `gstep_valid`/`gstep_lift`, implementation interface
  `gtrace`/`StepSpec`/`HaltSpec`/`gtrace_run`/`gtrace_halted`), `E2E/Transport.lean` (`trC`, `gstep_tr_iff`,
  `gcounted_tr_iff`), `E2E/Wild.lean` (`startU`, `hminU`, `WildRunFacts`, `wild_core`; one proof with
  `maxHeartbeats 1600000`), `E2E/Decide.lean` (`NN`, `rhoU`, `tU`, `beaconN`, `RunAcceptsN`, `EveryRunOK`,
  `WildYesN`, `ConnYesN`, `YesN`; `wildYesN_sound`, `le_NN`, `certStage_of_facts`, `rhoU_eq`, `wild_every_run`,
  `wildYesN_complete`, `connYesN_iff`, **`yesN_iff`**, `every_run_of_yes`). All build; `#print axioms` lines in
  `Tests/Axioms5.lean` (check_axioms part 5: OK, standard axioms only); strict closure check: 288 modules, no
  forbidden module.
- Deviation from §1 plan: none in substance. `hminU` uses the sum `Σ_a |ψ(e_a)|` (so `log₂(H₀/h_min) = log₂(n·BnC)`),
  and `NN n s = 4·10⁹ (n+1)¹⁰ (s+2)` bounds `3·10⁷ n⁵ (log₂(n·BnC n β) + 1)` with `size β ≤ s + 1`.
- Not done (optional for (B), useful for (A)): every run is finite (`T ≤ 2·meas(start)+1` via `LinN.meas_lt`,
  `step_ht_ltN`, `no_round_round`, transported like the ∀-part of `wild_core`). (A) needs an explicit bound
  on uncounted steps anyway (second agent, `A_*` files).

### Interface for (A)

A costed `decidePWN'` should, for `σ ∈ candidates B'` and `ch ∈ choices n`, run a deterministic `next` with
`StepSpec (U+Uᵀ) (beaconN U ch) (hminU n β (beaconN U ch)) next` from `ginit (startU ψ)`, stop when
`next` answers `none` (then `gtrace_halted` gives `GHalted`) or when the counted budget `NN n s` is exceeded, and run
`certStageC'` on the final state. Soundness: `certStageC_sound` (as `wildYesN_sound`). Completeness:
`every_run_of_yes` / `wild_every_run` + `gtrace_run` (the trace is a `GRun`, so its counted steps are `≤ NN`
and the halted state certifies); the implementation must also prove it halts (uncounted-step bound).
