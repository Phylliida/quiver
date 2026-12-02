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

### (A3) cost audit — owned by helper "A_Sharp" (files `E2E/A_Sharp.lean`, `E2E/A_SharpC.lean`)

Updated 2026-11-30. The code of `decidePolyN` is unchanged; only its cost bounds are sharpened. `Z = n + s + 3`, `n ≥ 3`
(so `Z ≥ 6`), `s = size (maxAbs B')`, `N = n + 1`, `S = size β + 1 ≤ s + 2`. Both files build, use only standard
axioms (34 lines in `Tests/Axioms5.lean`; `check_axioms 5` OK) and pass the strict closure check (303 modules). A pure
power `c·Z^k ≤ Z^{k + ⌈log₆ c⌉}` (because `Z ≥ 6`), so at small `Z` the constants matter as much as the exponents.

| term | where the exponent comes from | before | sharp (proved) |
|---|---|---|---|
| entry cap `size EW` | Cramer: `EW = n!·DW^n`, so `size ≈ n·size BnC` with `size BnC ≤ 103 N⁵S` (from `KgInvN`) | `104 Z⁷` | `6 Z⁷` (`PH.ewC`, AM-GM `N⁶S ≤ 6⁶/7⁷ Z⁷`). Exponent 7 is honest without new math |
| query size `σ_V = size VN` | `9·size EW + 4·XW`: pairings are cubic (`E1 = E + n²aE³`; affine jump `Vq = (n+2)²a·EsB³`) | `1030 Z⁷` | `61 Z⁷` (`PH.sVNC`) |
| bisection steps `k` per query | `(m+1)·log X` with `m = qn−1 ≈ 2n²` (Liouville degree of `t = ρ^{1/(2n+1)}`), `log X ≈ 2σ_V` (quad bound) | `4125 Z⁹` | `249 Z⁹` |
| oracle charge `Co = CoN` | `(k+1)(d+2)²(q(d+1)b)²` with `b ≈ k`: k Taylor shifts at `q(d+1)b` bits, quadratic multiplication, so `≈ 4n⁶k³ ≈ 256 n¹²σ_V³` | `289·10⁹ Z³³` | `64011000 Z³³` (`PH.CoNC`). Exponent 33 honest |
| queries per macro-step | affine jump: `d` components × (`nbPS ≤ 62·Σbits` bisection steps × `d+1` queries + `(d+1)³` T-tests × `d`); within: `(n²+n+2)·divFuel` | (hidden: `Co ≤ Z⁴⁸` used) | `coefCF ≤ 1303 Z⁹`, `coefJ ≤ 7 Z⁹`, so `≤ 1310 Z⁹` (`PH.cJumpCoC`) |
| affine jump `CFPS` | affine in `Co`: `CFPS = CFPS₀ + coefCF·Co` (`CFPS_affine`); `CFPS₀ ≤ Z³³` | `7 Z⁶³` (`CFPS_le'`, `Co ≤ Z⁴⁸`) | `1303 Z⁹ Co + Z³³` (`CFPS_sharpC`) |
| **one macro-step** `cJumpS` | `Z⁹` queries × `Z³³` | `9 Z⁶³` (`PH.cJump`) | **`8386·10⁷ Z⁴²`** (`PH.cJumpC`, `cost_jumpC_sharpC`) |
| counted budget `NN + 2` | `3·10⁷ n⁵ log(n BnC)`, `log BnC ≈ n⁵s` | `4·10⁹ Z¹¹` | `140197561 Z¹¹` (`NN_le_C`, AM-GM `N¹⁰(s+2)`) |
| **one descent run** `cRunD` | `NN × cJumpS` | `Z⁸⁸` (inside `PH.cRun`) | **`11757·10¹⁵ Z⁵³ ≤ Z⁷⁸`** (`PH.cRunDC`) |
| wild branch, descent part | grid `≤ 9Z³` × run, plus SELECT and seed | `Z¹¹⁷` with the certificate | **`10583·10¹⁶ Z⁵⁶ + 9Z³·Cc ≤ Z⁸² + 9Z³·Cc`** (`cost_decidePWG_powC`) |

Declarations. In `E2E/A_Sharp.lean` (constants of `A_DecidePoly`):
* `CFPS_affine` :43, `CFPS_sharp` :180, `cJumpS_eq` :203, `PH.cJumpCo` :331 (`20758 Z⁹ Co + 6 Z⁴²`);
* `PH.cJumpSharp` :343 (`6·10¹⁵ Z⁴²`), `cost_jumpC_sharp` :358;
* `cRunD` :378, `cRunN_eq` :381 (`cRunN = cRunD + cCert'`), `PH.cRunD_le` :385 (`241·10²³ Z⁵³`);
* the run with the certificate as a parameter: `runOneG` :425, `certN` :432, `runOneN_eq` :435 (`rfl`),
  `cost_runOneG_le` :439 (`≤ cRunD + Cc`), `cost_runOneG_sharp` :477, `cost_runOneN_sharp` :488;
* the wild branch with a certificate family: `runSeedG` :499, `decidePWG` :508, `decidePWN'_eq` :511 (`rfl`),
  `cSeedG` :514, `cost_decidePWG_le` :538, `cost_decidePWG_sharp` :612 (`217·10²⁴ Z⁵⁶ + 9Z³Cc`), `cost_decidePWG_pow` :639
  (`Z⁹⁰ + 9Z³Cc`).

In `E2E/A_SharpC.lean` (AM-GM constants):
* `amgm5` :35, `amgm6` :46, `amgm10` :57: `k^k(a+b)^{k+1} − (k+1)^{k+1}a^k b = (a−kb)²·G` with `G` of positive coefficients;
* `PH.bsC` :82, `PH.ewC` :110, `PH.sVNC` :140, `PH.CoNC` :198;
* `CFPS_sharpC` :309, `PH.cJumpCoC` :367, `PH.cJumpC` :378, `cost_jumpC_sharpC` :389, `NN_le_C` :409, `PH.cRunDC` :419;
* `cost_runOneG_sharpC` :449 (`11757·10¹⁵ Z⁵³ + Cc`), `cost_runOneG_powC` :460 (`Z⁷⁸ + Cc`), `PH.cSeedGC` :475;
* `cost_decidePWG_sharpC` :535, `cost_decidePWG_powC` :562.

To use with the replaced certificate stage (A_Two): define the new wild branch as `decidePWG certF` (or prove it
equal by `rfl`). Then `cost_decidePWG_powC` gives `≤ Z⁸² + 9Z³·Cc`, where `Cc` bounds the new certificate on frames
with entries `≤ betaW B'`.

Slack that remains, and what it would take to remove it (not implemented):
* **Cache the root approximation.** The oracle repeats the `k ≈ 249 Z⁹` bisection steps for `t` on every query;
  bisection is the `(k+1)(d+2)²(q(d+1)b)²` term. If `t` were approximated once per run at the precision needed for
  the largest query (`ℓ ≤ ellW`, `λ ≤ 3gW(VN)²`), with the full `signOf` kept as a fallback for queries outside
  `Small VN` so the oracle stays exact everywhere, a query would cost only the evaluation `(ℓ+1)²(ℓb)² ≈ Z²⁶`. That
  gives macro-step `Z³⁵` and run `Z⁴⁶` (about `6⁸` less at `Z = 6`). It needs a new `RawO`, its exactness proof
  (a variant of `signOf_spec`), and new copies of the runner, completeness and cost chain (≈ 700 lines). Not cheap.
* **Separate costs for linear and quadratic queries.** `CoV` charges every query at the quadratic norm `3gW²`.
  Linear queries (all affine-jump and bin queries) need half the bits, which is `Co/8`. This changes constants only
  and needs a two-charge version of `cost_jumpC_leS`.
* **`nbBnd` in place of `nbPS`.** The bisection length is really `≈ 4·size E1 + 5X`, while `nbPS = 62·Σbits` is
  about 17× larger. Using it saves about `6^1.6` in the constant.
* **Entry cap.** `σ_V ≈ 9·size EW` because intermediate vectors are bounded syntactically (cubic growth). Showing
  they are run states would give `≈ size EW` (constant only). An entry cap of `poly(n)·DW` instead of Cramer's
  `n!·DW^n` would lower every `Z⁷` to `Z⁶`, but that needs new mathematics.
* `NN` (`3·10⁷ n⁵ log`) and `size BnC ≈ 103 N⁵S` are fixed by the descent theory and by `Caps`.

### (A2) two-test certificate — owned by helper "A_Two" (files `E2E/A_Two*.lean`)

Updated 2026-11-30. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_Two agent"). All files build, standard axioms only
(27 lines in `Tests/Axioms5.lean`), no sorry/native_decide, strict closure clean (315 modules).

**Result.** `QuiverMutation.mutationAcyclic_in_P_N2` (`A_TwoFinal.lean`): for every skew `B`,
`((decidePolyN2 B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN2 B).cost ≤ (n + s + 3)^83`;
`mutationAcyclic_in_P_N2_sharp`: the same with `cost ≤ 10585·10¹⁶ (n + s + 3)^57`. No hypothesis besides skewness.
Breakdown of `57`: macro-step `Z⁴²` (`A_SharpC.PH.cJumpC`) × budget `NN + 2 ≤ 140197561 Z¹¹` (`NN_le_C`) = one
run `Z⁵³`; × grid `4n²(2n+1) ≤ 9 Z³` = `Z⁵⁶` per wild branch (`cost_decidePWN2_sharp`: `≤ 10584·10¹⁶ Z⁵⁶`); × `n`
components = `Z⁵⁷`. Lower order: validity checks `(NN+2)·cValid ≤ 4488·10¹³ Z⁴⁶` per run, certificate
`≤ 131308960 Z³⁴` (PSD test `(n+1)¹² 231¹⁰` and `n` sign queries). `83 = 57 + 26` (`10585·10¹⁶ ≤ 6²⁶`, `Z ≥ 6` on
the wild branch).

**The certificate** `certTwoC U Oλ Γ` (`A_TwoCert.lean`): `tri_order` on `Γ U Γᵀ` (its soundness lemma already gives a
permutation `π` with `G = PᵀUP` unitriangular AND obtuse, so no sign vector is needed: at the chamber basis an obtuse
triangular order exists, `chamber_order`), `Q = quiverOfGram G` connected (`Comp.closure Q i = univ` ∀ i) and
`cartan Q` not PSD (`UGTest.psdTest`, ⇒ wild by `isWild_of_not_psd`), and the `λ₊` test: the exact signs of row
`r₊ = ch.1` of `adj(ρI − Φ)` (`lamO = rawO fch S Bs r₊ r₊ 1 0 0`, i.e. `psiF` with `ε = 0, j = 0`) are nonzero and
`StOk(U, ±sgn)` holds.

**Soundness for arbitrary inputs needs the run.** The frame `L = P⁻¹` (`P` unimodular since `det G = det U = 1`) has
real-root columns iff every `e_k` lies in `RR(U+Uᵀ, Γ)` (roots generated by reflections in `Γ`, `A_TwoRR.lean`,
`RR_transport`). This is not checkable on `Γ` alone, and the generic `A_Sharp.decidePWG certF` passes the certificate
neither the start nor the grid point, so `decidePolyN2` uses its own runner `runWildC2` (`A_TwoRun.lean`): before
every `jumpC` it checks `Inv` (norms 2, heights in `[h_min, h_min 2^X]`: `2n` sign queries) and `GDivOK` (`3n²`
sign queries), plus once `ψ(w) > 0`. Soundness (`runOneN2_sound`): the accepting certificate yields `Q, L, sd`; then
`seed_oracle_inputs` at this `L` makes the grid oracle exact (`oracle_data`, `exists_oracle`), `validC_iff` turns the
checks into `Inv ∧ GDivOK`, `val_jumpC` + `jumpN_spec` make each runner step a `GPath`, and `gstep_RR`/`gpath_RR`
(firings and Euclidean macro-moves with ANY quotient keep norms 2 and generate the old vectors) give
`e_k ∈ RR(Γ_final)` (`traceV_RR`, start `±e_k`); `lamO_exact` + `signTest_iff` + `two_test_mutationAcyclic` conclude.
Completeness (`wild_every_run_two`): `wildRunFacts_chamber` (copy of `wildRunFacts_of_frame` concluding
`L Γ_i = w₀ e_{π i}` at halted states) makes the symmetric Gram matrix a relabelled `cartan B₀` (connected; not PSD
because `decideUnitC` rejected the input), `wild_frame`'s `CertFactsAlg` gives the obtuse order, `PassPlus` +
`Caps.adj_rows`/`Caps.ell_ne` + `lamO_exact` give the `λ₊` row; `runWildC2_complete` discharges the checks by
`RunsValid.inv` and `RunsDiv.gdivok`.

Declarations: `A_TwoRR`: `RR`, `RR.refl_mem`, `RR.mono`, `fire_RR`, `move_RR`, `gstep_RR`, `gpath_RR`, `RR_perm`,
`RR_transport`; `A_TwoCert`: `lamTest`, `lamO`, `certTwoC`, `oracle_data`, `lamO_exact`, `certTwoC_facts`,
`certTwo_sound`, `certTwo_complete`; `A_TwoRun`: `validC`, `validC_iff`, `runWildC2`, `TraceV`, `runWildC2_sound`,
`traceV_RR`, `runWildC2_complete`, `cost_runWildC2_le`, `cost_validC_le`; `A_TwoDecide`: `runOneN2`, `runSeedN2`,
`decidePWN2`, `decideConnN2`, `decideCompN2`, `runOneN2_sound`, `decidePWN2_sound`, `wildRunFacts_chamber`,
`EveryRunOK2`, `wild_every_run_two`, `every_run_of_yes_two`, `decidePWN2_complete`, `decideCompN2_iff`;
`A_TwoCost`: `cost_runOneN2_le` (`cRunD + cXTwo`), `cost_runSeedN2_le` (`cSeedG … cXTwo`), `PH.cXTwoB`,
`cost_decidePWN2_sharp`, `cost_decideCompN2_le`; `A_TwoFinal`: `decidePolyN2`, `decidePolyN2_iff`,
`cost_decidePolyN2_sharp`, `cost_decidePolyN2_le`, `mutationAcyclic_in_P_N2`, `mutationAcyclic_in_P_N2_sharp`.

### (A4) row-free grid — owned by helper "A_Rows" (files `E2E/A_Rows*.lean`)

Updated 2026-12-01. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_Rows agent"). All four files build, standard axioms only
(24 lines in `Tests/Axioms5.lean`), no sorry/native_decide/new axioms, strict closure clean (318 modules). Line counts:
`A_RowsFrame` 349 (of which ~320 copied from `A_Wild.wild_frame`), `A_RowsDecide` 403, `A_RowsCost` 309, `A_RowsFinal` 109.

**Result.** `QuiverMutation.mutationAcyclic_in_P_N3_sharp` (`A_RowsFinal.lean:98`): for every skew `B`,
`((decidePolyN3 B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN3 B).cost ≤ 9407·10¹⁶ (n + s + 3)^55`;
`mutationAcyclic_in_P_N3` (`:104`): the same with `cost ≤ (n + s + 3)^81`. No hypothesis besides skewness.
Breakdown of `55`: macro-step `Z⁴²` (`A_SharpC.PH.cJumpC`) × budget `NN + 2 ≤ 140197561 Z¹¹` = one run `Z⁵³`
(`PH.cRunDC`); × `4(2n+1) ≤ 8Z` choices = `Z⁵⁴` per wild branch (`cost_decidePWN3_sharp`: `≤ 9406·10¹⁶ Z⁵⁴`); × `n`
components = `Z⁵⁵`. Lower order: row search `≤ 262156 Z²¹` (`cRows_le`), validity checks and certificate `8Z·cXTwo ≤
1283·10⁹ Z⁵⁴` (`A_TwoCost.PH.cXTwoB`). `81 = 55 + 26` (`9406·10¹⁶ ≤ 6²⁶`, `Z ≥ 6` on the wild branch).

**The change.** `decidePolyN3 = decideCompN3` is `decidePolyN2` except at a candidate order (`runSeedN3`,
`A_RowsDecide.lean:143`): after Berkowitz and the adjugate coefficients `Bs` of `Φ = phiIn B' σ`, `rowsC` (`:95`) computes
the exact signs (`SelC.sgnC` = `Sel.sgnAt`, i.e. `Exact.signOf` at `t = ρ`, `q = 1`, bracket `[0, rowS Φ]`) of all
entries of `adj(ρI − Φ)` (`Sel.adjEntry`) and of `ρ^{n−1} adj(ρ⁻¹I − Φ)` (`adjEntryM` `:35`, reversed coefficient lists;
`eval_adjEntryM` `:38`), `2n²` queries, and takes the first nonzero row of each table (`pickRow` `:67`, `pairRows` `:85`).
Then `runRows` (`:138`) runs `runOneN2` (unchanged: checked runner + two-test certificate at row `ch.1 = r₊`) over
`choicesR n r₊ r₋` (`:114`, the `4(2n+1)` tuples `(r₊, r₋, σ, ε, j)`, `length_choicesR` `:131`); if a table has no
nonzero row the order answers `false`.

**Proofs.**
* Soundness (`decidePWN3_sound` `:181`): `choicesR_sub` (`:118`, `choicesR n r₊ r₋ ⊆ choices n`) + `runOneN2_sound`
  verbatim (soundness never looked at which grid point accepted).
* Completeness (`wild_every_run_rows` `:192`, `every_run_of_yes_rows` `:304`, `decidePWN3_complete` `:356`): at the order
  of `select_stage`, `Sel.sgnAt_spec` makes both tables exact; `exists_nonzero_rows` gives a nonzero row in each, so
  `pickRow_isSome` (`:76`) / `pickRow_spec` (`:70`) give computed rows with nonzero adjugate rows. **`wild_frame_rows`**
  (`A_RowsFrame.lean:27`) is `A.wild_frame` with the rows and their nonzero-ness as hypotheses (the proof is the old one
  minus the `obtain … := exists_nonzero_rows`); the rest is `wild_every_run_two` at the computed rows.
  `runOneN2_complete` (`:327`) factors out the tail of `decidePWN2_complete`.
* Cost (`A_RowsCost.lean`): `cost_rowsC_le` (`:35`, `≤ cRows n s = rowTick + 2n²(adjTick + sigP n s) + 2n²`, charges as
  in `SelC.perronSignC`), `cRows_le` (`:136`, `≤ 262156 Z²¹` from `SelC.sigP_le`), `cost_runSeedN3_le` (`:86`,
  `≤ cSeedR n β s (cXTwo n β s)`: `A_Sharp.cSeedG` with `4(2n+1)` runs in place of `4n²(2n+1)` plus `cRows`),
  `cost_decidePWN3_le` (`:118`), `PH.cSeedRC` (`:167`, `≤ 94057·10¹⁵ Z⁵⁴ + 8Z·Cc`), `cost_decidePWN3_sharp` (`:223`),
  `cost_decideConnN3_le` (`:259`), `cost_decideCompN3_le` (`:270`); `A_RowsFinal`: `cost_decidePolyN3_sharp` (`:33`),
  `cost_decidePolyN3_le` (`:60`). One run's cost lemma `A_TwoCost.cost_runOneN2_le` is reused through `choicesR_sub`.

Build: `lake build QuiverMutation` builds the root module (the lib glob fails only in another agent's untracked
`Collatz/Tern/Britton.lean`, not imported); `check_axioms.sh 5` OK (381/381). Remaining factor of the grid: the
`4(2n+1)` choices `(σ, ε, j)` (one power of `Z`); per run, the root-approximation cache of (A3) would give `Z⁴⁶`.

### (A5) cached root, phase 1 — owned by helper "A_Cache" (files `E2E/A_Cache.lean`, `E2E/A_CacheCost.lean`)

Updated 2026-12-01. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_Cache agent"). Oracle level only (no runner change yet).
Both files build (`lake build QuiverMutation`, 9042 jobs), standard axioms only (48 lines in `Tests/Axioms5.lean`;
`check_axioms.sh 5` OK, 429/429), no sorry/native_decide/new axioms, strict closure clean (313 modules). Line counts:
`A_Cache` 581, `A_CacheCost` 379.

**Idea.** `Exact.signOf G` = bisection for `t` to the depth `precK G`, then a decision by the value of `G` at the
bracket end (`signOf_eq_signAt`, `rfl`). The old charge splits the same way: `signCostB = setupCost + evalCostB`
(`signCostB_split`, `rfl`), so `CoV n β V = CoS n β V + CoE n β V` (`CoV_split`, `rfl`) and `CoN = CoSN + CoEN`. The
cache does the bisection once, at the depth `precKB ℓ₀ λ₀` that `signCostB` charges for all polynomials of length `≤ ℓ₀`
and norm `≤ λ₀`; a query whose polynomial passes the syntactic test `cacheHit ℓ₀ λ₀ G` (length `≤ ℓ₀`, `lnorm ≤ λ₀`) is
decided at the cached point and charged `evalCostB` only; any other query falls back to the full `signOf`, charged
`signCost` exactly as before. `t` depends only on the characteristic polynomial, so one cache serves a whole seed.

| charge | old (`rawO`) | cached (`rawOC`, cache built for `VN n β`) |
|---|---|---|
| one-time setup | — | `CoSN n β ≤ CoN n β ≤ 64011000 Z³³` (`PH.CoSNC`) |
| query on `Small (VN n β)` | `CoN n β ≤ 64011000 Z³³` | **`CoEN n β ≤ 331822656 Z²⁶`** (`PH.CoENC`; `≤ Z³⁷`, `PH.CoENpow`) |
| query on `Small V`, `V ≥ VN` | `CoV n β V` | `≤ CoV n β V` (`cost_rawOC_lin_V`, `cost_rawOC_quad_V`) |
| any query | `c` | `≤ max (evalCostB ℓ₀ λ₀) c`; `= c` on a miss (`cost_rawOC_*_le`, `cost_rawOC_*_miss`) |

Declarations, `E2E/A_Cache.lean` (exactness):
* `precK` :41, `precKB` :46, `signAt` :50, `signOf_eq_signAt` :58, `precK_le_precKB` :62, `precKB_mono` :93;
* **`signAt_spec`** :111: for every rational `a` with `|a| ≤ S`, `|a − t| ≤ (hi − lo)/2^{precK G}`, `t ≤ S` and
  `G(t) = t^M V`: `signAt S (q n − 1) a G = sign V` (the proof of `signOf_spec` with the bisection point replaced by
  `a`; only the Liouville data `c, w` are used);
* `rootCache` :217 (left end after `precKB ℓ₀ λ₀` bisection steps), `rootCache_spec` :221 (`|a₀| ≤ S`,
  `|a₀ − t| ≤ (hi − lo)/2^{precKB}`), `cacheHit` :245, `signCache` :250;
* `signCache_eq_signOf_of` :254 (any good cached point), **`signCache_eq_signOf`** :281: under the hypotheses of
  `Exact.mkOracle`, `signCache … (rootCache …) G = signOf … G` for every `G`;
* charges: `bitsB` :296, `setupCost` :301, `evalCostB` :306, `signCostB_split` :310, monotonicity in `λ` :313–333;
  `rootCacheC` :341 (the setup, `cost = setupCost`), `signCacheC` :352, `val_signCacheC` :356, `cost_signCacheC` :360;
* **`cacheRaw`** :369 (an `Accel.RawO n`, counterpart of `Exact.rawOracle`), **`cacheRaw_lin_val`** :382,
  **`cacheRaw_quad_val`** :395: `((cacheRaw … (rootCache …) …).lin v).val = ((rawOracle …).lin v).val` (and `quad`);
* `oracleOfVal` :412 (an `Oracle φ` with raw part `R` from an exact `O : Oracle φ` and equal answers),
  `mkCacheOracle` :424 / `mkCacheOracle_toRawO` :437 (raw part `cacheRaw`, `rfl`);
* **`rawOC`** :451 (counterpart of `DecideW.rawO`, sign `sg`, bracket `[0, S]`), `rootS` :458, `rootSC` :462 (setup of a
  seed), **`rawOC_lin_val`** :469, **`rawOC_quad_val`** :487: equal answers to `rawO` on every query;
* at a seed (`SpectralData Q`, `hgram`, `hU`, `hcox`, `hβ`, as `A_TwoCert.oracle_data`): `seed_hyps` :507,
  **`rawOC_seed_val`** :542 (equal answers to `rawO` at every grid point, every query), **`oracle_data_cache`** :561
  (one `t`, and for every grid point with `sg = ±1` an `O : Oracle (sg • ψ)` with `O.toRawO = rawOC … (rootS …) …`).

Declarations, `E2E/A_CacheCost.lean` (charges): `lamV` :37 (`3 gW(V)²`), `CoS` :40, `CoE` :44, `CoV_split` :48,
`CoV_mono` :62, `CoSN` :67, `CoEN` :70, `CoN_split` :72, `rootV` :78 / `cost_rootV` :84 (`= CoS n β V`), `rootN` :91 /
`cost_rootN` :93 (`= CoSN n β`), **`rawON fch Bs β a₀ ch`** :96 (the runner's cached oracle at grid point `ch`);
`cost_rawOC_lin_eq` :105 / `cost_rawOC_quad_eq` :120 (hit: `evalCostB`, miss: the `rawO` charge), `cost_rawOC_lin_miss`
:138, `cost_rawOC_quad_miss` :143, `cost_rawOC_lin_le` :149, `cost_rawOC_quad_le` :157; `hit_Gv` :174, `hit_Gquad` :193
(queries on `Small V₀` are hits for the cache built for `V₀`); **`cost_rawOC_lin_hit`** :211 / **`cost_rawOC_quad_hit`**
:218 (`= CoE n β V₀`, any cached point), **`cost_rawOC_lin_V`** :227 / **`cost_rawOC_quad_V`** :237 (`≤ CoV n β V` for
`V ≥ V₀`); `evalCostB_nat` :250, **`PH.CoENC`** :268 (`CoEN ≤ 331822656 Z²⁶ = 81·64·253² Z²⁶`: `ℓ + 1 ≤ 9Z²`, `ℓ ≤ 8Z²`,
`bitsB ≤ 253 Z⁹`, the bit calculus of `PH.CoNC`), `PH.CoENpow` :344, `PH.CoSNC` :351, **`cost_rawON_sharp`** :361 (for
`ch ∈ choices n` and every `a₀`: all linear and quadratic queries on `Small (VN n β)` cost `≤ 331822656 Z²⁶`).

What phase 2 needs from the existing runner and cost chain:
* **Runner.** Compute `a₀ := (rootN fch n β).val` once per seed (after `berkC`; charged `CoSN ≤ 64011000 Z³³` once per
  seed, not per run) and use `rawON fch Bs β a₀ ch` in place of `rawO fch (Sb n β) Bs ch…` in `runOneN2` (start,
  `ψ(w) > 0`, `runWildC2`), and `rawOC fch (Sb n β) Bs (ellW n) (lamV n β (VN n β)) a₀ r r 1 0 0` for `lamO`.
* **Soundness and completeness.** Wherever `oracle_data` / `exists_oracle` produce `O'` with `O'.toRawO = rawO …`
  (`runOneN2_sound`, `wild_every_run_two`, `decidePWN2_complete`, `lamO_exact`), use `oracle_data_cache` (same
  hypotheses) or `oracleOfVal O' (rawON …) (rawOC_seed_val …).1 (rawOC_seed_val …).2`; every run lemma stated for
  `O : Oracle φ` then applies unchanged. `lamO_exact` transfers by `rawOC_seed_val` (equal answers).
* **Cost.** All runner queries are already charged through hypotheses `∀ v, Small (VN n β) v → cost ≤ Co`
  (`cost_jumpC_leS`, `cost_validC_le`, start, certificate), so `cost_rawON_sharp` supplies them with
  `Co = CoEN n β`. But `A_SharpC.PH.cJumpCoC` (`cJumpS ≤ 1310 Z⁹ Co + 6 Z⁴²`) has a `Co`-free term `constJ ≤ 5 Z⁴²`
  (`A_Sharp.PH.constJ_le`) whose `Z⁴²` is `2·psdCost n = 2 (n+1)¹² 231¹⁰`, bounded crudely by `Z¹²·Z³⁰`. To reach the
  macro-step `Z³⁵`, phase 2 must re-bound it: `2·231¹⁰ (n+1)¹² ≤ (2·231¹⁰/6²³) Z³⁵ ≈ 1.1·10⁶ Z³⁵` (the rest of `constJ`
  is `≤ Z¹⁴`, `CFPS₀ ≤ Z³³`). Then macro-step `≈ 1310·331822656 Z³⁵ ≈ 4.35·10¹¹ Z³⁵`, run `≈ 6.1·10¹⁹ Z⁴⁶`
  (`NN_le_C`), validity checks `(NN+2)·cValid(CoEN) ≈ Z³⁹` per run, setup once per seed.

### (A5) cached root, phase 2 — owned by helper "A_Cache" (files `E2E/A_CacheRun.lean`, `E2E/A_CacheRunCost.lean`, `E2E/A_CacheFinal.lean`)

Updated 2026-12-01. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_Cache agent", "A_Cache phase 2"). All three files
build (`lake build QuiverMutation`, 9049 jobs), standard axioms only (35 lines in `Tests/Axioms5.lean`;
`check_axioms.sh 5` OK, 464/464), no sorry/native_decide/new axioms, strict closure clean (322 modules). Line counts:
`A_CacheRun` 309, `A_CacheRunCost` 551, `A_CacheFinal` 109. No existing file was edited (imports and axiom lines
appended only).

**Result.** `QuiverMutation.mutationAcyclic_in_P_N4_sharp` (`A_CacheFinal.lean:98`): for every skew `B`,
`((decidePolyN4 B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN4 B).cost ≤ 487547·10¹⁵ (n + s + 3)^48`;
`mutationAcyclic_in_P_N4` (`:104`): the same with `cost ≤ (n + s + 3)^75` (`487546·10¹⁵ ≤ 6²⁷`). No hypothesis besides
skewness.

| term | `decidePolyN3` (A4) | `decidePolyN4` (cached) |
|---|---|---|
| one query on `Small (VN n β)` | `CoN ≤ 64011000 Z³³` | `CoEN ≤ 331822656 Z²⁶` (`PH.CoENC`) |
| oracle-free part of a macro-step `constJ` | `≤ 5 Z⁴²` (`A_Sharp.PH.constJ_le`) | `≤ 1095649 Z³⁵` (`PH.constJ35`) |
| one macro-step `cJumpS` | `≤ 8386·10⁷ Z⁴²` | `≤ 434688775010 Z³⁵` (`PH.cJumpCache`) |
| one run (descent + extras) | `Z⁵³` | `cRunC ≤ 60942306050619948172 Z⁴⁶`, `cXC ≤ 832·10⁹ Z⁴⁶`, sum `≤ 60943·10¹⁵ Z⁴⁶` (`PH.runCC`) |
| one-time setup per seed | — | `CoSN ≤ 64011000 Z³³` (`PH.CoSNC`), parameters `cParC ≤ 984064 Z¹⁴` (`PH.cParCB`) |
| candidate order | `Z⁵⁴` | `cSeedC ≤ 487545·10¹⁵ Z⁴⁷` (`PH.cSeedCC`) |
| wild branch | `9406·10¹⁶ Z⁵⁴` | `≤ 487546·10¹⁵ Z⁴⁷` (`cost_decidePWN4_sharp`) |
| whole procedure | `9407·10¹⁶ Z⁵⁵`, `Z⁸¹` | **`487547·10¹⁵ Z⁴⁸`, `Z⁷⁵`** |

Breakdown of `48`: macro-step `Z³⁵` = `1310 Z⁹` queries (`A_SharpC`: `coefCF ≤ 1303 Z⁹`, `coefJ ≤ 7 Z⁹`) ×
`331822656 Z²⁶`, plus `constJ`; × `NN + 2 ≤ 140197561 Z¹¹` = run `Z⁴⁶`; × `4(2n+1) ≤ 8Z` choices = `Z⁴⁷`; × `n`
components = `Z⁴⁸`. The constant is almost entirely `8 · 140197561 · 1310 · 331822656 ≈ 4.875·10²⁰`. The
`constJ` split: its `Z⁴²` was `2·psdCost n = 2 (n+1)¹² 231¹⁰` bounded by `Z¹²·Z³⁰`; with `2·231¹⁰ ≤ 1095648·6²³` it is
`≤ 1095648 Z³⁵`, about `2.5·10⁻⁶` of the macro-step constant, so no other split of it lowers `K` noticeably. The
validity checks are `≈ Z³⁹` per run and the certificate (`n` queries, PSD test `≤ 3286944 Z³⁴`) is `≤ 3288131 Z³⁴`.

**The procedure** (`A_CacheRun.lean`). `lamOC` :33 (the cached `λ₊` oracle, `rawOC … a₀ r r 1 0 0`); `runOneN4` :37
(`runOneN2` with `rawON fch Bs β a₀ ch` and `lamOC … a₀ ch.1`); `runRowsC` :48; `cParC` :55 (the steps of the cache
parameter `λ₀ = lamV n β (VN n β)`); `runSeedN4` :59 (`runSeedN3` plus `a₀ ← rootN fch n β` once, after the row
search); `decidePWN4` :69, `decideConnN4` :73, `decideCompN4` :78.

**Soundness.** `cert_seed` :91: an accepting `certTwoC` (any `λ₊` oracle) gives `Q`, `L = P⁻¹`, `SpectralData Q` with
`Lᵀ (companion Q) L = U` (first half of `certTwo_sound`). `certTwoC_congr` :114: the certificate depends on the `λ₊`
oracle only through its answers on `e_k`. `lamOC_seed` :127: at a seed, `lamOC` answers as `lamO`
(`rawOC_seed_val`). `runOneN4_sound` :143: the cached certificate also accepts with `lamO`, so `certTwo_sound`
applies; its run hypothesis is `traceV_RR` with the exact cached oracle from `oracle_data_cache`. `runRowsC_sound`
:178, `decidePWN4_sound` :188.

**Completeness.** `seed_of_runOneN2` :198 (an accepting exact run gives a seed at its order, via `cert_seed`).
`runOneN4_complete` :208: from the hypotheses of `A_RowsDecide.runOneN2_complete` (every-run property, `RunsDiv`, exact
oracle `O` with raw part `rawO`), the exact run accepts, which gives a seed; `rawOC_seed_val` then gives equal answers,
`oracleOfVal O (rawON …)` is an exact oracle with raw part `rawON`, and `runWildC2_complete` runs with it (halted
certificates transfer by `certTwoC_congr`). `decidePWN4_complete` :262 uses `every_run_of_yes_rows` (A4) unchanged;
`decideConnN4_iff` :273, `decideCompN4_iff` :292.

**Cost** (`A_CacheRunCost.lean`). `PH.constJ35` :47, `PH.cJumpCache` :120, `PH.sLamC` :134 (`size λ₀ ≤ 123 Z⁷`),
`PH.cParCB` :162; `cRunC` :178, `cXC` :183, **`cost_runOneN4_le`** :186 (`≤ cRunC + cXC` for every cached point: all
queries hit, `cost_rawOC_lin_hit` / `cost_rawOC_quad_hit`), `cSeedC` :243, `cost_runSeedN4_le` :249,
`cost_decidePWN4_le` :282; `PH.cRunCC` :301, `PH.cValidC` :328, `PH.certTwoC'` :351, `PH.cXCB` :390, `PH.runCC` :408,
`PH.cSeedCC` :415, **`cost_decidePWN4_sharp`** :475, `cost_decideConnN4_le` :501, `cost_decideCompN4_le` :512.
`A_CacheFinal.lean`: `decidePolyN4` :25, `decidePolyN4_iff` :28, `cost_decidePolyN4_sharp` :33, `cost_decidePolyN4_le`
:60, **`mutationAcyclic_in_P_N4_sharp`** :98, **`mutationAcyclic_in_P_N4`** :104.

Reused unchanged: `A_RowsDecide` (`rowsC`, `choicesR`, `every_run_of_yes_rows`, `runOneN2_complete`), `A_RowsCost`
(`cost_rowsC_le`, `cRows_le`), `A_TwoRun` (`runWildC2_sound/complete`, `traceV_RR`, `cost_runWildC2_le`,
`cost_validC_le`), `A_TwoCert` (`certTwoC_facts`, `certTwo_sound`), `A_TwoDecide` (`DW_pos`, `pos_of_sign`,
`jhyp_of_pos`, `start_RR`), `A_TwoCost` (`cost_certTwoC_le`, `small_simple_VN`), `A_Sharp`/`A_SharpC` (`cJumpS_eq`,
`CFPS_sharpC`, `PH.sumC`, `PH.coefJ_leC`, `NN_le_C`, `PH.CoNC`), `A_DecideCost` (`cost_jumpC_leS`).

Remaining slack (not implemented): the `Z²⁶` query charge is `(ℓ+1)² (ℓ·bitsB)²` with `ℓ ≈ 8n²` and `bitsB ≈ 253 Z⁹`.
A linear query needs only half the bits (the lin/quad split of (A3)), and evaluating the `j`-dependent part once per
grid point would shorten `ℓ`; both change only the constant. `NN` and the `Z⁷` query size are fixed by the descent theory
and by Cramer's entry cap.

### (A7) components factor — owned by helper "A_Comp" (files `E2E/A_Comp.lean`, `E2E/A_CompN4.lean`)

Updated 2026-12-01. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_Comp agent"). Both files build, standard axioms only
(11 lines in `Tests/Axioms5.lean`), no sorry/native_decide/new axioms, strict closure clean (324 modules). Line counts:
`A_Comp` 97, `A_CompN4` 219. The procedure `decidePolyN4` is unchanged; only its bound is sharper.

**Result.** `QuiverMutation.mutationAcyclic_in_P_N4_sharp47` (`A_CompN4.lean:208`): for every skew `B`,
`((decidePolyN4 B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN4 B).cost ≤ 731316·10¹⁵ (n + s + 3)^47`;
`mutationAcyclic_in_P_N4_pow74` (`:214`): the same with `cost ≤ (n + s + 3)^74` (`731316·10¹⁵ ≤ 6²⁷` for `n ≥ 3`; for
`n ≤ 2` every component costs nothing, `cost_decideCompN4_small` `:167`). Was `487547·10¹⁵ Z⁴⁸` / `Z⁷⁵` (A5 phase 2).

**Why.** The old bound charged every one of the `≤ n` components the cost of the largest (`4(2n+1) ≤ 8Z` cached runs).
The choice count `4(2nᵢ+1)` of a component depends only on its size `nᵢ ≥ 1`, and `Σᵢ (2nᵢ+1) ≤ 3n`. Each component is
measured with the GLOBAL `Z = n + s + 3` (sizes `nᵢ ≤ n`, entries `≤ maxAbs B` by `Comp.maxAbs_subM_le`; `PH nᵢ βᵢ Z`
holds because `nᵢ + size βᵢ + 2 ≤ nᵢ + sᵢ + 3 ≤ Z`), so `PH.runCC` bounds every run by the same `R = 60943·10¹⁵ Z⁴⁶`.

**The generic lemma** (`A_Comp.lean`, reusable for a later `decidePolyN5` with the same recursion):
```lean
def compRec (D : (m : ℕ) → Mat m → Costed Bool) : (n : ℕ) → Mat n → Costed Bool   -- :29
  | 0, _ => pure true
  | n + 1, B => tick ((n + 2) ^ 4) >>= fun _ => D _ (Comp.subM B (Comp.closure B 0)) >>= fun a =>
      compRec D _ (Comp.subM B (Comp.closure B 0)ᶜ) >>= fun b => pure (a && b)
theorem compRec_iff (D : (m : ℕ) → Mat m → Costed Bool)                            -- :40
    (hD : ∀ {m : ℕ} (B : Mat m), IsSkew B → IsConnected B → ((D m B).val = true ↔ MutationAcyclic B)) :
    ∀ (n : ℕ) (B : Mat n), IsSkew B → ((compRec D n B).val = true ↔ MutationAcyclic B)
theorem cost_compRec_le (D : (m : ℕ) → Mat m → Costed Bool) {N M F G : ℕ}          -- :61
    (hD : ∀ {m : ℕ} (B : Mat m), m ≤ N → maxAbs B ≤ M → (D m B).cost ≤ (2 * m + 1) * F + G) :
    ∀ (n : ℕ) (B : Mat n), n ≤ N → maxAbs B ≤ M →
      (compRec D n B).cost ≤ 3 * n * F + n * G + n * (n + 1) ^ 4
```
To reuse: define `decideCompN5 := compRec (fun _ B => decideConnN5 B)` (or prove it equal by strong induction, as
`decideCompN4_eq_compRec` `A_CompN4.lean:31`, a 6-line proof), get correctness from `compRec_iff` + `decideConnN5_iff`,
and instantiate `cost_compRec_le` with `N = n`, `M = maxAbs B` and `F`, `G` functions of the global `Z`.

**The application** (`A_CompN4.lean`): `PH.cSeedC_split` (`:43`): `cSeedC ≤ 64011001 Z³³ + 4(2n+1)·R` (setup and
SELECT-free part bounded, runs kept as a factor); `cost_decideConnN4_comp` (`:99`): `decideConnN4 B' ≤ (2m+1)·F + G`
with `F = 243772·10¹⁵ Z⁴⁶ = 4R`, `G = 64011002 Z³³` (unit test, SELECT, setup); `cost_decideCompN4_sharp47` (`:139`):
`3n F + n G + n(n+1)⁴ ≤ 3Z·F = 731316·10¹⁵ Z⁴⁷` (`3n + 9 ≤ 3Z`, and `9F` absorbs `nG + n(n+1)⁴ ≤ 64011003 Z³⁴`);
`cost_decidePolyN4_sharp47` (`:184`), `cost_decidePolyN4_pow74` (`:189`). The constant could drop by using that only
components of size `≥ 3` reach the wild branch (`Σ (2nᵢ+1) ≤ 7n/3` over those), a factor `9/7`; not done.

### (A6) closed-form searches — owned by helper "A_Cache" (files `E2E/A_Closed*.lean`)

Updated 2026-12-01. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_Closed phase 3"). All five files build (root module
`QuiverMutation` built; the lib glob fails only in another agent's untracked `Tang/InstanceSC2E.lean`), standard axioms
only (56 lines in `Tests/Axioms5.lean`; `check_axioms.sh 5` OK, 531/531), no sorry/native_decide/new axioms, strict
closure clean (326 modules). Line counts: `A_ClosedOracle` 661, `A_ClosedCost` 388, `A_ClosedRun` 243,
`A_ClosedRunCost` 689, `A_ClosedFinal` 109. No existing file edited.

**Result.** `QuiverMutation.mutationAcyclic_in_P_N5_sharp` (`A_ClosedFinal.lean:98`): for every skew `B`,
`((decidePolyN5 B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN5 B).cost ≤ 165387·10¹³ (n + s + 3)^44`;
`mutationAcyclic_in_P_N5` (`:104`): the same with `cost ≤ (n + s + 3)^68` (`165386·10¹³ ≤ 6²⁴`). No hypothesis besides
skewness; `decidePolyN5` is computable.

**Deviation from the requested method (reported).** The request was to replace the two bisection searches of a
macro-step by closed-form thresholds. For the Euclidean quotient (`divKC`) that is possible, but the affine-jump
amplitude search is `Affine.bisectC` over a *rational* shear parameter `t ∈ [0, U]`, and its states come from random
access `raF` (shear prefix with a separate rounding `round(t·cv_i)` for each coordinate, then the sorting tail
`tailSort`). The state, hence each flag query, is not affine in `t` or in any integer period count, so the closed form
has no direct counterpart in this implementation; it would need a new affine macro with its own correctness proof
(`Affine/CorrectF`, `Complete*`, thousands of lines). Instead `decidePolyN5` keeps both searches (same queries, same
values) and makes **every query cheap**, which reaches the same `Z³¹` per macro-step:

* the query polynomials are linear in the query vector, `G_v(a) = Σ_b v_b G_{e_b}(a)` (`eval_Gv_lin` `:229`), and the
  quadratic ones are products (`eval_Gquad_q` `:242`). Per run the `n` values `G_{e_b}(a₁)` are computed once at a point
  `a₁` one bisection step finer than the (A5) root (`rootA`, `rootAN`) and **rounded** to `P ≈ 250 Z⁹` bits (`bvec`,
  `rnd`, `apxP`); a query is answered by `O(n)` products of `≤ 256 Z⁹`-bit numbers (`yL`, `signY`);
* exactness (`signY_spec` `:67`): the bisection error at `a₁` is `< L/8`, the rounding error `≤ n V₀ 2^{−P}` (linear,
  `yL_err`) or `≤ 3ε(2X₀+1)` (quadratic, `|G_v(a)| ≤ ‖G_v‖₁ S^ℓ`, `abs_eval_le`), together `< L/4`, so the dead-zone
  decision is the sign of `G(t)` (`24 n V₀ (2X₀+1) X₀^m ≤ 2^P`, `apxP_spec`);
* the per-query charge drops from `CoEN ≤ 331822656 Z²⁶` to **`CoAN ≤ 9·10⁶ Z¹⁹`** (`PH.CoANC`), so the `1310 Z⁹`
  queries of a macro-step cost `≤ 54583334 Z³¹`. The macro-step is then dominated by the oracle-free PSD test of the view
  (`2 (n+1)¹² 231¹⁰`, inside `constJ`), as predicted.

| term | `decidePolyN4` (A5) | `decidePolyN5` (A6) |
|---|---|---|
| one query on `Small (VN n β)` | `CoEN ≤ 331822656 Z²⁶` | `CoAN ≤ 9·10⁶ Z¹⁹` (`PH.CoANC`) |
| oracle-free part of the affine jump `CFPS₀` | `≤ Z³³` (`A_Sharp.CFPS0_le`, crude) | `≤ Z³⁰` (`CFPS0_le30`; true size `≈ 5.4·10⁶ Z²⁰`) |
| oracle-free part `constJ` (PSD test) | `≤ 1095649 Z³⁵` | `≤ 1419959762 Z³¹` (`PH.constJ31`) |
| one macro-step | `≤ 434688775010 Z³⁵` | `≤ 1474543097 Z³¹` (`PH.cJumpA`) |
| one run | `≤ 60943·10¹⁵ Z⁴⁶` | `≤ 20673·10¹³ Z⁴²` (`PH.runAC`: descent `PH.cRunAC`, extras `PH.cXAB ≤ 106·10⁶ Z⁴²`, basis values `PH.cBasC ≤ Z³⁹`) |
| per seed, once | `CoSN ≤ 64011000 Z³³` | `CoSN + setupA ≤ 576099000 Z³³` (`PH.setupAC`) |
| candidate order | `≤ 487545·10¹⁵ Z⁴⁷` | `≤ 165385·10¹³ Z⁴³` (`PH.cSeedAC`) |
| wild branch | `≤ 487546·10¹⁵ Z⁴⁷` | `≤ 165386·10¹³ Z⁴³` (`cost_decidePWN5_sharp`) |
| whole procedure | `487547·10¹⁵ Z⁴⁸`, `Z⁷⁵` | **`165387·10¹³ Z⁴⁴`, `Z⁶⁸`** |

Breakdown of `44`: macro-step `Z³¹` (constant `≈ 1.47·10⁹`, 96% of it the PSD test `2·231¹⁰/6¹⁹`) × `NN + 2 ≤
140197561 Z¹¹` = run `Z⁴²`; × `4(2n+1) ≤ 8Z` choices = `Z⁴³`; × `n` components = `Z⁴⁴`. With the cheap queries the
query part of a macro-step is only `≈ 1.2·10¹⁰ Z²⁸`; the remaining `Z³¹` comes from `constJ` (a constant times `Z¹²`) and
from writing everything at one exponent, so the same construction gives lower exponents with larger constants.

**Per-component form (for the components lemma of (A7)).** `PH.cSeedA_split` (`A_ClosedRunCost.lean:548`):
`cSeedA ≤ 4(2n+1) · 20673·10¹³ Z⁴² + 577·10⁶ Z³³`; **`cost_decidePWN5_split`** (`:610`): for `n ≥ 3`,
`(decidePWN5 B').cost ≤ 2·(2·(2n+1)) · (20673·10¹³ Z⁴²) + 578·10⁶ Z³³` (SELECT included), i.e. `F = 4R` with
`R = 20673·10¹³ Z⁴²` per run (`PH.runAC`), `G = 578·10⁶ Z³³` (plus the unit test in `decideConnN5`). `decideCompN5`
has the recursion of `compRec` (`A_Comp.lean:29`).

Declarations. `A_ClosedOracle.lean`: `rnd` :38, `rnd_err` :40, `signY` :57, `signAt_eq_signY` :63, **`signY_spec`** :67,
`eval_Gv_eq` :210, `wt_simple` :223, `eval_Gv_lin` :229, `eval_Gquad_q` :242, `abs_eval_le` :255, `yL` :277, `bvec`
:280, `yL_err` :284, `hitL` :302, `hitQ` :308, **`apxRaw`** :323, `err_budget` :338, `one_le_lnorm` :343, `hit_X0` :350,
**`apxRaw_lin_val`** :359, **`apxRaw_quad_val`** :408 (equal answers to `Exact.rawOracle` on every query), `rootA` :521,
`rootA_spec` :524, **`rawOA`** :551, `rootAS` :557, `bvecS` :561, `rawOA_lin_val` :565, `rawOA_quad_val` :589,
**`rawOA_seed_val`** :614, **`oracle_data_apx`** :638. `A_ClosedCost.lean`: `X0N` :35, `apxP` :38, `apxP_spec` :42, `bA`
:53, **`CoAN`** :56, `setupCost1` :63, `setupA` :67, `rootAN` :71, `bitsBN` :80, `cBasN` :85, **`rawOAN`** :89,
`cost_rawOA_lin` :102, `cost_rawOA_quad` :119, `cost_rawOAN` :140, `precKB_nat` :155, `bitsB_nat` :162, `PH.bitsC` :176,
`PH.apxPC` :248, `PH.bAC` :272, **`PH.CoANC`** :287, `PH.setupAC` :337, `PH.cBasC` :359. `A_ClosedRun.lean`: `runOneN5`
:31, `runRowsA` :43, `runSeedN5` :50, `decidePWN5` :62, `decideConnN5` :66, `decideCompN5` :71, `runOneN5_sound` :83,
`decidePWN5_sound` :130, `runOneN5_complete` :140, `decidePWN5_complete` :196, `decideConnN5_iff` :207,
`decideCompN5_iff` :226. `A_ClosedRunCost.lean`: `CFPS0_le30` :38, `PH.constJ31` :154, **`PH.cJumpA`** :224, `cRunA`
:251, `cXA` :256, `cost_runOneN5_le` :259, `cSeedA` :316, `cost_runSeedN5_le` :322, `cost_decidePWN5_le` :360,
`PH.cRunAC` :379, `PH.cValidA` :406, `PH.cXAB` :430, **`PH.runAC`** :448, `PH.cSeedAC` :459, **`cost_decidePWN5_sharp`**
:522, `PH.cSeedA_split` :548, **`cost_decidePWN5_split`** :610, `cost_decideConnN5_le` :639, `cost_decideCompN5_le` :650.
`A_ClosedFinal.lean`: `decidePolyN5` :25, `decidePolyN5_iff` :28, `cost_decidePolyN5_sharp` :33, `cost_decidePolyN5_le`
:60, **`mutationAcyclic_in_P_N5_sharp`** :98, **`mutationAcyclic_in_P_N5`** :104.

Proof reuse: correctness copies the (A5) pattern (`cert_seed`, `certTwoC_congr`, `lamOC_seed`, `seed_of_runOneN2`,
`oracleOfVal`) with `rawOA_seed_val` / `oracle_data_apx`; `every_run_of_yes_rows`, `runOneN2_complete`,
`runWildC2_sound/complete`, `traceV_RR`, `certTwo_sound` unchanged; the cost chain reuses `cost_jumpC_leS`,
`cost_validC_le`, `cost_certTwoC_le`, `cost_runWildC2_le`, `cJumpS_eq`, `CFPS_affine`, `coefCF_le21`, `PH.sumC`,
`PH.coefJ_leC`, `NN_le_C`, `cost_rowsC_le`, `cRows_le`, `PH.CoSNC`, `PH.certTwoC'`, `PH.cParCB`, `PH.sLamC`.

### (A8) N5 at exponent 40 — owned by helper "A_Comp" (file `E2E/A_CompN5.lean`)

Updated 2026-12-01. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_Comp agent"). `A_CompN5.lean` (507 lines, of which
~170 adapted from `A_ClosedRunCost.lean`) builds, standard axioms only (15 lines in `Tests/Axioms5.lean`), no
sorry/native_decide/new axioms, strict closure clean (328 modules). The procedure `decidePolyN5` is unchanged; only its
bound is sharper. No term exceeds the target exponents.

**Result.** `QuiverMutation.mutationAcyclic_in_P_N5_sharp40` (`A_CompN5.lean:496`): for every skew `B`,
`((decidePolyN5 B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN5 B).cost ≤ 536016·10¹⁵ (n + s + 3)^40`;
`mutationAcyclic_in_P_N5_pow67` (`:502`): the same with `cost ≤ (n + s + 3)^67` (`536016·10¹⁵ ≤ 6²⁷` for `n ≥ 3`;
for `n ≤ 2` every component costs nothing, `cost_decideCompN5_small` `:455`). Was `165387·10¹³ Z⁴⁴` / `Z⁶⁸` (A6).

| term | (A6) bound | (A8) bound | declaration |
|---|---|---|---|
| `CFPS₀` (oracle-free affine jump) | `≤ Z³⁰` | `≤ 5344001 Z²⁰` (`≤ 4 Z²⁸`) | `CFPS0_le20` :38 |
| `constJ` (oracle-free macro-step) | `≤ 1419959762 Z³¹` | `≤ 3068·10⁸ Z²⁸` (PSD `2(n+1)¹² 231¹⁰ ≤ 306711308257 Z²⁸`, rest `≤ Z¹⁴`) | `PH.constJ28` :153 |
| queries of a macro-step | `≤ 54583334 Z³¹` | `1310 Z⁹ · 9·10⁶ Z¹⁹ = 1179·10⁷ Z²⁸` | inside `PH.cJumpA28` |
| **one macro-step** | `≤ 1474543097 Z³¹` | **`≤ 3186·10⁸ Z²⁸`** | `PH.cJumpA28` :225 |
| descent of a run `(NN+2)(n² + cJumpS) + n(CoAN+n)` | `Z⁴²` | `≤ 44667·10¹⁵ Z³⁹` (`140197561 Z¹¹ × 318600000001 Z²⁸`) | `PH.cRunA39` :249 |
| run extras: validity checks / certificate / start check | `≤ 106·10⁶ Z⁴²` | `6308892488160976 Z³²` / `3288131 Z³⁴` / `9·10⁶ Z¹⁹`, together `≤ 226·10⁸ Z³⁹` | `PH.cXA39` :279 |
| basis values `cBasN` | `≤ Z³⁹` | `≤ Z³⁹` (`PH.cBasC`; really `≤ 844358418 Z²⁷`) | — |
| **one run** | `≤ 20673·10¹³ Z⁴²` | **`≤ 44668·10¹⁵ Z³⁹`** | `PH.run39` :297 |
| candidate order | `4(2n+1)·R + 577·10⁶ Z³³` | same split, `R = 44668·10¹⁵ Z³⁹` | `PH.cSeedA_split39` :310 |
| one component (global `Z`) | — | `(2m+1)·178672·10¹⁵ Z³⁹ + 579·10⁶ Z³³` | `cost_decideConnN5_comp` :372 |
| **whole procedure** | `165387·10¹³ Z⁴⁴`, `Z⁶⁸` | **`536016·10¹⁵ Z⁴⁰`, `Z⁶⁷`** | `cost_decideCompN5_sharp40` :427 |

Breakdown of `40`: macro-step `Z²⁸` (96% of its constant is the PSD test of the view, `2·231¹⁰/6¹⁶ ≈ 3.07·10¹¹`; the
cheap queries are `1.18·10¹⁰`) × `NN + 2 ≤ 140197561 Z¹¹` = run `Z³⁹`; per component `4(2m+1)` runs, i.e.
`F = 4R = 178672·10¹⁵ Z³⁹`, and `G = 579·10⁶ Z³³` (the two root points `CoSN + setupA ≤ 576099000 Z³³`, row search,
parameters, SELECT, unit test); `cost_compRec_le` (A7) sums to `3n F + n G + n(n+1)⁴ ≤ 3Z·F = 536016·10¹⁵ Z⁴⁰`
(`decideCompN5_eq_compRec` :415). The larger constant (vs `165387·10¹³`) is the price of four fewer powers: at `Z = 6`
the new bound is `≈ 7.2·10⁵¹`, the old `≈ 2.9·10⁵²`.

Where the next power would come from: the PSD test `2 psdCost n = 2(n+1)¹² 231¹⁰` per macro-step is a constant times
`Z¹²`; the `Z²⁸` comes from the queries (`1310 Z⁹` of them at `CoAN ≤ 9·10⁶ Z¹⁹`), so a lower macro-step exponent
needs fewer queries per macro-step or a cheaper query, not a better count of the oracle-free part.

### (A9) Theorem X′ interface — owned by helper "A_X" (files `E2E/A_X*.lean`)

Updated 2026-12-02. **Status: PROVED** with exactly the statements below (`caps_X` `A_XFrame.lean:182`,
**`wild_frame_X` `A_XFrame.lean:344`**), no hypothesis besides those listed; standard axioms only (29 lines in
`Tests/Axioms5.lean`), no sorry/native_decide/new axioms, strict closure clean (302 modules for `A_XFrame`, 343 with
the `decidePolyN6` discharge `A_XN6`). Line counts: `A_XBase` 45, `A_XAlg` 395, `A_XTree` 361, `A_XHeight` 209,
`A_XHeight2` 157, `A_XHeight3` 222, `A_XFrame` 411, `A_XN6` 39 (1839). Journal: `docs/lean-ug/e2e-A-journal.md`
("A_X agent"). Namespace `QuiverMutation.E2E.A`, `open Matrix Kac LinN CertStage DecideW`.

**`decidePolyN6` is now unconditional** (`A_XN6.lean`): `wildFrameXStmt_holds : WildFrameXStmt` (`:18`) discharges the
hypothesis of `A_N6Final`, giving `QuiverMutation.mutationAcyclic_in_P_N6X_sharp` (`:28`, `cost ≤ 189168·10²³
(n+s+3)^28`) and `mutationAcyclic_in_P_N6X` (`:34`, `cost ≤ (n+s+3)^65`), for every skew `B`.

**Definitions** (`E2E/A_XBase.lean`):
```lean
def XN (n β : ℕ) : ℕ := 16 * n * (n + 1) * (Nat.size β + Nat.size n + 2)
lemma XN_le (n β : ℕ) : XN n β ≤ 64 * n * (n + 1) * (Nat.size β + Nat.size n + 2)
def DX (n β : ℕ) : ℕ := n * 2 ^ XN n β                       -- replaces DW n β = n * Caps.BnC n β
noncomputable def hminX {n : ℕ} (β : ℕ) (ψ : Fin n → ℝ) : ℝ :=   -- replaces hminU n β ψ
  (∑ a, |ev ψ (simple a)|) / ((n : ℝ) * 2 ^ XN n β)
lemma hminX_eq : hminX β ψ = (∑ a, |ev ψ (simple a)|) / (DX n β : ℝ)
noncomputable def psiX {n : ℕ} (U : Mat n) (rp rm : Fin n) (σ ε : ℤ) (j : ℕ) (t : ℝ) : Fin n → ℝ :=
  (σ : ℝ) • Exact.psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t
```

**The drop-in replacement for `wild_frame_rows`** (same hypotheses, plus the two maximality hypotheses; the exponent
facts and the old `CertFactsAlg` are dropped, the chamber order of `chamber_order` is returned instead, which is what
`wild_every_run_two` uses):
```lean
theorem wild_frame_X {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ β)
    {rp rm : Fin n}
    (hpmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a|)
    (hmmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a|)
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) :
    ∃ (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∃ (w0 : Mat n) (φt : Fin n → ℝ), Lin28.Setting B φt w0 (hminX β (psiX U rp rm σ ε j t)) ∧
        (∀ v, ev (psiX U rp rm σ ε j t) v = ev φt (L *ᵥ v)) ∧
        DInv B φt (tr L (startU (psiX U rp rm σ ε j t))) ∧
        ∀ (Γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ i = w0 *ᵥ simple (π i)) →
          ∃ π' : Equiv.Perm (Fin n),
            IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) ∧
            (∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0) ∧
            ∀ v, IsRealRoot (U + Uᵀ) v →
              IsRealRoot (cartan (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π'))))
                ((colMat (Γ ∘ π'))⁻¹ *ᵥ v)
```

**The underlying cap** (the replacement for `exists_good_grid` + `Caps.caps_closed` + `Accel.caps_height` + `gstar`;
`wild_frame_X` follows from it exactly as `wild_frame_rows` follows from those four):
```lean
theorem caps_X {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ β)
    {rp rm : Fin n} (hpmax : …) (hmmax : …) (hp0 : …) (hm0 : …) :      -- as in wild_frame_X
    ∃ (σ ε : ℤ) (j : ℕ) (κ u : ℝ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧ 0 < κ ∧ 0 < u ∧
      (∀ x, Real.log sd.ρ / (2 * (2 * n + 1)) ≤ |Real.log u - Real.log (tu sd x)|) ∧
      (∀ v, ev (psiX U rp rm σ ε j t) v = κ * ev (phiU sd u) (L *ᵥ v)) ∧
      ∃ w0 : Mat n, IsW (cartan B) w0 ∧ PosSys B (phiU sd u) = WPos B w0 ∧
        ∀ a i, |ev (psiX U rp rm σ ε j t) (simple a)| ≤
          2 ^ XN n β * (κ * ev (phiU sd u) (w0 *ᵥ simple i))
```
How to use: in `wild_every_run_two`, replace `wild_frame` by `wild_frame_X` (rows: the computed maximizing rows),
`psiAt` by `psiX`, and `hminU n β` by `hminX β` (i.e. `DW n β` by `DX n β`) in the runner, `RunsValid`/`RunsDiv`,
`wildRunFacts_chamber` and `runsDiv_of_frame` copies. The `λ₊` part of the two-test certificate still uses row `r₊`
(`PassPlus` from `select_stage` holds for every nonzero row).

**The bound.** `XN n β = 16 n (n+1) (size β + size n + 2)` (`A_XBase.lean:23`), `XN_le`: `≤ 64 n (n+1) (...)`.
The proof gives `2^X ≤ Ξ := nβ (s+s⁻¹) √(n!(2β)^n (ρ(1+ρ))^{n−1}) · 2ρ^{n−1} J (1+T)^n / min(δ,2)` with `J = (1+δ)/δ`,
`T = wT n β`, and `xi_le` (`A_XFrame.lean:31`) shows `Ξ ≤ 2^{6n²·sβ + 8n·sn + 4sn + 2n·sβ + sβ + n + 5} ≤ 2^{XN}`
(`sn = size n`, `sβ = size β`; slack about a factor 2.5 in the exponent).

**Proof structure (as in the checked write-up, three changes noted).**
* `A_XAlg.lean`: `adjM0` (`:50`) `adj M₀ = D y⁻(y⁺)ᵀ`; `adjMU` (`:103`) `adj M = D w xᵀ`; `adj_rho_input` (`:152`),
  `adj_rhoinv_input` (`:136`): `adj(ρI−c) = ρ^{n−1}D x (wᵀU)`, `adj(ρ⁻¹I−c) = D w (xᵀU)`; `ellP_L`/`ellM_L`
  (`:170`/`:181`); `psiB_split` (`:200`); **`psiX_phiU`** (`:235`): `σ psiB_j = ρ^{n−1}|D| s |x_{r₊}| · φ_u ∘ L`,
  `u = |w_{r₋}|/(|x_{r₊}| s²)`; **`max_rows_X`** (`:298`): the maximality hypotheses give `|x_r| ≤ |x_{r₊}|`,
  `|w_r| ≤ |w_{r₋}|`; `ell_L_le` (`:345`, start heights `≤ nβ·max`); `abs_adj_MUX_le` (`:378`, Leibniz
  `|adj M| ≤ n!(2β)^n`, used in place of the write-up's `(n−1)!·max(2,β)^{n−1}`).
* `A_XTree.lean`: `det_schur` (`:25`), **`det_ge_of_forest`** (`:76`): the directed matrix-tree inequality by
  elimination of a vertex of maximal rank (Schur complement keeps the sign pattern and does not decrease weighted row
  sums or edge weights; pivot `≥ w`); `ym_adj_le` (`:186`, per-arrow ratio `y⁻_l ≤ (1+ρ) y⁻_k`); **`adjM0_diag_ge`**
  (`:275`): `D y⁻_r y⁺_r = adj(M₀)_{rr} ≥ (ρ⁻¹/(1+ρ))^{n−1}` (ranking = graph distance to `r`).
  **Change 1:** no normalization of `y^±` and no `min y ≥ R^{−(n−1)}`: the denominator uses the same vertex `r` in
  `D y⁻_r y⁺_r` and in `p(π_r) q(π_r) = y⁻_r y⁺_r`, so the normalization cancels.
* `A_XHeight.lean`: **`jbound`** (`:59`): every positive root of a `δ`-good `φ_u` has `|ℓ⁺|, u|ℓ⁻| ≤ J φ_u` (the three
  kinds of `posSys_phiU'`); `iter_bound` (`:154`): `|φ_u(Φ^kβ)| ≤ 2ρ^{n−1}Jφ_u(β)`; `coord_lower` (`:184`).
* `A_XHeight2.lean`: **`coef_sum_le`** (`:82`): `π_i = tclass B (k_i) i` has chamber coordinates summing to `≤ (1+T)^n`
  (`SecFrame` duality in the slice order; **change 2:** weights bounded by `T = wT n β` from the trace bound, not by
  `R` from the per-arrow ratios); **`pi_height`** (`:144`): `φ_u(π_i) ≥ √u min(δ,2) √(y⁻_i y⁺_i)` (`TF.heights`;
  **change 3:** `min(δ,2)` in place of `J_δ⁻¹`).
* `A_XHeight3.lean`: **`full_support`** (`:37`, `y⁺` is a Perron vector of the slice quiver, `ρ(Q) = ρ`);
  **`iter_coord`** (`:113`, Cayley–Hamilton with `g = χ /ₘ (X − ρ)`); **`heights_X`** (`:166`).
* `A_XFrame.lean`: `xi_le` (`:31`), **`caps_X`** (`:182`), **`wild_frame_X`** (`:344`).

### (A10) decidePolyN6 — owned by helper "A_N6" (files `E2E/A_N6*.lean`)

Updated 2026-12-02. Journal: `docs/lean-ug/e2e-A-journal.md` ("A_N6 agent"). Nine files, 2773 lines
(`A_N6Poly` 182, `A_N6Oracle` 372, `A_N6Rows` 302, `A_N6Frame` 330, `A_N6Param` 116, `A_N6Run` 354, `A_N6Cost` 148,
`A_N6Bits` 552, `A_N6Final` 417). All build, standard axioms only (61 lines in `Tests/Axioms5.lean`), no
sorry/native_decide/new axioms, strict closure clean (336 modules). **Status: procedure, soundness, cost bound and
completeness done; correctness is stated given Theorem X′** (`WildFrameXStmt`, `A_N6Run.lean:155`, the (A9)
statement of `wild_frame_X` as a proposition, binder for binder). The unconditional theorem is one line once
`wild_frame_X` is proved (`fun … => wild_frame_X …` closes `WildFrameXStmt`).

**Procedure.** `decidePolyN6 B = decideCompN6 n B = compRec (fun _ B => decideConnN6 B)` (components, (A7)); per
component and candidate order `runSeedN6` (`A_N6Run.lean:57`) is `decideSeedN5` with three changes:
1. *balanced grid*: the query polynomial of the grid point `(rp, rm, σ, ε, j)` is `GvB` (`A_N6Poly.lean:28`,
   `G(t) = tʲ ψ_B(v)`, nonnegative exponents, length `≤ ellB n = 2(qW n (n−1) + 4n + 1)`); the cheap oracle `rawOAB`
   (`A_N6Oracle.lean:243`) with rounded basis values `bvecSB`; `oracle_data_apxB` (`:254`): at a seed there is
   `t > 0`, `t^{2n+1} = ρ`, and for every grid point an exact `Oracle (σ • psiB … t)` whose raw part is the run's
   oracle (`apxRawB_lin_spec` `:80`, `apxRawB_quad_spec` `:129`);
2. *maximizing rows*: `rowsMaxC` (`A_N6Rows.lean:96`) picks `rp` maximizing `|adj(ρI − Φ)_{r,a}|` and `rm` the same for
   `ρ⁻¹` by exact sign queries of `P_r ∓ P_{r'}` at one column (`cmpRow`, `argmaxC`); `rows_max` (`:173`) gives the
   maximality and nonzero-row facts in exactly the form `hpmax hmmax hp0 hm0` of `wild_frame_X`;
3. *budget*: `DX n β = n·2^{XN n β}` in place of `DW n β`: `XX`, `EX` (`A_N6Frame.lean:27,30`), the query bound
   `VX`, `lamX`, `apxPX`, `CoAX` (`A_N6Param.lean`), fuel `NNX = 30000000 n⁵ (XN + n + 1)` (`A_N6Frame.lean:307`).
   The `λ₊` row of the two-test certificate uses `lamOX` (the cheap oracle at `(r₊, r₊, 1, 0, 0)`, exact at a seed:
   `lamOX_exact`, `A_N6Param.lean:101`) and a single point `rootAX` with the new parameters.

**Correctness.** `decidePWN6_sound` (`A_N6Run.lean:129`, unconditional); `wild_every_run_X` (`:191`, given
`WildFrameXStmt`; rows from `rows_max`, frame from Theorem X′, run facts from the `A_N6Frame` copies
`runsValidX_of_frame` `:80`, `runsDivX_of_frame` `:226`, `wildRunFactsX_chamber` `:241`), `decidePWN6_complete`
(`:319`), `decideCompN6_iff` (`:350`).

**Result.**
* `QuiverMutation.cost_decidePolyN6_sharp` (`A_N6Final.lean:381`, no hypothesis):
  `(decidePolyN6 B).cost ≤ 189168·10²³ (n + s + 3)^28`; `cost_decidePolyN6_le` (`:387`): `≤ (n + s + 3)^65`
  (`189168·10²³ ≤ 6³⁷` for `n ≥ 3`; `n ≤ 2`: `cost_decideCompN6_small` `:357`).
* `QuiverMutation.mutationAcyclic_in_P_N6_sharp_of_X (hX : WildFrameXStmt)` (`:406`): for skew `B`,
  `((decidePolyN6 B).val = true ↔ MutationAcyclic B) ∧ (decidePolyN6 B).cost ≤ 189168·10²³ (n + s + 3)^28`;
  `mutationAcyclic_in_P_N6_of_X` (`:412`): the same with `(n + s + 3)^65`.

| term | (A8) N5 bound | (A10) N6 bound | declaration |
|---|---|---|---|
| `XN` / `XX` / `kE` (entry cap `EX < 2^{kE}`) | `size BnC ≈ 7 Z⁶` | `16 Z³` / `18 Z³` / `17 Z⁴` | `PH.xnX` / `PH.xxX` / `PH.exX` (`A_N6Bits` :32/:47/:59) |
| `size` of the query bound | `size VN ≤ 61 Z⁷` | `size VX ≤ 169 Z⁴` | `PH.sVX` :90 |
| bits: `size λ`, `X₀`, `apxP`, `bA` | `Z⁷`…`Z⁹` | `340 Z⁴`, `349 Z⁴`, `704 Z⁶`, `720 Z⁶` | `PH.bitsX` :328, `PH.apxPXC` :396, `PH.bAXC` :420 |
| **one query** | `CoAN ≤ 9·10⁶ Z¹⁹` | **`CoAX ≤ 49300000 Z¹³`** | `PH.CoAXC` :435 |
| queries per macro-step `coefCF + coefJ` | `1310 Z⁹` | `(3473 + 18) Z⁶` | `coefCF_leX` :187, `PH.coefJX` :159 |
| `CFPS₀` (oracle-free affine jump) | `5344001 Z²⁰` | `292001 Z¹⁷` | `CFPS0_leX` :204 |
| `constJ` (oracle-free macro-step) | `3068·10⁸ Z²⁸` | `3090943324372303400 Z¹⁹` (PSD `2(n+1)¹² 231¹⁰`, `2·231¹⁰ ≤ 3090943324372303399·6⁷`; rest `≤ Z¹¹`) | `PH.constJX` (`A_N6Final` :36) |
| **one macro-step** | `3186·10⁸ Z²⁸` | **`30909435·10¹¹ Z¹⁹`** (queries `172106300000 Z¹⁹`) | `PH.cJumpXC` :103 |
| fuel `NN + 2` | `140197561 Z¹¹` | `NNX + 2 ≤ 510000001 Z⁸` | `PH.NNXC` (`A_N6Bits` :532) |
| descent of a run | `44667·10¹⁵ Z³⁹` | `1576381188090943500510000001 Z²⁷` | inside `PH.runXC` |
| run extras: validity / certificate / start | `226·10⁸ Z³⁹` | `125715008406500016 Z²³` / `920133924770 Z²⁷ + …` / `49300001 Z¹⁴` | inside `PH.runXC` |
| basis values of a run | `cBasN ≤ 844358418 Z²⁷` | `cBasX ≤ 820249600 Z²¹` (stated `≤ 17581 Z²⁷`) | `PH.cBasXC` (`A_N6Bits` :503) |
| **one run** | `44668·10¹⁵ Z³⁹` | **`15764·10²³ Z²⁷`** | `PH.runXC` :125 |
| candidate order | `4(2n+1)·R + 577·10⁶ Z³³` | `4(2n+1)·R + 12·10⁹ Z²⁴` (point `setupAX ≤ 11309·10⁶ Z²⁴`, rows `cRowsMax ≤ 524288 Z²⁰ + …`, `cParX`, Berkowitz/adjugate) | `PH.cSeedX_split` :208 |
| one component (global `Z`) | `(2m+1)·178672·10¹⁵ Z³⁹ + 579·10⁶ Z³³` | `(2m+1)·63056·10²³ Z²⁷ + 13·10⁹ Z²⁴` | `cost_decideConnN6_comp` :287 |
| **whole procedure** | `536016·10¹⁵ Z⁴⁰`, `Z⁶⁷` | **`189168·10²³ Z²⁸`, `Z⁶⁵`** | `cost_decideCompN6_sharp` :329 |

Breakdown of `28`: one query `CoAX ~ Z · bA² = Z · (Z⁶)² = Z¹³` (`bA ~ ku · m`, `ku ~ size VX ~ Z⁴`, `m = qW·n − 1 ~
2Z²`) × `Z⁶` queries per macro-step = macro-step `Z¹⁹`; × `NNX + 2 ~ n⁵ · XN ~ Z⁸` macro-steps = run `Z²⁷`; per
component `4(2m+1)` runs, `F = 4R = 63056·10²³ Z²⁷`, `G = 13·10⁹ Z²⁴`; `cost_compRec_le` (A7) sums to
`3n F + n G + n(n+1)⁴ ≤ 3Z·F = 189168·10²³ Z²⁸`. No term exceeds the target. The constant is dominated by the PSD test
of the view inside `constJ` (`2(n+1)¹² 231¹⁰ ≈ 8.7·10²³ (n+1)¹²`, written as `≤ 3.09·10¹⁸ Z¹⁹`; the queries of a
macro-step are `1.7·10¹¹ Z¹⁹`). At `Z = 6` the bound is `≈ 1.2·10⁵⁰` (N5: `≈ 7.2·10⁵¹`).

Where the next power would come from: the fuel `NNX ~ n⁵ · XN` (`Z⁸`) and the query charge `CoAX ~ Z¹³` (the squared
bit length of the rounded values, `apxPX ~ ku · m`); the PSD test is `Z¹²` and not on the critical path.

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
