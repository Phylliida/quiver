# Porting K211's Lean proof: making "two quivers are mutation equivalent ⟺ ZFC is inconsistent" fully formal

Written 2026-11-30. This is an assessment and plan; no production files were written. Lean probes
are in `lean/scratch-K211/` and the journal is `journal-K211.md`.

**Goal.** One Lean theorem in our project, using only the standard axioms:

```lean
theorem zfc_inconsistent_iff_mutEquiv :
    BProv ZFCax_s [] Form.fBot ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable [])
```

Today `ZFMachine.lean` proves only the right-hand link,
`zf_halts_iff : zfTable.Halts [] ↔ MutEquiv …`. The left-hand link,
"K211 halts ⟺ ZFC ⊢ ⊥", is external (S. Patel's Lean 4.32.1 development). The two notions of
"K211 halts" are connected only by a docstring.

---

## (a) Inventory of the K211 Lean development

**Source.** `docs/papers/k211-patel/K211-review-by-email/formal/lean/K211-Lean-review.zip`,
extracted next to it as `K211-Lean/`.

| item | value |
|---|---|
| files | 364 `.lean` files, 46,965 lines (sources in `K211-Lean/lean/`), plus `data/K211.tm` and `data/C212.source.json` |
| build driver | `replay.py` (not run) runs `lean` module by module; there is no lakefile and no `lake-manifest` |
| dependencies | **only `Init` and `Std`**: no Mathlib, no Batteries, no `import Lean` |
| toolchain | Lean 4.32.1 (commit `f054605a…`, from `verification/kernel-receipt.json`) |
| axioms (reported) | the endpoint `k211_blank_halts_iff_zfc_refutation` uses `[propext, Classical.choice, Quot.sound]`; the 4,748 register guards (`KSymbolic.all_register_instructions`) use `[propext, Quot.sound]`; the literal blank run uses no axioms |
| kernel-heavy parts | `K211Blank` (kernel `rfl` over 613,447 machine steps) and `C212CFG` (comparator CFG checks), plus 198 shard files `Guard0 … Guard4728` (24 guards each, `decide +kernel`) |
| options | 218 × `maxHeartbeats 0`, about 225 × `maxRecDepth ≥ 10⁴`; no `native_decide`, no `sorry`, no `axiom` declarations |
| provenance | upstream ProveIt modules from commit `1a5b670a…` (the K215 chain: `FirstOrder/`, `ZF/`, `BoundedZFCConsistency/`, `BusyBeaver/`), plus Patel's K211-specific modules |

### The definitions behind the endpoint (`lean/K211.lean`)

```lean
theorem k211_blank_halts_iff_zfc_refutation :
    (∃ t, (K211Physical.run t K211Frame.blank).state = 211) ↔ BProv ZFCax_s [] Form.fBot
```

**Formulas** (`SetTheory.Form`, `FirstOrder/Fol.lean`):
- Constructors: `fMem i j | fEq i j | fBot | fImp | fAnd | fOr | fAll | fEx`.
- These are De Bruijn formulas of the language `{∈, =}`; terms are variables only. `Form.fBot` is
  falsity.

**Proofs** (`SetTheory.Prov : List Form → Form → Prop`, `FirstOrder/Calculus.lean`):
- **Propositional rules:** assumption, →I/→E, ⊥E, excluded middle (`P_lem : Prov G (a ∨ ¬a)`),
  ∧I/∧E, ∨I/∨E.
- **Quantifier rules:** `P_allI` (premise in the context shifted by `rename succ`), `P_allE` and
  `P_exI` (instantiation by any variable `k`), `P_exE` (the usual eigenvariable discipline via
  shifting).
- **Equality rules:** `P_eqRefl`, and Leibniz `P_eqElim` (from `i = j` and `a[0:=i]` infer
  `a[0:=j]`).

**Relative provability** (`FirstOrder/Completeness.lean`):
`BProv B G φ := ∃ Gb, (∀ x ∈ Gb, B x) ∧ Prov (Gb ++ G) φ`. So `BProv ZFCax_s [] fBot` says that
*some finite list of ZFC axioms derives ⊥*.

**ZFC axioms** (`ZFCax_s f := ZFax_s f ∨ f = sealF Choice_form`, with `ZFax_s` in `ZF/Zf.lean`):
- The universal closures (`sealF`) of Extensionality, Regularity, Power set, Pairing, Union and
  Infinity.
- **Every** instance of the Separation schema `Sep_form φ` and of the Replacement schema
  `Repl_form ψ` (all `φ`, `ψ : Form`; parameters are closed off by `sealF`).
- The closure of Zermelo's Choice.

### Review: is `BProv ZFCax_s [] Form.fBot` really "ZFC ⊢ ⊥"?

I checked every De Bruijn index of every axiom by hand. Each axiom says what it should:

| axiom | formula |
|---|---|
| Ext | `∀x∀y (∀z (z∈x ↔ z∈y) → x=y)` |
| Pair | `∀a∀b∃c∀z (z∈c ↔ z=a ∨ z=b)` |
| Union | `∀a∃u∀z (z∈u ↔ ∃y (z∈y ∧ y∈a))` |
| Pow | `∀a∃p∀z (z∈p ↔ ∀w (w∈z → w∈a))` |
| Inf | `∃x ((∃e (e∈x ∧ ∀w ¬w∈e)) ∧ ∀y (y∈x → ∃s (s∈x ∧ ∀w (w∈s ↔ w∈y ∨ w=y))))` |
| Reg | `∀x (∃y y∈x → ∃y (y∈x ∧ ¬∃z (z∈y ∧ z∈x)))` |
| Sep φ | `∀a∃s∀x (x∈s ↔ x∈a ∧ φ(x, p⃗))` |
| Repl ψ | `(∀x∀y₁∀y₂ (ψ(x,y₁) ∧ ψ(x,y₂) → y₁=y₂)) → ∀a∃b∀y (y∈b ↔ ∃x (x∈a ∧ ψ(x,y)))` |
| Choice | every set of pairwise disjoint nonempty sets has a set meeting each member in exactly one point |

Remarks on the schemas and the calculus:
- **Schema parameters.** The schema formulas cannot mention `a`, `s` or `b` directly. This is
  harmless: parameters are universally closed, and a parameter can be instantiated to `a`.
- **Global functionality in Replacement.** Requiring `ψ` to be functional everywhere is the
  Mendelson-style formulation. It is equivalent to the usual one given Separation.
- **No missing axioms.** There is no separate Empty-set axiom; it is derivable.
- **Standard calculus.** The calculus is classical first-order natural deduction with equality
  (domains nonempty, as usual).
- **Semantic sanity checks proved inside the development.** Soundness
  (`SetTheory.soundness : Prov G a → ∀ e, (∀ x ∈ G, Sat mem e x) → Sat mem e a`,
  `soundness_BProv`) and a completeness/model-existence theorem (`model_exists`) are both
  proved. So `BProv ZFCax_s [] fBot` holds iff ZFC has no model in the sense of `Sat`: the
  object-level theory is not degenerate.

**Verdict:** a faithful formalization of "the first-order theory ZFC proves ⊥". The one residual
point is the usual one for any such statement: what the reader means by "ZFC". The axiom list
above is the standard one, and the pieces are short and readable (about 110 lines in total).

### The machine side

**`K211Physical`** (`K211Physical.lean`, 252 lines, generated from `K211.tm` with the SHA-256
recorded in the header):
- `Configuration = {state : Nat, left right : Nat, head : Int}`. The tape is two binary stacks
  with zero exteriors; the scanned cell is `right % 2`.
- `table : List (Nat × Bool × Nat)` has 422 entries `(write, moveRight?, next)`, and
  `packed := pack table` (proved by `rfl`).
- `step c` is the identity if `c.state ≥ 211`. Otherwise it decodes entry `2·state + right%2` from
  `packed` and moves:
  - right: `⟨q, 2·left + b, right / 2, head + 1⟩`;
  - left: `⟨q, left / 2, left % 2 + 2b + 4(right/2), head − 1⟩`.
- `run n c` iterates `step` `n` times.

**`K211Frame.blank`:** `⟨0, 0, 0, 0⟩`, i.e. state 0 on an all-zero tape.

This is the standard semantics: two symbols, a two-way infinite tape, and halting = reaching label
211, with the literal table. Checking `table` against `K211.tm` takes one `decide` (step (c) below).

---

## (b) Compatibility with our toolchain (Lean v4.30.0-rc2)

### Safety check (done before compiling anything)

I grepped all 364 files for these patterns. Hit counts:

| pattern | hits | what the hits are |
|---|---|---|
| `IO`, `IO.Process`, `System.FilePath` | 0 | — |
| `#eval`, `run_cmd`, `run_elab`, `run_meta` | 0 | — |
| `initialize` | 1 | in a comment |
| `@[extern`, `implemented_by`, `unsafe` | 0 | — |
| `import Lean` (no metaprogramming) | 0 | — |
| `native_decide`, `ofReduceBool`, `sorry`, `axiom` declarations | 0 | — |
| `opaque` | 1 | in a comment |
| `macro` | 2 tactic macros | `mem_tac` = `intro x; simp only […]; grind`; `params_tac` = `repeat (first \| assumption \| omega \| apply params_upd)` |

So the files only define and prove. `replay.py` and the other Python and C files were **not**
executed.

### Build probe

The probe is a separate scratch Lake package, `lean/scratch-K211/pkg/`:
- `lean-toolchain` is v4.30.0-rc2;
- a copy of the sources is in `src/`;
- the lakefile lists all 364 modules as roots.

Our lakefile is untouched. The log is `lean/scratch-K211/pkg/build.log`.

**Result:** **358 of the 364 modules compile unchanged** under v4.30.0-rc2, with no source edits
and 16 linter warnings.
- **Wall time:** about 52 minutes on 64 cores (211 CPU-minutes). 45 of those minutes were the one
  failing file below, before I stopped it; everything else took about 7 minutes.
- **Heaviest modules:**
  - `ControlCases` 282 s
  - `C212CFG` 258 s
  - `K211Blank` 202 s (the kernel `rfl` over 613,447 steps passes)
  - `RegisterAddresses` 172 s
  - `AXCertificate` 163 s
  - 198 guard shards at 45–60 s each, run in parallel
- **Axioms:** reported as `[propext, Quot.sound]` for the guards and none for the blank run, as in
  the packet.

**The one failure: `AXCompose.lean` (47 lines).** The kernel check of the private lemma
`through_gate` does not finish:
- with the file's `maxHeartbeats 0`, I killed it after 45 minutes at 173 GB of resident memory;
- with `maxHeartbeats 400000`: `(kernel) deterministic timeout` after 14 minutes;
- a variant using `dsimp only` instead of `simp only` gives the same timeout (3 minutes at 200,000).

The `rfl` sub-step (`eqStack`) on its own checks in 0.5 s (`lean/scratch-K211/AXProbe1.lean`). So
the cost is the kernel's definitional-equality check of the final composition
`first.trans (middle.trans gate)`. It presumably unfolds the large data definitions
(`Native212.theory`, `rows`, `rawBundle`).

**Not compiled yet:** `AXCompose` and its 5 dependents, `AXCommand`, `Source211`, `K211Program`,
`EndpointAudit` and `K211` (the endpoint).

**Likely cause:** a difference in kernel definitional-equality behaviour between v4.30.0-rc2 and
4.32.1; the packet reports a passing 4.32.1 replay. **Not verified:** there is no `elan` binary on
this machine, so installing 4.32.1 would mean fetching a toolchain by hand. I left that for the
coordinator to approve.

**Estimated fix:** restructure `through_gate`'s last step so that each check is local:
- state the intermediate frames with `show`;
- prove the frame equalities as small `rfl`/`decide` lemmas;
- if needed, hide the big data behind a structure or `opaque`-style wrapper, so the kernel never
  unfolds it during composition.

This is 0.5–2 days and uncertain. The 5 downstream files may need similar treatment; how much is
unknown until they compile. The alternative, bumping the whole project to Lean ≥ 4.32 together with
a Mathlib bump, is out of proportion.

### Coexistence with Mathlib

I loaded Mathlib, `QuiverMutation.Exec.ZFMachine` and the K211 core modules (`K211Physical`,
`Blank211`, `BoundedZFCConsistency.Choice`, `FirstOrder.Completeness`) together in one file,
`lean/scratch-K211/MathlibTest1.lean`, by extending `LEAN_PATH`.
- **No name clashes.** Their namespaces (`SetTheory.*`, `LeanProofs.*`, `KSymbolic`, `K211*`) do
  not collide with Mathlib's.
- **Bridge step 4 is already done there:**
  `k211_tables_agree : Exec.k211Std = (K211Physical.table.map …) ++ [none, none]` holds by
  `decide +kernel` and uses **no axioms**. Our transcription and their literal table agree.
- **Still to check after the AXCompose fix:** importing the endpoint module `K211` together with
  Mathlib.

---

## (c) The semantic bridge

### Statement

```lean
/-- K211's own semantics agrees with Mathlib TM0 halting of our `zfTable`. -/
theorem k211_bridge :
    (∃ t, (K211Physical.run t K211Frame.blank).state = 211) ↔ zfTable.Halts []
```

It factors through a **generic theorem about `stdToTM0`**. This theorem also closes the
docstring-only gap in `ZFMachine.lean` and `PerProgram.lean` (Antihydra) for every table. It uses a
standard write-and-move semantics on Mathlib tapes:

```lean
structure StdCfg where (q : ℕ) (T : Turing.Tape ℕ)

def stdStep (Q nSym : ℕ) (std : List StdEntry) : StdCfg → Option StdCfg
  | ⟨q, T⟩ => if q < Q ∧ T.head < nSym then
      (std.getD (nSym * q + T.head) none).map fun e => ⟨e.2.2, (T.write e.1).move e.2.1⟩
    else none

theorem stdToTM0_halts_iff (Q nSym : ℕ) (std : List StdEntry) (hlen : std.length = Q * nSym)
    (hok : ∀ e ∈ std, ∀ w d Y, e = some (w, d, Y) → w < nSym ∧ Y < Q) (l : List ℕ)
    (hl : ∀ s ∈ l, s < nSym) :
    (StateTransition.eval (Turing.TM0.step (finδ (3 * Q) nSym (stdToTM0 Q nSym std)))
        (Turing.TM0.init l)).Dom ↔
      (StateTransition.eval (stdStep Q nSym std) ⟨0, Turing.Tape.mk₁ l⟩).Dom
```

### Proof plan

**1. `stdToTM0` index lemmas** (about 100 lines).
- For `i < Q·nSym`, `(stdToTM0 …).getD i none = (std.getD i none).map (write …)`. This uses
  `getD_append`, `getElem_map` and `getElem_range`.
- For `Y < Q`, `j < 2`, `s < nSym`, the entry at `Q·nSym + nSym·(2Y + j) + s` is
  `some (Y, move (j = 0 ? L : R))`. This needs indexing into the `flatMap` of blocks of constant
  length `2·nSym`, proved by induction on `Q` via `List.range_succ` and `flatMap_append`.

**2. `stdToTM0_halts_iff`** (about 120 lines). Apply `StateTransition.tr_eval_dom` with
`Respects (stdStep …) (TM0.step …) (fun c d => d = ⟨c.q, c.T⟩ ∧ c.q < Q)`.
- When a standard step exists, the TM0 machine first writes `w` (moving to the intermediate state
  `Q + 2Y + dir`), then moves `d` back to `Y`. That is two steps (`TransGen`). The second step is
  defined because the new head is `w < nSym`.
- When the standard step is `none`, `finδ` is `none` too: either the entry is `none`, or a guard
  fails, and the guards agree.

**3. Table decoding of `K211Physical.packed`** (about 60 lines). For `i < 422`,
`(packed >>> (10·i)) % 1024 = enc (table[i])`, where `enc (b, r, q) = b + 2r + 4q < 1024`. Proved by
induction on `i` from `pack`, plus `packed_agrees_with_literal_table`.

**4. Table agreement.** `k211Std = table.map (fun (w, r, q) => some (w, if r then .right else
.left, q)) ++ [none, none]`, by `decide +kernel` (both are 424-element lists; seconds).

**5. Tape encoding** (about 120 lines).
- `tapeOf l r : Tape ℕ := ⟨r % 2, ListBlank.mk (bits l), ListBlank.mk (bits (r / 2))⟩`, where
  `bits n` lists the binary digits of `n`, least significant first.
- Key lemma: `ListBlank.mk (bits n) = (ListBlank.mk (bits (n/2))).cons (n % 2)`; for `n = 0` this
  uses the blank `0 = default`.
- Then `tapeOf` of each `step` equals `((tapeOf l r).write b).move d`. Both cases (right and
  left) were checked on paper in the analysis behind this note.
- `tapeOf 0 0 = Tape.mk₁ []`.

**6. Halting transfer** (about 80 lines).
- Make K211's step partial: `f c := if c.state ≥ 211 then none else some (step c)`.
- `Respects f (stdStep 212 2 k211Std) (fun c s => s = ⟨c.state, tapeOf c.left c.right⟩ ∧
  c.state ≤ 211)`: one step to one step. At state 211 both sides are `none`; state 211 has two
  `none` rows.
- `(eval f blank).Dom ↔ ∃ t, (run t blank).state = 211`. This uses the invariant `state ≤ 211`
  (every target in the table is `≤ 211`, checked by `decide`) and the fact that `run` is
  stationary after halting.

**7. Compose** steps 6 and 2 (with `l = []`) and unfold `zfTable`/`mkTable`.

**Estimate:** about 450–550 lines in total. Steps 1, 2 and 5 are generic and reusable; steps 3, 4
and 6 are K211-specific.

**Probes already done (all compile):**
- Step 1: `lean/scratch-K211/IndexProbe.lean`, about 45 lines: the `flatMap` block indexing,
  `stdToTM0_main` and `stdToTM0_mid`.
- Step 5: `lean/scratch-K211/BridgeProbe.lean`, about 45 lines: `mk_bits`, `step_right`,
  `step_left`, `tapeOf_blank`.
- Step 4: `k211_tables_agree` in `MathlibTest1.lean`.

The remaining risk in the bridge is bookkeeping, not mathematics.

---

## (d) Target theorem and milestone plan

```lean
theorem zfc_inconsistent_iff_mutEquiv :
    BProv ZFCax_s [] Form.fBot ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable []) :=
  (k211_blank_halts_iff_zfc_refutation.symm.trans k211_bridge).trans zf_halts_iff
```

Its axioms would be `propext`, `Classical.choice`, `Quot.sound`: the union of K211's and ours.

| id | content | lines | risk |
|---|---|---|---|
| **K0** | Licensing clearance (see below) | — | **blocking** for committing Patel's own files |
| **K1** | Vendor the 364 files under `lean/QuiverMutation/K211/` (or a second `lean_lib` in our lakefile, if the coordinator prefers). Mechanical import rewriting (`import X` → `import QuiverMutation.K211.X`), keeping a hash manifest against `snapshot.json`, plus fixes for the toolchain differences found in (b). | 47k vendored (≈0 written) + ≈50–200 lines of fixes (AXCompose, possibly its 5 dependents) | build time (see (b)); possible clashes with Mathlib names in files that import both |
| **K2** | Generic `stdToTM0_halts_iff` (steps 1–2) in `Exec/StdSemantics.lean`; also closes the docstring gap for Antihydra, K211 and K215 | 220 | low |
| **K3** | K211 bridge (steps 3–7) in `Exec/K211Bridge.lean` | 280 | low–medium (`ListBlank` bookkeeping) |
| **K4** | `zfc_inconsistent_iff_mutEquiv` in `Exec/ZFFormal.lean`, plus a `#print axioms` record | 30 | low |

### Risks

- **Licensing.** The upstream parts carry licenses:
  - ProveIt modules: MIT-0 (no attribution needed).
  - Wade compiler: MIT-0.
  - Glazer material: MIT (keep the copyright and permission notice).

  The packet states no license for Patel's own K211-specific modules: `K211Physical`, `K211Blank`,
  `Blank211`, `Frame211`, `Guard*`, `C212*`, `K211Program`, … Without one, redistribution in our
  repository is not clearly permitted. Ask the author (contact via the bbchallenge wiki or Discord)
  for a license, ideally MIT or MIT-0. Until then, keep the port local and uncommitted.
  Alternatively, re-derive those modules ourselves; they are mostly generated data and kernel
  checks.
- **Build time.** Kernel-heavy modules (`K211Blank`, `C212CFG`, 198 guard shards) — see (b). They
  would be rebuilt by any full `lake build`. Mitigation: keep them in a separate `lean_lib` that is
  only built on demand. A targeted `lake build` of the final theorem still needs them once; after
  that the oleans are cached.
- **Trust.** The final theorem would rest on Lean's kernel evaluating about 4,748 guard checks and
  a 613,447-step run. These are ordinary kernel computations (no `native_decide`).
- **Statement drift.** Our statement uses their `BProv ZFCax_s [] Form.fBot`. The review in (a)
  finds it faithful. We might later restate it with a more readable, self-contained definition of
  ZFC; doing so means proving the two equivalent (a small, separate milestone).

## Recommendation

**Yes, it is feasible, with one concrete blocker.** About 98% of the development (358 of 364
modules) compiles on our toolchain without changes. It uses no Mathlib, so there are no version
conflicts, and it coexists with Mathlib in one environment. The statement is a faithful
formalization of "ZFC ⊢ ⊥". The bridge to our semantics is routine; the three probes above compile.
What remains:

1. **K2 + K3 now** (bridge, about 500 lines, low risk). These are worth doing even if the port
   stalls:
   - they close the docstring gap for every `stdToTM0` table (Antihydra, K211, K215);
   - they reduce the external dependency to exactly the published Lean statement about
     `K211Physical.run`.

   K3 needs `K211Physical.lean` (252 lines) in our tree. It compiles alone and is generated from
   `K211.tm`, so it falls under the same licence question.
2. **K0 in parallel:** ask S. Patel for an explicit licence for the K211-specific files. The
   upstream ProveIt, Glazer and Wade parts are MIT or MIT-0.
3. **K1, time-boxed** (about 2 days):
   - first, with approval, install Lean 4.32.1 and check whether `AXCompose` passes there; this
     confirms whether the cause is the toolchain;
   - then make `through_gate` (and any similar spots downstream) kernel-friendly under 4.30;
   - vendor the 364 files under `lean/QuiverMutation/K211/` with rewritten imports and a hash
     manifest, possibly as a separate `lean_lib` so that a normal build does not pay the roughly
     10 CPU-minutes of kernel checking.
4. **K4:** the 30-line `zfc_inconsistent_iff_mutEquiv`. Its axioms would be `propext`,
   `Classical.choice` and `Quot.sound`.

If K1 fails, the honest fallback is the state after K3:
`(∃ t, (K211Physical.run t K211Frame.blank).state = 211) ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable [])`,
with the remaining link `k211_blank_halts_iff_zfc_refutation` cited verbatim from the replayed
4.32.1 development.

