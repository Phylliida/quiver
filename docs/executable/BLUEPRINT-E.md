# BLUEPRINT-E: making the undecidability pipeline executable

Written 2026-11-29. Design document: no production files exist yet. Probes are in `lean/scratch-E/`
(`Size1.lean` … `Size5.lean`); every number below either comes from these probes or from a closed formula that
was checked against the real definitions on a toy machine (§3.1).

**End state.** `WordProblem.univTable` is a computable `def`. Hence `univMM`, `nbGens`, `nbRels`, `nbWord`
(Track N) and `Tang.tangN`, `Tang.tangB0`, `Tang.tangQuiver` (Track Q) are computable `def`s. Every theorem
statement is unchanged: the INTERFACE.md exports, and also `univTable_spec`, `univCode_eval`, `nbWord_spec`, ….
Only the standard axioms are used. A demo evaluates concrete numbers: the sizes of the universal instance,
and the sizes of per-program instances (Antihydra, a Collatz cycle searcher, a ZF-consistency machine).

---

## 0. Where the noncomputability is today (`WordProblem/Universal.lean`)

| item | why it is noncomputable | fix (milestone) |
|---|---|---|
| `univCode` | `Classical.choose` of `ToPartrec.Code.exists_code` (an ∃ over a `Nat.Partrec'` derivation, which is a Prop) | an explicit universal program `univCodeE` (E1–E3) |
| `Inhabited UΛ`, `M₁`, `M₀` | they mention `univCode` (`trNormal univCode halt`); `TM2to1.tr` and `TM1to0.tr` are computable | automatic once `univCode` is |
| `S₁ = TM2to1.trSupp …`, `TM1.stmts`, `S₀ = TM1to0.trStmts …` | Mathlib defines them under `open scoped Classical` (Finset operations with classical `DecidableEq`) | own list-based supports + computable `DecidableEq` (E4) |
| `eΓ = Fintype.equivFin Γ₁` | `Trunc.out` | explicit base-5 numbering of `Γ₁` (E5) |
| `encS`/`decS` | classical membership in `S₀`, `Finset.equivFin` | list-index numbering with the start state at index 0 (E5) |
| `U` | marked `noncomputable` only for convenience; used only in proofs | keep it |

`PartrecToTM2.codeSupp` **is already computable** (`Λ'` has a computable `DecidableEq`), and so are
`PartrecToTM2.tr`, `TM2to1.tr` and `TM1to0.tr`. Probe `Size1.lean` runs `#eval (codeSupp c halt).card`.

---

## 1. The explicit universal program (question 1)

`univTable_spec` needs a fixed `ToPartrec.Code` `u` with `u.eval [m] = pure <$> U m`, where
`U m = (ofNat Nat.Partrec.Code m.unpair.1).eval m.unpair.2`. That is exactly the existing lemma
`univCode_eval`. Everything after it in N1 (the TM2/TM1/TM0 chain, `tm2_dom`, `input_eq`) uses only that lemma.

### 1.1 Routes compared

**(a) A ToPartrec self-interpreter written in ToPartrec, reusing Mathlib's small-step semantics** (`Cont`, `Cfg`,
`stepNormal`, `stepRet`, `step`, `code_is_ok`, `stepNormal_eval` in `TuringMachine/Config.lean`).
- *Encoding of programs.* A `Code` is a number, `enc zero' = 0`, `enc succ = 1`, `enc tail = 2`, and
  `enc (cons f g) = 3 + 4·pair (enc f) (enc g)` (similarly for `comp`, `case`, `fix`). A list-friendly alternative
  is prefix order on the list itself, `[3] ++ enc f ++ enc g`. Value lists `v : List ℕ` and the lists saved in
  `cons₁` frames are numbers too (`[] ↦ 0`, `a :: l ↦ pair a (enc l) + 1`).
  - With numbers, the state is a short list, and one interpreter step is a bounded number of `pair`/`unpair` calls.
  - With prefix lists, every step needs loops that skip or split list segments, because ToPartrec reads only the front.
- *Reuse.* Mathlib's `step` is not bounded-work: `stepNormal` recurses into the code. The interpreter therefore runs a
  finer machine (one constructor per step), and needs a simulation proof against Mathlib's `step` (~250 lines).
- *How Nat.Partrec.Code programs reach it.* The machine expects a ToPartrec code, but `univTable_spec` and
  `nbWord` start from a `Nat.Partrec.Code`. So route (a) also needs (c).

**(b) Data-level mirrors of `Nat.Partrec'`/`Primrec'` derivations, plus a data-level `exists_code`.**
- Compiling a data-level derivation is easy: a Type-valued copy of `Nat.Partrec'`, with the compiler and its proof
  copied from `exists_code` (~200 lines).
- But we also need an *explicit derivation of "U is partial recursive"*. Mathlib proves `Partrec U` through
  `Nat.Partrec.Code.eval_part`, which needs `evaln_prim` and the entire `Primrec`/`Partrec` closure library
  (`Primrec.lean`, `Primrec/List.lean`, `Partrec.lean`, `PartrecCode.lean`, about 4k lines of Prop-level proofs).
- Every lemma of that library would need a data-level twin. Estimate: 5–8k lines. **Rejected.**

**(c) Make the universal function range over ToPartrec codes.** Pair it with a Lean-level computable compiler
`toTP : Nat.Partrec.Code → ToPartrec.Code`; `nbWord c n` would put `enc (toTP c)` and `n` on the tape.
- *Requirements.*
  - `toTP` with its correctness proof. `Nat.Partrec.Code` semantics uses `Nat.pair`/`unpair`, so ToPartrec codes
    for `pair`/`unpair` are needed anyway (~400 lines).
  - `Primrec (enc ∘ toTP)` for `nbWord_computable`, via `Nat.Partrec.Code.rec_prim` (~250 lines).
  - A new `UnivTable.input` and a new statement of `univTable_spec`. These are internal, but they also force changes
    to Track N's `Computability.lean` (~150 lines).
- *Cost.* (a) + (c) cost about 0.6–0.9k lines more than (d) below, and they change internal statements.

**(d) (chosen) A self-interpreter for `Nat.Partrec.Code` written in ToPartrec, through a verified mini-compiler.**
The universal program interprets *Nat.Partrec.Code programs given by their Mathlib code number*. It has
exactly the interface of today's `univCode`: input `[m]`, output `pure <$> U m`. Hence:
- **No statement changes anywhere.** `univCode_eval`, `univTable_spec`, `UnivTable.input`, `nbWord` and Track N's
  `Computability.lean` stay as they are.
- **No `toTP` and no Primrec plumbing.** The interpreter decodes the code number itself.
- The only new mathematics is (i) arithmetic in ToPartrec (`pair`, `unpair`, `div2`, `bodd`, add/sub/mul,
  comparisons) and (ii) a small-step machine for `Nat.Partrec.Code` with its correctness proof, done the way
  `Config.lean` does it.

Route (d) also needs arithmetic, like (a) and (c). But it interprets a language whose *values are numbers*, so
the interpreter state is a fixed-shape list of numbers plus a stack of fixed-size frames. Every step is a bounded
stack operation: no list-segment loops, and no list-valued fields.

### 1.2 Design of route (d)

**(i) The ToPartrec programming library (E1).**
- *Standalone semantics.* Lemmas for Mathlib's `Code.prec` and `Code.rfind`. Their proofs currently live inside
  `ToPartrec.Code.exists_code`; extract them.
- *Arithmetic codes.* `addC`, `subC`, `mulC`, `leC`/`eqC` (0/1 tests), `div2C`, `boddC`, `sqrtC`
  (an `rfind` for the least `s` with `n < (s+1)²`), `pairC`, `unpairC`. Each comes with
  `(·).eval [a, b, …] = pure [f a b …]`.
- *A tiny first-order expression language* `E` (variables = positions in the input list; `zero`, `succ`, `pred`,
  `add`, `sub`, `mul`, `pair`, `fst`, `snd`, `div2`, `bodd`, `ifz`, constants).
  - `E.eval : List ℕ → E → ℕ`, and a compiler `E.compile : E → ToPartrec.Code` with
    `(E.compile e).eval env = pure [e.eval env]`.
  - A stack-operation compiler `stackOp d es` with `eval env = pure (es.map (·.eval env) ++ env.drop d)`:
    pop `d` cells and push the values of `es`.
- With this, the step function is *data* written in `E`, and its correctness is `rfl`/`simp` on concrete terms.

**(ii) The small-step machine for `Nat.Partrec.Code` (E2).** Continuation frames:
`halt | pair₁ cg n k | pair₂ x k | comp cf k | prec cg a y top k | rfind cf a m j k`. Configurations are
`eval c n k | ret k x | halt x`. The steps:
- `eval zero n k ↦ ret k 0`, `eval succ n k ↦ ret k (n+1)`, `eval left/right n k ↦ ret k n.unpair.1/2`;
- `eval (pair cf cg) n k ↦ eval cf n (pair₁ cg n k)`, `ret (pair₁ cg n k) x ↦ eval cg n (pair₂ x k)`,
  `ret (pair₂ x k) y ↦ ret k (pair x y)`;
- `eval (comp cf cg) n k ↦ eval cg n (comp cf k)`, `ret (comp cf k) y ↦ eval cf y k`;
- `eval (prec cf cg) n k ↦ eval cf a (prec cg a 0 t k)` with `(a, t) = unpair n`;
  `ret (prec cg a y t k) i ↦ if y = t then ret k i else eval cg (pair a (pair y i)) (prec cg a (y+1) t k)`;
- `eval (rfind' cf) n k ↦ eval cf (pair a m) (rfind cf a m 0 k)` with `(a, m) = unpair n`;
  `ret (rfind cf a m j k) v ↦ if v = 0 then ret k (j+m) else eval cf (pair a (j+1+m)) (rfind cf a m (j+1) k)`;
- `ret halt x ↦ halt x`.

Correctness in `Config.lean` style:
`StateTransition.eval step (eval c n k) = (c.eval n >>= K.eval k)`, which needs a `K.eval` for continuations.
The proof uses an `Ok` predicate, with loop lemmas for `prec` and `rfind` modelled on Mathlib's `cont_eval_fix`.
Corollary: `eval step (eval c n halt) = halt <$> c.eval n`.

**(iii) The interpreter (E3).**
- *Serialisation.* A configuration becomes a list: `[0, c, n] ++ frames`, `[1, x] ++ frames` or `[2, x]`.
  Each frame is `[tag, fields…]`; code fields are Mathlib code numbers.
- *Decoding a code number* (`ofNatCode`) is an `E`-program: cases `0..3`; for `n+4`, `bodd n`, `bodd (div2 n)` and
  `unpair (div2 (div2 n))`.
- *The body.* It dispatches on the mode and the code tag with nested `case`. Each branch is one `stackOp`, and the
  body prepends a continue flag (0 at `halt`) for Mathlib's `fix`.
- *Keeping the code small.* Every arithmetic subroutine should appear O(1) times in the body: first compute
  `unpair n` and the decoded children once (a "pre-step" `stackOp`), then dispatch with only
  `head`/`tail`/`cons`/`case`.
- *The program.* `univCodeE := comp final (comp (fix body) init)` with `init [m] = [0, m.unpair.1, m.unpair.2, 0]`.
- *The theorem.* `univCodeE_eval : univCodeE.eval [m] = pure <$> U m`. It follows from the simulation lemma
  `body.eval (ser cfg) = pure (flag cfg :: ser (step cfg))`, Mathlib's `Code.fix_eval` with `PFun.fix` induction
  (to get `StateTransition.eval`), (ii), and `Denumerable.ofNat` = `ofNatCode`.

**Expected size of `univCodeE`.** Measured sizes of naive combinators: `addC` 78 nodes, `mulC` 167 nodes. A sqrt
via `rfind` is about 300 nodes, `unpair` about 600, `pair` about 450, and the code decoder about 900. With O(1)
occurrences of each, the body is about **2,000–6,000 ToPartrec nodes** (central estimate 3,500). This is the main
uncertainty in the sizes of §3.

**Line estimate for route (d):** E1 1.0–1.3k, E2 0.5–0.7k, E3 0.7–1.0k, so **2.2–3.0k lines**.

---

## 2. Computable supports and numberings (question 2)

**Supports (E4).** We need any finite set containing the reachable states, not Mathlib's exact Finsets. So we
build **lists without deduplication**:
- `S₂L := (codeSupp c halt)` as a list. Better: a list version of `codeSupp'` with no dedup, because Finset dedup
  is quadratic and dominates the run time (see the timings below).
- `S₁L := S₂L.flatMap (fun l => normal l :: trStmts₁L (tr l))`.
- `stmtsL := none :: S₁L.flatMap (fun l => (stmts₁L (TM2to1.tr M₂ l)).map some)`.
- `S₀L := (some (M₁ default), none) :: stmtsL ×ˢ [none, some consₗ, some cons, some bit0, some bit1]`, with the
  start state first.

The functions `trStmts₁L` and `stmts₁L` are the obvious list versions of Mathlib's `trStmts₁` and `stmts₁`;
`Size2.lean` compiles them.

Proof obligations:
- `x ∈ S₁L ↔ x ∈ TM2to1.trSupp M₂ S₂`, and the same for statements and for `S₀`, by induction and the
  Finset `mem_*` lemmas, which do not depend on the instance.
- Then Mathlib's `tr_supports` transfers, because `Supports` depends only on membership.

**Computable `DecidableEq`** is needed for the state numbering (`idxOf`). Write these by hand, like Mathlib's
`Λ'.instDecidableEq`:
- `TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')`: its function fields have domain `Option Γ'` (5 points);
- `TM2to1.Λ' …` and `StAct`;
- `TM1.Stmt Γ₁ L₁ (Option Γ')`: function fields have domain `Γ₁ × Option Γ'` (6,250 points; correct, but slow per
  comparison).

All of these are `decidable_of_iff'` with `Fintype.decidablePiFintype` (~150 lines). The instance
`deriving instance Fintype for Turing.PartrecToTM2.K'` moves from `Universal.lean` into E4's file; E6 deletes the
old line.

**Numberings (E5).**
- *Symbols.* `Γ₁ = Bool × (K' → Option Γ')`. Set `o none = 0`, `o (some consₗ) = 1`, …, `o (some bit1) = 4`, and
  order `K'` as main, rev, aux, stack:
  `encΓ (b, f) = b.toNat + 2·(o f₀ + 5 o f₁ + 25 o f₂ + 125 o f₃)` (the blank goes to 0), with `decΓ` by base-5
  digits. Then `nS = 1250`, and `decΓ_encΓ`, `encΓ_lt` follow by `decide`/`omega` on the finite types.
- *States.* `encS q := if q ∈ S₀L then S₀L.idxOf q else 0` and `decS n := S₀L.getD n default`. Duplicates in the
  list are harmless: `idxOf` returns the first occurrence, and `getD` returns `q` there. Also `encS default = 0`,
  and `encS q < S₀L.length` for all `q`.
- *Generic in the code.* E5 builds `tableOf (c : ToPartrec.Code) : UnivTable` with
  `tableOf_spec : (c.eval [m]).Dom ↔ (tableOf c).Halts ((tableOf c).input m)`. This is `Universal.lean`'s proof with
  `univCode` replaced by an arbitrary `c` (`PartrecToTM2.tr_eval`, `TM2to1.tr_eval_dom`, `TM1to0.tr_eval`,
  `TM0.Machine.map_respects`).

---

## 3. Sizes (question 3)

### 3.1 Closed formulas, checked against the definitions

For a table `T` with `nQ` states and `nS` symbols (all definitions are Track N's and Track Q's):

```
M      = nS + 2 nQ + 3
quads  = (3 nQ + 2)(nS + 1)        (normal, mirrored, back rules: nQ(nS+1) each; gl, er: nS+1 each)
nbGens = quads + 4
|rels| = 4·quads + 2               (1 + 3n + 1 + n)
mT     = (4 + 2·nbGens)(1 + |rels|)  (gList = [] :: generators, relators, generator·relator)
nK = 2 mT,  nFr = nK + 4,  tangN = NT = (2 nK + 4 nFr² + nFr) + 6 nFr   ≈ 16 mT² ≈ 1024·quads⁴
```

Check (`scratch-E/Size3.lean`, actual definitions, toy machine with `nQ = 3`, `nS = 2`):
`(simMachine T).M = 11`, `quads.length = 33`, `(presRels _).length = 134`, `mT = 10530`, `NT = 1,774,957,952`.
These are identical to the formula.

### 3.2 Constants of the Mathlib chain (measured, `Size2.lean`, `Size5.lean`)

| ToPartrec code size | TM2 labels (`codeSupp`) | TM1 labels (no dedup) | TM1 statements (no dedup) |
|---|---|---|---|
| 3 (`Code.id`) | 4 | 8 | 33 |
| 78 | 313 | 1,163 | 5,810 |
| 167 | 696 | 2,592 | 12,951 |
| 1,017 | 4,276 | 15,932 | 79,611 |
| 2,037 | 8,572 | 31,940 | 159,603 |

This is linear: about **78 TM1 statements per node**. Since `nQ = 5·(1 + #statements)`, we get **nQ ≈ 390·size**.
The symbol count is fixed by `TM2to1`: **nS = |Bool × (K' → Option Γ')| = 2·5⁴ = 1250**.

### 3.3 The universal instance (`scratch-E/Size4.lean`)

| `univCodeE` size | nQ | M | quads = nbGens − 4 | \|nbRels\| | mT | **tangN** |
|---|---|---|---|---|---|---|
| 2,000 | 7.7·10⁵ | 1.54·10⁶ | 2.89·10⁹ | 1.16·10¹⁰ | 6.7·10¹⁹ | 7.1·10⁴⁰ |
| 3,500 (central) | 1.35·10⁶ | 2.70·10⁶ | 5.06·10⁹ | 2.02·10¹⁰ | 2.0·10²⁰ | **6.7·10⁴¹** |
| 6,000 | 2.31·10⁶ | 4.62·10⁶ | 8.67·10⁹ | 3.47·10¹⁰ | 6.0·10²⁰ | 5.8·10⁴² |

The longest relator has about `2M² ≈ 1.5·10¹³` letters (central estimate).

### 3.4 What can be evaluated

- **nQ (exact).** Build `S₀L` for `univCodeE` and take its length. This takes linear time. With interpreted `#eval`,
  the 1,017- and 2,037-node codes took about 8 minutes together in the probe, mostly spent in `codeSupp`'s quadratic Finset dedup; a
  no-dedup `S₂L` removes that. So `#eval` suffices: no compiled executable is needed.
- **Everything else in the size table.** These are Nat formulas, evaluated instantly. They are evaluated through
  proven closed forms (`quads_length`, `presRels_length`, `mT_eq`; `NT` is already a closed form), **not** through
  the definitions. `(presRels univMM).length` would build relators with 10¹³ letters.
- **A single entry of `tangB0`/`tangQuiver`.** Infeasible for the universal instance, and for every non-toy
  instance:
  - `Lodd` and `Kstar` are maxima over `(2 mT)²` index pairs (10⁴⁰ for the universal instance), and every entry
    depends on them through `pT`, `Gw` and `Dmat`;
  - the normals `vT i` are matrices of words up to `2M²` letters long, whose entries have about `8M²` bits.
  - Even the toy instance (`mT = 10530`, words ≤ 242 letters) needs about 1.1·10⁸ products of ~1,000-bit integers
    just for `Lodd`. That is feasible only with memoisation (compute `vT` once, `Lodd` once) and compiled code.
    The current definitions recompute `Lodd` at every entry.
  - The demo therefore shows sizes, plus (optionally) entries of the toy instance via a memoised evaluator proven
    equal to `quiverOf`.
- **`δℕ` at one point** (a single transition of the universal TM0). This costs `O(nQ)` statement comparisons
  (`idxOf`). It is fine compiled; it takes minutes interpreted.

---

## 4. Per-program variants (question 4)

### 4.1 Hand-written TM0 tables: already available, no new theory

For **any** `T : UnivTable`, the existing generic lemmas chain directly:

```lean
theorem halts_iff_mutEquiv (T : UnivTable) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (quiverOf (presRels (simMachine T)) (XT _))
      (quiverOf (presRels (simMachine T))
        (YT _ (commWord (simMachine T).quads.length (stD T 0) (tapeVal T l)))) :=
  (sim_halts_iff T l hl).symm.trans ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquiv _ _))
```

This takes about 30 lines, and it is computable *today*: `simMachine`, `presRels`, `quiverOf` and the rest are
computable functions of `T`. A standard TM with `Q` states (write and move in one step) becomes a Mathlib TM0
(move *or* write per step) with `nQ ≤ 3Q`: each transition gets an intermediate "write done, now move d" state.

| machine | Q (standard) | symbols | nQ | quads | mT | **tangN** |
|---|---|---|---|---|---|---|
| toy (`scratch-E/Size3`) | – | 2 | 3 | 33 | 10,530 | 1.77·10⁹ |
| **Antihydra** (BB(6) cryptid, a Collatz-like open problem) | 6 | 2 | 18 | 168 | 234,900 | **8.8·10¹¹** |
| Collatz nontrivial-cycle searcher (hand-written, dovetailed; estimate ~200 states) | ~200 | 6 | ~600 | 12,614 | 1.27·10⁹ | **2.6·10¹⁹** |
| ZF-inconsistency searcher (Riebel 2023, 748 states) | 748 | 2 | 2,244 | 20,202 | 3.27·10⁹ | **1.7·10²⁰** |

**Collatz searcher design.** Fields `B`, `n`, `x`, `ctr` in binary. For `B = 1, 2, …` and `n = 1..B`: put `x := n`,
then repeat `B` times `x := x/2` or `3x+1`, and halt if `x = n` and `n ≥ 5`. This halts iff a nontrivial cycle
exists, because a nontrivial cycle has an element ≥ 5. The subroutines are increment, copy, compare, halve,
3x+1 by shift-and-add, decrement and zero-test, at 10–30 states each; that gives ~150–250 standard states. The
Antihydra table (`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`, from bbchallenge) and Riebel's 748-state table are
data to transcribe and check against their sources. Their δ-bounds are proved by `decide`.

### 4.2 A fixed ToPartrec program

Once E4/E5 exist, `tableOf c` gives, for every `c : ToPartrec.Code`,
`(c.eval [n]).Dom ↔ MutEquiv (B_c) (X_c n)`. Here `B_c`/`X_c` are the quivers of §4.1 for `T = tableOf c`, with
input `(tableOf c).input n`. Because `nS = 1250` and `nQ ≈ 390·size`, this is **much larger** than a hand-written
TM0. A Collatz searcher written as ToPartrec (about 1,000 nodes) gives `nQ ≈ 3.9·10⁵`,
`quads ≈ 1.4·10⁹` and `tangN ≈ 4.5·10³⁹`.

*Lesson for the user.* Instance sizes are dominated by `quads⁴` (Tang's frame is quadratic in the number of
normals, and the normals are quadratic in the number of relators). So hand-written small TMs give the most
striking demo; the Mathlib compiler chain costs a factor of about 10²⁰.

---

## 5. Milestones (question 5)

| id | file(s) (`lean/QuiverMutation/Exec/…`) | content | depends on | lines |
|---|---|---|---|---|
| **E0** | `PerProgram.lean` | §4.1: `halts_iff_mutEquiv` for any `UnivTable`; closed-form size lemmas (`quads_length`, `presRels_length`, `mT_eq`) proven equal to the definitions; `#eval` sizes for the toy machine and Antihydra (transcribed). Cheapest first deliverable. | existing files only | 300–500 |
| **E1** | `TPLib.lean` | §1.2(i): standalone `prec`/`rfind` semantics; arithmetic codes (add, sub, mul, tests, div2, bodd, sqrt, pair, unpair) with eval lemmas; the expression language `E`, `E.compile`, `stackOp`, correctness | Mathlib | 1,000–1,300 |
| **E2** | `PCMachine.lean` | §1.2(ii): continuation machine for `Nat.Partrec.Code`; `eval step (eval c n k) = c.eval n >>= K.eval k` (Config.lean style, loop lemmas for prec/rfind) | Mathlib | 500–700 |
| **E3** | `UnivCode.lean` | §1.2(iii): `ofNatCode` as an `E`-program, serialisation, the step body (pre-step + dispatch), simulation lemma, `fix` loop, `univCodeE`, `univCodeE_eval : univCodeE.eval [m] = pure <$> U m`; `#eval` of its size | E1, E2 | 700–1,000 |
| **E4** | `Supports.lean` | §2: computable `DecidableEq` for TM2/TM2to1/TM1 statement types; list supports `S₂L, S₁L, stmtsL, S₀L` (generic in `c`); membership equivalences; `Supports` transfer; owns `deriving instance Fintype for K'` | Mathlib | 500–800 |
| **E5** | `Table.lean` | §2: explicit numberings, computable `tableOf : ToPartrec.Code → UnivTable`, `tableOf_spec` (port of `Universal.lean`, generic in `c`) | E4 | 500–700 |
| **E6** | edits: `WordProblem/Universal.lean`, `WordProblem/Main.lean`, `Tang/Main.lean` | `univTable := tableOf univCodeE`; `univCode := univCodeE`; re-prove `univCode_eval`/`univTable_spec` (statements unchanged); delete `noncomputable` from `univMM`, `nbGens`, `nbRels`, `nbWord`, `tangN`, `tangB0`, `tangQuiver`; re-run all `#print axioms` | E3, E5 | 100–200 |
| **E7** | `Demo.lean` | §3–4: exact `nQ` of the universal table by `#eval`; the full size table of the universal instance; the per-program ToPartrec variant (`(c.eval [n]).Dom ↔ MutEquiv …`); Collatz searcher and (optionally) the ZF machine; optional memoised evaluator for toy-instance entries | E0, E5, E6 | 600–1,000 (+ table data) |

**Total: about 4.2–6.2k lines**, of which the universal program (E1–E3) is 2.2–3.0k.

**Critical path:** E1 → E3 → E6 → E7. E2 runs parallel to E1, and E4 → E5 runs parallel to E1–E3.
**Two-agent schedule:** slot A runs E1 → E3 → E6; slot B runs E0 → E2 → E4 → E5 → E7.
E0 depends on nothing new and can run immediately; it delivers the Antihydra numbers on day 1.

## 6. Risks and pitfalls

1. **The size of `univCodeE`** is estimated, not measured (2–6k nodes). It moves `tangN` between 10⁴⁰ and 10⁴³.
   E3 should `#eval csize univCodeE` early, and keep each arithmetic subroutine at O(1) occurrences (pre-step
   design).
2. **ToPartrec quirks.** `succ` returns `[v.headI.succ]` and drops the tail, and `cons f fs v = (f v).headI :: fs v`.
   Register-preserving combinators must be written with `cons`/`comp` around `id`. Mathlib's `prec` special-cases
   input 0, because `fix` always runs its body once.
3. **Finset dedup in `codeSupp`** is quadratic, with expensive `Λ'` comparisons (function fields). Use list
   versions without dedup for the size computations (correctness does not need dedup).
4. **`DecidableEq (TM1.Stmt …)`** compares functions on 6,250 points. It is correct but slow; only `encS` (the
   numbering) needs it, never the size computation.
5. **E6 edits committed files.** Its only changes are the definition of `univTable`/`univCode`, the removal of
   `noncomputable`, and deleting the `deriving instance` line. Every `#print axioms` must be re-run, with the same
   expected output.
6. **Matrix entries are infeasible** (§3.4) unless `Lodd`/`Kstar` are memoised (or replaced by provable upper
   bounds). That refactor is optional and out of scope for the end state.
7. Agents must not read conversation logs; Lean probes go in `lean/scratch-E*/`; there is no full `lake build`.
