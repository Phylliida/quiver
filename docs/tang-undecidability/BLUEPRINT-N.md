# BLUEPRINT-N: Novikov–Boone, many-one complete form, via Aanderaa–Cohen modular machines

Track N of the Tang-undecidability project. Written 2026-11-29. This is a design document. Each milestone
N1–N8 below goes to one Lean agent. The agent should not need any paper: every mathematical step is written
out here. The final milestone (N8) proves the Track N exports of `INTERFACE.md` exactly as stated there.

**INTERFACE.md changes: none needed.** One spelling refinement (allowed by INTERFACE.md): `nbGens`, `nbRels`
and `nbWord` become `noncomputable def`. The only noncomputable ingredient is the universal machine table,
which is extracted with classical choice from Mathlib's compiler (see §2.12). Every downstream construction is
a computable function of that table. Recommendation for Track Q: keep its constructions generic in
`(k, rels, w)`, as already planned. Then swapping in an explicit table later makes the whole pipeline
executable.

Proof references used below: Simpson, *A slick proof of the unsolvability of the word problem* (2005), which
presents Aanderaa–Cohen (`docs/papers/simpson-2005-slick-word-problem/paper.txt`), and Mathlib at the
project's pinned commit. All Mathlib names in this file were checked by `#check` or by compiling probe files
(§6). The probe files in `lean/scratch-N/` contain **compiled code that agents may copy**:
- `Probe4.lean`: the whole Mathlib compiler chain (N1);
- `Probe5.lean`: `trNat_eq_bits` (N1);
- `Probe6.lean`: `t_comm_iff`, `HNNData`, `Tower` (N5);
- `Probe7.lean`: the group `G`, `tt_eq`, `θ`, `θ_injective` (N4).

---

## 0. Conventions

- Namespace `WordProblem`. Files go in `lean/QuiverMutation/WordProblem/`, and the top file is `Main.lean`.
  The lakefile globs `QuiverMutation.*`, so new files are built automatically.
- Lean `v4.30.0-rc2`. Build a single file with
  `export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin:$PATH; lake env lean <file>`.
  An agent builds its own files, plus `lake build QuiverMutation.WordProblem.<File>` for the dependency
  closure. Never run a full `lake build`.
- No `sorry`, no `axiom`, no hypotheses in final statements. Each milestone ends with
  `#print axioms` on its main theorems, run in a scratch file. The output must be ⊆
  {`propext`, `Classical.choice`, `Quot.sound`}.
- `noncomputable def` is fine for types and for groups (`HNNExtension`, `Tower.ext`). Keep word and relator
  builders computable, as functions of the machine data.
- Agents must not read conversation logs or transcripts.

---

## 1. The route end to end

```
Nat.Partrec.Code c, input n
  │  m := Nat.pair (encode c) n;  U m := (ofNat Code m.unpair.1).eval m.unpair.2   (Partrec, from eval_part)
  ▼
univCode : ToPartrec.Code          (Classical.choose of ToPartrec.Code.exists_code; one fixed program)
  │  PartrecToTM2.tr  (TM2, 4 stacks, state type Λ' infinite, support codeSupp univCode halt)
  │  TM2to1.tr        (TM1, alphabet Γ₁ = Bool × (K' → Option Γ'), support trSupp)
  │  TM1to0.tr        (TM0, states Λ₀ = Option Stmt₁ × Option Γ', support trStmts)
  │  TM0.Machine.map  (alphabet Γ₁ ↪ ℕ with blank ↦ 0; support S₀ ↪ ℕ with start ↦ 0)
  ▼
univTable : UnivTable  — a TM0 over ℕ symbols / ℕ states with explicit bounds nS, nQ
  │  univTable_spec : (c.eval n).Dom ↔ univTable halts on univTable.input m             [N1]
  ▼
simMachine univTable : ModMachine  — a modular machine on ℤ² (digits base M = nS + 2nQ + 3)
  │  sim_halts_iff : TM0 halts on l ↔ (stD 0, tapeVal l) reaches (0,0)                   [N3]
  ▼
Aanderaa–Cohen group  Γ = HNN(G'_M, ⟨t⟩', ⟨t⟩', id),  G'_M = tower of one-letter HNN extensions of
  G = FreeGroup (ℤ×ℤ) ⋊ Multiplicative (ℤ×ℤ)  (≅ ⟨t,x,y | [x,y]⟩)
  │  ac_main : k·t(α,β) = t(α,β)·k in Γ ↔ (α,β) reaches (0,0)                          [N4–N6]
  ▼
finite presentation on Fin (n+4):  t=0, x=1, y=2, r_j=3+j, k=n+3
  │  isTrivial_commWord : IsTrivial rels [k, t(α,β)] ↔ (α,β) reaches (0,0)               [N7]
  ▼
nbWord c n := commWord n (stD 0) (tapeVal (input m))        nbWord_spec, nbWord_computable, novikovBoone  [N8]
```

---

## 2. The mathematics, with every gap filled

### 2.1 The universal function and the universal table (N1)

`U : ℕ →. ℕ`, `U m := (Denumerable.ofNat Nat.Partrec.Code m.unpair.1).eval m.unpair.2`.
- `Partrec U`: `Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp (Computable.fst.comp Computable.unpair)) (Computable.snd.comp Computable.unpair)`. This compiles (Probe4).
- `(U (Nat.pair (encode c) n)).Dom ↔ (c.eval n).Dom`: by `Nat.unpair_pair` and `Denumerable.ofNat_encode`.

One fixed program. `Nat.Partrec'.part_iff₁.2 U_partrec : Nat.Partrec' fun v => U v.head`. Then
`Turing.ToPartrec.Code.exists_code` gives `c` with `∀ v : List.Vector ℕ 1, c.eval v.1 = pure <$> U v.head`.
Set `univCode := Classical.choose _`. Then `univCode.eval [m] = pure <$> U m` (compiled).

The compiler chain, all from Mathlib. Every step below compiled in Probe4:
1. **TM2.** `PartrecToTM2.tr : Λ' → Stmt'`. Its start label is `trNormal univCode Cont'.halt`, but Mathlib's
   global `Inhabited Λ'` is `ret halt`. To avoid an instance diamond, use a **type synonym**
   `def UΛ : Type := PartrecToTM2.Λ'` with `instance : Inhabited UΛ := ⟨trNormal univCode Cont'.halt⟩`, and
   `M₂ : UΛ → TM2.Stmt (fun _ : K' => Γ') UΛ (Option Γ') := PartrecToTM2.tr`. The support lemma is
   `PartrecToTM2.tr_supports univCode Cont'.halt : TM2.Supports M₂ (codeSupp univCode Cont'.halt)`; the
   instance unifies. Also `TM2.init K'.main (trList [m]) = PartrecToTM2.init univCode [m]`: unfold, then
   `funext k; cases k <;> rfl`. Then `PartrecToTM2.tr_eval` and `Part.map_Dom` give
   `(TM2.eval M₂ K'.main (trList [m])).Dom ↔ (U m).Dom`.
2. **TM1.** `M₁ := TM2to1.tr M₂`. `TM2to1.tr_eval_dom M₂ K'.main (trList [m])` gives
   `(TM1.eval M₁ (TM2to1.trInit K'.main (trList [m]))).Dom ↔ (TM2.eval …).Dom`. The support is
   `S₁ := TM2to1.trSupp M₂ _` with `TM2to1.tr_supports`. **Fintype pitfall:** `K'` has no `Fintype`
   instance. Add `deriving instance Fintype for Turing.PartrecToTM2.K'` once, in `Universal.lean`; no other
   project file declares one (checked). Then `Γ₁ := TM2to1.Γ' K' (fun _ => Γ')` is a `Fintype` via
   `TM2to1.Γ'.fintype`. `DecidableEq Γ₁` is **not** found, because `Γ'` is a `def`, but it is not needed.
3. **TM0.** `M₀ := TM1to0.tr M₁`, `S₀ := TM1to0.trStmts M₁ S₁`, `TM1to0.tr_supports`. `TM1to0.tr_eval`
   gives `TM0.eval M₀ l = TM1.eval M₁ l`.
4. **Input tape.** `TM2to1.trInit K'.main (trList [m]) = (true, upd cons) :: (trNat m).reverse.map (fun a => (false, upd a))`,
   where `upd a := Function.update (fun _ => none) K'.main (some a)`. Proof: `simp only [TM2to1.trInit, trList, List.reverse_append, …, List.map_reverse]`
   and then a final `rfl`, because the dependent `Function.update` types differ syntactically (compiled).
   Also `trNat m = m.bits.map (fun b => cond b Γ'.bit1 Γ'.bit0)`, by induction with `Nat.binaryRec'`,
   `Nat.bits_append_bit`, `Num.ofNat'_bit` and `Num.ofNat'_eq` (compiled in Probe5).

**From infinite types to ℕ.** State types like `Λ₀` contain function-valued statements, so they have no
`DecidableEq`. Alphabets are product and option types. Use `TM0.Machine.map M₀ f₁ f₂ g₁ g₂` together with
`TM0.Machine.map_respects` and `TM0.map_init`:
- Alphabet: `eΓ := Fintype.equivFin Γ₁` and `σ := Equiv.swap (eΓ default : ℕ) 0` (a swap on ℕ).
  Set `encΓ x := σ (eΓ x)` and `decΓ n := if h : σ n < card then eΓ.symm ⟨σ n, h⟩ else default`.
  The required facts `encΓ default = 0`, `decΓ 0 = default`, `decΓ (encΓ x) = x` and
  `encΓ x < Fintype.card Γ₁` were all compiled, each by `simp`. Then `f₁ := ⟨encΓ, _⟩ : PointedMap Γ₁ ℕ` and
  `f₂ := ⟨decΓ, _⟩`.
- States: work classically (`open Classical`). Let `eS := S₀.equivFin`, `i₀ := eS ⟨default, M₀_supports.1⟩`,
  and `τ := Equiv.swap (i₀ : ℕ) 0`. Set `encS q := if h : q ∈ S₀ then τ (eS ⟨q, h⟩) else 0` and
  `decS n := if h : τ n < S₀.card then (eS.symm ⟨τ n, h⟩).1 else default`. The facts are: `encS default = 0`,
  `decS (encS q) = q` for `q ∈ S₀`, and `encS q < S₀.card` for **all** `q` (card is positive because
  `default ∈ S₀`).
- `δℕ := M₀.map f₁ f₂ encS decS : TM0.Machine ℕ ℕ`. `map_respects` with relation
  `a.q ∈ S₀ ∧ Cfg.map f₁ encS a = b`, `map_init` and `StateTransition.tr_eval_dom` give
  `(eval (TM0.step δℕ) (TM0.init (l.map encΓ))).Dom ↔ (eval (TM0.step M₀) (TM0.init l)).Dom`.
- Bounds, for all inputs: `δℕ q s = some (q', st) → q' < S₀.card ∧ ∀ s', st = .write s' → s' < card Γ₁`.
  The new state is `encS _` and a written symbol is `encΓ _`.

The interface between N1 and the rest is the following structure. It lives in `Defs.lean` (N2), so N3 does
not depend on N1:

```lean
structure UnivTable where
  nQ : ℕ
  nS : ℕ
  δ : Turing.TM0.Machine ℕ ℕ          -- ℕ → ℕ → Option (ℕ × Turing.TM0.Stmt ℕ); blank 0, start state 0
  d₀ : ℕ
  dBit0 : ℕ
  dBit1 : ℕ
  nQ_pos : 0 < nQ
  nS_pos : 0 < nS
  δ_bound : ∀ q s q' st, δ q s = some (q', st) → q' < nQ ∧ ∀ s', st = Turing.TM0.Stmt.write s' → s' < nS
  d₀_lt : d₀ < nS
  dBit0_lt : dBit0 < nS
  dBit1_lt : dBit1 < nS

def UnivTable.input (T : UnivTable) (m : ℕ) : List ℕ :=
  T.d₀ :: (m.bits.map fun b => cond b T.dBit1 T.dBit0).reverse

def UnivTable.Halts (T : UnivTable) (l : List ℕ) : Prop :=
  (StateTransition.eval (Turing.TM0.step T.δ) (Turing.TM0.init l)).Dom
```

`univTable := ⟨S₀.card, Fintype.card Γ₁, δℕ, encΓ (true, upd cons), encΓ (false, upd bit0), encΓ (false, upd bit1), …⟩`.
Then `(trInit K'.main (trList [m])).map encΓ = univTable.input m` follows from item 4 above, `List.map_map`
and `List.map_reverse`.

### 2.2 Modular machines on ℤ² (N2)

```lean
structure ModMachine where
  M : ℕ
  δ : ℕ → ℕ → Option (ℕ × Turing.Dir)    -- (a,b) ↦ (c, R/L): the quadruple (a,b,c,D); determinism is built in
  M_pos : 0 < M
  δ00 : δ 0 0 = none                      -- (0,0) is terminal

def ModMachine.step (mm : ModMachine) (p : ℤ × ℤ) : Option (ℤ × ℤ) :=
  match mm.δ (p.1 % mm.M).toNat (p.2 % mm.M).toNat with
  | none => none
  | some (c, .right) => some (p.1 / mm.M * (mm.M : ℤ) ^ 2 + c, p.2 / mm.M)
  | some (c, .left)  => some (p.1 / mm.M, p.2 / mm.M * (mm.M : ℤ) ^ 2 + c)

def ModMachine.Halting (mm : ModMachine) : Set (ℤ × ℤ) := {p | StateTransition.Reaches mm.step p (0, 0)}
```

This is exactly Simpson's Definition 3, carried out on ℤ². Write α = uM + a with 0 ≤ a < M, so
u = α ediv M (floor division, since M > 0), and similarly β = vM + b. A quadruple (a,b,c,R) sends (α,β) to
(uM² + c, v); a quadruple (a,b,c,L) sends it to (u, vM² + c). Simpson's quadruple set is the graph of `δ`
restricted to `a, b < M`:

```lean
def ModMachine.quads (mm : ModMachine) : List (ℕ × ℕ × ℕ × Turing.Dir) :=
  (List.range mm.M ×ˢ List.range mm.M).filterMap fun ab => (mm.δ ab.1 ab.2).map fun cd => (ab.1, ab.2, cd.1, cd.2)
```

Affine maps for a quadruple q = (a,b,c,D):
- `src q (u,v) = (M u + a, M v + b)`;
- `tgt q (u,v) = (M² u + c, v)` if D = R, and `(u, M² v + c)` if D = L.

Facts (N2):
- `step_src`: for q ∈ quads, `step (src q w) = some (tgt q w)`. Use `Int.add_mul_emod_self_left`,
  `Int.emod_eq_of_lt`, `Int.add_mul_ediv_left` and `Int.ediv_eq_zero_of_lt`.
- `step_decomp`: if `step p = some p'` then ∃ q ∈ quads, ∃ w, `p = src q w ∧ p' = tgt q w`. Take
  a = (p.1 % M).toNat and u = p.1 / M, and use `Int.mul_ediv_add_emod`, `Int.emod_nonneg` and
  `Int.emod_lt_of_pos`.
- **Determinism ⇒ local invariance of H_M**, `halting_src_iff`: for q ∈ quads,
  `src q w ∈ Halting ↔ tgt q w ∈ Halting`.
  - (⇐) Prepend the step.
  - (⇒) First, `src q w ≠ (0,0)`, because `step (0,0) = none` (by `δ00`) while `step (src q w)` is `some`.
    So the reachability is a `TransGen` (`reflTransGen_iff_eq_or_transGen`), and
    `StateTransition.reaches₁_fwd` with `step_src` gives `Reaches (tgt q w) (0,0)`.
  This is where Simpson's "at most one quadruple per (a,b)" and "(0,0) halts" are used.

### 2.3 Barrier B1: TM0 → modular machine. Full construction and invariant (N3)

Let `T : UnivTable`. Mathlib's TM0 step either **moves** or **writes**, never both. Simpson's quintuples do
both. We simulate:
- each *move* step by one modular step;
- each *write* step by two modular steps, going through a "back" state.

**Digit layout (base `M := nS + 2nQ + 3`):**

| digit | meaning |
|---|---|
| `0` | **virgin** cell (never left by the head); reads as blank |
| `s + 1` (`s < nS`) | cell holding symbol `s` (the blank symbol 0 gets digit **1**) |
| `stD q := nS + 1 + q` (`q < nQ`) | TM state `q` |
| `bkD q := nS + 1 + nQ + q` | "back" state: after a write, step left into state `q` |
| `glD := nS + 1 + 2nQ` | cleanup phase 1: walk left to the left end |
| `erD := nS + 2 + 2nQ` | cleanup phase 2: erase rightwards |

**Tape values.** `tapeVal L := L.foldr (fun s acc => s + 1 + M * acc) 0`, so the first list element is the
least significant digit. Write `hdD [] = 0` and `hdD (s :: _) = s + 1`. Then
`tapeVal L = tapeVal L.tail * M + hdD L`, `L.headI = hdD L - 1`, and `hdD L = 0 ↔ L = []`.

**Configurations.** A TM0 configuration `⟨q, ⟨h, mk L, mk R⟩⟩` (head symbol `h`, left part `L` read outward,
right part `R`) is represented in one of two forms. The scanned cell has a head digit `d ≤ nS` with
`h = d - 1` (truncated subtraction: `d = 0` means virgin, which reads as blank 0).
- normal: `(tapeVal L · M + stD q, tapeVal R · M + d)`: the state digit is at the bottom of α;
- mirrored: `(tapeVal L · M + d, tapeVal R · M + stD q)`: the state digit is at the bottom of β.

A right move leaves the machine in normal form; a left move leaves it in mirrored form. In both forms,
`α / M = tapeVal L`, `β / M = tapeVal R`, and `δ` sees the pair {state digit, head digit} in one of the two
orders. States and symbols are disjoint digit ranges, so the two orders never collide.

**The table** (computable in `T`; `d - 1 + 1 = max d 1` writes a virgin cell back as a blank):

```lean
def stateRule (q d : ℕ) : Option (ℕ × Turing.Dir) :=
  match T.δ q (d - 1) with
  | none                      => some ((d - 1 + 1) * M + glD, .left)    -- TM halted: enter cleanup
  | some (q', .move dir)      => some ((d - 1 + 1) * M + stD q', dir)   -- move: leave cell, enter q'
  | some (q', .write s')      => some ((s' + 1) * M + bkD q', .right)   -- write s', step right into back q'

def δ (a b : ℕ) : Option (ℕ × Turing.Dir) :=
  if T.nS < a ∧ a < T.nS + 1 + T.nQ ∧ b ≤ T.nS then stateRule (a - (T.nS + 1)) b          -- normal form
  else if a ≤ T.nS ∧ T.nS < b ∧ b < T.nS + 1 + T.nQ then stateRule (b - (T.nS + 1)) a     -- mirrored form
  else if T.nS + 1 + T.nQ ≤ a ∧ a < glD ∧ b ≤ T.nS then                                    -- back state
    some ((b - 1 + 1) * M + stD (a - (T.nS + 1 + T.nQ)), .left)
  else if a ≤ T.nS ∧ b = glD then (if a = 0 then some (erD, .right) else some (a * M + glD, .left))
  else if a = erD ∧ b ≤ T.nS then (if b = 0 then some (0, .right) else some (erD, .right))
  else none

def simMachine (T : UnivTable) : ModMachine := ⟨M, δ, by omega, by simp [δ, …]⟩   -- δ 0 0 = none
```

**Representation relation:**

```lean
def Rep (c : Turing.TM0.Cfg ℕ ℕ) (p : ℤ × ℤ) : Prop :=
  c.q < T.nQ ∧ ∃ (L R : List ℕ) (d : ℕ), (∀ s ∈ L, s < T.nS) ∧ (∀ s ∈ R, s < T.nS) ∧ d ≤ T.nS ∧
    c.Tape = ⟨d - 1, Turing.ListBlank.mk L, Turing.ListBlank.mk R⟩ ∧
    (p = (↑(tapeVal L * M + stD c.q), ↑(tapeVal R * M + d)) ∨
     p = (↑(tapeVal L * M + d), ↑(tapeVal R * M + stD c.q)))
```

**Core lemma `rep_core`.** If `Rep c p` (with L, R, d as above), then `step p` is `stateRule c.q d` applied to
u = tapeVal L and v = tapeVal R, in both forms. Proof: `digit_split`:
`((x*M + d : ℕ) : ℤ) % M = d` and `… / M = x` when `d < M`. Then the δ-evaluation lemmas
(`δ (stD q) d = stateRule q d`, `δ d (stD q) = stateRule q d` for `q < nQ` and `d ≤ nS`) follow by unfolding
and `omega`.

**Step simulation `rep_step`.** If `Rep c p` and `TM0.step T.δ c = some c'`, then ∃ p',
`Rep c' p' ∧ Reaches₁ step p p'`. Here `TM0.step δ ⟨q,T⟩ = (δ q T.head).map …`, with h = d - 1. Cases on
`T.δ q h`:
- `(q', move right)`. Tape: `⟨R.headI, mk (h :: L), mk R.tail⟩`, using `ListBlank.head_mk`, `tail_mk` and
  `cons_mk`. Modular, one step: α' = uM² + (h+1)M + stD q' = tapeVal (h :: L)·M + stD q', and
  β' = v = tapeVal R.tail·M + hdD R. This is normal form with L' = h :: L, R' = R.tail, d' = hdD R ≤ nS.
- `(q', move left)`. Tape: `⟨L.headI, mk L.tail, mk (h :: R)⟩`. Modular, one step: α' = u =
  tapeVal L.tail·M + hdD L, and β' = vM² + (h+1)M + stD q' = tapeVal (h :: R)·M + stD q'. This is
  mirrored form.
- `(q', write s')`. Tape: `⟨s', mk L, mk R⟩`. Modular, two steps.
  - Step 1 (R): α₁ = tapeVal (s' :: L)·M + bkD q' and β₁ = tapeVal R.tail·M + hdD R.
  - Step 2 (back rule, L): α₂ = tapeVal (s' :: L) = tapeVal L·M + (s'+1), and
    β₂ = tapeVal ((hdD R - 1) :: R.tail)·M + stD q'.
  The result is mirrored form with head digit s'+1 and right list `R.headI :: R.tail`, and
  `mk (R.headI :: R.tail) = mk R` by `ListBlank.cons_head_tail` (this covers `R = []`, since
  `mk [0] = mk []`).
- Bounds: `c'.q < nQ` and `s' < nS` come from `δ_bound`; `h < nS` from `d ≤ nS` and `nS_pos`.

### 2.4 Barrier B2: a unique final configuration (N3)

Simpson assumes the TM halts with an empty tape, so that every halting run ends at (0,0). Mathlib's machines
halt with arbitrary tapes. A modular machine only sees digits mod M, so it can erase the tape only if it can
**detect the end of the written region**. This is why the blank symbol gets digit 1 and digit 0 means
*virgin*.

**Why not blank ↦ 0?** If blank were digit 0, `ListBlank` (lists modulo trailing blanks) would match base-M
values exactly, so the representation could be a function. But then a 0 at the bottom of a part could be an
interior blank cell as well as the end of the tape. A machine that reads one digit per side could never
know when it has erased everything, and it could not reliably end at (0,0). We therefore give up the
function and use a **relation** `Rep`, which quantifies over a list representative L with
`ListBlank.mk L = T.left`. The quotient is then harmless: different representatives have different values,
and `Rep` allows any of them.

**Invariant.** Every digit pushed onto α or β by a simulation or cleanup step is ≥ 1 (written symbols are
`s+1`; a left virgin cell becomes `0-1+1 = 1`). The initial tape has all digits ≥ 1. Therefore the digit
lists of the left and right parts never contain 0. Equivalently, they are `tapeVal L` for an honest list `L`
of symbols. Consequence: *at the bottom of a part, digit 0 ⟺ that part is empty* (`hdD L = 0 ↔ L = []`).

**Cleanup.** When the TM halts (`T.δ q h = none`), `stateRule` moves left, writing `h` (virgin becomes 1) onto
the right part, and enters `glD`. The cleanup has two lemmas.

`cleanup_gl`: ∀ L R (bounded), `Reaches step (↑(tapeVal L), ↑(tapeVal R * M + glD)) (0,0)`. Induction on L:
- `L = s :: L'`: α = tapeVal L'·M + (s+1), so `δ (s+1) glD = some ((s+1)M + glD, L)`. This leads to
  `(tapeVal L', tapeVal (s :: R)·M + glD)`. Apply the IH.
- `L = []`: α = 0, so `δ 0 glD = some (erD, R)`. This leads to `(erD, tapeVal R)`.

`cleanup_er`: ∀ R, `Reaches step (erD, ↑(tapeVal R)) (0,0)`. Induction on R:
- `R = s :: R'`: `δ erD (s+1) = some (erD, R)`. This leads to `(0·M² + erD, tapeVal R') = (erD, tapeVal R')`.
- `R = []`: `δ erD 0 = some (0, R)`. This leads to `(0, 0)`.

`rep_halt`: `Rep c p → TM0.step T.δ c = none → Reaches step p (0,0)`. One step from `rep_core` with the
`none` branch gives `(tapeVal L, tapeVal (h :: R)·M + glD)`; then apply `cleanup_gl`.

No simulated configuration is (0,0): its bottom digits contain a state digit > nS ≥ 0. Only the last
cleanup quadruple `(erD, 0, 0, R)` produces (0,0), and `δ 0 0 = none`.

**Assembling with Mathlib's refinement API.** Halted TM configurations are not modular-terminal: cleanup
still runs. So relate halted TM configurations directly to (0,0):

```lean
def trRel (c : Turing.TM0.Cfg ℕ ℕ) (p : ℤ × ℤ) : Prop :=
  (Turing.TM0.step T.δ c ≠ none ∧ Rep c p) ∨ (Turing.TM0.step T.δ c = none ∧ p = (0, 0))
theorem respects : StateTransition.Respects (Turing.TM0.step T.δ) (simMachine T).step trRel
```

Proof:
- `step c = none`: `trRel` forces p = (0,0), and `step (0,0) = none`.
- `step c = some c'`: `rep_step` gives p'. If `step c' ≠ none`, use p'. Otherwise use (0,0): we have
  `Reaches₁ p p'` and `rep_halt` gives `Reaches p' (0,0)`.

Final theorem of N3:

```lean
theorem sim_halts_iff (T : UnivTable) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    ((↑(stD T 0), ↑(tapeVal T l)) : ℤ × ℤ) ∈ (simMachine T).Halting ↔ T.Halts l
```

Proof. `Rep (TM0.init l) (stD 0, tapeVal l)` holds in normal form with L = [], R = l.tail and d = hdD l,
because `Tape.mk₁ l = ⟨l.headI, mk [], mk l.tail⟩` and `tapeVal l = tapeVal l.tail·M + hdD l`. Case split:
- If `TM0.step (init l) = none`: both sides hold (`mem_eval` with refl; `rep_halt`).
- Otherwise `trRel (init l) p₀`.
  - (⇒) `Reaches p₀ (0,0)` and `step (0,0) = none` give `(0,0) ∈ eval step p₀` (`StateTransition.mem_eval`),
    and then `StateTransition.tr_eval_dom`.
  - (⇐) Take `b₁ ∈ eval (TM0.step T.δ) (init l)`. `StateTransition.tr_eval` gives `b₂` with
    `trRel b₁ b₂` and `b₂ ∈ eval step p₀`. Since `b₁` is halted, `b₂ = (0,0)`; then use `mem_eval`.

### 2.5 Barrier B3: ℤ² versus ℕ²

The subgroups T^{MN}_{ab} quantify over u, v ∈ ℤ. So the machine, `step` and `Halting` are defined on ℤ²
(§2.2), and the group uses t(α,β) for all α, β ∈ ℤ. Configurations in ℕ² stay in ℕ²:
`step_nonneg : 0 ≤ p.1 → 0 ≤ p.2 → step p = some p' → 0 ≤ p'.1 ∧ 0 ≤ p'.2`, since ediv of a nonnegative
number by M > 0 is nonnegative and c ≥ 0. This is proved in N2 for completeness, but the reduction never
uses it.
- The simulation (N3) only touches configurations of the form `((x : ℕ) : ℤ, (y : ℕ) : ℤ)` and computes
  with `digit_split`.
- The group argument (N6) works for arbitrary (α,β) ∈ ℤ² and needs only determinism (`halting_src_iff`).
- The final word uses α, β ∈ ℕ (casts), so it is a positive word in `x`, `y`.

So ℤ versus ℕ does not affect the reduction.

### 2.6 Barrier B4: the group G, freeness of T, and the presentation ⟨t,x,y | [x,y]⟩ (N4)

Model:

```lean
def shiftAut : Multiplicative (ℤ × ℤ) →* MulAut (FreeGroup (ℤ × ℤ)) where
  toFun v := FreeGroup.freeGroupCongr (Equiv.subRight (Multiplicative.toAdd v))   -- of w ↦ of (w - v)
  …                                                                              -- (compiled, Probe7)
abbrev G := FreeGroup (ℤ × ℤ) ⋊[shiftAut] Multiplicative (ℤ × ℤ)
def tt (α β : ℤ) : G := SemidirectProduct.inl (FreeGroup.of (α, β))     -- Simpson's t(α,β)
def X : G := SemidirectProduct.inr (Multiplicative.ofAdd (1, 0))
def Y : G := SemidirectProduct.inr (Multiplicative.ofAdd (0, 1))
def T0 : G := tt 0 0                                                     -- Simpson's t
theorem tt_eq (α β : ℤ) : tt α β = X ^ (-α) * Y ^ (-β) * T0 * Y ^ β * X ^ α    -- compiled
```

`tt_eq` is Simpson's definition t(α,β) = x^{-α} y^{-β} t x^α y^β. It holds because
inr(h⁻¹)·inl(n)·inr(h) = inl(shiftAut(h⁻¹) n) (`SemidirectProduct.inl_aut`) and shifting by −(α,β) sends
of(0,0) to of(α,β).

- **T is free on the t(α,β)**: T = `inl.range ≅ FreeGroup (ℤ×ℤ)`, by `SemidirectProduct.inl_injective`.
  Nothing more is needed.
- **G is presented by ⟨t,x,y | [x,y]⟩**, in the form actually used (N7):
  1. `Commute X Y`: inr of a commutative group.
  2. **Universal property** `liftG (t x y : Q) (hxy : Commute x y) : G →* Q`, with `liftG T0 = t`,
     `liftG X = x` and `liftG Y = y`. Construction:
     - `fH : Multiplicative (ℤ×ℤ) →* Q` with `fH v = x^(toAdd v).1 * y^(toAdd v).2` (a hom by `Commute.zpow_zpow`);
     - `fN := FreeGroup.lift (fun w => (fH (ofAdd w))⁻¹ * t * fH (ofAdd w))`;
     - compatibility `fN.comp (shiftAut v) = (MulAut.conj (fH v)).toMonoidHom.comp fN`, by `FreeGroup.ext_hom`:
       both sides send `of w` to `fH(w−v)⁻¹ t fH(w−v)`;
     - `liftG := SemidirectProduct.lift fN fH _`.
  3. **Uniqueness** `hom_ext_G : f₁ T0 = f₂ T0 → f₁ X = f₂ X → f₁ Y = f₂ Y → f₁ = f₂`. Use
     `SemidirectProduct.hom_ext`. On inr: `ofAdd (a,b) = (ofAdd (1,0))^a * (ofAdd (0,1))^b`. On inl:
     `FreeGroup.ext_hom` and `tt_eq`.

  An explicit `G ≃* PresentedGroup {⁅x,y⁆}` follows in ~40 lines but is not needed.

### 2.7 Barrier B5a: canonical isomorphisms G ≅ G^{MN}_{ab}, Lemma 5, goodness of T_M (N4)

**The canonical map** θ^{MN}_{ab}: t ↦ t(a,b), x ↦ x^M, y ↦ y^N. Its image is Simpson's G^{MN}_{ab}.

```lean
def θ (M N a b : ℤ) : G →* G :=
  SemidirectProduct.map (FreeGroup.map fun w => (M * w.1 + a, N * w.2 + b))
    ⟨⟨fun v => ofAdd (M * (toAdd v).1, N * (toAdd v).2), _⟩, _⟩ _         -- compiled, Probe7
theorem θ_tt : θ M N a b (tt u v) = tt (M*u + a) (N*v + b)                 -- compiled
theorem θ_T0 : θ M N a b T0 = tt a b
theorem θ_X : θ M N a b X = X ^ M
theorem θ_Y : θ M N a b Y = Y ^ N
theorem θ_injective (hM : M ≠ 0) (hN : N ≠ 0) : Function.Injective (θ M N a b)  -- compiled
```

Injectivity of θ is exactly "G ≅ G^{MN}_{ab}". The proof works componentwise: `FreeGroup.map_injective` of
an injective affine map, and injectivity of scaling.

**Lemma 5 (T^{MN}_{ab} = T ∩ G^{MN}_{ab})**, in the form used: since `(θ g).right = scale g.right` and
`(θ g).left = map e g.left`, and `x ∈ inl.range ↔ x.right = 1` (`range_inl_eq_ker_rightHom`), we get
`θ g ∈ T ↔ g.right = 1`. For such g, `θ g = inl (map e g.left)` lies in `inl (range (map e))`, which is
T^{MN}_{ab}.

**Subgroups generated by basis subsets: a retraction.** For S ⊆ ℤ², let `Cl S := closure (of '' S)` and
`ρ_S := FreeGroup.lift (fun w => if w ∈ S then of w else 1)` (classical).
1. `ρ_S f ∈ Cl S` for all f (`FreeGroup.induction_on`).
2. `f ∈ Cl S → ρ_S f = f` (closure induction; or `closure_le` into `MonoidHom.eqLocus ρ_S (id)`).
3. Hence `f ∈ Cl S ↔ ρ_S f = f`, and `of w ∈ Cl S ↔ w ∈ S` (if w ∉ S then `ρ_S (of w) = 1 ≠ of w`).
4. `ρ_S ∘ map e = map e ∘ ρ_{e⁻¹ S}` (`FreeGroup.ext_hom`). So for injective e:
   `map e f ∈ Cl S ↔ f ∈ Cl (e ⁻¹' S)`.

**T_M and its goodness criterion.** `TS S : Subgroup G := (Cl S).map SemidirectProduct.inl`. Then:
- `x ∈ TS S ↔ x.right = 1 ∧ x.left ∈ Cl S`;
- `tt α β ∈ TS S ↔ (α,β) ∈ S`;
- `θ M N a b g ∈ TS S ↔ g.right = 1 ∧ g.left ∈ Cl (e ⁻¹' S)`, where e is the affine map of θ.

Therefore:

```lean
theorem θ_mem_TS_iff_of_preimage (S) (h₁ : θ₁-data) (h₂ : θ₂-data) (hpre : e₁ ⁻¹' S = e₂ ⁻¹' S) (g : G) :
    θ M₁ N₁ a₁ b₁ g ∈ TS S ↔ θ M₂ N₂ a₂ b₂ g ∈ TS S
```

With S = H_M, `hpre` is exactly `halting_src_iff` (§2.2). This is Simpson's "T_M is good", derived from
Lemma 5 and freeness.

### 2.8 Barrier B5b: one-letter HNN extensions, good subgroups, towers (N5)

Mathlib's convention is `HNNExtension.t_mul_of : t * of a = of (φ a) * t`, i.e. t a t⁻¹ = φ(a). Simpson
writes p⁻¹ a p = φ(a), so his stable letter p is Mathlib's t⁻¹. Nothing else changes.
`HNNExtension.of_injective` gives G ⊆ G′.

**Good-subgroup lemma, one stable letter** (Simpson's Definition 2, proved here):

```lean
theorem of_mem_closure_iff_of_good {P : Type} [Group P] {H K : Subgroup P} (φ : H ≃* K) (B : Subgroup P)
    (hB : ∀ h : H, (h : P) ∈ B ↔ (φ h : P) ∈ B) (x : P) :
    (HNNExtension.of x : HNNExtension P H K φ) ∈
      Subgroup.closure (HNNExtension.of '' (B : Set P) ∪ {HNNExtension.t}) ↔ x ∈ B
```

Proof. (⇐) is `subset_closure`. For (⇒):
1. *Letter words.* Every element of the closure equals `lprod ls` for some `ls : List (P ⊕ ℤˣ)` whose
   `inl`-letters lie in B. Here `lprod` sends `inl g ↦ of g` and `inr u ↦ t ^ (u : ℤ)`. Use
   `Subgroup.closure_induction`: generators are `[inl b]` and `[inr 1]`; `1` is `[]`; mul is `++`; inverse
   is reverse with `inl g ↦ inl g⁻¹` and `inr u ↦ inr (-u)`, using `Units.val_neg`.
2. *B-normal form.* Convert `ls` to a pair `(h, l) : P × List (ℤˣ × P)`, folding from the right:
   `[] ↦ (1, [])`, `inl g :: r ↦ (g * h_r, l_r)`, `inr u :: r ↦ (1, (u, h_r) :: l_r)`. The result satisfies
   `bprod h l := of h * (l.map fun p => t ^ (p.1:ℤ) * of p.2).prod = lprod ls`, with h ∈ B and all p.2 ∈ B.
   This is `ReducedWord.prod`'s formula.
3. *Reduction.* Let `Rel p q := p.2 ∈ HNNExtension.toSubgroup H K p.1 → p.1 = q.1` (the chain condition of
   `ReducedWord`). If `¬ l.IsChain Rel`, then `l = l₁ ++ p :: q :: l₂` with p.2 ∈ toSubgroup p.1 and
   p.1 ≠ q.1. Prove this by induction on l with `List.isChain_cons_cons`. By `Int.units_eq_one_or`,
   q.1 = −p.1. Then `t^{p.1} of p.2 t^{q.1} = of (ψ p.2)`:
   - ψ = φ when p.1 = 1 (`equiv_eq_conj`);
   - ψ = φ.symm when p.1 = −1 (`equiv_symm_eq_conj`);
   - ψ p.2 ∈ B by hB (for −1, apply hB to φ.symm p.2).
   Absorb `of (ψ p.2 * q.2)` into the predecessor: into h if l₁ = [], otherwise into the last pair of l₁.
   This gives a B-normal form with the same product and length `l.length − 2`.
4. *Britton.* Do strong induction on `l.length`. If `l.IsChain Rel`, form
   `w : ReducedWord P H K := ⟨h, l, chain⟩` with `w.prod φ = bprod h l = of x ∈ of.range`.
   `HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range` (**full name**; dot notation does not find it)
   gives l = []. So `of h = of x`, and `x = h ∈ B` by `of_injective`. Otherwise apply step 3 and recurse.

**Theorem 8's Britton step**, compiled in Probe6:

```lean
theorem t_comm_iff (A : Subgroup P) (g : P) :
    (HNNExtension.t : HNNExtension P A A (MulEquiv.refl A)) * HNNExtension.of g = HNNExtension.of g * HNNExtension.t ↔ g ∈ A
```

- (⇐) is `t_mul_of`.
- (⇒) Suppose g ∉ A. The word `⟨g⁻¹, [(1, g), (-1, 1)], _⟩` is reduced: its only chain condition is
  `g ∈ A → 1 = −1`, which is vacuous. Its product is `g⁻¹ t g t⁻¹ = 1 ∈ of.range`. Britton forces the list
  to be empty, which is a contradiction.

**Towers.** G′_M has several stable letters, so build it as an iterated one-letter extension over a list of
data whose subgroups all come from the base G (compiled in Probe6):

```lean
structure HNNData (G : Type) [Group G] where
  H : Subgroup G
  K : Subgroup G
  φ : H ≃* K
structure Tower (G : Type) [Group G] where
  P : Type
  [grp : Group P]
  emb : G →* P
  inj : Function.Injective emb
  letters : List P
noncomputable def HNNData.transport (d : HNNData G) (f : G →* Q) (hf) : d.H.map f ≃* d.K.map f :=
  (d.H.equivMapOfInjective f hf).symm.trans (d.φ.trans (d.K.equivMapOfInjective f hf))
noncomputable def Tower.ext (E : Tower G) (d : HNNData G) : Tower G :=
  ⟨HNNExtension E.P (d.H.map E.emb) (d.K.map E.emb) (d.transport E.emb E.inj),
   HNNExtension.of.comp E.emb, (HNNExtension.of_injective _).comp E.inj,
   HNNExtension.t :: E.letters.map HNNExtension.of⟩
noncomputable def tower (G) : List (HNNData G) → Tower G
  | [] => ⟨G, MonoidHom.id G, Function.injective_id, []⟩
  | d :: ds => (tower G ds).ext d
```

Letter i corresponds to datum i: `letters (tower (d :: ds)) = t :: …`. Exports:
- `transport_apply : (d.transport f hf ⟨f h, _⟩ : Q) = f (d.φ h)`, via
  `Subgroup.coe_equivMapOfInjective_apply`;
- `tower_letters_length`;
- `tower_letter_rel`:
  `(tower G ds).letter i * emb h = emb ((ds[i]).φ h) * (tower G ds).letter i` for `h : (ds[i]).H`, where
  `letter i := letters.getD i 1`. Proof: at stage i this is `t_mul_of` plus `transport_apply`; it is
  pushed up by the homs `of`.
- `Tower.closure E A := closure (E.emb '' A ∪ {x | x ∈ E.letters})` and
  `closure_ext : (E.ext d).closure A = closure (of '' (E.closure A) ∪ {t})`. Prove both inclusions by
  `closure_le` and `MonoidHom.map_closure`.
- **`tower_good`**: if `∀ d ∈ ds, ∀ h : d.H, (h:G) ∈ A ↔ (d.φ h : G) ∈ A`, then
  `∀ g, (tower G ds).emb g ∈ (tower G ds).closure A ↔ g ∈ A`. Induction on ds. The step uses `closure_ext`
  and `of_mem_closure_iff_of_good` with B = `E.closure A`. Goodness of B at the new stage: an element of
  `d.H.map E.emb` is `E.emb h`, and `E.emb h ∈ B ↔ h ∈ A` (IH) `↔ φ h ∈ A ↔ E.emb (φ h) ∈ B` (IH). Its
  transport image is `E.emb (φ h)`. This is Simpson's "A′ ∩ G = A", for the whole iterated extension.
- **`towerLift`** (universal property, needed by N7). Given `f : G →* Q`, `ys : ℕ → Q` and
  `hys : ∀ i (hi : i < ds.length) (h : (ds[i]).H), ys i * f h = f ((ds[i]).φ h) * ys i`, define
  `(tower G ds).P →* Q` by recursion on ds: `HNNExtension.lift (towerLift ds' f (ys ∘ succ) _) (ys 0) _`.
  The `lift` obligation on `a = E.emb h` reduces to `hys 0`. Prove `towerLift_emb` and
  `towerLift_letter`. Keep `tower` structurally recursive (as above, not `foldl`) so that
  `tower G (d :: ds)` unfolds definitionally.

### 2.9 Barrier B6: Lemma 7 and Theorem 8 (N6)

Fix `mm : ModMachine` and write `M := (mm.M : ℤ)`. For a quadruple q = (a,b,c,D):
- `θsrc q := θ M M a b` (image G^{MM}_{ab});
- `θtgt q := θ (M^2) 1 c 0` if D = R (image G^{M²,1}_{c,0}), and `θ 1 (M^2) 0 c` if D = L (image G^{1,M²}_{0,c}).

Their affine maps are exactly `src q` and `tgt q` (§2.2), so `θsrc q (tt w) = tt (src q w)` and
`θtgt q (tt w) = tt (tgt q w)`.

```lean
noncomputable def acDatum (q) : HNNData G :=
  ⟨(θsrc q).range, (θtgt q).range, (MonoidHom.ofInjective (θsrc_inj q)).symm.trans (MonoidHom.ofInjective (θtgt_inj q))⟩
-- acDatum_φ : ((acDatum q).φ ⟨θsrc q g, _⟩ : G) = θtgt q g        (MonoidHom.ofInjective_apply)
noncomputable def acTower : Tower G := tower G (mm.quads.map acDatum)
noncomputable def tGen : Subgroup acTower.P := Subgroup.closure ({acTower.emb T0} ∪ {x | x ∈ acTower.letters})  -- ⟨t⟩′
abbrev AC := HNNExtension acTower.P tGen tGen (MulEquiv.refl _)                                  -- (G′_M)′
theorem ac_main (α β : ℤ) :
    (HNNExtension.t : AC mm) * HNNExtension.of (acTower.emb (tt α β)) =
      HNNExtension.of (acTower.emb (tt α β)) * HNNExtension.t ↔ (α, β) ∈ mm.Halting
```

Proof. By `t_comm_iff`, the left side is `acTower.emb (tt α β) ∈ tGen`.

- **Lemma 7, (⇐).** For p ∈ Halting, `acTower.emb (tt p.1 p.2) ∈ tGen`, by
  `Relation.ReflTransGen.head_induction_on`.
  - Base p = (0,0): this is `emb T0`.
  - Step p → p′: `step_decomp` gives q ∈ quads and w with p = src q w and p′ = tgt q w. Let j be the index
    of q (`List.mem_iff_getElem`); its datum is `acDatum q` (`List.getElem_map`).
  - `tower_letter_rel` and `acDatum_φ` give `L_j · emb(tt p) · L_j⁻¹ = emb(tt p′)`. So
    `emb (tt p) = L_j⁻¹ · emb (tt p′) · L_j ∈ tGen`, since `L_j ∈ tGen`. This is Simpson's computation
    r⁻¹ t(α,β) r = t(α₁,β₁).
- **(⇒).**
  - `tGen ≤ acTower.closure (TS mm.Halting)`, because `T0 ∈ TS Halting` ((0,0) ∈ Halting) and the letters
    are generators.
  - `tower_good` with A = `TS Halting`. Its hypothesis, for `d = acDatum q` and `h = θsrc q g`, is
    `θsrc q g ∈ TS ↔ θtgt q g ∈ TS`. That is `θ_mem_TS_iff_of_preimage` with
    `src q ⁻¹' Halting = tgt q ⁻¹' Halting` (`halting_src_iff`).
  - So `tt α β ∈ TS Halting`, and hence `(α,β) ∈ Halting` (`tt_mem_TS`).

  This replaces Simpson's chain T_M = T′_M ∩ G and T′_M = ⟨t⟩′. Note that the goodness of T itself is
  never needed; only the goodness of T_M is.

### 2.10 Barrier B7: the finite presentation and `IsTrivial` (N7)

Let n := `mm.quads.length`. The generators are `Fin (n+4)`: `gT = 0`, `gX = 1`, `gY = 2`,
`gR j = 3 + j` (j : Fin n), `gK = n + 3`. These live in `Defs.lean`.

Word builders, computable, in `Defs.lean`:
- `invWord w := (w.map fun p => (p.1, !p.2)).reverse`;
- `tWord n α β := rep α (gX,ff) ++ rep β (gY,ff) ++ [(gT,tt)] ++ rep β (gY,tt) ++ rep α (gX,tt)`, i.e.
  x^{-α} y^{-β} t y^β x^α;
- `conjW g w w' := (g,tt) :: w ++ (g,ff) :: invWord w'`, i.e. g W g⁻¹ W′⁻¹;
- `kComm g := [(gK,tt),(g,tt),(gK,ff),(g,ff)]`;
- `commWord n α β := (gK,tt) :: tWord n α β ++ (gK,ff) :: invWord (tWord n α β)`, i.e. [k, t(α,β)].

Relators (`presRels mm`):
1. `[(gX,tt),(gY,tt),(gX,ff),(gY,ff)]`, the relator [x,y];
2. for each j with `mm.quads[j] = (a,b,c,D)`, three relators:
   - D = R: `conjW (gR j) (tWord a b) (tWord c 0)`, `conjW (gR j) (rep M (gX,tt)) (rep (M^2) (gX,tt))`,
     `conjW (gR j) (rep M (gY,tt)) [(gY,tt)]`;
   - D = L: `conjW (gR j) (tWord a b) (tWord 0 c)`, `conjW (gR j) (rep M (gX,tt)) [(gX,tt)]`,
     `conjW (gR j) (rep M (gY,tt)) (rep (M^2) (gY,tt))`.

   These say r t(a,b) r⁻¹ = φ(t(a,b)), r x^M r⁻¹ = φ(x^M) and r y^M r⁻¹ = φ(y^M). The three elements
   t(a,b), x^M, y^M generate G^{MM}_{ab} = θsrc.range, since θsrc sends the generators T0, X, Y of G to them.
3. `kComm gT` and `kComm (gR j)` for each j. These say k commutes with the generators of ⟨t⟩′.

Total: 1 + 3n + 1 + n relators.

**Evaluation.** `evalW g w := (w.map fun p => cond p.2 (g p.1) (g p.1)⁻¹).prod`, and
`FreeGroup.lift g (FreeGroup.mk w) = evalW g w` is exactly `FreeGroup.lift_mk`. Lemmas:
`evalW_append`, `evalW_invWord`, `evalW_replicate`, `evalW_tWord` (gives `x^(-α) y^(-β) t y^β x^α`) and
`evalW_commWord`.

**Proof of `IsTrivial (presRels mm) w ↔ evalW gensAC w = 1`.** Here `gensAC` sends gT, gX, gY to
`of (emb T0)`, `of (emb X)`, `of (emb Y)`, sends gR j to `of (letter j)`, and gK to `t`. Let
`Pr := PresentedGroup (relSet rels)` with `relSet rels = {g | ∃ r ∈ rels, FreeGroup.mk r = g}`. This is
literally the set in `IsTrivial`. `PresentedGroup.mk_eq_one_iff` gives
`IsTrivial rels w ↔ PresentedGroup.mk _ (FreeGroup.mk w) = 1`.

- **ψ : Pr →* AC** is `PresentedGroup.toGroup` with `f = gensAC`. Each relator holds in AC:
  - [x,y] holds by `Commute X Y`;
  - the quadruple relators hold by `tower_letter_rel`, `acDatum_φ`, `θ_T0`/`θ_X`/`θ_Y` and
    `evalW_tWord` + `tt_eq`;
  - the k relators hold by `t_mul_of`, since `emb T0` and the letters lie in tGen.
- **χ : AC →* Pr.** Write `pg := PresentedGroup.of`. Every relator is 1 in Pr
  (`PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)`, then evaluate with
  `evalW` via `FreeGroup.ext_hom`).
  1. `fG := liftG (pg gT) (pg gX) (pg gY) _`; the `Commute` comes from relator [x,y].
  2. `χP := towerLift fG (fun j => pg (gR j)) hys`. To prove `hys`: for `h = θsrc g`, show
     `pg(gR j) · fG(θsrc g) · pg(gR j)⁻¹ = fG(θtgt g)` for all g. Both sides are homs G →* Pr, so by
     `hom_ext_G` it suffices to check T0, X and Y. These are precisely the three relators of item 2 (use
     `fG (tt a b) = evalW pg (tWord a b)` from `tt_eq`).
  3. `χ := HNNExtension.lift χP (pg gK) _`. The obligation is `∀ a ∈ tGen, Commute (pg gK) (χP a)`. The
     set `Subgroup.comap χP (Subgroup.centralizer {pg gK})` contains the generators of tGen by the k
     relators, hence contains tGen.
- **χ ∘ ψ = id**, by `PresentedGroup.ext` on generators, using `lift_t`, `lift_of`, `towerLift_emb`,
  `towerLift_letter` and `liftG` values. So ψ is injective. Moreover
  `ψ ∘ PresentedGroup.mk _ = FreeGroup.lift gensAC` (`FreeGroup.ext_hom` + `PresentedGroup.toGroup.of`).
  Hence `IsTrivial rels w ↔ ψ (mk w) = 1 ↔ evalW gensAC w = 1`.
- For `w = commWord n α β`: `evalW = t · T · t⁻¹ · T⁻¹` with `T = of (emb (tt α β))` (`evalW_tWord`,
  `tt_eq`). This is 1 iff `t T = T t`, iff `(α, β) ∈ Halting` by `ac_main`.

Final theorem of N7:

```lean
theorem isTrivial_commWord (mm : ModMachine) (α β : ℕ) :
    IsTrivial (presRels mm) (commWord mm.quads.length α β) ↔ ((α : ℤ), (β : ℤ)) ∈ mm.Halting
```

### 2.11 Barrier B8: computability and the corollary (N8)

```lean
noncomputable def univMM : ModMachine := simMachine univTable
noncomputable def nbGens : ℕ := univMM.quads.length + 4
noncomputable def nbRels : List (Word nbGens) := presRels univMM
noncomputable def nbWord (c : Nat.Partrec.Code) (n : ℕ) : Word nbGens :=
  commWord univMM.quads.length (stD univTable 0) (tapeVal univTable (univTable.input (Nat.pair (Encodable.encode c) n)))
```

- **`nbWord_spec`** is the chain:
  - `univTable_spec` (N1): `(c.eval n).Dom ↔ univTable.Halts (input m)`;
  - `sim_halts_iff` (N3), whose bound comes from `d₀_lt`, `dBit0_lt` and `dBit1_lt`;
  - `isTrivial_commWord` (N7).
- **`nbWord_computable : Computable₂ nbWord`.** It is `Primrec` in fact; prove generic lemmas for any
  `T : UnivTable` and n, α:
  - `Primrec Nat.bits`: `Primrec.nat_strong_rec` with
    `g _ L := some (if L.length = 0 then [] else decide (L.length % 2 = 1) :: L.getD (L.length / 2) [])`.
    The key identity `m.bits = m.bodd :: m.div2.bits` for m ≠ 0 comes from `Nat.bit_bodd_div2`,
    `Nat.bits_append_bit` and `Nat.div2_val` (all verified).
  - `Primrec T.input`: `Primrec.list_cons`, `list_reverse`, `list_map` and `Primrec.cond` with constants.
  - `Primrec (tapeVal T)`: `Primrec.list_foldr` with `h _ (s, acc) = s + 1 + M * acc`.
  - `Primrec (commWord n α)`: rewrite `List.replicate k a = (List.range k).map fun _ => a`, since
    `Primrec.list_replicate` does **not** exist. Then `list_range`, `list_map`, `list_append`,
    `list_reverse`.
  - Compose with `Primrec₂.natPair` and `Primrec.encode`, then `Primrec.to_comp`.
  - The constants (`stD univTable 0`, `univMM.quads.length`, the digits) may be noncomputable; that is
    irrelevant to `Primrec`.
- **`novikovBoone`.** Given `REPred A`, which unfolds to
  `Partrec fun a => Part.assert (A a) fun _ => Part.some ()`, set
  `f n := (Part.assert (A n) fun _ => Part.some ()).map fun _ => 0`. It is `Partrec` by `Partrec.map` with
  `Computable.const`. `Partrec.nat_iff` and `Nat.Partrec.Code.exists_code` give c with `c.eval = f`, so
  `(c.eval n).Dom ↔ A n` (`Part.map_Dom`, assert-dom). Take `k = nbGens`, `rels = nbRels` and
  `nbWord c`; computability is `nbWord_computable.comp (Computable.const c) Computable.id`.

### 2.12 Barrier B9: executability

**Noncomputable data** (all in N1): `univCode` (`Classical.choose` of `ToPartrec.Code.exists_code`), `S₁`
(`TM2to1.trSupp`, classical), `S₀` (`TM1to0.trStmts`), `eΓ` (`Fintype.equivFin`), `eS` (`Finset.equivFin`),
`encS`/`decS` (classical membership), `δℕ`, and hence `univTable`.

**Computable functions of a `UnivTable`:** everything in N3 (`simMachine`, `tapeVal`), N2 (`quads`,
words), N7 (`presRels`) and N8. Group types are noncomputable, but that only matters for proofs.

**Later replacement.** Provide `univTable' : UnivTable` as literal data (an explicit finite table) with a
proof of `univTable'_spec`, then redefine `univMM`. Only N1 and two lines of `Main.lean` change. Two routes:
- (a) write an explicit universal `ToPartrec.Code` (an interpreter of `Nat.Partrec.Code`) to replace
  `Classical.choose`, and re-do the TM1/TM0 stages over a first-order statement syntax with `DecidableEq`,
  so that the reachable state set can be computed;
- (b) hand-write a universal TM0 table and prove it simulates `U` directly.

Both routes are outside this plan and do not block it.

---

## 3. Milestones

Line estimates count Lean lines, comments included. Dependencies are listed per milestone.

### N1: `WordProblem/Universal.lean` (Mathlib compiler chain → `univTable`). Depends on Mathlib and `Defs.lean` (N2, for `UnivTable`).
Exports:

```lean
noncomputable def univTable : UnivTable
theorem univTable_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ univTable.Halts (univTable.input (Nat.pair (Encodable.encode c) n))
```

Internal steps (§2.1): `U`, `U_partrec`, `U_pair_dom`, `univCode`, `univCode_eval`, `UΛ` + instance, `M₂`,
`init_eq`, `tm2_dom`, `M₁`, `tm1_dom`, `S₁`, `M₀`, `S₀`, `tm0_dom`, `trInit_eq`, `trNat_eq_bits`,
`encΓ`/`decΓ`/`encS`/`decS` and their facts, `δℕ`, `map_dom` (via `map_respects`), bounds, and
`input_eq : (trInit K'.main (trList [m])).map encΓ = univTable.input m`. Probe4 and Probe5 already compile
about 60% of this.
**Estimate 500–800.**

### N2: `WordProblem/Defs.lean` + `WordProblem/ModMachine.lean`. Depends on Mathlib only. **Do first; Track Q imports `Defs.lean`.**
`Defs.lean`:
- `Word`, `IsTrivial` (verbatim from INTERFACE), `relSet`, `isTrivial_iff_mk`;
- `evalW` and its lemmas, `invWord`;
- generator layout `gT gX gY gR gK`, `tWord`, `conjW`, `kComm`, `commWord`, `evalW_tWord`, `evalW_commWord`;
- `UnivTable`, `UnivTable.input`, `UnivTable.Halts`.

`ModMachine.lean`: `ModMachine`, `step`, `Halting`, `quads`, `mem_quads`, `src`, `tgt`, `step_src`,
`step_decomp`, `halting_src_iff`, `zero_mem_halting`, `step_nonneg`.
**Estimate 350–500.**

### N3: `WordProblem/Simulate.lean` (TM0 → modular machine, cleanup). Depends on N2.
Exports: `M`, `stD`, `bkD`, `glD`, `erD`, `tapeVal`, `hdD`, `stateRule`, `δ`, `simMachine`, and

```lean
theorem sim_halts_iff (T : UnivTable) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    ((↑(stD T 0), ↑(tapeVal T l)) : ℤ × ℤ) ∈ (simMachine T).Halting ↔ T.Halts l
theorem input_lt (T : UnivTable) (m : ℕ) : ∀ s ∈ T.input m, s < T.nS
```

Lemma list:
- `digit_split`, `tapeVal_eq`, `headI_eq`, `hdD_le`;
- δ-evaluation lemmas: state normal and mirrored, back, gl zero and succ, er zero and succ, `δ 0 0`;
- `rep_core`, `rep_step`, `cleanup_gl`, `cleanup_er`, `rep_halt`, `respects`, `sim_halts_iff`.

Keep the six step cases short by proving `rep_core` once, for both forms.
**Estimate 800–1200.**

### N4: `WordProblem/BaseGroup.lean` (G, θ, Lemma 5, retraction, universal property). Depends on Mathlib only.
Exports:
- `shiftAut`, `G`, `tt`, `X`, `Y`, `T0`, `tt_eq`, `commute_XY`;
- `θ`, `θ_tt`, `θ_T0`, `θ_X`, `θ_Y`, `θ_injective`;
- `Cl`, `retr`, `mem_Cl_iff`, `of_mem_Cl_iff`, `map_mem_Cl_iff`;
- `TS`, `mem_TS_iff`, `tt_mem_TS`, `θ_mem_TS_iff`, `θ_mem_TS_iff_of_preimage`;
- `liftG`, `liftG_T0`, `liftG_X`, `liftG_Y`, `hom_ext_G`.

Probe7 compiles the first block (~90 lines).
**Estimate 600–900.**

### N5: `WordProblem/HNN.lean` + `WordProblem/Tower.lean` (Britton consequences, good subgroups, towers). Depends on Mathlib only.
`HNN.lean`: `t_comm_iff` (compiled) and `of_mem_closure_iff_of_good` (letter words, B-normal form,
pinch reduction, Britton induction).
`Tower.lean`: `HNNData`, `Tower`, `transport`, `transport_apply`, `Tower.ext`, `tower`,
`tower_letters_length`, `Tower.letter`, `tower_letter_rel`, `Tower.closure`, `closure_ext`, `tower_good`,
`towerLift`, `towerLift_emb`, `towerLift_letter`.
**Estimate 800–1200.**

### N6: `WordProblem/AanderaaCohen.lean` (Lemma 7, Theorem 8). Depends on N2, N4, N5.
Exports: `θsrc`, `θtgt`, `θsrc_tt`, `θtgt_tt`, `acDatum`, `acDatum_φ`, `acTower`, `tGen`, `AC`,
`halting_mem_tGen` (Lemma 7), `tGen_le` and

```lean
theorem ac_main (mm : ModMachine) (α β : ℤ) :
    (HNNExtension.t : AC mm) * HNNExtension.of ((acTower mm).emb (tt α β)) =
      HNNExtension.of ((acTower mm).emb (tt α β)) * HNNExtension.t ↔ (α, β) ∈ mm.Halting
```

**Estimate 400–650.**

### N7: `WordProblem/Presentation.lean`. Depends on N6 (and so on N2, N4, N5).
Exports: `quadRels`, `presRels`, `gensAC`, `relators_hold`, `ψ`, `χ`, `χ_comp_ψ`, `ψ_injective`,
`isTrivial_iff_evalW` and

```lean
theorem isTrivial_commWord (mm : ModMachine) (α β : ℕ) :
    IsTrivial (presRels mm) (commWord mm.quads.length α β) ↔ ((α : ℤ), (β : ℤ)) ∈ mm.Halting
```

**Estimate 700–1100.**

### N8: `WordProblem/Computability.lean` + `WordProblem/Main.lean`. Depends on N1, N3, N7.
`Computability.lean`, generic in T: `primrec_bits`, `primrec_input`, `primrec_tapeVal`, `primrec_commWord`.
This part can be written right after N2 and N3.
`Main.lean`: `univMM`, `nbGens`, `nbRels`, `nbWord`, `nbWord_spec`, `nbWord_computable` and
`novikovBoone`, exactly as in INTERFACE.md. Also run `#print axioms novikovBoone` in a scratch file.
**Estimate 350–600.**

---

## 4. Totals, critical path, schedule

| Milestone | Lines | Depends on |
|---|---|---|
| N1 Universal | 500–800 | N2 (`Defs` only) |
| N2 Defs + ModMachine | 350–500 | — |
| N3 Simulate | 800–1200 | N2 |
| N4 BaseGroup | 600–900 | — |
| N5 HNN + Tower | 800–1200 | — |
| N6 AanderaaCohen | 400–650 | N2, N4, N5 |
| N7 Presentation | 700–1100 | N6 |
| N8 Computability + Main | 350–600 | N1, N3, N7 |
| **Total** | **≈ 4.5k–7.0k** | |

**Critical path:** N5 → N6 → N7 → N8, about 2.3k–3.5k lines in sequence. N4 must finish before N6.

**Schedule with at most 2 agents running at once:**
- slot A: N5 → N6 → N7 → N8 (Main);
- slot B: N2 → N4 → N1 → N3 → N8 (Computability part, which can start once N2 and N3 are done).

N2 and N4 together are about as long as N5, so N6 is not delayed. N2 lands first, which unblocks Track Q
(`Word`, `IsTrivial`).

---

## 5. Pitfalls already found by probes

1. Use `StateTransition.eval`, `Reaches`, `Respects`, `tr_eval_dom`, `mem_eval` and `reaches₁_fwd`. These
   live in namespace `StateTransition`, not `Turing`.
2. Inhabited diamond on `PartrecToTM2.Λ'`: use the type synonym `UΛ` (§2.1), not `abbrev` and not a local
   instance.
3. Add `deriving instance Fintype for Turing.PartrecToTM2.K'`, in N1 only.
4. `trInit_eq` needs a closing `rfl` after `simp only`, because of the dependent types of `Function.update`.
5. Britton's lemma is `HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range`. `ReducedWord` itself is
   `HNNExtension.NormalWord.ReducedWord`.
6. `FreeGroup.lift` is an `Equiv`: use `FreeGroup.lift_apply_of` and `FreeGroup.lift_mk`. There is no
   `lift.of`.
7. `HNNData.transport`, `Tower.ext` and `tower` must be `noncomputable`.
8. `Int.ediv_add_emod` is deprecated; use `Int.mul_ediv_add_emod`. Also available:
   `Int.add_mul_emod_self_left`, `Int.add_mul_ediv_left`.
9. `Primrec.list_replicate` does not exist (see §2.11).
10. `PartrecToTM2.tr_supports` carries the instance `⟨trNormal c k⟩` internally. It unifies with the `UΛ`
    instance; compiled.
11. HNN convention: `t * of a = of (φ a) * t`. Relator words follow this (`r · h · r⁻¹ · φ(h)⁻¹`).

## 6. Verified Mathlib API (checked by `#check` or compiled, 2026-11-29)

**Computability:**
- `Nat.Partrec.Code.eval`, `eval_part`, `exists_code`, `Denumerable Nat.Partrec.Code`, `Computable.ofNat`;
- `Nat.Partrec'.part_iff₁`, `Turing.ToPartrec.Code.exists_code`;
- `Turing.PartrecToTM2.{tr, init, tr_eval, tr_supports, trList, trNat, codeSupp, trNormal, Cont'.halt, K', Γ'}`;
- `Turing.TM2to1.{tr, trInit, tr_eval_dom, tr_supports, trSupp, Γ'.fintype}`;
- `Turing.TM1to0.{tr, tr_eval, tr_supports, trStmts}`;
- `Turing.TM0.{Machine, Machine.map, Machine.map_respects, map_init, step, init, Supports, Stmt.write, Stmt.move}`;
- `Turing.Tape` (`⟨head, left, right⟩`), `Tape.move`, `Tape.write`, `Tape.mk₁`;
- `Turing.ListBlank.{mk, head_mk, tail_mk, cons_mk, cons_head_tail}`, `Turing.PointedMap`;
- `StateTransition.{eval, Reaches, Reaches₁, Respects, tr_eval_dom, tr_eval, mem_eval, reaches_total, reaches₁_fwd}`;
- `REPred` (= `Partrec fun a => Part.assert (p a) fun _ => Part.some ()`), `Computable₂`, `Partrec.comp`,
  `Partrec.map`, `Partrec.nat_iff`, `Part.map_Dom`, `Part.dom_iff_mem`;
- `Primrec.{nat_strong_rec, list_append, list_reverse, list_map, list_length, list_getD, list_foldr, list_foldl, list_range, list_cons, list_head?, list_headI, list_tail, option_getD, cond, ite, nat_add, nat_mul, nat_sub, nat_div, nat_mod, nat_bodd, nat_div2, nat_iterate, const, unpair, encode, to_comp, ofNat}`,
  `Primrec₂.natPair`;
- `Nat.bits`, `Nat.bits_append_bit`, `Nat.binaryRec'`, `Nat.bit_bodd_div2`, `Nat.div2_val`,
  `Nat.div2_bits_eq_tail`, `Num.ofNat'_bit`, `Num.ofNat'_eq`, `Nat.unpair_pair`, `Denumerable.ofNat_encode`.

**Groups:**
- `FreeGroup.{mk, of, lift, lift_mk, lift_apply_of, map, map_injective, map.comp, ext_hom, freeGroupCongr, freeGroupCongr_trans, Red.sublist, of_injective, induction_on}`;
- `PresentedGroup.{mk, of, toGroup, toGroup.of, toGroup.unique, ext, mk_eq_one_iff}`, `QuotientGroup.eq_one_iff`;
- `SemidirectProduct.{inl, inr, lift, lift_inl, lift_inr, map, map_left, map_right, hom_ext, inl_aut, rightHom, range_inl_eq_ker_rightHom, inl_injective, ext, mul_def}`;
- `MonoidHom.{ofInjective, ofInjective_apply, map_closure, eqLocus}`;
- `Subgroup.{closure_induction, closure_le, closure_mono, subset_closure, equivMapOfInjective, coe_equivMapOfInjective_apply, normalClosure, centralizer, zpowers}`;
- `HNNExtension.{of, t, t_mul_of, of_mul_t, equiv_eq_conj, equiv_symm_eq_conj, lift, lift_t, lift_of, hom_ext, of_injective, toSubgroup, NormalWord.ReducedWord(.mk, .prod), ReducedWord.toList_eq_nil_of_mem_of_range}`;
- `Int.units_eq_one_or`, `List.isChain_cons_cons`, `List.mem_iff_getElem`, `Fintype.equivFin`,
  `Finset.equivFin`, `Equiv.swap_apply_left`, `Relation.ReflTransGen.head_induction_on`.

**Sanity check, not a proof.** `scratchpad/modsim.py` (session-local) ran the §2.3 table on 3000 random TM0s
(nQ ≤ 4, nS ≤ 3) with random inputs. TM0 halting matched modular reachability in every case, and every
halting run ended exactly at (0,0).
