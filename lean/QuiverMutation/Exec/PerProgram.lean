import QuiverMutation.WordProblem.Simulate
import QuiverMutation.WordProblem.Presentation
import QuiverMutation.Tang.InstanceIff

/-!
# Per-program instances of Tang's reduction (milestone E0)

`docs/executable/BLUEPRINT-E.md`, §3.1, §3.4, §4.1 and the E0 row of §5.

1. `halts_iff_mutEquiv`: for **any** TM0 table `T : WordProblem.UnivTable` and any input tape `l`,
   `T` halts on `l` iff two explicit quivers are mutation equivalent. It chains the committed lemmas
   `WordProblem.sim_halts_iff` (N3), `WordProblem.isTrivial_commWord` (N7) and
   `Tang.isTrivial_iff_mutEquiv` (Q11), exactly as in §4.1. Both quivers (`srcQuiver T`,
   `tgtQuiver T l`) are computable `def`s.
2. Closed forms for the sizes, proven equal to the definitions for every `T`: `quads_length`,
   `presRels_length`, `mT_eq`, `NT_eq`, collected in `sizes_spec : sizesDef T = sizesOf T.nQ T.nS`.
   `sizesOf` is a polynomial in `nQ`, `nS`, so `#eval` of it is instant for any machine (evaluating the
   definitions themselves builds all relators and normals).
3. Hand-written tables: `mkTable` turns a finite list of TM0 instructions into a `UnivTable`, with the
   side condition `tableOK … = true` (and the other bounds) proved by `decide`; `stdToTM0` converts a
   standard (write-and-move) TM into a TM0 with `3 Q` states. Two transcribed machines: the toy machine
   of `lean/scratch-E/Size3.lean` (`toyT`) and **Antihydra** (`antihydra`, bbchallenge
   `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`), with `antihydra_halts_iff`.

## Size tables (`toy_sizes`, `antihydra_sizes`; proved, and printed by `#eval` below)

| machine | nQ | nS | M | quads | nbGens | relators | mT | N (`Tang.NT`) |
|---|---|---|---|---|---|---|---|---|
| toy | 3 | 2 | 11 | 33 | 37 | 134 | 10,530 | 1,774,957,952 |
| Antihydra | 18 | 2 | 41 | 168 | 172 | 674 | 234,900 | 882,867,421,892 |

The toy row is the one of BLUEPRINT-E §3.1; the Antihydra row matches §4.1 (`N ≈ 8.8·10¹¹`).

## Remarks on the blueprint

* §4.1 says a standard TM with `Q` states becomes a TM0 with `nQ ≤ 3 Q`. This needs the intermediate
  states to be shared by `(direction, next state)` (as `stdToTM0` does); one intermediate state per
  table entry gives `Q (1 + nSym)` states, which is `3 Q` only for two symbols.
* §3.4 (feasibility of single entries): `Tang.wmat` is a `List.prod` of `Matrix (Fin 2) (Fin 2) ℤ`,
  i.e. of *functions*, so evaluating one entry of `wmat w` takes time `≈ 2^|w|` (measured: 16 letters
  take 0.7 s with `#eval`, doubling per letter). The longest toy normal has 269 letters
  (`= 2 (M² + M + 2) + 1`, not `2 M²`). A fast exporter therefore also needs a data-level `wmat`
  (a fold over `ℤ × ℤ × ℤ × ℤ`) proven equal to `wmat`, besides memoising `vT`, `Lodd` and `Kstar`.
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-! ## 1. The reduction for an arbitrary table -/

/-- **Per-program reduction** (BLUEPRINT-E §4.1): table `T` halts on the tape `l` iff the instance
quivers of the presentation of `simMachine T` are mutation equivalent. -/
theorem halts_iff_mutEquiv (T : UnivTable) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (quiverOf (presRels (simMachine T)) (XT _))
      (quiverOf (presRels (simMachine T))
        (YT _ (commWord (simMachine T).quads.length (stD T 0) (tapeVal T l)))) :=
  (sim_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquiv _ _))

/-- The source quiver of the instance of `T` (computable). -/
def srcQuiver (T : UnivTable) : Mat (NT (presRels (simMachine T))) :=
  quiverOf (presRels (simMachine T)) (XT _)

/-- The target quiver of the instance of `T` on the tape `l` (computable). -/
def tgtQuiver (T : UnivTable) (l : List ℕ) : Mat (NT (presRels (simMachine T))) :=
  quiverOf (presRels (simMachine T))
    (YT _ (commWord (simMachine T).quads.length (stD T 0) (tapeVal T l)))

theorem halts_iff_mutEquiv' (T : UnivTable) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiver T) (tgtQuiver T l) :=
  halts_iff_mutEquiv T l hl

theorem srcQuiver_skew (T : UnivTable) : IsSkew (srcQuiver T) := quiverOf_skew _ _

theorem tgtQuiver_skew (T : UnivTable) (l : List ℕ) : IsSkew (tgtQuiver T l) := quiverOf_skew _ _

/-! ## 2. Closed forms for the sizes -/

/-! ### The number of quadruples -/

section Quads

variable (T : UnivTable)

/-- The digit pairs on which the table `δ T` of `simMachine T` is defined (the five cases of
`WordProblem.δ`, with the digit names unfolded). -/
def Defd (a b : ℕ) : Prop :=
  (T.nS < a ∧ a < T.nS + 1 + T.nQ ∧ b ≤ T.nS) ∨
  (a ≤ T.nS ∧ T.nS < b ∧ b < T.nS + 1 + T.nQ) ∨
  (T.nS + 1 + T.nQ ≤ a ∧ a < T.nS + 1 + 2 * T.nQ ∧ b ≤ T.nS) ∨
  (a ≤ T.nS ∧ b = T.nS + 1 + 2 * T.nQ) ∨
  (a = T.nS + 2 + 2 * T.nQ ∧ b ≤ T.nS)

instance (a b : ℕ) : Decidable (Defd T a b) := by unfold Defd; infer_instance

theorem stateRule_isSome (q d : ℕ) : (stateRule T q d).isSome = true := by
  unfold stateRule
  split <;> rfl

/-- `δ T a b` is defined exactly on `Defd`: `stateRule` never fails. -/
theorem isSome_δ (a b : ℕ) : (δ T a b).isSome = decide (Defd T a b) := by
  have hs := stateRule_isSome T
  unfold δ Defd
  simp only [glD, erD]
  split_ifs <;> simp_all

/-- Counting in a block where the predicate always holds. -/
theorem countP_range'_all {s m : ℕ} {p : ℕ → Bool} (h : ∀ x, s ≤ x → x < s + m → p x = true) :
    (List.range' s m).countP p = m := by
  rw [List.countP_eq_length.2 fun x hx => h x (List.mem_range'_1.1 hx).1 (List.mem_range'_1.1 hx).2,
    List.length_range']

/-- Counting in a block where the predicate never holds. -/
theorem countP_range'_none {s m : ℕ} {p : ℕ → Bool} (h : ∀ x, s ≤ x → x < s + m → p x = false) :
    (List.range' s m).countP p = 0 :=
  List.countP_eq_zero.2 fun x hx => by
    rw [h x (List.mem_range'_1.1 hx).1 (List.mem_range'_1.1 hx).2]; decide

/-- Summing a function that is constant on a block. -/
theorem sum_range'_const {s m c : ℕ} {g : ℕ → ℕ} (h : ∀ x, s ≤ x → x < s + m → g x = c) :
    ((List.range' s m).map g).sum = m * c := by
  rw [List.map_congr_left fun x hx => h x (List.mem_range'_1.1 hx).1 (List.mem_range'_1.1 hx).2,
    List.map_const', List.sum_replicate, List.length_range', smul_eq_mul]

/-- The digits `0 … M-1` in five blocks: symbols, states, back states, `glD`, `erD`. -/
theorem range_M_split : List.range (M T) =
    List.range' 0 (T.nS + 1) ++ List.range' (T.nS + 1) T.nQ ++
      List.range' (T.nS + 1 + T.nQ) T.nQ ++ List.range' (T.nS + 1 + 2 * T.nQ) 1 ++
        List.range' (T.nS + 2 + 2 * T.nQ) 1 := by
  have h1 := List.range'_append (s := 0) (m := T.nS + 1) (n := T.nQ) (step := 1)
  have h2 := List.range'_append (s := 0) (m := T.nS + 1 + T.nQ) (n := T.nQ) (step := 1)
  have h3 := List.range'_append (s := 0) (m := T.nS + 1 + T.nQ + T.nQ) (n := 1) (step := 1)
  have h4 := List.range'_append (s := 0) (m := T.nS + 1 + T.nQ + T.nQ + 1) (n := 1) (step := 1)
  simp only [Nat.zero_add, Nat.one_mul] at h1 h2 h3 h4
  rw [h1, h2, show T.nS + 1 + 2 * T.nQ = T.nS + 1 + T.nQ + T.nQ by ring, h3,
    show T.nS + 2 + 2 * T.nQ = T.nS + 1 + T.nQ + T.nQ + 1 by ring, h4, List.range_eq_range']
  congr 1
  simp only [M]; ring

/-- The number of `b < M` with `δ T a b` defined. -/
theorem rowCount (a : ℕ) : (List.range (M T)).countP (fun b => (δ T a b).isSome) =
    if a ≤ T.nS then T.nQ + 1
    else if a < T.nS + 1 + 2 * T.nQ then T.nS + 1
    else if a = T.nS + 2 + 2 * T.nQ then T.nS + 1 else 0 := by
  simp only [range_M_split, List.countP_append, isSome_δ]
  split_ifs with h1 h2 h3
  · rw [countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_all (by intro x _ _; simp only [Defd, decide_eq_true_eq]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_all (by intro x _ _; simp only [Defd, decide_eq_true_eq]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega)]
    omega
  · rw [countP_range'_all (by intro x _ _; simp only [Defd, decide_eq_true_eq]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega)]
  · rw [countP_range'_all (by intro x _ _; simp only [Defd, decide_eq_true_eq]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega)]
  · rw [countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega),
      countP_range'_none (by intro x _ _; simp only [Defd, decide_eq_false_iff_not]; omega)]

/-- **Number of quadruples** of `simMachine T`: `nQ (nS+1)` normal, mirrored and back rules each,
and `nS + 1` rules each for the two cleanup phases. -/
theorem quads_length : (simMachine T).quads.length = (3 * T.nQ + 2) * (T.nS + 1) := by
  have hrow := rowCount T
  simp only [ModMachine.quads, List.length_filterMap_eq_countP, Option.isSome_map, SProd.sprod,
    List.product, List.countP_flatMap, Function.comp_def, List.countP_map]
  show ((List.range (M T)).map fun a => (List.range (M T)).countP fun b => (δ T a b).isSome).sum = _
  simp only [hrow]
  rw [range_M_split]
  simp only [List.map_append, List.sum_append]
  rw [sum_range'_const (c := T.nQ + 1) (by intro x _ _; rw [if_pos (by omega)]),
    sum_range'_const (c := T.nS + 1) (by intro x _ _; rw [if_neg (by omega), if_pos (by omega)]),
    sum_range'_const (c := T.nS + 1) (by intro x _ _; rw [if_neg (by omega), if_pos (by omega)]),
    sum_range'_const (c := 0)
      (by intro x _ _; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]),
    sum_range'_const (c := T.nS + 1)
      (by intro x _ _; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  ring

end Quads

/-! ### Relators and normals -/

/-- **Number of relators**: `[x,y]`, three per quadruple, `[k,t]` and one `[k, r_j]` per quadruple. -/
theorem presRels_length (mm : ModMachine) : (presRels mm).length = 4 * mm.quads.length + 2 := by
  simp only [presRels, List.length_cons, List.length_append, List.length_flatMap, quadRels,
    List.length_map, List.length_finRange, List.length_nil, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

/-- **Number of reflection normals** for any presentation on `k` generators:
`gList = [] :: generators ++ relators ++ generator·relator`, with `3 + 2k` generators of `F`. -/
theorem mT_eq {k : ℕ} (rels : List (WordProblem.Word k)) :
    mT rels = (4 + 2 * k) * (1 + rels.length) := by
  simp only [mT, gList, TW, allGens, List.length_cons, List.length_append, List.length_map,
    List.length_flatMap, List.length_finRange, List.length_nil, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

/-- The size of the final quiver as a polynomial in the number `m` of normals (the literal
expression of `Tang.NT`, `≈ 16 m²`). -/
def ntOf (m : ℕ) : ℕ :=
  ((m * 2 * 2 + (m * 2 + 2 * 2) * (m * 2 + 2 * 2) * 4) + (m * 2 + 2 * 2)) + (m * 2 + 2 * 2) * (2 * 3)

theorem NT_eq {k : ℕ} (rels : List (WordProblem.Word k)) : NT rels = ntOf (mT rels) := rfl

/-! ### The size table of a table `T` -/

/-- All sizes of the instance of a table with `nQ` states and `nS` symbols. -/
structure Sizes where
  nQ : ℕ
  nS : ℕ
  /-- modulus of `simMachine` -/
  M : ℕ
  /-- quadruples of `simMachine` -/
  quads : ℕ
  /-- generators of the presentation -/
  nbGens : ℕ
  /-- relators of the presentation -/
  nRels : ℕ
  /-- reflection normals -/
  mT : ℕ
  /-- size of the final quiver -/
  N : ℕ
deriving Repr, DecidableEq

/-- The closed forms (instant to evaluate). -/
def sizesOf (nQ nS : ℕ) : Sizes :=
  let quads := (3 * nQ + 2) * (nS + 1)
  let k := quads + 4
  let R := 4 * quads + 2
  let m := (4 + 2 * k) * (1 + R)
  ⟨nQ, nS, nS + 2 * nQ + 3, quads, k, R, m, ntOf m⟩

/-- The sizes as defined (evaluating this directly builds all relators and normals). -/
def sizesDef (T : UnivTable) : Sizes :=
  ⟨T.nQ, T.nS, (simMachine T).M, (simMachine T).quads.length, (simMachine T).quads.length + 4,
    (presRels (simMachine T)).length, mT (presRels (simMachine T)), NT (presRels (simMachine T))⟩

/-- **The closed forms are the sizes.** -/
theorem sizes_spec (T : UnivTable) : sizesDef T = sizesOf T.nQ T.nS := by
  simp only [sizesDef, sizesOf, NT_eq, mT_eq, presRels_length, quads_length]
  rfl

/-! ## 3. Hand-written tables -/

/-! ### Finite tables with decidable side conditions -/

/-- One TM0 instruction (move *or* write), checked against the bounds `nQ`, `nS`. -/
def entryOK (nQ nS : ℕ) : Option (ℕ × Turing.TM0.Stmt ℕ) → Bool
  | none => true
  | some (q', .move _) => decide (q' < nQ)
  | some (q', .write s') => decide (q' < nQ) && decide (s' < nS)

/-- A finite TM0 table: entry `tbl[nS * q + s]` at state `q < nQ` and symbol `s < nS`, and `none`
everywhere else (also for missing list entries). -/
def finδ (nQ nS : ℕ) (tbl : List (Option (ℕ × Turing.TM0.Stmt ℕ))) : Turing.TM0.Machine ℕ ℕ :=
  fun q s => if q < nQ ∧ s < nS then tbl.getD (nS * q + s) none else none

/-- The decidable side condition: every entry of the list respects the bounds. -/
def tableOK (nQ nS : ℕ) (tbl : List (Option (ℕ × Turing.TM0.Stmt ℕ))) : Bool :=
  tbl.all (entryOK nQ nS)

theorem finδ_bound {nQ nS : ℕ} {tbl : List (Option (ℕ × Turing.TM0.Stmt ℕ))}
    (h : tableOK nQ nS tbl = true) (q s q' : ℕ) (st : Turing.TM0.Stmt ℕ)
    (hq : finδ nQ nS tbl q s = some (q', st)) :
    q' < nQ ∧ ∀ s', st = Turing.TM0.Stmt.write s' → s' < nS := by
  simp only [finδ] at hq
  split_ifs at hq
  rw [List.getD_eq_getElem?_getD] at hq
  have hmem : some (q', st) ∈ tbl := by
    cases hx : tbl[nS * q + s]? with
    | none => rw [hx] at hq; cases hq
    | some x =>
      rw [hx, Option.getD_some] at hq
      subst hq
      exact List.mem_of_getElem? hx
  have he := List.all_eq_true.1 h _ hmem
  cases st with
  | move d =>
    simp only [entryOK, decide_eq_true_eq] at he
    exact ⟨he, fun s' h => by cases h⟩
  | write w =>
    simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at he
    exact ⟨he.1, fun s' h => by cases h; exact he.2⟩

/-- A `UnivTable` from a finite table; all side conditions are decidable (`by decide`). -/
def mkTable (nQ nS : ℕ) (tbl : List (Option (ℕ × Turing.TM0.Stmt ℕ))) (d₀ dBit0 dBit1 : ℕ)
    (hQ : 0 < nQ) (hS : 0 < nS) (hok : tableOK nQ nS tbl = true)
    (h₀ : d₀ < nS) (h0 : dBit0 < nS) (h1 : dBit1 < nS) : UnivTable where
  nQ := nQ
  nS := nS
  δ := finδ nQ nS tbl
  d₀ := d₀
  dBit0 := dBit0
  dBit1 := dBit1
  nQ_pos := hQ
  nS_pos := hS
  δ_bound := finδ_bound hok
  d₀_lt := h₀
  dBit0_lt := h0
  dBit1_lt := h1

/-! ### The toy machine of `lean/scratch-E/Size3.lean` -/

/-- The toy transition function of `scratch-E/Size3.lean`, verbatim. -/
def toyδ : Turing.TM0.Machine ℕ ℕ := fun q s =>
  if q = 0 then some (1, .write 1)
  else if q = 1 ∧ s = 1 then some (2, .move .right) else none

/-- The same function as a finite table (`nQ = 3`, `nS = 2`, entry `2 q + s`). -/
def toyTbl : List (Option (ℕ × Turing.TM0.Stmt ℕ)) :=
  [some (1, .write 1), some (1, .write 1),   -- state 0
   none, some (2, .move .right),             -- state 1
   none, none]                               -- state 2

/-- The toy machine (input symbols as in `Size3.lean`: `d₀ = 1`, `dBit0 = 0`, `dBit1 = 1`). -/
def toyT : UnivTable :=
  mkTable 3 2 toyTbl 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `toyT` agrees with `Size3.lean`'s `toyδ` on all states `< 3` and symbols `< 2`; these are the only
arguments at which `simMachine` (`stateRule`) queries the table. -/
theorem toyT_δ (q s : ℕ) (hq : q < 3) (hs : s < 2) : toyT.δ q s = toyδ q s := by
  interval_cases q <;> interval_cases s <;> rfl

/-! ### Standard machines (write *and* move per step) -/

/-- A standard TM entry `(w, d, Y)`: write `w`, move `d`, go to state `Y`; `none` means halt. -/
abbrev StdEntry := Option (ℕ × Turing.Dir × ℕ)

/-- Index of a direction: `L = 0`, `R = 1`. -/
def dirIdx : Turing.Dir → ℕ
  | .left => 0
  | .right => 1

/-- **Conversion of a standard TM to a Mathlib TM0** (one TM0 step = move *or* write).

The standard table has `Q` states and `nSym` symbols, entry `std[nSym * q + s]`. The TM0 table has
`3 Q` states (for any `nSym`): the main states `q < Q`, and the intermediate states
`Q + 2 Y + dirIdx d` = "move `d`, then continue in state `Y`" for `Y < Q`, `d ∈ {L, R}`.
The standard step `(q, s) ↦ (w, d, Y)` becomes two TM0 steps:
* main state `q` reading `s`: write `w`, go to the intermediate state `Q + 2 Y + dirIdx d`;
* intermediate state `Q + 2 Y + dirIdx d` (reading any symbol): move `d`, go to `Y`.
A halting entry (`none`) stays `none`. Hence a standard run of `n` steps is a TM0 run of `2 n` steps
through the same main-state configurations, and the two halt together. (Sharing the intermediate
states by `(d, Y)` gives `nQ = 3 Q`; one intermediate state per entry would give `Q (1 + nSym)`.) -/
def stdToTM0 (Q nSym : ℕ) (std : List StdEntry) : List (Option (ℕ × Turing.TM0.Stmt ℕ)) :=
  ((List.range (Q * nSym)).map fun i =>
      (std.getD i none).map fun e => (Q + 2 * e.2.2 + dirIdx e.2.1, .write e.1)) ++
    (List.range Q).flatMap fun Y =>
      List.replicate nSym (some (Y, .move .left)) ++ List.replicate nSym (some (Y, .move .right))

/-- Reads one bbchallenge transition `w d Y` (digit, `L`/`R`, state letter `A`, `B`, …). -/
def parseEntry (w d y : Char) : Option (ℕ × Turing.Dir × ℕ) :=
  if w.isDigit ∧ 'A' ≤ y ∧ y ≤ 'Z' then
    if d = 'L' then some (w.toNat - '0'.toNat, .left, y.toNat - 'A'.toNat)
    else if d = 'R' then some (w.toNat - '0'.toNat, .right, y.toNat - 'A'.toNat) else none
  else none

/-- Reads the bbchallenge standard text format (`_` separates states, `---` is the halting entry). -/
def parseStd : List Char → Option (List StdEntry)
  | [] => some []
  | '_' :: cs => parseStd cs
  | '-' :: '-' :: '-' :: cs => (parseStd cs).map (none :: ·)
  | w :: d :: y :: cs => do
      let e ← parseEntry w d y
      let rest ← parseStd cs
      pure (some e :: rest)
  | _ => none

/-! ### Antihydra -/

/-- **Antihydra**, the bbchallenge BB(6) cryptid `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`
(6 states `A … F` = `0 … 5`, symbols `0, 1`, start state `A`, blank `0`). Whether it halts is a
Collatz-like open problem. Transcription, field by field:

| state | reads 0 | entry | reads 1 | entry |
|---|---|---|---|---|
| A = 0 | `1RB` | `(1, R, 1)` | `1RA` | `(1, R, 0)` |
| B = 1 | `0LC` | `(0, L, 2)` | `1LE` | `(1, L, 4)` |
| C = 2 | `1LD` | `(1, L, 3)` | `1LC` | `(1, L, 2)` |
| D = 3 | `1LA` | `(1, L, 0)` | `0LB` | `(0, L, 1)` |
| E = 4 | `1LF` | `(1, L, 5)` | `1RE` | `(1, R, 4)` |
| F = 5 | `---` | halt        | `0RA` | `(0, R, 0)` |

`antihydraStd_parse` checks this list against the bbchallenge string itself (by `decide`). -/
def antihydraStd : List StdEntry :=
  [some (1, .right, 1), some (1, .right, 0),   -- A: 1RB 1RA
   some (0, .left, 2),  some (1, .left, 4),    -- B: 0LC 1LE
   some (1, .left, 3),  some (1, .left, 2),    -- C: 1LD 1LC
   some (1, .left, 0),  some (0, .left, 1),    -- D: 1LA 0LB
   some (1, .left, 5),  some (1, .right, 4),   -- E: 1LF 1RE
   none,                some (0, .right, 0)]   -- F: --- 0RA

theorem antihydraStd_parse :
    parseStd "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA".toList = some antihydraStd := by
  decide

/-- Antihydra as a TM0 table: `3 · 6 = 18` states (`stdToTM0`). The start state `A = 0` is the
TM0 start state `default = 0`, and the blank `0` is the TM0 blank `default = 0`. Antihydra is run on
the blank tape `[]`, so the input symbols are irrelevant (all `0`). -/
def antihydra : UnivTable :=
  mkTable 18 2 (stdToTM0 6 2 antihydraStd) 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The whole TM0 table of Antihydra, main states: the standard entry `(w, d, Y)` becomes
"write `w`, go to the intermediate state `6 + 2 Y + dirIdx d`". -/
theorem antihydra_δ_main (q s : ℕ) (hq : q < 6) (hs : s < 2) :
    antihydra.δ q s = (antihydraStd.getD (2 * q + s) none).map fun e =>
      (6 + 2 * e.2.2 + dirIdx e.2.1, .write e.1) := by
  interval_cases q <;> interval_cases s <;> rfl

/-- The whole TM0 table of Antihydra, intermediate states: `6 + 2 Y` moves left to `Y`, and
`6 + 2 Y + 1` moves right to `Y`. -/
theorem antihydra_δ_mid (Y s : ℕ) (hY : Y < 6) (hs : s < 2) :
    antihydra.δ (6 + 2 * Y) s = some (Y, .move .left) ∧
      antihydra.δ (6 + 2 * Y + 1) s = some (Y, .move .right) := by
  interval_cases Y <;> interval_cases s <;> exact ⟨rfl, rfl⟩

/-- Outside the `18 × 2` table, `δ` is `none`. -/
theorem antihydra_δ_out (q s : ℕ) (h : 18 ≤ q ∨ 2 ≤ s) : antihydra.δ q s = none := by
  simp only [antihydra, mkTable, finδ]
  rw [if_neg (by omega)]

/-- `A` reading `0` (`1RB`): write `1`, go to the intermediate state `6 + 2·B + R = 9`. -/
example : antihydra.δ 0 0 = some (9, .write 1) := rfl
/-- The intermediate state `9`: move right, go to `B = 1`. -/
example : antihydra.δ 9 1 = some (1, .move .right) := rfl
/-- `D` reading `1` (`0LB`): write `0`, then (state `6 + 2·B + L = 8`) move left to `B`. -/
example : antihydra.δ 3 1 = some (8, .write 0) ∧ antihydra.δ 8 0 = some (1, .move .left) :=
  ⟨rfl, rfl⟩
/-- `F` reading `0` (`---`): halt. -/
example : antihydra.δ 5 0 = none := rfl

/-- **Antihydra halts (from the blank tape) iff its two instance quivers are mutation
equivalent.** Both quivers are computable; their size is `antihydra_sizes`. -/
theorem antihydra_halts_iff :
    antihydra.Halts [] ↔ MutEquiv (srcQuiver antihydra) (tgtQuiver antihydra []) :=
  halts_iff_mutEquiv' antihydra [] (by simp)

/-! ## 4. The size tables -/

/-- The toy machine: the numbers of BLUEPRINT-E §3.1 (`M = 11`, `33` quadruples, `134` relators,
`mT = 10,530`, `N = 1,774,957,952`). -/
theorem toy_sizes : sizesDef toyT = ⟨3, 2, 11, 33, 37, 134, 10530, 1774957952⟩ := by
  rw [sizes_spec]; rfl

/-- Antihydra. -/
theorem antihydra_sizes :
    sizesDef antihydra = ⟨18, 2, 41, 168, 172, 674, 234900, 882867421892⟩ := by
  rw [sizes_spec]; rfl

/-- The size of the quiver of `antihydra_halts_iff`. -/
theorem antihydra_N : NT (presRels (simMachine antihydra)) = 882867421892 := by
  rw [NT_eq, mT_eq, presRels_length, quads_length]; rfl

/- Closed forms (instant):
`{ nQ := 3, nS := 2, M := 11, quads := 33, nbGens := 37, nRels := 134, mT := 10530,
   N := 1774957952 }` -/
#eval sizesOf toyT.nQ toyT.nS
/- `{ nQ := 18, nS := 2, M := 41, quads := 168, nbGens := 172, nRels := 674, mT := 234900,
   N := 882867421892 }` -/
#eval sizesOf antihydra.nQ antihydra.nS

/- Cross-checks by evaluating the definitions themselves (under a second): all of `sizesDef` for the
toy machine (as in `scratch-E/Size3.lean`), and the quadruples and relators of Antihydra. -/
#eval sizesDef toyT
#eval ((simMachine antihydra).quads.length, (presRels (simMachine antihydra)).length)

/- The other rows of BLUEPRINT-E §3.3/§4.1, from `(nQ, nS)` only: the Collatz searcher estimate
`(600, 6)`, Riebel's ZF machine `(2244, 2)`, and the central universal estimate `(1.35·10⁶, 1250)`. -/
#eval [sizesOf 600 6, sizesOf 2244 2, sizesOf 1350000 1250]

end Exec

/-
Axiom check (`lean/scratch-E0/Axioms.lean`, 2026-11-29): `halts_iff_mutEquiv`,
`halts_iff_mutEquiv'`, `quads_length`, `sizes_spec`, `antihydraStd_parse`, `antihydra_halts_iff`,
`toy_sizes`, `antihydra_sizes`, `antihydra_N` depend on [propext, Classical.choice, Quot.sound];
`presRels_length`, `mT_eq`, `NT_eq`, `toyT_δ`, `toyT`, `antihydra` on [propext, Quot.sound].
-/
