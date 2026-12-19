# PAPG — bit cost of the integer descent (Algorithm 5.2) for Theorem 8.3

## Goal
Directory `lean/QuiverMutation/Paper/TimeD/`, namespace `QuiverMutation.Paper`.
1. `descentC U w : Costed (Option (Mat n))`, computable, Algorithm 5.2 exactly (fuel only as recursion device,
   proved never exhausted via `thm_5_8`), keeps vectors + contact matrix (+ heights).
2. `descentC_val`; 3. `descentC_cost` (C·n⁹Z⁴ + explicit ū-terms); 4. `checkC` (+ `checkC_val`, `checkC_cost`);
5. `rem_8_4_cost` (good run O(n⁵Z³)), via general lemma; 6. `Index.lean`, `CheckAxioms.lean`.
Interface names fixed: `descentC`, `descentC_val`, `descentC_cost`, `checkC`, `checkC_val`, `checkC_cost`.

## Current state
(2026-12-18) ALL GOALS DONE. `lake build QuiverMutation.Paper.TimeD.CheckAxioms` succeeds; every headline depends
only on propext, Classical.choice, Quot.sound. Files (lines): Defs 368, Cross 194, Move 250, Val 304, CostOps 260,
CostMove 201, Cost 246, Bounds 289, Check 238, Rem84Cost 151, Step6 113, Eval 21, Index 58, CheckAxioms 20.
Retired: `lean/old/Paper/TimeD/Scratch.lean` (#eval scratch, superseded by Eval.lean).
Possible follow-ups (not requested): fast-multiplication bill (later agent: instantiate `descentG_cost_le` with
another `MonoBill`); per-run bound in terms of actual move count (current form uses the fuel bound n(Ω+1)).

## Design (decided)
* Cost primitives: reuse `LinAlg.bits/addC/subC/mulC/divC/vecC/matC` (schoolbook: mult (bits a+1)(bits b+1),
  add/sub bits a+bits b+1). Add `ltC`, `eqC` (comparison: bits a + bits b + 1), sign tests bits+1.
  Bookkeeping (labels/slots/bit lengths) charged by explicit bills (`tick`), like PivotCost (`pivotBill (rmax T)`).
* State `TSt n`: `st : DState n` (slots + vectors), `h : Fin n → ℤ` heights, `C : Mat n` contacts.
  Invariant `Good U w T : T.h = ht w T.st ∧ T.C = con U T.st`.
* A crossing = update map `upd : Fin n → Option (ℤ × ℤ × Fin n × Fin n)`, new x i = α x p − β x q.
  Division: u ↦ (k+1,k,u,v), v ↦ (k+1,k+2,v,u); reflection η=1: v ↦ (1,c,v,u), η=−1: v ↦ (c,1,u,v).
  Heights h' by the same formula (cheap); test (5.1) and positivity of h' BEFORE forming vectors/contacts.
  Contacts: row update then column update (bilinearity; operands of the column update bounded via formula
  |R| ≤ 2(h̄+2)·max|C|, so no bound on mixed pairings needed).
* Loops: outer fuel `Omega w + 1` (sweeps), inner fuel `n` (moveC calls per sweep); never exhausted by
  `runC_bounds`/`thm_5_8` (s ≤ Ω, k ≤ n−1). Cost: ≤ init + (Ω+1)(chooseBill + n·moveBill) (fuel induction,
  each visited state reached ⇒ thm_5_8 bounds).
* checkC: V = WᵀUW (LinAlg.matMulC), connectivity `Dyadic.isConnectedB (Vᵀ−V)`, shortcut ∃|V_ij|≥3, else
  `Plane.Laurent.classify` (symmetric elimination; cost `Plane.Bit.classC`/`class_cost`). Real/rational
  bridge: `exists_int_of_real_neg` (Paper/Spectral/Perron).

## Plan
1. Defs.lean (primitives, TSt, moveC, chooseC, sweepC, loopC, descentC) — build.
2. Val.lean (simulation, fuel never exhausted, descentC_val).
3. Cost.lean (bills, general lemma, descentC_cost).
4. Check.lean (checkC).  5. Rem84Cost.lean.  6. Index/CheckAxioms.

## HANDOFF
Namespace `QuiverMutation.Paper`, files in `lean/QuiverMutation/Paper/TimeD/`. ALL BELOW PROVED (build OK,
2026-12-18). Constants final.
```
def mulBill (a b : ℕ) : ℕ := a * b            -- Defs.lean: the ONE multiplication/division bill (schoolbook)
-- general versions: descentCB mb, descentCapCB mb (any bill); general cost lemma descentG_cost_le needs
-- MonoBill mb (monotone in both arguments)
def descentC   (U : Mat n) (w : Vec n) : Costed (Option (Mat n))            -- Defs.lean
def descentVC  (U : Mat n) (w : Vec n) : Costed (Option (Mat n × Mat n))    -- (W, V), V read off the contacts
def descentCapC (U : Mat n) (w : Vec n) (K : ℕ) : Costed (Option (Mat n))   -- abandon (none) once |entry| > K
def checkC (V : Mat n) : Costed Bool                                          -- Check.lean

-- Val.lean
theorem descentC_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) :
    (∀ W, (descentC U w).val = some W ↔ Outputs U w W) ∧ ((descentC U w).val = none ↔ Fails U w)
theorem descentVC_val (hU) (hw) :
    (descentVC U w).val = (descentC U w).val.map (fun W => (W, Wᵀ * U * W)) ∧
    (descentVC U w).cost = (descentC U w).cost
theorem descentCapC_sound (hU) (hw) (K) {W} : (descentCapC U w K).val = some W → Outputs U w W
theorem descentCapC_val (hU) (hw) (K : ℕ) (hK : ∀ c, Reach U w c → ∀ st, c.state = some st →
      (∀ ℓ i, |st.v ℓ i| ≤ K) ∧ ∀ ℓ ℓ', |st.con U ℓ ℓ'| ≤ K) :
    (descentCapC U w K).val = (descentC U w).val
-- Bounds.lean
def descentBound (n Z s : ℕ) : ℕ := 70000 * n ^ 9 * Z ^ 4 + 1700 * n ^ 5 * Z ^ 2 * (s + 1)
theorem descentC_cost (hU) (hw) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (descentC U w).cost ≤ descentBound n (Nat.size (hbar w)) (Nat.size ub)
def capBound (n Z k s : ℕ) : ℕ := 700 * n ^ 5 * (Z + k + Nat.size n + 3) ^ 3 + 6 * n ^ 2 * (s + 1)
theorem descentCapC_cost (hU) (hw) (K₀ : ℕ) {ub} (hUb) :
    (descentCapC U w K₀).cost ≤ capBound n (Nat.size (hbar w)) (Nat.size K₀) (Nat.size ub)
-- Check.lean
theorem checkC_val {V : Mat n} (hV : IsUnitri V) :
    (checkC V).val = true ↔ IsConnected (Vᵀ - V) ∧ Indefinite (V + Vᵀ)     -- = GoodV V
def checkBound (n K : ℕ) : ℕ := n*(n*(2K+1)) + n*(n*(K+2)) + n^3*(size n+1) + n*(n*(K+3)) + n*(n*5)
    + n * Plane.Bit.pivotBill n (2 * (Plane.Bit.ratW n 2 + 1))
theorem checkC_cost (V : Mat n) {K : ℕ} (hK : ∀ i j, Nat.size (V i j).natAbs ≤ K) :
    (checkC V).cost ≤ checkBound n K
-- Rem84Cost.lean
theorem checkC_val_output (hU) (hw) (h : Outputs U w W) :
    (checkC (Wᵀ*U*W)).val = true ↔ IsConnected ((Wᵀ*U*W)ᵀ - Wᵀ*U*W) ∧ Indefinite (Wᵀ*U*W + (Wᵀ*U*W)ᵀ)
def goodBound (n Z : ℕ) : ℕ := 17000 * n ^ 5 * Z ^ 3
theorem rem_8_4_cost [NeZero n] (hypotheses of rem_8_4) : ∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ (∀ i, w j i ≠ 0) ∧
    (∃ W, Outputs U (w j) W) ∧ (descentC U (w j)).cost ≤ goodBound n (Z63 n β) ∧
    (descentCapC U (w j) (2 ^ (2 * Z63 n β))).val = (descentC U (w j)).val
```
General lemma (Cost.lean): `descentG_cost_le (hU) (hw) (hmb : MonoBill mb) (cap) (hK : BitsBound U w cap K) (hUb) :
(descentG mb cap U w).cost ≤ runBill mb cap n (Omega w) (size h̄) (size ū) K`,
`runBill = initBill + (Ω + 1) (stepBill n Z K + n · moveBill mb cap n Z K)`, `moveBill` = `O(n · mb(Z+2, K+Z+3))`.
Note for PAPF: forming V = WᵀUW by schoolbook products costs up to n³·(4n⁴Z²)² = 16n¹¹Z⁴ per run (more than
the paper's per-run n⁹Z⁴); the paper keeps the contact matrix, from which V is read off for free. Hence
`descentVC` + `checkC V`.

## Log
- 2026-12-18: start; design above.
- Coordinator scope addition: one multiplication bill `mulBill` (general `mb` parameter), and the cap variant
  `descentCapC` (value agrees if no reached state exceeds K; cost on every input O(n⁵Z³) when log K = O(Z)).
- Files done (build OK): `Defs.lean` (all defs; generic `descentG mb cap`), `Cross.lean` (`crossC_val`),
  `Move.lean` (`pickPair_none/chosen`, `moveC_rel` with `MRel`, `Within`), `Val.lean` (`sweepC_sim`,
  `loopC_sim`, `descentG_sim`, `descentC_val`, `descentVC_val`, `descentCapC_sound`, `descentCapC_val`).
  #eval check: `descentC (Um 1) (wm 1)` = W₁ of Example 5.3.
- Cost side done (build OK): `CostOps.lean` (MonoBill, op costs, UpdOK, gapC/updC), `CostMove.lean` (`Sized`,
  `crossBill`, `moveBill`, `capBill`, `cost_moveC_le`), `Cost.lean` (`stepBill`, `initBill`, `runBill`,
  `BitsBound`, `cost_sweepC_le`, `cost_loopC_le`, `descentG_cost_le` = general lemma, any monotone bill, any cap).
  Lesson: `match` in a lemma statement elaborates to a new matcher → omega sees different atoms; use rcases on
  the `.val` in the goal + `dsimp only` instead.
- Next: Bounds.lean (arithmetic: round ≤ 111 n²(Z+2)X, Ω+1 ≤ 5n³Z; descentC_cost with
  descentBound n Z s = 57000 n⁹Z⁴ + 1700 n⁵Z²(s+1); capBound = 1900 n⁵(Z+k+size n+3)³ + 16n²(s+1);
  goodBound = 8400 n⁵ Z63³), then Check.lean, Rem84Cost.lean, Index, CheckAxioms.
- Done: Bounds.lean (descentC_cost, descentCapC_cost), Check.lean (checkC, checkC_val, checkC_cost),
  Rem84Cost.lean (rem_8_4_cost, checkC_val_output). Next: Step6.lean (runCheckC: descentVC + checkC, value + cost)
  for PAPF; Eval.lean (#eval on Example 5.3; Scratch.lean → lean/old/Paper/TimeD/); Index; CheckAxioms.
- Done: Step6.lean (`runCheckC`, `runCheckC_val`, `runCheckC_cost` ≤ descentBound + checkBound n (s+1+40n⁴Z²)),
  Eval.lean, Index.lean, CheckAxioms.lean. Verified `checkC_val` gives `GoodV V` by `Iff.rfl` (Paper/Main/Alg).
  Full build OK; axioms standard. Plan: per-move bill lemma (moveC cost ≤ moveB given heights ≤ h̄ (bits ≤ Z), vectors bits ≤ Kv,
  contacts bits ≤ Kc, coefficient bits ≤ Z+1); per-round; fuel induction (cost ≤ f·bill on visited states,
  visited = reached ∧ CapInv); general lemma; then descentC_cost via thm_5_8 sizes; capped via cap invariant.
