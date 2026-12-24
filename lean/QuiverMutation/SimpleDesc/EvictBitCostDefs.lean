import QuiverMutation.SimpleDesc.EvictBitCostBase
import QuiverMutation.SimpleDesc.EvictBits

/-!
# Local eviction with bit costs: the instrumented programs

BCOST's model (`PhaseBitCostDefs.lean`) applied to LEVB3's costed worklist eviction `descendEvWKCO`
(`EvictCostW*.lean`, reusing LEVICT4d's `EvictCost*.lean`): every costed function of its call graph is copied with
`tick k` replaced by `btick k X`, `X` an explicit bound of the operands and results of the `k` unit operations, in
terms of the data read there (BCOST's convention: `X = opX b`, `b` a sum of ℓ¹ magnitudes of the read integer data
and of `n`; every operand is a read entry, a product of at most four of them, a sum of such products, or at most
`32` times one of these, hence `≤ opX b`):
* `xO E h` (outer pair choice, close test), `xF` (frame write, reads `M`), `coMag` (the call result's column);
* `dMag D = ‖β‖₁ + ‖R‖₁ + Σ len` (a call's arrays), `xD c D` (entrant scans, pairings `pval`, evictions);
* `xS c W D hY` (admission: insertion, the entrant's firing and its height check);
* `xG G b g` (growth vectors with maintained `G b`); `xR c W pv hY` (worklist replay);
* counters (budget tests) and `n` (list bookkeeping).
The step-5 oracle enters through `OrcB O`: instrumented versions of `O.sort`/`O.large` with the same values and
operation counts (`sort_toC`, `large_toC`); its operand bound is a field (`sort_mx`, `large_mx`) under the step-5
situation (written by LBITS2 for LEVB2's `sortBlockC2`/`largeC`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-! ### Operand bounds -/

/-- Total length of the packed arrays. -/
def lenMag (D : Dat n) : ℕ := ∑ j, D.len j

/-- ℓ¹ magnitude of a call's arrays. -/
def dMag (D : Dat n) : ℕ := nrmZ D.β + nrmZ D.R + lenMag D

/-- Ticks reading the arrays and the context. -/
def xD (c : Ctx n) (D : Dat n) : ℕ := opX (c.cmag + dMag D)

/-- Ticks reading a total, the arrays and `h(Y)`. -/
def xS (c : Ctx n) (W : Vec n) (D : Dat n) (hY : ℤ) : ℕ := opX (c.cmag + nrmZ W + dMag D + hY.natAbs)

/-- Ticks of the growth vectors. -/
def xG (G : Mat n) (b g : Vec n) : ℕ := opX (n + nrmM G + nrmZ b + nrmZ g)

/-- Ticks of the worklist replay. -/
def xR (c : Ctx n) (W pv : Vec n) (hY : ℤ) : ℕ := opX (c.cmag + nrmZ W + nrmZ pv + hY.natAbs)

/-- Ticks of the outer loop. -/
def xO (E : Mat n) (h : Vec n) : ℕ := opX (n + nrmM E + nrmZ h)

/-- Magnitude of a call's result. -/
def coMag : Ctx.CO n → ℕ
  | .ok W ε => nrmZ W + ε.natAbs
  | .rej => 0
  | .oof => 0

/-! ### The instrumented oracle -/

/-- **An instrumented step-5 oracle** for the oracle `O`: same values and operation counts, and the operand bound
`VbE` at every oracle call of a run (the step-5 situation: a reachable call context, the entrant's checked firing
`W`, a stabilized growth vector `b` of the occupied set, the block data `BlkOK`, `h(Y) = ht W`, standard fuels). -/
structure OrcB (O : Orc) where
  sortB : {n : ℕ} → Ctx n → EvFuel → Finset (Fin n) → Vec n → Vec n → List (Fin n) → (Fin n → List (Fin n)) →
    Vec n → ℤ → BC (Option (Vec n))
  largeB : {n : ℕ} → Ctx n → Finset (Fin n) → Vec n → Vec n → List (Fin n) → (Fin n → List (Fin n)) → Vec n →
    BC Bool
  sort_toC : ∀ {n : ℕ} (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ), (sortB c F C b W Cl nb pv hY).toC = O.sort c F C b W Cl nb pv hY
  large_toC : ∀ {n : ℕ} (c : Ctx n) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n), (largeB c C b W Cl nb pv).toC = O.large c C b W Cl nb pv
  sort_mx : ∀ {n s Z : ℕ} {U : Mat n} {h₀ : Vec n} {F : EvFuel} {τ : ℕ} {c : Ctx n} {x : Fin n}
    {A : Finset (Fin n)} {b : Vec n} {j : Fin n} {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    {hY : ℤ}, (∀ i, U i i = 1) → (∀ i j, |U i j| ≤ (s : ℤ)) → (∀ j, |h₀ j| < 2 ^ Z) → 1 ≤ n → 1 ≤ Z →
    ReachEv F U h₀ τ c.E c.h → choosePair c.E c.h = some (x, c.y) → CtxOK c → GI c A b → j ∈ A →
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → (∀ (V : Vec n) (B : Finset (Fin n)), StP c V B W) →
    hY = c.ht W → F.corr ≤ 96 * n ^ 2 + 1 → 96 * n ^ 2 < F.corr → 4 * n ^ 2 < F.pd →
    (sortB c F (Phase.comp c.G A j) b W Cl nb pv hY).mx ≤ VbE s n Z
  large_mx : ∀ {n s Z : ℕ} {U : Mat n} {h₀ : Vec n} {F : EvFuel} {τ : ℕ} {c : Ctx n} {x : Fin n}
    {A : Finset (Fin n)} {b : Vec n} {j : Fin n} {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    (∀ i, U i i = 1) → (∀ i j, |U i j| ≤ (s : ℤ)) → (∀ j, |h₀ j| < 2 ^ Z) → 1 ≤ n → 1 ≤ Z →
    ReachEv F U h₀ τ c.E c.h → choosePair c.E c.h = some (x, c.y) → CtxOK c → GI c A b → j ∈ A →
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → (∀ (V : Vec n) (B : Finset (Fin n)), StP c V B W) →
    F.corr ≤ 96 * n ^ 2 + 1 → 96 * n ^ 2 < F.corr → 4 * n ^ 2 < F.pd →
    (∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) →
    (largeB c (Phase.comp c.G A j) b W Cl nb pv).mx ≤ VbE s n Z

/-! ### Growth vectors, witness sets, components (LEVICT4d) -/

/-- `wloop`, instrumented. -/
def wloopB (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) :
    ℕ → List (Fin n) → Vec n → Vec n → BC (WO n)
  | 0, _, _, _ => pure .oof
  | _ + 1, [], b, g => pure (.ok b g)
  | f + 1, l :: wl, b, g => do
    btick 3 (xG G b g)
    if l ∈ P ∧ g l < 0 then
      if b l = 6 then pure .indef
      else do
        btick (2 * (adj l).length + 2) (xG G b g)
        wloopB G adj P f (adj l ++ l :: wl) (b + ev l)
          (Function.update (gAdd G P l g (adj l)) l (g l + G l l))
    else wloopB G adj P f wl b g

/-- `insG`, instrumented. -/
def insGB (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) (j : Fin n) (b g : Vec n) :
    BC (WO n) := do
  btick (5 * (adj j).length + 3) (xG G b g)
  wloopB G adj (insert j P) (wfuel n) (j :: adj j) (Function.update b j 1)
    (Function.update (gAdd G P j g (adj j)) j (dotAdj G P j b (adj j) + G j j))

/-- `insL`, instrumented. -/
def insLB (G : Mat n) (adj : Fin n → List (Fin n)) : List (Fin n) → Finset (Fin n) → Vec n → Vec n → BC (WO n)
  | [], _, b, g => pure (.ok b g)
  | j :: ls, P, b, g => do
    let r ← insGB G adj P j b g
    match r with
    | .ok b' g' => insLB G adj ls (insert j P) b' g'
    | .indef => pure .indef
    | .oof => pure .oof

/-- `growT`, instrumented. -/
def growTB (c : Ctx n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) : BC (WO n) :=
  insLB c.G adj (toL P) ∅ 0 0

/-- `tdIns`, instrumented. -/
def tdInsB (G : Mat n) (adj : Fin n → List (Fin n)) : List (Fin n) → Finset (Fin n) → Vec n → Vec n → BC (TD n)
  | [], _, b, g => pure (.all b g)
  | l :: ls, P, b, g => do
    let r ← tdInsB G adj ls P b g
    match r with
    | .stop k rs => pure (.stop k rs)
    | .oof => pure .oof
    | .all b' g' => do
      let q ← insGB G adj (P ∪ ls.toFinset) l b' g'
      match q with
      | .ok b'' g'' => pure (.all b'' g'')
      | .indef => pure (.stop l ls)
      | .oof => pure .oof

/-- `witR`, instrumented (list bookkeeping: labels and the length of `rest`). -/
def witRB (G : Mat n) (adj : Fin n → List (Fin n)) : ℕ → Finset (Fin n) → List (Fin n) → BC (Finset (Fin n))
  | 0, B, rest => pure (B ∪ rest.toFinset)
  | f + 1, B, rest => do
    btick (rest.length + 2) (opX (n + rest.length))
    let r₀ ← insLB G adj (toL B) ∅ 0 0
    match r₀ with
    | .indef => pure B
    | .oof => pure B
    | .ok bB gB => do
      let r ← tdInsB G adj rest B bB gB
      match r with
      | .stop k rs => witRB G adj f (insert k B) rs
      | .all _ _ => pure (B ∪ rest.toFinset)
      | .oof => pure B

/-- `bfs`, instrumented (labels and array lengths). -/
def bfsB (D : Dat n) : ℕ → List (Fin n) → Finset (Fin n) → List (Fin n) → BC (Finset (Fin n) × List (Fin n))
  | 0, _, V, out => pure (V, out)
  | _ + 1, [], V, out => pure (V, out)
  | f + 1, u :: q, V, out => do
    btick (2 * D.len u + 2) (opX (n + lenMag D))
    bfsB D f (q ++ (D.rl u).filter (fun w => decide (w ∉ V))) (V ∪ ((D.rl u).filter (fun w => decide (w ∉ V))).toFinset)
      (out ++ (D.rl u).filter (fun w => decide (w ∉ V)))

/-- `pruneC`, instrumented. -/
def pruneCB (c : Ctx n) (x : Fin n) : ℕ → Finset (Fin n) → Dat n → BC (PR n × Vec n × Dat n)
  | 0, _, D => pure (.oof, 0, D)
  | k + 1, A, D => do
    let r ← growTB c (adjP c D x) (insert x A)
    match r with
    | .ok b g => pure (.ok A b [], g, D)
    | .oof => pure (.oof, 0, D)
    | .indef => do
      let K ← witRB c.G (adjP c D x) (n + 1) {x} (toL A)
      btick (n + (K.erase x).card * (6 * n + 1)) (xD c D)
      let res ← pruneCB c x k (A \ K) (evictL c D (toL (K.erase x)))
      match res with
      | (.ok A' b evs, g, D') => pure (.ok A' b (K.erase x :: evs), g, D')
      | (.oof, g, D') => pure (.oof, g, D')

/-! ### Steps 1–2: the entrant (LEVICT4d) -/

/-- `posC`, instrumented. -/
def posCB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) : List (Fin n) → BC (Finset (Fin n))
  | [] => pure ∅
  | j :: js => do
    btick (2 * D.len j + 5) (xD c D)
    let P ← posCB c A D js
    pure (if c.inS j ∧ 0 < pval c A D j then insert j P else P)

/-- `servC`, instrumented. -/
def servCB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (snap srv : Finset (Fin n)) :
    List (Fin n) → BC (Option (Fin n))
  | [] => pure none
  | j :: js => do
    btick 3 (xD c D)
    if j ∈ snap ∧ j ∉ srv ∧ c.inS j then do
      btick (2 * D.len j + 3) (xD c D)
      if 0 < pval c A D j then pure (some j) else servCB c A D snap srv js
    else servCB c A D snap srv js

/-- `scanD`, instrumented (the degree counter `d` is compared). -/
def scanDB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (d : ℕ) : List (Fin n) → BC (Option (Fin n))
  | [] => pure none
  | j :: js => do
    btick 3 (opX (c.cmag + dMag D + d))
    if c.inS j ∧ D.len j + (if j ∈ A then 1 else 0) = d then do
      btick (2 * D.len j + 3) (xD c D)
      if 0 < pval c A D j then pure (some j) else scanDB c A D d js
    else scanDB c A D d js

/-- `fillC`, instrumented. -/
def fillCB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) : ℕ → ℕ → BC (Option (Fin n))
  | 0, _ => pure none
  | f + 1, d => do
    let r ← scanDB c A D d (List.finRange n)
    match r with
    | some j => pure (some j)
    | none => fillCB c A D f (d + 1)

/-- `snapC`, instrumented. -/
def snapCB (c : Ctx n) (s : St n) (D : Dat n) : BC (Finset (Fin n)) :=
  if s.k % n = 0 then posCB c s.A D (List.finRange n) else pure s.snap

/-- `entC`, instrumented. -/
def entCB (c : Ctx n) (s : St n) (D : Dat n) : BC (Option (Fin n) × Finset (Fin n) × Finset (Fin n)) := do
  let snap ← snapCB c s D
  let srv := if s.k % n = 0 then ∅ else s.srv
  let r ← servCB c s.A D snap srv (List.finRange n)
  match r with
  | some j => pure (some j, snap, srv)
  | none => do
    let f ← fillCB c s.A D (n + 1) 0
    pure (f, snap, srv)

/-! ### The worklist replay (LEVB3) -/

/-- `repC`, instrumented. -/
def repCB (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) :
    ℕ → Vec n → Vec n → ℤ → List (Fin n) → BC (PO n)
  | _, W, _, _, [] => pure (.cont W)
  | 0, _, _, _, _ :: _ => pure .oof
  | k + 1, W, pv, hY, l :: Q => do
    btick 1 (xR c W pv hY)
    if l ∈ C ∧ 0 < pv l then do
      btick ((nb l).length * (nb l).length + 3 * (nb l).length + 8) (xR c W pv hY)
      match hcheck c.H (hY - pv l * c.h l) with
      | .cont => repCB c C nb k (W + pv l • ev l) (pvW c.G (nb l) l (pv l) pv) (hY - pv l * c.h l) (nb l ++ Q)
      | .stop ε => pure (.stop (W + pv l • ev l) ε)
      | .rej => pure .rej
    else repCB c C nb k W pv hY Q

/-! ### Steps 3–5 and the call (LEVB3) -/

section Call

variable {O : Orc} (OB : OrcB O)

/-- `sortCW`, instrumented. -/
def sortCWB (c : Ctx n) (F : EvFuel) (A' : Finset (Fin n)) (x : Fin n) (b g W1 : Vec n) (hY1 : ℤ)
    (D3 : Dat n) : BC (PO n × ℕ) := do
  let r ← bfsB D3 (2 * n + 1) [x] {x} [x]
  btick ((r.2.map fun j => 2 * D3.len j + 5).sum + 1) (opX (c.cmag + dMag D3 + nrmZ g))
  if ∀ l ∈ r.1, g l = 0 then
    if ∀ l ∈ r.1, pval c A' D3 l ≤ 0 then pure (.cont W1, 0)
    else do
      let o ← OB.sortB c F r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1
      match o with
      | none => pure (.oof, 0)
      | some W2 => do
        btick (n + 1) (opX (c.cmag + nrmZ W2))
        match hcheck c.H (c.ht W2) with
        | .cont => do
          btick (2 * r.2.length + 1) (opX (c.cmag + dMag D3 + nrmZ b))
          if 0 < -(r.2.map fun l => b l * (if l ∈ r.1 then pval c A' D3 l else 0)).sum then do
            let lg ← OB.largeB c r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0)
            pure (.cont W2, if lg then r.2.length else 0)
          else pure (.cont W2, 0)
        | .stop ε => pure (.stop W2 ε, 0)
        | .rej => pure (.rej, 0)
  else do
    let o ← OB.sortB c F r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1
    match o with
    | none => pure (.oof, 0)
    | some W2 => do
      btick (n + 1) (opX (c.cmag + nrmZ W2))
      match hcheck c.H (c.ht W2) with
      | .cont => pure (.cont W2, 0)
      | _ => do
        btick (n + 1) (opX n)
        let o ← repCB c r.1 (fun l => (D3.rl l).insertionSort (· ≤ ·)) (n * F.pd) W1
          (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1 (toL r.1)
        pure (o, 0)

/-- `admTailW`, instrumented. -/
def admTailWB (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n)
    (A : Finset (Fin n)) (b g : Vec n) (D1 : Dat n) (hY : ℤ) : HC → BC (SR n × Dat n × ℤ × ℕ)
  | .stop ε => pure (.stop (s.W + pval c (insert x A) (D1.ins c x) x • ev x) ε, D1.ins c x, hY, 0)
  | .rej => pure (.rej, D1.ins c x, hY, 0)
  | .cont => do
    let r ← sortCWB OB c F (insert x A) x b g (s.W + pval c (insert x A) (D1.ins c x) x • ev x)
      (hY - pval c (insert x A) (D1.ins c x) x * c.h x)
      ((D1.ins c x).addW s.W (s.W + pval c (insert x A) (D1.ins c x) x • ev x))
    match r.1 with
    | .cont W' => do
      btick (2 * n + 2) (opX (c.cmag + nrmZ s.W + nrmZ (s.W + pval c (insert x A) (D1.ins c x) x • ev x) +
        nrmZ W' + nrmZ s.R + dMag ((D1.ins c x).addW s.W (s.W + pval c (insert x A) (D1.ins c x) x • ev x))))
      pure (.next ⟨W', insert x A, newR (insert x A) x s.R s.W W', s.k + 1, snap, insert x srv⟩,
        ((D1.ins c x).addW s.W (s.W + pval c (insert x A) (D1.ins c x) x • ev x)).addW
          (s.W + pval c (insert x A) (D1.ins c x) x • ev x) W', c.ht W', r.2)
    | .stop W' ε => pure (.stop W' ε, D1, hY, r.2)
    | .reset _ _ => pure (.oof, D1, hY, r.2)
    | .rej => pure (.rej, D1, hY, r.2)
    | .oof => pure (.oof, D1, hY, r.2)

/-- `admCW`, instrumented. -/
def admCWB (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n)
    (A : Finset (Fin n)) (b g : Vec n) (D1 : Dat n) (hY : ℤ) : BC (SR n × Dat n × ℤ × ℕ) := do
  btick (3 * n + 1) (xS c s.W (D1.ins c x) hY)
  btick (2 * (D1.ins c x).len x + 8) (xS c s.W (D1.ins c x) hY)
  admTailWB OB c F s snap srv x A b g D1 hY (hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x))

/-- `selCW`, instrumented (budget tests read the counters). -/
def selCWB (c : Ctx n) (F : EvFuel) (Ne Na Ni : ℕ) (s : St n) (D : Dat n) (hY : ℤ) :
    BC (Option (SR n) × (ℕ × ℕ × ℕ) × Dat n × ℤ) := do
  let e ← entCB c s D
  match e.1 with
  | none => pure (some (.stop s.W 1), (0, 0, 0), D, hY)
  | some x => do
    let p ← pruneCB c x F.prune s.A D
    match p.1 with
    | .oof => pure (some .oof, (0, 0, 0), p.2.2, hY)
    | .ok A b evs => do
      btick 2 (opX (Ne + Na + evs.length))
      if Ne < evs.length ∨ Na < 1 then pure (none, (0, 0, 0), p.2.2, hY)
      else do
        let r ← admCWB OB c F s e.2.1 e.2.2 x A b p.2.1 p.2.2 hY
        btick 1 (opX (Ni + r.2.2.2))
        if Ni < r.2.2.2 then pure (none, (0, 0, 0), r.2.1, r.2.2.1)
        else pure (some r.1, (evs.length, 1, r.2.2.2), r.2.1, r.2.2.1)

/-- `evLoopCW`, instrumented. -/
def evLoopCWB (c : Ctx n) (F : EvFuel) :
    ℕ → ℕ → ℕ → ℕ → St n → Dat n → ℤ → BC (Ctx.CO n × (ℕ × ℕ × ℕ))
  | 0, _, _, _, _, _, _ => pure (.oof, (0, 0, 0))
  | k + 1, Ne, Na, Ni, s, D, hY => do
    let r ← selCWB OB c F Ne Na Ni s D hY
    match r.1 with
    | none => pure (.rej, (0, 0, 0))
    | some (.next s') => do
      let q ← evLoopCWB c F k (Ne - r.2.1.1) (Na - r.2.1.2.1) (Ni - r.2.1.2.2) s' r.2.2.1 r.2.2.2
      pure (q.1, r.2.1 + q.2)
    | some (.stop W ε) => pure (.ok W ε, r.2.1)
    | some .rej => pure (.rej, r.2.1)
    | some .oof => pure (.oof, r.2.1)

/-- `callCW`, instrumented (the initial data read the context). -/
def callCWB (c : Ctx n) (F : EvFuel) (Ne Na Ni : ℕ) : BC (Ctx.CO n × (ℕ × ℕ × ℕ)) := do
  btick (3 * n + 2) (opX c.cmag)
  evLoopCWB OB c F F.adm Ne Na Ni St.init (Dat.init c) (c.ht 0)

/-! ### The outer loop (LEVB3) -/

/-- `stepEvL3C`, instrumented. -/
def stepEvL3B (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ) :
    BC (SO n × (ℕ × ℕ × ℕ) × Finset (Fin n)) := do
  btick (9 * n * n + 1) (xO E h)
  match choosePair E h with
  | none => pure (.done, (0, 0, 0), ∅)
  | some (x, y) =>
    if h x = h y then pure (.reject, (0, 0, 0), ∅)
    else do
      btick (n + 10) (xO E h)
      if ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then pure (.next (colOp y (ev y - ev x)), (0, 0, 0), {x, y})
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then pure (.reject, (0, 0, 0), ∅)
          else pure (.next (pdivMat x y (h x / (h y - h x))), (0, 0, 0), {x, y})
        else pure (.reject, (0, 0, 0), ∅)
      else do
        let r ← callCWB OB ⟨E, h, y⟩ F Ne Na Ni
        btick (2 * n) (opX (n + nrmM E + nrmZ h + coMag r.1))
        pure (callSO y r.1, r.2, {x, y})

/-- `loopEvL3C`, instrumented (the frame write reads `E`, `h`, `M`). -/
def loopEvL3B (F : EvFuel) : ℕ → Mat n → Vec n → ℕ → ℕ → ℕ → BC (Res n × (ℕ × ℕ × ℕ))
  | 0, _, _, _, _, _ => pure (.outOfFuel, (0, 0, 0))
  | f + 1, E, h, Ne, Na, Ni => do
    let r ← stepEvL3B OB F E h Ne Na Ni
    match r.1 with
    | .done => pure (.ok E h, r.2.1)
    | .reject => pure (.rejected, r.2.1)
    | .next M => do
      btick (16 * n * n + 2 * n) (opX (n + nrmM E + nrmZ h + nrmM M))
      let q ← loopEvL3B F f (conjM E M r.2.2) (vecM h M r.2.2) (Ne - r.2.1.1) (Na - r.2.1.2.1) (Ni - r.2.1.2.2)
      pure (q.1, r.2.1 + q.2)
    | .oof => pure (.outOfFuel, r.2.1)

/-- `descendEvWKRunCO`, instrumented (the setup reads `U`, `h₀`). -/
def descendEvWKRunBO (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    BC (Res n × (ℕ × ℕ × ℕ)) := do
  btick (n + 1) (opX (n + nrmM U + nrmZ h₀))
  if unitDiag U then do
    btick (n + 1) (opX (n + nrmM U + nrmZ h₀))
    if (List.finRange n).any fun j => decide (h₀ j = 0) then pure (.rejected, (0, 0, 0))
    else do
      btick (4 * n ^ 3 + 2 * n ^ 2) (opX (n + nrmM U + nrmZ h₀))
      loopEvL3B OB F.work fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) Ne Na Ni
  else pure (.rejected, (0, 0, 0))

/-- **The budgeted worklist rule with bit costs** (oracle `OB`). -/
def descendEvWKBO (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : BC (Res n) := do
  let r ← descendEvWKRunBO OB F U h₀ fuel Ne Na Ni
  pure r.1

end Call

end QuiverMutation.SimpleDesc.Evict
