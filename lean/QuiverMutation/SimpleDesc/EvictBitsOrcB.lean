import QuiverMutation.SimpleDesc.EvictSmallLarge
import QuiverMutation.SimpleDesc.PhaseBitCostDefs

/-!
# LEVICT bit costs: the step-5 oracle with operand bounds (definitions)

The step-5 oracle `sortBlockC2` (`EvictSmallOracle.lean`) and the decision `largeC` (`EvictSmallLarge.lean`), with
every function they call, rewritten in the bit-cost monad `Phase.BC` of `PhaseBitCostDefs.lean`: every `tick k`
becomes `btick k X`, `X` a bound for the operands and results of those `k` operations (rationals: `hq q = |num q| +
den q`), as an explicit expression of the data at hand. `EvictBitsOrcBVal.lean`: `toC` of each is the costed original.

Choices of `X`:
* Merges (`mergeXB`, `mergeAllXB`, `bucketAuxB`) take `X` as a parameter. The callers pass `lq` (the sum of `hq`) of
  the list being sorted (or of its image under `frac`, `frac ∘ dkey`, `negAbs`): every merged element is an element
  of that list. Runs (`runsB l`) and merge-sort splits (`msortB l`) tick with `lq l`.
* Model totals (`totAtB2`, `totDtB2`, `totAB`, `totDB`): an a-priori bound from the model pairings `p`
  (`P = nrmO p = Σ |p_j|`): `Ã`: `2·(4(n+1)²(P+1))^16`, `D̃`: `2·(8(k+3)²(P+1))^12` (every value of the total is
  `RB _ (B^16)`, resp. `RB _ (B^12)`, by `totAt_bits`, `totDt_bits`; their sorts tick with `lq` of the actual keys),
  `A`: `2·(4(m+1)²(P+1))^4`, `D`: `2·(8(k+3)²(P+1))^4` (the coordinates are bounded by `lamOf_denB`: integers
  `≤ mP`, resp. halves `≤ (k+2)P`; the sorted lists are permutations of them, and the differences, prefix sums
  `ω_j·(λ − λ')` and floors are bounded by the same `DenB` closure argument: `totA_bits`, `totD_bits` in
  `EvictBitsOrcBX.lean` state `hq v ≤ totAX m p`, resp. `≤ totDX k p`, for every value `v` of these ticks).
* Integer ticks: `opX b` (`b` a sum of ℓ¹ magnitudes of the data read), as in `PhaseBitCostDefs.lean`.
* The solver: `gsolveB`. The fold's second tick: the rationals `w_a`, `w_a/L`, `w_a/L + 1/2` and `opX` of the
  integers (as `Ctx.foldX`). `largeC`'s comparison: an a-priori bound `largeQX` from the model pairings for the
  coordinates, their squares and the prefix sums of `Σ λ²` (by the `DenB` closure argument of `totAt_bits`:
  `largeQ_bitsAt`, `largeQ_bitsDt` in `EvictBitsOrcBX.lean`), `largeLX` for `256 m L²` (actual values), resp. the
  actual rationals of `Σ p_a w_a`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### Sizes -/

/-- Sum of the sizes `hq` of a list of rationals. -/
def lq (l : List ℚ) : ℕ := (l.map hq).sum

/-- ℓ¹ magnitude of model pairings. -/
def nrmO {J : Type} [Fintype J] (p : J → ℤ) : ℕ := ∑ j, (p j).natAbs

/-- ℓ¹ magnitude of a model matrix. -/
def nrmJ {J : Type} [Fintype J] (Gm : Matrix J J ℤ) : ℕ := ∑ i, ∑ j, (Gm i j).natAbs

/-! ### Merging and sorting -/

/-- `mergeC` with operand bound `X`. -/
def mergeXB (X : ℕ) (l₁ l₂ : List ℚ) : BC (List ℚ) := do
  btick (l₁.length + l₂.length) X
  pure (List.merge l₁ l₂ (fun a b => decide (a ≤ b)))

/-- `mergeAllC` with operand bound `X`. -/
def mergeAllXB (X : ℕ) : List (List ℚ) → BC (List ℚ)
  | [] => pure []
  | r :: rs => do
    let m ← mergeAllXB X rs
    mergeXB X r m

/-- `runsC` (comparisons of the entries of `l`). -/
def runsB (l : List ℚ) : BC (List (List ℚ)) := do
  btick l.length (lq l)
  pure (runsOf l)

/-- `sortRunsC`. -/
def sortRunsB (l : List ℚ) : BC (List ℚ) := do
  let rs ← runsB l
  mergeAllXB (lq l) rs

/-- `msortC`. -/
def msortB (l : List ℚ) : BC (List ℚ) :=
  if h : l.length < 2 then pure l
  else do
    btick l.length (lq l)
    let a ← msortB (l.take (l.length / 2))
    let b ← msortB (l.drop (l.length / 2))
    mergeXB (lq l) a b
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- `bucketAux` with operand bound `X`. -/
def bucketAuxB (X : ℕ) (rs : List (List ℚ)) : List ℕ → BC (List ℚ)
  | [] => pure []
  | b :: bs => do
    let g ← mergeAllXB X (rs.flatMap (piecesAt b))
    let rest ← bucketAuxB X rs bs
    mergeXB X g rest

/-- `bucketC`: floors, levels (`≤ B`) and fractional parts of the entries. -/
def bucketB (Xl : List ℚ) (B : ℕ) : BC (List ℚ) := do
  let rs ← runsB Xl
  btick (Xl.length + rs.length * (B + 1)) (lq Xl + lq (Xl.map frac) + B + 1)
  bucketAuxB (lq (Xl.map frac)) rs (List.range' 0 (B + 1))

/-- `dtBucketC`: residuals, keys, their levels and fractional parts. -/
def dtBucketB (Xl : List ℚ) : BC (List ℚ) := do
  let rs ← runsB Xl
  let B := (Xl.map fun x => lv (dkey x)).sum
  btick (2 * Xl.length + (rs.flatMap dtPieces).length * (B + 1))
    (lq Xl + lq (Xl.map rres) + lq (Xl.map dkey) + lq (Xl.map fun x => frac (dkey x)) + B + 1)
  bucketAuxB (lq (Xl.map fun x => frac (dkey x))) (rs.flatMap dtPieces) (List.range' 0 (B + 1))

/-- `stepDC`: runs, `−|x|`, the split run merge. -/
def stepDB (Xl : List ℚ) : BC (List ℚ) := do
  let rs ← runsB Xl
  btick Xl.length (lq Xl + lq (Xl.map negAbs))
  mergeAllXB (lq (Xl.map negAbs)) (rs.flatMap absPieces)

/-- `sortSelC`. -/
def sortSelB (l : List ℚ) : BC (List ℚ) := do
  btick l.length (lq l)
  if desc l ≤ 4 then sortRunsB l else msortB l

/-! ### The model totals -/

/-- A-priori operand bound of the `A_m` total (`totA_bits`). -/
def totAX {J : Type} [Fintype J] (m : ℕ) (p : J → ℤ) : ℕ := 2 * (4 * (m + 1) ^ 2 * (nrmO p + 1)) ^ 4

/-- A-priori operand bound of the `D_{k+2}` total (`totD_bits`). -/
def totDX {J : Type} [Fintype J] (k : ℕ) (p : J → ℤ) : ℕ := 2 * (8 * (k + 3) ^ 2 * (nrmO p + 1)) ^ 4

/-- A-priori operand bound of the `Ã_n` total (`totAt_bits`). -/
def totAtX {J : Type} [Fintype J] (n : ℕ) (p : J → ℤ) : ℕ := 2 * (4 * (n + 1) ^ 2 * (nrmO p + 1)) ^ 16

/-- A-priori operand bound of the `D̃_{k+2}` total (`totDt_bits`). -/
def totDtX {J : Type} [Fintype J] (k : ℕ) (p : J → ℤ) : ℕ := 2 * (8 * (k + 3) ^ 2 * (nrmO p + 1)) ^ 12

/-- `totAC`. -/
def totAB (m : ℕ) (p : Fin m → ℤ) : BC (Fin m → ℤ) := do
  btick (m + 1) (totAX m p)
  let lam := suffix (List.ofFn fun j => (p j : ℚ))
  let μ ← sortSelB lam
  btick (3 * m + 3) (totAX m p)
  pure fun j => ⌊dot (ωA m j) (listF lam (m + 1) - listF μ (m + 1))⌋

/-- The `D` sort: split run merge or merge sort of `−|λ|`. -/
def dSortB (k : ℕ) (p : Fin (k + 2) → ℤ) (lam : List ℚ) : BC (List ℚ) :=
  if desc lam ≤ 4 then stepDB lam else do btick (k + 2) (totDX k p); msortB (lam.map negAbs)

/-- `totDC`. -/
def totDB (k : ℕ) (p : Fin (k + 2) → ℤ) : BC (Fin (k + 2) → ℤ) := do
  btick (k + 4) (totDX k p)
  let lam := lamD_list k p
  let s ← dSortB k p lam
  btick (5 * k + 10) (totDX k p)
  let l := listF lam (k + 2)
  let sF := listF s (k + 2)
  let μ := if Even (univ.filter fun t => 0 < l t).card then sF
    else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1))))
  pure fun j => ⌊dot (ωD k j) (l - μ)⌋

/-- `atSel`. -/
def atSelB (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) : BC (List ℚ) :=
  if smallT L l (n + 1) then bucketB (List.ofFn fun t => l t / L) (∑ t, lv (l t / L))
  else msortB (List.ofFn fun t => frac (l t / L))

/-- `totAtC2`. -/
def totAtB2 (n : ℕ) (p : Option (Fin n) → ℤ) : BC (Option (Fin n) → ℤ) := do
  btick (5 * n + 8) (totAtX n p)
  let L := levAt n p
  let l := lamAt n p
  btick (3 * n + 3) (totAtX n p)
  let fr ← atSelB n L l
  btick (8 * n + 12) (totAtX n p)
  let s := (-∑ t, ⌊l t / L⌋).toNat
  let μ : Fin (n + 1) → ℚ := fun t => L * listF (rot fr (n + 1) s) (n + 1) t
  pure fun j => ⌊totAff (ωAt₀ n) (dAt n) p L (l - μ) j⌋

/-- `dtSortSmallC` (the scaling and the parity fix read the model data: bound `X`). -/
def dtSortSmallB (X : ℕ) (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) : BC (List ℚ) := do
  let S0 ← dtBucketB (List.ofFn fun t => l t / L)
  btick (2 * k + 5) X
  let S := S0.map fun y => L * (y - 1 / 2)
  pure (if Even (∑ t, round (l t / L)) then S else (-L - S.headD 0) :: S.tail)

/-- `dtSel`. -/
def dtSelB (X : ℕ) (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) : BC (List ℚ) :=
  if smallT L l (k + 3) then dtSortSmallB X k L l
  else msortB (List.ofFn fun t => -|l t - L * dtShift k L l t|)

/-- `totDtC2`. -/
def totDtB2 (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : BC (Option (Fin (k + 2)) → ℤ) := do
  btick (8 * k + 20) (totDtX k p)
  let L := levDt k p
  let l := lamOf (ωD k) (fun j => p (some j))
  let ρ : Fin (k + 2) → ℚ := fun t => l t - L * dtShift k L l t
  btick (3 * k + 6) (totDtX k p)
  let s ← dtSelB (totDtX k p) k L l
  btick (8 * k + 20) (totDtX k p)
  let sF := listF s (k + 2)
  let μ := if Even (univ.filter fun t => 0 < ρ t).card then sF
    else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1))))
  pure fun j => ⌊totAff (ωDt k) (dDt k) p L (l - μ) j⌋

/-! ### Trying the models -/

section Try

variable {J : Type} [Fintype J] [DecidableEq J]

/-- `tryModelC` (`ex`: magnitude of the extra data read by `ok`). -/
def tryModelB (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ)
    (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J) (L : List (Fin n)) (d₀ : Fin n)
    (ok : (J → Fin n) → Prop) [DecidablePred ok] (ex : ℕ) (totB : (J → ℤ) → BC (J → ℤ)) (pv : Vec n) :
    BC (Option (Vec n)) := do
  btick (12 * L.length + 12) (opX (c.cmag + L.length + nrmJ Gm + ex))
  let π : J → Fin n := fun i => L.getD (idx i) d₀
  let pos : Fin n → Option J := fun l => (L.idxOf? l).bind unidx
  if VChk c C nb Gm mnb π pos ∧ ok π then do
    let t ← totB (fun i => pv (π i))
    pure (some (extC C (fun a => ((pos a).map t).getD 0)))
  else pure none

end Try

/-- `pdModelsC`. -/
def pdModelsB (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n)) (d₀ : Fin n)
    (pv : Vec n) : BC (Option (Vec n)) := do
  btick (6 * Cl.length + 6) (opX (n + Cl.length))
  let r ← tryModelB c C nb (gramZ (aZ Cl.length)) (mnbA Cl.length) (fun i => i.val) (unFin Cl.length)
    (walkA Cl nb d₀) d₀ (fun _ => True) 0 (totAB Cl.length) pv
  match r with
  | some t => pure (some t)
  | none => do
    btick (6 * Cl.length + 6) (opX (n + Cl.length))
    tryModelB c C nb (gramZ (dZ (Cl.length - 2))) (mnbD (Cl.length - 2)) (fun i => i.val)
      (unFin (Cl.length - 2 + 2)) (walkD Cl nb d₀) d₀ (fun _ => 1 ≤ Cl.length - 2) 0 (totDB (Cl.length - 2)) pv

/-- `affModelsC2`. -/
def affModelsB2 (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n)) (d₀ : Fin n)
    (b pv : Vec n) : BC (Option (Vec n)) := do
  btick (6 * Cl.length + 6) (opX (n + Cl.length))
  let r ← tryModelB c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO (unO (Cl.length - 1))
    (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i) (nrmZ b + 2)
    (totAtB2 (Cl.length - 1)) pv
  match r with
  | some t => pure (some t)
  | none => do
    btick (6 * Cl.length + 6) (opX (n + Cl.length))
    tryModelB c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO (unO (Cl.length - 3 + 2))
      (walkDt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i) (nrmZ b + 2)
      (totDtB2 (Cl.length - 3)) pv

/-! ### The local fold, corrections, reflection -/

/-- The rounded coefficients of `foldTLC` from the solution `w` on the deleted block `F`. -/
def fLW (Cl : List (Fin n)) (d pv : Vec n) (F : List (Fin n)) (w : Fin F.length → ℚ) : Vec n := fun l =>
  match (List.finRange F.length).find? (fun a => F.get a = l) with
  | some a => roundQ (w a / ((-((Cl.map fun l => d l * pv l).sum) : ℤ) : ℚ))
  | none => 0

/-- The coefficient `cc` of `foldTLC`. -/
def ccLW (c : Ctx n) (Cl : List (Fin n)) (d pv : Vec n) (F : List (Fin n)) (w : Fin F.length → ℚ) : ℤ :=
  ((Cl.map fun l => pv l * fLW Cl d pv F w l).sum) - (-((Cl.map fun l => d l * pv l).sum)) *
    (((Cl.map fun l => (Cl.map fun m => fLW Cl d pv F w l * c.G l m * fLW Cl d pv F w m).sum).sum) / 2)

/-- Operands of the second tick of `foldTLC` (as `Ctx.foldX`). -/
def foldLX (c : Ctx n) (Cl : List (Fin n)) (d pv : Vec n) (F : List (Fin n)) (w : Fin F.length → ℚ) : ℕ :=
  opX (c.cmag + nrmL Cl pv + (-((Cl.map fun l => d l * pv l).sum)).natAbs + nrmZ (fLW Cl d pv F w) +
      (ccLW c Cl d pv F w).natAbs + nrmL Cl d) +
    ∑ a, (hq (w a) + hq (w a / ((-((Cl.map fun l => d l * pv l).sum) : ℤ) : ℚ)) +
      hq (w a / ((-((Cl.map fun l => d l * pv l).sum) : ℤ) : ℚ) + 1 / 2))

/-- `foldTLC`. -/
def foldTLB (c : Ctx n) (Cl : List (Fin n)) (d pv : Vec n) : BC (Vec n) := do
  btick (Cl.length ^ 2 + 3 * Cl.length + 3) (opX (n + nrmL Cl d))
  let F := delL c Cl d
  let k := F.length
  let w ← gsolveB k (fun a b => (c.G (F.get a) (F.get b) : ℚ)) (fun a => (pv (F.get a) : ℚ))
  btick (k * k + 2 * Cl.length ^ 2 + 10 * Cl.length + 10) (foldLX c Cl d pv F w)
  let L := -((Cl.map fun l => d l * pv l).sum)
  let f : Vec n := fun l => match (List.finRange k).find? (fun a => F.get a = l) with
    | some a => roundQ (w a / (L : ℚ))
    | none => 0
  let cc := ((Cl.map fun l => pv l * f l).sum) -
    L * (((Cl.map fun l => (Cl.map fun m => f l * c.G l m * f m).sum).sum) / 2)
  pure (L • f + cc • d)

/-- `corrL`. -/
def corrLB (c : Ctx n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) :
    ℕ → Vec n → Vec n → BC (Option (Vec n))
  | 0, _, _ => pure none
  | k + 1, W, pv => do
    btick (Cl.length + 1) (opX (n + nrmL Cl pv))
    match leastPos (fun l => 0 < pv l) Cl with
    | none => pure (some W)
    | some l => do
      btick (2 * (nb l).length + 4) (opX (c.cmag + nrmZ W + nrmL Cl pv))
      corrLB c Cl nb k (W + pv l • ev l) (updP c nb pv l)

/-- Operands of the reflection fallback `reflWL` (with its result). -/
def reflLX (c : Ctx n) (Cl : List (Fin n)) (d W pv : Vec n) (hY : ℤ) : ℕ :=
  opX (c.cmag + nrmZ W + nrmL Cl pv + nrmZ d + hY.natAbs +
    ((hY - 2 * c.h ((leastPos (fun l => 0 < pv l) Cl).getD c.y)) / (2 * (Cl.map fun l => d l * c.h l).sum)).natAbs +
    nrmZ (reflWL c Cl d W pv hY))

/-! ### The oracle -/

/-- `sortBlockCX`. -/
def sortBlockCXB (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) : BC (Option (Vec n)) := do
  btick (3 * Cl.length + 2 * (Cl.map fun l => (nb l).length).sum + 3) (opX (c.cmag + nrmZ b + nrmL Cl pv))
  match Cl with
  | [] => pure none
  | d₀ :: rest =>
    if (d₀ :: rest).all (fun l => decide (gbL c nb b l = 0)) then do
      btick (Cl.length + 1) (opX (n + nrmL Cl pv))
      if (d₀ :: rest).all (fun l => decide (pv l ≤ 0)) then pure (some W)
      else do
        btick (2 * Cl.length + 1) (opX (n + nrmZ b + nrmL Cl pv))
        if 0 < -(((d₀ :: rest).map fun l => Ctx.marks C b l * pv l).sum) then do
          let r ← affModelsB2 c C nb (d₀ :: rest) d₀ b pv
          match r with
          | some t => pure (some (W + t))
          | none => do
            let t ← foldTLB c (d₀ :: rest) (Ctx.marks C b) pv
            btick (4 * Cl.length + 2 * (Cl.map fun l => (nb l).length).sum + 4)
              (opX (c.cmag + nrmZ W + nrmZ t + nrmL Cl pv))
            corrLB c (d₀ :: rest) nb (min F.corr (96 * (rest.length + 1) ^ 2 + 1)) (W + t) (addP c nb pv t)
        else do
          btick (7 * Cl.length + 10) (reflLX c (d₀ :: rest) (Ctx.marks C b) W pv hY)
          pure (some (reflWL c (d₀ :: rest) (Ctx.marks C b) W pv hY))
    else do
      let r ← pdModelsB c C nb (d₀ :: rest) d₀ pv
      match r with
      | some t => pure (some (W + t))
      | none => corrLB c (d₀ :: rest) nb (min F.pd (4 * (rest.length + 1) ^ 2 + 1)) W pv

/-- **The step-5 oracle with operand bounds** (`sortBlockC2`). -/
def sortBlockC2B (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) : BC (Option (Vec n)) := do
  btick (2 * Cl.length + 2) (opX (n + nrmZ b + Cl.length))
  sortBlockCXB c F C b W (reorderL C b Cl) nb pv hY

/-! ### The decision of "large" -/

/-- A-priori bound of the comparison `256 m L² < Σ λ²` from the model pairings `q` (`m` nodes). -/
def largeQX {J : Type} [Fintype J] (m : ℕ) (q : J → ℤ) : ℕ := 2 * (8 * (m + 3) ^ 2 * (nrmO q + 1)) ^ 4

/-- The left side `256 m L²` of the comparison (as a rational and as an integer). -/
def largeLX (Cl : List (Fin n)) (Lz : ℤ) : ℕ :=
  hq (256 * (Cl.length : ℚ) * (Lz : ℚ) ^ 2) + 256 * Cl.length * Lz.natAbs ^ 2

/-- Operands of the fallback comparison `256 m L² < Σ_a p_a w_a`. -/
def largeWX (Cl : List (Fin n)) (Lz : ℤ) {k : ℕ} (q : Fin k → ℚ) (w : Fin k → ℚ) : ℕ :=
  largeLX Cl Lz +
    ∑ a, (hq (q a) + hq (w a) + hq (q a * w a) +
      hq (∑ a' ∈ univ.filter (fun a' : Fin k => a'.val ≤ a.val), q a' * w a'))

/-- `largeCX`. -/
def largeCXB (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) (d₀ : Fin n) : BC Bool := do
  btick (21 * Cl.length + 21) (opX (c.cmag + nrmZ b + nrmL Cl pv + Cl.length))
  if IdAt c C b Cl nb d₀ ((leastPos (fun l => Ctx.marks C b l = 1) Cl).getD c.y) then do
    btick (6 * Cl.length + 6) (largeQX Cl.length (fun i => pv (candAt nb Cl d₀ i)) +
      largeLX Cl (-((Cl.map fun l => Ctx.marks C b l * pv l).sum)))
    pure (decide (256 * (Cl.length : ℚ) * (((-((Cl.map fun l => Ctx.marks C b l * pv l).sum) : ℤ) : ℚ)) ^ 2 <
      ∑ t, (lamAt (Cl.length - 1) (fun i => pv (candAt nb Cl d₀ i)) t) ^ 2))
  else do
    btick (18 * Cl.length + 18) (opX (c.cmag + nrmZ b + Cl.length))
    if IdDt c C b Cl nb d₀ ((leastPos (fun l => Ctx.marks C b l = 1) Cl).getD c.y) then do
      btick (6 * Cl.length + 6) (largeQX Cl.length (fun i => pv (candDt nb Cl d₀ i)) +
      largeLX Cl (-((Cl.map fun l => Ctx.marks C b l * pv l).sum)))
      pure (decide (256 * (Cl.length : ℚ) * (((-((Cl.map fun l => Ctx.marks C b l * pv l).sum) : ℤ) : ℚ)) ^ 2 <
        ∑ t, (lamOf (ωD (Cl.length - 3)) (fun j => pv (candDt nb Cl d₀ (some j))) t) ^ 2))
    else do
      btick (Cl.length ^ 2 + 3 * Cl.length + 3) (opX (n + nrmZ b))
      let w ← gsolveB (delL c Cl (Ctx.marks C b)).length
        (fun a a' => (c.G ((delL c Cl (Ctx.marks C b)).get a) ((delL c Cl (Ctx.marks C b)).get a') : ℚ))
        (fun a => (pv ((delL c Cl (Ctx.marks C b)).get a) : ℚ))
      btick (Cl.length + 1) (largeWX Cl (-((Cl.map fun l => Ctx.marks C b l * pv l).sum))
        (fun a => (pv ((delL c Cl (Ctx.marks C b)).get a) : ℚ)) w)
      pure (decide (256 * (Cl.length : ℚ) * (((-((Cl.map fun l => Ctx.marks C b l * pv l).sum) : ℤ) : ℚ)) ^ 2 <
        ∑ a : Fin (delL c Cl (Ctx.marks C b)).length, (pv ((delL c Cl (Ctx.marks C b)).get a) : ℚ) * w a))

/-- **The decision of "large" with operand bounds** (`largeC`). -/
def largeCB (c : Ctx n) (C : Finset (Fin n)) (b _W : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) : BC Bool := do
  btick (2 * Cl.length + 2) (opX (n + nrmZ b + Cl.length))
  largeCXB c C b (reorderL C b Cl) nb pv ((reorderL C b Cl).headD c.y)

end QuiverMutation.SimpleDesc.EvictSort5
