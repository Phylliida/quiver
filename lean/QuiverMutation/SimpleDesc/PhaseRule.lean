import QuiverMutation.SimpleDesc.Rule
import QuiverMutation.Affine.Solve

/-!
# PHASE: the phase descent with rounded affine folds (definitions)

`docs/adjacent-descent/simple-poly/PHASE-PROOF.md` §0.2 (the rule of `PHASE-DESCENT.md`). The state is the current
Euler matrix `E` and height row `h`; a column operation `M` acts by `E ↦ Mᵀ E M`, `h ↦ h ᵥ* M`.

* **Outer iteration** (`stepPh`): the pair `(x, y)` of `choosePair` (SDESC); reject equal heights; the shorter set
  `S = {j : 2h_j ≤ H}`. If `y` pairs `≤ 0` with `S`: a *close-pair move* (pairing 1: reflection; pairing 2: SDESC's
  pair division; larger: reject). Otherwise a *call* (`callLoop`) returns the total subtraction `W` and a sign `ε`,
  and column `y` becomes `ε (e_y − W)` (one frame write).
* **Call**: the target is `e_y − W`; its pairings `Ctx.p` and signed height `Ctx.ht` are recomputed from `W`. A call
  is a sequence of **phases** (`phase`): the *sweep* fires every initially positive label of `S` once; the growth
  vector (`growLoop`, clear-at-7) tests the occupied set; components are sorted (`sortComp`: positive firings on a
  PD component, the *affine operation* `affOp` on an affine one); then labels are added one at a time
  (`enlarge`, sparse choice `chooseJ`). An indefinite enlargement ends the phase (*reset*); the call continues.
* **Height check** (`hcheck`) after every firing and every affine operation: zero rejects; a negative value rejects
  if its absolute value exceeds `H/2` and otherwise ends the call with sign `−1`; a value `≤ 31H/32` ends the call.
* **Affine operation** on an affine component `J` with marks `d`, level `−L`: for `L > 0` the *rounded fold*
  (`foldT`: solve `G_FF w = p_F` with `F = J ∖ {o}`, `d_o = 1`, round `w/L` to `f`, add
  `t = L f + (pᵀf − L·fᵀGf/2) d`, then *corrections* `corrLoop`); for `L ≤ 0` the reflection in `e_i + k d`.

Every loop has explicit fuel (`Fuel`); running out gives `outOfFuel`. All functions are computable.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ}

/-- Fuel of the inner loops: phases per call, growth increments per insertion, firings per PD sort, corrections
per fold, insertions per phase. -/
structure Fuel where
  phases : ℕ
  grow : ℕ
  pd : ℕ
  corr : ℕ
  enl : ℕ

/-- Outcome of a height check. -/
inductive HC where
  | cont : HC
  | stop : ℤ → HC
  | rej : HC

/-- **Height check** of a new signed target height `v` (call height `H`). -/
def hcheck (H v : ℤ) : HC :=
  if v = 0 then .rej
  else if v < 0 then (if H < 2 * -v then .rej else .stop (-1))
  else if 32 * v ≤ 31 * H then .stop 1 else .cont

/-- Outcome of a piece of a phase: continue with a new total `W`, end the call (`stop W ε`), end the phase at an
indefinite enlargement (`reset W A`, with the final occupied set `A`, recorded for the proofs only), reject, or run
out of fuel. -/
inductive PO (n : ℕ) where
  | cont : Vec n → PO n
  | stop : Vec n → ℤ → PO n
  | reset : Vec n → Finset (Fin n) → PO n
  | rej : PO n
  | oof : PO n

/-- Continue with `f` after `cont`. -/
def PO.bind : PO n → (Vec n → PO n) → PO n
  | .cont W, f => f W
  | .stop W ε, _ => .stop W ε
  | .reset W A, _ => .reset W A
  | .rej, _ => .rej
  | .oof, _ => .oof

/-- Outcome of the growth vector: stabilized vector, indefinite (an attempted 7), or out of fuel. -/
inductive GO (n : ℕ) where
  | ok : Vec n → GO n
  | indef : GO n
  | oof : GO n

/-- `(G b)_l`. -/
def gb (G : Mat n) (b : Vec n) (l : Fin n) : ℤ := ∑ m, G l m * b m

/-- **Growth vector** on the occupied set `A` (clear-at-7): while some `l ∈ A` has `(G b)_l < 0` (least such),
report `indef` if `b_l = 6`, else add `1` at `l`. -/
def growLoop (G : Mat n) (A : Finset (Fin n)) : ℕ → Vec n → GO n
  | 0, _ => .oof
  | k + 1, b =>
    match (List.finRange n).find? (fun l => decide (l ∈ A) && decide (gb G b l < 0)) with
    | none => .ok b
    | some l => if b l = 6 then .indef else growLoop G A k (b + ev l)

/-- One step of the component search: add the labels of `A` adjacent to `R`. -/
def reachStep (G : Mat n) (A R : Finset (Fin n)) : Finset (Fin n) :=
  R ∪ A.filter (fun l => ∃ m ∈ R, G l m ≠ 0)

/-- The connected component of `j` in `A` (`n` reach steps). -/
def comp (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : Finset (Fin n) := (reachStep G A)^[n] {j}

/-- Nearest integer (ties up). -/
def roundQ (x : ℚ) : ℤ := ⌊x + 1 / 2⌋

/-- The call context: Euler matrix, heights and target label. -/
structure Ctx (n : ℕ) where
  E : Mat n
  h : Vec n
  y : Fin n

namespace Ctx

variable (c : Ctx n)

/-- The pairing matrix `A = E + Eᵀ`. -/
def G : Mat n := symA c.E

/-- The call height `H = h_y`. -/
def H : ℤ := c.h c.y

/-- The shorter set `S = {j : 2 h_j ≤ H}`. -/
def inS (j : Fin n) : Prop := 2 * c.h j ≤ c.H

instance (j : Fin n) : Decidable (c.inS j) := by unfold inS; infer_instance

/-- Pairing of the target `e_y − W` with `e_j`. -/
def p (W : Vec n) (j : Fin n) : ℤ := c.G c.y j - ∑ l, W l * c.G l j

/-- Signed height of the target `e_y − W`. -/
def ht (W : Vec n) : ℤ := c.h c.y - c.h ⬝ᵥ W

/-- Simple firing at `i`: subtract the current pairing times `e_i`. -/
def fire (W : Vec n) (i : Fin n) : Vec n := W + c.p W i • ev i

/-- Height check of the target `e_y − W`. -/
def chk (W : Vec n) : PO n :=
  match hcheck c.H (c.ht W) with
  | .cont => .cont W
  | .stop ε => .stop W ε
  | .rej => .rej

/-- **Sweep**: fire the listed labels once each, checking heights. -/
def sweep : List (Fin n) → Vec n → PO n
  | [], W => .cont W
  | i :: l, W => (c.chk (c.fire W i)).bind (sweep l)

/-- **PD sort** of `C`: fire the least positive label of `C` until none is left. -/
def pdSort (C : Finset (Fin n)) : ℕ → Vec n → PO n
  | 0, _ => .oof
  | k + 1, W =>
    match (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with
    | none => .cont W
    | some l => (c.chk (c.fire W l)).bind (pdSort C k)

/-- **Corrections** of the fold: positive firings on `J` (no height checks) until `J` is nonpositive. -/
def corrLoop (J : Finset (Fin n)) : ℕ → Vec n → Option (Vec n)
  | 0, _ => none
  | k + 1, W =>
    match (List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < c.p W l)) with
    | none => some W
    | some l => corrLoop J k (c.fire W l)

/-- The level `L = −Σ_{l∈J} d_l p_l`. -/
def lev (J : Finset (Fin n)) (d W : Vec n) : ℤ := -∑ l ∈ J, d l * c.p W l

/-- The mark-1 node `o` of the fold (least label of `J` with `d_o = 1`; `y` if none). -/
def node1 (J : Finset (Fin n)) (d : Vec n) : Fin n :=
  ((List.finRange n).find? (fun l => decide (l ∈ J) && decide (d l = 1))).getD c.y

/-- The deleted block `F = J ∖ {o}` as an increasing list. -/
def delList (J : Finset (Fin n)) (d : Vec n) : List (Fin n) :=
  (List.finRange n).filter (fun l => decide (l ∈ J) && decide (l ≠ c.node1 J d))

/-- The rounded coefficients `f` (zero off `F`): `f_l = round(w_l / L)` with `G_FF w = p_F`. -/
def fvec (J : Finset (Fin n)) (d W : Vec n) : Vec n :=
  let F := c.delList J d
  let k := F.length
  let w := Affine.gsolve k (fun a b => (c.G (F.get a) (F.get b) : ℚ)) (fun a => (c.p W (F.get a) : ℚ))
  fun l => match (List.finRange k).find? (fun a => F.get a = l) with
    | some a => roundQ (w a / (c.lev J d W : ℚ))
    | none => 0

/-- **The translation part of the fold**: `t⁰ = L f + (pᵀf − L·fᵀGf/2) d`. -/
def foldT (J : Finset (Fin n)) (d W : Vec n) : Vec n :=
  let L := c.lev J d W
  let f := c.fvec J d W
  let cc := (∑ l ∈ J, c.p W l * f l) - L * ((∑ l ∈ J, ∑ m ∈ J, f l * c.G l m * f m) / 2)
  L • f + cc • d

/-- **Affine operation** on the affine component `J` with marks `d`: nothing if `J` is nonpositive; the rounded
fold if `L > 0`; otherwise the reflection in `β = e_i + k d`, `k = ⌊(h(Y)/2 − h_i)/g⌋`. One height check. -/
def affOp (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) : PO n :=
  if ∀ l ∈ J, c.p W l ≤ 0 then .cont W
  else if 0 < c.lev J d W then
    match c.corrLoop J fc (W + c.foldT J d W) with
    | none => .oof
    | some W' => c.chk W'
  else
    let i := ((List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < c.p W l))).getD c.y
    let g := ∑ l ∈ J, d l * c.h l
    let k := (c.ht W - 2 * c.h i) / (2 * g)
    let β := ev i + k • d
    let a := ∑ l, β l * c.p W l
    c.chk (W + a • β)

/-- The marks of a stabilized component: `b` on `C`, zero elsewhere. -/
def marks (C : Finset (Fin n)) (b : Vec n) : Vec n := fun l => if l ∈ C then b l else 0

/-- **Sort a component** `C` with stabilized growth vector `b`: affine if `G b = 0` on `C`, else PD. -/
def sortComp (F : Fuel) (C : Finset (Fin n)) (b : Vec n) (W : Vec n) : PO n :=
  if ∀ l ∈ C, gb c.G b l = 0 then c.affOp C (marks C b) F.corr W
  else c.pdSort C F.pd W

/-- Insert the listed labels into the growth vector one at a time. -/
def insertAll (F : Fuel) : List (Fin n) → Finset (Fin n) → Vec n → GO n
  | [], _, b => .ok b
  | j :: l, A, b =>
    match growLoop c.G (insert j A) F.grow (Function.update b j 1) with
    | .ok b' => insertAll F l (insert j A) b'
    | .indef => .indef
    | .oof => .oof

/-- Sort the component of each listed label (step 2). -/
def sortAll (F : Fuel) (A : Finset (Fin n)) (b : Vec n) : List (Fin n) → Vec n → PO n
  | [], W => .cont W
  | j :: l, W => (c.sortComp F (comp c.G A j) b W).bind (sortAll F A b l)

/-- Number of occupied neighbours of `j`. -/
def nbr (A : Finset (Fin n)) (j : Fin n) : ℕ := (A.filter (fun m => c.G j m ≠ 0)).card

/-- **Sparse choice**: the least positive unoccupied label of `S` with at most four occupied neighbours, else the
least positive unoccupied label of `S`. -/
def chooseJ (A : Finset (Fin n)) (W : Vec n) : Option (Fin n) :=
  match (List.finRange n).find? (fun j => decide (c.inS j) && decide (j ∉ A) && decide (0 < c.p W j) &&
      decide (c.nbr A j ≤ 4)) with
  | some j => some j
  | none => (List.finRange n).find? (fun j => decide (c.inS j) && decide (j ∉ A) && decide (0 < c.p W j))

/-- **Enlarge** (step 3): fire a chosen label, insert it, sort its component; repeat. -/
def enlarge (F : Fuel) : ℕ → Finset (Fin n) → Vec n → Vec n → PO n
  | 0, _, _, _ => .oof
  | k + 1, A, b, W =>
    match c.chooseJ A W with
    | none => .stop W 1
    | some j => (c.chk (c.fire W j)).bind fun W₁ =>
      match growLoop c.G (insert j A) F.grow (Function.update b j 1) with
      | .oof => .oof
      | .indef => .reset W₁ (insert j A)
      | .ok b' => (c.sortComp F (comp c.G (insert j A) j) b' W₁).bind (enlarge F k (insert j A) b')

/-- The initially positive labels of `S`. -/
def posList (W : Vec n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (c.inS j) && decide (0 < c.p W j))

/-- **One phase** from the total `W`. -/
def phase (F : Fuel) (W : Vec n) : PO n :=
  if c.posList W = [] then .stop W 1
  else (c.sweep (c.posList W) W).bind fun W₁ =>
    match c.insertAll F (c.posList W) ∅ 0 with
    | .oof => .oof
    | .indef => .reset W₁ (c.posList W).toFinset
    | .ok b =>
      let A := (c.posList W).toFinset
      (c.sortAll F A b (c.posList W) W₁).bind (c.enlarge F F.enl A b)

/-- Outcome of a call. -/
inductive CO (n : ℕ) where
  | ok : Vec n → ℤ → CO n
  | rej : CO n
  | oof : CO n

/-- **A call**: phases until the call ends. -/
def callLoop (F : Fuel) : ℕ → Vec n → CO n
  | 0, _ => .oof
  | k + 1, W =>
    match c.phase F W with
    | .cont W' => .ok W' 1
    | .stop W' ε => .ok W' ε
    | .reset W' _ => callLoop F k W'
    | .rej => .rej
    | .oof => .oof

end Ctx

/-- Outcome of an outer iteration. -/
inductive SO (n : ℕ) where
  | done : SO n
  | reject : SO n
  | next : Mat n → SO n
  | oof : SO n

/-- **One outer iteration of PHASE.** -/
def stepPh (F : Fuel) (E : Mat n) (h : Vec n) : SO n :=
  match choosePair E h with
  | none => .done
  | some (x, y) =>
    if h x = h y then .reject
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then .next (colOp y (ev y - ev x))
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then .reject
          else .next (pdivMat x y (h x / (h y - h x)))
        else .reject
      else
        match c.callLoop F F.phases 0 with
        | .ok W ε => .next (colOp y (ε • (ev y - W)))
        | .rej => .reject
        | .oof => .oof

/-- The outer loop with fuel. -/
def loopPh (F : Fuel) : ℕ → Mat n → Vec n → Res n
  | 0, _, _ => .outOfFuel
  | f + 1, E, h =>
    match stepPh F E h with
    | .done => .ok E h
    | .reject => .rejected
    | .next M => loopPh F f (Mᵀ * E * M) (h ᵥ* M)
    | .oof => .outOfFuel

/-- **PHASE** with fuel: reject a zero initial height, normalize signs, run the loop. -/
def descendPh (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Res n :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then .rejected
  else loopPh F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

end QuiverMutation.SimpleDesc.Phase
