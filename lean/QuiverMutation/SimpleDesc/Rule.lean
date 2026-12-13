import QuiverMutation.Basic
import Mathlib.Data.Matrix.Mul

/-!
# SDESC: the simple root-descent rule (definitions)

`docs/adjacent-descent/simple-poly/SDESC-PROOF.md` §0.2. The rule keeps only the **current Euler matrix** `E` and
the **current height row** `h`; a column operation `M` acts by `E ↦ Mᵀ E M`, `h ↦ h ᵥ* M`. With `A = E + Eᵀ`:

1. **Pair** (`choosePair`): among `(x, y)` with `A x y > 0` and `x` shorter (label tie), minimize `(h y, −A x y)`
   lexicographically (`better`); remaining ties: least `y`, then least `x` (first in `cands`). None: done.
2. **Eligible** (`elig`): `2 h j ≤ h y` and `A y j ≥ −K·R`, `K = 2(n+1)³ + 1` (`Kc`).
3. **Partner search** (`search`): from the least eligible neighbour `j₀` of `x`, add `e_j` while the minimum over
   eligible `j` of `(z, e_j)` is `−1` (least minimizer `≠ x`, else `x`), at most `CAP = 2(n+1)³` times (`capC`);
   accept iff `(z, e_x) = −2` and `(e_x + z, e_j) ≤ 0` for all eligible `j` (radical check).
4. **Shift size** (`shiftK`): the largest `k ≥ 0` with `2h(β_k) ≤ H` and `2(e_y, β_k) ≥ R`,
   `β_k = (k+1)e_x + k z`.
5. **Update** (`step`): pair division if `k = 0` and `R = 2`; otherwise reflect `e_y` in `β_k`, normalize the sign
   (flip guard `2|H'| ≤ H`). Rejections: zero heights, undefined division, failed flip guard.

All functions are computable (no `Classical` choices); the selections are `argBest`/`List.find?`.
-/

namespace QuiverMutation.SimpleDesc

open Matrix

variable {n : ℕ}

/-- Eligibility constant `K = 2(n+1)³ + 1`. -/
def Kc (n : ℕ) : ℤ := 2 * ((n : ℤ) + 1) ^ 3 + 1

/-- Search cap `CAP = 2(n+1)³`. -/
def capC (n : ℕ) : ℕ := 2 * (n + 1) ^ 3

/-- The two constants of the rule: eligibility constant `K` and search cap `CAP`. -/
structure Cfg where
  K : ℤ
  cap : ℕ

/-- The classification-free instance `K = 2(n+1)³ + 1`, `CAP = 2(n+1)³` (`SDESC-PROOF.md` §0.1). -/
def Cfg.free (n : ℕ) : Cfg := ⟨Kc n, capC n⟩

/-- The symmetric pairing `A = E + Eᵀ`. -/
def symA (E : Mat n) : Mat n := E + Eᵀ

/-- Unit vector `e_j`. -/
def ev (j : Fin n) : Vec n := Pi.single j 1

/-- Candidate pair `(x, y)`: positive pairing, `x` shorter, ties by label. -/
def isCand (E : Mat n) (h : Vec n) (x y : Fin n) : Bool :=
  decide (0 < symA E x y) && (decide (h x < h y) || (decide (h x = h y) && decide (x < y)))

/-- All candidate pairs, ordered by `y` and then `x`. -/
def cands (E : Mat n) (h : Vec n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun y => (List.finRange n).map fun x => (x, y)).filter
    fun p => isCand E h p.1 p.2

/-- `p` is strictly better than `q`: smaller taller height, or equal and larger pairing. -/
def better (E : Mat n) (h : Vec n) (p q : Fin n × Fin n) : Bool :=
  decide (h p.2 < h q.2) || (decide (h p.2 = h q.2) && decide (symA E q.1 q.2 < symA E p.1 p.2))

/-- The first element of a list that no other element beats. -/
def argBest (E : Mat n) (h : Vec n) : List (Fin n × Fin n) → Option (Fin n × Fin n)
  | [] => none
  | p :: l =>
    match argBest E h l with
    | none => some p
    | some q => if better E h q p then some q else some p

/-- **Step 1**: the chosen pair `(x, y)` (shorter, taller), or `none` if `A` is obtuse. -/
def choosePair (E : Mat n) (h : Vec n) : Option (Fin n × Fin n) :=
  argBest E h (cands E h)

/-- **Step 2**: eligible labels for the pair `(x, y)`. -/
def elig (κ : Cfg) (E : Mat n) (h : Vec n) (x y : Fin n) (j : Fin n) : Bool :=
  decide (2 * h j ≤ h y) && decide (-κ.K * symA E x y ≤ symA E y j)

/-- One addition of the partner search: `some (z + e_j)` if the minimum of `(z, e_j)` over eligible `j` is `−1`,
with `j` the least minimizer different from `i` (else `i`); `none` otherwise. -/
def stepZ (A : Mat n) (V : Fin n → Bool) (i : Fin n) (z : Vec n) : Option (Vec n) :=
  let p := z ᵥ* A
  if ((List.finRange n).all fun j => !V j || decide (-1 ≤ p j)) &&
      ((List.finRange n).any fun j => V j && decide (p j = -1)) then
    some (z + ev (((List.finRange n).find? fun j => V j && decide (j ≠ i) && decide (p j = -1)).getD i))
  else none

/-- The search loop, at most `k` additions. -/
def searchLoop (A : Mat n) (V : Fin n → Bool) (i : Fin n) : ℕ → Vec n → Vec n
  | 0, z => z
  | k + 1, z =>
    match stepZ A V i z with
    | some z' => searchLoop A V i k z'
    | none => z

/-- **Step 3**: the partner search for the pair `(x, y)`; `some z` on success. -/
def search (κ : Cfg) (E : Mat n) (h : Vec n) (x y : Fin n) : Option (Vec n) :=
  let A := symA E
  let V := elig κ E h x y
  if V x then
    match (List.finRange n).find? (fun j => V j && decide (j ≠ x) && decide (A x j < 0)) with
    | none => none
    | some j₀ =>
      let z := searchLoop A V x κ.cap (ev j₀)
      if decide ((z ᵥ* A) x = -2) &&
          ((List.finRange n).all fun j => !V j || decide (((z + ev x) ᵥ* A) j ≤ 0)) then some z
      else none
  else none

/-- **Step 4**: the shift size `k` for a partner `z`. -/
def shiftK (E : Mat n) (h : Vec n) (x y : Fin n) (z : Vec n) : ℤ :=
  let A := symA E
  let δ := ev x + z
  let L := -(A y ⬝ᵥ δ)
  let kh := (h y - 2 * h x) / (2 * (h ⬝ᵥ δ))
  if 0 < L then min kh (A x y / (2 * L)) else kh

/-- The matrix replacing column `y` of the identity by `c`. -/
def colOp (y : Fin n) (c : Vec n) : Mat n := (1 : Mat n).updateCol y c

/-- The pair-division matrix: columns `x, y` become `(1+j)e_x − j e_y` and `−(j+2)e_x + (j+1)e_y`. -/
def pdivMat (x y : Fin n) (j : ℤ) : Mat n := fun r s =>
  if s = x then (1 + j) * ev x r - j * ev y r
  else if s = y then -(j + 2) * ev x r + (j + 1) * ev y r
  else (1 : Mat n) r s

/-- Outcome of one step. -/
inductive Out (n : ℕ) where
  | done : Out n
  | reject : Out n
  | next : Mat n → Out n
  deriving Inhabited

/-- The shift size `k` of the pair `(x, y)` (`0` if the search fails). -/
def kOf (κ : Cfg) (E : Mat n) (h : Vec n) (x y : Fin n) : ℤ :=
  match search κ E h x y with
  | some z => shiftK E h x y z
  | none => 0

/-- The pivot root `β = (k+1)e_x + k z` (`= e_x` if the search fails). -/
def betaOf (κ : Cfg) (E : Mat n) (h : Vec n) (x y : Fin n) : Vec n :=
  (kOf κ E h x y + 1) • ev x + kOf κ E h x y • (search κ E h x y).getD 0

/-- The multiplier `a = (e_y, β)`. -/
def aOf (κ : Cfg) (E : Mat n) (h : Vec n) (x y : Fin n) : ℤ := symA E y ⬝ᵥ betaOf κ E h x y

/-- The unnormalized new height `H' = H − a·h(β)`. -/
def hNew (κ : Cfg) (E : Mat n) (h : Vec n) (x y : Fin n) : ℤ := h y - aOf κ E h x y * (h ⬝ᵥ betaOf κ E h x y)

/-- **Step 5** for the chosen pair `(x, y)`: pair division if `k = 0` and `R = 2`, else the reflection of `e_y`
in `β` with sign normalization and flip guard. -/
def stepPair (κ : Cfg) (E : Mat n) (h : Vec n) (x y : Fin n) : Out n :=
  if kOf κ E h x y = 0 ∧ symA E x y = 2 then
    if h y - h x = 0 then .reject
    else if h x - h x / (h y - h x) * (h y - h x) = 0 then .reject
    else .next (pdivMat x y (h x / (h y - h x)))
  else
    if hNew κ E h x y = 0 then .reject
    else if 0 < hNew κ E h x y then .next (colOp y (ev y - aOf κ E h x y • betaOf κ E h x y))
    else if h y < 2 * (-hNew κ E h x y) then .reject
    else .next (colOp y (-(ev y - aOf κ E h x y • betaOf κ E h x y)))

/-- **One step of SDESC**: `done`, `reject`, or `next M` with the column operation `M` (the new state is
`(Mᵀ E M, h ᵥ* M)`). -/
def step (κ : Cfg) (E : Mat n) (h : Vec n) : Out n :=
  match choosePair E h with
  | none => .done
  | some (x, y) => stepPair κ E h x y

/-- Apply a column operation to the state. -/
def act (M E : Mat n) (h : Vec n) : Mat n × Vec n := (Mᵀ * E * M, h ᵥ* M)

/-- Result of a run. -/
inductive Res (n : ℕ) where
  | ok : Mat n → Vec n → Res n
  | rejected : Res n
  | outOfFuel : Res n

/-- The loop with fuel. -/
def loop (κ : Cfg) : ℕ → Mat n → Vec n → Res n
  | 0, _, _ => .outOfFuel
  | f + 1, E, h =>
    match step κ E h with
    | .done => .ok E h
    | .reject => .rejected
    | .next M => loop κ f (Mᵀ * E * M) (h ᵥ* M)

/-- The sign normalization `diag(sign h₀ⱼ)`. -/
def signMat (h₀ : Vec n) : Mat n := Matrix.diagonal fun j => if h₀ j < 0 then -1 else 1

/-- **SDESC** with fuel: reject a zero initial height, normalize signs, run the loop. -/
def descend (κ : Cfg) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Res n :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then .rejected
  else loop κ fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

end QuiverMutation.SimpleDesc
