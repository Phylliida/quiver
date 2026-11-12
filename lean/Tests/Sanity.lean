import QuiverMutation.Seeds
import QuiverMutation.Roots

/-! Numerical sanity checks of the conventions behind the axioms (NZ formula, Speyer–Thomas
necessity, real roots positive or negative). Run with `lake env lean Tests/Sanity.lean`.

Lean's compiler eta-expands definitions returning functions, so `Mat n`-valued code cannot be
memoized. The bulk tests therefore use explicit arrays (`AM`), and `crossCheck` verifies that the
array code agrees with the Lean definitions on all mutation sequences of length ≤ 2. -/

open QuiverMutation Matrix

abbrev AM := Array (Array ℤ)
abbrev AV := Array ℤ

def AM.get (A : AM) (i j : ℕ) : ℤ := (A[i]!)[j]!
def mkAM (n : ℕ) (f : ℕ → ℕ → ℤ) : AM := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => f i j
def toAM {n : ℕ} (M : Mat n) : AM := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => M i j
def ofAM (n : ℕ) (A : AM) : Mat n := fun i j => A.get i j
def idAM (n : ℕ) : AM := mkAM n fun i j => if i = j then 1 else 0
def mulAM (n : ℕ) (A B : AM) : AM := mkAM n fun i j => (List.range n).foldl (fun s k => s + A.get i k * B.get k j) 0
def trAM (n : ℕ) (A : AM) : AM := mkAM n fun i j => A.get j i

def amut (n k : ℕ) (B : AM) : AM := mkAM n fun i j =>
  if i = k ∨ j = k then -B.get i j
  else B.get i j + pos (B.get i k) * pos (B.get k j) - pos (-B.get i k) * pos (-B.get k j)

def amutC (n k : ℕ) (B C : AM) : AM := mkAM n fun i j =>
  if j = k then -C.get i j
  else C.get i j + pos (C.get i k) * pos (B.get k j) - pos (-C.get i k) * pos (-B.get k j)

def aseed (n : ℕ) (B0 : AM) (ks : List ℕ) : AM × AM :=
  ks.foldl (fun (t : AM × AM) k => (amut n k t.1, amutC n k t.1 t.2)) (B0, idAM n)

def acartan (n : ℕ) (B : AM) : AM := mkAM n fun i j => if i = j then 2 else -|B.get i j|
def mulAV (n : ℕ) (A : AM) (v : AV) : AV := Array.ofFn (n := n) fun i => (List.range n).foldl (fun s k => s + A.get i k * v[k]!) 0
def dotAV (n : ℕ) (v w : AV) : ℤ := (List.range n).foldl (fun s k => s + v[k]! * w[k]!) 0
def abil (n : ℕ) (S : AM) (v w : AV) : ℤ := dotAV n v (mulAV n S w)
/-- reflection matrix 1 - v (vᵀ S) -/
def areflM (n : ℕ) (S : AM) (v : AV) : AM :=
  let w := Array.ofFn (n := n) fun j => (List.range n).foldl (fun s i => s + v[i]! * S.get i j) (0 : ℤ)
  mkAM n fun i j => (if i = j then 1 else 0) - v[i]! * w[j]!
def aprod (n : ℕ) (S : AM) (vs : List AV) : AM := vs.foldl (fun M v => mulAM n M (areflM n S v)) (idAM n)
def asimple (n i : ℕ) : AV := Array.ofFn (n := n) fun j => if j.val = i then 1 else 0
def anonneg (v : AV) : Bool := v.all (0 ≤ ·)
def anonpos (v : AV) : Bool := v.all (· ≤ 0)
def acol (n : ℕ) (C : AM) (a : ℕ) : AV := Array.ofFn (n := n) fun i => C.get i a

def ard (n : ℕ) (S : AM) : ℕ → AV → Bool
  | 0, _ => false
  | f+1, v =>
    if (List.range n).any (fun i => v == asimple n i) then true else
    let Sv := mulAV n S v
    match (List.range n).find? (fun i => decide ((0 : ℤ) < Sv[i]!)) with
    | some i => ard n S f (v.set! i (v[i]! - Sv[i]!))
    | none => false

def aIsRoot (n : ℕ) (S : AM) (v : AV) : Bool :=
  let h := v.foldl (fun s x => s + x.natAbs) 0
  if anonneg v then ard n S (h+1) v else if anonpos v then ard n S (h+1) (v.map (- ·)) else false

/-- 0 ok; 1 NZ fails; 2 non-root or not sign-coherent; 3 same-sign pair not obtuse;
4 no positives-first order with product Φ -/
def checkSeedA (n : ℕ) (B0 : AM) (ks : List ℕ) : ℕ :=
  let (B, C) := aseed n B0 ks
  let S := acartan n B0
  let v : ℕ → AV := acol n C
  if B != mulAM n (mulAM n (trAM n C) B0) C then 1 else
  if !((List.range n).all fun a => aIsRoot n S (v a)) then 2 else
  if !((List.range n).all fun a => (List.range n).all fun b =>
      a == b || !((anonneg (v a) && anonneg (v b)) || (anonpos (v a) && anonpos (v b))) ||
      decide (abil n S (v a) (v b) ≤ 0)) then 3 else
  let cox := aprod n S ((List.range n).map (asimple n))
  let ok := (List.range n).permutations.any fun τ =>
    let vs := τ.map v
    let posFirst := (List.range n).all fun a => (List.range n).all fun b =>
      !(decide (a < b)) || !(anonpos (vs.getD a #[]) && anonneg (vs.getD b #[]))
    posFirst && aprod n S vs == cox
  if !ok then 4 else 0

/-- Igusa–Schiffler check: for every positives-first order with product Φ, the Euler Gram matrix
is lower-triangular-zero (χ₀(v_b, v_a) = 0 for a < b). Returns 0 if ok. -/
def checkIS (n : ℕ) (B0 : AM) (ks : List ℕ) : ℕ :=
  let (_, C) := aseed n B0 ks
  let S := acartan n B0
  let U := mkAM n fun a b => if a = b then 1 else if a < b then -B0.get a b else 0
  let v : ℕ → AV := acol n C
  let cox := aprod n S ((List.range n).map (asimple n))
  let bad := (List.range n).permutations.any fun τ =>
    let vs := τ.map v
    aprod n S vs == cox &&
      !((List.range n).all fun a => (List.range n).all fun b =>
        !(decide (a < b)) || abil n U (vs.getD b #[]) (vs.getD a #[]) == 0)
  if bad then 1 else 0

def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

def randSeq (n len seed : ℕ) : List ℕ :=
  ((List.range len).foldl (fun (acc : List ℕ × ℕ) _ =>
    let s := lcg acc.2; (acc.1 ++ [(s / 65536) % n], s)) ([], seed)).1

def mkUpperA (n : ℕ) (w : List ℤ) : AM := mkAM n fun i j =>
  let idx (a b : ℕ) : ℕ := (List.range a).foldl (fun s k => s + (n - 1 - k)) 0 + (b - a - 1)
  if i < j then w.getD (idx i j) 0 else if j < i then -(w.getD (idx j i) 0) else 0

/-- (number of trials, failures as (code, sequence)) -/
def runTests (n : ℕ) (w : List ℤ) (trials len : ℕ) : ℕ × List (ℕ × List ℕ) :=
  let B0 := mkUpperA n w
  (trials, (List.range trials).filterMap fun s =>
    let ks := randSeq n (1 + s % len) (s * 7919 + 13)
    let c := checkSeedA n B0 ks
    if c = 0 then none else some (c, ks))

/-- the array code agrees with `seedOf`, `cartan`, `coxeter` on all sequences of length ≤ 2 -/
def crossCheck (n : ℕ) (w : List ℤ) : Bool :=
  let B0 := mkUpperA n w
  let B0L : Mat n := ofAM n B0
  let seqs : List (List ℕ) := [] :: ((List.range n).map fun a => [a]) ++
    ((List.range n).flatMap fun a => (List.range n).map fun b => [a, b])
  let okSeeds := seqs.all fun ks =>
    let ksF : List (Fin n) := ks.filterMap fun k => if h : k < n then some ⟨k, h⟩ else none
    let t := seedOf B0L ksF
    let (B, C) := aseed n B0 ks
    toAM t.B == B && toAM t.C == C
  okSeeds && toAM (cartan B0L) == acartan n B0 &&
    toAM (coxeter B0L) == aprod n (acartan n B0) ((List.range n).map (asimple n))

#eval (aseed 4 (mkUpperA 4 [2,1,0,3,1,2]) [1,3,0,2,1]).1   -- writeup §3.3: 0 7 -110 -5 79 -379
#eval [crossCheck 4 [2,1,0,3,1,2], crossCheck 3 [2,2,2], crossCheck 3 [3,0,1], crossCheck 2 [3]]
#eval runTests 4 [2,1,0,3,1,2] 200 8
#eval runTests 3 [1,1,1] 200 10
#eval runTests 3 [2,2,2] 200 9
#eval runTests 3 [3,0,1] 200 9
#eval runTests 4 [1,0,0,1,0,1] 200 10
#eval runTests 4 [1,1,1,1,1,1] 200 8
#eval runTests 4 [2,0,1,0,3,1] 200 8
#eval runTests 5 [1,0,0,1,1,0,1,1,0,2] 100 7
#eval runTests 2 [3] 50 8

def runIS (n : ℕ) (w : List ℤ) (trials len : ℕ) : ℕ × List (List ℕ) :=
  let B0 := mkUpperA n w
  (trials, (List.range trials).filterMap fun s =>
    let ks := randSeq n (1 + s % len) (s * 7919 + 13)
    if checkIS n B0 ks = 0 then none else some ks)

-- Igusa–Schiffler: every product-Φ ordering of c-vectors has triangular Euler Gram matrix
#eval runIS 4 [2,1,0,3,1,2] 120 7
#eval runIS 3 [2,2,2] 120 8
#eval runIS 3 [3,0,1] 120 8
#eval runIS 4 [1,0,0,1,0,1] 120 8
#eval runIS 4 [2,0,1,0,3,1] 120 7
#eval runIS 5 [1,0,0,1,1,0,1,1,0,2] 60 6
