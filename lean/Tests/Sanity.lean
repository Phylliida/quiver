import QuiverMutation.Seeds
import QuiverMutation.Roots

open QuiverMutation Matrix

/-- quick root descent for testing -/
def rd {n : ℕ} (S : Mat n) : ℕ → Vec n → Bool
  | 0, _ => false
  | f+1, v =>
    if (List.finRange n).any (fun i => decide (v = simple i)) then true else
    match (List.finRange n).find? (fun i => decide (0 < (S *ᵥ v) i)) with
    | some i => rd S f (reflMat S (simple i) *ᵥ v)
    | none => false

def isRoot {n : ℕ} (S : Mat n) (v : Vec n) : Bool :=
  let h := (List.finRange n).foldl (fun s i => s + (v i).natAbs) 0
  if decide (Nonneg v) then rd S (h+1) v else if decide (Nonpos v) then rd S (h+1) (-v) else false

def mkUpper (n : ℕ) (w : List ℤ) : Mat n := fun i j =>
  let idx (a b : ℕ) : ℕ := (List.range a).foldl (fun s k => s + (n - 1 - k)) 0 + (b - a - 1)
  if i.val < j.val then w.getD (idx i.val j.val) 0
  else if j.val < i.val then -(w.getD (idx j.val i.val) 0) else 0

/-- check NZ and ST-necessity for one seed; returns a code (0 = ok) -/
def checkSeed {n : ℕ} (B0 : Mat n) (ks : List (Fin n)) : ℕ :=
  let t := seedOf B0 ks
  let S := cartan B0
  let v : Fin n → Vec n := t.cvec
  if !(decide (t.B = t.Cᵀ * B0 * t.C)) then 1 else
  if !((List.finRange n).all fun a => isRoot S (v a)) then 2 else
  if !((List.finRange n).all fun a => (List.finRange n).all fun b =>
      decide (a = b) || !(decide (SameSign (v a) (v b))) || decide (bil S (v a) (v b) ≤ 0)) then 3 else
  -- some positives-first order with product = coxeter
  let ok := decide (∃ τ : Equiv.Perm (Fin n), ((List.finRange n).all (fun a => (List.finRange n).all fun b =>
        !(decide (a < b)) || !(decide (Nonpos (v (τ a))) && decide (Nonneg (v (τ b))))) &&
    decide (reflProd S (v ∘ τ) = coxeter B0)) = true)
  if !ok then 4 else 0

def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

def randSeq (n len seed : ℕ) (hn : 0 < n) : List (Fin n) :=
  (List.range len).foldl (fun (acc : List (Fin n) × ℕ) _ =>
    let s := lcg acc.2
    (acc.1 ++ [⟨(s / 65536) % n, Nat.mod_lt _ hn⟩], s)) ([], seed) |>.1

def runTests (n : ℕ) (hn : 0 < n) (B0 : Mat n) (trials len : ℕ) : List (ℕ × List ℕ) :=
  (List.range trials).filterMap fun s =>
    let ks := randSeq n (1 + s % len) (s * 7919 + 13) hn
    let c := checkSeed B0 ks
    if c = 0 then none else some (c, ks.map (·.val))

def B3 : Mat 4 := mkUpper 4 [2,1,0,3,1,2]
#eval (seedOf B3 [1,3,0,2,1]).B   -- expect b12..b34 = 0 7 -110 -5 79 -379
#eval runTests 4 (by norm_num) B3 60 6
#eval runTests 3 (by norm_num) (mkUpper 3 [1,1,1]) 80 8     -- A3-ish cyclic? (upper: acyclic)
#eval runTests 3 (by norm_num) (mkUpper 3 [2,2,2]) 80 8
#eval runTests 3 (by norm_num) (mkUpper 3 [3,0,1]) 80 8
#eval runTests 4 (by norm_num) (mkUpper 4 [1,0,0,1,0,1]) 80 8   -- A4
#eval runTests 4 (by norm_num) (mkUpper 4 [1,1,1,1,1,1]) 60 7
#eval runTests 2 (by norm_num) (mkUpper 2 [3]) 40 6
