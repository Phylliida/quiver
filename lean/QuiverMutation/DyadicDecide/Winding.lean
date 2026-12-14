import QuiverMutation.SelectLambda

/-!
# Dyadic decision procedure: Python's `winding_order` and `chordless_cycle_basis` (definitions; DYAD2)

Writeup page 3 ("Winding order") and `mutation_acyclic.py`. Literal transcription (vertices `Fin (m+1)`, the BFS
root is `0`):

* `bfs`: the BFS of `winding_order`/`chordless_cycle_basis` (`par`, `order`), `depthF` the BFS depths;
* `treePath par depth a b`: Python `tree_path(a, b)` (climb the deeper end until the ends meet);
* `edgesL`: `edges` (pairs `a < b` with `B a b ≠ 0`, lexicographic), `edgeIdx` = `eidx`, `vecC` = `vec` (XOR of
  `1 << eidx`), `independent` (GF(2) elimination with pivots at the highest bits, `piv` kept sorted decreasingly);
* `findChordP` (first chord `(i, j)`, lexicographic, `j ≥ i + 2`, `(i, j) ≠ (0, k−1)`), `splitLoop` (replace the
  cycle by `h1 = cyc[i:j+1]` if the family stays independent, else by `h2 = cyc[j:] + cyc[:i+1]`; fuel `m+1`, the
  length strictly decreases), `chordlessBasis` = `chordless_cycle_basis(B)`;
* `arrowsL`, `colL` (the non-tree arrows in the order of `arrows`), `rowOf` (signed counts on the non-tree arrows
  and the target `1`/`-1`/`0`), `gaussJordan` (partial pivoting as in Python; `none` where Python raises
  `StopIteration`), `kcOf`;
* `consL` (`Y_v ≤ Y_u + N(1 − k_e) − 1`, `Y_u ≤ Y_v + N k_e − 1`, `N = n + 1`), `bfLoop` (Python's in-place
  Bellman–Ford, rounds `it = 0..n`, `None` if round `n` still changes), and the order sorted by `(Y_v mod N, v)`
  (`Sel.sortBy`).

`windingOrder B = none` iff Python returns `None` or raises (a missing pivot); `KeyError`s cannot occur (every step
of a family cycle is an edge, proved with the correctness of the construction).
-/

namespace QuiverMutation.Dyadic.Wind

open Matrix

variable {m : ℕ}

/-! ### BFS -/

/-- The BFS state: visited set (`y in par`), parents, queue, visiting order. -/
structure BState (n : ℕ) where
  seen : Finset (Fin n)
  par : Fin n → Option (Fin n)
  queue : List (Fin n)
  order : List (Fin n)

/-- `for y in range(n): if B[x][y] and y not in par: par[y] = x; q.append(y); order.append(y)`. -/
def visit {n : ℕ} (B : Mat n) (x : Fin n) (st : BState n) : BState n :=
  (List.finRange n).foldl (fun st y =>
    if B x y ≠ 0 ∧ y ∉ st.seen then
      ⟨insert y st.seen, Function.update st.par y (some x), st.queue ++ [y], st.order ++ [y]⟩
    else st) st

/-- `while q: x = q.popleft(); visit x` (fuel: every vertex is enqueued at most once). -/
def bfsLoop {n : ℕ} (B : Mat n) : ℕ → BState n → BState n
  | 0, st => st
  | f + 1, st =>
    match st.queue with
    | [] => st
    | x :: q => bfsLoop B f (visit B x { st with queue := q })

/-- The BFS from the root `0`. -/
def bfs (B : Mat (m + 1)) : BState (m + 1) := bfsLoop B (m + 1) ⟨{0}, fun _ => none, [0], [0]⟩

/-- `depth = {0: 0}; for v in order[1:]: depth[v] = depth[par[v]] + 1`. -/
def depthF {n : ℕ} (st : BState n) : Fin n → ℕ :=
  st.order.tail.foldl (fun d v => match st.par v with
    | some p => Function.update d v (d p + 1)
    | none => d) (fun _ => 0)

/-- The loop of `tree_path`, with `ra`, `rb` the reversed lists `pa`, `pb` (heads are `pa[-1]`, `pb[-1]`). -/
def treePathLoop {n : ℕ} (par : Fin n → Option (Fin n)) (depth : Fin n → ℕ) :
    ℕ → List (Fin n) → List (Fin n) → List (Fin n) × List (Fin n)
  | 0, ra, rb => (ra, rb)
  | f + 1, ra, rb =>
    match ra, rb with
    | x :: _, y :: _ =>
      if x = y then (ra, rb)
      else if depth y ≤ depth x then treePathLoop par depth f ((par x).getD x :: ra) rb
      else treePathLoop par depth f ra ((par y).getD y :: rb)
    | _, _ => (ra, rb)

/-- **`tree_path(a, b)`** `= pa + pb[-2::-1]`. -/
def treePath {n : ℕ} (par : Fin n → Option (Fin n)) (depth : Fin n → ℕ) (a b : Fin n) : List (Fin n) :=
  let p := treePathLoop par depth (2 * n) [a] [b]
  p.1.reverse ++ p.2.tail

/-! ### Edges, cycle vectors over GF(2) -/

/-- `edges`: the pairs `a < b` with `B a b ≠ 0`, lexicographic. -/
def edgesL {n : ℕ} (B : Mat n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).filterMap fun b =>
    if a < b ∧ B a b ≠ 0 then some (a, b) else none

/-- `eidx[frozenset((a, b))]`. -/
def edgeIdx {n : ℕ} (B : Mat n) (a b : Fin n) : ℕ := (edgesL B).idxOf (min a b, max a b)

/-- The steps `(cyc[i], cyc[(i+1) % k])` of a cycle. -/
def steps {n : ℕ} (cyc : List (Fin n)) : List (Fin n × Fin n) := cyc.zip (cyc.rotate 1)

/-- **`vec(cyc)`**: the XOR of `1 << eidx` over the steps. -/
def vecC {n : ℕ} (B : Mat n) (cyc : List (Fin n)) : ℕ :=
  (steps cyc).foldl (fun v e => v ^^^ (1 <<< edgeIdx B e.1 e.2)) 0

/-- Reduce `r` by the pivots, in decreasing order of the pivot bit. -/
def reduceBy (piv : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  piv.foldl (fun r pq => if r.testBit pq.1 then r ^^^ pq.2 else r) r

/-- Insert a pivot, keeping the list sorted by decreasing pivot bit. -/
def insertPiv (p q : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(p, q)]
  | (p', q') :: l => if p' < p then (p, q) :: (p', q') :: l else (p', q') :: insertPiv p q l

/-- The loop of `independent`. -/
def indepLoop : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | r :: vs, piv =>
    let r' := reduceBy piv r
    if r' = 0 then false else indepLoop vs (insertPiv (Nat.log2 r') r' piv)

/-- **`independent(vs)`** over GF(2) (`r.bit_length() - 1 = Nat.log2 r` for `r > 0`). -/
def independent (vs : List ℕ) : Bool := indepLoop vs []

/-! ### Splitting along chords -/

/-- The first chord `(i, j)` of `cyc` (lexicographic): `j ≥ i + 2`, `(i, j) ≠ (0, k − 1)`, `B cyc[i] cyc[j] ≠ 0`. -/
def findChordP (B : Mat (m + 1)) (cyc : List (Fin (m + 1))) : Option (ℕ × ℕ) :=
  let k := cyc.length
  ((List.range k).flatMap fun i => (List.range k).filterMap fun j =>
      if i + 2 ≤ j ∧ (i, j) ≠ (0, k - 1) then some (i, j) else none).find?
    fun ij => B (cyc.getD ij.1 0) (cyc.getD ij.2 0) ≠ 0

/-- The `while True` loop for the cycle `fam[idx]`. -/
def splitLoop (B : Mat (m + 1)) (idx : ℕ) :
    ℕ → List (List (Fin (m + 1))) → List ℕ → List (List (Fin (m + 1))) × List ℕ
  | 0, fam, vecs => (fam, vecs)
  | f + 1, fam, vecs =>
    let cyc := fam.getD idx []
    match findChordP B cyc with
    | none => (fam, vecs)
    | some ij =>
      let h1 := (cyc.drop ij.1).take (ij.2 - ij.1 + 1)
      let h2 := cyc.drop ij.2 ++ cyc.take (ij.1 + 1)
      let v1 := vecs.set idx (vecC B h1)
      if independent v1 then splitLoop B idx f (fam.set idx h1) v1
      else splitLoop B idx f (fam.set idx h2) (vecs.set idx (vecC B h2))

/-- `tree`: `{v, par[v]}` is a tree edge. -/
def isTreeE {n : ℕ} (par : Fin n → Option (Fin n)) (e : Fin n × Fin n) : Prop :=
  par e.1 = some e.2 ∨ par e.2 = some e.1

instance {n : ℕ} (par : Fin n → Option (Fin n)) (e : Fin n × Fin n) : Decidable (isTreeE par e) := by
  unfold isTreeE; infer_instance

/-- The fundamental cycles `tree_path(*sorted(e))` of the non-tree edges. -/
def fam0 (B : Mat (m + 1)) : List (List (Fin (m + 1))) :=
  let st := bfs B
  ((edgesL B).filter fun e => ¬ isTreeE st.par e).map fun e => treePath st.par (depthF st) e.1 e.2

/-- **`chordless_cycle_basis(B)`**. -/
def chordlessBasis (B : Mat (m + 1)) : List (List (Fin (m + 1))) :=
  ((List.range (fam0 B).length).foldl (fun fv idx => splitLoop B idx (m + 1) fv.1 fv.2)
    (fam0 B, (fam0 B).map (vecC B))).1

/-! ### The linear system, Gauss–Jordan, Bellman–Ford -/

/-- `arrows`: the pairs `(u, v)` with `B u v > 0`, lexicographic. -/
def arrowsL {n : ℕ} (B : Mat n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).filterMap fun v => if 0 < B u v then some (u, v) else none

/-- `col`: the non-tree arrows (`par.get(v) != u and par.get(u) != v`), in the order of `arrows`. -/
def colL (B : Mat (m + 1)) : List (Fin (m + 1) × Fin (m + 1)) :=
  (arrowsL B).filter fun e => (bfs B).par e.2 ≠ some e.1 ∧ (bfs B).par e.1 ≠ some e.2

/-- The target of a cycle: `1` if all steps are arrows, `-1` if all are reversed arrows, `0` otherwise. -/
def target (B : Mat (m + 1)) (cyc : List (Fin (m + 1))) : ℚ :=
  if (steps cyc).all fun e => decide (0 < B e.1 e.2) then 1
  else if (steps cyc).all fun e => decide (B e.1 e.2 < 0) then -1 else 0

/-- **The row of a cycle**: `r[col[(a, b)]] += 1` for a step along a non-tree arrow, `-= 1` against one; then the
target. -/
def rowOf (B : Mat (m + 1)) (cyc : List (Fin (m + 1))) : List ℚ :=
  let C := colL B
  ((List.range C.length).map fun c => ((steps cyc).map fun e =>
      if 0 < B e.1 e.2 ∧ e ∈ C ∧ C.idxOf e = c then (1 : ℚ)
      else if B e.1 e.2 < 0 ∧ (e.2, e.1) ∈ C ∧ C.idxOf (e.2, e.1) = c then -1 else 0).sum) ++ [target B cyc]

/-- One column of Gauss–Jordan (`none`: no pivot, Python's `StopIteration`). -/
def gjStep (k : ℕ) (rows : List (List ℚ)) (c : ℕ) : Option (List (List ℚ)) :=
  match (List.range k).find? (fun i => decide (c ≤ i) && decide ((rows.getD i []).getD c 0 ≠ 0)) with
  | none => none
  | some p =>
    let rows1 := (rows.set c (rows.getD p [])).set p (rows.getD c [])
    let rc := (rows1.getD c []).map (· / (rows1.getD c []).getD c 0)
    let rows2 := rows1.set c rc
    some ((List.range rows2.length).map fun i =>
      let ri := rows2.getD i []
      if i ≠ c ∧ ri.getD c 0 ≠ 0 then List.zipWith (fun x y => x - ri.getD c 0 * y) ri rc else ri)

/-- **Gauss–Jordan over `ℚ`** on the `k` columns. -/
def gaussJordan (k : ℕ) (rows : List (List ℚ)) : Option (List (List ℚ)) :=
  (List.range k).foldlM (gjStep k) rows

/-- `kc = [rows[c][m] for c in range(m)]`. -/
def kcOf (k : ℕ) (rows : List (List ℚ)) : List ℚ := (List.range k).map fun c => (rows.getD c []).getD k 0

/-- The difference constraints `(u, v, w)`: `Y_v ≤ Y_u + w`. -/
def consL (B : Mat (m + 1)) (kc : List ℚ) : List (Fin (m + 1) × Fin (m + 1) × ℤ) :=
  let N : ℤ := m + 2
  (arrowsL B).flatMap fun e =>
    let ke : ℤ := if e ∈ colL B then ((kc.getD ((colL B).idxOf e) 0).num) else 0
    [(e.1, e.2, N * (1 - ke) - 1), (e.2, e.1, N * ke - 1)]

/-- One in-place round of Bellman–Ford: `if Y[u] + w < Y[v]: Y[v] = Y[u] + w; changed = True`. -/
def bfPass {n : ℕ} (cons : List (Fin n × Fin n × ℤ)) (Y : Fin n → ℤ) : (Fin n → ℤ) × Bool :=
  cons.foldl (fun yc c =>
    if yc.1 c.1 + c.2.2 < yc.1 c.2.1 then (Function.update yc.1 c.2.1 (yc.1 c.1 + c.2.2), true) else yc)
    (Y, false)

/-- Rounds `it = 0, …, n`: stop when nothing changes; `None` if round `n` still changes. -/
def bfLoop {n : ℕ} (cons : List (Fin n × Fin n × ℤ)) : ℕ → ℕ → (Fin n → ℤ) → Option (Fin n → ℤ)
  | 0, _, Y => some Y
  | f + 1, it, Y =>
    let p := bfPass cons Y
    if p.2 = false then some p.1 else if it = n then none else bfLoop cons f (it + 1) p.1

/-- **`winding_order(B)`** (`B` connected, `n = m + 1` vertices). -/
def windingOrderS (B : Mat (m + 1)) : Option (Equiv.Perm (Fin (m + 1))) :=
  let k := (colL B).length
  match gaussJordan k ((chordlessBasis B).map (rowOf B)) with
  | none => none
  | some rows =>
    let kc := kcOf k rows
    if kc.all (fun x => x.den == 1) then
      match bfLoop (consL B kc) (m + 2) 0 (fun _ => 0) with
      | none => none
      | some Y => some (Sel.sortBy fun v => Y v % ((m : ℤ) + 2))
    else none

/-- `winding_order` for any size (the empty quiver never occurs: components are nonempty). -/
def windingOrder : {n : ℕ} → Mat n → Option (Equiv.Perm (Fin n))
  | 0, _ => some 1
  | _ + 1, B => windingOrderS B

end QuiverMutation.Dyadic.Wind
