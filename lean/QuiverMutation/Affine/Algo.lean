import QuiverMutation.Affine.Comp

/-!
# Computable building blocks of the affine macro

Pure, exact (integer and rational) computations; they only need to be computable. Their outputs are
checked or used in a way whose soundness does not depend on them (`Macro.lean`); their efficiency is the
subject of the cost analysis.

* `solveQ`: Gauss–Jordan solution of a square rational system; `kernelVec`: a primitive integer null vector
  of a corank-1 matrix (eliminate the last coordinate).
* `gcmCheck`, `connCheck` (with `conn_of_connCheck`), `nullCheck`.
* `rootBFS`: breadth-first search over root images modulo `δ`, recording the first discrepancy (two
  roots with the same image); `shearWords`: the shear word `s_u s_{u+kδ}` and conjugates `g_j` of it
  whose functionals `d_j = k (g_j u, ·)` are independent (`indepSelect`); `shearData`.
* `powSq`: binary powering in a monoid (`powSq_eq`); `IsWordMat` and its closure properties.
* `firstPos`, `tailSort`: positive sorting with fuel (`tailSort_sound`).
-/

namespace QuiverMutation

namespace Affine

open Matrix UGFinite

set_option linter.unusedSectionVars false

/-! ### Rational Gauss–Jordan -/

/-- `r - f p`. -/
def rowSub (r p : List ℚ) (f : ℚ) : List ℚ := List.zipWith (fun a b => a - f * b) r p

/-- One column of Gauss–Jordan: pick a pivot row among `rest`, normalize it, eliminate the column. -/
def gjStep (c : ℕ) (st : List (List ℚ) × List (List ℚ)) : List (List ℚ) × List (List ℚ) :=
  match st.2.findIdx? (fun r => r.getD c 0 ≠ 0) with
  | none => (st.1 ++ [[]], st.2)
  | some i =>
    let piv := st.2.getD i []
    let pr := piv.map (· / piv.getD c 0)
    let elim := fun r : List ℚ => rowSub r pr (r.getD c 0)
    (st.1.map elim ++ [pr], (st.2.eraseIdx i).map elim)

/-- Solve `M x = rhs` for a square system (meaningful when `M` is invertible). -/
def solveQ (k : ℕ) (M : Fin k → Fin k → ℚ) (rhs : Fin k → ℚ) : Fin k → ℚ :=
  let rows := List.ofFn fun i => List.ofFn (fun j => M i j) ++ [rhs i]
  let done := ((List.range k).foldl (fun st c => gjStep c st) ([], rows)).1
  fun i => (done.getD i.val []).getD k 0

/-- A primitive integer vector proportional to a rational one, with nonnegative sum. -/
def integerize {m : ℕ} (x : Fin m → ℚ) : Fin m → ℤ :=
  let L : ℕ := (List.ofFn x).foldl (fun acc q => Nat.lcm acc q.den) 1
  let xi : Fin m → ℤ := fun a => (x a * L).num
  let g : ℕ := (List.ofFn xi).foldl (fun acc z => Nat.gcd acc z.natAbs) 0
  let xs : Fin m → ℤ := fun a => if g = 0 then xi a else xi a / g
  if (∑ a, xs a) < 0 then fun a => -xs a else xs

/-- A null vector of a corank-1 matrix whose proper principal submatrices are invertible: set the last
coordinate to `1` and solve for the others. -/
def kernelVec : (m : ℕ) → Matrix (Fin m) (Fin m) ℤ → Fin m → ℤ
  | 0, _ => fun _ => 0
  | k + 1, M =>
    let x := solveQ k (fun i j => (M i.castSucc j.castSucc : ℚ)) (fun i => -(M i.castSucc (Fin.last k) : ℚ))
    integerize (fun a : Fin (k + 1) => if h : a.val < k then x ⟨a.val, h⟩ else 1)

/-! ### Checks -/

/-- A symmetric generalized Cartan matrix. -/
def gcmCheck {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Bool :=
  decide ((∀ a, M a a = 2) ∧ (∀ a b, a ≠ b → M a b ≤ 0) ∧ ∀ a b, M a b = M b a)

lemma gcm_of_gcmCheck {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (h : gcmCheck M = true) : GCM M := by
  unfold gcmCheck at h
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  exact ⟨h1, h2, h3⟩

/-- `δ` is a positive null vector. -/
def nullCheck {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (δ : Fin m → ℤ) : Bool :=
  decide ((∀ a, 0 < δ a) ∧ ∀ a, ∑ b, M a b * δ b = 0)

/-- One round of the reachability closure. -/
def reachStep {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (R : Finset (Fin m)) : Finset (Fin m) :=
  R ∪ Finset.univ.filter fun b => ∃ a ∈ R, M a b ≠ 0

/-- Connectivity test: the closure of `{0}` after `m` rounds is everything. -/
def connCheck {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Bool :=
  match m, M with
  | 0, _ => true
  | _ + 1, M => decide ((reachStep M)^[m] {0} = Finset.univ)

lemma reach_of_mem_iterate {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (a0 : Fin m) :
    ∀ k b, b ∈ (reachStep M)^[k] {a0} → Relation.ReflTransGen (fun a b => M a b ≠ 0) a0 b := by
  intro k
  induction k with
  | zero => intro b hb; simp at hb; subst hb; exact .refl
  | succ k ih =>
    intro b hb
    rw [Function.iterate_succ_apply'] at hb
    unfold reachStep at hb
    rcases Finset.mem_union.1 hb with h | h
    · exact ih b h
    · obtain ⟨-, a, ha, hab⟩ := Finset.mem_filter.1 h
      exact (ih a ha).tail hab

lemma conn_of_connCheck {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (hG : GCM M) (h : connCheck M = true) :
    Conn M := by
  intro i j
  match m, M, hG, h, i, j with
  | 0, _, _, _, i, _ => exact i.elim0
  | k + 1, M, hG, h, i, j =>
    simp only [connCheck, decide_eq_true_eq] at h
    have hr : ∀ b, Relation.ReflTransGen (fun a b => M a b ≠ 0) 0 b := fun b =>
      reach_of_mem_iterate M 0 (k + 1) b (by rw [h]; exact Finset.mem_univ _)
    have hsymm : Symmetric (Relation.ReflTransGen (fun a b : Fin (k + 1) => M a b ≠ 0)) := by
      apply Relation.ReflTransGen.symmetric
      intro a b hab; rwa [hG.symm]
    exact (hsymm (hr i)).trans (hr j)

/-! ### Root images modulo `δ` -/

/-- A tabulated copy of a vector (so that chains of reflections are not recomputed). -/
def memoV {m : ℕ} (z : Fin m → ℤ) : Fin m → ℤ :=
  let arr := Array.ofFn z
  fun i => arr[i.val]'(by simp [arr])

lemma memoV_eq {m : ℕ} (z : Fin m → ℤ) : memoV z = z := by
  funext i; simp [memoV]

/-- A tabulated copy of a matrix. -/
def memoM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  let arr := Array.ofFn fun i => Array.ofFn (M i)
  fun i j => (arr[i.val]'(by simp [arr]))[j.val]'(by simp [arr])

lemma memoM_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : memoM M = M := by
  funext i j; simp [memoM]

/-- A search entry: the vector `z = rootW w (base)`, its word and the index of its simple base. -/
structure Ent (m : ℕ) where
  z : Fin m → ℤ
  w : List (Fin m)
  a : Fin m

/-- The image of `z` modulo `ℚδ`, as an integer vector (`δ_{i₀} z − z_{i₀} δ`). -/
def keyV {m : ℕ} (δ : Fin m → ℤ) (i0 : Fin m) (z : Fin m → ℤ) : Fin m → ℤ :=
  fun i => δ i0 * z i - z i0 * δ i

/-- Record a new entry, or a discrepancy (same image, different vector). -/
def consider {m : ℕ} (δ : Fin m → ℤ) (i0 : Fin m) (st : List (Ent m) × Option (Ent m × Ent m))
    (e : Ent m) : List (Ent m) × Option (Ent m × Ent m) :=
  match st.1.find? (fun e0 => decide (keyV δ i0 e0.z = keyV δ i0 e.z)) with
  | some e0 => (st.1, if st.2.isNone && decide (e0.z ≠ e.z) then some (e0, e) else st.2)
  | none => (st.1 ++ [e], st.2)

/-- One round of the search: expand the entry at the head. -/
def bfsStep {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (δ : Fin m → ℤ) (i0 : Fin m)
    (st : List (Ent m) × ℕ × Option (Ent m × Ent m)) : List (Ent m) × ℕ × Option (Ent m × Ent m) :=
  match st.1[st.2.1]? with
  | none => st
  | some e =>
    let r := (List.finRange m).foldl
      (fun s i => consider δ i0 s ⟨memoV (UGFinite.refl M i e.z), i :: e.w, e.a⟩) (st.1, st.2.2)
    (r.1, st.2.1 + 1, r.2)

/-- Breadth-first search from the given entries, with `fuel` rounds. -/
def bfs {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (δ : Fin m → ℤ) (i0 : Fin m) (init : List (Ent m))
    (fuel : ℕ) : List (Ent m) × Option (Ent m × Ent m) :=
  let st0 := init.foldl (consider δ i0) ([], none)
  let r := (bfsStep M δ i0)^[fuel] (st0.1, 0, st0.2)
  (r.1, r.2.2)

/-- The simple entries. -/
def simpleEnts (m : ℕ) : List (Ent m) := (List.finRange m).map fun a => ⟨UGFinite.e a, [], a⟩

/-- The bound `2 (m+1)³` on the number of root images modulo `δ` (`card_classes_le`). -/
def classBound (m : ℕ) : ℕ := 2 * (m + 1) ^ 3

/-- The reflection word of `w(e_a)`: `w a w⁻¹`. -/
def reflWord {m : ℕ} (w : List (Fin m)) (a : Fin m) : List (Fin m) := w ++ [a] ++ w.reverse

/-! ### Independent functionals -/

/-- Reduce `x` by the reduced rows (pivot index, row). -/
def reduceBy (red : List (ℕ × List ℚ)) (x : List ℚ) : List ℚ :=
  red.foldl (fun x pr => if x.getD pr.1 0 = 0 then x
    else rowSub x pr.2 (x.getD pr.1 0 / pr.2.getD pr.1 0)) x

/-- Greedy selection of independent vectors: returns the indices of the selected ones (at most `k`). -/
def indepSelect (k : ℕ) (xs : List (List ℚ)) : List ℕ :=
  ((xs.zipIdx).foldl (fun (st : List (ℕ × List ℚ) × List ℕ) xi =>
    if st.2.length ≥ k then st else
    let x := reduceBy st.1 xi.1
    match x.findIdx? (· ≠ 0) with
    | none => st
    | some pc => (st.1 ++ [(pc, x)], st.2 ++ [xi.2])) ([], [])).2

/-- The shear data: the shear words `T_j = g_j (s_u s_{u'}) g_j⁻¹` and their functionals `d_j`, `j < m − 1`. -/
structure ShearData (m : ℕ) where
  words : List (List (Fin m))
  d : List (Fin m → ℤ)
  k : ℤ

/-- The shear data from the searches (`none` if the search finds no discrepancy or too few independent
functionals). -/
def shearData {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (δ : Fin m → ℤ) (i0 : Fin m) (fuel : ℕ) :
    Option (ShearData m) :=
  match (bfs M δ i0 (simpleEnts m) fuel).2 with
  | none => none
  | some (e, e') =>
    let k : ℤ := (e'.z i0 - e.z i0) / δ i0
    let W := reflWord e.w e.a ++ reflWord e'.w e'.a
    let orbit := (bfs M δ i0 [⟨e.z, [], e.a⟩] fuel).1
    let dOf : Ent m → Fin m → ℤ := fun o i => k * Q M o.z (UGFinite.e i)
    let sel := indepSelect (m - 1) (orbit.map fun o => List.ofFn fun i => ((dOf o i : ℤ) : ℚ))
    if sel.length = m - 1 then
      some ⟨sel.map (fun j => let g := (orbit.getD j ⟨e.z, [], e.a⟩).w; g ++ W ++ g.reverse),
        sel.map (fun j => dOf (orbit.getD j ⟨e.z, [], e.a⟩)), k⟩
    else none

/-- Coefficients of a functional `z` killing `δ` in the basis `d_j`: choose `m − 1` independent columns `J`
and solve `Σ c_j d_j(J) = z(J)`. -/
def basisCoeffs {m : ℕ} (d : List (Fin m → ℤ)) (z : Fin m → ℚ) : List ℚ :=
  let k := d.length
  let cols : List (List ℚ) := (List.finRange m).map fun c => d.map fun dj => ((dj c : ℤ) : ℚ)
  let J := indepSelect k cols
  let Jf : Fin k → ℕ := fun r => J.getD r.val 0
  let entry : Fin k → Fin k → ℚ := fun r s =>
    if h : Jf r < m then (((d.getD s.val 0) ⟨Jf r, h⟩ : ℤ) : ℚ) else 0
  let rhs : Fin k → ℚ := fun r => if h : Jf r < m then z ⟨Jf r, h⟩ else 0
  List.ofFn (solveQ k entry rhs)

/-! ### Powers and word matrices -/

/-- Binary powering. -/
def powSq {M : Type*} [Monoid M] (x : M) : ℕ → M
  | 0 => 1
  | k + 1 =>
    let h := powSq x ((k + 1) / 2)
    if (k + 1) % 2 = 0 then h * h else h * h * x
  decreasing_by omega

lemma powSq_eq {M : Type*} [Monoid M] (x : M) : ∀ k, powSq x k = x ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [powSq]
    · rw [powSq]
      rw [ih _ (by omega), ← pow_add]
      split_ifs with h
      · congr 1; omega
      · rw [← pow_succ]; congr 1; omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extended matrices of words. -/
def IsWordMat (A : Matrix ι ι ℤ) (X : EMat ι) : Prop := ∃ w, mats A w = X

lemma IsWordMat.one (A : Matrix ι ι ℤ) : IsWordMat A 1 := ⟨[], rfl⟩

lemma IsWordMat.mats (A : Matrix ι ι ℤ) (w : List ι) : IsWordMat A (Affine.mats A w) := ⟨w, rfl⟩

lemma IsWordMat.mul {A : Matrix ι ι ℤ} {X Y : EMat ι} (hX : IsWordMat A X) (hY : IsWordMat A Y) :
    IsWordMat A (X * Y) := by
  obtain ⟨w, rfl⟩ := hX; obtain ⟨w', rfl⟩ := hY
  exact ⟨w ++ w', mats_append w w'⟩

lemma IsWordMat.pow {A : Matrix ι ι ℤ} {X : EMat ι} (hX : IsWordMat A X) : ∀ k, IsWordMat A (X ^ k) := by
  intro k
  induction k with
  | zero => exact IsWordMat.one A
  | succ k ih => rw [pow_succ]; exact ih.mul hX

/-! ### Positive sorting with fuel -/

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The first positive coordinate. -/
def firstPos {m : ℕ} (R : Fin m → G) : Option (Fin m) :=
  (List.finRange m).find? fun a => decide (0 < R a)

lemma firstPos_some {m : ℕ} {R : Fin m → G} {a : Fin m} (h : firstPos R = some a) : 0 < R a := by
  have := List.find?_some h
  simpa using this

lemma firstPos_none {m : ℕ} {R : Fin m → G} (h : firstPos R = none) : ∀ a, R a ≤ 0 := by
  intro a
  have := List.find?_eq_none.1 h a (List.mem_finRange a)
  simpa using this

/-- Sort to exhaustion (least positive coordinate first), accumulating the extended matrix. -/
def tailSort {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : (Fin m → G) → ℕ → EMat (Fin m) →
    Option (EMat (Fin m))
  | _, 0, _ => none
  | R, f + 1, X => match firstPos R with
    | none => some X
    | some a => tailSort M (fireG M R a) f (X * letter M a)

lemma tailSort_sound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    ∀ (f : ℕ) (R : Fin m → G) (X X' : EMat (Fin m)), tailSort M R f X = some X' →
      ∃ u, Sorted M R u ∧ X' = X * mats M u := by
  intro f
  induction f with
  | zero => intro R X X' h; simp [tailSort] at h
  | succ f ih =>
    intro R X X' h
    simp only [tailSort] at h
    rcases hR : firstPos R with _ | a
    · rw [hR] at h
      simp only [Option.some.injEq] at h
      exact ⟨[], ⟨trivial, firstPos_none hR⟩, by rw [← h, mats_nil, mul_one]⟩
    · rw [hR] at h
      obtain ⟨u, hu, rfl⟩ := ih _ _ _ h
      exact ⟨a :: u, ⟨⟨firstPos_some hR, hu.1⟩, hu.2⟩, by rw [mats_cons, mul_assoc]⟩

end Affine

end QuiverMutation
