import QuiverMutation.Exec.PerProgram

/-!
# A verified fast exporter: finite presentation ↦ Tang's quiver

For a finite presentation `rels : List (Word k)` and data rows `d`, `Tang.quiverOf rels d` is a
computable `Mat (NT rels)`, but evaluating one entry with the definitions recomputes, at every entry,
the list `gList rels`, the matrices `wmat` of the normals (a product of matrices-as-functions, which
takes time exponential in the word length), the maxima `Lodd` (over `mT²` pairs) and `Kstar`
(over `(2 mT)²` pairs, each calling `Lodd` again), and `mT rels` itself (inside `eT`, `idxFr`).

This file gives the same entries fast, with proofs:
* `Q4`, `w4`: `2 × 2` integer matrices as data and the matrix of a word by a fold;
  `toMat_w4 : (w4 w).toMat = wmat w`.
* `prep rels zq`: computes once `mT`, the normals (`normals`, an `Array Q4`), `Lodd` (`SF`) and
  `Kstar` (`KF`), and returns the arguments `E`, `p`, `d` of `M7` as closures over these caches
  (`EF`, `pF`, `dF`); `prep_M7 : M7 (prep …).E (prep …).p (prep …).d = M7 (ET rels) (pT rels) (rowsOf rels zq)`
  (from `ET_eq`, `Lodd_eq`, `KF_eq`, `pT_eq`, `dF_eq`).
* `eTg m`: the numbering `eT` with the number of normals `m` as a plain argument
  (`eT_eq : eT rels = eTg (mT rels)`), so decoding an index is `O(1)` arithmetic.
* `fastEntry_eq : fastEntry rels zq i j = quiverOf rels (rowsOf rels zq) i j`.
* `cand m x`: for each index `x` of `I7`, a list containing every `y` with `M7 E p d x y ≠ 0`
  (`mem_cand_of_ne`, for all `E`, `p`, `d`); it has `4 m + 5` entries for main vertices, `6` for
  gadget vertices, `≤ 8 (2 m + 4) + 4 m + 2` for frozen vertices and `4` for triangle vertices, so a
  dump costs `O(m²) = O(N)` entry evaluations instead of `N²`.
* `dump rels zq`: the list of `(i, j, b)` with `i < j` and `b = B i j ≠ 0`, row by row, sorted by `j`
  inside each row; `mem_dump` is soundness and completeness. `mem_dumpB`, `mem_dumpX`: the source
  quiver `quiverOf rels (XT rels)` and the target quiver `quiverOf rels (YT rels u)`.

The executable `group2quiver` (`Exec/Group2Quiver.lean`) streams `Prep.row` for the rows
`0, …, N-1`, i.e. exactly `dumpB rels` / `dumpX rels u` (`Prep.dump_eq_rows`). Measured
(2026-11-29, compiled): ⟨a⟩ `N = 1160` (2,944 entries, 0.1 s); ℤ/2 `N = 3380` (9,184, 0.2 s);
ℤ² `N = 5500` (15,264, 0.3 s); S₃ `N = 19100` (54,944, 0.6 s per quiver). Evaluating
`quiverOf` directly takes about 30 s per entry already for ℤ/2.
-/

namespace Exec

open WordProblem Tang QuiverMutation Matrix

/-! ## 1. `2 × 2` integer matrices as data -/

/-- The integer matrix `!![a, b; c, d]` as data; also a vector on `V4 = Fin 2 × Fin 2` (`vec`). -/
structure Q4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving Repr, DecidableEq, Inhabited

namespace Q4

/-- The matrix. -/
def toMat (x : Q4) : Matrix (Fin 2) (Fin 2) ℤ := !![x.a, x.b; x.c, x.d]

/-- The vector on `V4` (the entries of the matrix). -/
def vec (x : Q4) : V4 → ℤ := fun q => x.toMat q.1 q.2

/-- Matrix product. -/
def mul (x y : Q4) : Q4 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

/-- The identity. -/
def one : Q4 := ⟨1, 0, 0, 1⟩

/-- A vector on `V4` as data. -/
def ofVec (f : V4 → ℤ) : Q4 := ⟨f (0, 0), f (0, 1), f (1, 0), f (1, 1)⟩

theorem toMat_mul (x y : Q4) : (x.mul y).toMat = x.toMat * y.toMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem toMat_one : one.toMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, one]

theorem vec_ofVec (f : V4 → ℤ) : (ofVec f).vec = f := by
  funext q
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> rfl

end Q4

/-- The bilinear form `bil` on data. -/
def bil4 (x y : Q4) : ℤ := x.a * y.d - x.b * y.c - x.c * y.b + x.d * y.a

theorem bil_vec (x y : Q4) : Tang.bil x.vec y.vec = bil4 x y := by
  simp [Tang.bil, bil4, Q4.vec, Q4.toMat]

/-- The matrix of a letter (`gmat` or its adjugate). -/
def letter4 {k : ℕ} (q : Gen k × Bool) : Q4 :=
  let j : ℤ := q.1.idx
  if q.2 then ⟨1 + 16 * j, -64 * j ^ 2, 4, 1 - 16 * j⟩ else ⟨1 - 16 * j, 64 * j ^ 2, -4, 1 + 16 * j⟩

theorem toMat_letter4 {k : ℕ} (q : Gen k × Bool) : (letter4 q).toMat = wletter q := by
  unfold letter4 wletter
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Q4.toMat, gmat, adj2]

/-- The matrix of a word, by a fold (linear time). -/
def w4 {k : ℕ} (w : GWord k) : Q4 := w.foldr (fun q acc => (letter4 q).mul acc) Q4.one

theorem toMat_w4 {k : ℕ} (w : GWord k) : (w4 w).toMat = wmat w := by
  induction w with
  | nil => simp [w4, wmat, Q4.toMat_one]
  | cons q w ih =>
    show ((letter4 q).mul (w4 w)).toMat = _
    rw [Q4.toMat_mul, ih, toMat_letter4]
    simp [wmat]

/-! ## 2. Maxima over complete lists -/

/-- The maximum of a list of naturals (`0` for `[]`). -/
def lmax (l : List ℕ) : ℕ := l.foldr max 0

theorem le_lmax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ lmax l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    show x ≤ max y (lmax l)
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem lmax_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : lmax l ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    show max y (lmax l) ≤ B
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sup_eq_lmax {α : Type*} [Fintype α] (l : List α) (hl : ∀ x, x ∈ l) (f : α → ℕ) :
    Finset.univ.sup f = lmax (l.map f) :=
  le_antisymm (Finset.sup_le fun x _ => le_lmax (List.mem_map_of_mem (hl x)))
    (lmax_le fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
      exact Finset.le_sup (Finset.mem_univ x))

/-! ## 3. The cached arguments of `M7`, generic in the number `m` of normals -/

section Generic

variable (m : ℕ)

/-- All of `Fin m × Bool`. -/
def allKT : List (Fin m × Bool) := (List.finRange m).flatMap fun i => [(i, false), (i, true)]

theorem mem_allKT (s : Fin m × Bool) : s ∈ allKT m := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [allKT]

/-- The bound `S = max |bil (v i) (v j)|` (so `Lodd = 2 S + 3`). -/
def SF (V : Fin m → Q4) : ℕ :=
  lmax ((List.finRange m ×ˢ List.finRange m).map fun q => (bil4 (V q.1) (V q.2)).natAbs)

/-- `Dmat` with `Lodd` and the Gram matrix `A` as arguments. -/
def DF (lodd : ℤ) (A : Fin m → Fin m → ℤ) : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 = t.1 then (if s.2 = t.2 then 2 else 0)
  else (if s.2 = t.2 then -lodd + A s.1 t.1 / 2 else -lodd - A s.1 t.1 / 2)

/-- `Emat` with `Lodd` and the Gram matrix `A` as arguments. -/
def EF (lodd : ℤ) (A : Fin m → Fin m → ℤ) : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 < t.1 then -DF m lodd A s t else if t.1 < s.1 then DF m lodd A s t else 0

theorem Emat_eq_EF (v : Fin m → V4 → ℤ) : Emat v = EF m (Lodd v) (Amat v) := rfl

/-- `Kstar` by a list maximum. -/
def KF (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) : ℕ :=
  max 2 (lmax ((allKT m ×ˢ allKT m).map fun q => (E q.1 q.2).natAbs))

theorem KF_eq (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) : KF m E = Kstar E := by
  unfold KF Kstar
  rw [sup_eq_lmax (allKT m ×ˢ allKT m) fun q => List.mem_product.2 ⟨mem_allKT m _, mem_allKT m _⟩]

/-- `idxFr` with `m` as an argument. -/
def idxFrG : Fr (Fin m × Bool) V4 → ℕ
  | Sum.inl s => 2 * s.1.val + s.2.toNat
  | Sum.inr c => 2 * m + 2 * c.1.val + c.2.val

/-- `pT` with `m` and `Kstar` as arguments. -/
def pF (ks : ℕ) : Fr (Fin m × Bool) V4 → ℕ := fun f => (ks + (2 * m + 4) + 1) + idxFrG m f

/-- The data rows `fRow v z_a` with the normals `V` and the vectors `zq a` as data. -/
def dF (V : Fin m → Q4) (zq : V4 → Q4) : V4 → Fin m × Bool → ℤ :=
  fun a t => sgn t.2 * bil4 (zq a) (V t.1)

/-! ### The numbering of `I7`, with `m` as an argument -/

/-- `eKT`. -/
def eKTg : Fin m × Bool ≃ Fin (m * 2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

/-- `eFrT`. -/
def eFrTg : Fr (Fin m × Bool) V4 ≃ Fin (m * 2 + 2 * 2) :=
  (Equiv.sumCongr (eKTg m) eV4T).trans finSumFinEquiv

/-- `eKpT`. -/
def eKpTg : Kp (Fin m × Bool) ≃ Fin (m * 2 * 2) :=
  (Equiv.prodCongr (eKTg m) finTwoEquiv.symm).trans finProdFinEquiv

/-- `eGadT`. -/
def eGadTg : Gad (Fin m × Bool) V4 ≃ Fin ((m * 2 + 2 * 2) * (m * 2 + 2 * 2) * 4) :=
  (Equiv.prodCongr ((Equiv.prodCongr (eFrTg m) (eFrTg m)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

/-- `eTriT`. -/
def eTriTg : Tri (Fr (Fin m × Bool) V4) ≃ Fin ((m * 2 + 2 * 2) * (2 * 3)) :=
  (Equiv.prodCongr (eFrTg m)
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)).trans finProdFinEquiv

/-- `eT` with the number of normals as a plain argument: encoding and decoding are `O(1)`. -/
def eTg : I7 (Fin m × Bool) V4 ≃ Fin (ntOf m) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr ((Equiv.sumCongr (eKpTg m) (eGadTg m)).trans finSumFinEquiv)
      (eFrTg m)).trans finSumFinEquiv)
    (eTriTg m)).trans finSumFinEquiv

/-! ### Candidate columns -/

/-- The index type of the final quiver. -/
abbrev Ix := I7 (Fin m × Bool) V4

/-- All main-component vertices. -/
def allKp : List (Kp (Fin m × Bool)) := (allKT m).flatMap fun s => [(s, false), (s, true)]

/-- All of `V4`. -/
def allV4 : List V4 := [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- All frozen indices. -/
def allFr : List (Fr (Fin m × Bool) V4) := (allKT m).map Sum.inl ++ allV4.map Sum.inr

/-- All of `Fin 4`. -/
def allFin4 : List (Fin 4) := [0, 1, 2, 3]

/-- All of `Fin 3`. -/
def allFin3 : List (Fin 3) := [0, 1, 2]

theorem mem_allKp (a : Kp (Fin m × Bool)) : a ∈ allKp m := by
  obtain ⟨s, b⟩ := a
  have := mem_allKT m s
  cases b <;> simp only [allKp, List.mem_flatMap] <;> exact ⟨s, this, by simp⟩

theorem mem_allV4 (c : V4) : c ∈ allV4 := by
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp [allV4]

theorem mem_allFr (f : Fr (Fin m × Bool) V4) : f ∈ allFr m := by
  rcases f with s | c
  · exact List.mem_append_left _ (List.mem_map_of_mem (mem_allKT m s))
  · exact List.mem_append_right _ (List.mem_map_of_mem (mem_allV4 c))

theorem mem_allFin4 (c : Fin 4) : c ∈ allFin4 := by fin_cases c <;> simp [allFin4]

theorem mem_allFin3 (c : Fin 3) : c ∈ allFin3 := by fin_cases c <;> simp [allFin3]

/-- The gadget vertices attached to the frozen index `h`. -/
def gadsAt (h : Fr (Fin m × Bool) V4) : List (Ix m) :=
  (allFr m).flatMap fun f => allFin4.flatMap fun c =>
    [Sum.inl (Sum.inl (Sum.inr ((h, f), c))), Sum.inl (Sum.inl (Sum.inr ((f, h), c)))]

/-- The triangle vertices attached to the frozen index `h`. -/
def trisAt (h : Fr (Fin m × Bool) V4) : List (Ix m) := [Sum.inr (h, false, 0), Sum.inr (h, true, 0)]

/-- **Candidate columns** of row `x`: every `y` with `M7 E p d x y ≠ 0` is in the list. -/
def cand : Ix m → List (Ix m)
  | Sum.inl (Sum.inl (Sum.inl a)) =>
      (allKp m).map (fun b => Sum.inl (Sum.inl (Sum.inl b))) ++
        (Sum.inl (Sum.inr (Sum.inl a.1)) :: allV4.map fun c => Sum.inl (Sum.inr (Sum.inr c)))
  | Sum.inl (Sum.inl (Sum.inr g)) =>
      allFin4.map (fun c => Sum.inl (Sum.inl (Sum.inr (g.1, c)))) ++
        [Sum.inl (Sum.inr g.1.1), Sum.inl (Sum.inr g.1.2)]
  | Sum.inl (Sum.inr (Sum.inl s)) =>
      [Sum.inl (Sum.inl (Sum.inl (s, false))), Sum.inl (Sum.inl (Sum.inl (s, true)))] ++
        gadsAt m (Sum.inl s) ++ trisAt m (Sum.inl s)
  | Sum.inl (Sum.inr (Sum.inr c)) =>
      (allKp m).map (fun b => Sum.inl (Sum.inl (Sum.inl b))) ++ gadsAt m (Sum.inr c) ++
        trisAt m (Sum.inr c)
  | Sum.inr t => Sum.inl (Sum.inr t.1) :: allFin3.map fun v => Sum.inr (t.1, t.2.1, v)

theorem mem_gadsAt (h : Fr (Fin m × Bool) V4) (g : Gad (Fin m × Bool) V4) :
    (Sum.inl (Sum.inl (Sum.inr g)) : Ix m) ∈ gadsAt m h ↔ g.1.1 = h ∨ g.1.2 = h := by
  obtain ⟨⟨f1, f2⟩, c⟩ := g
  simp only [gadsAt, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
    Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨f, -, c', -, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨f2, mem_allFr m _, c, mem_allFin4 _, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · exact ⟨f1, mem_allFr m _, c, mem_allFin4 _, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩

/-- **Completeness of the candidates**: a nonzero entry `M7 E p d x y` has `y ∈ cand m x`, for all
`E`, `p`, `d` (the zero pattern of `M7` is structural). -/
theorem mem_cand_of_ne {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} {p : Fr (Fin m × Bool) V4 → ℕ}
    {d : V4 → Fin m × Bool → ℤ} {x y : Ix m} (h : M7 E p d x y ≠ 0) : y ∈ cand m x := by
  rcases x with ((a | g) | (s | c)) | t <;> rcases y with ((b | g') | (s' | c')) | t'
  all_goals simp only [M7, attach, M6s, scale, lam, M6, actBlock, frRow, mkRow, gadRow, att,
    triBlock] at h
  all_goals simp only [cand, trisAt, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, mem_gadsAt]
  all_goals (try simp_all)
  all_goals first
    | exact mem_allKp m _
    | exact Or.inl (mem_allKp m _)
    | exact mem_allV4 _
    | exact ⟨_, mem_allFin4 _, rfl⟩
    | exact ⟨_, mem_allFin3 _, rfl⟩
    | (by_contra hc; push Not at hc
       rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)] at h; exact h.2 rfl)
    | (by_contra hc; push Not at hc
       rw [if_neg hc.1, if_neg hc.2] at h; exact h.2 rfl)
    | (obtain ⟨b1, b2⟩ := b; obtain ⟨rfl, -⟩ := h; cases b2 <;> simp)
    | (obtain ⟨t1, t2, t3⟩ := t'; obtain ⟨rfl, rfl, -⟩ := h; cases t2 <;> simp)

/-! ### Rows and the sparse dump -/

/-- Row `i` of `reindex (eTg m) (eTg m) (M7 E p d)`: the triples `(i, j, b)` with `i < j` and
`b ≠ 0`, sorted by `j`. Only the candidate columns of row `i` are evaluated. -/
def rowG (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (p : Fr (Fin m × Bool) V4 → ℕ)
    (d : V4 → Fin m × Bool → ℤ) (i : ℕ) : List (ℕ × ℕ × ℤ) :=
  if h : i < ntOf m then
    let x := (eTg m).symm ⟨i, h⟩
    ((cand m x).filterMap fun y =>
      let j := (eTg m y).val
      if i < j then
        let b := M7 E p d x y
        if b ≠ 0 then some (i, j, b) else none
      else none).mergeSort fun e f => e.2.1 ≤ f.2.1
  else []

theorem mem_rowG {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} {p : Fr (Fin m × Bool) V4 → ℕ}
    {d : V4 → Fin m × Bool → ℤ} {i i' j : ℕ} {b : ℤ} :
    (i', j, b) ∈ rowG m E p d i ↔ i' = i ∧ ∃ (hi : i < ntOf m) (hj : j < ntOf m),
      i < j ∧ M7 E p d ((eTg m).symm ⟨i, hi⟩) ((eTg m).symm ⟨j, hj⟩) = b ∧ b ≠ 0 := by
  unfold rowG
  split_ifs with hi
  · rw [List.mem_mergeSort, List.mem_filterMap]
    constructor
    · rintro ⟨y, -, hy⟩
      dsimp only at hy
      split_ifs at hy with h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      refine ⟨rfl, hi, (eTg m y).2, h1, ?_, h2⟩
      simp only [Fin.eta, Equiv.symm_apply_apply]
    · rintro ⟨rfl, hi', hj, hij, hb, hb0⟩
      have hy : M7 E p d ((eTg m).symm ⟨i', hi⟩) ((eTg m).symm ⟨j, hj⟩) ≠ 0 := hb ▸ hb0
      refine ⟨(eTg m).symm ⟨j, hj⟩, mem_cand_of_ne m hy, ?_⟩
      simp only [Equiv.apply_symm_apply, hij, if_true, hb, ne_eq, hb0, not_false_eq_true]
  · simp only [List.not_mem_nil, false_iff, not_and, not_exists]
    intro _ h'
    exact absurd h' hi

/-- The sparse dump, row by row. -/
def dumpG (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (p : Fr (Fin m × Bool) V4 → ℕ)
    (d : V4 → Fin m × Bool → ℤ) : List (ℕ × ℕ × ℤ) :=
  (List.range (ntOf m)).flatMap (rowG m E p d)

theorem mem_dumpG {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} {p : Fr (Fin m × Bool) V4 → ℕ}
    {d : V4 → Fin m × Bool → ℤ} {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpG m E p d ↔ ∃ (hi : i < ntOf m) (hj : j < ntOf m),
      i < j ∧ M7 E p d ((eTg m).symm ⟨i, hi⟩) ((eTg m).symm ⟨j, hj⟩) = b ∧ b ≠ 0 := by
  simp only [dumpG, List.mem_flatMap, List.mem_range, mem_rowG]
  constructor
  · rintro ⟨i', -, rfl, h⟩
    exact h
  · rintro ⟨hi, h⟩
    exact ⟨i, hi, rfl, hi, h⟩

end Generic

/-! ## 4. The instance of a presentation -/

section Rels

variable {k : ℕ} (rels : List (WordProblem.Word k))

theorem eT_eq : eT rels = eTg (mT rels) := rfl

theorem quiverOf_apply (d : V4 → KT rels → ℤ) (i j : Fin (NT rels)) :
    quiverOf rels d i j =
      M7 (ET rels) (pT rels) d ((eTg (mT rels)).symm i) ((eTg (mT rels)).symm j) := by
  simp only [quiverOf, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- The matrices of the normals, as an array (computed once). -/
def normals : Array Q4 := ((gList rels).map w4).toArray

theorem normals_size : (normals rels).size = mT rels := by simp [normals, mT]

/-- Normal `i` (array lookup). -/
def Vr (i : Fin (mT rels)) : Q4 := (normals rels)[i.1]'(by rw [normals_size]; exact i.2)

theorem vec_Vr (i : Fin (mT rels)) : (Vr rels i).vec = vT rels i := by
  funext q
  simp only [Vr, normals, List.getElem_toArray, List.getElem_map, Q4.vec, toMat_w4, vT,
    List.get_eq_getElem]

/-- The data rows `fRow v z_a` for vectors `zq a` given as data. -/
def rowsOf (zq : V4 → Q4) : V4 → KT rels → ℤ := fun a => fRow (vT rels) (zq a).vec

/-- The cached arguments of `M7` for a presentation. -/
structure Prep where
  /-- the number of normals -/
  m : ℕ
  /-- the skew matrix `E` -/
  E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ
  /-- the frozen scales -/
  p : Fr (Fin m × Bool) V4 → ℕ
  /-- the data rows -/
  d : V4 → Fin m × Bool → ℤ

/-- **Precomputation**: `mT`, the normals, `Lodd` and `Kstar` are computed once; `E`, `p`, `d` are
closures over them. -/
def prep (zq : V4 → Q4) : Prep :=
  let m := mT rels
  let arr := normals rels
  have harr : arr.size = m := normals_size rels
  let V : Fin m → Q4 := fun i => arr[i.1]'(by rw [harr]; exact i.2)
  let lodd : ℤ := 2 * (SF m V : ℤ) + 3
  let E := EF m lodd fun i j => bil4 (V i) (V j)
  let ks := KF m E
  ⟨m, E, pF m ks, dF m V zq⟩

theorem Amat_eq : Amat (vT rels) = fun i j => bil4 (Vr rels i) (Vr rels j) := by
  funext i j
  rw [Amat, ← vec_Vr, ← vec_Vr, bil_vec]

theorem Lodd_eq : Lodd (vT rels) = 2 * (SF (mT rels) (Vr rels) : ℤ) + 3 := by
  unfold Lodd SF
  rw [sup_eq_lmax (List.finRange (mT rels) ×ˢ List.finRange (mT rels))
    fun q => List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, Amat_eq]

theorem ET_eq : ET rels = EF (mT rels) (2 * (SF (mT rels) (Vr rels) : ℤ) + 3)
    (fun i j => bil4 (Vr rels i) (Vr rels j)) := by
  rw [ET, Emat_eq_EF, Lodd_eq, Amat_eq]

theorem pT_eq : pT rels = pF (mT rels) (Kstar (ET rels)) := by
  funext f
  rcases f with s | c <;> rfl

theorem dF_eq (zq : V4 → Q4) : dF (mT rels) (Vr rels) zq = rowsOf rels zq := by
  funext a t
  simp only [dF, rowsOf, fRow, ← vec_Vr, bil_vec]

/-- **The cached arguments are the arguments of `quiverOf`.** -/
theorem prep_M7 (zq : V4 → Q4) :
    M7 (prep rels zq).E (prep rels zq).p (prep rels zq).d =
      M7 (ET rels) (pT rels) (rowsOf rels zq) := by
  show M7 (EF (mT rels) (2 * (SF (mT rels) (Vr rels) : ℤ) + 3)
      (fun i j => bil4 (Vr rels i) (Vr rels j)))
    (pF (mT rels) (KF (mT rels) (EF (mT rels) (2 * (SF (mT rels) (Vr rels) : ℤ) + 3)
      (fun i j => bil4 (Vr rels i) (Vr rels j))))) (dF (mT rels) (Vr rels) zq) = _
  rw [← ET_eq, KF_eq, ← pT_eq, dF_eq]

/-- One entry from the cached data. -/
def Prep.entry (P : Prep) (i j : Fin (ntOf P.m)) : ℤ :=
  M7 P.E P.p P.d ((eTg P.m).symm i) ((eTg P.m).symm j)

/-- Row `i` of the sparse dump. -/
def Prep.row (P : Prep) (i : ℕ) : List (ℕ × ℕ × ℤ) := rowG P.m P.E P.p P.d i

/-- The sparse dump: `(List.range N).flatMap P.row`. -/
def Prep.dump (P : Prep) : List (ℕ × ℕ × ℤ) := dumpG P.m P.E P.p P.d

/-- The dump is the concatenation of the rows `0, …, N-1` (the executable streams them). -/
theorem Prep.dump_eq_rows (P : Prep) : P.dump = (List.range (ntOf P.m)).flatMap P.row := rfl

/-- **Fast entry** of `quiverOf rels (rowsOf rels zq)`. -/
def fastEntry (zq : V4 → Q4) (i j : Fin (NT rels)) : ℤ := (prep rels zq).entry i j

theorem fastEntry_eq (zq : V4 → Q4) (i j : Fin (NT rels)) :
    fastEntry rels zq i j = quiverOf rels (rowsOf rels zq) i j := by
  rw [quiverOf_apply, ← prep_M7]
  rfl

/-- **Sparse dump** of `quiverOf rels (rowsOf rels zq)`. -/
def dump (zq : V4 → Q4) : List (ℕ × ℕ × ℤ) := (prep rels zq).dump

/-- **Soundness and completeness of the dump.** -/
theorem mem_dump (zq : V4 → Q4) {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dump rels zq ↔ ∃ (hi : i < NT rels) (hj : j < NT rels),
      i < j ∧ quiverOf rels (rowsOf rels zq) ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 := by
  unfold dump Prep.dump
  rw [mem_dumpG, prep_M7]
  simp only [quiverOf_apply]
  exact Iff.rfl

/-! ### The source and target quivers -/

/-- The vectors `e_a` (rows of `XT`). -/
def xq : V4 → Q4 := fun a => Q4.ofVec (Pi.single a 1)

/-- The vectors `L e_a` for `L = Lam W 1` (rows of `YT`, with `W = w4 (commW u)`). -/
def yq (W : Q4) : V4 → Q4 := fun a => Q4.ofVec fun q => W.toMat q.1 a.1 * adj2 1 a.2 q.2

theorem rowsOf_xq : rowsOf rels xq = XT rels := by
  funext a
  simp only [rowsOf, xq, Q4.vec_ofVec, XT]

theorem rowsOf_yq (u : WordProblem.Word k) : rowsOf rels (yq (w4 (commW u))) = YT rels u := by
  funext a
  simp only [rowsOf, yq, Q4.vec_ofVec, YT, Matrix.mulVec_single_one, Tang.LT, toMat_w4]
  rfl

/-- The sparse dump of the source quiver `B_G = quiverOf rels (XT rels)`. -/
def dumpB : List (ℕ × ℕ × ℤ) := dump rels xq

/-- The sparse dump of the target quiver `X_u = quiverOf rels (YT rels u)`. -/
def dumpX (u : WordProblem.Word k) : List (ℕ × ℕ × ℤ) := dump rels (yq (w4 (commW u)))

theorem mem_dumpB {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpB rels ↔ ∃ (hi : i < NT rels) (hj : j < NT rels),
      i < j ∧ quiverOf rels (XT rels) ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 := by
  rw [dumpB, mem_dump, rowsOf_xq]

theorem mem_dumpX (u : WordProblem.Word k) {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpX rels u ↔ ∃ (hi : i < NT rels) (hj : j < NT rels),
      i < j ∧ quiverOf rels (YT rels u) ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 := by
  rw [dumpX, mem_dump, rowsOf_yq]

theorem fastEntry_xq (i j : Fin (NT rels)) :
    fastEntry rels xq i j = quiverOf rels (XT rels) i j := by
  rw [fastEntry_eq, rowsOf_xq]

theorem fastEntry_yq (u : WordProblem.Word k) (i j : Fin (NT rels)) :
    fastEntry rels (yq (w4 (commW u))) i j = quiverOf rels (YT rels u) i j := by
  rw [fastEntry_eq, rowsOf_yq]

end Rels

end Exec
