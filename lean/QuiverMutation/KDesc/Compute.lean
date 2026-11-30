import QuiverMutation.KDesc.Kernel

/-!
# Kernel-vector descent, part 3: the computable layer (BLUEPRINT-K, milestone K3)

See `docs/kernel-descent/BLUEPRINT-K.md`, §2.6, §5.3 and §7 (performance). All data are computable
definitions (no `Classical.choose`, no `Fintype.equivFin`).

* Greedy descent: `firstDesc` (least descent index), `descend` (fuel-bounded specification loop),
  `descend_spec`, `descend_smul`.
* Materialized states: `CSt` (a matrix and a vector stored as `Vector`s, i.e. data, not closures),
  `cdescend` (the loop actually run; re-materializes after every step), `toSt_cdescend`.
* Kernel vector: `detN` (Laplace expansion, `detN_eq : detN m A = A.det`), `adjEntry`
  (`adjEntry_eq : adjEntry B j i = adjugate B j i`), `kerCol` (first nonzero column of `adj B`), `posKer`
  (the sign-normalized column if it is a positive kernel vector), with `kerCol_some`, `kerCol_none`,
  `posKer_sound`, `posKer_complete`.
* The procedure: `kdSourceV`, `kdSource` (materializes its input first), `kdMem`, `kdDecide` (brute force
  over permutations), with the unfolding lemmas `kdSource_eq_some`, `kdMem_eq_true_iff`,
  `kdDecide_eq_true_iff`.

**Performance note (§7 of the blueprint).** A matrix produced by `mutate`/`transport` is a closure over its
predecessor, so after `L` steps an entry costs about `3^L` evaluations; helper definitions returning `Mat n`
do not memoize (they are eta-expanded). Therefore the loop state is `CSt` (data), rebuilt by `CSt.ofSt`
(a strict argument) after each step, and `kdSource` materializes its input with `matOf`. Do not "simplify"
these definitions; `KDesc/ComputeTests.lean` guards the running time.
-/

namespace KDesc

open QuiverMutation Matrix Tang

variable {n : ℕ}

/-! ### Greedy descent -/

instance {ι : Type*} [Fintype ι] (s : St ι) (k : ι) : Decidable (IsDesc s k) := by
  unfold IsDesc; infer_instance

/-- The least descent index of `s`, if any. -/
def firstDesc (s : St (Fin n)) : Option (Fin n) :=
  (List.finRange n).find? (fun k => decide (IsDesc s k))

/-- Greedy descent with fuel `f` (specification-level loop on `St`). -/
def descend : ℕ → St (Fin n) → St (Fin n)
  | 0, s => s
  | f + 1, s => match firstDesc s with
    | none => s
    | some k => descend f (s.mut k)

lemma firstDesc_some {s : St (Fin n)} {k : Fin n} (h : firstDesc s = some k) : IsDesc s k := by
  have := List.find?_some h
  simpa using this

lemma firstDesc_none {s : St (Fin n)} (h : firstDesc s = none) : NoDesc allAct s := by
  intro k _ hk
  have := List.find?_eq_none.1 h k (List.mem_finRange k)
  simp [hk] at this

lemma firstDesc_eq_none_iff (s : St (Fin n)) : firstDesc s = none ↔ NoDesc allAct s := by
  refine ⟨firstDesc_none, fun h => ?_⟩
  rw [firstDesc, List.find?_eq_none]
  intro k _
  simpa using h k trivial

/-- **Specification of `descend`.** The greedy run follows a descent path of length at most the fuel; if
the fuel was not exhausted, the final state has no descent. -/
theorem descend_spec : ∀ (f : ℕ) (s : St (Fin n)),
    ∃ ds, DescPath allAct ds s ∧ s.run ds = descend f s ∧ ds.length ≤ f ∧
      (ds.length < f → NoDesc allAct (descend f s))
  | 0, s => ⟨[], trivial, rfl, le_rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | f + 1, s => by
    cases h : firstDesc s with
    | none =>
      refine ⟨[], trivial, ?_, Nat.zero_le _, fun _ => ?_⟩
      · simp [descend, h]
      · simp only [descend, h]; exact firstDesc_none h
    | some k =>
      obtain ⟨ds, h1, h2, h3, h4⟩ := descend_spec f (s.mut k)
      refine ⟨k :: ds, ⟨trivial, firstDesc_some h, h1⟩, ?_, ?_, fun hlt => ?_⟩
      · simp only [descend, h, St.run_cons]; exact h2
      · simp only [List.length_cons]; omega
      · simp only [descend, h]
        exact h4 (by simp only [List.length_cons] at hlt; omega)

/-- The least descent index is invariant under positive scaling. -/
lemma firstDesc_smul {c : ℤ} (hc : 0 < c) (s : St (Fin n)) : firstDesc (s.smul c) = firstDesc s := by
  unfold firstDesc
  congr 1
  funext k
  exact decide_eq_decide.2 (isDesc_smul_iff hc s k)

/-- Greedy descent commutes with positive scaling. -/
theorem descend_smul {c : ℤ} (hc : 0 < c) :
    ∀ (f : ℕ) (s : St (Fin n)), descend f (s.smul c) = (descend f s).smul c
  | 0, _ => rfl
  | f + 1, s => by
    simp only [descend, firstDesc_smul hc s]
    cases firstDesc s with
    | none => rfl
    | some k => simp only [St.mut_smul]; exact descend_smul hc f (s.mut k)

/-! ### Materialized states -/

lemma vget_ofFn {α : Type*} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]; rfl

/-- A state stored as data. -/
structure CSt (n : ℕ) where
  /-- The matrix, row by row. -/
  B : Vector (Vector ℤ n) n
  /-- The vector. -/
  v : Vector ℤ n

/-- Read a materialized state. -/
def CSt.toSt (c : CSt n) : St (Fin n) := ⟨fun i j => (c.B.get i).get j, fun i => c.v.get i⟩

/-- Materialize a state. -/
def CSt.ofSt (s : St (Fin n)) : CSt n :=
  ⟨Vector.ofFn fun i => Vector.ofFn fun j => s.B i j, Vector.ofFn s.v⟩

@[simp] theorem CSt.toSt_ofSt (s : St (Fin n)) : (CSt.ofSt s).toSt = s := by
  cases s; simp only [CSt.toSt, CSt.ofSt, vget_ofFn]

/-- The greedy loop actually run: the state is re-materialized after every step. -/
def cdescend : ℕ → CSt n → CSt n
  | 0, c => c
  | f + 1, c => match firstDesc c.toSt with
    | none => c
    | some k => cdescend f (CSt.ofSt (c.toSt.mut k))

theorem toSt_cdescend : ∀ (f : ℕ) (c : CSt n), (cdescend f c).toSt = descend f c.toSt
  | 0, c => rfl
  | f + 1, c => by
    simp only [cdescend, descend]
    split <;> simp_all [toSt_cdescend f]

/-! ### Determinant, adjugate column, positive kernel vector -/

/-- Laplace expansion along row `0`. -/
def detN : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)

theorem detN_eq : ∀ (m : ℕ) (A : Mat m), detN m A = A.det
  | 0, A => by simp [detN]
  | m + 1, A => by
    rw [Matrix.det_succ_row_zero, detN]
    exact Finset.sum_congr rfl fun j _ => by rw [detN_eq m]

/-- `adjEntry B j i = adjugate B j i` (cofactor with row `i` replaced by `e_j`). -/
def adjEntry (B : Mat n) (j i : Fin n) : ℤ := detN n (B.updateRow i (Pi.single j 1))

theorem adjEntry_eq (B : Mat n) (j i : Fin n) : adjEntry B j i = adjugate B j i := by
  rw [adjEntry, detN_eq, adjugate_apply]

/-- The first nonzero column of `adj B`, if any. -/
def kerCol (B : Mat n) : Option (Vector ℤ n) :=
  (List.finRange n).findSome? fun i =>
    if ∃ j, adjEntry B j i ≠ 0 then some (Vector.ofFn fun j => adjEntry B j i) else none

theorem kerCol_some {B : Mat n} {c : Vector ℤ n} (h : kerCol B = some c) :
    ∃ i j, adjugate B j i ≠ 0 ∧ ∀ r, c.get r = adjugate B r i := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hi with hex
  obtain ⟨j, hj⟩ := hex
  refine ⟨i, j, by rwa [← adjEntry_eq], fun r => ?_⟩
  cases hi
  rw [vget_ofFn, adjEntry_eq]

theorem kerCol_none {B : Mat n} (h : kerCol B = none) : adjugate B = 0 := by
  rw [kerCol, List.findSome?_eq_none_iff] at h
  funext j i
  have := h i (List.mem_finRange i)
  split_ifs at this with hex
  push Not at hex
  rw [← adjEntry_eq, hex j]; rfl

/-- The sign-normalized first nonzero adjugate column, if it is a positive kernel vector. -/
def posKer (B : Mat n) : Option (Vec n) :=
  match kerCol B with
  | none => none
  | some c =>
    if (∀ i, 0 < c.get i) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => c.get i)
    else if (∀ i, c.get i < 0) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => -c.get i) else none

/-- **Soundness of `posKer`.** -/
theorem posKer_sound {B : Mat n} {p : Vec n} (h : posKer B = some p) :
    B *ᵥ p = 0 ∧ (∀ i, 0 < p i) ∧ adjugate B ≠ 0 := by
  unfold posKer at h
  split at h
  · cases h
  · rename_i c hc
    obtain ⟨i, j, hji, -⟩ := kerCol_some hc
    have hadj : adjugate B ≠ 0 := adjugate_ne_zero_iff_exists.2 ⟨j, i, hji⟩
    split_ifs at h with h1 h2
    · cases h; exact ⟨h1.2, h1.1, hadj⟩
    · cases h
      refine ⟨?_, fun r => neg_pos.2 (h2.1 r), hadj⟩
      have : (fun r => -c.get r) = -(fun r => c.get r) := rfl
      rw [this, mulVec_neg, h2.2, neg_zero]

/-- **Completeness of `posKer`.** If `adj B ≠ 0` and `B` has a positive kernel vector `w`, then `posKer`
succeeds, with a result positively proportional to `w`. -/
theorem posKer_complete {B : Mat n} (hB : adjugate B ≠ 0) {w : Vec n} (hw : B *ᵥ w = 0)
    (hpos : ∀ i, 0 < w i) :
    ∃ (p : Vec n) (a b : ℤ), posKer B = some p ∧ 0 < a ∧ 0 < b ∧ a • p = b • w := by
  cases hc : kerCol B with
  | none => exact absurd (kerCol_none hc) hB
  | some c =>
    obtain ⟨i, j, hji, hcol⟩ := kerCol_some hc
    have hw0 : w ≠ 0 := fun h0 => by have := hpos j; rw [h0] at this; exact lt_irrefl _ this
    have hdet := det_eq_zero_of_mulVec hw hw0
    have hcf : (fun r => c.get r) = fun r => adjugate B r i := funext hcol
    have hker : B *ᵥ (fun r => c.get r) = 0 := by rw [hcf]; exact mulVec_adjugate_col hdet i
    have hl := ker_line hdet hji hw
    obtain ⟨hsp, hsn⟩ := adjugate_col_sign hdet hji hw hpos
    rcases lt_or_gt_of_ne hji with hneg | hposc
    · -- negative column
      have hn : ∀ r, c.get r < 0 := fun r => by rw [hcol]; exact hsn hneg r
      have hnp : ¬ ∀ r, 0 < c.get r := fun h => lt_asymm (hn j) (h j)
      refine ⟨fun r => -c.get r, w j, -adjugate B j i, ?_, hpos j, neg_pos.2 hneg, ?_⟩
      · simp only [posKer, hc]
        rw [if_neg (fun h => hnp h.1), if_pos ⟨hn, hker⟩]
      · funext r
        have := congrFun hl r
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [hcol r]; linarith
    · -- positive column
      have hp : ∀ r, 0 < c.get r := fun r => by rw [hcol]; exact hsp hposc r
      refine ⟨fun r => c.get r, w j, adjugate B j i, ?_, hpos j, hposc, ?_⟩
      · simp only [posKer, hc]
        rw [if_pos ⟨hp, hker⟩]
      · funext r
        have := congrFun hl r
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [hcol r]; linarith

/-! ### The decision procedure -/

/-- Materialize a matrix as data (forces evaluation; see the performance note). -/
def matOf (B : Mat n) : Vector (Vector ℤ n) n := Vector.ofFn fun i => Vector.ofFn fun j => B i j

/-- Read a materialized matrix. -/
def ofVec (a : Vector (Vector ℤ n) n) : Mat n := fun i j => (a.get i).get j

@[simp] theorem ofVec_matOf (B : Mat n) : ofVec (matOf B) = B := by
  funext i j; simp only [ofVec, matOf, vget_ofFn]

/-- The source search on a materialized input. -/
def kdSourceV (a : Vector (Vector ℤ n) n) : Option (Mat n) :=
  let B := ofVec a
  if IsSkew B ∧ AllEven B then
    (posKer B).bind fun p =>
      let c := cdescend (∑ i, p i).toNat (CSt.ofSt ⟨B, p⟩)
      if IsStrictSource c.toSt.B c.toSt.v then some c.toSt.B else none
  else none

/-- **Greedy kernel-vector descent**: the strict source of the class of `B`, or `none`. -/
def kdSource (B : Mat n) : Option (Mat n) := kdSourceV (matOf B)

/-- Membership in the class 𝒦 (correctness: `kdMem_iff`, milestone K4). -/
def kdMem (B : Mat n) : Bool := (kdSource B).isSome

/-- **Decision procedure** for mutation equivalence on 𝒦 (correctness: `kdDecide_iff`, milestone K4):
descend both inputs and compare the sources up to simultaneous permutation (brute force). -/
def kdDecide (B B' : Mat n) : Bool :=
  match kdSource B, kdSource B' with
  | some S, some S' => decide (∃ π : Equiv.Perm (Fin n), relabel π S' = S)
  | _, _ => false

/-- **Unfolding of `kdSource`** in terms of the specification loop `descend`. -/
theorem kdSource_eq_some {B S : Mat n} :
    kdSource B = some S ↔ IsSkew B ∧ AllEven B ∧ ∃ p, posKer B = some p ∧
      IsStrictSource (descend (∑ i, p i).toNat ⟨B, p⟩).B (descend (∑ i, p i).toNat ⟨B, p⟩).v ∧
      (descend (∑ i, p i).toNat ⟨B, p⟩).B = S := by
  simp only [kdSource, kdSourceV, ofVec_matOf, toSt_cdescend, CSt.toSt_ofSt]
  split_ifs with h
  · rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨p, hp, hs⟩
      split_ifs at hs with hstrict
      cases hs
      exact ⟨h.1, h.2, p, hp, hstrict, rfl⟩
    · rintro ⟨-, -, p, hp, hstrict, rfl⟩
      exact ⟨p, hp, by rw [if_pos hstrict]⟩
  · simp only [false_iff]
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

theorem kdMem_eq_true_iff (B : Mat n) : kdMem B = true ↔ ∃ S, kdSource B = some S := by
  simp only [kdMem, Option.isSome_iff_exists]

theorem kdDecide_eq_true_iff (B B' : Mat n) :
    kdDecide B B' = true ↔ ∃ S S', kdSource B = some S ∧ kdSource B' = some S' ∧
      ∃ π : Equiv.Perm (Fin n), relabel π S' = S := by
  unfold kdDecide
  split
  · rename_i S S' h1 h2
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨S, S', h1, h2, h⟩
    · rintro ⟨T, T', e1, e2, h⟩
      rw [h1] at e1; rw [h2] at e2
      cases e1; cases e2; exact h
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨S, S', e1, e2, -⟩
    exact h S S' e1 e2

end KDesc
