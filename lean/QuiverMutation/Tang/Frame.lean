import QuiverMutation.Tang.RowOrbit

/-!
# The simultaneous orbit of four rows (Tang §3)

Milestone Q7 of `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.7.

Given reflection normals `v : Fin m → V4 → ℤ` with `FrameHyp m v`, we build the symmetric matrix
`Dmat v` on `K = Fin m × Bool` (Tang's `i±`) and prove

`frame_iff`: the rows `fRow v (e_a)` are carried simultaneously to the rows `fRow v (L e_a)` by one
row word iff `L` is a product of the reflections `refl (v i)`.

No group `W` is used. The proof replaces Tang's faithfulness argument by
* a syllable normal form (`syl`, a stack normalisation of row words),
* Tang's positivity invariant, started at the row `x₀ = −𝟙ᵀ D` and applied to the last syllable,
* an adjointness identity for row reflections (`adjoint`),
* injectivity of `fRow` (hypothesis (F4) of `FrameHyp`).
-/

namespace Tang

open QuiverMutation Matrix

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-! ### The matrices `Amat`, `Dmat`, `Emat` -/

/-- Gram matrix of the normals. -/
def Amat (i j : Fin m) : ℤ := bil (v i) (v j)

/-- An odd constant larger than `2 + |A| / 2`. -/
def Lodd : ℤ := 2 * ((Finset.univ.sup fun q : Fin m × Fin m => (Amat v q.1 q.2).natAbs : ℕ) : ℤ) + 3

/-- Tang's matrix `D` on `Fin m × Bool`. -/
def Dmat : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 = t.1 then (if s.2 = t.2 then 2 else 0)
  else (if s.2 = t.2 then -Lodd v + Amat v s.1 t.1 / 2 else -Lodd v - Amat v s.1 t.1 / 2)

/-- A skew matrix `E` with `Dof E = Dmat` (orient the blocks by the order on `Fin m`). -/
def Emat : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 < t.1 then -Dmat v s t else if t.1 < s.1 then Dmat v s t else 0

/-- The pair of letters `(i,+), (i,−)` (Tang's `c_i`). -/
def pairOf (i : Fin m) : List (Fin m × Bool) := [(i, false), (i, true)]

section DmatFacts

variable {v}

lemma Amat_comm (i j : Fin m) : Amat v i j = Amat v j i := bil_comm _ _

/-- The bound `S` with `Lodd = 2 S + 3`. -/
private def Sb (v : Fin m → V4 → ℤ) : ℤ :=
  ((Finset.univ.sup fun q : Fin m × Fin m => (Amat v q.1 q.2).natAbs : ℕ) : ℤ)

private lemma Lodd_eq : Lodd v = 2 * Sb v + 3 := rfl

private lemma abs_Amat_le (i j : Fin m) : |Amat v i j| ≤ Sb v := by
  have h : (Amat v i j).natAbs ≤ Finset.univ.sup fun q : Fin m × Fin m => (Amat v q.1 q.2).natAbs :=
    Finset.le_sup (f := fun q : Fin m × Fin m => (Amat v q.1 q.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  unfold Sb
  exact_mod_cast h

private lemma Sb_nonneg : 0 ≤ Sb v := Int.natCast_nonneg _

lemma Lodd_pos : 0 < Lodd v := by
  have := Sb_nonneg (v := v); rw [Lodd_eq]; omega

lemma Dmat_self (s : Fin m × Bool) : Dmat v s s = 2 := by simp [Dmat]

lemma Dmat_block (i : Fin m) (b c : Bool) : Dmat v (i, b) (i, c) = if b = c then 2 else 0 := by
  simp [Dmat]

lemma Dmat_mate (i : Fin m) (b : Bool) : Dmat v (i, b) (i, !b) = 0 := by
  cases b <;> simp [Dmat]

lemma Dmat_symm (s t : Fin m × Bool) : Dmat v s t = Dmat v t s := by
  unfold Dmat
  by_cases h1 : s.1 = t.1
  · simp only [h1, if_true, eq_comm (a := s.2)]
  · have h1' : t.1 ≠ s.1 := Ne.symm h1
    simp only [h1, h1', if_false, eq_comm (a := s.2), Amat_comm s.1 t.1]

variable (hv : FrameHyp m v)
include hv

lemma two_mul_half (i j : Fin m) : 2 * (Amat v i j / 2) = Amat v i j := by
  have := hv.mod4 i j; unfold Amat; omega

lemma half_odd (i j : Fin m) : Amat v i j / 2 % 2 = 1 := by
  have := hv.mod4 i j; unfold Amat; omega

lemma Amat_self (i : Fin m) : Amat v i i = 2 := hv.norm i

/-- Off-block entries are `≤ −3`. -/
lemma Dmat_off_le {s t : Fin m × Bool} (h : s.1 ≠ t.1) : Dmat v s t ≤ -3 := by
  have h2 := two_mul_half hv s.1 t.1
  have hA := abs_le.1 (abs_Amat_le (v := v) s.1 t.1)
  have hS := Sb_nonneg (v := v)
  unfold Dmat
  rw [if_neg h, Lodd_eq]
  split_ifs <;> omega

lemma Dmat_off_even {s t : Fin m × Bool} (h : s.1 ≠ t.1) : Even (Dmat v s t) := by
  have h2 := half_odd hv s.1 t.1
  unfold Dmat
  rw [if_neg h, Lodd_eq, Int.even_iff]
  split_ifs <;> omega

/-- `D(i,+) t − D(i,−) t = sgn · A`. -/
lemma Dmat_diff (i : Fin m) (t : Fin m × Bool) :
    Dmat v (i, false) t - Dmat v (i, true) t = sgn t.2 * Amat v i t.1 := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    rw [Amat_self hv]
    cases c <;> simp [Dmat]
  · have h2 := two_mul_half hv i j
    cases c <;> simp [Dmat, hij] <;> omega

omit hv in
/-- `D(i,+) t + D(i,−) t` does not depend on the sign of `t`. -/
lemma Dmat_sum (i : Fin m) (t : Fin m × Bool) :
    Dmat v (i, false) t + Dmat v (i, true) t = if i = t.1 then 2 else -2 * Lodd v := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    cases c <;> simp [Dmat]
  · cases c <;> simp [Dmat, hij] <;> ring

end DmatFacts

/-! ### `Dmat = Dof Emat` and `EHyp Emat` -/

section EHypSection

variable {v}

theorem Dmat_eq_Dof (v : Fin m → V4 → ℤ) (hv : FrameHyp m v) : Dmat v = Dof (Emat v) := by
  funext s t
  by_cases hst : s = t
  · subst hst; simp [Dmat_self]
  rw [Dof_of_ne _ hst]
  by_cases h1 : s.1 = t.1
  · have h2 : s.2 ≠ t.2 := fun h => hst (Prod.ext h1 h)
    simp [Dmat, Emat, h1, h2]
  · have hle := Dmat_off_le hv h1
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · simp only [Emat, if_pos hlt, abs_neg]
      rw [abs_of_nonpos (by omega), neg_neg]
    · simp only [Emat, if_neg (not_lt.2 hgt.le), if_pos hgt]
      rw [abs_of_nonpos (by omega), neg_neg]

private lemma exists_ne_fin (hv : FrameHyp m v) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hv.two
  exact exists_ne i

private lemma Emat_ne_zero (hv : FrameHyp m v) {s t : Fin m × Bool} (h : s.1 ≠ t.1) :
    Emat v s t ≠ 0 := by
  have hle := Dmat_off_le hv h
  unfold Emat
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [if_pos hlt]; omega
  · rw [if_neg (not_lt.2 hgt.le), if_pos hgt]; omega

private lemma abs_Emat (hv : FrameHyp m v) {s t : Fin m × Bool} (h : s.1 ≠ t.1) :
    |Emat v s t| = -Dmat v s t := by
  have := congrFun (congrFun (Dmat_eq_Dof v hv) s) t
  have hst : s ≠ t := fun e => h (congrArg Prod.fst e)
  rw [Dof_of_ne _ hst] at this
  omega

theorem ehyp_Emat (v : Fin m → V4 → ℤ) (hv : FrameHyp m v) : EHyp (Emat v) where
  skew s t := by
    unfold Emat
    rw [Dmat_symm t s]
    by_cases h1 : s.1 < t.1
    · rw [if_neg (not_lt.2 h1.le), if_pos h1, if_pos h1, neg_neg]
    · by_cases h2 : t.1 < s.1
      · rw [if_pos h2, if_neg h1, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_neg h1, if_neg h1, neg_zero]
  even s t := by
    unfold Emat
    by_cases h1 : s.1 < t.1
    · rw [if_pos h1]; exact (Dmat_off_even hv (ne_of_lt h1)).neg
    · by_cases h2 : t.1 < s.1
      · rw [if_neg h1, if_pos h2]; exact Dmat_off_even hv (ne_of_gt h2)
      · rw [if_neg h1, if_neg h2]; exact ⟨0, by simp⟩
  budget s := by
    obtain ⟨j, hj⟩ := exists_ne_fin hv s.1
    have hne : s.1 ≠ (j, false).1 := Ne.symm hj
    have h1 : |Emat v s (j, false)| ≤ ∑ t, |Emat v s t| :=
      Finset.single_le_sum (f := fun t => |Emat v s t|) (fun t _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 := abs_Emat hv hne
    have h3 := Dmat_off_le hv hne
    omega
  conn s t := by
    by_cases h : s.1 = t.1
    · right
      obtain ⟨j, hj⟩ := exists_ne_fin hv s.1
      refine ⟨(j, false), Emat_ne_zero hv (Ne.symm hj), Emat_ne_zero hv ?_⟩
      rw [← h]; exact hj
    · left; exact Emat_ne_zero hv h
  card := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := hv.two
    omega

end EHypSection

/-! ### Syllables (data) -/

/-- The letters of a syllable `(i, p)`: `(i,+)` if `p.1`, then `(i,−)` if `p.2`. -/
def sylLetters (q : Fin m × Bool × Bool) : List (Fin m × Bool) :=
  (if q.2.1 then [(q.1, false)] else []) ++ (if q.2.2 then [(q.1, true)] else [])

/-- The action of the syllable `(i, p)` on a row. -/
def sylAct (i : Fin m) (p : Bool × Bool) (x : Fin m × Bool → ℤ) : Fin m × Bool → ℤ :=
  rowAct (Dmat v) (sylLetters (i, p)) x

namespace Frame

/-- The syllable of one letter. -/
def sylBit (b : Bool) : Bool × Bool := if b then (false, true) else (true, false)

/-- Componentwise xor. -/
def sylXor (p q : Bool × Bool) : Bool × Bool := (xor p.1 q.1, xor p.2 q.2)

/-- Push a letter onto a syllable stack (head = last syllable). -/
def sylPush (s : Fin m × Bool) : List (Fin m × Bool × Bool) → List (Fin m × Bool × Bool)
  | [] => [(s.1, sylBit s.2)]
  | q :: rest =>
    if q.1 = s.1 then
      (if sylXor q.2 (sylBit s.2) = (false, false) then rest
        else (q.1, sylXor q.2 (sylBit s.2)) :: rest)
    else (s.1, sylBit s.2) :: q :: rest

/-- The syllable stack of a word (head = last syllable). -/
def sylStack (ks : List (Fin m × Bool)) : List (Fin m × Bool × Bool) :=
  ks.foldl (fun st s => sylPush s st) []

end Frame

open Frame in
/-- The syllable normal form of a row word (stack normalisation, first syllable first). -/
def syl (ks : List (Fin m × Bool)) : List (Fin m × Bool × Bool) := (sylStack ks).reverse

namespace Frame

/-! ### Rows: pairs of mates, syllables, stacks -/

variable {v}

private lemma bil_sub_left' (x x' y : V4 → ℤ) : bil (x - x') y = bil x y - bil x' y := by
  simp only [bil, Pi.sub_apply]; ring

lemma Dmat_ft (i : Fin m) : Dmat v (i, false) (i, true) = 0 := by simp [Dmat]
lemma Dmat_tf (i : Fin m) : Dmat v (i, true) (i, false) = 0 := by simp [Dmat]

lemma rowRefl_invol (s : Fin m × Bool) (y : Fin m × Bool → ℤ) :
    rowRefl (Dmat v) s (rowRefl (Dmat v) s y) = y :=
  rowRefl_rowRefl (Dmat_self s) y

lemma rowRefl_mate_comm (i : Fin m) (y : Fin m × Bool → ℤ) :
    rowRefl (Dmat v) (i, false) (rowRefl (Dmat v) (i, true) y) =
      rowRefl (Dmat v) (i, true) (rowRefl (Dmat v) (i, false) y) :=
  rowRefl_comm (Dmat_ft i) (Dmat_tf i) y

/-- Firing both mates of block `i`, closed form. -/
lemma rowAct_pairOf_apply (x : Fin m × Bool → ℤ) (i : Fin m) (t : Fin m × Bool) :
    rowAct (Dmat v) (pairOf i) x t =
      x t - Dmat v (i, false) t * x (i, false) - Dmat v (i, true) t * x (i, true) := by
  simp only [pairOf, rowAct_cons, rowAct_nil, rowRefl_apply, Dmat_ft]
  ring

/-- Closed form of a syllable (the two mates do not interact). -/
lemma sylAct_apply (i : Fin m) (p : Bool × Bool) (x : Fin m × Bool → ℤ) (t : Fin m × Bool) :
    sylAct v i p x t = x t - (if p.1 then Dmat v (i, false) t * x (i, false) else 0)
      - (if p.2 then Dmat v (i, true) t * x (i, true) else 0) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [sylAct, sylLetters, Dmat_ft]

lemma sylAct_block (i : Fin m) (p : Bool × Bool) (x : Fin m × Bool → ℤ) (b : Bool) :
    sylAct v i p x (i, b) = if cond b p.2 p.1 then -x (i, b) else x (i, b) := by
  rw [sylAct_apply]
  rcases p with ⟨_ | _, _ | _⟩ <;> cases b <;> simp [Dmat] <;> ring

lemma sylAct_full (i : Fin m) (x : Fin m × Bool → ℤ) :
    sylAct v i (true, true) x = rowAct (Dmat v) (pairOf i) x := rfl

lemma sylAct_full_invol (i : Fin m) (y : Fin m × Bool → ℤ) :
    sylAct v i (true, true) (sylAct v i (true, true) y) = y := by
  simp only [sylAct, sylLetters, if_true, List.cons_append, List.nil_append, rowAct_cons,
    rowAct_nil, rowRefl_mate_comm, rowRefl_invol]

/-- Appending a letter to a syllable of the same block. -/
lemma sylAct_xor (i : Fin m) (p : Bool × Bool) (b : Bool) (y : Fin m × Bool → ℤ) :
    sylAct v i (sylXor p (sylBit b)) y = rowRefl (Dmat v) (i, b) (sylAct v i p y) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> cases b <;>
    simp [sylAct, sylLetters, sylXor, sylBit, rowRefl_invol, rowRefl_mate_comm]

lemma sylAct_bit (s : Fin m × Bool) (y : Fin m × Bool → ℤ) :
    sylAct v s.1 (sylBit s.2) y = rowRefl (Dmat v) s y := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [sylAct, sylLetters, sylBit]

variable (v) in
/-- The action of a syllable stack (head = last syllable). -/
def stackAct (st : List (Fin m × Bool × Bool)) (x : Fin m × Bool → ℤ) : Fin m × Bool → ℤ :=
  rowAct (Dmat v) (st.reverse.flatMap sylLetters) x

@[simp] lemma stackAct_nil (x : Fin m × Bool → ℤ) : stackAct v [] x = x := rfl

lemma stackAct_cons (q : Fin m × Bool × Bool) (st : List (Fin m × Bool × Bool))
    (x : Fin m × Bool → ℤ) : stackAct v (q :: st) x = sylAct v q.1 q.2 (stackAct v st x) := by
  simp only [stackAct, sylAct, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
    rowAct_append, Prod.mk.eta]

lemma stackAct_push (s : Fin m × Bool) (st : List (Fin m × Bool × Bool)) (x : Fin m × Bool → ℤ) :
    stackAct v (sylPush s st) x = rowRefl (Dmat v) s (stackAct v st x) := by
  cases st with
  | nil =>
    simp only [sylPush, stackAct_cons, stackAct_nil]
    exact sylAct_bit s x
  | cons q rest =>
    simp only [sylPush]
    by_cases hq : q.1 = s.1
    · rw [if_pos hq]
      have key := sylAct_xor (v := v) q.1 q.2 s.2 (stackAct v rest x)
      have hs : s = (q.1, s.2) := by rw [hq]
      split_ifs with h0
      · rw [h0] at key
        rw [stackAct_cons, hs, ← key]
        simp [sylAct, sylLetters]
      · rw [stackAct_cons, stackAct_cons, key, hs]
    · rw [if_neg hq, stackAct_cons, sylAct_bit]

lemma stackAct_foldl (ks : List (Fin m × Bool)) (st : List (Fin m × Bool × Bool))
    (x : Fin m × Bool → ℤ) :
    stackAct v (ks.foldl (fun st s => sylPush s st) st) x = rowAct (Dmat v) ks (stackAct v st x) := by
  induction ks generalizing st with
  | nil => rfl
  | cons s ks ih => rw [List.foldl_cons, ih, stackAct_push, rowAct_cons]

lemma rowAct_eq_stackAct (ks : List (Fin m × Bool)) (x : Fin m × Bool → ℤ) :
    rowAct (Dmat v) ks x = stackAct v (sylStack ks) x :=
  (stackAct_foldl ks [] x).symm

lemma rowAct_flatMap {α : Type*} (f : α → List (Fin m × Bool)) (l : List α) (x : Fin m × Bool → ℤ) :
    rowAct (Dmat v) (l.flatMap f) x = l.foldl (fun x q => rowAct (Dmat v) (f q) x) x := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih => rw [List.flatMap_cons, rowAct_append, ih, List.foldl_cons]

/-! ### Reduced stacks -/

/-- Consecutive syllables lie in different blocks, and no syllable is empty. -/
def SylReduced (st : List (Fin m × Bool × Bool)) : Prop :=
  st.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ q ∈ st, q.2 ≠ (false, false)

lemma SylReduced.tail {q : Fin m × Bool × Bool} {st : List (Fin m × Bool × Bool)}
    (h : SylReduced (q :: st)) : SylReduced st :=
  ⟨(List.isChain_cons.1 h.1).2, fun r hr => h.2 r (List.mem_cons_of_mem _ hr)⟩

lemma sylBit_ne (b : Bool) : sylBit b ≠ (false, false) := by cases b <;> simp [sylBit]

lemma sylReduced_push (s : Fin m × Bool) {st : List (Fin m × Bool × Bool)} (h : SylReduced st) :
    SylReduced (sylPush s st) := by
  cases st with
  | nil =>
    refine ⟨List.isChain_singleton _, fun q hq => ?_⟩
    simp only [sylPush, List.mem_singleton] at hq
    subst hq
    exact sylBit_ne _
  | cons q rest =>
    simp only [sylPush]
    by_cases hq : q.1 = s.1
    · rw [if_pos hq]
      split_ifs with h0
      · exact h.tail
      · refine ⟨?_, ?_⟩
        · rw [List.isChain_cons]
          exact ⟨fun b hb => (List.isChain_cons.1 h.1).1 b hb, (List.isChain_cons.1 h.1).2⟩
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact h0
          · exact h.2 r (List.mem_cons_of_mem _ hr)
    · rw [if_neg hq]
      refine ⟨List.isChain_cons_cons.2 ⟨Ne.symm hq, h.1⟩, ?_⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact sylBit_ne _
      · exact h.2 r hr

lemma sylReduced_foldl (ks : List (Fin m × Bool)) {st : List (Fin m × Bool × Bool)}
    (h : SylReduced st) : SylReduced (ks.foldl (fun st s => sylPush s st) st) := by
  induction ks generalizing st with
  | nil => exact h
  | cons s ks ih => exact ih (sylReduced_push s h)

lemma sylReduced_sylStack (ks : List (Fin m × Bool)) : SylReduced (sylStack (m := m) ks) :=
  sylReduced_foldl ks ⟨List.isChain_nil, by simp⟩

/-! ### Symmetric and antisymmetric rows -/

/-- `x (i,+) = x (i,−)` for every block. -/
def IsSymRow (x : Fin m × Bool → ℤ) : Prop := ∀ i, x (i, false) = x (i, true)

/-- `x (i,−) = −x (i,+)` for every block. -/
def IsAntiRow (x : Fin m × Bool → ℤ) : Prop := ∀ i, x (i, true) = -x (i, false)

lemma fRow_anti (z : V4 → ℤ) : IsAntiRow (fRow v z) := fun i => by simp [fRow]

lemma sylAct_full_sym {x : Fin m × Bool → ℤ} (hx : IsSymRow x) (i : Fin m) :
    IsSymRow (sylAct v i (true, true) x) := by
  intro j
  rw [sylAct_apply, sylAct_apply]
  simp only [if_true]
  rw [hx j, hx i]
  have h1 := Dmat_sum (v := v) i (j, false)
  have h2 := Dmat_sum (v := v) i (j, true)
  simp only at h1 h2
  linear_combination (-x (i, true)) * h1 + x (i, true) * h2

/-! ### The positivity invariant -/

/-- Total negative part of block `i`. -/
def negMass (x : Fin m × Bool → ℤ) (i : Fin m) : ℤ := pos (-x (i, false)) + pos (-x (i, true))

/-- Tang's invariant after a syllable `(i, p)`. -/
def SylInv (x : Fin m × Bool → ℤ) (i : Fin m) (p : Bool × Bool) : Prop :=
  (∀ t : Fin m × Bool, t.1 ≠ i → 0 < x t ∧ negMass x i ≤ x t) ∧
  (∀ b, x (i, b) ≠ 0) ∧ (∀ b, x (i, b) < 0 ↔ cond b p.2 p.1 = true)

lemma pos_eq_self {a : ℤ} (h : 0 ≤ a) : pos a = a := max_eq_left h
lemma pos_eq_zero {a : ℤ} (h : a ≤ 0) : pos a = 0 := max_eq_right h
lemma le_pos' (a : ℤ) : a ≤ pos a := le_max_left _ _
lemma pos_nonneg' (a : ℤ) : 0 ≤ pos a := le_max_right _ _

lemma negMass_nonneg (x : Fin m × Bool → ℤ) (i : Fin m) : 0 ≤ negMass x i := by
  unfold negMass; have := pos_nonneg' (-x (i, false)); have := pos_nonneg' (-x (i, true)); omega

lemma neg_negMass_le (x : Fin m × Bool → ℤ) (i : Fin m) (b : Bool) : -negMass x i ≤ x (i, b) := by
  unfold negMass
  have h1 := le_pos' (-x (i, false)); have h2 := le_pos' (-x (i, true))
  have h3 := pos_nonneg' (-x (i, false)); have h4 := pos_nonneg' (-x (i, true))
  cases b <;> omega

/-- **The step lemma** (Tang's faithfulness argument): firing a syllable at a block whose
coordinates are positive and dominate the negative mass `N` elsewhere. -/
lemma inv_core (hv : FrameHyp m v) {x : Fin m × Bool → ℤ} {i : Fin m} {p : Bool × Bool}
    (hp : p ≠ (false, false)) (N : ℤ) (h1 : ∀ b, 0 < x (i, b) ∧ N ≤ x (i, b))
    (h2 : ∀ t : Fin m × Bool, t.1 ≠ i → -N ≤ x t) : SylInv (sylAct v i p x) i p := by
  obtain ⟨ha, haN⟩ := h1 false
  obtain ⟨hc, hcN⟩ := h1 true
  have hblock := sylAct_block (v := v) i p x
  have hoff : ∀ t : Fin m × Bool, t.1 ≠ i →
      2 * x (i, false) ≤ -(Dmat v (i, false) t * x (i, false)) ∧
      2 * x (i, true) ≤ -(Dmat v (i, true) t * x (i, true)) := by
    intro t ht
    have d1 := Dmat_off_le hv (s := (i, false)) (t := t) (Ne.symm ht)
    have d2 := Dmat_off_le hv (s := (i, true)) (t := t) (Ne.symm ht)
    constructor <;> nlinarith
  rcases p with ⟨_ | _, _ | _⟩
  · exact absurd rfl hp
  · -- (false, true)
    have hneg : negMass (sylAct v i (false, true) x) i = x (i, true) := by
      unfold negMass; rw [hblock false, hblock true]
      simp only [cond_false, cond_true, if_true, Bool.false_eq_true, if_false, neg_neg]
      rw [pos_eq_zero (by omega), pos_eq_self (by omega), zero_add]
    refine ⟨fun t ht => ?_, fun b => ?_, fun b => ?_⟩
    · rw [hneg, sylAct_apply]
      have := hoff t ht; have := h2 t ht
      simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
      constructor <;> linarith
    · cases b <;> simp [hblock] <;> omega
    · cases b <;> simp [hblock] <;> omega
  · -- (true, false)
    have hneg : negMass (sylAct v i (true, false) x) i = x (i, false) := by
      unfold negMass; rw [hblock false, hblock true]
      simp only [cond_false, cond_true, if_true, Bool.false_eq_true, if_false, neg_neg]
      rw [pos_eq_self (by omega), pos_eq_zero (by omega), add_zero]
    refine ⟨fun t ht => ?_, fun b => ?_, fun b => ?_⟩
    · rw [hneg, sylAct_apply]
      have := hoff t ht; have := h2 t ht
      simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
      constructor <;> linarith
    · cases b <;> simp [hblock] <;> omega
    · cases b <;> simp [hblock] <;> omega
  · -- (true, true)
    have hneg : negMass (sylAct v i (true, true) x) i = x (i, false) + x (i, true) := by
      unfold negMass; rw [hblock false, hblock true]
      simp only [cond_false, cond_true, if_true, neg_neg]
      rw [pos_eq_self (by omega), pos_eq_self (by omega)]
    refine ⟨fun t ht => ?_, fun b => ?_, fun b => ?_⟩
    · rw [hneg, sylAct_apply]
      have := hoff t ht; have := h2 t ht
      simp only [if_true]
      constructor <;> linarith
    · cases b <;> simp [hblock] <;> omega
    · cases b <;> simp [hblock] <;> omega

/-- Along a nonempty reduced stack started at a positive row, the invariant holds for the last
syllable. -/
lemma inv_stack (hv : FrameHyp m v) {x₀ : Fin m × Bool → ℤ} (hx₀ : ∀ t, 0 < x₀ t)
    (st : List (Fin m × Bool × Bool)) :
    ∀ q : Fin m × Bool × Bool, SylReduced (q :: st) → SylInv (stackAct v (q :: st) x₀) q.1 q.2 := by
  induction st with
  | nil =>
    intro q h
    rw [stackAct_cons, stackAct_nil]
    exact inv_core hv (h.2 q List.mem_cons_self) 0 (fun b => ⟨hx₀ _, (hx₀ _).le⟩)
      (fun t _ => by have := hx₀ t; omega)
  | cons q' st ih =>
    intro q h
    have hne : q.1 ≠ q'.1 := (List.isChain_cons_cons.1 h.1).1
    have hinv := ih q' h.tail
    rw [stackAct_cons]
    refine inv_core hv (h.2 q List.mem_cons_self) (negMass (stackAct v (q' :: st) x₀) q'.1)
      (fun b => hinv.1 (q.1, b) hne) (fun t _ => ?_)
    by_cases htj : t.1 = q'.1
    · obtain ⟨j, c⟩ := t
      simp only at htj
      subst htj
      exact neg_negMass_le _ _ c
    · have := (hinv.1 t htj).1
      have := negMass_nonneg (stackAct v (q' :: st) x₀) q'.1
      omega

/-- If the final row of a reduced stack started at a positive row is symmetric, every syllable
is full. -/
lemma full_of_sym (hv : FrameHyp m v) {x₀ : Fin m × Bool → ℤ} (hx₀ : ∀ t, 0 < x₀ t)
    (st : List (Fin m × Bool × Bool)) :
    SylReduced st → IsSymRow (stackAct v st x₀) → ∀ q ∈ st, q.2 = (true, true) := by
  induction st with
  | nil => intro _ _ q hq; simp at hq
  | cons q st ih =>
    intro hred hsym
    have hinv := inv_stack hv hx₀ st q hred
    obtain ⟨i, p⟩ := q
    have hp : p = (true, true) := by
      have e := hsym i
      have hz := hinv.2.1
      have hs := hinv.2.2
      have hne := hred.2 (i, p) List.mem_cons_self
      simp only at hz hs hne e
      rcases p with ⟨_ | _, _ | _⟩
      · exact absurd rfl hne
      · have a1 := (hs true).2 rfl
        have a2 := hs false
        have a3 := hz false
        simp only [cond_false, Bool.false_eq_true, iff_false] at a2
        omega
      · have a1 := (hs false).2 rfl
        have a2 := hs true
        have a3 := hz true
        simp only [cond_true, Bool.false_eq_true, iff_false] at a2
        omega
      · rfl
    subst hp
    have hrest : IsSymRow (stackAct v st x₀) := by
      have e : stackAct v st x₀ = sylAct v i (true, true) (stackAct v ((i, true, true) :: st) x₀) := by
        rw [stackAct_cons, sylAct_full_invol]
      rw [e]
      exact sylAct_full_sym hsym i
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact ih hred.tail hrest r hr

lemma flatMap_sylLetters_full (l : List (Fin m × Bool × Bool)) (h : ∀ q ∈ l, q.2 = (true, true)) :
    l.flatMap sylLetters = (l.map Prod.fst).flatMap pairOf := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons,
      ih fun r hr => h r (List.mem_cons_of_mem _ hr)]
    have hq := h q List.mem_cons_self
    obtain ⟨i, p⟩ := q
    simp only at hq
    subst hq
    rfl

/-! ### Pairs on `f`-rows -/

lemma rowAct_pairOf_fRow (hv : FrameHyp m v) (i : Fin m) (z : V4 → ℤ) :
    rowAct (Dmat v) (pairOf i) (fRow v z) = fRow v (refl (v i) *ᵥ z) := by
  funext t
  rw [rowAct_pairOf_apply, refl_mulVec]
  have hd := Dmat_diff hv i t
  simp only [fRow, sgn_false, sgn_true, one_mul, neg_one_mul]
  rw [bil_sub_left', bil_smul_left, bil_comm (v i) z]
  have e : Dmat v (i, false) t = Dmat v (i, true) t + sgn t.2 * Amat v i t.1 := by linarith
  rw [e]
  unfold Amat
  ring

lemma rowAct_flatMap_pairOf_fRow (hv : FrameHyp m v) (l : List (Fin m)) (z : V4 → ℤ) :
    rowAct (Dmat v) (l.flatMap pairOf) (fRow v z) =
      fRow v ((l.reverse.map fun i => refl (v i)).prod *ᵥ z) := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, rowAct_append, rowAct_pairOf_fRow hv, ih]
    simp [List.prod_append, Matrix.mulVec_mulVec]

lemma fRow_injective (hv : FrameHyp m v) {z z' : V4 → ℤ} (h : fRow v z = fRow v z') : z = z' := by
  have hz : z - z' = 0 := hv.span _ fun i => by
    have e := congrFun h (i, false)
    simp only [fRow, sgn_false, one_mul] at e
    rw [bil_sub_left', e, sub_self]
  exact sub_eq_zero.1 hz

/-! ### The row `x₀ = −𝟙ᵀ D` -/

variable (v) in
/-- `x₀ = −𝟙ᵀ D`. -/
def x0 : Fin m × Bool → ℤ := (fun _ => (-1 : ℤ)) ᵥ* Dmat v

lemma sum_Dmat_col (hv : FrameHyp m v) (t : Fin m × Bool) :
    ∑ u, Dmat v u t = 2 - 2 * Lodd v * ((m : ℤ) - 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have e : ∀ j : Fin m, Dmat v (j, true) t + Dmat v (j, false) t =
      if j = t.1 then 2 else -2 * Lodd v := fun j => by
    rw [add_comm]; exact Dmat_sum j t
  simp only [e]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.1), if_pos rfl,
    Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := hv.two
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

lemma x0_apply (hv : FrameHyp m v) (t : Fin m × Bool) : x0 v t = 2 * Lodd v * ((m : ℤ) - 1) - 2 := by
  have h := sum_Dmat_col hv t
  simp only [x0, vecMul, dotProduct, neg_one_mul, Finset.sum_neg_distrib]
  linarith

lemma x0_pos (hv : FrameHyp m v) (t : Fin m × Bool) : 0 < x0 v t := by
  rw [x0_apply hv]
  have h1 := Lodd_pos (v := v)
  have h3 : (3 : ℤ) ≤ Lodd v := by
    rw [Lodd_eq]; have := Sb_nonneg (v := v); omega
  have h2 : (2 : ℤ) ≤ m := by exact_mod_cast hv.two
  nlinarith

lemma vecMul_u (hv : FrameHyp m v) (i : Fin m) :
    (Pi.single (i, false) 1 - Pi.single (i, true) 1) ᵥ* Dmat v = fRow v (v i) := by
  funext t
  rw [sub_vecMul, single_one_vecMul, single_one_vecMul, Pi.sub_apply]
  show Dmat v (i, false) t - Dmat v (i, true) t = _
  rw [Dmat_diff hv]
  rfl

lemma dot_anti_neg_one {x : Fin m × Bool → ℤ} (hx : IsAntiRow x) :
    x ⬝ᵥ (fun _ => (-1 : ℤ)) = 0 := by
  have hx' : ∀ i, x (i, true) = -x (i, false) := hx
  simp only [dotProduct, mul_neg_one, Finset.sum_neg_distrib, neg_eq_zero]
  rw [Fintype.sum_prod_type]
  simp [hx']

/-! ### Adjointness (generic) -/

section Adjoint

variable {K : Type*} [Fintype K] [DecidableEq K] (D : Matrix K K ℤ)

/-- The column reflection adjoint to `rowRefl`. -/
def colRefl (s : K) (y : K → ℤ) : K → ℤ := y - (D *ᵥ y) s • Pi.single s 1

/-- The column action of a word. -/
def colAct (ks : List K) (y : K → ℤ) : K → ℤ := ks.foldl (fun y s => colRefl D s y) y

variable {D}

lemma rowRefl_vecMul (hD : ∀ s t, D s t = D t s) (s : K) (y : K → ℤ) :
    rowRefl D s (y ᵥ* D) = colRefl D s y ᵥ* D := by
  have hc : (D *ᵥ y) s = (y ᵥ* D) s := by
    simp only [mulVec, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun u _ => by rw [hD s u, mul_comm]
  funext t
  rw [colRefl, sub_vecMul, hc]
  simp only [rowRefl_apply, Pi.sub_apply]
  congr 1
  show D s t * (y ᵥ* D) s = ∑ u, ((y ᵥ* D) s • (Pi.single s (1 : ℤ) : K → ℤ)) u * D u t
  simp [Pi.single_apply, mul_comm]

lemma dot_rowRefl (s : K) (x y' : K → ℤ) : rowRefl D s x ⬝ᵥ y' = x ⬝ᵥ colRefl D s y' := by
  have e1 : rowRefl D s x ⬝ᵥ y' = x ⬝ᵥ y' - x s * (D *ᵥ y') s := by
    simp only [dotProduct, rowRefl_apply, mulVec, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  have e2 : x ⬝ᵥ colRefl D s y' = x ⬝ᵥ y' - x s * (D *ᵥ y') s := by
    simp only [colRefl, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    ring
  rw [e1, e2]

lemma colAct_append (ks ls : List K) (y : K → ℤ) :
    colAct D (ks ++ ls) y = colAct D ls (colAct D ks y) := by
  simp [colAct, List.foldl_append]

lemma rowAct_vecMul (hD : ∀ s t, D s t = D t s) (ks : List K) (y : K → ℤ) :
    rowAct D ks (y ᵥ* D) = colAct D ks y ᵥ* D := by
  induction ks generalizing y with
  | nil => rfl
  | cons s ks ih => rw [rowAct_cons, rowRefl_vecMul hD, ih]; rfl

lemma dot_rowAct (ks : List K) (x y' : K → ℤ) :
    rowAct D ks x ⬝ᵥ y' = x ⬝ᵥ colAct D ks.reverse y' := by
  induction ks generalizing x with
  | nil => rfl
  | cons s ks ih =>
    rw [rowAct_cons, ih, dot_rowRefl, List.reverse_cons, colAct_append]
    rfl

/-- **Adjointness** for a symmetric matrix. -/
lemma adjoint_gen (hD : ∀ s t, D s t = D t s) (ks : List K) (y y' : K → ℤ) :
    rowAct D ks (y ᵥ* D) ⬝ᵥ y' = rowAct D ks.reverse (y' ᵥ* D) ⬝ᵥ y := by
  have hT : Dᵀ = D := by ext s t; exact hD t s
  rw [dot_rowAct, ← dotProduct_mulVec, rowAct_vecMul hD, ← vecMul_transpose, hT, dotProduct_comm]

end Adjoint

end Frame

open Frame

/-! ### Exported statements -/

/-- Every row word acts like its syllable normal form. -/
theorem rowAct_eq_syl (_hv : FrameHyp m v) (ks : List (Fin m × Bool)) (x : Fin m × Bool → ℤ) :
    rowAct (Dmat v) ks x = (syl ks).foldl (fun x q => sylAct v q.1 q.2 x) x := by
  rw [rowAct_eq_stackAct, stackAct, ← syl, rowAct_flatMap]
  rfl

/-- The syllable normal form is reduced. -/
theorem syl_reduced (ks : List (Fin m × Bool)) :
    (syl ks).IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ q ∈ syl ks, q.2 ≠ (false, false) := by
  have h := sylReduced_sylStack (m := m) ks
  refine ⟨?_, fun q hq => h.2 q (List.mem_reverse.1 hq)⟩
  rw [syl, List.isChain_reverse]
  exact h.1.imp fun a b hab => Ne.symm hab

/-- **Adjointness** for `Dmat`. -/
theorem adjoint (_hv : FrameHyp m v) (ks : List (Fin m × Bool)) (y y' : Fin m × Bool → ℤ) :
    dotProduct (rowAct (Dmat v) ks (vecMul y (Dmat v))) y' =
      dotProduct (rowAct (Dmat v) ks.reverse (vecMul y' (Dmat v))) y :=
  adjoint_gen (fun s t => Dmat_symm s t) ks y y'

/-- **Tang's §3** (eq. (frame)): the rows `f(e_a)` are carried simultaneously to the rows
`f(L e_a)` iff `L` is a product of the reflections `refl (v i)`. -/
theorem frame_iff (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (_h2 : L' * L = 1) :
    RowOrbit (Dmat v) (fun a : V4 => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1))
      ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L := by
  constructor
  · rintro ⟨ks, hks⟩
    have hks' : ∀ a : V4, rowAct (Dmat v) ks (fRow v (Pi.single a 1)) =
        fRow v (L *ᵥ Pi.single a 1) := hks
    -- 1. reversing the word
    have hz : ∀ z : V4 → ℤ, z = ∑ a, z a • (Pi.single a 1 : V4 → ℤ) := fun z => by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    have hrev : ∀ z : V4 → ℤ, rowAct (Dmat v) ks.reverse (fRow v (L *ᵥ z)) = fRow v z := by
      intro z
      calc rowAct (Dmat v) ks.reverse (fRow v (L *ᵥ z))
          = rowAct (Dmat v) ks.reverse (fRow v (L *ᵥ ∑ a, z a • Pi.single a 1)) := by
            rw [← hz z]
        _ = ∑ a, z a • rowAct (Dmat v) ks.reverse (fRow v (L *ᵥ Pi.single a 1)) := by
            rw [mulVec_sum, fRow_sum, rowAct_sum]
            simp only [mulVec_smul, fRow_smul, rowAct_smul]
        _ = ∑ a, z a • fRow v (Pi.single a 1) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← hks' a, rowAct_reverse_rowAct (fun s => Dmat_self s)]
        _ = fRow v z := by
            conv_rhs => rw [hz z]
            rw [fRow_sum]
            simp only [fRow_smul]
    -- 2. the rows `f(v i)`, reversed, are antisymmetric
    have hanti : ∀ i, IsAntiRow (rowAct (Dmat v) ks.reverse (fRow v (v i))) := by
      intro i
      have e : v i = L *ᵥ (L' *ᵥ v i) := by rw [mulVec_mulVec, h1, one_mulVec]
      rw [e, hrev]
      exact fRow_anti _
    -- 3. the row `rowAct ks x₀` is symmetric
    have hsym : IsSymRow (rowAct (Dmat v) ks (x0 v)) := by
      intro i
      have hadj := adjoint v hv ks (fun _ => -1) (Pi.single (i, false) 1 - Pi.single (i, true) 1)
      rw [vecMul_u hv i, dot_anti_neg_one (hanti i), dotProduct_sub, dotProduct_single,
        dotProduct_single, mul_one, mul_one] at hadj
      have : x0 v = (fun _ => (-1 : ℤ)) ᵥ* Dmat v := rfl
      rw [this]
      linarith
    -- 4. every syllable is full
    have hfull := full_of_sym hv (x0_pos hv) (sylStack ks) (sylReduced_sylStack ks)
      (by rw [← rowAct_eq_stackAct]; exact hsym)
    set l := (sylStack ks).reverse.map Prod.fst with hl
    have hact : ∀ x, rowAct (Dmat v) ks x = rowAct (Dmat v) (l.flatMap pairOf) x := by
      intro x
      rw [rowAct_eq_stackAct, stackAct, flatMap_sylLetters_full _
        (fun q hq => hfull q (List.mem_reverse.1 hq))]
    -- 5. injectivity of `f`
    refine ⟨l.reverse, ?_⟩
    have hcol : ∀ a : V4, (l.reverse.map fun i => refl (v i)).prod *ᵥ Pi.single a 1 =
        L *ᵥ Pi.single a 1 := by
      intro a
      apply fRow_injective hv
      rw [← rowAct_flatMap_pairOf_fRow hv, ← hact, hks' a]
    ext i j
    have := congrFun (hcol j) i
    simpa [mulVec_single_one] using this
  · rintro ⟨l, hl⟩
    refine ⟨l.reverse.flatMap pairOf, fun a => ?_⟩
    rw [rowAct_flatMap_pairOf_fRow hv, List.reverse_reverse, hl]

end Tang

/-
Axiom check (`lean/scratch-Q7/Axioms.lean`, 2026-11-29):
  #print axioms Tang.frame_iff     -- [propext, Classical.choice, Quot.sound]
  #print axioms Tang.Dmat_eq_Dof   -- [propext, Classical.choice, Quot.sound]
  #print axioms Tang.ehyp_Emat     -- [propext, Classical.choice, Quot.sound]
  #print axioms Tang.rowAct_eq_syl -- [propext, Classical.choice, Quot.sound]
  #print axioms Tang.syl_reduced   -- [propext, Classical.choice, Quot.sound]
  #print axioms Tang.adjoint       -- [propext, Classical.choice, Quot.sound]
-/
