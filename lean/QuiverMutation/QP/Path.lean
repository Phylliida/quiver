import Mathlib

/-!
# Quivers and paths (DWZ I, §2)

[DWZ] H. Derksen, J. Weyman, A. Zelevinsky, *Quivers with potentials and their representations I: Mutations*,
Selecta Math. 14 (2008), arXiv:0704.0649. Blueprint: `docs/formalization-survey/qp/BLUEPRINT.md`.

A quiver `Q : Quiv V` has a finite set of arrows `Q.Arr` with head `Q.hd` and tail `Q.tl` (an arrow `a` goes
`Q.tl a → Q.hd a`); loops and multiple arrows are allowed. We follow DWZ's convention literally: a path is a word
`[a₁, …, a_d]` (DWZ's `a₁ ⋯ a_d`) with `tl a_p = hd a_{p+1}`; it goes from `tl a_d` to `hd a₁`, and the product of
paths is concatenation of words. Paths of length `0` are the vertex idempotents `e_i`.
-/

namespace QuiverMutation.QP

/-- A finite quiver on the vertex type `V` (DWZ §2): arrows `a : tl a → hd a`; loops and multiple arrows
allowed. -/
structure Quiv (V : Type) where
  /-- The arrows. -/
  Arr : Type
  [instFintype : Fintype Arr]
  [instDecEq : DecidableEq Arr]
  /-- DWZ's `h(a)`. -/
  hd : Arr → V
  /-- DWZ's `t(a)`. -/
  tl : Arr → V

attribute [instance] Quiv.instFintype Quiv.instDecEq

variable {V : Type}

namespace Quiv

variable (Q : Quiv V)

/-- `Q.IsPath i w j`: the word `w = [a₁, …, a_d]` (DWZ's `a₁ ⋯ a_d`) is a path from `j` to `i`. -/
def IsPath : V → List Q.Arr → V → Prop
  | i, [], j => i = j
  | i, a :: w, j => Q.hd a = i ∧ IsPath (Q.tl a) w j

instance decIsPath [DecidableEq V] : ∀ (i : V) (w : List Q.Arr) (j : V), Decidable (Q.IsPath i w j)
  | i, [], j => inferInstanceAs (Decidable (i = j))
  | i, a :: w, j => haveI := decIsPath (Q.tl a) w j; inferInstanceAs (Decidable (_ ∧ _))

/-- The vertex reached after reading the first `n` letters of `w` (for a path `w` from `j` to `i`). -/
def midV : V → List Q.Arr → V → ℕ → V
  | i, _, _, 0 => i
  | _, [], j, _ + 1 => j
  | _, a :: w, j, n + 1 => midV (Q.tl a) w j n

variable {Q}

@[simp] lemma isPath_nil {i j : V} : Q.IsPath i [] j ↔ i = j := Iff.rfl

@[simp] lemma isPath_cons {i j : V} {a : Q.Arr} {w : List Q.Arr} :
    Q.IsPath i (a :: w) j ↔ Q.hd a = i ∧ Q.IsPath (Q.tl a) w j := Iff.rfl

@[simp] lemma midV_zero (i : V) (w : List Q.Arr) (j : V) : Q.midV i w j 0 = i := by
  cases w <;> rfl

@[simp] lemma midV_nil_succ (i j : V) (n : ℕ) : Q.midV i [] j (n + 1) = j := rfl

@[simp] lemma midV_cons_succ (i j : V) (a : Q.Arr) (w : List Q.Arr) (n : ℕ) :
    Q.midV i (a :: w) j (n + 1) = Q.midV (Q.tl a) w j n := rfl

lemma IsPath.append {i m j : V} {u v : List Q.Arr} (hu : Q.IsPath i u m) (hv : Q.IsPath m v j) :
    Q.IsPath i (u ++ v) j := by
  induction u generalizing i with
  | nil => simp only [isPath_nil] at hu; subst hu; simpa using hv
  | cons a u ih => exact ⟨hu.1, ih hu.2⟩

lemma IsPath.take {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) (n : ℕ) :
    Q.IsPath i (w.take n) (Q.midV i w j n) := by
  induction w generalizing i n with
  | nil => cases n <;> simpa using h
  | cons a w ih =>
    cases n with
    | zero => simp
    | succ n => exact ⟨h.1, ih h.2 n⟩

lemma IsPath.drop {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) (n : ℕ) :
    Q.IsPath (Q.midV i w j n) (w.drop n) j := by
  induction w generalizing i n with
  | nil => cases n <;> simpa using h
  | cons a w ih =>
    cases n with
    | zero => simpa using h
    | succ n => exact ih h.2 n

lemma midV_length {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) : Q.midV i w j w.length = j := by
  induction w generalizing i with
  | nil => simpa using h
  | cons a w ih => exact ih h.2

lemma midV_of_length_le {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) {n : ℕ} (hn : w.length ≤ n) :
    Q.midV i w j n = j := by
  induction w generalizing i n with
  | nil => cases n <;> simpa using h
  | cons a w ih =>
    cases n with
    | zero => simp at hn
    | succ n => exact ih h.2 (by simpa using hn)

lemma midV_take {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) {n m : ℕ} (hnm : n ≤ m) :
    Q.midV i (w.take m) (Q.midV i w j m) n = Q.midV i w j n := by
  induction w generalizing i n m with
  | nil => cases n <;> cases m <;> simp_all
  | cons a w ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases m with
      | zero => omega
      | succ m => simpa using ih h.2 (Nat.succ_le_succ_iff.mp hnm)

lemma midV_drop {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) (n m : ℕ) :
    Q.midV (Q.midV i w j n) (w.drop n) j m = Q.midV i w j (n + m) := by
  induction w generalizing i n with
  | nil =>
    simp only [isPath_nil] at h; subst h
    cases n <;> cases m <;> first | rfl | simp
  | cons a w ih =>
    cases n with
    | zero => simp
    | succ n => simpa [Nat.succ_add] using ih h.2 n

lemma midV_append {i m j : V} {u v : List Q.Arr} (hu : Q.IsPath i u m) (hv : Q.IsPath m v j) :
    Q.midV i (u ++ v) j u.length = m := by
  induction u generalizing i with
  | nil => simpa using hu
  | cons a u ih => exact ih hu.2

end Quiv

open Quiv

/-- A path of `Q` from `tl` to `hd` with word `w` (DWZ's path basis element). -/
@[ext] structure Path (Q : Quiv V) where
  /-- The end vertex (DWZ: the head `h(a₁)`). -/
  hd : V
  /-- The start vertex (DWZ: the tail `t(a_d)`). -/
  tl : V
  /-- The word `[a₁, …, a_d]`. -/
  w : List Q.Arr
  valid : Q.IsPath hd w tl

namespace Path

variable {Q : Quiv V}

instance [DecidableEq V] : DecidableEq (Path Q) := fun p q =>
  decidable_of_iff (p.hd = q.hd ∧ p.tl = q.tl ∧ p.w = q.w)
    ⟨fun ⟨h1, h2, h3⟩ => Path.ext h1 h2 h3, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- The length of a path. -/
def len (p : Path Q) : ℕ := p.w.length

/-- The idempotent path `e_i`. -/
def vtx (i : V) : Path Q := ⟨i, i, [], rfl⟩

/-- The arrow `a` as a path. -/
def ofArr (a : Q.Arr) : Path Q := ⟨Q.hd a, Q.tl a, [a], ⟨rfl, rfl⟩⟩

@[simp] lemma len_vtx (i : V) : (vtx i : Path Q).len = 0 := rfl
@[simp] lemma len_ofArr (a : Q.Arr) : (ofArr a : Path Q).len = 1 := rfl

/-- The vertex after the first `n` letters. -/
def mid (p : Path Q) (n : ℕ) : V := Q.midV p.hd p.w p.tl n

/-- The first `n` letters of `p` (DWZ's left factor `a₁ ⋯ a_n`). -/
def take (p : Path Q) (n : ℕ) : Path Q := ⟨p.hd, p.mid n, p.w.take n, p.valid.take n⟩

/-- `p` with its first `n` letters removed (the right factor `a_{n+1} ⋯ a_d`). -/
def drop (p : Path Q) (n : ℕ) : Path Q := ⟨p.mid n, p.tl, p.w.drop n, p.valid.drop n⟩

/-- Concatenation `p q` of paths with `p.tl = q.hd` (DWZ: the product of paths). -/
def comp (p q : Path Q) (h : p.tl = q.hd) : Path Q :=
  ⟨p.hd, q.tl, p.w ++ q.w, p.valid.append (h ▸ q.valid)⟩

@[simp] lemma take_hd (p : Path Q) (n : ℕ) : (p.take n).hd = p.hd := rfl
@[simp] lemma take_tl (p : Path Q) (n : ℕ) : (p.take n).tl = p.mid n := rfl
@[simp] lemma take_w (p : Path Q) (n : ℕ) : (p.take n).w = p.w.take n := rfl
@[simp] lemma drop_hd (p : Path Q) (n : ℕ) : (p.drop n).hd = p.mid n := rfl
@[simp] lemma drop_tl (p : Path Q) (n : ℕ) : (p.drop n).tl = p.tl := rfl
@[simp] lemma drop_w (p : Path Q) (n : ℕ) : (p.drop n).w = p.w.drop n := rfl
@[simp] lemma comp_w (p q : Path Q) (h : p.tl = q.hd) : (p.comp q h).w = p.w ++ q.w := rfl
@[simp] lemma comp_hd (p q : Path Q) (h : p.tl = q.hd) : (p.comp q h).hd = p.hd := rfl
@[simp] lemma comp_tl (p q : Path Q) (h : p.tl = q.hd) : (p.comp q h).tl = q.tl := rfl

@[simp] lemma len_take (p : Path Q) (n : ℕ) : (p.take n).len = min n p.len := by
  simp [len, take]

@[simp] lemma len_drop (p : Path Q) (n : ℕ) : (p.drop n).len = p.len - n := by
  simp [len, drop]

@[simp] lemma len_comp (p q : Path Q) (h : p.tl = q.hd) : (p.comp q h).len = p.len + q.len := by
  simp [len, comp]

@[simp] lemma mid_zero (p : Path Q) : p.mid 0 = p.hd := by simp [mid]

lemma mid_len (p : Path Q) : p.mid p.len = p.tl := midV_length p.valid

lemma mid_of_len_le (p : Path Q) {n : ℕ} (hn : p.len ≤ n) : p.mid n = p.tl := midV_of_length_le p.valid hn

lemma len_eq_zero {p : Path Q} (h : p.len = 0) : p = vtx p.hd := by
  have hw : p.w = [] := List.length_eq_zero_iff.mp h
  have hv := p.valid
  rw [hw] at hv
  exact Path.ext rfl (by simp only [isPath_nil] at hv; simp [vtx, hv]) hw

lemma hd_eq_tl_of_len_eq_zero {p : Path Q} (h : p.len = 0) : p.hd = p.tl := by
  have := len_eq_zero h
  rw [this]; rfl

@[simp] lemma take_zero (p : Path Q) : p.take 0 = vtx p.hd := by
  ext <;> simp [take, vtx]

@[simp] lemma drop_zero (p : Path Q) : p.drop 0 = p := by
  ext <;> simp [drop]

lemma take_of_len_le (p : Path Q) {n : ℕ} (hn : p.len ≤ n) : p.take n = p :=
  Path.ext rfl (by simp [mid_of_len_le p hn]) (List.take_of_length_le hn)

lemma take_len (p : Path Q) : p.take p.len = p := take_of_len_le p le_rfl

lemma drop_len (p : Path Q) : p.drop p.len = vtx p.tl := by
  ext
  · simp [mid_len, vtx]
  · rfl
  · simp [drop, len, vtx]

lemma take_take (p : Path Q) {i j : ℕ} (hji : j ≤ i) : (p.take i).take j = p.take j := by
  ext
  · rfl
  · exact midV_take p.valid hji
  · simp [List.take_take, Nat.min_eq_left hji]

lemma drop_take (p : Path Q) {i j : ℕ} (hji : j ≤ i) : (p.take i).drop j = (p.drop j).take (i - j) := by
  ext
  · exact midV_take p.valid hji
  · simp only [drop_tl, take_tl, mid, drop_hd, drop_w]
    rw [midV_drop p.valid, Nat.add_sub_cancel' hji]
  · simp [List.drop_take]

lemma drop_drop (p : Path Q) {i j : ℕ} (hji : j ≤ i) : (p.drop j).drop (i - j) = p.drop i := by
  ext
  · simp only [drop_hd, mid, drop_w, drop_tl]
    rw [midV_drop p.valid, Nat.add_sub_cancel' hji]
  · rfl
  · simp [List.drop_drop, Nat.add_sub_cancel' hji]

lemma take_comp (p q : Path Q) (h : p.tl = q.hd) : (p.comp q h).take p.len = p := by
  refine Path.ext rfl ?_ (by simp [comp, len])
  show Q.midV p.hd (p.w ++ q.w) q.tl p.w.length = p.tl
  exact midV_append p.valid (h ▸ q.valid)

lemma drop_comp (p q : Path Q) (h : p.tl = q.hd) : (p.comp q h).drop p.len = q := by
  refine Path.ext ?_ rfl (by simp [comp, len])
  show Q.midV p.hd (p.w ++ q.w) q.tl p.w.length = q.hd
  rw [midV_append p.valid (h ▸ q.valid), h]

lemma comp_take_drop (p : Path Q) (n : ℕ) : (p.take n).comp (p.drop n) rfl = p := by
  ext <;> simp [comp]

lemma ofArr_injective : Function.Injective (ofArr : Q.Arr → Path Q) := by
  intro a b h
  have := congrArg Path.w h
  simpa [ofArr] using this

lemma eq_ofArr_of_len_one {p : Path Q} (h : p.len = 1) : ∃ a, p = ofArr a := by
  obtain ⟨i, j, w, hv⟩ := p
  match w, hv, h with
  | [a], hv, _ =>
    obtain ⟨ha, hw⟩ := hv
    simp only [isPath_nil] at hw
    subst ha; subst hw
    exact ⟨a, rfl⟩

lemma vtx_injective : Function.Injective (vtx : V → Path Q) := by
  intro i j h
  have := congrArg Path.hd h
  simpa [vtx] using this

/-! ### Finiteness -/

variable [Finite V]

lemma finite_len_lt (n : ℕ) : {p : Path Q | p.len < n}.Finite := by
  have hfin : ({l : List Q.Arr | l.length < n}).Finite := List.finite_length_lt Q.Arr n
  have h3 : (Set.univ ×ˢ (Set.univ ×ˢ {l : List Q.Arr | l.length < n}) : Set (V × V × List Q.Arr)).Finite :=
    Set.finite_univ.prod (Set.finite_univ.prod hfin)
  have hinj : Function.Injective (fun p : Path Q => (p.hd, p.tl, p.w)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Path.ext h.1 h.2.1 h.2.2
  refine (h3.preimage hinj.injOn).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  simp [Set.mem_preimage, len] at hp ⊢
  exact hp

/-- The finite set of paths of length `< n`. -/
noncomputable def pathsLT (n : ℕ) : Finset (Path Q) := (finite_len_lt n).toFinset

@[simp] lemma mem_pathsLT {n : ℕ} {p : Path Q} : p ∈ (pathsLT n : Finset (Path Q)) ↔ p.len < n := by
  simp [pathsLT]

end Path

end QuiverMutation.QP
