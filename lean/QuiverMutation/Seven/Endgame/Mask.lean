import QuiverMutation.Seven.Endgame.Circuit

/-! # Bit parallel finite verification. A coordinate is an assignment.
The masks never leave natural number arithmetic in the kernel. -/
namespace QuiverMutation.Seven.Endgame
namespace Mask
abbrev W := ℕ
def bit (i x : ℕ) : Prop := Nat.testBit x i = true
instance (i x) : Decidable (bit i x) := by unfold bit;infer_instance
@[simp] lemma land (i a b) : bit i (a &&& b) ↔ bit i a ∧ bit i b := by simp [bit,Nat.testBit_and]
@[simp] lemma lor (i a b) : bit i (a ||| b) ↔ bit i a ∨ bit i b := by simp [bit,Nat.testBit_or]
@[simp] lemma zero (i) : ¬ bit i 0 := by simp [bit]
lemma nz {i a} (h : bit i a) : a ≠ 0 := fun e => zero i (e ▸ h)

def ones (m : ℕ) := (1 <<< m) - 1
@[simp] lemma one (i m) : bit i (ones m) ↔ i < m := by simp [bit,ones,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

def minus (a b : ℕ) := a &&& (a ^^^ b)
@[simp] lemma diff (i a b) : bit i (minus a b) ↔ bit i a ∧ ¬bit i b := by
  rw [minus,land];unfold bit;rw [Nat.testBit_xor];cases a.testBit i <;> cases b.testBit i <;> decide

def flag (u : ℕ) (a : Bool) := if a then u else 0
@[simp] lemma flag_on (i u a) : bit i (flag u a) ↔ bit i u ∧ a = true := by cases a <;> simp [flag]

def union {α} (xs : List α) (f : α → ℕ) := (xs.map f).foldr Nat.lor 0

def inter {α} (u : ℕ) (xs : List α) (f : α → ℕ) := (xs.map f).foldr Nat.land u
@[simp] lemma union_iff {α} (i) (xs : List α) (f : α → ℕ) :
    bit i (union xs f) ↔ ∃ x ∈ xs, bit i (f x) := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih => change bit i (f x ||| union xs f) ↔ _;simp [ih]
@[simp] lemma inter_iff {α} (i u) (xs : List α) (f : α → ℕ) :
    bit i (inter u xs f) ↔ bit i u ∧ ∀ x ∈ xs, bit i (f x) := by
  induction xs with
  | nil => simp [inter]
  | cons x xs ih => change bit i (f x &&& inter u xs f) ↔ _;simp [ih];tauto

def size (d : ℕ) := 1 <<< d
def full (d : ℕ) := ones (size d)

def col : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,j =>
    if d = j then full d <<< size d else
    let x := col d j
    x ||| (x <<< size d)

lemma size_succ (d) : size (d+1) = size d + size d := by simp [size,Nat.shiftLeft_eq,pow_succ,mul_two]
lemma shifted (x i j) : bit i (x <<< j) ↔ j ≤ i ∧ bit (i-j) x := by simp [bit,Nat.testBit_shiftLeft]
lemma bounded (d i j) (h : bit i (col d j)) : i < size d := by
  induction d generalizing i with
  | zero => simp [col] at h
  | succ d ih =>
    rw [col] at h;rw [size_succ];split at h
    · rw [shifted,full,one] at h;omega
    simp only [lor,shifted] at h
    rcases h with h|⟨_,h⟩ <;> have := ih _ h <;> omega

theorem cover (d : ℕ) (f : ℕ → Prop) : ∃ i, bit i (full d) ∧ ∀ j < d, bit i (col d j) ↔ f j := by
  induction d with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ d ih =>
    obtain ⟨i,u,h⟩ := ih
    have l := (one _ _).mp u
    by_cases p : f d
    · refine ⟨size d+i,(one _ _).mpr (by rw [size_succ];omega),?_⟩
      intro j g;rw [col];split
      next e => subst j;rw [shifted,Nat.add_sub_cancel_left];exact iff_of_true ⟨by omega,u⟩ p
      next e =>
        rw [lor,shifted,Nat.add_sub_cancel_left,← h _ (by omega)]
        have no : ¬bit (size d+i) (col d j) := fun t => absurd (bounded _ _ _ t) (by omega)
        simp [no]
    refine ⟨i,(one _ _).mpr (by rw [size_succ];omega),?_⟩
    intro j g;rw [col];split
    next e => subst j;simp [shifted,l.not_ge,p]
    next e => rw [lor,shifted,← h _ (by omega)];simp [l.not_ge]
end Mask
end QuiverMutation.Seven.Endgame
