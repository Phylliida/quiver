import QuiverMutation.Seven.Subdivision.Branches

/-! # Subdivide a directed edge and insert the new interior label

The vertex is already named in the ambient type but is not in the
selected set. Nothing is required of its old contacts. -/
namespace QuiverMutation.Seven
namespace Subdivision
variable {n : ℕ} {A B : Mat n} {z x y : Fin n} {U : Set (Fin n)}

def Pair (x y i j : Fin n) := (i = x ∧ j = y) ∨ (i = y ∧ j = x)

/-- Replace the nonzero entry xy by the two contacts xz and zy. -/
structure Split (A B : Mat n) (x y z : Fin n) : Prop where
  orig : IsSkew A
  sk : IsSkew B
  diff : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  unit : |A x y| = 1
  clear : B x y = 0
  left : B x z = A x y
  right : B z y = A x y
  only : ∀ i, i ≠ x → i ≠ y → B z i = 0
  keep : ∀ i j, i ≠ z → j ≠ z → ¬Pair x y i j → B i j = A i j

lemma Split.symm (h : Split A B x y z) : Split A B y x z := by
  refine ⟨h.orig,h.sk,h.diff.symm,h.yz,h.xz,?_,?_,?_,?_,fun i a b => h.only i b a,?_⟩
  · rw [h.orig,abs_neg,h.unit]
  · rw [h.sk,h.clear,neg_zero]
  · rw [h.sk,h.right,h.orig x y]
  · rw [h.sk,h.left,h.orig x y]
  exact fun i j a b q => h.keep i j a b fun r => q r.symm

lemma Split.prev (h : Split A B x y z) (i j : Fin n) (a : i ≠ z) (b : j ≠ z) (e : B i j ≠ 0) :
    A i j ≠ 0 ∧ ¬Pair x y i j := by
  have no : ¬ Pair x y i j := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact e h.clear
    exact e h.symm.clear
  exact ⟨by rwa [h.keep i j a b no] at e,no⟩

def extend (f : ℕ → Fin n) (a : ℕ) (z : Fin n) (i : ℕ) :=
  if i ≤ a then f i else if i = a+1 then z else f (i-1)

def lift (a i : ℕ) := if i ≤ a then i else i+1
variable {a d : ℕ} {f : ℕ → Fin n}

lemma at_lift (f : ℕ → Fin n) (z : Fin n) (a i : ℕ) : extend f a z (lift a i) = f i := by
  unfold extend lift;split_ifs <;> first | omega | rfl
lemma at_new (f : ℕ → Fin n) (z : Fin n) (a : ℕ) : extend f a z (a+1) = z := by simp [extend]

lemma pos_cases {i : ℕ} (l : a < d) (b : i ≤ d+1) : i = a+1 ∨ ∃ j ≤ d, lift a j = i := by
  by_cases h : i ≤ a
  · exact .inr ⟨i,by omega,if_pos h⟩
  by_cases t : i = a+1
  · exact .inl t
  right;exact ⟨i-1,by omega,by unfold lift;split <;> omega⟩

lemma inside (l : a < d) {w : Fin n} : Inside (extend f a z) (d+1) w ↔ Inside f d w ∨ w = z := by
  constructor
  · rintro ⟨i,lo,hi,rfl⟩
    rcases pos_cases l hi.le with rfl|⟨j,u,rfl⟩
    · exact .inr (at_new _ _ _)
    rw [at_lift];unfold lift at lo hi;split at lo <;> split at hi <;> exact .inl ⟨j,by omega,by omega,rfl⟩
  rintro (⟨j,u,v,rfl⟩|rfl)
  · refine ⟨lift a j,?_,?_,at_lift _ _ _ _⟩ <;> unfold lift <;> split <;> omega
  exact ⟨a+1,by omega,by omega,at_new _ _ _⟩

namespace Insert
variable (s : Split A B (f a) (f (a+1)) z) (t : StringPath A U f d) (l : a < d) (fresh : z ∉ U)
include s t l fresh
lemma values (i) (u : i < d+1) :
    B (extend f a z i) (extend f a z (i+1)) = A (f (if i ≤ a then i else i-1))
      (f ((if i ≤ a then i else i-1)+1)) := by
  have diff (i) (h : i ≤ d) : f i ≠ z := fun e => fresh (e ▸ t.inc i h)
  have one {i j} (h : i ≤ d) (w : j ≤ d) (eq : f i = f j) : i=j := by
    rcases lt_trichotomy i j with b|b|b
    · exact (t.inj _ _ b w eq).elim
    · exact b
    exact (t.inj _ _ b h eq.symm).elim
  have keep (j) (h : j < d) (ne : j ≠ a) : B (f j) (f (j+1)) = A (f j) (f (j+1)) := by
    refine s.keep _ _ (diff _ h.le) (diff _ h) ?_
    rintro (g|g)
    · exact ne (one h.le l.le g.1)
    have := one h.le l g.1;have := one h l.le g.2;omega
  rcases lt_trichotomy i a with h|h|h
  · rw [if_pos h.le,extend,if_pos h.le,extend,if_pos (by omega)];exact keep _ (by omega) h.ne
  · subst i;rw [if_pos le_rfl,at_new,extend,if_pos le_rfl,s.left]
  rw [if_neg h.not_ge]
  rcases eq_or_lt_of_le (show a+1 ≤ i from h) with q|q
  · subst i;rw [at_new,extend,if_neg (by omega),if_neg (by omega)];simpa using s.right
  rw [extend,if_neg (by omega),if_neg (by omega),extend,if_neg (by omega),if_neg (by omega)]
  simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using keep (i-1) (by omega) (by omega)

lemma signs (v) : Seen B (extend f a z) (d+1) v ↔ Seen A f d v := by
  constructor
  · rintro ⟨i,u,eq⟩;rw [values s t l fresh i u] at eq;exact ⟨_,by split <;> omega,eq⟩
  rintro ⟨i,u,eq⟩;refine ⟨lift a i,by unfold lift;split <;> omega,?_⟩
  rw [values s t l fresh _ (by unfold lift;split <;> omega)]
  rw [show (if lift a i ≤ a then lift a i else lift a i-1) = i by unfold lift; split_ifs <;> omega];exact eq
end Insert
end Subdivision
end QuiverMutation.Seven
