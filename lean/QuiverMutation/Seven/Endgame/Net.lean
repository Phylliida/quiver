import QuiverMutation.Seven.Endgame.Mask
namespace QuiverMutation.Seven.Endgame
open Mask
structure Lit where
  w : ℤ
  s : ℕ
  deriving Repr
abbrev Net := ℕ → ℕ → Lit
abbrev Query := ℕ → ℕ → ℤ → ℕ
namespace Lit
def val (x : Lit) (i : ℕ) := if bit i x.s then x.w else -x.w
def rev (x : Lit) : Lit := ⟨-x.w,x.s⟩
def fixed (U : ℕ) (z : ℤ) : Lit := ⟨z,U⟩
def ask (U : ℕ) (x : Lit) (z : ℤ) := if x.w=0 then flag U (z == 0) else
  if x.w = z then x.s else if -x.w = z then minus U x.s else 0
lemma abs (x : Lit) (i) : |x.val i| = |x.w| := by unfold val;split <;> simp
lemma rev_eq (x : Lit) (i) : x.rev.val i = -x.val i := by unfold rev val;dsimp;split <;> simp
lemma fixed_eq {U i} (u : bit i U) (z) : (fixed U z).val i = z := by simp [val,fixed,u]
lemma ask_iff {i U} (u : bit i U) (x : Lit) (z) : bit i (ask U x z) ↔ x.val i=z := by
  unfold ask val;split_ifs <;> simp_all <;> omega
end Lit

def eval (b : Net) (i : ℕ) : Table := fun x y => (b x y).val i

def adjust (U : ℕ) (a b c : Lit) (z : ℤ) :=
  if b.w=0 ∨ c.w=0 then Lit.ask U a z else
  let g := b.w.natAbs * c.w.natAbs
  let x := if b.w>0 then b.s else minus U b.s
  let y := if c.w>0 then c.s else minus U c.s
  (x &&& y &&& Lit.ask U a (z-g)) |||
  (minus U (x ||| y) &&& Lit.ask U a (z+g)) |||
  ((x ^^^ y) &&& Lit.ask U a z)

lemma xor_iff (i x y) : bit i (x ^^^ y) ↔ (bit i x ∧ ¬bit i y ∨ ¬bit i x ∧ bit i y) := by
  unfold bit;rw [Nat.testBit_xor];cases x.testBit i <;> cases y.testBit i <;> decide

lemma adjust_iff {U i} (u : bit i U) (a b c : Lit) (z : ℤ) : bit i (adjust U a b c z) ↔
    a.val i + pos (b.val i) * pos (c.val i) - pos (-b.val i) * pos (-c.val i) = z := by
  unfold adjust;split
  next h =>
    rcases h with h|h
    · have x : b.val i = 0 := by rw [←abs_eq_zero,b.abs,h,abs_zero]
      simp [Lit.ask_iff u,x,pos]
    have x : c.val i = 0 := by rw [←abs_eq_zero,c.abs,h,abs_zero]
    simp [Lit.ask_iff u,x,pos]
  next h =>
    push Not at h
    have aux (b : Lit) (l : b.w ≠ 0) : bit i (if b.w>0 then b.s else minus U b.s) ↔ b.val i > 0 := by
      unfold Lit.val;split_ifs <;> simp_all <;> omega
    simp only [lor,land,diff,xor_iff,Lit.ask_iff u,aux _ h.1,aux _ h.2,u,true_and,Nat.cast_mul,Int.natCast_natAbs]
    rw [←b.abs i,←c.abs i]
    have l : b.val i ≠ 0 := by rw [←abs_ne_zero,b.abs];exact abs_ne_zero.mpr h.1
    have r : c.val i ≠ 0 := by rw [←abs_ne_zero,c.abs];exact abs_ne_zero.mpr h.2
    rcases lt_or_gt_of_ne l with x|x <;> rcases lt_or_gt_of_ne r with y|y <;>
      simp [pos,abs_of_neg,abs_of_pos,x,y,x.not_gt,y.not_gt,le_of_lt] <;> ring_nf <;> omega

def query (U : ℕ) (b : Net) (k : ℕ) : Query := fun x y z =>
  if x=k ∨ y=k then Lit.ask U (b x y) (-z) else adjust U (b x y) (b x k) (b k y) z

variable {n m U i k : ℕ} {B : Mat n} {v : ℕ → Fin n}
def Reflects (B : Mat n) (m : ℕ) (v : ℕ → Fin n) (N : Query) (i : ℕ) :=
  ∀ x y, x < m → y < m → ∀ z, bit i (N x y z) ↔ B (v x) (v y)=z

lemma query_iff (u : bit i U) {b : Net} (h : Shows B m v (eval b i)) (l : k < m) :
    Reflects (mutate (v k) B) m v (query U b k) i := by
  intro x y a c z
  have t (w) (e : w < m) : v w=v k ↔ w=k := ⟨h.1 _ _ e l,fun g => by rw [g]⟩
  unfold query
  rw [mutate];simp only [t x a,t y c,h.2 _ _ a c,h.2 _ _ a l,h.2 _ _ l c,eval]
  split
  · rw [Lit.ask_iff u];omega
  exact adjust_iff u _ _ _ _
end QuiverMutation.Seven.Endgame
