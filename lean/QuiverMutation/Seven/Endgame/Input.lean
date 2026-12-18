import QuiverMutation.Seven.Endgame.Output
namespace QuiverMutation.Seven.Endgame
open Mask Patterns

def across (u : Shape) (r : Fin 3) (i : ℕ) := if r=0 then i else u.h+i
def dims (u : Shape) := u.h + u.c + 2

def headOK (d : ℕ) (u : Shape) :=
  if u.h=0 then full d else
    let x := union (List.range u.h) (col d)
    if u.kind.twin then x &&& union (List.range u.h) (fun j => minus (full d) (col d j)) else x

/-- Core signs of the three optional unforced edges. -/
def flex (k : Kind) (z x y : ℤ) (i j : ℕ) : ℤ :=
  let C := k.core i j
  if |C| = 3 then
    let w := if max i j = 3 && k.conn=1 then z else if max i j = k.tip+1 then x else y
    if i < j then w else -w
  else C

def stemSign (s : Stem) : ℤ := if s = .down then -1 else 1
def leftSign (t : Tip) : ℤ := if t = .inOut ∨ t = .inward then -1 else 1
def rightSign (t : Tip) : ℤ := if t = .outIn ∨ t = .inward then -1 else 1

def facts (a : Tag) :=
  (∀ i j : Fin a.kind.count, flex a.kind (stemSign a.s) (leftSign a.t) (rightSign a.t) i.val j.val = a.core i j) ∧
  (a.kind.conn ≠ 1 → stemSign a.s = 1) ∧
  (a.first 0 = 1) ∧ (a.kind.twin → a.last 0 = -1) ∧ (a.first 2 = 1 ∧ a.last 2 = 1)
instance (a) : Decidable (facts a) := by unfold facts;infer_instance
set_option maxHeartbeats 12000000 in
lemma tag_facts (a : Tag) : facts a := by
  cases a with
  | twin => decide +kernel
  | reg h s t => cases h <;> cases s <;> cases t <;> decide +kernel

def mainEdge (u : Shape) (d i j : ℕ) : Lit :=
  let k := u.kind
  let c := k.core i j
  if |c| = 3 then
    let a := if max i j = 3 && k.conn=1 then u.h else
      if max i j = k.tip+1 then u.h+u.c else u.h+u.c+1
    ⟨if i<j then 1 else -1,col d a⟩
  else Lit.fixed (full d) c

def wireAt (u : Shape) (d : ℕ) (r : Fin 3) (i : ℕ) : Lit :=
  ⟨1, if r=2 then full d else col d (across u r i)⟩

def diagram (u : Shape) (d : ℕ) : Net := fun i j =>
  let mid (x y : ℕ) :=
    let r := u.which x
    let p := u.pos x
    if y = u.pt r (p-1) then (wireAt u d r (p-1)).rev else if y = u.pt r (p+1) then wireAt u d r p
    else Lit.fixed (full d) 0
  if u.kind.count ≤ i then mid i j else if u.kind.count ≤ j then (mid j i).rev else mainEdge u d i j

variable {i d : ℕ} {u : Shape} {a : Tag} {P : Fin 3 → ℕ → ℤ}

def polarity (u : Shape) (a : Tag) (P : Fin 3 → ℕ → ℤ) (j : ℕ) :=
  if j < u.h then P 0 j = 1 else if j < u.h+u.c then
    if u.c=1 then stemSign a.s = 1 else P 1 (j-u.h) = 1
  else if j = u.h+u.c then leftSign a.t = 1 else rightSign a.t = 1
structure Codes (u : Shape) (a : Tag) (P : Fin 3 → ℕ → ℤ) (i d : ℕ) : Prop where
  data : Data u a P
  bits : bit i (full d)
  match_bits : ∀ j < dims u, bit i (col d j) ↔ polarity u a P j

namespace Codes
variable (b : Codes u a P i d)
include b
lemma head : bit i (headOK d u) := by
  have f := tag_facts a
  unfold headOK;split
  · exact b.bits
  next z =>
    have h : u.kind.enabled 0 := by simp [Shape.kind,Kind.enabled,z]
    have q := (b.data.signs 0 h 1).mpr (.inl f.2.2.1.symm)
    obtain ⟨j,l,t⟩ := q
    change j < u.h at l
    have r : bit i (union (List.range u.h) (col d)) := by
      rw [union_iff];exact ⟨j,List.mem_range.mpr l,(b.match_bits j (by unfold dims;omega)).mpr (by simp [polarity,l,t])⟩
    split
    next g =>
      obtain ⟨j,l,t⟩ := (b.data.signs 0 h (-1)).mpr (.inr (f.2.2.2.1 (by rwa [←b.data.tag])).symm)
      change j < u.h at l
      rw [land,union_iff,union_iff]
      refine ⟨(union_iff _ _ _).mp r,j,List.mem_range.mpr l,?_⟩
      rw [diff,b.match_bits _ (by unfold dims;omega)];simp [polarity,l,t,b.bits]
    exact r

lemma edge (r) (l) (e : u.kind.enabled r) (z : l < u.len r) : (wireAt u d r l).val i = P r l := by
  have abs := b.data.abs e z
  have two := (u.on b.data.ok r).mp e
  have h : bit i (wireAt u d r l).s ↔ P r l = 1 := by
    fin_cases r
    · change l < u.h at z
      change bit i (col d l) ↔ _; rw [b.match_bits _ (by unfold dims;omega)];simp [polarity,z]
    · change l < u.c at z;change 2 ≤ u.c at two
      change bit i (col d (u.h+l)) ↔ _;rw [b.match_bits _ (by unfold dims;omega)]
      simp [polarity,show u.h+l < u.h+u.c by omega,show u.c ≠ 1 by omega]
    · obtain ⟨v,w⟩ := (tag_facts a).2.2.2.2
      have p := (b.data.signs _ e _).mp ⟨l,z,rfl⟩
      change P 2 l = a.first 2 ∨ P 2 l = a.last 2 at p
      exact iff_of_true b.bits (by simpa only [v,w,or_self] using p)
  rw [Lit.val,if_congr h rfl rfl];change (if P r l = 1 then (1:ℤ) else -1) = _
  rcases isUnit_sign abs with g|g <;> simp [g]

lemma base (x y) (l : x < u.kind.count) (t : y < u.kind.count) : (mainEdge u d x y).val i = a.core x y := by
  have g := b.data.tag
  have e := (tag_facts a).1 ⟨x,g ▸ l⟩ ⟨y,g ▸ t⟩
  change flex a.kind (stemSign a.s) (leftSign a.t) (rightSign a.t) x y = _ at e
  rw [←e,←g,flex,mainEdge];dsimp only;split
  next h =>
    have cs : max x y = 3 ∧ u.kind.conn=1 → u.c=1 := by
      intro q;have z := q.2;unfold Shape.kind at z;simp only at z;split_ifs at z <;> first | omega | contradiction
    simp only [Lit.val,Bool.and_eq_true, decide_eq_true_eq]
    by_cases r : max x y=3 ∧ u.kind.conn=1
    · have z := cs r
      have t := b.match_bits u.h (by unfold dims;omega)
      simp [polarity,z] at t
      rw [if_pos r,if_pos r]; simp only [t];unfold stemSign;split_ifs <;> norm_num <;> contradiction
    rw [if_neg r,if_neg r]
    by_cases m : max x y=u.kind.tip+1
    · have t := b.match_bits (u.h+u.c) (by unfold dims;omega)
      simp [polarity] at t
      rw [if_pos m,if_pos m];simp only [t];unfold leftSign;split_ifs <;> norm_num <;> contradiction
    have t := b.match_bits (u.h+u.c+1) (by unfold dims;omega)
    simp [polarity,show ¬u.h+u.c+1<u.h by omega] at t
    rw [if_neg m,if_neg m];simp only [t];unfold rightSign;split_ifs <;> norm_num <;> contradiction
  exact Lit.fixed_eq b.bits _
end Codes
end QuiverMutation.Seven.Endgame
