import QuiverMutation.Seven.Wheel.Choice

/-! # Entries on the ports

Before undoing the hub mutation, the rim directions and the spoke
directions fix the port matrix. In the two-spoke case the last row and
column are unused. -/
namespace QuiverMutation.Seven.Wheel
open Patterns FiniteType

def before (h : Head) (e : End) : Mat 5 :=
  let a : ℤ := if h = .double then 1 else 0
  let b : ℤ := if e = .two then -1 else 0
  let c : ℤ := if e = .leaves then -1 else 0
  let z := b+1
  !![0,a,1,b,-1; -a,0,-1,1,0; -1,1,0,-z,1; -b,-1,z,0,c; 1,0,-1,-c,0]

lemma checked (h : Head) (e : End) : IsSkew (before h e) ∧ ∀ i j, live e i → live e j →
    mutate 2 (before h e) i j = code h e i j := by
  unfold live; cases h <;> cases e <;> decide +kernel

namespace Choice
variable {n d r : ℕ} {M T : Mat n} {k : Fin n} {f : ℕ → Fin n}
  {h : Head} {e : End} (c : Choice M T k f d r h e)
include c
lemma hasY (v : live e 4) : r+3 ≤ d := by
  have u := c.short; have z : e ≠ .two := v.resolve_right (by simp)
  have := mt c.two.mpr z;omega

lemma ba : M (f r) (f 0) = if h = .double then 1 else 0 := by
  have l := c.pos;have g := c.short
  rw [c.hub.sk (f 0)];split
  next z =>
    have t := c.dbl.mp z
    obtain ⟨i,x,y⟩ := c.wrong g
    rw [show i=0 by omega] at y
    rw [t,c.unit_neg y];decide
  next z =>
    have := mt c.dbl.mpr z
    rw [c.gap 0 r (by omega) (by omega) (by omega),neg_zero]
lemma bx : M (f r) (f (d-1)) = if e = .two then -1 else 0 := by
  have l := c.pos;have g := c.short
  split
  next z => have := c.two.mp z;rw [show d-1=r+1 by omega];exact (c.lone this).2.1
  next z => have := mt c.two.mpr z;exact c.gap r _ (by omega) (by omega) (by omega)
lemma ax : M (f 0) (f (d-1)) = 1 := by
  have g := c.short;rw [c.hub.sk (f (d-1))]
  rcases g.lt_or_eq with t|t
  · rw [(c.back (c.side_right t)).2];decide
  · rw [show d-1=r+1 by omega,(c.lone t).2.2];decide
lemma kx : M k (f (d-1)) = -((if e = .two then (-1:ℤ) else 0)+1) := by
  have g := c.short;split
  next z => have := c.two.mp z;rw [show d-1=r+1 by omega,(c.lone this).1];decide
  next z => have := mt c.two.mpr z;exact (c.back (c.side_right (by omega))).1
lemma xy (v : live e 4) : M (f (d-1)) (f (r+1)) = if e = .leaves then -1 else 0 := by
  have g := c.hasY v;have len := c.pos
  rw [c.hub.sk (f (r+1))];split
  next z =>
    have u : ¬r+4 ≤ d := by rw [←c.circ,z];decide
    rw [show d-1=r+1+1 by omega,c.spine g (r+1) le_rfl (by omega)]
  next z =>
    have h : e = .circle := by have : e ≠ .two := v.resolve_right (by simp);cases e <;> simp_all
    have l := c.circ.mp h;rw [c.gap _ _ (by omega) (by omega) (by omega),neg_zero]

lemma upper (i j : Fin 5) (l : i < j) (v : live e j) :
    M (port k f d r i) (port k f d r j) = before h e i j := by
  have g := c.short;have q := c.pos
  fin_cases i <;> fin_cases j <;> try (exfalso;revert l;decide)
  · exact c.ba
  · change M (f r) k = (1:ℤ);rw [c.hub.sk k,c.unit_neg c.into];decide
  · exact c.bx
  · exact (c.front (c.side_left (c.hasY v))).2
  · change M (f 0) k = (-1:ℤ);rw [c.hub.sk k,c.unit_pos c.out]
  · exact c.ax
  · have := c.hasY v;exact c.gap 0 (r+1) (by omega) (by omega) (by omega)
  · exact c.kx
  · exact (c.front (c.side_left (c.hasY v))).1
  · exact c.xy v
lemma pre (i j) (u : live e i) (v : live e j) :
    M (port k f d r i) (port k f d r j) = before h e i j := by
  rcases lt_trichotomy i j with a|a|a
  · exact c.upper _ _ a v
  · subst j;have := c.hub.sk (port k f d r i) (port k f d r i);have := (checked h e).1 i i;omega
  · rw [c.hub.sk,c.upper j i a u,(checked h e).1 i j,neg_neg]
lemma core (i j) (u : live e i) (v : live e j) :
    mutate k M (port k f d r i) (port k f d r j) = code h e i j := by
  have z : live e 2 := .inr (by decide)
  have eq (i) (t : live e i) : port k f d r i = k ↔ i = 2 :=
    ⟨c.port_inj i 2 t z,fun g => by rw [g];rfl⟩
  rw [← (checked h e).2 i j u v];simp only [mutate,eq i u,eq j v,c.pre _ _ u v,
    show M (port k f d r i) k = _ from c.pre _ 2 u z,show M k (port k f d r j) = _ from c.pre 2 _ z v]
end Choice
end QuiverMutation.Seven.Wheel
