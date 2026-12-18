import QuiverMutation.Seven.Wheel.Decoder

namespace QuiverMutation.Seven.Wheel
open Patterns FiniteType
variable {n d r : ℕ} {M T : Mat n} {k : Fin n} {f : ℕ → Fin n}

lemma Sector.turn (s : Sector M T k f d r) (two : r+2=d) : ∃ i < r, 0 < M (f i) (f (i+1)) := by
  have len := s.len
  have g : Gap M k f d r d := by
    refine ⟨by omega, le_rfl, s.into.ne, by rw [s.close];exact s.out.ne',?_⟩
    intro i x y;rw [show i = r+1 by omega]; exact (s.lone two).1
  have odd := (g.equation s.hub s.toTour (by omega)).mpr (s.other g le_rfl (by omega) (by omega))
  have ev := mt (s.hub.rule _ s.arc).mp s.mixed
  rw [rim_count,s.hub.cp.1 (f r) k,Nat.odd_iff] at ev
  rw [s.close,Nat.odd_iff] at odd
  have o : Odd (edgeSum T f d) := by rw [gap_sum T f s.lt.le,Nat.odd_iff];omega
  by_contra! fail
  refine s.bad (iff_of_true o (.inr ?_))
  intro i hi
  by_cases l : i < r
  · exact lt_of_le_of_ne (fail i l) (s.edge i hi)
  obtain ⟨_,z,w⟩ := s.lone two
  rcases eq_or_lt_of_le (not_lt.mp l) with e|e
  · rw [←e,z];decide
  rw [show i=r+1 by omega,two,s.close,w];decide

structure Choice (M T : Mat n) (k : Fin n) (f : ℕ → Fin n) (d r : ℕ) (h : Head) (e : End) : Prop
    extends Sector M T k f d r where
  dbl : h = .double ↔ r = 1
  mixedH : h = .mixed ↔ ∃ i < r, 0 < M (f i) (f (i+1))
  two : e = .two ↔ r+2=d
  circ : e = .circle ↔ r+4 ≤ d

lemma Sector.choose (s : Sector M T k f d r) : ∃ h e, Choice M T k f d r h e := by
  classical
  let e := if r+2=d then End.two else if r+4 ≤ d then End.circle else End.leaves
  have t : e = .two ↔ r+2=d := by unfold e;split_ifs <;> simp_all
  have c : e = .circle ↔ r+4 ≤ d := by unfold e;split_ifs <;> simp_all;omega
  by_cases u : r=1
  · have b := s.wrong s.short
    obtain ⟨i,l,w⟩ := b
    refine ⟨.double,e,s,by simp [u],?_,t,c⟩
    simp only [reduceCtorEq,false_iff,not_exists,not_and]
    intro j a;rw [show j=i by omega];exact w.not_gt
  by_cases m : ∃ i < r, 0 < M (f i) (f (i+1))
  · exact ⟨.mixed,e,s,by simp [u],by simp [m],t,c⟩
  exact ⟨.forward,e,s,by simp [u],by simp [m],t,c⟩

def vertices (k : Fin n) (f : ℕ → Fin n) (d : ℕ) : Set (Fin n) :=
  {x | x = k ∨ ∃ i < d, f i = x}

def port (k : Fin n) (f : ℕ → Fin n) (d r : ℕ) : Fin 5 → Fin n :=
  ![f r,f 0,k,f (d-1),f (r+1)]

def wire (f : ℕ → Fin n) (r : ℕ) (j : Bool) (i : ℕ) := f ((if j then r+1 else 0)+i)
def width (d r : ℕ) (j : Bool) := if j then d-1-(r+1) else r

namespace Choice
variable {h : Head} {e : End} (c : Choice M T k f d r h e)
include c
lemma pair : e = .two → h = .mixed := fun b => c.mixedH.mpr (c.toSector.turn (c.two.mp b))
lemma nonhead (u : enabled h e false) : 2 ≤ r := by
  have t := c.dbl;have := c.pos;unfold enabled at u;simp only [Bool.false_eq_true,false_and,false_or,true_and] at u;have ne : r ≠ 1 := mt t.mpr u;omega
lemma nonend (u : enabled h e true) : r+4 ≤ d := by
  apply c.circ.mp;simpa [enabled] using u
lemma inc (i) (_ : live e i) : port k f d r i ∈ vertices k f d := by
  have q := c.short
  fin_cases i
  · exact .inr ⟨r,by omega,rfl⟩
  · exact .inr ⟨0,by omega,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨d-1,by omega,rfl⟩
  · exact .inr ⟨r+1,by omega,rfl⟩
lemma same {i j} (l : i < d) (u : j < d) (eq : f i = f j) : i = j := by
  rcases lt_trichotomy i j with t|t|t
  · exact (c.inj i j t u.le (by omega) eq).elim
  · exact t
  · exact (c.inj j i t l.le (by omega) eq.symm).elim
lemma port_inj (i j) (li : live e i) (lj : live e j) (eq : port k f d r i = port k f d r j) : i = j := by
  have l := c.pos;have u := c.short
  have t := c.two
  have a : f r ≠ k := c.away _ (by omega)
  have b : f 0 ≠ k := c.away _ (by omega)
  have z : f (d-1) ≠ k := c.away _ (by omega)
  have g : f (r+1) ≠ k := c.away _ (by omega)
  fin_cases i <;> fin_cases j <;> first | rfl | skip
  all_goals simp [port] at eq
  all_goals first | contradiction | exact (a eq.symm).elim | exact (b eq.symm).elim | exact (z eq.symm).elim | exact (g eq.symm).elim | skip
  all_goals have h := c.same (by omega) (by omega) eq
  all_goals simp [live,t] at li lj;omega
end Choice
end QuiverMutation.Seven.Wheel
