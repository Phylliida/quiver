import QuiverMutation.Seven.Wheel.Core

/-! # The two actual, unbounded strings of the reconstructed pattern -/
namespace QuiverMutation.Seven.Wheel
open Patterns FiniteType
variable {n d r : ℕ} {M T : Mat n} {k : Fin n} {f : ℕ → Fin n} {h : Head} {e : End}

namespace Choice
variable (c : Choice M T k f d r h e)
include c

lemma strip {a b : ℕ} (le : a+b < d) (lo : 2 ≤ b)
    (clear : ∀ j, a < j → j < a+b → M k (f j) = 0) :
    StringPath (mutate k M) (vertices k f d) (fun i => f (a+i)) b ∧
    ∀ i < b, mutate k M (f (a+i)) (f (a+(i+1))) = M (f (a+i)) (f (a+i+1)) := by
  have sk := c.hub.sk
  have eq (i) (u : i < b) : mutate k M (f (a+i)) (f (a+(i+1))) = M (f (a+i)) (f (a+i+1)) := by
    rw [←Nat.add_assoc]
    apply unchanged (c.away _ (by omega)) (c.away _ (by omega))
    by_cases z : i = 0
    · exact .inr (clear _ (by omega) (by omega))
    rw [sk k,clear _ (by omega) (by omega),neg_zero]; exact .inl rfl
  refine ⟨⟨lo,fun i l => .inr ⟨a+i,by omega,rfl⟩,?_,?_,?_⟩,eq⟩
  · intro i j l u; exact c.inj _ _ (by omega) (by omega) (by omega)
  · intro i l;rw [eq i l]
    have small := c.simple (f (a+i)) (f (a+i+1))
    have pos := abs_pos.mpr (c.edge (a+i) (by omega));omega
  intro i p q x m l v
  have z := clear (a+i) (by omega) (by omega)
  rcases m with ex | ⟨j,t,rfl⟩
  · rw [ex,mutate_isSkew sk k,mutate_apply_k_left,z,neg_zero,neg_zero]
  have n1 : j ≠ a+(i-1) := fun g => l (congrArg f g)
  have n2 : j ≠ a+(i+1) := fun g => v (congrArg f g)
  rw [unchanged (c.away _ (by omega)) (c.away _ t.le) (.inl (by rw [sk k,z,neg_zero]))]
  rcases lt_trichotomy (a+i) j with u|u|u
  · exact c.gap _ _ (by omega) t.le (by omega)
  · rw [u];have := sk (f j) (f j);omega
  rw [sk,c.gap _ _ (by omega) (by omega) (by omega),neg_zero]

lemma strings (i) (u : enabled h e i) :
    StringPath (mutate k M) (vertices k f d) (wire f r i) (width d r i) ∧
    ∀ t < width d r i, mutate k M (wire f r i t) (wire f r i (t+1)) =
      M (wire f r i t) (wire f r i (t+1)) := by
  have s := c.short
  cases i
  · exact c.strip (a:=0) (b:=r) (by omega) (c.nonhead u) (fun j l b => c.mid _ (by omega) (by omega))
  have := c.nonend u
  exact c.strip (a:=r+1) (b:=d-1-(r+1)) (by omega) (by omega) (fun j l b => c.no_inner _ (by omega) (by omega))

lemma fresh (i : Bool) (j) : ¬Inside (wire f r i) (width d r i) (port k f d r j) := by
  rintro ⟨a,l,b,eq⟩
  have t := c.short; have r0 := c.pos
  cases i <;> simp [width] at b <;> simp [wire] at eq
  all_goals fin_cases j <;> simp [port] at eq
  all_goals first | exact (c.away _ (by omega) eq) | have := c.same (by omega) (by omega) eq;omega

lemma disj (x) (a : Inside (wire f r false) (width d r false) x) :
    ¬ Inside (wire f r true) (width d r true) x := by
  obtain ⟨i,u,v,rfl⟩ := a
  rintro ⟨j,l,g,eq⟩;simp [width] at g v;simp [wire] at eq
  have := c.short;have := c.same (by omega) (by omega) eq;omega

lemma alphabet (i) (u : enabled h e i) :
    Alphabet (mutate k M) (wire f r i) (width d r i) (first h i) (last i) := by
  obtain ⟨path,step⟩ := c.strings i u
  cases i
  · have neg : Seen (mutate k M) (wire f r false) (width d r false) (-1) := by
      obtain ⟨j,l,t⟩ := c.wrong c.short
      refine ⟨j,l,?_⟩;rw [step j l];simp [wire,c.unit_neg t]
    have pos : Seen (mutate k M) (wire f r false) (width d r false) 1 ↔ h = .mixed := by
      rw [c.mixedH];unfold Seen
      refine exists_congr fun i => and_congr_right fun l => ?_
      rw [step i l];simp [wire]; exact ⟨fun t => by omega,c.unit_pos⟩
    intro v;constructor
    · rintro ⟨j,l,rfl⟩
      rcases isUnit_sign (path.unit j l) with a|a
      · left;have t := pos.mp ⟨j,l,a⟩; simp [first,a,t]
      · exact .inr a
    rintro (rfl|rfl)
    · by_cases a : h = .mixed
      · simpa [first,a] using pos.mpr a
      simpa [first,a] using neg
    exact neg
  · have len := c.nonend u
    have eq (j) (l : j < width d r true) : mutate k M (wire f r true j) (wire f r true (j+1)) = 1 := by
      rw [step j l];simp [wire];simp [width] at l;exact c.spine (by omega) _ (by omega) (by omega)
    intro v;constructor
    · rintro ⟨j,l,rfl⟩; exact .inl (eq _ l)
    rintro (rfl|rfl) <;> exact ⟨0,by have := path.len;omega,eq 0 (by have := path.len;omega)⟩

lemma ports : Ports (mutate k M) h e (vertices k f d) (port k f d r) (wire f r) (width d r) := by
  refine ⟨c.inc,c.port_inj,c.core,fun i u => (c.strings i u).1,fun i _ j _ => c.fresh i j,c.disj,?_⟩
  intro i u;refine ⟨?_,?_,c.alphabet i u⟩
  · cases i <;> simp [wire,fromP,port]
  · cases i
    · simp [wire,width,toP,port]
    have t := c.nonend u
    simp [wire,width,toP,port,Nat.add_sub_of_le (show r+1 ≤ d-1 by omega)]
end Choice

theorem Sector.forbidden (s : Sector M T k f d r) : Forbidden (mutate k M) := by
  obtain ⟨h,e,c⟩ := s.choose
  exact c.ports.forbidden c.pair
end QuiverMutation.Seven.Wheel
