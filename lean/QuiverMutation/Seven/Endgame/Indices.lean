import QuiverMutation.Seven.Endgame.Present
namespace QuiverMutation.Seven.Endgame
open Patterns Subdivision
variable {n : ℕ} {B : Mat n} {a : Tag} {U : Set (Fin n)} {u : Shape}

def label (u : Shape) (v : ℕ → Fin n) (p : Fin 3 → ℕ → Fin n) (i : ℕ) :=
  if i < u.kind.count then v i else p (u.which i) (u.pos i)

lemma Shape.small (u : Shape) (i) (l : i < u.kind.count) : i < u.size := by unfold size;omega
lemma Shape.active (h : u.ok) (i) (l : u.kind.count ≤ i) (t : i < u.size) : u.kind.enabled (u.which i) :=
  (u.on h _).mpr (by have := u.rest i l t;omega)

namespace Pose
variable (b : Pose B a U) (hk : u.kind = a.kind) (ok : u.ok)
  (hl : ∀ j, a.kind.enabled j → u.len j = b.len j)
include hk ok hl
lemma item (i) (l : a.kind.count ≤ i) (t : i < u.size) : a.kind.enabled (u.which i) ∧
    Inside (b.p (u.which i)) (b.len (u.which i)) (label u b.v b.p i) := by
  rw [←hk] at l
  have e := u.rest i l t
  have v := u.active ok _ l t;rw [hk] at v
  exact ⟨v,_,e.1,by rw [←hl _ v];exact e.2.1,by rw [label,if_neg (by omega)]⟩

lemma mem (i) (t : i < u.size) : label u b.v b.p i ∈ U := by
  by_cases h : i < a.kind.count
  · rw [label,if_pos (hk.symm ▸ h)];exact b.inc _ h
  obtain ⟨e,j,_,l,eq⟩ := b.item hk ok hl _ (by omega) t
  rw [←eq];exact (b.wire _ e).inc j l.le

lemma distinct (i j) (l : i < u.size) (t : j < u.size) (eq : label u b.v b.p i = label u b.v b.p j) : i=j := by
  by_cases x : i < a.kind.count
  · rw [label,if_pos (hk.symm ▸ x)] at eq
    by_cases y : j < a.kind.count
    · rw [label,if_pos (hk.symm ▸ y)] at eq;exact b.inj _ _ x y eq
    obtain ⟨e,r⟩ := b.item hk ok hl _ (by omega) t
    exact (b.new _ e _ x (eq.symm ▸ r)).elim
  obtain ⟨e,r⟩ := b.item hk ok hl _ (by omega) l
  rw [eq] at r
  by_cases y : j < a.kind.count
  · rw [label,if_pos (hk.symm ▸ y)] at r;exact (b.new _ e _ y r).elim
  obtain ⟨v,q⟩ := b.item hk ok hl _ (by omega) t
  by_cases h : u.which i = u.which j
  swap
  · exact (b.disj _ e _ v (Ne.symm h) _ r q).elim
  rw [←hk] at x y
  obtain ⟨_,hi,p⟩ := u.rest i (by omega) l
  obtain ⟨_,hj,s⟩ := u.rest j (by omega) t
  rw [label,if_neg x,label,if_neg y,h] at eq
  rw [h,hl _ v] at hi;rw [hl _ v] at hj
  have a := Subdivision.String_eq (b.wire _ v) hi.le hj.le eq
  rw [h,a,s] at p;exact p.symm

lemma path (r) (e : a.kind.enabled r) (i) (l : i ≤ u.len r) :
    label u b.v b.p (u.pt r i) = b.p r i := by
  have y : u.kind.enabled r := hk.symm ▸ e
  obtain ⟨x,z⟩ := u.ends ok r y
  obtain ⟨p,q,_⟩ := b.ends _ e
  by_cases eq : i = 0
  · rw [eq,Shape.pt,if_pos rfl,label,if_pos x,p,hk]
  rcases l.lt_or_eq with t|t
  · obtain ⟨a,_,b',c⟩ := u.middle (by omega) t
    rw [label,if_neg (by omega),b',c]
  rw [Shape.pt,if_neg eq,if_pos t,label,if_pos z,t,hl r e,q,hk]
end Pose

end QuiverMutation.Seven.Endgame
