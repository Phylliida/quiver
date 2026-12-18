import QuiverMutation.Seven.Endgame.Diagram
namespace QuiverMutation.Seven.Endgame
open Patterns
variable {n : ℕ} {B : Mat n} {a : Tag} {U : Set (Fin n)} {u : Shape} {M : Table}

/-- No extra connections from interior labels onto the selected set. -/
def Sparse (u : Shape) (M : Table) :=
  ∀ i, u.kind.count ≤ i → i < u.size → ∀ j, j < u.size →
    j ≠ u.pt (u.which i) (u.pos i-1) → j ≠ u.pt (u.which i) (u.pos i+1) → M i j = 0

structure Display (u : Shape) (M : Table) (a : Tag) : Prop extends Data u a (fun r => line u r M) where
  core : ∀ i j, i < u.kind.count → j < u.kind.count → M i j = a.core i j
  spare : Sparse u M

lemma Shape.different (h : u.ok) (r) (e : u.kind.enabled r) : u.kind.src r ≠ u.kind.dst r := by
  have v := h.2;generalize u.kind = k at *;revert e v
  rcases k with ⟨b,i,j⟩
  cases b <;> fin_cases i <;> fin_cases j <;> fin_cases r <;> decide +kernel

lemma Shape.pt_ne (h : u.ok) (r) (e : u.kind.enabled r) {i j} (l : i < j) (t : j ≤ u.len r) :
    u.pt r i ≠ u.pt r j := by
  obtain ⟨x,y⟩ := u.ends h r e
  by_cases a : i=0
  · rw [a,pt,if_pos rfl]
    rcases t.lt_or_eq with v|v
    · have := (u.middle (by omega) v).1;omega
    rw [pt,if_neg (by omega),if_pos v];exact u.different h r e
  have p := u.middle (by omega) (l.trans_le t)
  rcases t.lt_or_eq with v|v
  · have q := u.middle (by omega) v
    intro eq;have := (p.2.2.2.symm.trans (congrArg _ eq)).trans q.2.2.2;omega
  have z := p.1; rw [show u.pt r j = u.kind.dst r by rw [pt,if_neg (by omega),if_pos v]];omega

/-- Equality of all labelled entries, not merely inclusion of a subgraph. -/
def Shows (B : Mat n) (N : ℕ) (v : ℕ → Fin n) (M : Table) :=
  (∀ i j, i < N → j < N → v i = v j → i=j) ∧
  ∀ i j, i < N → j < N → B (v i) (v j) = M i j

lemma Display.forbidden (d : Display u M a) {v} (showing : Shows B u.size v M) : Forbidden B := by
  let p := fun r i => v (u.pt r i)
  let U := {x | ∃ i < u.size, v i = x}
  have on (r) (h : a.kind.enabled r) : u.kind.enabled r := by rw [d.tag];exact h
  have pt (r) (h : a.kind.enabled r) i := u.pt_lt d.ok r (on _ h) i
  have mk (r) (h : a.kind.enabled r) {x} (in_ : Inside (p r) (u.len r) x) :
      ∃ i < u.size, v i = x ∧ u.kind.count ≤ i ∧ u.which i = r := by
    obtain ⟨i,l,w,rfl⟩ := in_
    have t := u.middle l w
    exact ⟨_,pt r h i w.le,rfl,t.1,t.2.2.1⟩
  have edge (r) (h : a.kind.enabled r) (i) (l : i < u.len r) :
      B (p r i) (p r (i+1)) = line u r M i := showing.2 _ _ (pt r h i l.le) (pt r h _ l)
  have lt (i) (h : i < a.kind.count) : i < u.size := u.small _ (by rw [d.tag];exact h)
  suffices Nonempty (Pose B a U) from this.elim Pose.forbid
  refine ⟨v,p,u.len,fun i h => ⟨i,lt i h,rfl⟩,fun i j l t => showing.1 i j (lt _ l) (lt _ t),?_,?_,?_,?_,?_⟩
  · intro i j l t;exact (showing.2 i j (lt _ l) (lt _ t)).trans (d.core i j (d.tag.symm ▸ l) (d.tag.symm ▸ t))
  · intro r h
    refine ⟨(u.on d.ok r).mp (on _ h),fun i l => ⟨_,pt r h i l,rfl⟩,?_,?_,?_⟩
    · intro i j l t eq
      exact u.pt_ne d.ok r (on _ h) l t (showing.1 _ _ (pt r h _ (l.le.trans t)) (pt r h _ t) eq)
    · intro i l;rw [edge r h i l];exact d.toData.abs (on r h) l
    rintro i l t _ ⟨j,hj,rfl⟩ left right
    obtain ⟨b,c,w,z⟩ := u.middle l t
    change B (v (u.pt r i)) (v j) = 0
    rw [showing.2 _ _ c hj];apply d.spare _ b c j hj <;> rw [w,z]
    · exact fun e => left (congrArg v e)
    exact fun e => right (congrArg v e)
  · intro r h i l mem; obtain ⟨j,t,e,b,_⟩ := mk r h mem
    have eq := showing.1 _ _ t (lt i l) e;rw [d.tag] at b;omega
  · intro r h s t ne x g q
    obtain ⟨i,l,z,_,e⟩ := mk _ h g;obtain ⟨j,w,y,_,u⟩ := mk _ t q
    have eq := showing.1 _ _ l w (z.trans y.symm);rw [eq,u] at e;contradiction
  intro r h;have e := (u.on d.ok r).mp (on _ h)
  refine ⟨by simp [p,Shape.pt,d.tag],by simp [p,Shape.pt,d.tag,show u.len r ≠ 0 by omega],?_⟩
  intro x;rw [←d.signs _ (on r h)];unfold Seen
  exact exists_congr fun i => and_congr_right fun l => by rw [edge r h _ l]
end QuiverMutation.Seven.Endgame
