import QuiverMutation.Seven.Endgame.Book

namespace QuiverMutation.Seven.Endgame
open Patterns Subdivision
variable {n : ℕ} {B : Mat n} {a : Tag} {U : Set (Fin n)} {z : Fin n}
  {p : ℕ → Fin n} {d : ℕ}

def back (p : ℕ → Fin n) (d i : ℕ) := p (d-i)
lemma reverse_inside {x} : Inside (back p d) d x ↔ Inside p d x := by
  constructor
  · rintro ⟨i,l,u,rfl⟩;exact ⟨d-i,by omega,by omega,rfl⟩
  rintro ⟨i,l,u,rfl⟩;exact ⟨d-i,by omega,by omega,by unfold back;rw [Nat.sub_sub_self u.le]⟩

lemma reverse_path (sk : IsSkew B) (w : StringPath B U p d) : StringPath B U (back p d) d := by
  refine ⟨w.len,fun _ _ => w.inc _ (by omega),?_,?_,?_⟩
  · intro i j l u;exact (w.inj (d-j) (d-i) (by omega) (by omega)).symm
  · intro i l;unfold back;rw [sk,abs_neg,show d-i=d-(i+1)+1 by omega];exact w.unit _ (by omega)
  intro i l u v h left right
  apply w.only (d-i) (by omega) (by omega) v h
  · rw [show d-i-1=d-(i+1) by omega];exact right
  rw [show d-i+1=d-(i-1) by omega];exact left

lemma reverse_alpha (sk : IsSkew B) {x y : ℤ} (w : Alphabet B p d (-y) (-x)) :
    Alphabet B (back p d) d x y := by
  intro t
  have e : Seen B (back p d) d t ↔ Seen B p d (-t) := by
    constructor <;> rintro ⟨i,h,z⟩ <;> refine ⟨d-(i+1),by omega,?_⟩
    · unfold back at z;rw [show d-(i+1)+1=d-i by omega,sk,z]
    unfold back;rw [show d-(d-(i+1))=i+1 by omega,show d-(d-(i+1)+1)=i by omega,sk,z,neg_neg]
  rw [e,w,neg_inj,neg_inj,or_comm]

/-- Pose in the original ambient quiver. Indices on the fixed (non-slot)
vertices are now consecutive. -/
structure Pose (B : Mat n) (a : Tag) (U : Set (Fin n)) where
  v : ℕ → Fin n
  p : Fin 3 → ℕ → Fin n
  len : Fin 3 → ℕ
  inc : ∀ i, i < a.kind.count → v i ∈ U
  inj : ∀ i j, i < a.kind.count → j < a.kind.count → v i = v j → i=j
  core : ∀ i j, i < a.kind.count → j < a.kind.count → B (v i) (v j) = a.core i j
  wire : ∀ j, a.kind.enabled j → StringPath B U (p j) (len j)
  new : ∀ j, a.kind.enabled j → ∀ i, i < a.kind.count → ¬Inside (p j) (len j) (v i)
  disj : ∀ j, a.kind.enabled j → ∀ r, a.kind.enabled r → r ≠ j →
    ∀ x, Inside (p j) (len j) x → ¬Inside (p r) (len r) x
  ends : ∀ j, a.kind.enabled j → p j 0 = v (a.kind.src j) ∧ p j (len j) = v (a.kind.dst j) ∧
    Alphabet B (p j) (len j) (a.first j) (a.last j)

lemma Pose.forbid (b : Pose B a U) : Forbidden B := by
  obtain ⟨_,_,bd,inj,_,core,on,marks,_,terms,_⟩ := a.spec
  apply a.pack
  apply Build.stretch (U := U) (e := fun i => b.v (a.port i)) (p := fun j => b.p (a.role j))
    (l:=fun j => b.len (a.role j))
  refine ⟨fun i h => b.inc _ (bd i h),fun i j h t q => inj _ _ h t (b.inj _ _ (bd _ h) (bd _ t) q),
    fun i j h t => (b.core _ _ (bd _ h) (bd _ t)).trans (core _ _ h t).symm,
    fun j h => b.wire _ (on _ h),fun j h i t => b.new _ (on _ h) _ (bd _ t),
    fun i h j t ne => b.disj _ (on _ h) _ (on _ t) (fun z => ne (marks _ _ t h z)),?_⟩
  intro i h
  obtain ⟨x,y,u,v,_,ex,ey,s,t,last⟩ := terms i h
  obtain ⟨l,r,g⟩ := b.ends _ (on i h)
  exact ⟨x,y,u,v,l.trans (congrArg b.v ex.symm),r.trans (congrArg b.v ey.symm),by rw [s,t];exact g,last⟩

variable {L : Layout a.size n}
structure From (g : Fits B a.Q a.H L) (j : Fin a.size) (p : ℕ → Fin n) : Prop where
  wire : StringPath B (L.used a.H) p (L.len j)
  eq : ∀ x, Inside p (L.len j) x ↔ Inside (L.path j) (L.len j) x
  dir : p = L.path j ∨ p = back (L.path j) (L.len j)
  ends : ∃ x y, x ∉ a.H ∧ y ∉ a.H ∧ a.port x = a.kind.src (a.role j) ∧
    a.port y = a.kind.dst (a.role j) ∧ p 0 = L.e x ∧ p (L.len j) = L.e y ∧
    Alphabet B p (L.len j) (a.first (a.role j)) (a.last (a.role j))

lemma orient (sk : IsSkew B) (g : Fits B a.Q a.H L) (j : Fin a.size) (h : j ∈ a.H) :
    ∃ p, From g j p := by
  obtain ⟨_,sq,_,_,_,_,_,_,_,terms,unit⟩ := a.spec
  obtain ⟨x,y,hx,hy,ne,tx,ty,s,t,_⟩ := terms j h
  obtain ⟨i,b,_,_,l,r,alpha,out⟩ := g.ends _ h
  have ux : x=i ∨ x=b := by
    by_contra! z;have := (unit (a.role j)).1
    rw [sq,out x z.1 z.2,neg_zero] at s;rw [←s,abs_zero] at this;omega
  have uy : y=i ∨ y=b := by
    by_contra! z;have := (unit (a.role j)).2
    rw [out y z.1 z.2] at t;rw [←t,abs_zero] at this;omega
  rcases ux with rfl|rfl <;> rcases uy with rfl|rfl <;> try contradiction
  · rw [s,t] at alpha
    exact ⟨_,g.build.path j h,fun _ => Iff.rfl,.inl rfl,x,y,hx,hy,tx,ty,l,r,alpha⟩
  rw [sq j y,sq x j,s,t] at alpha
  exact ⟨_,reverse_path sk (g.build.path j h),fun _ => reverse_inside,.inr rfl,
    x,y,hx,hy,tx,ty,by simpa [back] using r,by simpa [back] using l,reverse_alpha sk alpha⟩
end QuiverMutation.Seven.Endgame
