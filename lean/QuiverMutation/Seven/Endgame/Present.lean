import QuiverMutation.Seven.Endgame.Port
namespace QuiverMutation.Seven.Endgame
open Patterns Subdivision
variable {n : ℕ} {B : Mat n} {a : Tag} {L : Layout a.size n} {k : Fin n}

structure Comes (L : Layout a.size n) (b : Pose B a (L.used a.H)) : Prop where
  base : ∀ i, i ∉ a.H → b.v (a.port i) = L.e i
  pre : ∀ r, a.kind.enabled r → ∃ i ∈ a.H, a.role i = r ∧ b.len r = L.len i ∧
    (b.p r = L.path i ∨ b.p r = back (L.path i) (L.len i))

lemma present (sk : IsSkew B) (g : Fits B a.Q a.H L) (default : Fin n) :
    ∃ b : Pose B a (L.used a.H), Comes L b := by
  classical
  obtain ⟨_,_,bd,inj,onto,core,on,marks,roles,_⟩ := a.spec
  choose i h ne using (fun j : Fin a.kind.count => onto j)
  let v := fun j => if t : j < a.kind.count then L.e (i ⟨j,t⟩) else default
  have inv (j) (u : j ∉ a.H) : v (a.port j) = L.e j := by
    rw [show v (a.port j) = _ from dif_pos (bd _ u)]
    exact congrArg L.e (inj _ _ (h _) u (ne _))
  have existsP (j) : ∃ (p : ℕ → Fin n) (d : ℕ), a.kind.enabled j →
      ∃ x ∈ a.H, a.role x = j ∧ d = L.len x ∧ From g x p := by
    by_cases y : a.kind.enabled j
    · obtain ⟨x,m,rfl⟩ := roles _ y
      obtain ⟨p,q⟩ := orient sk g x m
      exact ⟨p,_,fun _ => ⟨_,m,rfl,rfl,q⟩⟩
    exact ⟨fun _ => default,0,fun u => (y u).elim⟩
  choose p d q using existsP
  refine ⟨⟨v,p,d,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro j l;unfold v;rw [dif_pos l];exact L.base _ _
  · intro x y u z e;unfold v at e;rw [dif_pos u,dif_pos z] at e
    exact (ne ⟨x,u⟩).symm.trans ((congrArg a.port (L.e.injective e)).trans (ne ⟨y,z⟩))
  · intro x y u z
    unfold v;rw [dif_pos u,dif_pos z,g.core _ _ (h _) (h _),core _ _ (h _) (h _),ne,ne]
  · intro r u;obtain ⟨j,hj,rfl,l,t⟩ := q r u;rw [l];exact t.wire
  · intro r u x z
    obtain ⟨j,hj,rfl,l,t⟩ := q r u
    unfold v;rw [l,dif_pos z,t.eq];exact g.build.new j hj _ (h _)
  · intro r u s z w x
    obtain ⟨j,hj,rfl,l,t⟩ := q r u
    obtain ⟨b,hb,rfl,r,f⟩ := q s z
    rw [l,r,t.eq,f.eq];exact g.build.disj _ hj _ hb (fun eq => w (congrArg _ eq)) x
  · intro r u;obtain ⟨j,hj,rfl,l,t⟩ := q r u
    obtain ⟨x,y,xx,yy,b,c,e,f,g⟩ := t.ends
    rw [l,←b,←c,inv x xx,inv y yy];exact ⟨e,f,g⟩
  constructor
  · exact inv
  intro r u;obtain ⟨j,hj,e,l,t⟩ := q r u;exact ⟨_,hj,e,l,t.dir⟩

namespace Pose
variable {U : Set (Fin n)} (b : Pose B a U)

def shape : Shape := ⟨if a.kind.dbl then 0 else b.len 0,
  if a.kind.conn=2 then b.len 1 else a.kind.conn.val,if a.kind.tail=2 then b.len 2 else a.kind.tail.val⟩
lemma hk : b.shape.kind = a.kind := by
  have g (i) (v : a.kind.enabled i) := (b.wire i v).len
  unfold shape Shape.kind
  generalize a.kind = u at g ⊢
  rcases u with ⟨x,c,t⟩
  have h0 := g 0;have h1 := g 1;have h2 := g 2
  cases x <;> fin_cases c <;> fin_cases t <;> simp [Kind.enabled] at h0 h1 h2 ⊢ <;>
    first | omega | rfl | (split_ifs <;> omega)
lemma good : b.shape.ok := by
  refine ⟨?_,by rw [b.hk];exact a.spec.1⟩
  unfold shape;dsimp only;split
  · decide
  next u => have := (b.wire 0 (by simp [Kind.enabled,u])).len;omega
lemma length (r) (h : a.kind.enabled r) : b.shape.len r = b.len r := by
  fin_cases r <;> simp [Kind.enabled,shape,Shape.len] at h ⊢ <;> simp [h]
end Pose
end QuiverMutation.Seven.Endgame
