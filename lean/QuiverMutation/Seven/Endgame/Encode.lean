import QuiverMutation.Seven.Endgame.Input
namespace QuiverMutation.Seven.Endgame
open Patterns Subdivision Mask
variable {i d n : ℕ} {u : Shape} {a : Tag} {P : Fin 3 → ℕ → ℤ}
lemma Codes.mid (b : Codes u a P i d) (x y : ℕ) (l : u.kind.count ≤ x) (t : x < u.size) :
    let r := u.which x
    let p := u.pos x
    (if y = u.pt r (p-1) then (wireAt u d r (p-1)).rev else if y=u.pt r (p+1) then wireAt u d r p else Lit.fixed (full d) 0).val i =
      if y = u.pt r (p-1) then -P r (p-1) else if y=u.pt r (p+1) then P r p else 0 := by
  obtain ⟨z,q,_⟩ := u.rest x l t
  have e := u.active b.data.ok x l t
  dsimp only;split
  · rw [Lit.rev_eq,b.edge _ _ e (by omega)]
  split
  · exact b.edge _ _ e q
  exact Lit.fixed_eq b.bits 0

lemma Codes.entry (b : Codes u a P i d) (x y) (l : x < u.size) (t : y < u.size) :
    eval (diagram u d) i x y = rows u a.core P x y := by
  unfold eval diagram rows;dsimp only;split
  next g => exact b.mid x y g l
  next g =>
    split
    next h => rw [Lit.rev_eq,b.mid y x h t]
    next h => exact b.base _ _ (by omega) (by omega)

variable {B : Mat n} {U : Set (Fin n)}
def Pose.idx (b : Pose B a U) := label b.shape b.v b.p
def Pose.values (b : Pose B a U) := fun r => line b.shape r (pull B b.idx)
lemma Pose.shows (b : Pose B a U) (sk : IsSkew B) (c : Codes b.shape a b.values i d) :
    Shows B b.shape.size b.idx (eval (diagram b.shape d) i) := by
  exact ⟨b.distinct b.hk b.good b.length,fun x y l t =>
    (b.entry b.hk b.good b.length sk x y l t).trans (c.entry _ _ l t).symm⟩

lemma Pose.some_code (b : Pose B a U) : ∃ i, Codes b.shape a b.values i (dims b.shape) := by
  obtain ⟨i,u,h⟩ := cover (dims b.shape) (polarity b.shape a b.values)
  exact ⟨i,b.data,u,h⟩

lemma Comes.used {L : Layout a.size n} {b : Pose B a (L.used a.H)} (c : Comes L b)
    (g : Fits B a.Q a.H L) {k} (h : k ∈ L.used a.H) : ∃ i < b.shape.size, b.idx i = k := by
  obtain ⟨_,_,bd,_,_,_,on,marks,_⟩ := a.spec
  rcases g.roles h with ⟨i,m,rfl⟩|⟨j,u,ins⟩
  · have l : a.port i < b.shape.kind.count := by rw [b.hk];exact bd _ m
    exact ⟨_,b.shape.small _ l,by rw [Pose.idx,label,if_pos l,c.base i m]⟩
  obtain ⟨x,t,eq,z,e⟩ := c.pre _ (on j u)
  obtain rfl := marks _ _ t u eq
  have m : Inside (b.p (a.role x)) (b.shape.len (a.role x)) k := by
    rw [b.length _ (on x t),z];rcases e with e|e <;> rw [e] <;> first | exact ins | exact reverse_inside.mpr ins
  obtain ⟨i,l,r,hi⟩ := m
  exact ⟨_,(b.shape.middle l r).2.1,(b.path b.hk b.good b.length _ (on x t) _ r.le).trans hi⟩
end QuiverMutation.Seven.Endgame
