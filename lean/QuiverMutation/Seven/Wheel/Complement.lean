import QuiverMutation.Seven.Wheel.Sector

namespace QuiverMutation.Seven.Wheel
open FiniteType
variable {n d r : ℕ} {M T : Mat n} {k : Fin n} {f : ℕ → Fin n}

namespace Sector
variable (s : Sector M T k f d r)
include s

/-- Every other proper sector is directed. Its null vector, if any,
would use a vertex omitted by the selected mixed sector. -/
lemma other {i j} (g : Gap M k f d i j) (h : r ≤ i) (left : i < d)
    (short : j+2 ≤ d+i) : Circuit M k f i j := by
  obtain ⟨y,ny,q,p⟩ := s.null
  obtain ⟨⟨v,rad⟩,_⟩ := (corank_one_iff s.hub.cp.1 s.hub.ps).mp s.hub.one
  rw [← g.equation s.hub s.toTour short]
  let z := fun a => f (i+a)
  have a := g.arc s.toTour short
  have oriented : ¬Mixed M (rim k z (j-i)) := by
    intro m
    obtain ⟨x,nx,hx,used⟩ := s.hub.null a m
    have use (t) (l : r < t) (u : t < d) (lo : i ≤ t) (hi : t ≤ j) : False := by
      have qx := (used (f t)).mpr (.inr ⟨t-i,by omega,by rw [Nat.add_sub_of_le lo]⟩)
      exact rad.supp s.hub.cp.1 s.hub.ps ny q hx qx (s.outside p t l u)
    have t := g.lt
    have := s.short
    exact use (min j (d-1)) (by omega) (by omega) (by omega) (by omega)
  have odd := (s.hub.rule _ a).mpr (not_not.mp oriented)
  rw [rim_count,add_zero, Nat.add_sub_of_le g.lt.le, s.hub.cp.1 (f j) k] at odd
  exact odd

lemma unit_pos {a b} (h : 0 < M a b) : M a b = 1 := by
  have t := s.simple a b;rw [abs_le] at t;omega
lemma unit_neg {a b} (h : M a b < 0) : M a b = -1 := by
  have t := s.simple a b;rw [abs_le] at t;omega

lemma side_left (l : r+3 ≤ d) : M k (f (r+1)) ≠ 0 := by
  intro h
  obtain ⟨y,_,q,p⟩ := s.null
  apply s.hub.no_single q ((p (f r)).mpr (.inr ⟨r,le_rfl,rfl⟩))
    (s.outside p (r+1) (by omega) (by omega)) (by rw [s.hub.sk];exact neg_ne_zero.mpr (s.edge r (by omega)))
  intro v hv nv;rcases (p v).mp hv with rfl|⟨j,hj,rfl⟩
  · rw [s.hub.sk,h,neg_zero]
  have ne : j ≠ r := by rintro rfl;exact nv rfl
  rw [s.hub.sk,s.gap j (r+1) (by omega) (by omega) (by omega),neg_zero]

lemma side_right (l : r+3 ≤ d) : M k (f (d-1)) ≠ 0 := by
  intro h
  obtain ⟨y,_,q,p⟩ := s.null
  have left : M (f (d-1)) (f 0) ≠ 0 := by
    have e := s.edge (d-1) (by omega);rwa [Nat.sub_add_cancel (by omega),s.close] at e
  apply s.hub.no_single q ((p _).mpr (.inr ⟨0,by omega,rfl⟩))
    (s.outside p (d-1) (by omega) (by omega)) left
  intro v hv nv;rcases (p v).mp hv with rfl|⟨j,hj,rfl⟩
  · rw [s.hub.sk,h,neg_zero]
  have ne : j ≠ 0 := by rintro rfl;exact nv rfl
  rw [s.hub.sk,s.gap j (d-1) (by omega) (by omega) (by omega),neg_zero]

lemma front (h : M k (f (r+1)) ≠ 0) :
    M k (f (r+1)) = 1 ∧ M (f r) (f (r+1)) = -1 := by
  have q := s.short;have len := s.len
  have a : Gap M k f d r (r+1) := ⟨by omega,by omega,s.into.ne,h,fun i l t => by omega⟩
  rcases s.other a le_rfl (by omega) (by omega) with g|g
  · exact (s.into.not_ge g.1.le).elim
  exact ⟨s.unit_pos g.2.1,s.unit_neg (g.2.2 r le_rfl (by omega))⟩

lemma back (h : M k (f (d-1)) ≠ 0) :
    M k (f (d-1)) = -1 ∧ M (f (d-1)) (f 0) = -1 := by
  have q := s.short;have len := s.len
  have x : 0 < M k (f d) := by rw [s.close];exact s.out
  have a : Gap M k f d (d-1) d := ⟨by omega,by omega,h,x.ne',fun i l t => by omega⟩
  rcases s.other a (by omega) (by omega) (by omega) with g|g
  · exact (g.2.1.not_ge x.le).elim
  have p := g.2.2 (d-1) le_rfl (by omega)
  rw [Nat.sub_add_cancel (by omega),s.close] at p;exact ⟨s.unit_neg g.1,s.unit_neg p⟩

lemma spine (l : r+3 ≤ d) (j) (a : r+1 ≤ j) (b : j < d-1) : M (f j) (f (j+1)) = 1 := by
  have q : Gap M k f d (r+1) (d-1) := ⟨by omega,by omega,s.side_left l,s.side_right l,
    fun i u v => s.no_inner _ (by omega) (by omega)⟩
  have t := s.front (s.side_left l)
  rcases s.other q (by omega) (by omega) (by omega) with h|h
  · exact s.unit_pos (h.2.2 j a b)
  · have := h.1;omega

lemma lone (l : r+2=d) : M k (f (r+1)) = 0 ∧ M (f r) (f (r+1)) = -1 ∧ M (f (r+1)) (f 0) = -1 := by
  have len := s.len
  have z : M k (f (r+1)) = 0 := by
    by_contra h
    have fr := s.front h
    have bk := s.back (by rwa [show d-1=r+1 by omega])
    rw [show d-1=r+1 by omega] at bk;omega
  have endp : 0 < M k (f d) := by rw [s.close];exact s.out
  have a : Gap M k f d r d := ⟨by omega,le_rfl,s.into.ne,endp.ne',fun i a b => by rw [show i=r+1 by omega];exact z⟩
  rcases s.other a le_rfl (by omega) (by omega) with g|g
  · exact (s.into.not_ge g.1.le).elim
  have v := g.2.2 (r+1) (by omega) (by omega);rw [l,s.close] at v
  exact ⟨z,s.unit_neg (g.2.2 r le_rfl (by omega)),s.unit_neg v⟩
end Sector
end QuiverMutation.Seven.Wheel
