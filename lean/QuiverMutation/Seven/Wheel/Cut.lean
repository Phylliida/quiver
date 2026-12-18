import QuiverMutation.Seven.Wheel.Gap

namespace QuiverMutation.Seven.Wheel
open FiniteType
variable {n d p q r : ℕ} {M T : Mat n} {k : Fin n} {f : ℕ → Fin n}

/-- Indices 0,...,r carry the selected sector, read from the outgoing
spoke to the incoming one. The sector is mixed unless the rim itself
contains the edge joining these neighbors. -/
structure Cut (M T : Mat n) (k : Fin n) (f : ℕ → Fin n) (d r : ℕ) : Prop extends Tour M T k f d where
  pos : 0 < r
  lt : r < d
  out : 0 < M k (f 0)
  into : M k (f r) < 0
  mid : ∀ i, 0 < i → i < r → M k (f i) = 0
  wrong : r+2 ≤ d → ∃ i < r, M (f i) (f (i+1)) < 0

lemma Gap.proper (a : Gap M k f d p q) (w : Tour M T k f d)
    (u : 0 < M k (f p)) (v : M k (f q) < 0) : q-p < d := by
  by_contra! h
  have le := a.stop;have := w.len
  rw [show q = d by omega,w.close,←show p = 0 by omega] at v
  omega

lemma cut_at (h : Hub M T k) (w : Tour M T k f d) (a : Gap M k f d p q)
    (u : 0 < M k (f p)) (v : M k (f q) < 0)
    (b : q+2 ≤ d+p → ∃ i, p ≤ i ∧ i < q ∧ M (f i) (f (i+1)) < 0) :
    ∃ g r, Cut M T k g d r := by
  have l := a.lt;have s := a.stop
  obtain ⟨g,t,e⟩ := w.shift h.sk (show p < d by omega)
  refine ⟨g,q-p,t,by omega,a.proper w u v,?_,?_,?_,?_⟩
  · rw [e _ (by omega),add_zero];exact u
  · rw [e _ (by omega),Nat.add_sub_of_le l.le];exact v
  · intro i pi li;rw [e _ (by omega)];exact a.mid _ (by omega) (by omega)
  intro len;obtain ⟨i,pi,li,x⟩ := b (by omega)
  refine ⟨i-p,by omega,?_⟩
  rw [e _ (by omega),e _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le pi];exact x

theorem make_cut (h : Hub M T k) (w : Tour M T k f d) (start : 0 < M k (f 0))
    (neg : ∃ i < d, M k (f i) < 0) : ∃ g r, Cut M T k g d r := by
  obtain ⟨p,q,a,u,bad⟩ := w.obstructing h start neg
  have l := a.lt;have s := a.stop
  rcases u with ⟨u,v⟩|⟨u,v⟩
  · have g : Gap M k (fun i => f (d-i)) d (d-q) (d-p) := by
      refine ⟨by omega,by omega,?_,?_,fun i hi li => a.mid _ (by omega) (by omega)⟩
      · rw [show d-(d-q)=q by omega];exact v.ne'
      · rw [show d-(d-p)=p by omega];exact u.ne
    refine cut_at h (w.reverse h.sk h.cp.1) g (by simpa [Nat.sub_sub_self s] using v)
      (by simpa [Nat.sub_sub_self (l.le.trans s)] using u) ?_
    intro sh;by_contra! miss
    refine bad ⟨by omega,.inr ⟨u,v,?_⟩⟩
    intro i pi qi
    have e := miss (d-(i+1)) (by omega) (by omega)
    rw [show d-(d-(i+1))=i+1 by omega,show d-(d-(i+1)+1)=i by omega,h.sk] at e
    exact lt_of_le_of_ne (by omega) (w.edge _ (by omega))
  · refine cut_at h w a u v ?_
    intro sh;by_contra! miss
    exact bad ⟨sh,.inl ⟨u,v,fun i pi li => lt_of_le_of_ne (miss _ pi li) (w.edge _ (by omega)).symm⟩⟩

lemma cut_cycle {w : Fin d → Fin n} (h : Hub M T k) (len : 4 ≤ d) (cy : IsChordlessCycle M w)
    (fail : ¬ Rule T M w) (st : Straddles M k w) : ∃ g r, Cut M T k g d r := by
  obtain ⟨off,⟨i,a⟩,⟨j,b⟩⟩ := st
  obtain ⟨f,g,u,v⟩ := choose_start len cy off fail b a
  exact make_cut h g u v
end QuiverMutation.Seven.Wheel
