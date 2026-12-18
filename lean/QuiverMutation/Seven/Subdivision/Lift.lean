import QuiverMutation.Seven.Subdivision.Insert

namespace QuiverMutation.Seven.Subdivision
variable {n : ℕ} {A B : Mat n} {z x y : Fin n} {U : Set (Fin n)}
  {a d : ℕ} {f : ℕ → Fin n}

lemma String_eq (t : StringPath A U f d) {i j} (l : i ≤ d) (h : j ≤ d) (eq : f i = f j) : i = j := by
  rcases lt_trichotomy i j with u|u|u
  · exact (t.inj i j u h eq).elim
  · exact u
  exact (t.inj j i u l eq.symm).elim

namespace Insert
variable (s : Split A B (f a) (f (a+1)) z) (t : StringPath A U f d) (l : a < d) (fresh : z ∉ U)
include s t l fresh

lemma no_extra (j) (p : 0 < j) (q : j < d) (x) (mem : x ∈ insert z U)
    (left : x ≠ extend f a z (lift a j - 1)) (right : x ≠ extend f a z (lift a j + 1)) :
    B (f j) x = 0 := by
  by_contra ne
  have jz : f j ≠ z := fun e => fresh (e ▸ t.inc j q.le)
  rcases Set.mem_insert_iff.mp mem with ex|u
  · subst x; rw [s.sk,neg_eq_zero] at ne
    by_cases b : f j = f a
    · have e := String_eq t q.le l.le b;subst j
      exact right (by rw [lift,if_pos le_rfl,at_new])
    have e : f j = f (a+1) := by by_contra h;exact ne (s.only _ b h)
    have r := String_eq t q.le l e
    subst j;exact left (by rw [lift,if_neg (by omega),Nat.add_sub_cancel,at_new])
  have nz : x ≠ z := fun e => fresh (e ▸ u)
  obtain ⟨old,no⟩ := s.prev _ _ jz nz ne
  by_cases eq : x = f (j-1)
  · apply left
    have r : j ≠ a+1 := by
      rintro rfl;exact no (.inr ⟨rfl,by simpa using eq⟩)
    rw [show lift a j - 1 = lift a (j-1) by unfold lift;split_ifs <;> omega,at_lift,eq]
  by_cases eq' : x = f (j+1)
  · apply right
    have r : j ≠ a := fun h => no (.inl ⟨congrArg f h,eq'.trans (by rw [h])⟩)
    rw [show lift a j + 1 = lift a (j+1) by unfold lift;split_ifs <;> omega,at_lift,eq']
  exact old (t.only j p q _ u eq eq')

lemma path : StringPath B (insert z U) (extend f a z) (d+1) := by
  have nz (j) (b : j ≤ d) : f j ≠ z := fun h => fresh (h ▸ t.inc _ b)
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro i p;rcases pos_cases l p with rfl|⟨j,b,rfl⟩
    · rw [at_new];exact Set.mem_insert _ _
    rw [at_lift]; exact Set.mem_insert_of_mem z (t.inc _ b)
  · intro i j hi hj
    rcases pos_cases l (hi.le.trans hj) with rfl|⟨x,hx,rfl⟩ <;>
      rcases pos_cases l hj with rfl|⟨y,hy,rfl⟩
    · omega
    · rw [at_new,at_lift];exact (nz y hy).symm
    · rw [at_new,at_lift];exact nz x hx
    rw [at_lift,at_lift];exact t.inj _ _ (by unfold lift at hi;split_ifs at hi <;> omega) hy
  · intro i p;rw [values s t l fresh _ p]; apply t.unit;split <;> omega
  intro i u p x hx h₁ h₂
  rcases pos_cases l p.le with rfl|⟨j,b,rfl⟩
  · rw [at_new]
    rw [Nat.add_sub_cancel,extend,if_pos le_rfl] at h₁
    rw [extend,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel] at h₂
    exact s.only _ h₁ h₂
  rw [at_lift]
  unfold lift at u p;apply no_extra s t l fresh _ _ _ _ hx h₁ h₂ <;> split_ifs at u p <;> omega
end Insert
end QuiverMutation.Seven.Subdivision
