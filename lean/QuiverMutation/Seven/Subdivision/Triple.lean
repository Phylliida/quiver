import QuiverMutation.Seven.Subdivision.Quiet
namespace QuiverMutation.Seven.Subdivision
variable {n m : ℕ} {M : Mat n} {k : Fin n} {Q : Mat m} {H : Finset (Fin m)}
  {L : Layout m n} {w : Fin m} {a : ℕ}

lemma Quiet.after {i j} (t : Quiet M k i) (u : Quiet M k j) : Quiet (mutate j M) k i := by
  refine ⟨t.1,?_⟩
  by_cases q : i = j
  · subst j;rw [mutate_apply_k_right,t.2,neg_zero]
  rw [unchanged u.1.symm q (.inl u.2),t.2]

namespace Stage
variable (s : Stage M k Q H L) (h : w ∈ H) (l : 0 < a) (u : a+2 < L.len w)
  (x : Quiet M k (L.path w a)) (z : Quiet M k (L.path w (a+1))) (y : Quiet M k (L.path w (a+2)))
include s h l u x z y
lemma rigid : M (L.path w (a-1)) (L.path w a) = M (L.path w a) (L.path w (a+1)) := by
  have g := s.fit.wire w h
  have t := g.unit (a-1) (by omega);rw [show a-1+1=a by omega] at t
  have v := g.unit a (by omega)
  by_contra ne
  have turn : M (L.path w (a-1)) (L.path w a) = -M (L.path w a) (L.path w (a+1)) := by
    rcases isUnit_sign t with d|d <;> rcases isUnit_sign v with q|q <;> omega
  obtain ⟨s',p⟩ := s.flip h l (by omega) x turn
  have r := s'.forced h l u (x.after x) (z.after x) (y.after x)
  rw [mutate_apply_k_left,p.away s.sk (g.inj a (a+1) (by omega) (by omega)).symm
    (g.inj a (a+2) (by omega) (by omega)).symm] at r
  have q := s.forced h l u x z y
  rcases isUnit_sign v with b|b <;> omega

theorem no_three : False := by
  have g := s.fit.wire w h
  have t := s.forced h l u x z y
  obtain ⟨s',p⟩ := s.flip h (by omega) (by omega) z (by rw [Nat.add_sub_cancel];exact t)
  have b := s'.rigid h l u (x.after z) (z.after z) (y.after z)
  rw [p.away s.sk (g.inj (a-1) (a+1) (by omega) (by omega))
    (g.inj a (a+1) (by omega) (by omega)),mutate_apply_k_right] at b
  have e := s.rigid h l u x z y
  rcases isUnit_sign (g.unit a (by omega)) with f|f <;> omega
end Stage
end QuiverMutation.Seven.Subdivision
