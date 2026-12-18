import QuiverMutation.Seven.Subdivision.Packing

namespace QuiverMutation.Seven.Subdivision.Stage
variable {n m : ℕ} {M : Mat n} {k : Fin n} {Q : Mat m} {H : Finset (Fin m)}
  {L : Layout m n} {w : Fin m}
variable (s : Stage M k Q H L) (hw : w ∈ H)
include s hw

lemma inner_clear (i) (l : 0 < i) (u : i < L.len w) (ink : k ∈ L.used H)
    (miss : ∀ j, j+1 ≥ i → j ≤ i+1 → L.path w j ≠ k) : Quiet M k (L.path w i) := by
  refine ⟨miss i (by omega) (by omega),?_⟩
  rw [s.sk,(s.fit.build.path w hw).only i l u k ink (miss _ (by omega) (by omega)).symm
    (miss _ (by omega) (by omega)).symm,neg_zero]

lemma short_away (ink : k ∈ L.used H) (off : ¬Inside (L.path w) (L.len w) k) : L.len w ≤ 5 := by
  by_contra! big
  have cl (i) (l : 2 ≤ i) (u : i ≤ 4) : Quiet M k (L.path w i) :=
    s.inner_clear hw i (by omega) (by omega) ink (fun j lo hi eq => off ⟨j,by omega,by omega,eq⟩)
  exact s.no_three hw (a:=2) (by omega) (by omega) (cl _ (by omega) (by omega))
    (cl _ (by omega) (by omega)) (cl _ (by omega) (by omega))

lemma short_inside (ink : k ∈ L.used H) : L.len w ≤ 8 := by
  by_cases g : Inside (L.path w) (L.len w) k
  swap
  · have := s.short_away hw ink g;omega
  obtain ⟨j,t,v,eq⟩ := g
  by_contra! big
  have c := s.fit.wire w hw
  have cl (i) (l : 0 < i) (u : i < L.len w) (ne : i+1 < j ∨ j+1 < i) : Quiet M k (L.path w i) :=
    s.inner_clear hw i l u ink (fun x lo hi => by rw [←eq];exact c.apart (by omega) v.le (by omega))
  obtain ⟨i,w1,w2,w3⟩ : ∃ i, 0 < i ∧ i+2 < L.len w ∧ (i+3 < j ∨ j+1 < i) := by
    by_cases p : 4 < j
    · exact ⟨1,by omega,by omega,by omega⟩
    exact ⟨6,by omega,by omega,by omega⟩
  exact s.no_three hw w1 w2 (cl _ w1 (by omega) (by omega)) (cl _ (by omega) (by omega) (by omega))
    (cl _ (by omega) w2 (by omega))

omit hw in
lemma inner (ink : k ∈ L.used H) (small : H.card ≤ 3) : (∑ i ∈ H, (L.len i - 1)) ≤ 15 := by
  by_cases g : ∃ j ∈ H, Inside (L.path j) (L.len j) k
  · obtain ⟨j,t,u⟩ := g
    have len := s.short_inside t ink
    have b : (H.erase j).card ≤ 2 := by rw [Finset.card_erase_of_mem t];omega
    have each (i) (h : i ∈ H.erase j) : L.len i - 1 ≤ 4 := by
      obtain ⟨ne,z⟩ := Finset.mem_erase.mp h
      have := s.short_away z ink (s.fit.build.disj _ t _ z ne k u);omega
    have h := Finset.sum_le_card_nsmul _ _ 4 each
    rw [←Finset.add_sum_erase _ _ t];simp only [smul_eq_mul] at h;omega
  push Not at g
  have each (i) (u : i ∈ H) : L.len i - 1 ≤ 4 := by have := s.short_away u ink (g _ u);omega
  have := Finset.sum_le_card_nsmul _ _ 4 each
  simp only [smul_eq_mul] at this;omega
end QuiverMutation.Seven.Subdivision.Stage
