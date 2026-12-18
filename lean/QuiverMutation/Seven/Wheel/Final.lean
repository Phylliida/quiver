import QuiverMutation.Seven.Wheel.Wires

/-! # Elimination of bad wheels

No connectedness, full support, or induction-on-rank premise is required
for the parity transfer. We even allow other vertices outside the wheel.
Only the preservation of *avoidance* remains in the minimal rank argument. -/
namespace QuiverMutation.Seven
open Patterns FiniteType Wheel
variable {n d : ℕ} {B S : Mat n} {k : Fin n} {w : Fin d → Fin n}

/-- A failed rule exhibits an actual induced occurrence in the source. -/
theorem forbidden_of_failure (sk : IsSkew B) (s : Thin B S) (one : corank S = 1)
    (cy : IsChordlessCycle (mutate k B) w) (bad : ¬ Rule (compMut S B k) (mutate k B) w) :
    Forbidden B := by
  have d4 : 4 ≤ d := by
    rcases eq_or_lt_of_le cy.three with h|h
    · subst d;exact (bad (triangle_rule sk s cy)).elim
    exact h
  have str : Straddles B k w := by
    by_contra t;exact bad (step_wheels sk s.adm s.sym cy t)
  obtain ⟨away,⟨i,hi⟩,j,hj⟩ := str
  have st : Straddles (mutate k B) k w :=
    ⟨away,⟨j,by rw [mutate_apply_k_left];omega⟩,i,by rw [mutate_apply_k_left];omega⟩
  have hub := hub_move sk s one k
  obtain ⟨f,r,c⟩ := cut_cycle hub d4 cy bad st
  have a : Sector (mutate k B) (compMut S B k) k f d r := ⟨c,hub,c.short sk s⟩
  simpa using a.forbidden

theorem local_transport (sk : IsSkew B) (s : Thin B S) (one : corank S = 1)
    (free : ¬Forbidden B) (k : Fin n) : Admissible (compMut S B k) (mutate k B) := by
  apply (s.long_iff sk k).mpr
  intro d w _ _ cy _ _
  by_contra bad
  exact free (forbidden_of_failure sk s one cy bad)

theorem LocalAffine.signed_after (sk : IsSkew B) (h : LocalAffine B) (k : Fin n) :
    SignedOne (mutate k B) := by
  obtain ⟨⟨S,a,sy,p,one⟩,free⟩ := h
  have t : Thin B S := ⟨a,sy,p,((corank_one_iff sy p).mp one).1⟩
  obtain ⟨q,u,v⟩ := transport_one sk a sy p one k
  exact ⟨_,local_transport sk t one free k,q.1,u,v⟩

theorem Base.no_wheel (b : Base B S) (k : Fin n) : ¬ FullWheel B S k := by
  rintro ⟨_,_,_,_,cy,_,_,bad⟩
  exact b.free (forbidden_of_failure b.sk b.thin b.one cy bad)

lemma Base.defect_iff (b : Base B S) (k : Fin n) : Defect B S k ↔ FullPattern (mutate k B) k := by
  refine ⟨fun h => (h.resolve_left (b.no_wheel k)).2,fun h => .inr ⟨?_,h⟩⟩
  exact local_transport b.sk b.thin b.one b.free k

theorem single_iff_avoid (hn : 0 < n) : SingleDiagram n ↔
    ∀ B : Mat n, IsSkew B → IsConnected B → LocalAffine B → ∀ k, ¬ Forbidden (mutate k B) := by
  rw [single_iff_step hn]
  exact ⟨fun g Q s c a k => (g _ s c a k).2,fun g Q s c a k =>
    ⟨a.signed_after s k,g _ s c a k⟩⟩

theorem pattern_reduction (N : ℕ) :
    (∀ r, 0 < r → r ≤ N → SingleDiagram r) ↔
    (∀ r, r ≤ N → ∀ (Q A : Mat r) (x : Fin r), Base Q A → ¬ FullPattern (mutate x Q) x) := by
  rw [reduction];exact forall_congr' fun r => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun x => forall_congr' fun b => not_congr (b.defect_iff x)
end QuiverMutation.Seven
