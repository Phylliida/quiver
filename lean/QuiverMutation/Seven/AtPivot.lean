import QuiverMutation.Seven.ShortArc
import QuiverMutation.Seven.Critical

/-! # Only straddling wheels remain

There is no semidefiniteness requirement for the on-pivot theorem. For
arbitrary signed symmetric admissible companions, through mutation carries
the full parity rule on cycles meeting the mutated label. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n d : ℕ} {B S : Mat n} {k : Fin n} {f : ℕ → Fin n} {w : Fin d → Fin n}

theorem Arc.step (ar : Arc (mutate k B) k f d) (sk : IsSkew B) (a : Admissible S B)
    (sy : ∀ i j, S i j = S j i) : Rule (compMut S B k) (mutate k B) (rim k f d) := by
  by_cases same : B k (f 0) < 0 ∧ B k (f d) < 0 ∨ 0 < B k (f 0) ∧ 0 < B k (f d)
  · exact ar.turn sk a sy same
  have opp : B k (f 0) < 0 ∧ 0 < B k (f d) ∨ 0 < B k (f 0) ∧ B k (f d) < 0 := by
    have := ar.inc_left;have := ar.inc_right;omega
  have len := ar.len
  rcases d with _|d
  · omega
  by_cases z : d = 0
  · subst d;exact through_triangle sk a sy ar opp
  have l : 0 < d := by omega
  unfold Rule
  rw [ar.short_count sk a sy l opp, ar.short_oriented sk a sy l opp]
  exact a.2.2 _ _ ((ar.short_cycle sk a sy l opp).cycle sk)

theorem rule_at_pivot (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (cyc : IsChordlessCycle (mutate k B) w) (hit : ∃ i, w i = k) :
    Rule (compMut S B k) (mutate k B) w := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by have := cyc.three;omega⟩
  obtain ⟨i,hi⟩ := hit
  obtain ⟨f,g,h⟩ := arc_of_cycle (mutate_isSkew sk) (shiftW_chordless i cyc) (p := k)
    (by simpa [shiftW] using hi)
  have q := g.step sk a sy
  unfold Rule at q; rwa [h,count_rotate,shiftW_fwd,shiftW_bwd] at q

/-- A straddling rim must miss the pivot but meet both classes of spokes.
The strict signs exclude zero spokes. -/
def Straddles (B : Mat n) (k : Fin n) {d} (w : Fin d → Fin n) : Prop :=
  (∀ i, w i ≠ k) ∧ (∃ i, B k (w i) < 0) ∧ ∃ j, 0 < B k (w j)

lemma rule_flat (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (cyc : IsChordlessCycle (mutate k B) w) (off : ∀ i, w i ≠ k)
    (side : (∀ i, 0 ≤ B k (w i)) ∨ (∀ i, B k (w i) ≤ 0)) :
    Rule (compMut S B k) (mutate k B) w := by
  have e (i j) := flat sk a sy (off i) (off j) (side.imp (fun h => ⟨h i,h j⟩) (fun h => ⟨h i,h j⟩))
  have old : IsChordlessCycle B w := ⟨cyc.three,cyc.inj,
    fun i => by rw [←(e i _).1];exact cyc.adj _,
    fun i j h u v => by rw [←(e i j).1];exact cyc.chordless i j h u v⟩
  have l (i j) := (e i j).1
  have r (i j) := (e i j).2
  unfold Rule count IsFwd IsBwd
  simp_rw [l,r]
  exact a.2.2 _ _ old

theorem step_wheels (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (cyc : IsChordlessCycle (mutate k B) w) (no : ¬Straddles B k w) :
    Rule (compMut S B k) (mutate k B) w := by
  by_cases hit : ∃ i, w i = k
  · exact rule_at_pivot sk a sy cyc hit
  push Not at hit
  apply rule_flat sk a sy cyc hit
  by_cases e : ∃ i, B k (w i) < 0
  · right;intro j;exact le_of_not_gt fun h => no ⟨hit,e,j,h⟩
  push Not at e;exact .inl e

/-- The precise remaining cycle check, in arbitrary rank. -/
theorem Thin.wheel_iff (t : Thin B S) (sk : IsSkew B) (k) :
    Admissible (compMut S B k) (mutate k B) ↔ ∀ d (w : Fin d → Fin n),
      IsChordlessCycle (mutate k B) w → Straddles B k w → Critical S k w →
        Rule (compMut S B k) (mutate k B) w := by
  rw [t.admissible_step_iff sk k]
  refine ⟨fun h d w c _ q => h d w c q,fun h d w c q => ?_⟩
  by_cases g : Straddles B k w
  · exact h d w c g q
  exact step_wheels sk t.adm t.sym c g
end QuiverMutation.Seven
