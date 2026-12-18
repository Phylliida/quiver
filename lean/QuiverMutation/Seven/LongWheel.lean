import QuiverMutation.Seven.Triangle

/-! # Localization to critical wheels of length at least four -/
namespace QuiverMutation.Seven
open FiniteType
variable {n d : ℕ} {B S : Mat n} {k : Fin n} {w : Fin d → Fin n}

private lemma tri_first (sk : IsSkew B) (t : Thin B S) (w : Fin 3 → Fin n)
    (cy : IsChordlessCycle (mutate k B) w) (off : ∀ i, w i ≠ k)
    (op : EastWest B k (w 1) (w 2)) : Rule (compMut S B k) (mutate k B) w := by
  have eq : w = ![w 0,w 1,w 2] := by funext i;fin_cases i <;> rfl
  by_cases no : B k (w 0) = 0
  · have c : IsChordlessCycle (mutate k B) ![w 0,w 1,w 2] := by rw [←eq];exact cy
    rw [eq];exact triangle_missing sk t c (off _) (off _) (off _) no op
  have x : mutate k B (w 0) (w 1) ≠ 0 := cy.adj 0
  have y : mutate k B (w 1) (w 2) ≠ 0 := cy.adj 1
  have z : mutate k B (w 2) (w 0) ≠ 0 := cy.adj 2
  have zz : mutate k B (w 0) (w 2) ≠ 0 := by rw [mutate_isSkew sk (w 2)];exact neg_ne_zero.mpr z
  unfold EastWest at op;exfalso
  by_cases a : B k (w 0) < 0 ∧ B k (w 1) < 0 ∨ 0 < B k (w 0) ∧ 0 < B k (w 1)
  · exact t.no_triple sk (off 0) (off 1) (off 2) x zz y a (by omega)
  exact t.no_triple sk (off 2) (off 0) (off 1) z (by rw [mutate_isSkew sk (w 1)];exact neg_ne_zero.mpr y) x
    (by omega) (by omega)

theorem triangle_rule (sk : IsSkew B) (t : Thin B S) {w : Fin 3 → Fin n}
    (cy : IsChordlessCycle (mutate k B) w) : Rule (compMut S B k) (mutate k B) w := by
  by_cases h : Straddles B k w
  · obtain ⟨off,⟨i,p⟩,j,q⟩ := h
    have turn (r : Fin 3) (u : EastWest B k (shiftW r w 1) (shiftW r w 2)) :
        Rule (compMut S B k) (mutate k B) w := by
      have res := tri_first sk t _ (shiftW_chordless r cy) (fun _ => off _) u
      unfold Rule at res; rwa [count_rotate,shiftW_fwd,shiftW_bwd] at res
    fin_cases i <;> fin_cases j
    · exact (p.not_ge q.le).elim
    · exact turn 2 (.inl ⟨p,q⟩)
    · exact turn 1 (.inr ⟨q,p⟩)
    · exact turn 2 (.inr ⟨q,p⟩)
    · exact (p.not_ge q.le).elim
    · exact turn 0 (.inl ⟨p,q⟩)
    · exact turn 1 (.inl ⟨p,q⟩)
    · exact turn 0 (.inr ⟨q,p⟩)
    · exact (p.not_ge q.le).elim
  exact step_wheels sk t.adm t.sym cy h

lemma Straddles.lt (h : Straddles B k w) {M : Mat n} (c : IsChordlessCycle M w) : d < n := by
  have subset : Finset.univ.image w ⊆ Finset.univ.erase k := by
    intro i hi;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_erase.mpr ⟨h.1 _,Finset.mem_univ _⟩
  have bound := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ c.inj,Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at bound
  have := k.isLt;omega

def LongWheels (S B : Mat n) (k : Fin n) : Prop := ∀ d (w : Fin d → Fin n),
  4 ≤ d → d < n → IsChordlessCycle (mutate k B) w → Straddles B k w → Critical S k w →
    Rule (compMut S B k) (mutate k B) w

/-- The equivalence is about the transported matrix; the target need
not have an admissible signing a priori. -/
theorem Thin.long_iff (t : Thin B S) (sk : IsSkew B) (k : Fin n) :
    Admissible (compMut S B k) (mutate k B) ↔ LongWheels S B k := by
  rw [t.wheel_iff sk k]
  refine ⟨fun h d w _ _ => h d w,fun h d w cyc str crit => ?_⟩
  rcases eq_or_lt_of_le cyc.three with eq|lt
  · subst d; exact triangle_rule sk t cyc
  · exact h d w lt (str.lt cyc) cyc str crit

lemma long_small (h : n ≤ 4) (S B : Mat n) (k : Fin n) : LongWheels S B k :=
  fun _ _ l r => by omega
end QuiverMutation.Seven
