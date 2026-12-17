import QuiverMutation.TwoPages.Schedule

/-! ## The soundness half of §5

No assumption about eigenvalues, cutoffs or the two query methods. The
ordered step preserves a witness that expresses the original real roots
in the current basis. Finishing at an obtuse matrix turns this into a
frame. In particular an inaccurate sign on a negative input cannot lead
to accepting an invalid frame. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Costed Matrix DyadicDescent
variable {n J D : ℕ} {U : Mat n} {q : Reader n} {b ref : Basis n} {t : Fin n}
    {dir : Bool} {k : ℕ} {p : Bool × Basis n}

lemma crossing_inv {z : Fin n} (hi : b.Inv U)
    (h : (crossing U q J ref b t z).val = some p) : p.2.Inv U := by
  simp only [crossing,val_bind] at h
  split at h;cases h
  split at h;cases h
  rename_i d step
  simp only [store_eq] at h
  split at h
  · simp only [val_bind,val_pure] at h
    split at h
    · obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp h
      exact step_inv hi step
    · cases h
  · cases h

lemma travel_inv (hi : b.Inv U) (h : (travelC D U q J ref t dir k b).val = some p) :
    p.2.Inv U := by
  induction k generalizing b with
  | zero => rw [travelC,val_pure] at h;cases h;exact hi
  | succ k ih =>
    rw [travelC,val_bind] at h;split at h;cases h
    rw [follow_val] at h
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp h
    have e := crossing_inv hi ha
    split at he
    · rw [val_pure] at he;cases he;exact e
    · exact ih e he

lemma sweep_inv {x y : Fin n} (hi : b.Inv U) (h : (sweep D U q J ref b x y).val = some p) :
    p.2.Inv U := by
  rw [sweep,follow_val] at h
  obtain ⟨a,_,he⟩ := Option.bind_eq_some_iff.mp h
  exact travel_inv hi he

lemma round_inv {r : Result n} (hi : b.Inv U) (h : (roundC D U q J ref k b).val = some r) :
    r.basis.Inv U := by
  induction k generalizing b with
  | zero => cases h
  | succ k ih =>
    simp only [roundC,val_bind] at h
    split at h
    · rw [val_pure] at h;cases h;exact hi
    · rw [follow_val] at h
      obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp h
      have e := sweep_inv hi ha
      split at he
      · rw [val_pure] at he;cases he;exact e
      · exact ih e he

lemma epochs_inv {d : Basis n} (hi : b.Inv U) (h : (epochs D U q J k b).val = some d) :
    d.Inv U := by
  induction k generalizing b with
  | zero => cases h
  | succ k ih =>
    rw [epochs,follow_val] at h
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp h
    have e := round_inv hi ha
    cases a with
    | done out => change some out = some d at he;cases he;exact e
    | restart out => exact ih e he

theorem recover_sound {V : Mat n} {β : ℕ} (ht : IsUnitri U)
    (h : (recover D U q β).val = some V) : Cert U V := by
  simp only [recover,val_bind,start_val] at h
  split at h
  · simp only [val_bind] at h
    split at h;cases h
    rename_i d he
    have hi := epochs_inv (inv_orient ht _) he
    rw [val_pure] at h;split at h
    · rename_i hob;cases h;exact hi.finish hob
    · cases h
  · cases h
end QuiverMutation.TwoPages
