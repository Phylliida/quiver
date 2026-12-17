import QuiverMutation.TwoPages.Bracket

/-! Every non-rejected strict step is an ordered exchange. In a separated
chamber every successful weak step also passes the strict tests. This is
only a proof comparison: the program does not execute a second descent. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Matrix Costed DyadicDescent
variable {n β J : ℕ} {U : Mat n} {φ : Fin n → ℝ} {b d ref : Basis n}
    {t z : Fin n} {q : Reader n}

def passed (U : Mat n) (q : Reader n) (b d : Basis n) (m : Plane.Move n) : Costed Bool := do
  let valid ← inRange q d
  if b.contact U m.x m.y = 0 then pure valid else
    let tests ← strictTests q b d m
    pure (valid && tests)

lemma Ready.step (p : Ready U β q φ) (r : Plane.Reach U φ (raw q.sign) b)
    (adj : Plane.Adj b t z) {m : Plane.Move n}
    (c : choose (raw q.sign) b (b.contact U t z) t z (box n β) = some m)
    (e : Plane.step U b m = some d) :
    (passed U q b d m).val = true ∧ Plane.Reach U φ (raw q.sign) d := by
  rcases lt_trichotomy (b.contact U t z) 0 with neg|zero|pos
  · simp [choose,neg] at c
  · have mv : m = ⟨t,z,.sub⟩ := by simpa [choose,zero,eq_comm] using c
    subst m
    have ed : d = b.perform U t z .sub := by simpa [Plane.step,adj_true adj,Act.Legal,eq_comm] using e
    subst d
    have d0 := ordinary_dec (r.nn p.ex) (adj_ne adj) zero.ge (Or.inl zero) (by
      rw [zero,Int.cast_zero,zero_mul];exact r.nn p.ex z)
    have r' := Plane.Reach.next r adj zero.ge (Or.inl zero) (show Act.sub.Legal _ from trivial) d0
    exact ⟨by simp only [passed,val_bind,p.range r',zero,if_true,val_pure],r'⟩
  · obtain ⟨x,y,sh,eq,hxy⟩ := shorter_spec p.laws r (adj_ne adj) pos
    have adj' : Plane.Adj b x y := by
      rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact adj;exact adj_rev adj
    have he : b.contact U x y = b.contact U t z := by
      rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;rfl;exact b.symm U _ _
    have hp : 0 < b.contact U x y := he.symm ▸ pos
    obtain ⟨ac,ch⟩ := change_exists p.laws r adj' hp hxy
    have eqm := Option.some.inj (c.symm.trans (change_choose pos sh he ch))
    subst m
    have ed : d = b.perform U x y ac := by simpa [Plane.step,adj_true adj',ch.1,eq_comm] using e
    subst d
    have r' := Plane.Reach.next r adj' hp.le (Or.inr hxy) ch.1 ch.2.1
    exact ⟨by simp only [passed,val_bind,p.range r',if_neg hp.ne',p.strict r adj' hp hxy ch,
      val_pure,Bool.true_and], r'⟩

/-- Once the coordinate box succeeds, `tests` checks weak decrease and
computes the restart flag. `passed` adds the short proof's strict tests. -/
def crossing (U : Mat n) (q : Reader n) (J : ℕ) (ref b : Basis n) (t z : Fin n) :
    Costed (Option (Bool × Basis n)) := do
  let opt ← moveC q.sign b (b.contact U t z) t z J
  match opt with
  | none => pure none
  | some m =>
    match Plane.step U b m with
    | none => pure none
    | some next =>
      let d := store next
      if inBox J d then do
        let extra ← passed U q b d m
        let restart ← tests q.sign ref b d
        pure (if extra then restart.map fun flag => (flag,d) else none)
      else pure none

/-- On invariant inputs, `x` preserves success of `y` and the invariant. -/
structure Follows {α : Type} (P : Prop) (I : α → Prop) (x y : Option α) : Prop where
  up : P → ∀ v, y = some v → x = some v ∧ I v

namespace Follows
variable {α γ : Type} {P : Prop} {I : α → Prop} {K : γ → Prop} {x y : Option α}
lemma fail : Follows P I none none := ⟨by simp⟩
lemma done {a : α} (p : P → I a) : Follows P I (some a) (some a) :=
  ⟨fun h _ e => by cases e;exact ⟨rfl,p h⟩⟩
lemma bind {f g : α → Option γ} (h : Follows P I x y) (k : ∀ a, Follows (I a) K (f a) (g a)) :
    Follows P K (x.bind f) (y.bind g) := by
  constructor
  · intro hp v e
    obtain ⟨a,ea,ev⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨xa,pa⟩ := h.up hp a ea
    obtain ⟨e',pv⟩ := (k a).up pa v ev
    exact ⟨Option.bind_eq_some_iff.mpr ⟨a,xa,e'⟩,pv⟩
end Follows

def Live (U : Mat n) (β : ℕ) (q : Reader n) (b : Basis n) : Prop :=
  ∃ φ, Ready U β q φ ∧ Plane.Reach U φ (raw q.sign) b

theorem crossing_sim (adj : Plane.Adj b t z) :
    Follows (Live U β q b) (fun out => Live U β q out.2)
      (crossing U q (box n β) ref b t z).val (attempt U q.sign (box n β) ref b t z).val := by
  constructor
  rintro ⟨φ,p,r⟩ v h
  simp only [attempt,val_bind,choose_val] at h
  cases c : choose (raw q.sign) b (b.contact U t z) t z (box n β) with
  | none => rw [c] at h;cases h
  | some m =>
    rw [c] at h
    simp only [crossing,val_bind,move_ok p.ex c]
    dsimp only at h
    cases e : Plane.step U b m with
    | none => rw [e] at h;cases h
    | some next =>
      rw [e] at h
      simp only [store_eq] at h ⊢
      split
      · rename_i ok
        rw [if_pos ok] at h
        obtain ⟨a,r'⟩ := p.step r adj c e
        simp only [val_bind,val_pure,if_pos a] at h ⊢
        refine ⟨h,?_⟩
        cases k : (tests q.sign ref b next).val with
        | none => rw [k] at h;cases h
        | some flag => rw [k] at h;cases h;exact ⟨φ,p,r'⟩
      · rename_i no;rw [if_neg no] at h;cases h
end QuiverMutation.TwoPages
