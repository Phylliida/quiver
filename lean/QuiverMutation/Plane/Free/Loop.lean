import QuiverMutation.Plane.Free.Progress
/-!
## Iterate successful sweeps, without a cutoff or stored history

`loop` only sees a step function and the stage `(ref,cur)`. All termination
arguments are propositions. An iteration that rejects is charged too.
-/
namespace QuiverMutation.Plane.Free
open Costed
variable {n : ℕ}

inductive Outcome (n : ℕ) where
  | reject
  | finish
  | more (s : Stage n)

abbrev Iter (n : ℕ) := Stage n → Costed (Outcome n)

def Follows (go : Iter n) (t s : Stage n) : Prop := (go s).val = .more t

private structure Ready (go : Iter n) where
  st : Stage n
  valid : Acc (Follows go) st

private instance (go : Iter n) : WellFoundedRelation (Ready go) where
  rel x y := Follows go x.st y.st
  wf := by
    constructor
    rintro ⟨s,hs⟩
    induction hs with
    | intro s valid ih =>
      constructor
      rintro ⟨t,ht⟩ e
      exact ih t e

def loop (go : Iter n) (s : Stage n) (term : Acc (Follows go) s) : Costed (Option (Basis n)) :=
  let p := go s
  match h : p.val with
  | .reject => ⟨none,p.cost⟩
  | .finish => ⟨some s.cur,p.cost⟩
  | .more t =>
    let out := loop go t (term.inv (y:=t) h)
    ⟨out.val,p.cost+out.cost⟩
termination_by (⟨s,term⟩ : Ready go)
decreasing_by exact h

variable {go : Iter n} {s : Stage n}

structure Descent (go : Iter n) (I : Stage n → Prop) (M : Stage n → ℕ) : Prop where
  next : ∀ {s t}, I s → Follows go t s → I t ∧ M t < M s

variable {I : Stage n → Prop} {M : Stage n → ℕ}

theorem Descent.terminates {s : Stage n} (g : Descent go I M) (hs : I s) : Acc (Follows go) s := by
  apply Acc.intro
  intro t e
  exact g.terminates (g.next hs e).1
termination_by M s
decreasing_by exact (g.next hs e).2

theorem Descent.cost (g : Descent go I M) {C : ℕ} (step : ∀ t, I t → (go t).cost ≤ C)
    (hs : I s) (acc : Acc (Follows go) s) : (loop go s acc).cost ≤ (M s + 1) * C := by
  induction acc with
  | intro s h ih =>
    rw [loop]
    dsimp only
    have b := step s hs
    split
    · exact b.trans (Nat.le_mul_of_pos_left C (Nat.succ_pos _))
    · exact b.trans (Nat.le_mul_of_pos_left C (Nat.succ_pos _))
    · rename_i t ht
      obtain ⟨inv,lt⟩ := g.next hs (show Follows go t s from ht)
      rw [Nat.succ_mul,Nat.add_comm _ C]
      exact Nat.add_le_add b ((ih t ht inv).trans (Nat.mul_le_mul_right _ lt))

theorem Descent.sound (g : Descent go I M) {s : Stage n} (hs : I s) (acc : Acc (Follows go) s)
    {out : Basis n} (ok : (loop go s acc).val = some out) :
    ∃ t, I t ∧ (go t).val = .finish ∧ t.cur = out := by
  induction acc with
  | intro s h ih =>
    rw [loop] at ok
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i e;exact ⟨s,hs,e,Option.some.inj ok⟩
    · rename_i t ht;exact ih t ht (g.next hs ht).1 ok

theorem Descent.complete (g : Descent go I M) (good : ∀ t, I t → (go t).val ≠ .reject)
    (hs : I s) (acc : Acc (Follows go) s) :
    ∃ t, (loop go s acc).val = some t.cur ∧ I t ∧ (go t).val = .finish := by
  induction acc with
  | intro s h ih =>
    rw [loop]
    dsimp only
    split
    · rename_i e;exact absurd e (good s hs)
    · rename_i e;exact ⟨s,rfl,hs,e⟩
    · rename_i t ht;exact ih t ht (g.next hs ht).1

end QuiverMutation.Plane.Free
