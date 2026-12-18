import QuiverMutation.Plane.FreeGame.Trace
/-! The game and its proof. There is no counter in `play`: increasing
`posCount` supplies a termination measure, erased at execution. -/
namespace QuiverMutation.Plane.FreeGame
open UnitAlgo Costed
variable {n : ℕ} {H : Finset (Fin n)} {A M N : Mat n} {d i a : Fin n} {l : ℕ}
  {ms ys : List (Fin n)}

def find (M : Mat n) (H : Finset (Fin n)) (d : Fin n) := (List.finRange n).find? (pickB M H d)
lemma good (e : find M H d = some i) : i ∈ H := by
  have k : pickB M H d i = true := List.find?_some e
  simp only [pickB,decide_eq_true_eq] at k;exact k.1

lemma Trace.update (h : Trace H d A l M ms) (p : find M H d = some i)
    (run : (fire H i (good p) M ms h.dag).val = some (N,ys)) :
    Trace H d A l N ys ∧ count A d l ys = count A d l ms + 1 := by
  rw [fire_eq] at run;exact h.fired (List.find?_some p) run

def play (H : Finset (Fin n)) (d : Fin n) (A : Mat n) (l : ℕ)
    (M : Mat n) (ms : List (Fin n)) (h : Trace H d A l M ms) : Costed (GOut n) := do
  tick (cPick n)
  if ∀ i ∈ H, M d i ≤ 0 then pure (.done M ms) else
  match e : find M H d with
  | none => pure (.blocked M ms)
  | some i => do
    let t := fire H i (good e) M ms h.dag
    tick t.cost
    match eq : t.val with
    | none => pure .failed
    | some (N,ys) => play H d A l N ys (h.update e eq).1
termination_by n^3 - count A d l ms
decreasing_by
  have h1 := h.update e eq
  have hi := h1.1.bound
  omega

lemma play_eq (h : Trace H d A l M ms) (f : ℕ) (hf : count A d l ms + f = fuel n) :
    play H d A l M ms h = gameC H d f M ms := by
  induction f generalizing M ms with
  | zero => have := h.bound;unfold fuel at hf;omega
  | succ f ih =>
    rw [play,gameC];apply congrArg (fun g => Bind.bind _ g);funext u
    split
    · rfl
    split
    · rename_i e;unfold find at e;rw [e]
    · rename_i i e
      have eq := e;unfold find at eq;rw [eq];dsimp only
      split
      · rename_i nil
        rw [fire_eq] at nil
        simp only [fire_eq,Bind.bind,tick,nil]
      · rename_i N ys out
        obtain ⟨hn,hc⟩ := h.update e out
        have same := ih hn (by omega)
        rw [fire_eq] at out
        simp only [fire_eq,same,Bind.bind,tick,out]

def checked (H : Finset (Fin n)) (d : Fin n) (A : Mat n) (ms : List (Fin n)) : Costed (GOut n) := do
  let g := pre H d A
  tick g.cost
  if e : g.val then
    have h := (pre_iff.mp e).2
    play H d A ms.length A ms ⟨h,⟨h.2.1,h.2.2.1⟩,le_rfl,by rw [List.drop_length];exact validRun_nil,
        by rw [List.drop_length];rfl⟩
  else pure .failed

lemma checked_eq (H : Finset (Fin n)) (d : Fin n) (A : Mat n) (ms : List (Fin n)) :
    checked H d A ms = (do tick (pre H d A).cost
                           if (pre H d A).val then gameC H d (fuel n) A ms else pure .failed) := by
  rw [checked];dsimp only;apply congrArg (fun g => Bind.bind _ g);funext u
  split
  · apply play_eq;simp [count]
  · rfl

lemma checked_val (h : Ready H d A) (g : guardOK A = true) (ms) :
    (checked H d A ms).val = (gameC H d (fuel n) A ms).val := by
  rw [checked_eq,val_bind,if_pos (pre_iff.mpr ⟨g,h⟩)]

lemma checked_rel (H : Finset (Fin n)) (d : Fin n) (h : M = mutateSeq ms A) :
    OutRel A (checked H d M ms).val := by
  rw [checked_eq,val_bind];split
  · exact gameC_rel H d _ _ _ h
  · trivial

def bill (n : ℕ) := preBill n + fuel n*cRound n
lemma checked_cost (H : Finset (Fin n)) (d : Fin n) (M : Mat n) (ms) :
    (checked H d M ms).cost ≤ bill n := by
  rw [checked_eq,cost_bind,cost_tick,bill];apply Nat.add_le_add (pre_cost H d M)
  split
  · exact cost_gameC_le _ _ _ _ _
  · exact Nat.zero_le _
end QuiverMutation.Plane.FreeGame
