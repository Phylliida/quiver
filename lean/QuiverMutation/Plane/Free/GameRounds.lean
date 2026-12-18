import QuiverMutation.Plane.Free.GameStep
namespace QuiverMutation.Plane.Free.Game
open UnitAlgo Costed FreeGame
variable {n : ℕ} {H : Finset (Fin n)} {A M : Mat n} {d : Fin n} {l : ℕ}

def pickCost (n : ℕ) := (n+1)*node n
def roundCost (n : ℕ) := pickCost n + (walkBill n + cMut n)
def findFast (M : Mat n) (H : Finset (Fin n)) (d : Fin n) := (List.finRange n).find? (pick M H d)
@[simp] lemma find_eq (M : Mat n) (H : Finset (Fin n)) (d) : findFast M H d = FreeGame.find M H d := by
  rw [findFast,pick_eq];rfl

def playFast (H : Finset (Fin n)) (d : Fin n) (A : Mat n) (l : ℕ)
    (M : Mat n) (ms : List (Fin n)) (h : Trace H d A l M ms) : Costed (GOut n) := do
  tick (pickCost n)
  if ∀ i ∈ H, M d i ≤ 0 then pure (.done M ms) else
  match e : findFast M H d with
  | none => pure (.blocked M ms)
  | some i => do
    have e' : FreeGame.find M H d = some i := (find_eq ..).symm.trans e
    let t := launch H i (FreeGame.good e') M ms h.dag
    tick t.cost
    match eq : t.val with
    | none => pure .failed
    | some (N,ys) => playFast H d A l N ys (h.update e' ((launch_eq ..).symm.trans eq)).1
termination_by n^3 - count A d l ms
decreasing_by
  have w := h.update e' ((launch_eq ..).symm.trans eq)
  have := w.1.bound;omega

lemma play_spec (ms : List (Fin n)) (h : Trace H d A l M ms) (f : ℕ) (hf : count A d l ms + f = fuel n) :
    (playFast H d A l M ms h).val = (gameC H d f M ms).val ∧
    (playFast H d A l M ms h).cost ≤ f * roundCost n := by
  induction f generalizing M ms with
  | zero => have := h.bound;unfold fuel at hf;omega
  | succ f ih =>
    rw [playFast,gameC,val_bind,val_bind,cost_bind,cost_tick,Nat.succ_mul]
    split
    · simp only [cost_pure,roundCost];exact ⟨trivial,by omega⟩
    split
    · rename_i e;rw [find_eq] at e;unfold FreeGame.find at e;rw [e,cost_pure];unfold roundCost;exact ⟨rfl,by omega⟩
    · rename_i i e
      have ep := e;rw [find_eq] at ep
      have le := launch_cost (FreeGame.good ep) h.dag ms
      have out := (launch_eq (FreeGame.good ep) h.dag ms).trans (congrArg Costed.val (fire_eq (FreeGame.good ep) h.dag (ms:=ms)))
      have ep' := ep;unfold FreeGame.find at ep';rw [ep']
      simp only [val_bind,cost_bind,cost_tick,←out]
      have pay : pickCost n + (launch H i (FreeGame.good ep) M ms h.dag).cost ≤ roundCost n := Nat.add_le_add_left le _
      split
      · rename_i no;rw [no,cost_pure];exact ⟨rfl,by omega⟩
      · rename_i N ys yes
        obtain ⟨inv,cnt⟩ := h.update ep ((launch_eq ..).symm.trans yes)
        obtain ⟨eq,bd⟩ := ih ys inv (by omega)
        constructor
        · conv_rhs => rw [yes]
          exact eq
        · omega

/-- A single Schur run plus ranking on the padded old restriction. -/
def setup (n : ℕ) := 256*(n+3)^5
def inspect (H : Finset (Fin n)) (d : Fin n) (A : Mat n) : Bool :=
  let R := restrictM A H
  guardOK A && decide (d ∉ H) && decide (IsSkew A) && (UnitAlgo.checkC R).val &&
    decide ((Bit.classC n (Laurent.ratM (cartan R)) Finset.univ).val = .regular none)
lemma inspect_eq (H : Finset (Fin n)) (d : Fin n) (A : Mat n) : inspect H d A = (pre H d A).val := by
  simp only [inspect,pre,val_bind];split <;> simp_all

def tryGame (H : Finset (Fin n)) (d : Fin n) (A : Mat n) (ms : List (Fin n)) : Costed (GOut n) := do
  tick (setup n)
  if e : inspect H d A then
    have h := (pre_iff.mp ((inspect_eq ..).symm.trans e)).2
    playFast H d A ms.length A ms ⟨h,⟨h.2.1,h.2.2.1⟩,le_rfl,by rw [List.drop_length];exact validRun_nil,
        by rw [List.drop_length];rfl⟩
  else pure .failed

def billFast (n : ℕ) := setup n + fuel n * roundCost n
lemma try_spec (H : Finset (Fin n)) (d : Fin n) (A : Mat n) (ms : List (Fin n)) :
    (tryGame H d A ms).val = (checked H d A ms).val ∧ (tryGame H d A ms).cost ≤ billFast n := by
  rw [checked_eq,tryGame,val_bind,val_bind,cost_bind,cost_tick,billFast]
  split
  · rename_i e
    have eq := (inspect_eq ..).symm.trans e
    rw [if_pos eq]
    have h := (pre_iff.mp eq).2
    obtain ⟨v,c⟩ := play_spec ms (H:=H) (M:=A) (A:=A) (l:=ms.length) (d:=d)
      ⟨h,⟨h.2.1,h.2.2.1⟩,le_rfl,by rw [List.drop_length];exact validRun_nil,
        by rw [List.drop_length];rfl⟩ (fuel n) (by simp [count])
    exact ⟨v,Nat.add_le_add_left c _⟩
  · rename_i e;rw [←inspect_eq,if_neg e];exact ⟨rfl,Nat.add_le_add_left (Nat.zero_le _) _⟩
end QuiverMutation.Plane.Free.Game
