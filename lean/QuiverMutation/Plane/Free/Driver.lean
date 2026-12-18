import QuiverMutation.Plane.Free.Trial
import QuiverMutation.Plane.FreeGame.Main
import QuiverMutation.Plane.Bit.Driver
/-!
## Direct Laurent selector, uncapped game, projected reduction

The only recursion outside a component is on its strictly smaller
complement. The meter is kept abstract for now: it cannot affect acceptance.
-/
namespace QuiverMutation.Plane.Free
open Matrix Laurent Dyadic Costed
variable {n m : ℕ} {B : Mat (m+1)} {M : Meter}

def indefiniteC (M : Meter) (B K S : Mat (m+1)) (r a : Fin (m+1)) : Costed Bool := do
  let (f,o) ← Bit.findC B K S r
  match o with
  | none => pure false
  | some o => Free.trial M B o a f

lemma indefinite_val (M : Meter) (B : Mat (m+1)) (r a) :
    (indefiniteC M B (power B) (sym B) r a).val =
    match orderP B r with
    | none => false
    | some o => (Free.trial M B o a (Laurent.char B)).val := by
  simp only [indefiniteC,val_bind,Bit.find_val];cases orderP B r <;> rfl

def componentC (M : Meter) (B : Mat (m+1)) (r a : Fin (m+1)) : Costed Bool := do
  tick (Bit.scans (m+1) (maxAbs B).size)
  if isAcyclicB B then pure true else
    let K ← Bit.treeC B
    let S := Bit.fromSym B K
    let mode ← Bit.classC (m+1) (ratM S) Finset.univ
    match mode with
    | .wild => indefiniteC M B K S r a
    | .regular v => FreeGame.oneGameC B (v.getD 0)
    | .excess => pure false

lemma component_val (M : Meter) (B : Mat (m+1)) (r a) :
    (componentC M B r a).val =
    if isAcyclicB B then true else
      match branch (sym B) with
      | .wild => (indefiniteC M B (power B) (sym B) r a).val
      | .regular v => (FreeGame.oneGameC B (v.getD 0)).val
      | .excess => false := by
  simp only [componentC,val_bind];split
  · rfl
  simp only [val_bind,Bit.tree_val,Bit.power_sym,Bit.class_val,branch]
  cases Laurent.classify (m+1) (ratM (sym B)) Finset.univ <;> rfl

theorem component_sound (hb : IsSkew B) {r a}
    (h : (componentC M B r a).val = true) : MutationAcyclic B := by
  rw [component_val] at h;split at h
  · rename_i ac;exact ⟨[],by simpa using (isAcyclicB_iff hb).mp ac⟩
  split at h
  · rw [indefinite_val] at h;split at h
    · cases h
    · exact Free.trial_sound hb h
  · exact FreeGame.game_sound hb h
  · cases h

abbrev Tariff := ℕ → ℕ → Meter
variable {bill : Tariff}

def part (bill : Tariff) : {n : ℕ} → Mat n → Costed Bool
  | 0,_ => pure true
  | n+1,B => componentC (bill (n+1) (maxAbs B).size) B 0 0

def components (bill : Tariff) : (n : ℕ) → Mat n → Costed Bool
  | 0,_ => pure true
  | n+1,B => do
    tick (Bit.splitBill (n+1) (maxAbs B).size)
    let S := Comp.closure B 0
    let y ← Free.part bill (Bit.table (Comp.subM B S))
    if y then components bill _ (Bit.table (Comp.subM B Sᶜ)) else pure false
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

lemma parts (bill : Tariff) (n : ℕ) (B : Mat n) : (components bill n B).val =
    decideCompD (fun X => (Free.part bill X).val) n B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [components,decideCompD];rfl
    | succ n =>
      rw [components,decideCompD];simp only [val_bind,Bit.table_eq]
      cases (Free.part bill (Comp.subM B (Comp.closure B 0))).val with
      | false => rfl
      | true => exact ih _ (Comp.length_compl_lt B) _

theorem sound (bill : Tariff) {n : ℕ} {B : Mat n} (hb : IsSkew B)
    (ok : (components bill n B).val = true) : MutationAcyclic B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨[],1,fun i => i.elim0⟩
    | succ n =>
      rw [parts,decideCompD,Bool.and_eq_true,←parts] at ok
      rw [Comp.mutationAcyclic_iff_split hb (Comp.closed_closure hb 0)]
      refine ⟨?_,ih _ (Comp.length_compl_lt B) (Comp.subM_skew hb _) ok.2⟩
      have part_sound {l : ℕ} {X : Mat l} (hx : IsSkew X) (h : (Free.part bill X).val) : MutationAcyclic X := by
        cases l with
        | zero => exact ⟨[],1,fun i => i.elim0⟩
        | succ l => exact component_sound hx (M:=bill (l+1) (maxAbs X).size) (r:=0) (a:=0) h
      exact part_sound (Comp.subM_skew hb _) ok.1
end QuiverMutation.Plane.Free
