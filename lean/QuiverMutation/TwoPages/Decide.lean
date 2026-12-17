import QuiverMutation.TwoPages.Order
import QuiverMutation.Plane.Bit.Driver

/-! ## Decision on arbitrary ranks

Use the proved spanning-tree Laurent selector for §§1–3. For the PSD case
use the verified source game in place of a surface recognition library.
The indefinite branch uses exactly one order and the new finite grid. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Laurent Plane.Bit Costed Dyadic Matrix UnitAlgo
variable {n m : ℕ} {B : Mat (m+1)}

def indefiniteC (B K S : Mat (m+1)) (r a : Fin (m+1)) : Costed Bool := do
  let (f,order) ← findC B K S r
  match order with
  | none => pure false
  | some o => orderC B o a f

def part (B : Mat (m+1)) (r a : Fin (m+1)) : Costed Bool := do
  tick (scans (m+1) (maxAbs B).size)
  if isAcyclicB B then pure true else
    let K ← treeC B
    let S := fromSym B K
    match ← classC (m+1) (ratM S) Finset.univ with
    | .wild => indefiniteC B K S r a
    | .regular v => gameC B (v.getD 0)
    | .excess => pure false

lemma part_iff (hb : IsSkew B) (conn : IsConnected B) (r a : Fin (m+1)) :
    (part B r a).val = true ↔ MutationAcyclic B := by
  simp only [part,val_bind]
  split
  · rename_i h;exact iff_of_true rfl ⟨[],by simpa using (isAcyclicB_iff hb).mp h⟩
  simp only [val_bind,tree_val,power_sym,class_val]
  rw [←show branch (sym B) = classify (m+1) (ratM (sym B)) Finset.univ by rfl]
  constructor
  · intro ok
    split at ok
    · simp only [indefiniteC,val_bind,find_val] at ok
      cases e : orderP B r with
      | none => rw [e] at ok;cases ok
      | some o => rw [e] at ok;exact order_sound (o:=o) (a:=a) (f:=Laurent.char B) hb ok
    · rw [game_val] at ok;exact game_sound hb ok
    · cases ok
  · intro yes
    obtain ⟨Q,ks,π,sk,up,he,hm⟩ := exists_acyclic_seed hb yes
    obtain ⟨ks',π',he'⟩ := hm
    have co := isConnected_of_mutateSeq_eq conn he'
    by_cases ps : IsPSD (cartan Q)
    · obtain ⟨C⟩ := compSys_of sk up co ps (Nat.succ_pos _) he
      obtain ⟨v,eq,hv⟩ := reserved hb conn sk up he C
      rw [eq];simp only [game_val,oneGame,Bool.and_eq_true]
      exact ⟨guard_all hb C [],extC_complete hb C hv⟩
    · have wi := isWild_of_not_psd Q sk up co ps
      obtain ⟨sd⟩ := spectralData_nonempty sk up co wi
      have hq : Base Q := ⟨sk,up,co,wi⟩
      obtain ⟨o,ho,L,p⟩ := order_complete hb conn hq sd he r
      have neg := not_psd hb conn p.compat sk up p.tr ps
      rw [branch_wild (label_sym hb conn p.compat) neg]
      simp only [indefiniteC,val_bind,find_val,ho]
      exact order_passes hb conn hq p a

def one : {n : ℕ} → Mat n → Costed Bool
  | 0, _ => pure true
  | _+1, B => part B 0 0

theorem one_iff {B : Mat n} (hb : IsSkew B) (conn : IsConnected B) :
    (one B).val = true ↔ MutationAcyclic B := by
  cases n with
  | zero => exact iff_of_true rfl ⟨[],1,fun i => i.elim0⟩
  | succ n => exact part_iff hb conn 0 0

def splitC : (n : ℕ) → Mat n → Costed Bool
  | 0,_ => pure true
  | n+1,B => do
    tick (splitBill (n+1) (maxAbs B).size)
    let S := Comp.closure B 0
    if ← one (table (Comp.subM B S)) then splitC _ (table (Comp.subM B Sᶜ)) else pure false
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

/-- Computable two-page decision algorithm, with charges. -/
def decideC (B : Mat n) : Costed Bool := splitC n B

lemma split_val (n : ℕ) (B : Mat n) :
    (splitC n B).val = decideCompD (fun M => (one M).val) n B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [splitC,decideCompD];rfl
    | succ n =>
      rw [splitC,decideCompD];simp only [val_bind,table_eq]
      cases (one (Comp.subM B (Comp.closure B 0))).val with
      | false => rfl
      | true => exact ih _ (Comp.length_compl_lt B) _

theorem decideC_iff {B : Mat n} (hb : IsSkew B) :
    (decideC B).val = true ↔ MutationAcyclic B := by
  rw [decideC,split_val]
  exact decideCompD_iff (fun M => (one M).val) (fun _ h c => one_iff h c) _ _ hb
end QuiverMutation.TwoPages
