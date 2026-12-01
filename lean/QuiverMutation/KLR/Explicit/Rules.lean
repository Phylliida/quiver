import QuiverMutation.KLR.Explicit.Support
import QuiverMutation.KLR.Machine.SupportedTM1Thue

/-!
# Explicit seed, part 3: the explicit Post rule list (KLR port, milestone B3)

New file (not backported). Kegel–Li–Ren's Post rules (`PostMachine.Rule`, MIT License, © 2026 Qiuyu Ren)
form a set; their finite-state binary machine uses a noncomputable `liftState`. Here, generically:

* `PostMachine.rulesAt`, `rulesOf`, **`mem_rulesOf`**: the explicit list of Post's rules of a machine with a
  listed state set (5 halting rules or 3 move rules per state–letter pair);
* `liftStateC`, `finiteMachineC`, `postMachineC`: computable versions (membership in the support *list*),
  with `finiteMachineC_eq`, `postMachineC_eq` identifying them with their noncomputable machines;
* `phaseL`: the explicit list of phases.
-/

namespace Undecidability

namespace PostMachine

variable {Q : Type*}

/-- Post's rules at one state–letter pair. -/
def rulesAt (M : Machine Q) (q : Q) (a : Bool) : List (List (Symbol Q) × List (Symbol Q)) :=
  match M q a with
  | none =>
      ([Symbol.leftMarker, Symbol.tape a, Symbol.state q, Symbol.rightMarker],
        [Symbol.rightMarker, Symbol.leftMarker]) ::
      ([false, true].map fun b =>
        ([Symbol.tape b, Symbol.tape a, Symbol.state q], [Symbol.tape a, Symbol.state q])) ++
      ([false, true].map fun b =>
        ([Symbol.tape a, Symbol.state q, Symbol.tape b], [Symbol.tape a, Symbol.state q]))
  | some ⟨q', a', Direction.left⟩ =>
      ([Symbol.leftMarker, Symbol.tape a, Symbol.state q],
        [Symbol.leftMarker, Symbol.tape false, Symbol.state q', Symbol.tape a']) ::
      [false, true].map fun b =>
        ([Symbol.tape b, Symbol.tape a, Symbol.state q], [Symbol.tape b, Symbol.state q', Symbol.tape a'])
  | some ⟨q', a', Direction.right⟩ =>
      ([Symbol.tape a, Symbol.state q, Symbol.rightMarker],
        [Symbol.tape a', Symbol.tape false, Symbol.state q', Symbol.rightMarker]) ::
      [false, true].map fun b =>
        ([Symbol.tape a, Symbol.state q, Symbol.tape b], [Symbol.tape a', Symbol.tape b, Symbol.state q'])

/-- Post's rules of a machine whose states are listed by `QL`. -/
def rulesOf (M : Machine Q) (QL : List Q) : List (List (Symbol Q) × List (Symbol Q)) :=
  QL.flatMap fun q => [false, true].flatMap fun a => rulesAt M q a

theorem rule_of_mem_rulesAt {M : Machine Q} {q : Q} {a : Bool} {l r : List (Symbol Q)}
    (h : (l, r) ∈ rulesAt M q a) : Rule M l r := by
  unfold rulesAt at h
  split at h
  next hM =>
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Rule.halt hM
    rcases List.mem_append.1 h with h | h
    · obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
      exact Rule.eraseLeft hM b
    · obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
      exact Rule.eraseRight hM b
  next q' a' hM =>
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Rule.moveLeftBoundary hM
    · obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
      exact Rule.moveLeft hM b
  next q' a' hM =>
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Rule.moveRightBoundary hM
    · obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
      exact Rule.moveRight hM b

theorem mem_rulesAt_of_rule {M : Machine Q} {l r : List (Symbol Q)} (h : Rule M l r) :
    ∃ q a, (l, r) ∈ rulesAt M q a := by
  cases h with
  | @halt q a hM => exact ⟨q, a, by unfold rulesAt; rw [hM]; simp⟩
  | @eraseLeft q a hM b => exact ⟨q, a, by unfold rulesAt; rw [hM]; cases b <;> simp⟩
  | @eraseRight q a hM b => exact ⟨q, a, by unfold rulesAt; rw [hM]; cases b <;> simp⟩
  | @moveLeftBoundary q a q' a' hM => exact ⟨q, a, by unfold rulesAt; rw [hM]; simp⟩
  | @moveLeft q a q' a' hM b => exact ⟨q, a, by unfold rulesAt; rw [hM]; cases b <;> simp⟩
  | @moveRightBoundary q a q' a' hM => exact ⟨q, a, by unfold rulesAt; rw [hM]; simp⟩
  | @moveRight q a q' a' hM b => exact ⟨q, a, by unfold rulesAt; rw [hM]; cases b <;> simp⟩

/-- **The explicit rule list is Post's rule set.** -/
theorem mem_rulesOf (M : Machine Q) {QL : List Q} (hQ : ∀ q, q ∈ QL) (l r : List (Symbol Q)) :
    (l, r) ∈ rulesOf M QL ↔ Rule M l r := by
  constructor
  · intro h
    obtain ⟨q, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
    exact rule_of_mem_rulesAt h
  · intro h
    obtain ⟨q, a, h⟩ := mem_rulesAt_of_rule h
    exact List.mem_flatMap.2 ⟨q, hQ q, List.mem_flatMap.2 ⟨a, by cases a <;> simp, h⟩⟩

end PostMachine

namespace Explicit

open Turing

/-- The explicit list of phases. -/
def phaseL {Q : Type*} (QL : List Q) : List (TM0PostAdapter.Phase Q) :=
  QL.map TM0PostAdapter.Phase.normal ++ QL.map TM0PostAdapter.Phase.returnLeft

theorem mem_phaseL {Q : Type*} {QL : List Q} (hQ : ∀ q, q ∈ QL) (p : TM0PostAdapter.Phase Q) :
    p ∈ phaseL QL := by
  rcases p with q | q <;> simp [phaseL, hQ q]

section Machine

variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ] [DecidableEq Γ] [Fintype Γ]
  [DecidableEq σ] [Fintype σ] [DecidableEq Λ] (B : TM1BinaryAdapter.Code Γ) (M : Λ → TM1.Stmt Γ Λ σ)
  {S : Finset Λ} (hS : TM1.Supports M S) {ΓL : List Γ} (hΓ : ∀ a, a ∈ ΓL) {σL : List σ}
  (hσ : ∀ v, v ∈ σL) {SL : List Λ} (hSL : ∀ l, l ∈ SL ↔ l ∈ S)

/-- Computable `finiteStateInhabited` (definitionally equal to it). -/
@[reducible] def stateInhabitedC : Inhabited (StateG B M S) :=
  ⟨⟨default, (TM1BinaryAdapter.machine_supports B M S hS).1⟩⟩

include hS hΓ hσ hSL in
/-- Computable `liftState`: membership is decided in the support list. -/
def liftStateC (q : TM1to0.Λ' (TM1BinaryAdapter.program B M)) : StateG B M S :=
  if hq : q ∈ supportLG B M ΓL σL SL then ⟨q, (mem_supportLG B M hΓ hσ hSL q).1 hq⟩
  else (stateInhabitedC B M hS).default

/-- Computable `finiteMachine`. -/
def finiteMachineC :
    @TM0.Machine Bool (StateG B M S) (stateInhabitedC B M hS) :=
  fun q a => (TM1BinaryAdapter.machine B M q.1 a).map fun p =>
    (liftStateC B M hS hΓ hσ hSL p.1, p.2)

theorem liftStateC_eq (q : TM1to0.Λ' (TM1BinaryAdapter.program B M)) :
    liftStateC B M hS hΓ hσ hSL q =
      TM0FiniteRestriction.liftState (TM1BinaryAdapter.machine B M) (TM1BinaryAdapter.support B M S)
        (TM1BinaryAdapter.machine_supports B M S hS) q := by
  unfold liftStateC TM0FiniteRestriction.liftState
  by_cases hq : q ∈ TM1BinaryAdapter.support B M S
  · have hq' := (mem_supportLG B M hΓ hσ hSL q).2 hq
    rw [dif_pos hq', dif_pos hq]
  · have hq' : q ∉ supportLG B M ΓL σL SL := fun h => hq ((mem_supportLG B M hΓ hσ hSL q).1 h)
    rw [dif_neg hq', dif_neg hq]
    try rfl

theorem finiteMachineC_eq :
    finiteMachineC B M hS hΓ hσ hSL = TM1BinaryAdapter.finiteMachine B M S hS := by
  funext q a
  unfold finiteMachineC TM1BinaryAdapter.finiteMachine TM0FiniteRestriction.machine
  cases TM1BinaryAdapter.machine B M q.1 a with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [liftStateC_eq]

/-- Computable `postMachine`. -/
def postMachineC : PostMachine.Machine (TM0PostAdapter.Phase (StateG B M S)) :=
  @TM0PostAdapter.machine (StateG B M S) (stateInhabitedC B M hS)
    (finiteMachineC B M hS hΓ hσ hSL)

theorem postMachineC_eq :
    postMachineC B M hS hΓ hσ hSL = SupportedTM1Thue.postMachine B M S hS := by
  unfold postMachineC SupportedTM1Thue.postMachine
  rw [finiteMachineC_eq]

end Machine

end Explicit

end Undecidability
