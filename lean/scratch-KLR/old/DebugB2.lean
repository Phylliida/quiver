import QuiverMutation.KLR.Explicit.Code

/-!
# Explicit seed, part 2: explicit supports and alphabet (KLR port, milestone B2)

New file (not backported). For the source program `M₁ = oneTapeProgram` (Mathlib's `TM2to1.tr PartrecToTM2.tr`)
with the support of the explicit universal code, and the explicit binary code `codeΓ₁`:

* computable list versions of `TM1to1.writes`, `TM1to1.trSupp`, `TM1.stmts`, `TM1to0.trStmts` for the binary
  program (`supportL`, `mem_supportL`);
* computable decidable equality for the binary statements, labels, phases and Post symbols;
* the explicit list `stateL` of the finite binary state type, the explicit alphabet list `symL` (both nodup and
  complete), and the explicit equivalence `alphaEquiv : Fin symL.length ≃ Alphabet`.
-/

namespace Undecidability
namespace Explicit

open Turing PartrecToTM2

/-- The start label of the source program for the explicit universal code. -/
@[reducible] def instOT : Inhabited FixedMachine.OneTapeState := FixedMachine.oneTapeStateInhabited Exec.univCodeE

attribute [local instance high] instOT

/-- The source TM1 alphabet (`Exec.Γ₁`). -/
abbrev G₁ := FixedMachine.TapeSymbol
/-- The source TM1 labels. -/
abbrev L₁ := FixedMachine.OneTapeState
/-- The source TM1 variables. -/
abbrev V₁ := Option FixedMachine.Symbol

/-- The source program. -/
abbrev M₁ : L₁ → TM1.Stmt G₁ L₁ V₁ := FixedMachine.oneTapeProgram

/-- The source support for the explicit universal code. -/
noncomputable abbrev S₁ : Finset L₁ := FixedMachine.oneTapeSupport Exec.univCodeE

theorem M₁_supports : TM1.Supports M₁ S₁ := FixedMachine.oneTapeProgram_supports Exec.univCodeE

/-- The computable list of the source support (`Exec.S₁L`). -/
def S₁L : List L₁ := Exec.S₁L Exec.univCodeE

theorem mem_S₁L (x : L₁) : x ∈ S₁L ↔ x ∈ S₁ := Exec.mem_S₁L Exec.univCodeE x

/-- All letters of `Γ₁`. -/
def G₁L : List G₁ := (List.range 1250).map Exec.decΓ

theorem mem_G₁L (x : G₁) : x ∈ G₁L :=
  List.mem_map.2 ⟨Exec.encΓ x, List.mem_range.2 (Exec.encΓ_lt x), Exec.decΓ_encΓ x⟩

/-! ### List versions of Mathlib's supports -/

section Lists

variable {Γ Λ σ : Type*}

/-- List version of `TM1to1.writes`. -/
def writesL (ΓL : List Γ) : TM1.Stmt Γ Λ σ → List (TM1to1.Λ' Γ Λ σ)
  | .move _ q => writesL ΓL q
  | .write _ q => ΓL.map (fun a => TM1to1.Λ'.write a q) ++ writesL ΓL q
  | .load _ q => writesL ΓL q
  | .branch _ q₁ q₂ => writesL ΓL q₁ ++ writesL ΓL q₂
  | .goto _ => []
  | .halt => []

theorem mem_writesL [Fintype Γ] {ΓL : List Γ} (hΓ : ∀ a, a ∈ ΓL) (q : TM1.Stmt Γ Λ σ)
    (x : TM1to1.Λ' Γ Λ σ) : x ∈ writesL ΓL q ↔ x ∈ TM1to1.writes q := by
  induction q with
  | move d q ih => simp [writesL, TM1to1.writes, ih]
  | write f q ih => simp [writesL, TM1to1.writes, ih, hΓ]
  | load f q ih => simp [writesL, TM1to1.writes, ih]
  | branch p q₁ q₂ ih₁ ih₂ => simp [writesL, TM1to1.writes, ih₁, ih₂]
  | goto l => simp [writesL, TM1to1.writes]
  | halt => simp [writesL, TM1to1.writes]

/-- List version of `TM1to1.trSupp`. -/
def trSuppL (ΓL : List Γ) (M : Λ → TM1.Stmt Γ Λ σ) (SL : List Λ) : List (TM1to1.Λ' Γ Λ σ) :=
  SL.flatMap fun l => TM1to1.Λ'.normal l :: writesL ΓL (M l)

theorem mem_trSuppL [Fintype Γ] {ΓL : List Γ} (hΓ : ∀ a, a ∈ ΓL) (M : Λ → TM1.Stmt Γ Λ σ)
    {SL : List Λ} {S : Finset Λ} (hS : ∀ l, l ∈ SL ↔ l ∈ S) (x : TM1to1.Λ' Γ Λ σ) :
    x ∈ trSuppL ΓL M SL ↔ x ∈ TM1to1.trSupp M S := by
  simp only [trSuppL, List.mem_flatMap, List.mem_cons, TM1to1.trSupp, Finset.mem_biUnion,
    Finset.mem_insert, hS, mem_writesL hΓ]

/-- List version of `TM1.stmts`. -/
def stmtsL' {Γ' Λ' σ' : Type*} (M : Λ' → TM1.Stmt Γ' Λ' σ') (SL : List Λ') :
    List (Option (TM1.Stmt Γ' Λ' σ')) :=
  none :: SL.flatMap fun l => (Exec.stmts₁L (M l)).map some

theorem mem_stmtsL' {Γ' Λ' σ' : Type*} (M : Λ' → TM1.Stmt Γ' Λ' σ') {SL : List Λ'} {S : Finset Λ'}
    (hS : ∀ l, l ∈ SL ↔ l ∈ S) (q : Option (TM1.Stmt Γ' Λ' σ')) :
    q ∈ stmtsL' M SL ↔ q ∈ TM1.stmts M S := by
  rcases q with _ | q
  · simp [stmtsL', TM1.stmts]
  · simp [stmtsL', TM1.stmts, hS, Exec.mem_stmts₁L]

end Lists

/-! ### The binary program and its support -/

section Generic

variable {Γ Λ σ : Type*} [Inhabited Γ] [Fintype Γ] [Fintype σ]

/-- List version of `TM1BinaryAdapter.support` from lists of letters, variables and source labels. -/
def supportLG (B : TM1BinaryAdapter.Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) (ΓL : List Γ) (σL : List σ)
    (SL : List Λ) : List (TM1to0.Λ' (TM1BinaryAdapter.program B M)) :=
  (stmtsL' (TM1BinaryAdapter.program B M) (trSuppL ΓL M SL)).flatMap fun q => σL.map fun v => (q, v)

theorem mem_supportLG (B : TM1BinaryAdapter.Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) {ΓL : List Γ}
    (hΓ : ∀ a, a ∈ ΓL) {σL : List σ} (hσ : ∀ v, v ∈ σL) {SL : List Λ} {S : Finset Λ}
    (hS : ∀ l, l ∈ SL ↔ l ∈ S) (q : TM1to0.Λ' (TM1BinaryAdapter.program B M)) :
    q ∈ supportLG B M ΓL σL SL ↔ q ∈ TM1BinaryAdapter.support B M S := by
  have hS' := mem_trSuppL hΓ M hS
  obtain ⟨o, v⟩ := q
  unfold TM1BinaryAdapter.support TM1to0.trStmts
  constructor
  · intro h
    obtain ⟨o', ho', hv⟩ := List.mem_flatMap.1 h
    obtain ⟨v', -, he⟩ := List.mem_map.1 hv
    cases he
    exact Finset.mem_product.2 ⟨(mem_stmtsL' _ hS' o).1 ho', Finset.mem_univ _⟩
  · intro h'
    have h := (Finset.mem_product.1 h').1
    exact List.mem_flatMap.2 ⟨o, (mem_stmtsL' _ hS' o).2 h, List.mem_map.2 ⟨v, hσ v, rfl⟩⟩

end Generic

/-- The binary program. -/
abbrev PB := TM1BinaryAdapter.program codeΓ₁ M₁

/-- The binary labels. -/
abbrev LB := TM1to1.Λ' G₁ L₁ V₁

/-- The computable list of the binary TM0 support. -/
def supportL : List (TM1to0.Λ' PB) := supportLG codeΓ₁ M₁ G₁L Exec.optΓL S₁L

theorem mem_supportL (q : TM1to0.Λ' PB) :
    q ∈ supportL ↔ q ∈ TM1BinaryAdapter.support codeΓ₁ M₁ S₁ :=
  mem_supportLG codeΓ₁ M₁ mem_G₁L Exec.mem_optΓL (fun l => mem_S₁L l) q

/-! ### Decidable equality -/

section DecEq

/-- Decidable equality of binary statements (function fields on `Bool × V₁`). -/
instance decEqStmtB {Λ : Type*} [DecidableEq Λ] : DecidableEq (TM1.Stmt Bool Λ V₁) := fun a b => by
  induction a generalizing b <;> cases b
  case move.move d q ih d' q' => exact decidable_of_iff' (d = d' ∧ q = q') (by simp)
  case write.write f q ih f' q' => exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case load.load f q ih f' q' => exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch p q₁ q₂ ih₁ ih₂ p' q₁' q₂' =>
    exact decidable_of_iff' (p = p' ∧ q₁ = q₁' ∧ q₂ = q₂') (by simp)
  case goto.goto l l' => exact decidable_of_iff' (l = l') (by simp)
  case halt.halt => exact .isTrue rfl
  all_goals exact .isFalse (by intro e; cases e)

instance decEqL₁ : DecidableEq L₁ := Exec.decEqΛ₁

instance decEqStmt₁ : DecidableEq (TM1.Stmt G₁ L₁ V₁) := Exec.decEqTM1Stmt

/-- Decidable equality of the binary labels. -/
instance decEqLB : DecidableEq LB := fun a b => by
  cases a <;> cases b
  case normal.normal l l' => exact decidable_of_iff' (l = l') (by simp)
  case write.write a q a' q' => exact decidable_of_iff' (a = a' ∧ q = q') (by simp)
  all_goals exact .isFalse (by intro e; cases e)

instance decEqStateB : DecidableEq (TM1to0.Λ' PB) :=
  inferInstanceAs (DecidableEq (Option (TM1.Stmt Bool LB V₁) × V₁))

instance decEqPhase {Q : Type*} [DecidableEq Q] : DecidableEq (TM0PostAdapter.Phase Q) := fun a b => by
  cases a <;> cases b
  case normal.normal q q' => exact decidable_of_iff' (q = q') (by simp)
  case returnLeft.returnLeft q q' => exact decidable_of_iff' (q = q') (by simp)
  all_goals exact .isFalse (by intro e; cases e)

instance decEqSymbol {Q : Type*} [DecidableEq Q] : DecidableEq (PostMachine.Symbol Q) := fun a b => by
  cases a <;> cases b
  case tape.tape x y => exact decidable_of_iff' (x = y) (by simp)
  case state.state q q' => exact decidable_of_iff' (q = q') (by simp)
  case leftMarker.leftMarker => exact .isTrue rfl
  case rightMarker.rightMarker => exact .isTrue rfl
  all_goals exact .isFalse (by intro e; cases e)

end DecEq

/-! ### The finite state type and the alphabet -/

/-- The finite binary state type (definitionally `SupportedTM1Thue.State codeΓ₁ M₁ S₁`). -/
abbrev StateE := {q : TM1to0.Λ' PB // q ∈ TM1BinaryAdapter.support codeΓ₁ M₁ S₁}

/-- The Thue alphabet (definitionally `SupportedTM1Thue.Alphabet codeΓ₁ M₁ S₁`). -/
abbrev AlphaE := PostMachine.Symbol (TM0PostAdapter.Phase StateE)


set_option maxHeartbeats 400000 in
def test1 : List (TM1to0.Λ' PB) := supportL.dedup
theorem t3 (q : TM1to0.Λ' PB) (hq : q ∈ supportL) : q ∈ TM1BinaryAdapter.support codeΓ₁ M₁ S₁ :=
  (mem_supportL q).1 hq
def mkS (q : TM1to0.Λ' PB) (hq : q ∈ supportL) : StateE := ⟨q, t3 q hq⟩
def test2 : List StateE := supportL.attach.map fun x => mkS x.1 x.2
end Explicit
end Undecidability
