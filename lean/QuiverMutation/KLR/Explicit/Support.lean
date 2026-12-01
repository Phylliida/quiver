import QuiverMutation.KLR.Explicit.Code

/-!
# Explicit seed, part 2: explicit supports and alphabet (KLR port, milestone B2)

New file (not backported). For the source program `M₁ = oneTapeProgram` (Mathlib's `TM2to1.tr PartrecToTM2.tr`)
with the support of the explicit universal code, and the explicit binary code `codeΓ₁`:

* computable list versions of `TM1to1.writes`, `TM1to1.trSupp`, `TM1.stmts`, `TM1to0.trStmts` for the binary
  program (`supportLG`, `mem_supportLG`);
* computable decidable equality for TM1 statements, binary labels, phases and Post symbols;
* the explicit list `stateLG` of the finite binary state type, the explicit alphabet list `symLG` (both nodup
  and complete), and the explicit equivalence `alphaEquivG : Fin (symLG …).length ≃ Alphabet`.

Everything is generic in the alphabet, labels, variables, code, program and support (only lists of letters,
variables and source labels are supplied): instantiating at the concrete universal program too early makes
the elaborator unfold huge terms.
-/

namespace Undecidability
namespace Explicit

open Turing PartrecToTM2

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

/-! ### Decidable equality -/

section DecEq

variable {Γ Λ σ : Type*} [DecidableEq Γ] [Fintype Γ] [DecidableEq σ] [Fintype σ] [DecidableEq Λ]

/-- Decidable equality of TM1 statements over finite letters and variables. -/
instance decEqStmtG : DecidableEq (TM1.Stmt Γ Λ σ) := fun a b => by
  induction a generalizing b <;> cases b
  case move.move d q ih d' q' => exact decidable_of_iff' (d = d' ∧ q = q') (by simp)
  case write.write f q ih f' q' => exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case load.load f q ih f' q' => exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch p q₁ q₂ ih₁ ih₂ p' q₁' q₂' =>
    exact decidable_of_iff' (p = p' ∧ q₁ = q₁' ∧ q₂ = q₂') (by simp)
  case goto.goto l l' => exact decidable_of_iff' (l = l') (by simp)
  case halt.halt => exact .isTrue rfl
  all_goals exact .isFalse (by intro e; cases e)

/-- Decidable equality of the binary labels. -/
instance decEqLBG : DecidableEq (TM1to1.Λ' Γ Λ σ) := fun a b => by
  cases a <;> cases b
  case normal.normal l l' => exact decidable_of_iff' (l = l') (by simp)
  case write.write a q a' q' => exact decidable_of_iff' (a = a' ∧ q = q') (by simp)
  all_goals exact .isFalse (by intro e; cases e)

instance decEqStateBG [Inhabited Γ] {B : TM1BinaryAdapter.Code Γ} {M : Λ → TM1.Stmt Γ Λ σ} :
    DecidableEq (TM1to0.Λ' (TM1BinaryAdapter.program B M)) :=
  inferInstanceAs (DecidableEq (Option (TM1.Stmt Bool (TM1to1.Λ' Γ Λ σ) σ) × σ))

end DecEq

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

/-! ### The finite state type and the alphabet -/

section States

variable {Γ Λ σ : Type*} [Inhabited Γ] [DecidableEq Γ] [Fintype Γ] [DecidableEq σ] [Fintype σ]
  [DecidableEq Λ] (B : TM1BinaryAdapter.Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)

/-- The finite binary state type (definitionally `SupportedTM1Thue.State B M S`). -/
abbrev StateG := {q : TM1to0.Λ' (TM1BinaryAdapter.program B M) // q ∈ TM1BinaryAdapter.support B M S}

/-- The Thue alphabet (definitionally `SupportedTM1Thue.Alphabet B M S`). -/
abbrev AlphaG := PostMachine.Symbol (TM0PostAdapter.Phase (StateG B M S))

variable {S} {ΓL : List Γ} (hΓ : ∀ a, a ∈ ΓL) {σL : List σ} (hσ : ∀ v, v ∈ σL) {SL : List Λ}
  (hS : ∀ l, l ∈ SL ↔ l ∈ S)

include hΓ hσ hS in
/-- The explicit list of the finite states (nodup). -/
def stateLG : List (StateG B M S) :=
  (supportLG B M ΓL σL SL).dedup.pmap Subtype.mk fun q hq =>
    (mem_supportLG B M hΓ hσ hS q).1 (List.mem_dedup.1 hq)

theorem stateLG_nodup : (stateLG B M hΓ hσ hS).Nodup :=
  (List.nodup_dedup _).pmap fun a _ b _ h => by simpa using congrArg Subtype.val h

theorem mem_stateLG (s : StateG B M S) : s ∈ stateLG B M hΓ hσ hS := by
  obtain ⟨q, hq⟩ := s
  exact List.mem_pmap.2 ⟨q, List.mem_dedup.2 ((mem_supportLG B M hΓ hσ hS q).2 hq), rfl⟩

/-- The explicit list of the Thue alphabet (nodup). -/
def symLG : List (AlphaG B M S) :=
  ([PostMachine.Symbol.leftMarker, PostMachine.Symbol.rightMarker, PostMachine.Symbol.tape false,
    PostMachine.Symbol.tape true] ++
    ((stateLG B M hΓ hσ hS).map fun s => PostMachine.Symbol.state (TM0PostAdapter.Phase.normal s)) ++
    ((stateLG B M hΓ hσ hS).map fun s => PostMachine.Symbol.state (TM0PostAdapter.Phase.returnLeft s))).dedup

theorem symLG_nodup : (symLG B M hΓ hσ hS).Nodup := List.nodup_dedup _

theorem mem_symLG (x : AlphaG B M S) : x ∈ symLG B M hΓ hσ hS := by
  refine List.mem_dedup.2 ?_
  rcases x with _ | _ | b | (s | s)
  · simp
  · simp
  · cases b <;> simp
  · simp [mem_stateLG B M hΓ hσ hS s]
  · simp [mem_stateLG B M hΓ hσ hS s]

/-- **The explicit alphabet equivalence.** -/
def alphaEquivG : Fin (symLG B M hΓ hσ hS).length ≃ AlphaG B M S :=
  List.Nodup.getEquivOfForallMemList _ (symLG_nodup B M hΓ hσ hS) (mem_symLG B M hΓ hσ hS)

end States

/-! ### The concrete data (source program of an arbitrary code `c`) -/

/-- All letters of `Γ₁`. -/
def G₁L : List FixedMachine.TapeSymbol := (List.range 1250).map Exec.decΓ

theorem mem_G₁L (x : FixedMachine.TapeSymbol) : x ∈ G₁L :=
  List.mem_map.2 ⟨Exec.encΓ x, List.mem_range.2 (Exec.encΓ_lt x), Exec.decΓ_encΓ x⟩

theorem mem_S₁L (c : ToPartrec.Code) (x : FixedMachine.OneTapeState) :
    x ∈ Exec.S₁L c ↔ x ∈ FixedMachine.oneTapeSupport c := Exec.mem_S₁L c x

end Explicit
end Undecidability
