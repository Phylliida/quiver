import Mathlib

/-!
# Computable supports for Mathlib's compiler chain (milestone E4)

Milestone E4 of `docs/executable/BLUEPRINT-E.md`, §2. For an arbitrary `ToPartrec.Code` `c`:

* the machines of the chain `PartrecToTM2.tr` (TM2) → `TM2to1.tr` (TM1) → `TM1to0.tr` (TM0),
  as computable data `M₂ c`, `M₁ c`, `M₀ c`; the TM2 label type is the synonym `UΛ c` whose
  `default` is the start label `trNormal c halt`;
* Mathlib's (classical, `Finset`) supports `S₂ c = codeSupp c halt`, `S₁ c = TM2to1.trSupp …`,
  `S₀ c = TM1to0.trStmts …`, only used in proofs;
* computable **list** supports `S₂L c`, `S₁L c`, `stmtsL c`, `S₀L c` with membership equivalences
  `mem_S₂L`, `mem_S₁L`, `mem_stmtsL`, `mem_S₀L`, and the supports transfer
  `M₀_supportsL : TM0.Supports (M₀ c) {q | q ∈ S₀L c}`. The start state is the head of `S₀L c`;
* computable `DecidableEq` instances for the TM2 statements, stack actions, TM2→TM1 labels and
  TM1 statements involved (hence for the TM0 states `Λ₀ c`), and a computable `Fintype K'`.

## Deduplication

Only the TM2 labels are deduplicated (`S₂L c = (codeSuppL c halt).dedup`, comparisons of `Λ'`
only); the later lists are not. Without this single dedup the lists are about 5 times longer
(for `Exec.univCodeE`: 16,817 TM2 labels before, 4,352 after; `List.dedup` takes about 45 s in
`#eval`). No `TM1.Stmt` comparison (functions on `6250` points) is ever made when building the
lists or computing their lengths.

Measured for `Exec.univCodeE` (`#eval`, about 45 s): 4,352 TM2 labels, 16,586 TM1 labels,
83,200 TM1 statements, `(S₀L univCodeE).length = 416006` TM0 states.
-/

open Turing PartrecToTM2 ToPartrec

namespace Exec

/-! ## Finite enumerations -/

/-- A computable `Fintype K'` (named so as not to clash with the `deriving` instance of
`WordProblem/Universal.lean`). -/
instance fintypeK' : Fintype K' :=
  ⟨⟨[K'.main, K'.rev, K'.aux, K'.stack], by decide⟩, fun x => by cases x <;> decide⟩

/-- All values of `Option Γ'`. -/
def optΓL : List (Option Γ') := [none, some .consₗ, some .cons, some .bit0, some .bit1]

theorem mem_optΓL (s : Option Γ') : s ∈ optΓL := by
  rcases s with _ | (_ | _ | _ | _) <;> simp [optΓL]

theorem exists_optΓ' {p : Option Γ' → Prop} :
    (∃ s, p s) ↔ p none ∨ p (some .consₗ) ∨ p (some .cons) ∨ p (some .bit0) ∨ p (some .bit1) := by
  constructor
  · rintro ⟨s, hs⟩
    rcases s with _ | (_ | _ | _ | _) <;> simp_all
  · rintro (h | h | h | h | h) <;> exact ⟨_, h⟩

/-! ## TM2 labels: list twins of `trStmts₁`, `codeSupp'`, `contSupp` -/

/-- List version of `PartrecToTM2.trStmts₁` (no dedup). -/
def trStmts₁L : Λ' → List Λ'
  | Q@(Λ'.move _ _ _ q) => Q :: trStmts₁L q
  | Q@(Λ'.push _ _ q) => Q :: trStmts₁L q
  | Q@(Λ'.read q) => Q :: (trStmts₁L (q none) ++ trStmts₁L (q (some .consₗ)) ++
      trStmts₁L (q (some .cons)) ++ trStmts₁L (q (some .bit0)) ++ trStmts₁L (q (some .bit1)))
  | Q@(Λ'.clear _ _ q) => Q :: trStmts₁L q
  | Q@(Λ'.copy q) => Q :: trStmts₁L q
  | Q@(Λ'.succ q) => Q :: unrev q :: trStmts₁L q
  | Q@(Λ'.pred q₁ q₂) => Q :: (trStmts₁L q₁ ++ unrev q₂ :: trStmts₁L q₂)
  | Q@(Λ'.ret _) => [Q]

theorem mem_trStmts₁L (q x : Λ') : x ∈ trStmts₁L q ↔ x ∈ trStmts₁ q := by
  induction q with
  | move _ _ _ q ih => simp [trStmts₁L, trStmts₁, ih]
  | clear _ _ q ih => simp [trStmts₁L, trStmts₁, ih]
  | copy q ih => simp [trStmts₁L, trStmts₁, ih]
  | push _ _ q ih => simp [trStmts₁L, trStmts₁, ih]
  | read f ih =>
    simp only [trStmts₁L, trStmts₁, List.mem_cons, List.mem_append, Finset.mem_insert,
      Finset.mem_biUnion, Finset.mem_univ, true_and, ih, exists_optΓ', or_assoc]
  | succ q ih => simp [trStmts₁L, trStmts₁, ih]
  | pred q₁ q₂ ih₁ ih₂ => simp [trStmts₁L, trStmts₁, ih₁, ih₂]; tauto
  | ret k => simp [trStmts₁L, trStmts₁]

/-- List version of `PartrecToTM2.codeSupp'` (no dedup). -/
def codeSupp'L : Code → Cont' → List Λ'
  | c@Code.zero', k => trStmts₁L (trNormal c k)
  | c@Code.succ, k => trStmts₁L (trNormal c k)
  | c@Code.tail, k => trStmts₁L (trNormal c k)
  | c@(Code.cons f fs), k =>
    trStmts₁L (trNormal c k) ++
      (codeSupp'L f (Cont'.cons₁ fs k) ++
        (trStmts₁L
            (move₂ (fun _ => false) K'.main K'.aux <|
              move₂ (fun s => s = Γ'.consₗ) K'.stack K'.main <|
                move₂ (fun _ => false) K'.aux K'.stack <| trNormal fs (Cont'.cons₂ k)) ++
          (codeSupp'L fs (Cont'.cons₂ k) ++ trStmts₁L (head K'.stack <| Λ'.ret k))))
  | c@(Code.comp f g), k =>
    trStmts₁L (trNormal c k) ++
      (codeSupp'L g (Cont'.comp f k) ++ (trStmts₁L (trNormal f k) ++ codeSupp'L f k))
  | c@(Code.case f g), k => trStmts₁L (trNormal c k) ++ (codeSupp'L f k ++ codeSupp'L g k)
  | c@(Code.fix f), k =>
    trStmts₁L (trNormal c k) ++
      (codeSupp'L f (Cont'.fix f k) ++
        (trStmts₁L (Λ'.clear natEnd K'.main <| trNormal f (Cont'.fix f k)) ++ [Λ'.ret k]))

theorem mem_codeSupp'L (c : Code) (k : Cont') (x : Λ') :
    x ∈ codeSupp'L c k ↔ x ∈ codeSupp' c k := by
  induction c generalizing k with
  | zero' => simp [codeSupp'L, codeSupp', mem_trStmts₁L]
  | succ => simp [codeSupp'L, codeSupp', mem_trStmts₁L]
  | tail => simp [codeSupp'L, codeSupp', mem_trStmts₁L]
  | cons f fs ihf ihfs => simp [codeSupp'L, codeSupp', mem_trStmts₁L, ihf, ihfs]
  | comp f g ihf ihg => simp [codeSupp'L, codeSupp', mem_trStmts₁L, ihf, ihg]
  | case f g ihf ihg => simp [codeSupp'L, codeSupp', mem_trStmts₁L, ihf, ihg]
  | fix f ihf => simp [codeSupp'L, codeSupp', mem_trStmts₁L, ihf]; tauto

/-- List version of `PartrecToTM2.contSupp` (no dedup). -/
def contSuppL : Cont' → List Λ'
  | Cont'.cons₁ fs k =>
    trStmts₁L
        (move₂ (fun _ => false) K'.main K'.aux <|
          move₂ (fun s => s = Γ'.consₗ) K'.stack K'.main <|
            move₂ (fun _ => false) K'.aux K'.stack <| trNormal fs (Cont'.cons₂ k)) ++
      (codeSupp'L fs (Cont'.cons₂ k) ++ (trStmts₁L (head K'.stack <| Λ'.ret k) ++ contSuppL k))
  | Cont'.cons₂ k => trStmts₁L (head K'.stack <| Λ'.ret k) ++ contSuppL k
  | Cont'.comp f k => codeSupp'L f k ++ contSuppL k
  | Cont'.fix f k => codeSupp'L (Code.fix f) k ++ contSuppL k
  | Cont'.halt => []

theorem mem_contSuppL (k : Cont') (x : Λ') : x ∈ contSuppL k ↔ x ∈ contSupp k := by
  induction k with
  | halt => simp [contSuppL, contSupp]
  | cons₁ fs k ih => simp [contSuppL, contSupp, mem_trStmts₁L, mem_codeSupp'L, ih]
  | cons₂ k ih => simp [contSuppL, contSupp, mem_trStmts₁L, ih]
  | comp f k ih => simp [contSuppL, contSupp, mem_codeSupp'L, ih]
  | fix f k ih => simp [contSuppL, contSupp, mem_codeSupp'L, ih]

/-- List version of `PartrecToTM2.codeSupp` (no dedup). -/
def codeSuppL (c : Code) (k : Cont') : List Λ' := codeSupp'L c k ++ contSuppL k

theorem mem_codeSuppL (c : Code) (k : Cont') (x : Λ') : x ∈ codeSuppL c k ↔ x ∈ codeSupp c k := by
  simp [codeSuppL, codeSupp, mem_codeSupp'L, mem_contSuppL]

/-! ## The machines, generic in the code -/

/-- TM2 labels; `default` is the start label `trNormal c halt`. -/
def UΛ (_c : Code) : Type := PartrecToTM2.Λ'

instance (c : Code) : Inhabited (UΛ c) := ⟨trNormal c Cont'.halt⟩

instance (c : Code) : DecidableEq (UΛ c) := PartrecToTM2.Λ'.instDecidableEq

/-- The TM2 stack alphabets. -/
abbrev Γ₂ : K' → Type := fun _ => Γ'

/-- The TM2 machine (`PartrecToTM2.tr`). -/
def M₂ (c : Code) : UΛ c → TM2.Stmt Γ₂ (UΛ c) (Option Γ') := PartrecToTM2.tr

/-- The TM1 alphabet. -/
abbrev Γ₁ := TM2to1.Γ' K' Γ₂

/-- The TM1 labels. -/
abbrev Λ₁ (c : Code) := TM2to1.Λ' K' Γ₂ (UΛ c) (Option Γ')

/-- The TM1 machine. -/
def M₁ (c : Code) : Λ₁ c → TM1.Stmt Γ₁ (Λ₁ c) (Option Γ') := TM2to1.tr (M₂ c)

/-- The TM0 states. -/
abbrev Λ₀ (c : Code) := TM1to0.Λ' (M₁ c)

/-- The TM0 machine. -/
def M₀ (c : Code) : TM0.Machine Γ₁ (Λ₀ c) := TM1to0.tr (M₁ c)

/-! ## Mathlib's supports (classical; for proofs only) -/

/-- The TM2 support. -/
def S₂ (c : Code) : Finset (UΛ c) := codeSupp c Cont'.halt

/-- The TM1 support. -/
noncomputable def S₁ (c : Code) : Finset (Λ₁ c) := TM2to1.trSupp (M₂ c) (S₂ c)

/-- The TM0 support. -/
noncomputable def S₀ (c : Code) : Finset (Λ₀ c) := TM1to0.trStmts (M₁ c) (S₁ c)

theorem M₂_supports (c : Code) : TM2.Supports (M₂ c) (S₂ c) := PartrecToTM2.tr_supports c _

theorem M₁_supports (c : Code) : TM1.Supports (M₁ c) (S₁ c) :=
  TM2to1.tr_supports (M₂ c) (M₂_supports c)

theorem M₀_supports (c : Code) : TM0.Supports (M₀ c) ↑(S₀ c) :=
  TM1to0.tr_supports (M₁ c) (M₁_supports c)

/-! ## List supports -/

/-- The TM2 labels (deduplicated). -/
def S₂L (c : Code) : List (UΛ c) := (codeSuppL c Cont'.halt).dedup

theorem mem_S₂L (c : Code) (x : UΛ c) : x ∈ S₂L c ↔ x ∈ S₂ c := by
  exact List.mem_dedup.trans (mem_codeSuppL c _ x)

/-- List version of `TM2to1.trStmts₁` (no dedup). -/
def trStmts₁L₂ {Λ : Type*} : TM2.Stmt Γ₂ Λ (Option Γ') → List (TM2to1.Λ' K' Γ₂ Λ (Option Γ'))
  | .push k f q => .go k (.push f) q :: .ret q :: trStmts₁L₂ q
  | .peek k f q => .go k (.peek f) q :: .ret q :: trStmts₁L₂ q
  | .pop k f q => .go k (.pop f) q :: .ret q :: trStmts₁L₂ q
  | .load _ q => trStmts₁L₂ q
  | .branch _ q₁ q₂ => trStmts₁L₂ q₁ ++ trStmts₁L₂ q₂
  | .goto _ => []
  | .halt => []

theorem mem_trStmts₁L₂ {Λ : Type*} (q : TM2.Stmt Γ₂ Λ (Option Γ'))
    (x : TM2to1.Λ' K' Γ₂ Λ (Option Γ')) : x ∈ trStmts₁L₂ q ↔ x ∈ TM2to1.trStmts₁ q := by
  induction q with
  | push k f q ih => simp [trStmts₁L₂, TM2to1.trStmts₁, ih]
  | peek k f q ih => simp [trStmts₁L₂, TM2to1.trStmts₁, ih]
  | pop k f q ih => simp [trStmts₁L₂, TM2to1.trStmts₁, ih]
  | load a q ih => simp [trStmts₁L₂, TM2to1.trStmts₁, ih]
  | branch p q₁ q₂ ih₁ ih₂ => simp [trStmts₁L₂, TM2to1.trStmts₁, ih₁, ih₂]
  | goto l => simp [trStmts₁L₂, TM2to1.trStmts₁]
  | halt => simp [trStmts₁L₂, TM2to1.trStmts₁]

/-- The TM1 labels (list version of `TM2to1.trSupp`). -/
def S₁L (c : Code) : List (Λ₁ c) :=
  (S₂L c).flatMap fun l => TM2to1.Λ'.normal l :: trStmts₁L₂ (M₂ c l)

theorem mem_S₁L (c : Code) (x : Λ₁ c) : x ∈ S₁L c ↔ x ∈ S₁ c := by
  simp [S₁L, S₁, TM2to1.trSupp, mem_S₂L, mem_trStmts₁L₂]

/-- List version of `TM1.stmts₁` (no dedup). -/
def stmts₁L {Γ Λ σ : Type*} : TM1.Stmt Γ Λ σ → List (TM1.Stmt Γ Λ σ)
  | Q@(.move _ q) => Q :: stmts₁L q
  | Q@(.write _ q) => Q :: stmts₁L q
  | Q@(.load _ q) => Q :: stmts₁L q
  | Q@(.branch _ q₁ q₂) => Q :: (stmts₁L q₁ ++ stmts₁L q₂)
  | Q@(.goto _) => [Q]
  | Q@.halt => [Q]

theorem mem_stmts₁L {Γ Λ σ : Type*} (q x : TM1.Stmt Γ Λ σ) : x ∈ stmts₁L q ↔ x ∈ TM1.stmts₁ q := by
  induction q with
  | move d q ih => simp [stmts₁L, TM1.stmts₁, ih]
  | write f q ih => simp [stmts₁L, TM1.stmts₁, ih]
  | load f q ih => simp [stmts₁L, TM1.stmts₁, ih]
  | branch p q₁ q₂ ih₁ ih₂ => simp [stmts₁L, TM1.stmts₁, ih₁, ih₂]
  | goto l => simp [stmts₁L, TM1.stmts₁]
  | halt => simp [stmts₁L, TM1.stmts₁]

/-- The TM1 statements, plus `none` (list version of `TM1.stmts`). -/
def stmtsL (c : Code) : List (Option (TM1.Stmt Γ₁ (Λ₁ c) (Option Γ'))) :=
  none :: (S₁L c).flatMap fun l => (stmts₁L (M₁ c l)).map some

theorem mem_stmtsL (c : Code) (q : Option (TM1.Stmt Γ₁ (Λ₁ c) (Option Γ'))) :
    q ∈ stmtsL c ↔ q ∈ TM1.stmts (M₁ c) (S₁ c) := by
  rcases q with _ | q
  · simp [stmtsL, TM1.stmts]
  · simp [stmtsL, TM1.stmts, mem_S₁L, mem_stmts₁L]

/-- The TM0 states (list version of `TM1to0.trStmts`), with the start state first. -/
def S₀L (c : Code) : List (Λ₀ c) :=
  default :: (stmtsL c).flatMap fun q => optΓL.map fun v => (q, v)

theorem default_mem_S₀ (c : Code) : (default : Λ₀ c) ∈ S₀ c := (M₀_supports c).1

theorem mem_S₀L (c : Code) (q : Λ₀ c) : q ∈ S₀L c ↔ q ∈ S₀ c := by
  constructor
  · intro h
    rcases List.mem_cons.1 h with rfl | h
    · exact default_mem_S₀ c
    · obtain ⟨o, ho, hq⟩ := List.mem_flatMap.1 h
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hq
      exact Finset.mem_product.2 ⟨(mem_stmtsL c o).1 ho, Finset.mem_univ _⟩
  · intro h
    obtain ⟨o, v⟩ := q
    obtain ⟨ho, -⟩ := Finset.mem_product.1 h
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨o, (mem_stmtsL c o).2 ho, List.mem_map.2 ⟨v, mem_optΓL v, rfl⟩⟩)

theorem S₀L_head (c : Code) : (S₀L c).head? = some default := rfl

/-- **Supports transfer**: the list support supports the TM0 machine. -/
theorem M₀_supportsL (c : Code) : TM0.Supports (M₀ c) {q | q ∈ S₀L c} := by
  have : {q | q ∈ S₀L c} = (↑(S₀ c) : Set (Λ₀ c)) := by
    ext q; simp [mem_S₀L]
  rw [this]
  exact M₀_supports c

/-! ## Computable decidable equality -/

section DecEq

compile_inductive% Turing.TM2.Stmt
compile_inductive% Turing.TM1.Stmt

/-- Decidable equality of the TM1 alphabet (`TM2to1.Γ'` is a `def`). -/
instance decEqΓ₁ : DecidableEq Γ₁ := inferInstanceAs (DecidableEq (Bool × (K' → Option Γ')))

variable {Λ : Type*} [DecidableEq Λ]

/-- Decidable equality of the TM2 statements (function fields on `Option Γ'`, 5 points). -/
instance decEqTM2Stmt : DecidableEq (TM2.Stmt Γ₂ Λ (Option Γ')) := fun a b => by
  induction a generalizing b <;> cases b
  case push.push k f q ih k' f' q' =>
    exact if h : k = k' then by
      subst h; exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    else .isFalse (by intro e; cases e; exact h rfl)
  case peek.peek k f q ih k' f' q' =>
    exact if h : k = k' then by
      subst h; exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    else .isFalse (by intro e; cases e; exact h rfl)
  case pop.pop k f q ih k' f' q' =>
    exact if h : k = k' then by
      subst h; exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    else .isFalse (by intro e; cases e; exact h rfl)
  case load.load f q ih f' q' =>
    exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch p q₁ q₂ ih₁ ih₂ p' q₁' q₂' =>
    exact decidable_of_iff' (p = p' ∧ q₁ = q₁' ∧ q₂ = q₂') (by simp)
  case goto.goto l l' => exact decidable_of_iff' (l = l') (by simp)
  case halt.halt => exact .isTrue rfl
  all_goals exact .isFalse (by intro e; cases e)

/-- Decidable equality of the TM2→TM1 stack actions. -/
instance decEqStAct (k : K') : DecidableEq (TM2to1.StAct K' Γ₂ (Option Γ') k) := fun a b => by
  cases a <;> cases b
  case push.push f f' => exact decidable_of_iff' (f = f') (by simp)
  case peek.peek f f' => exact decidable_of_iff' (f = f') (by simp)
  case pop.pop f f' => exact decidable_of_iff' (f = f') (by simp)
  all_goals exact .isFalse (by intro e; cases e)

/-- Decidable equality of the TM2→TM1 labels. -/
instance decEqΛ₁ : DecidableEq (TM2to1.Λ' K' Γ₂ Λ (Option Γ')) := fun a b => by
  cases a <;> cases b
  case normal.normal l l' => exact decidable_of_iff' (l = l') (by simp)
  case go.go k s q k' s' q' =>
    exact if h : k = k' then by
      subst h; exact decidable_of_iff' (s = s' ∧ q = q') (by simp)
    else .isFalse (by intro e; cases e; exact h rfl)
  case ret.ret q q' => exact decidable_of_iff' (q = q') (by simp)
  all_goals exact .isFalse (by intro e; cases e)

/-- Decidable equality of the TM1 statements (function fields on `Γ₁ × Option Γ'`, 6250
points: correct but slow; only needed for numbering states, never for sizes). -/
instance decEqTM1Stmt : DecidableEq (TM1.Stmt Γ₁ Λ (Option Γ')) := fun a b => by
  induction a generalizing b <;> cases b
  case move.move d q ih d' q' => exact decidable_of_iff' (d = d' ∧ q = q') (by simp)
  case write.write f q ih f' q' => exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case load.load f q ih f' q' => exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch p q₁ q₂ ih₁ ih₂ p' q₁' q₂' =>
    exact decidable_of_iff' (p = p' ∧ q₁ = q₁' ∧ q₂ = q₂') (by simp)
  case goto.goto l l' => exact decidable_of_iff' (l = l') (by simp)
  case halt.halt => exact .isTrue rfl
  all_goals exact .isFalse (by intro e; cases e)

end DecEq

/-- Decidable equality of the TM0 states (computable). -/
instance (c : Code) : DecidableEq (Λ₀ c) := inferInstanceAs
  (DecidableEq (Option (TM1.Stmt Γ₁ (Λ₁ c) (Option Γ')) × Option Γ'))

end Exec
