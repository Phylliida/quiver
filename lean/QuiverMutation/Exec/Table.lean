import QuiverMutation.Exec.Supports
import QuiverMutation.Exec.UnivCode
import QuiverMutation.WordProblem.Defs

/-!
# A computable universal table (milestone E5)

Milestone E5 of `docs/executable/BLUEPRINT-E.md`, §2. For every `ToPartrec.Code` `c`, the TM0
machine `Exec.M₀ c` of E4 (Mathlib's chain `PartrecToTM2` → `TM2to1` → `TM1to0`) is transported
to symbols `ℕ` and states `ℕ` by explicit numberings, giving a computable
`tableOf c : WordProblem.UnivTable` with

* `tableOf_spec : (c.eval [m]).Dom ↔ (tableOf c).Halts ((tableOf c).input m)`;
* `univTableE_spec`: for `univTableE := tableOf univCodeE`, exactly the statement of
  `WordProblem.univTable_spec`.

## Numberings

* Symbols `Γ₁ = Bool × (K' → Option Γ')`: `encΓ (b, f) = b + 2·(o f₀ + 5 o f₁ + 25 o f₂ + 125 o f₃)`
  (stacks in the order main, rev, aux, stack; `o none = 0`, `o (some consₗ) = 1`, …,
  `o (some bit1) = 4`); the blank goes to `0`, `nS = 1250`, and the input symbols are
  `d₀ = 5`, `dBit0 = 6`, `dBit1 = 8`.
* States: `encS c q` is the index of `q` in `S₀L c` (the start state has index `0`; states
  outside the list go to `0`), `decS c n = (S₀L c).getD n default`, `nQ = (S₀L c).length`.

`encS` uses the (computable, very slow) decidable equality of TM1 statements; it is only part of
the transition function `δ`. The size fields `nQ`, `nS`, `d₀`, `dBit0`, `dBit1` never evaluate it:
`(tableOf c).nQ` reduces to `(S₀L c).length` (for `univCodeE`: 416,006, about 45 s by `#eval`).
-/

open Turing PartrecToTM2 ToPartrec

namespace Exec

/-! ## Symbols -/

/-- Digits of `Option Γ'`. -/
def oΓ : Option Γ' → ℕ
  | none => 0
  | some .consₗ => 1
  | some .cons => 2
  | some .bit0 => 3
  | some .bit1 => 4

/-- Inverse of `oΓ`. -/
def oΓinv : ℕ → Option Γ'
  | 1 => some .consₗ
  | 2 => some .cons
  | 3 => some .bit0
  | 4 => some .bit1
  | _ => none

theorem oΓinv_oΓ (x : Option Γ') : oΓinv (oΓ x) = x := by
  rcases x with _ | (_ | _ | _ | _) <;> rfl

theorem oΓ_lt (x : Option Γ') : oΓ x < 5 := by
  rcases x with _ | (_ | _ | _ | _) <;> decide

/-- Encoding of the TM1 alphabet (blank ↦ 0). -/
def encΓ (x : Γ₁) : ℕ :=
  x.1.toNat + 2 * (oΓ (x.2 .main) + 5 * oΓ (x.2 .rev) + 25 * oΓ (x.2 .aux) + 125 * oΓ (x.2 .stack))

/-- The digit of stack `k` in `q = n / 2`. -/
def digitK (q : ℕ) : K' → ℕ
  | .main => q % 5
  | .rev => q / 5 % 5
  | .aux => q / 25 % 5
  | .stack => q / 125 % 5

/-- Decoding of the TM1 alphabet. -/
def decΓ (n : ℕ) : Γ₁ := (n % 2 == 1, fun k => oΓinv (digitK (n / 2) k))

theorem decΓ_encΓ (x : Γ₁) : decΓ (encΓ x) = x := by
  obtain ⟨b, f⟩ := x
  have h0 := oΓ_lt (f .main)
  have h1 := oΓ_lt (f .rev)
  have h2 := oΓ_lt (f .aux)
  have h3 := oΓ_lt (f .stack)
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  refine Prod.ext ?_ (funext fun k => ?_)
  · cases b <;> simp [decΓ, encΓ]
  · simp only [decΓ, encΓ]
    have hq : (b.toNat + 2 * (oΓ (f .main) + 5 * oΓ (f .rev) + 25 * oΓ (f .aux) +
        125 * oΓ (f .stack))) / 2 =
        oΓ (f .main) + 5 * oΓ (f .rev) + 25 * oΓ (f .aux) + 125 * oΓ (f .stack) := by omega
    rw [hq]
    cases k
    · rw [show digitK _ .main = oΓ (f .main) by simp only [digitK]; omega, oΓinv_oΓ]
    · rw [show digitK _ .rev = oΓ (f .rev) by simp only [digitK]; omega, oΓinv_oΓ]
    · rw [show digitK _ .aux = oΓ (f .aux) by simp only [digitK]; omega, oΓinv_oΓ]
    · rw [show digitK _ .stack = oΓ (f .stack) by simp only [digitK]; omega, oΓinv_oΓ]

theorem encΓ_lt (x : Γ₁) : encΓ x < 1250 := by
  obtain ⟨b, f⟩ := x
  have h0 := oΓ_lt (f .main)
  have h1 := oΓ_lt (f .rev)
  have h2 := oΓ_lt (f .aux)
  have h3 := oΓ_lt (f .stack)
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  simp only [encΓ]
  omega

theorem encΓ_default : encΓ default = 0 := rfl

theorem decΓ_zero : decΓ 0 = default := Prod.ext rfl (funext fun k => by cases k <;> rfl)

/-- `encΓ` as a pointed map. -/
def f₁ : PointedMap Γ₁ ℕ := ⟨encΓ, encΓ_default⟩

/-- `decΓ` as a pointed map. -/
def f₂ : PointedMap ℕ Γ₁ := ⟨decΓ, decΓ_zero⟩

/-- The `Γ₁` symbol `(b, main ↦ some a)` used on the input tape. -/
def inSym (b : Bool) (a : Γ') : Γ₁ := (b, Function.update (fun _ => none) K'.main (some a))

theorem encΓ_inSym_cons : encΓ (inSym true Γ'.cons) = 5 := rfl
theorem encΓ_inSym_bit0 : encΓ (inSym false Γ'.bit0) = 6 := rfl
theorem encΓ_inSym_bit1 : encΓ (inSym false Γ'.bit1) = 8 := rfl

/-! ## States -/

/-- Encoding of states: index in `S₀L c` (start ↦ 0; states outside the list ↦ 0). -/
def encS (c : Code) (q : Λ₀ c) : ℕ :=
  if (S₀L c).idxOf q < (S₀L c).length then (S₀L c).idxOf q else 0

/-- Decoding of states. -/
def decS (c : Code) (n : ℕ) : Λ₀ c := (S₀L c).getD n default

theorem S₀L_length_pos (c : Code) : 0 < (S₀L c).length := by
  simp [S₀L]

theorem encS_default (c : Code) : encS c default = 0 := by
  have : (S₀L c).idxOf default = 0 := by
    rw [S₀L]; exact List.idxOf_cons_self
  simp [encS, this]

theorem encS_lt (c : Code) (q : Λ₀ c) : encS c q < (S₀L c).length := by
  unfold encS
  split_ifs with h
  · exact h
  · exact S₀L_length_pos c

theorem decS_encS (c : Code) {q : Λ₀ c} (hq : q ∈ S₀L c) : decS c (encS c q) = q := by
  have h : (S₀L c).idxOf q < (S₀L c).length := List.idxOf_lt_length_iff.2 hq
  rw [encS, if_pos h, decS, List.getD_eq_getElem _ _ h, List.getElem_idxOf h]

/-- `encS` as a pointed map. -/
def g₁ (c : Code) : PointedMap (Λ₀ c) ℕ := ⟨encS c, encS_default c⟩

/-! ## The TM0 machine over `ℕ` -/

/-- The TM0 machine over symbols `ℕ` and states `ℕ`. -/
def δℕ (c : Code) : TM0.Machine ℕ ℕ := TM0.Machine.map (M₀ c) f₁ f₂ (g₁ c) (decS c)

theorem δℕ_bound (c : Code) (q s q' : ℕ) (st : TM0.Stmt ℕ) (h : δℕ c q s = some (q', st)) :
    q' < (S₀L c).length ∧ ∀ s', st = TM0.Stmt.write s' → s' < 1250 := by
  simp only [δℕ, TM0.Machine.map, Option.map_eq_some_iff] at h
  obtain ⟨⟨q₀, st₀⟩, -, he⟩ := h
  simp only [Prod.map, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨encS_lt c q₀, fun s' hs' => ?_⟩
  cases st₀ with
  | move d => simp [TM0.Stmt.map] at hs'
  | write a =>
    simp only [TM0.Stmt.map, TM0.Stmt.write.injEq] at hs'
    rw [← hs']
    exact encΓ_lt a

/-! ## The table -/

/-- **The universal table of a `ToPartrec` program** (computable). -/
def tableOf (c : Code) : WordProblem.UnivTable where
  nQ := (S₀L c).length
  nS := 1250
  δ := δℕ c
  d₀ := 5
  dBit0 := 6
  dBit1 := 8
  nQ_pos := S₀L_length_pos c
  nS_pos := by norm_num
  δ_bound := δℕ_bound c
  d₀_lt := by norm_num
  dBit0_lt := by norm_num
  dBit1_lt := by norm_num

/-! ## The chain, generic in `c` (port of `WordProblem/Universal.lean`) -/

theorem init_eq (c : Code) (m : ℕ) :
    (TM2.init K'.main (trList [m]) : TM2.Cfg Γ₂ (UΛ c) (Option Γ')) =
      PartrecToTM2.init c [m] := by
  simp only [TM2.init, PartrecToTM2.init]
  congr 1
  funext k; cases k <;> rfl

theorem tm2_dom (c : Code) (m : ℕ) :
    (TM2.eval (M₂ c) K'.main (trList [m])).Dom ↔ (c.eval [m]).Dom := by
  unfold TM2.eval
  rw [Part.map_Dom, init_eq]
  have := PartrecToTM2.tr_eval c [m]
  change (StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c [m])).Dom ↔ _
  rw [this]
  simp

theorem tm1_dom (c : Code) (m : ℕ) :
    (TM1.eval (M₁ c) (TM2to1.trInit K'.main (trList [m]))).Dom ↔ (c.eval [m]).Dom :=
  (TM2to1.tr_eval_dom (M₂ c) K'.main (trList [m])).trans (tm2_dom c m)

theorem tm0_dom (c : Code) (m : ℕ) :
    (TM0.eval (M₀ c) (TM2to1.trInit K'.main (trList [m]))).Dom ↔ (c.eval [m]).Dom := by
  rw [M₀, TM1to0.tr_eval]
  exact tm1_dom c m

theorem trInit_eq (m : ℕ) : TM2to1.trInit K'.main (trList [m]) =
    inSym true Γ'.cons :: (trNat m).reverse.map (inSym false) := by
  simp only [TM2to1.trInit, trList, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.headI_cons,
    List.tail_cons, List.map_reverse]
  rfl

theorem trNat_eq_bits (n : ℕ) : trNat n = n.bits.map (fun b => cond b Γ'.bit1 Γ'.bit0) := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.map_cons, ← ih]
    simp only [trNat, ← Num.ofNat'_eq, Num.ofNat'_bit]
    cases b
    · have hn : n ≠ 0 := by intro h; simp_all
      rcases h : Num.ofNat' n with _ | p
      · rw [Num.ofNat'_eq] at h
        have h0 : ((n : Num) : ℕ) = ((0 : Num) : ℕ) := congrArg _ h
        simp at h0; exact absurd h0 hn
      · rfl
    · rcases Num.ofNat' n with _ | p <;> rfl

theorem input_eq (c : Code) (m : ℕ) :
    (TM2to1.trInit K'.main (trList [m])).map f₁ = (tableOf c).input m := by
  simp only [trInit_eq, trNat_eq_bits, List.map_cons, List.map_reverse, List.map_map]
  refine List.cons_eq_cons.2 ⟨rfl, ?_⟩
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

theorem map_respects (c : Code) :
    StateTransition.Respects (TM0.step (M₀ c)) (TM0.step (δℕ c))
      (fun a b => a.q ∈ {q | q ∈ S₀L c} ∧ TM0.Cfg.map f₁ (g₁ c) a = b) :=
  TM0.Machine.map_respects (M₀ c) f₁ f₂ (g₁ c) (decS c) (M₀_supportsL c) decΓ_encΓ
    (fun _ hq => decS_encS c hq)

theorem map_dom (c : Code) (l : List Γ₁) :
    (StateTransition.eval (TM0.step (δℕ c)) (TM0.init (l.map f₁))).Dom ↔
      (StateTransition.eval (TM0.step (M₀ c)) (TM0.init l)).Dom :=
  StateTransition.tr_eval_dom (map_respects c)
    ⟨(M₀_supportsL c).1, TM0.map_init f₁ (g₁ c) l⟩

/-- **E5 main theorem**: `c` halts on `[m]` iff its table halts on the input tape of `m`. -/
theorem tableOf_spec (c : Code) (m : ℕ) :
    (c.eval [m]).Dom ↔ (tableOf c).Halts ((tableOf c).input m) := by
  rw [← tm0_dom c m]
  show _ ↔ (StateTransition.eval (TM0.step (δℕ c)) (TM0.init ((tableOf c).input m))).Dom
  rw [← input_eq c m, map_dom, TM0.eval, Part.map_Dom]

/-! ## The universal instance -/

/-- **The explicit universal table** (computable). It is an `irreducible_def` (an opaque
wrapper): otherwise definitional unfolding in later files (e.g. checking
`Word nbGens =?= Word (univMM.quads.length + 4)`) tries to evaluate the whole table.
`#eval` is unaffected. -/
irreducible_def univTableE : WordProblem.UnivTable := tableOf univCodeE

theorem univTableE_eq : univTableE = tableOf univCodeE := univTableE_def

/-- The statement of `WordProblem.univTable_spec`, for `univTableE`. -/
theorem univTableE_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ univTableE.Halts (univTableE.input (Nat.pair (Encodable.encode c) n)) := by
  rw [univTableE_eq, ← tableOf_spec, univCodeE_eval]
  simp [U, Nat.unpair_pair, Denumerable.ofNat_encode]

end Exec
