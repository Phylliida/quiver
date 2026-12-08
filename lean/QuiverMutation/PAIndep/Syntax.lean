import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Basic

/-!
# First-order Peano arithmetic: syntax, semantics and a Hilbert calculus

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 1.

The language has `0`, `S`, `+`, `·`, `=`, `<`; formulas are built from atoms with `→`, `¬`, `∀` (named
variables `x : ℕ`). The other connectives are abbreviations. `Derives p` ("PA ⊢ p") is a standard Hilbert
calculus: modus ponens, generalisation, three propositional axiom schemes (Łukasiewicz), the quantifier
schemes (distribution, vacuous quantification, instantiation by a substitutable term), equality (reflexivity
and Leibniz substitution), the six recursion axioms of Robinson's `Q` for `S`, `+`, `·`, two axioms for `<`,
and the full induction scheme.

The overall design (named variables, `<` as a primitive with two axioms, Hilbert calculus) follows the proof
skeleton of Mira-Cult/math, `turing-machines/pa-independent-beepers/lean/BeeperPA/Spec.lean`; the code here
is our own.
-/

namespace PAIndep

/-- Arithmetic terms. -/
inductive Tm where
  | var (i : ℕ)
  | zero
  | succ (t : Tm)
  | add (t u : Tm)
  | mul (t u : Tm)
  deriving DecidableEq

namespace Tm

/-- Value of a term under an assignment. -/
def val (ρ : ℕ → ℕ) : Tm → ℕ
  | var i => ρ i
  | zero => 0
  | succ t => t.val ρ + 1
  | add t u => t.val ρ + u.val ρ
  | mul t u => t.val ρ * u.val ρ

/-- The variables of a term. -/
def vars : Tm → List ℕ
  | var i => [i]
  | zero => []
  | succ t => t.vars
  | add t u => t.vars ++ u.vars
  | mul t u => t.vars ++ u.vars

/-- Substitution of `s` for the variable `x`. -/
def subst : Tm → ℕ → Tm → Tm
  | var i, x, s => if i = x then s else var i
  | zero, _, _ => zero
  | succ t, x, s => succ (t.subst x s)
  | add t u, x, s => add (t.subst x s) (u.subst x s)
  | mul t u, x, s => mul (t.subst x s) (u.subst x s)

/-- The numeral `S^n 0`. -/
def num : ℕ → Tm
  | 0 => zero
  | n + 1 => succ (num n)

@[simp] theorem val_var (ρ : ℕ → ℕ) (i : ℕ) : (var i).val ρ = ρ i := rfl
@[simp] theorem val_zero (ρ : ℕ → ℕ) : zero.val ρ = 0 := rfl
@[simp] theorem val_succ (ρ : ℕ → ℕ) (t : Tm) : (succ t).val ρ = t.val ρ + 1 := rfl
@[simp] theorem val_add (ρ : ℕ → ℕ) (t u : Tm) : (add t u).val ρ = t.val ρ + u.val ρ := rfl
@[simp] theorem val_mul (ρ : ℕ → ℕ) (t u : Tm) : (mul t u).val ρ = t.val ρ * u.val ρ := rfl

@[simp] theorem val_num (ρ : ℕ → ℕ) (n : ℕ) : (num n).val ρ = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [num, ih]

@[simp] theorem vars_num (n : ℕ) : (num n).vars = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [num, vars, ih]

end Tm

/-- Formulas: atoms `t = u`, `t < u`; connectives `→`, `¬`; the quantifier `∀ x`. -/
inductive Fm where
  | eq (t u : Tm)
  | lt (t u : Tm)
  | imp (p q : Fm)
  | neg (p : Fm)
  | all (x : ℕ) (p : Fm)
  deriving DecidableEq

namespace Fm

/-- Truth of a formula in `ℕ` under an assignment. -/
def sat (ρ : ℕ → ℕ) : Fm → Prop
  | eq t u => t.val ρ = u.val ρ
  | lt t u => t.val ρ < u.val ρ
  | imp p q => p.sat ρ → q.sat ρ
  | neg p => ¬ p.sat ρ
  | all x p => ∀ v : ℕ, p.sat (Function.update ρ x v)

/-- The free variables (with repetitions). -/
def freeVars : Fm → List ℕ
  | eq t u => t.vars ++ u.vars
  | lt t u => t.vars ++ u.vars
  | imp p q => p.freeVars ++ q.freeVars
  | neg p => p.freeVars
  | all x p => p.freeVars.filter (fun y => y ≠ x)

/-- Substitution of `s` for the free occurrences of `x`. -/
def subst (x : ℕ) (s : Tm) : Fm → Fm
  | eq t u => eq (t.subst x s) (u.subst x s)
  | lt t u => lt (t.subst x s) (u.subst x s)
  | imp p q => imp (p.subst x s) (q.subst x s)
  | neg p => neg (p.subst x s)
  | all y p => if y = x then all y p else all y (p.subst x s)

/-- `s` is substitutable for `x` in the formula: no variable of `s` is captured. -/
def Substitutable (x : ℕ) (s : Tm) : Fm → Prop
  | eq _ _ => True
  | lt _ _ => True
  | imp p q => Substitutable x s p ∧ Substitutable x s q
  | neg p => Substitutable x s p
  | all y p => y = x ∨ (y ∉ s.vars ∧ Substitutable x s p)

/-! ### Abbreviations -/

/-- Falsity `¬ (0 = 0)`. -/
def bot : Fm := neg (eq .zero .zero)
/-- Conjunction. -/
def and (p q : Fm) : Fm := neg (imp p (neg q))
/-- Disjunction. -/
def or (p q : Fm) : Fm := imp (neg p) q
/-- Biconditional. -/
def iff (p q : Fm) : Fm := and (imp p q) (imp q p)
/-- Existential quantifier. -/
def ex (x : ℕ) (p : Fm) : Fm := neg (all x (neg p))
/-- `t ≤ u` as `t < S u`. -/
def le (t u : Tm) : Fm := lt t (.succ u)
/-- Bounded universal quantifier `∀ x < t, p`. -/
def bAll (x : ℕ) (t : Tm) (p : Fm) : Fm := all x (imp (lt (.var x) t) p)
/-- Bounded existential quantifier `∃ x < t, p`. -/
def bEx (x : ℕ) (t : Tm) (p : Fm) : Fm := ex x (and (lt (.var x) t) p)

/-- A sentence: no free variables. -/
def Closed (p : Fm) : Prop := p.freeVars = []

@[simp] theorem sat_eq (ρ : ℕ → ℕ) (t u : Tm) : (eq t u).sat ρ ↔ t.val ρ = u.val ρ := Iff.rfl
@[simp] theorem sat_lt (ρ : ℕ → ℕ) (t u : Tm) : (lt t u).sat ρ ↔ t.val ρ < u.val ρ := Iff.rfl
@[simp] theorem sat_imp (ρ : ℕ → ℕ) (p q : Fm) : (imp p q).sat ρ ↔ (p.sat ρ → q.sat ρ) := Iff.rfl
@[simp] theorem sat_neg (ρ : ℕ → ℕ) (p : Fm) : (neg p).sat ρ ↔ ¬ p.sat ρ := Iff.rfl
@[simp] theorem sat_all (ρ : ℕ → ℕ) (x : ℕ) (p : Fm) :
    (all x p).sat ρ ↔ ∀ v, p.sat (Function.update ρ x v) := Iff.rfl

@[simp] theorem sat_bot (ρ : ℕ → ℕ) : ¬ bot.sat ρ := by simp [bot]

@[simp] theorem sat_and (ρ : ℕ → ℕ) (p q : Fm) : (and p q).sat ρ ↔ p.sat ρ ∧ q.sat ρ := by
  simp only [and, sat_neg, sat_imp]; tauto

@[simp] theorem sat_or (ρ : ℕ → ℕ) (p q : Fm) : (or p q).sat ρ ↔ p.sat ρ ∨ q.sat ρ := by
  simp only [or, sat_neg, sat_imp]; tauto

@[simp] theorem sat_iff (ρ : ℕ → ℕ) (p q : Fm) : (iff p q).sat ρ ↔ (p.sat ρ ↔ q.sat ρ) := by
  simp only [iff, sat_and, sat_imp]; tauto

@[simp] theorem sat_ex (ρ : ℕ → ℕ) (x : ℕ) (p : Fm) :
    (ex x p).sat ρ ↔ ∃ v, p.sat (Function.update ρ x v) := by
  simp [ex]

@[simp] theorem sat_le (ρ : ℕ → ℕ) (t u : Tm) : (le t u).sat ρ ↔ t.val ρ ≤ u.val ρ := by
  simp [le, Nat.lt_succ_iff]

@[simp] theorem sat_bAll (ρ : ℕ → ℕ) (x : ℕ) (t : Tm) (p : Fm) :
    (bAll x t p).sat ρ ↔ ∀ v, v < t.val (Function.update ρ x v) → p.sat (Function.update ρ x v) := by
  simp [bAll]

@[simp] theorem sat_bEx (ρ : ℕ → ℕ) (x : ℕ) (t : Tm) (p : Fm) :
    (bEx x t p).sat ρ ↔ ∃ v, v < t.val (Function.update ρ x v) ∧ p.sat (Function.update ρ x v) := by
  simp [bEx]

end Fm

open Fm in
/-- The induction axiom for `p` in the variable `x`. -/
def inductionAx (x : ℕ) (p : Fm) : Fm :=
  imp (p.subst x .zero) (imp (all x (imp p (p.subst x (.succ (.var x))))) (all x p))

open Fm Tm in
/-- **First-order Peano arithmetic** (with `<`): `Derives p` means `PA ⊢ p`. -/
inductive Derives : Fm → Prop
  | mp {p q : Fm} : Derives (imp p q) → Derives p → Derives q
  | gen (x : ℕ) {p : Fm} : Derives p → Derives (all x p)
  | ax1 (p q : Fm) : Derives (imp p (imp q p))
  | ax2 (p q r : Fm) : Derives (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | ax3 (p q : Fm) : Derives (imp (imp (neg p) (neg q)) (imp q p))
  | allDist (x : ℕ) (p q : Fm) : Derives (imp (all x (imp p q)) (imp (all x p) (all x q)))
  | allVac (x : ℕ) (p : Fm) : x ∉ p.freeVars → Derives (imp p (all x p))
  | allInst (x : ℕ) (t : Tm) (p : Fm) : p.Substitutable x t → Derives (imp (all x p) (p.subst x t))
  | eqRefl (t : Tm) : Derives (eq t t)
  | eqLeib (x : ℕ) (t u : Tm) (p : Fm) : p.Substitutable x t → p.Substitutable x u →
      Derives (imp (eq t u) (imp (p.subst x t) (p.subst x u)))
  | succNeZero (t : Tm) : Derives (neg (eq (succ t) zero))
  | succInj (t u : Tm) : Derives (imp (eq (succ t) (succ u)) (eq t u))
  | addZero (t : Tm) : Derives (eq (add t zero) t)
  | addSucc (t u : Tm) : Derives (eq (add t (succ u)) (succ (add t u)))
  | mulZero (t : Tm) : Derives (eq (mul t zero) zero)
  | mulSucc (t u : Tm) : Derives (eq (mul t (succ u)) (add (mul t u) t))
  | ltZero (t : Tm) : Derives (neg (lt t zero))
  | ltSucc (t u : Tm) : Derives (iff (lt t (succ u)) (or (lt t u) (eq t u)))
  | ind (x : ℕ) (p : Fm) : Derives (inductionAx x p)

end PAIndep
