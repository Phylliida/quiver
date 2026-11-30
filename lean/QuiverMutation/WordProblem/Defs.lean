import Mathlib

/-!
# Track N interface definitions: words, triviality, word builders, the universal table

Milestone N2 (first half) of `docs/tang-undecidability/BLUEPRINT-N.md`. This file imports only
Mathlib; Track Q imports it for `Word` and `IsTrivial`.

Contents:
* `Word`, `IsTrivial` (verbatim from `INTERFACE.md`), `relSet`, `isTrivial_iff_mk`;
* `evalW` (evaluation of a word under an assignment of the generators) and its lemmas, `invWord`;
* the generator layout on `Fin (n + 4)`: `gT = 0`, `gX = 1`, `gY = 2`, `gR j = 3 + j`, `gK = n + 3`
  (plus `genFun`, `gen_cases` to define and check maps on generators);
* the word builders `tWord`, `conjW`, `kComm`, `commWord` (all computable) and their evaluations;
* `UnivTable`, `UnivTable.input`, `UnivTable.Halts`: the interface between N1 and N3.
-/

namespace WordProblem

/-! ### Words and triviality -/

/-- Words on generators `Fin k`; `FreeGroup.mk` reads them. -/
abbrev Word (k : ℕ) := List (Fin k × Bool)

/-- `w` is trivial in the group presented by the finite relator list `rels`. -/
def IsTrivial {k : ℕ} (rels : List (Word k)) (w : Word k) : Prop :=
  FreeGroup.mk w ∈ Subgroup.normalClosure {g | ∃ r ∈ rels, FreeGroup.mk r = g}

/-- The relator set of a finite relator list (literally the set in `IsTrivial`). -/
def relSet {k : ℕ} (rels : List (Word k)) : Set (FreeGroup (Fin k)) :=
  {g | ∃ r ∈ rels, FreeGroup.mk r = g}

theorem mk_mem_relSet {k : ℕ} {rels : List (Word k)} {r : Word k} (hr : r ∈ rels) :
    FreeGroup.mk r ∈ relSet rels :=
  ⟨r, hr, rfl⟩

theorem isTrivial_iff_mk {k : ℕ} (rels : List (Word k)) (w : Word k) :
    IsTrivial rels w ↔ PresentedGroup.mk (relSet rels) (FreeGroup.mk w) = 1 :=
  PresentedGroup.mk_eq_one_iff.symm

/-- Every relator is trivial in the presented group. -/
theorem mk_relator_eq_one {k : ℕ} {rels : List (Word k)} {r : Word k} (hr : r ∈ rels) :
    PresentedGroup.mk (relSet rels) (FreeGroup.mk r) = 1 :=
  PresentedGroup.one_of_mem (mk_mem_relSet hr)

/-! ### Evaluation of words -/

section Eval

variable {k : ℕ} {Q : Type*} [Group Q]

/-- Evaluate a word under an assignment `g` of the generators. -/
def evalW (g : Fin k → Q) (w : Word k) : Q :=
  (w.map fun p => cond p.2 (g p.1) (g p.1)⁻¹).prod

theorem lift_mk_eq_evalW (g : Fin k → Q) (w : Word k) :
    FreeGroup.lift g (FreeGroup.mk w) = evalW g w :=
  FreeGroup.lift_mk

@[simp] theorem evalW_nil (g : Fin k → Q) : evalW g ([] : Word k) = 1 := rfl

@[simp] theorem evalW_cons (g : Fin k → Q) (i : Fin k) (b : Bool) (w : Word k) :
    evalW g ((i, b) :: w) = cond b (g i) (g i)⁻¹ * evalW g w := by
  simp [evalW]

@[simp] theorem evalW_append (g : Fin k → Q) (w w' : Word k) :
    evalW g (w ++ w') = evalW g w * evalW g w' := by
  simp [evalW]

/-- The formal inverse of a word. -/
def invWord (w : Word k) : Word k :=
  (w.map fun p => (p.1, !p.2)).reverse

theorem invWord_cons (p : Fin k × Bool) (w : Word k) :
    invWord (p :: w) = invWord w ++ [(p.1, !p.2)] := by
  simp [invWord]

@[simp] theorem evalW_invWord (g : Fin k → Q) (w : Word k) :
    evalW g (invWord w) = (evalW g w)⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [invWord_cons, evalW_append, ih]
    cases b <;> simp

theorem evalW_replicate (g : Fin k → Q) (m : ℕ) (i : Fin k) (b : Bool) :
    evalW g (List.replicate m (i, b)) = (cond b (g i) (g i)⁻¹) ^ m := by
  simp [evalW, List.map_replicate, List.prod_replicate]

@[simp] theorem evalW_replicate_true (g : Fin k → Q) (m : ℕ) (i : Fin k) :
    evalW g (List.replicate m (i, true)) = g i ^ m := by
  simp [evalW_replicate]

@[simp] theorem evalW_replicate_false (g : Fin k → Q) (m : ℕ) (i : Fin k) :
    evalW g (List.replicate m (i, false)) = (g i ^ m)⁻¹ := by
  simp [evalW_replicate, inv_pow]

end Eval

/-! ### Generator layout on `Fin (n + 4)` -/

section Gens

variable {n : ℕ}

/-- Generator `t`. -/
def gT : Fin (n + 4) := ⟨0, by omega⟩
/-- Generator `x`. -/
def gX : Fin (n + 4) := ⟨1, by omega⟩
/-- Generator `y`. -/
def gY : Fin (n + 4) := ⟨2, by omega⟩
/-- Generator `r_j` (the stable letter of quadruple `j`). -/
def gR (j : Fin n) : Fin (n + 4) := ⟨3 + j, by have := j.2; omega⟩
/-- Generator `k` (the final stable letter). -/
def gK : Fin (n + 4) := ⟨n + 3, by omega⟩

@[simp] theorem gT_val : (gT : Fin (n + 4)).val = 0 := rfl
@[simp] theorem gX_val : (gX : Fin (n + 4)).val = 1 := rfl
@[simp] theorem gY_val : (gY : Fin (n + 4)).val = 2 := rfl
@[simp] theorem gR_val (j : Fin n) : (gR j : Fin (n + 4)).val = 3 + j := rfl
@[simp] theorem gK_val : (gK : Fin (n + 4)).val = n + 3 := rfl

/-- Every generator is one of `gT`, `gX`, `gY`, `gR j`, `gK`. -/
theorem gen_cases (i : Fin (n + 4)) :
    i = gT ∨ i = gX ∨ i = gY ∨ (∃ j : Fin n, i = gR j) ∨ i = gK := by
  obtain ⟨v, hv⟩ := i
  by_cases h0 : v = 0
  · left; exact Fin.ext h0
  by_cases h1 : v = 1
  · right; left; exact Fin.ext h1
  by_cases h2 : v = 2
  · right; right; left; exact Fin.ext h2
  by_cases h3 : v - 3 < n
  · right; right; right; left
    exact ⟨⟨v - 3, h3⟩, Fin.ext (by simp; omega)⟩
  · right; right; right; right
    exact Fin.ext (by simp; omega)

/-- A function on the generators, given its values on `t, x, y, r_j, k`. -/
def genFun {Q : Type*} (t x y : Q) (r : Fin n → Q) (k : Q) (i : Fin (n + 4)) : Q :=
  if i.val = 0 then t else if i.val = 1 then x else if i.val = 2 then y
  else if h : i.val - 3 < n then r ⟨i.val - 3, h⟩ else k

section GenFun

variable {Q : Type*} (t x y : Q) (r : Fin n → Q) (k : Q)

@[simp] theorem genFun_gT : genFun t x y r k gT = t := by simp [genFun]
@[simp] theorem genFun_gX : genFun t x y r k gX = x := by simp [genFun]
@[simp] theorem genFun_gY : genFun t x y r k gY = y := by simp [genFun]
@[simp] theorem genFun_gR (j : Fin n) : genFun t x y r k (gR j) = r j := by
  have h : 3 + (j : ℕ) - 3 < n := by have := j.2; omega
  simp only [genFun, gR_val, dif_pos h]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1
  exact Fin.ext (by simp)
@[simp] theorem genFun_gK : genFun t x y r k gK = k := by
  simp only [genFun, gK_val]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_neg (by omega)]

end GenFun

end Gens

/-! ### Word builders (computable) -/

section Builders

/-- `t(α, β) = x^{-α} y^{-β} t y^β x^α` (Simpson's `t(α,β)`). -/
def tWord (n α β : ℕ) : Word (n + 4) :=
  List.replicate α (gX, false) ++ List.replicate β (gY, false) ++ [(gT, true)] ++
    List.replicate β (gY, true) ++ List.replicate α (gX, true)

/-- `g W g⁻¹ W'⁻¹`; as a relator it says `g W g⁻¹ = W'`. -/
def conjW {k : ℕ} (g : Fin k) (w w' : Word k) : Word k :=
  (g, true) :: w ++ (g, false) :: invWord w'

/-- `[k, g] = k g k⁻¹ g⁻¹`. -/
def kComm {n : ℕ} (g : Fin (n + 4)) : Word (n + 4) :=
  [(gK, true), (g, true), (gK, false), (g, false)]

/-- `[k, t(α, β)] = k t(α,β) k⁻¹ t(α,β)⁻¹`. -/
def commWord (n α β : ℕ) : Word (n + 4) :=
  (gK, true) :: tWord n α β ++ (gK, false) :: invWord (tWord n α β)

variable {Q : Type*} [Group Q]

theorem evalW_tWord {n : ℕ} (g : Fin (n + 4) → Q) (α β : ℕ) :
    evalW g (tWord n α β) =
      g gX ^ (-(α : ℤ)) * g gY ^ (-(β : ℤ)) * g gT * g gY ^ (β : ℤ) * g gX ^ (α : ℤ) := by
  simp [tWord, zpow_neg, zpow_natCast, mul_assoc]

theorem evalW_conjW {k : ℕ} (g : Fin k → Q) (i : Fin k) (w w' : Word k) :
    evalW g (conjW i w w') = g i * evalW g w * (g i)⁻¹ * (evalW g w')⁻¹ := by
  simp [conjW, mul_assoc]

theorem evalW_kComm {n : ℕ} (g : Fin (n + 4) → Q) (i : Fin (n + 4)) :
    evalW g (kComm i) = g gK * g i * (g gK)⁻¹ * (g i)⁻¹ := by
  simp [kComm, mul_assoc]

theorem evalW_commWord {n : ℕ} (g : Fin (n + 4) → Q) (α β : ℕ) :
    evalW g (commWord n α β) =
      g gK * evalW g (tWord n α β) * (g gK)⁻¹ * (evalW g (tWord n α β))⁻¹ := by
  rw [commWord, List.cons_append, evalW_cons, evalW_append, evalW_cons, evalW_invWord]
  simp [mul_assoc]

end Builders

/-! ### The universal table (interface N1 → N3) -/

/-- A TM0 machine over symbols `ℕ` and states `ℕ` (blank `0`, start state `0`) with explicit bounds:
states `< nQ`, symbols `< nS`, and the three input symbols `d₀`, `dBit0`, `dBit1`. -/
structure UnivTable where
  nQ : ℕ
  nS : ℕ
  δ : Turing.TM0.Machine ℕ ℕ
  d₀ : ℕ
  dBit0 : ℕ
  dBit1 : ℕ
  nQ_pos : 0 < nQ
  nS_pos : 0 < nS
  δ_bound : ∀ q s q' st, δ q s = some (q', st) →
    q' < nQ ∧ ∀ s', st = Turing.TM0.Stmt.write s' → s' < nS
  d₀_lt : d₀ < nS
  dBit0_lt : dBit0 < nS
  dBit1_lt : dBit1 < nS

/-- The input tape for argument `m`: `d₀` followed by the binary digits of `m`, most significant
first (the image of `TM2to1.trInit K'.main (trList [m])`). -/
def UnivTable.input (T : UnivTable) (m : ℕ) : List ℕ :=
  T.d₀ :: (m.bits.map fun b => cond b T.dBit1 T.dBit0).reverse

/-- The table halts on the tape `l`. -/
def UnivTable.Halts (T : UnivTable) (l : List ℕ) : Prop :=
  (StateTransition.eval (Turing.TM0.step T.δ) (Turing.TM0.init l)).Dom

end WordProblem
