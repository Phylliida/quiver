import QuiverMutation.PAIndep.E0
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Monotone.Basic

/-!
# The fast-growing hierarchy below `ε₀`

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 4.

`F 0 x = x + 1`, `F (α+1) x = (F α)^[x+1] x`, `F λ x = F λ[x] x` (Buchholz–Wainer). Main facts:
* `E0.lt_F`: `F α` is inflationary; `E0.F_strictMono`: strictly increasing in `x`;
* `E0.F_step_iter`: if `β < α` and `N(β) ≤ k` then `(F β)^[k+1] k ≤ F α k` (via the strict Bachmann property
  `CNF.lt_fund_of_limit`); consequently `E0.F_le_of_lt` (`F β k ≤ F α k`).
Monotonicity in `x` uses the reachability relation `CNF.Reach` (iterated fundamental sequences at a fixed
argument): `α[x]` is reachable from `α[x+1]` at argument `x+1`.
-/

namespace PAIndep

open CNF

namespace CNF

/-- `fund α k` does not depend on `k` for a successor `α` (it is the predecessor). -/
theorem fund_isSucc_indep : ∀ (α : CNF), isSucc α = true → ∀ k j, fund α k = fund α j
  | zero, hs, _, _ => by simp [isSucc] at hs
  | term e n (term e' n' a'), hs, k, j => by
      simp only [fund]
      rw [fund_isSucc_indep (term e' n' a') hs k j]
  | term zero 0 zero, _, _, _ => rfl
  | term zero (m + 1) zero, _, _, _ => rfl
  | term (term f p b) n zero, hs, _, _ => by simp [isSucc] at hs

/-- Reachability by iterated fundamental sequences at the fixed argument `k`. -/
inductive Reach (k : ℕ) : CNF → CNF → Prop
  | refl (a : CNF) : Reach k a a
  | step {a b : CNF} : a ≠ zero → Reach k (fund a k) b → Reach k a b

theorem Reach.trans {k : ℕ} {a b c : CNF} (h : Reach k a b) (h' : Reach k b c) : Reach k a c := by
  induction h with
  | refl => exact h'
  | step ha _ ih => exact .step ha (ih h')

theorem fund_term_of_ne {e : CNF} {n : ℕ} {t : CNF} (ht : t ≠ zero) (k : ℕ) :
    fund (term e n t) k = term e n (fund t k) := by
  cases t with
  | zero => exact absurd rfl ht
  | term e' n' a' => rfl

/-- Prefix lifting. -/
theorem Reach.prefix {k : ℕ} (e : CNF) (n : ℕ) {t t' : CNF} (h : Reach k t t') :
    Reach k (term e n t) (term e n t') := by
  induction h with
  | refl => exact .refl _
  | step ht _ ih => exact .step (by simp) (by rw [fund_term_of_ne ht]; exact ih)

/-- Every normal form reaches `0`. -/
theorem reach_zero (k : ℕ) (x : E0) : Reach k x.1 zero := by
  induction x using E0.wf.induction with
  | _ x ih =>
    by_cases h : x.1 = zero
    · rw [h]; exact .refl _
    · exact .step h (ih ⟨fund x.1 k, x.2.fund k⟩ (fund_lt x.2 h k))

/-- `ω^g[k]` (and `0` for `g = 0`). -/
def wfun (g : CNF) (k : ℕ) : CNF :=
  match g with
  | zero => zero
  | term f p b => if isSucc (term f p b) then term (fund (term f p b) k) k zero
      else term (fund (term f p b) k) 0 zero

theorem fund_opow_zero (g : CNF) (k : ℕ) : fund (term g 0 zero) k = wfun g k := by
  cases g <;> rfl

theorem fund_opow_succ (g : CNF) (m k : ℕ) : fund (term g (m + 1) zero) k = term g m (wfun g k) := by
  cases g with
  | zero => rfl
  | term f p b => rfl

theorem NF.wfun {g : CNF} (hg : NF g) (k : ℕ) : NF (wfun g k) := by
  cases g with
  | zero => exact .nil
  | term f p b => simp only [CNF.wfun]; split <;> exact .cons (hg.fund k) .nil trivial

/-- Coefficient descent: `ω^g·(m+1)` reaches `ω^g`. -/
theorem reach_coeff {k : ℕ} {g : CNF} (hg : NF g) : ∀ m, Reach k (term g m zero) (term g 0 zero)
  | 0 => .refl _
  | m + 1 => .step (by simp) (by
      rw [fund_opow_succ]
      exact ((reach_zero k ⟨_, hg.wfun k⟩).prefix g m).trans (reach_coeff hg m))

/-- Exponent lifting: `γ ⇝ δ` gives `ω^γ ⇝ ω^δ`. -/
theorem Reach.opow {k : ℕ} {γ δ : CNF} (h : Reach k γ δ) (hγ : NF γ) :
    Reach k (term γ 0 zero) (term δ 0 zero) := by
  induction h with
  | refl => exact .refl _
  | @step a b ha _ ih =>
    refine Reach.trans ?_ (ih (hγ.fund k))
    refine .step (by simp) ?_
    rw [fund_opow_zero]
    cases a with
    | zero => exact absurd rfl ha
    | term f p c =>
      simp only [wfun]
      split
      · exact reach_coeff (hγ.fund k) k
      · exact .refl _

/-- `α[x]` is reachable from `α[x+1]` at argument `x+1`. -/
theorem fund_reach (x : ℕ) :
    ∀ α : CNF, NF α → Reach (x + 1) (fund α (x + 1)) (fund α x)
  | zero, _ => .refl _
  | term e n (term e' n' a'), h => by
      simp only [fund]
      exact (fund_reach x (term e' n' a') h.tail).prefix e n
  | term zero 0 zero, _ => .refl _
  | term zero (m + 1) zero, _ => .refl _
  | term (term f p b) n zero, h => by
      have hE := h.exp
      have hW : Reach (x + 1) (wfun (term f p b) (x + 1)) (wfun (term f p b) x) := by
        simp only [wfun]
        by_cases hs : isSucc (term f p b) = true
        · simp only [hs, if_true]
          rw [fund_isSucc_indep _ hs (x + 1) x]
          refine .step (by simp) ?_
          rw [fund_opow_succ]
          exact (reach_zero (x + 1) ⟨_, (hE.fund x).wfun (x + 1)⟩).prefix _ x
        · simp only [hs, if_false, Bool.false_eq_true]
          exact (fund_reach x (term f p b) hE).opow (hE.fund (x + 1))
      cases n with
      | zero => rw [fund_opow_zero, fund_opow_zero]; exact hW
      | succ m => rw [fund_opow_succ, fund_opow_succ]; exact hW.prefix _ m

end CNF

/-! ### Iterates of inflationary functions -/

theorem iter_ge {f : ℕ → ℕ} (hf : ∀ y, y < f y) : ∀ (n x : ℕ), x ≤ f^[n] x
  | 0, x => le_rfl
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact (iter_ge hf n x).trans (hf _).le

theorem le_iter_succ {f : ℕ → ℕ} (hf : ∀ y, y < f y) (n x : ℕ) : f x ≤ f^[n + 1] x := by
  rw [Function.iterate_succ_apply]; exact iter_ge hf n (f x)

namespace E0

open CNF

instance : Zero E0 := ⟨⟨CNF.zero, NF.nil⟩⟩

/-- Fundamental sequences on `E0`. -/
def fund (α : E0) (k : ℕ) : E0 := ⟨CNF.fund α.1 k, α.2.fund k⟩

theorem fund_lt {α : E0} (h : α.1 ≠ CNF.zero) (k : ℕ) : α.fund k < α := CNF.fund_lt α.2 h k

/-- **The fast-growing hierarchy**: `F 0 x = x+1`, `F (α+1) x = (F α)^[x+1] x`, `F λ x = F λ[x] x`. -/
def F (α : E0) (x : ℕ) : ℕ :=
  if h : α.1 = CNF.zero then x + 1
  else if α.1.isSucc then (F (α.fund 0))^[x + 1] x
  else F (α.fund x) x
termination_by α
decreasing_by
  · exact fund_lt h 0
  · exact fund_lt h x

theorem F_zero_eq {α : E0} (h : α.1 = CNF.zero) (x : ℕ) : F α x = x + 1 := by
  rw [F]; simp [h]

theorem F_succ_eq {α : E0} (h0 : α.1 ≠ CNF.zero) (hs : α.1.isSucc = true) (x : ℕ) :
    F α x = (F (α.fund 0))^[x + 1] x := by
  rw [F]; simp [h0, hs]

theorem F_limit_eq {α : E0} (h0 : α.1 ≠ CNF.zero) (hs : α.1.isSucc = false) (x : ℕ) :
    F α x = F (α.fund x) x := by
  rw [F]; simp [h0, hs]

/-- `F α` is inflationary. -/
theorem lt_F (α : E0) : ∀ x, x < F α x := by
  induction α using E0.wf.induction with
  | _ α ih =>
    intro x
    by_cases h0 : α.1 = CNF.zero
    · rw [F_zero_eq h0]; omega
    · cases hs : α.1.isSucc
      · rw [F_limit_eq h0 hs]; exact ih _ (fund_lt h0 x) x
      · rw [F_succ_eq h0 hs]
        exact lt_of_lt_of_le (ih _ (fund_lt h0 0) x) (le_iter_succ (ih _ (fund_lt h0 0)) x x)

/-- One step of a fundamental sequence does not increase `F` at the same argument. -/
theorem F_fund_le (α : E0) (k : ℕ) : F (α.fund k) k ≤ F α k := by
  by_cases h0 : α.1 = CNF.zero
  · have : α.fund k = α := Subtype.ext (by simp [fund, h0])
    rw [this]
  · cases hs : α.1.isSucc
    · rw [F_limit_eq h0 hs]
    · rw [F_succ_eq h0 hs]
      have : α.fund k = α.fund 0 := Subtype.ext (CNF.fund_isSucc_indep _ hs k 0)
      rw [this]
      exact le_iter_succ (lt_F _) k k

theorem F_le_of_reach {k : ℕ} {a b : CNF} (h : Reach k a b) (ha : NF a) (hb : NF b) :
    F ⟨b, hb⟩ k ≤ F ⟨a, ha⟩ k := by
  induction h with
  | refl => exact le_rfl
  | @step a b ha0 _ ih =>
    exact (ih (ha.fund k) hb).trans (F_fund_le ⟨a, ha⟩ k)

/-- `F α` is strictly increasing. -/
theorem F_lt_succ (α : E0) : ∀ x, F α x < F α (x + 1) := by
  induction α using E0.wf.induction with
  | _ α ih =>
    intro x
    by_cases h0 : α.1 = CNF.zero
    · rw [F_zero_eq h0, F_zero_eq h0]; omega
    · cases hs : α.1.isSucc
      · rw [F_limit_eq h0 hs, F_limit_eq h0 hs]
        refine lt_of_lt_of_le (ih _ (fund_lt h0 x) x) ?_
        exact F_le_of_reach (fund_reach x α.1 α.2) _ _
      · rw [F_succ_eq h0 hs, F_succ_eq h0 hs]
        have hsm : StrictMono (F (α.fund 0)) := strictMono_nat_of_lt_succ (ih _ (fund_lt h0 0))
        calc (F (α.fund 0))^[x + 1] x < (F (α.fund 0))^[x + 1] (x + 1) :=
              (hsm.iterate (x + 1)) (Nat.lt_succ_self x)
          _ ≤ (F (α.fund 0))^[x + 1 + 1] (x + 1) :=
              (lt_F _ _).le.trans_eq (Function.iterate_succ_apply' _ _ _).symm

theorem F_strictMono (α : E0) : StrictMono (F α) := strictMono_nat_of_lt_succ (F_lt_succ α)

theorem F_mono (α : E0) {x y : ℕ} (h : x ≤ y) : F α x ≤ F α y := (F_strictMono α).monotone h

/-- **Norm-controlled comparison**: `β < α`, `N(β) ≤ k` give `(F β)^[k+1] k ≤ F α k`. -/
theorem F_step_iter (k : ℕ) (α : E0) : ∀ β : E0, β < α → β.1.norm ≤ k → (F β)^[k + 1] k ≤ F α k := by
  induction α using E0.wf.induction with
  | _ α ih =>
    intro β hβ hn
    have h0 : α.1 ≠ CNF.zero := by
      intro h; rw [lt_def, h] at hβ; exact not_lt_zero _ hβ
    cases hs : α.1.isSucc
    · rw [F_limit_eq h0 hs]
      exact ih _ (fund_lt h0 k) β (CNF.lt_fund_of_limit k α.1 α.2 h0 hs β.1 β.2 hβ hn) hn
    · rw [F_succ_eq h0 hs]
      have hp : α.fund k = α.fund 0 := Subtype.ext (CNF.fund_isSucc_indep _ hs k 0)
      rcases CNF.le_fund_of_isSucc k α.1 α.2 hs β.1 β.2 hβ with hl | he
      · have := ih _ (fund_lt h0 k) β hl hn
        rw [hp] at this
        exact this.trans (le_iter_succ (lt_F _) k k)
      · have : β = α.fund 0 := by rw [← hp]; exact Subtype.ext he
        rw [this]

theorem F_le_of_lt {k : ℕ} {α β : E0} (h : β < α) (hn : β.1.norm ≤ k) : F β k ≤ F α k :=
  (le_iter_succ (lt_F β) k k).trans (F_step_iter k α β h hn)

end E0

end PAIndep
