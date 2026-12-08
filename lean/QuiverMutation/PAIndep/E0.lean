import Mathlib.Order.Basic
import Mathlib.Order.WellFounded

/-!
# Ordinals below `ε₀` in Cantor normal form

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 3.

`CNF.term e n a` stands for `ω^e·(n+1) + a`. A term is in normal form (`CNF.NF`) when every exponent is in
normal form and the leading exponent of the tail is strictly smaller than `e`. On normal forms the
lexicographic order `CNF.lt` is the ordinal order; `E0` is the subtype of normal forms, with the well-founded
order `E0.wf`.

The *max-norm* `N(ω^e·(n+1) + a) = max (n+1) (max (N e) (N a))` and the standard fundamental sequences
(`ω^{e+1}[k] = ω^e·(k+1)`, `ω^λ[k] = ω^{λ[k]}`) are those of the Buchholz–Wainer style analysis used in the
proof skeleton of Mira-Cult/math (`pa-independent-beepers/lean/BeeperPA/Ordinal.lean`); the representation
(explicit coefficients) and all proofs here are our own.
-/

namespace PAIndep

/-- Cantor normal form terms: `term e n a = ω^e·(n+1) + a`. -/
inductive CNF where
  | zero
  | term (e : CNF) (n : ℕ) (a : CNF)
  deriving DecidableEq

namespace CNF

/-- The lexicographic order (the ordinal order on normal forms). -/
def lt : CNF → CNF → Prop
  | zero, zero => False
  | zero, term .. => True
  | term .., zero => False
  | term e n a, term e' n' a' => lt e e' ∨ (e = e' ∧ (n < n' ∨ (n = n' ∧ lt a a')))

instance decLt : ∀ a b : CNF, Decidable (lt a b)
  | zero, zero => isFalse id
  | zero, term .. => isTrue trivial
  | term .., zero => isFalse id
  | term e n a, term e' n' a' =>
      haveI := decLt e e'
      haveI := decLt a a'
      inferInstanceAs (Decidable (lt e e' ∨ (e = e' ∧ (n < n' ∨ (n = n' ∧ lt a a')))))

@[simp] theorem lt_zero_zero : ¬ lt zero zero := id
@[simp] theorem lt_zero_term (e n a) : lt zero (term e n a) := trivial
@[simp] theorem not_lt_term_zero (e n a) : ¬ lt (term e n a) zero := id
@[simp] theorem not_lt_zero (a : CNF) : ¬ lt a zero := by cases a <;> exact id
theorem lt_term_term {e n a e' n' a'} :
    lt (term e n a) (term e' n' a') ↔ lt e e' ∨ (e = e' ∧ (n < n' ∨ (n = n' ∧ lt a a'))) := Iff.rfl

theorem lt_irrefl : ∀ a : CNF, ¬ lt a a
  | zero => id
  | term e n a => by
      rw [lt_term_term]
      rintro (h | ⟨-, h | ⟨-, h⟩⟩)
      · exact lt_irrefl e h
      · exact Nat.lt_irrefl n h
      · exact lt_irrefl a h

theorem lt_trans : ∀ {a b c : CNF}, lt a b → lt b c → lt a c
  | zero, _, zero, _, h => absurd h (not_lt_zero _)
  | zero, _, term .., _, _ => trivial
  | term .., zero, _, h, _ => absurd h (not_lt_zero _)
  | term .., term .., zero, _, h => absurd h (not_lt_zero _)
  | term e₁ n₁ a₁, term e₂ n₂ a₂, term e₃ n₃ a₃, h₁, h₂ => by
      rw [lt_term_term] at *
      rcases h₁ with h₁ | ⟨rfl, h₁ | ⟨rfl, h₁⟩⟩ <;> rcases h₂ with h₂ | ⟨rfl, h₂ | ⟨rfl, h₂⟩⟩
      · exact .inl (lt_trans h₁ h₂)
      · exact .inl h₁
      · exact .inl h₁
      · exact .inl h₂
      · exact .inr ⟨rfl, .inl (Nat.lt_trans h₁ h₂)⟩
      · exact .inr ⟨rfl, .inl h₁⟩
      · exact .inl h₂
      · exact .inr ⟨rfl, .inl h₂⟩
      · exact .inr ⟨rfl, .inr ⟨rfl, lt_trans h₁ h₂⟩⟩

theorem lt_trichotomy : ∀ a b : CNF, lt a b ∨ a = b ∨ lt b a
  | zero, zero => .inr (.inl rfl)
  | zero, term .. => .inl trivial
  | term .., zero => .inr (.inr trivial)
  | term e n a, term e' n' a' => by
      simp only [lt_term_term, term.injEq]
      rcases lt_trichotomy e e' with h | rfl | h
      · exact .inl (.inl h)
      · rcases Nat.lt_trichotomy n n' with h | rfl | h
        · exact .inl (.inr ⟨rfl, .inl h⟩)
        · rcases lt_trichotomy a a' with h | rfl | h
          · exact .inl (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩)
          · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
          · exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩))
        · exact .inr (.inr (.inr ⟨rfl, .inl h⟩))
      · exact .inr (.inr (.inl h))

theorem lt_asymm {a b : CNF} (h : lt a b) : ¬ lt b a := fun h' => lt_irrefl a (lt_trans h h')

/-- Non-strict order. -/
def le (a b : CNF) : Prop := lt a b ∨ a = b

theorem le_refl (a : CNF) : le a a := .inr rfl
theorem le_of_lt {a b : CNF} (h : lt a b) : le a b := .inl h
theorem lt_of_lt_of_le {a b c : CNF} (h : lt a b) (h' : le b c) : lt a c := by
  rcases h' with h' | rfl
  · exact lt_trans h h'
  · exact h
theorem lt_of_le_of_lt {a b c : CNF} (h : le a b) (h' : lt b c) : lt a c := by
  rcases h with h | rfl
  · exact lt_trans h h'
  · exact h'
theorem le_trans {a b c : CNF} (h : le a b) (h' : le b c) : le a c := by
  rcases h with h | rfl
  · exact .inl (lt_of_lt_of_le h h')
  · exact h'
theorem le_iff_not_lt {a b : CNF} : le a b ↔ ¬ lt b a := by
  constructor
  · rintro (h | rfl)
    · exact lt_asymm h
    · exact lt_irrefl a
  · intro h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd h' h
theorem not_lt_iff_le {a b : CNF} : ¬ lt a b ↔ le b a := le_iff_not_lt.symm
theorem zero_le (a : CNF) : le zero a := by cases a <;> simp [le]

/-! ### Normal forms -/

/-- `ExpLt a e`: the tail `a` is zero or its leading exponent is `< e`. -/
def ExpLt : CNF → CNF → Prop
  | zero, _ => True
  | term e' _ _, e => lt e' e

/-- Cantor normal form. -/
inductive NF : CNF → Prop
  | nil : NF zero
  | cons {e : CNF} {n : ℕ} {a : CNF} : NF e → NF a → ExpLt a e → NF (term e n a)

theorem NF.exp {e n a} (h : NF (term e n a)) : NF e := by cases h; assumption
theorem NF.tail {e n a} (h : NF (term e n a)) : NF a := by cases h; assumption
theorem NF.expLt {e n a} (h : NF (term e n a)) : ExpLt a e := by cases h; assumption

theorem ExpLt.mono {a e e' : CNF} (h : ExpLt a e) (he : le e e') : ExpLt a e' := by
  cases a with
  | zero => trivial
  | term f _ _ => exact lt_of_lt_of_le h he

/-- A smaller normal form keeps the bound on the leading exponent. -/
theorem ExpLt.of_lt {a b e : CNF} (hb : ExpLt b e) (h : lt a b) : ExpLt a e := by
  cases a with
  | zero => trivial
  | term f n c =>
    cases b with
    | zero => exact absurd h (not_lt_zero _)
    | term g m d =>
      rcases h with h | ⟨rfl, -⟩
      · exact lt_trans h hb
      · exact hb

theorem ExpLt.of_le {a b e : CNF} (hb : ExpLt b e) (h : le a b) : ExpLt a e := by
  rcases h with h | rfl
  · exact hb.of_lt h
  · exact hb

/-! ### Norm, successor and fundamental sequences -/

/-- The max-norm: `N(ω^e·(n+1) + a) = max (n+1) (max (N e) (N a))`. -/
def norm : CNF → ℕ
  | zero => 0
  | term e n a => max (n + 1) (max e.norm a.norm)

@[simp] theorem norm_zero : norm zero = 0 := rfl
theorem norm_term (e n a) : norm (term e n a) = max (n + 1) (max e.norm a.norm) := rfl

/-- Successor ordinals: the last exponent is `0`. -/
def isSucc : CNF → Bool
  | zero => false
  | term e _ zero => decide (e = zero)
  | term _ _ (term e n a) => isSucc (term e n a)

/-- Fundamental sequences: `(γ + ω^0·(n+1))[k] = γ + ω^0·n`, `(γ + ω^e·(n+1))[k] = γ + ω^e·n + ω^e[k]`
with `ω^e[k] = ω^{e[k]}·(k+1)` for a successor `e` and `ω^{e[k]}` for a limit `e`. -/
def fund : CNF → ℕ → CNF
  | zero, _ => zero
  | term e n (term e' n' a'), k => term e n (fund (term e' n' a') k)
  | term zero 0 zero, _ => zero
  | term zero (m + 1) zero, _ => term zero m zero
  | term (term f p b) n zero, k =>
      let w := if isSucc (term f p b) then term (fund (term f p b) k) k zero
        else term (fund (term f p b) k) 0 zero
      match n with
      | 0 => w
      | m + 1 => term (term f p b) m w

@[simp] theorem fund_zero (k : ℕ) : fund zero k = zero := rfl

theorem ExpLt.eq_zero_of_zero {a : CNF} (h : ExpLt a zero) : a = zero := by
  cases a with
  | zero => rfl
  | term f m b => exact absurd h (not_lt_zero _)

/-- `fund` preserves normal forms and decreases. -/
theorem fund_spec (k : ℕ) : ∀ α : CNF, NF α → α ≠ zero → NF (fund α k) ∧ lt (fund α k) α
  | zero, _, h => absurd rfl h
  | term e n (term e' n' a'), h, _ => by
      obtain ⟨ih1, ih2⟩ := fund_spec k (term e' n' a') h.tail (by simp)
      refine ⟨.cons h.exp ih1 (h.expLt.of_lt ih2), ?_⟩
      exact .inr ⟨rfl, .inr ⟨rfl, ih2⟩⟩
  | term zero 0 zero, _, _ => ⟨.nil, trivial⟩
  | term zero (m + 1) zero, _, _ => ⟨.cons .nil .nil trivial, .inr ⟨rfl, .inl (Nat.lt_succ_self m)⟩⟩
  | term (term f p b) n zero, h, _ => by
      obtain ⟨ih1, ih2⟩ := fund_spec k (term f p b) h.exp (by simp)
      have hw : NF (if isSucc (term f p b) then term (fund (term f p b) k) k zero
          else term (fund (term f p b) k) 0 zero) := by
        split <;> exact .cons ih1 .nil trivial
      have hwl : ExpLt (if isSucc (term f p b) then term (fund (term f p b) k) k zero
          else term (fund (term f p b) k) 0 zero) (term f p b) := by
        split <;> exact ih2
      cases n with
      | zero =>
        refine ⟨hw, ?_⟩
        show lt (if _ then _ else _) _
        split <;> exact .inl ih2
      | succ m => exact ⟨.cons h.exp hw hwl, .inr ⟨rfl, .inl (Nat.lt_succ_self m)⟩⟩

theorem NF.fund {α : CNF} (h : NF α) (k : ℕ) : NF (fund α k) := by
  by_cases h0 : α = zero
  · subst h0; exact .nil
  · exact (fund_spec k α h h0).1

theorem fund_lt {α : CNF} (h : NF α) (h0 : α ≠ zero) (k : ℕ) : lt (fund α k) α :=
  (fund_spec k α h h0).2

/-- Below a successor, everything is at most its predecessor `α[k]`. -/
theorem le_fund_of_isSucc (k : ℕ) :
    ∀ α : CNF, NF α → isSucc α = true → ∀ β, NF β → lt β α → le β (fund α k)
  | zero, _, hs, _, _, _ => by simp [isSucc] at hs
  | term e n (term e' n' a'), h, hs, β, hβ, hlt => by
      have ih := le_fund_of_isSucc k (term e' n' a') h.tail hs
      cases β with
      | zero => exact zero_le _
      | term e₁ n₁ a₁ =>
        show le (term e₁ n₁ a₁) (term e n (fund (term e' n' a') k))
        rcases hlt with hl | ⟨rfl, hl | ⟨rfl, hl⟩⟩
        · exact .inl (.inl hl)
        · exact .inl (.inr ⟨rfl, .inl hl⟩)
        · rcases ih a₁ hβ.tail hl with hl' | rfl
          · exact .inl (.inr ⟨rfl, .inr ⟨rfl, hl'⟩⟩)
          · exact .inr rfl
  | term zero n zero, _, _, β, hβ, hlt => by
      cases β with
      | zero => exact zero_le _
      | term e₁ n₁ a₁ =>
        rcases hlt with hl | ⟨rfl, hl | ⟨rfl, hl⟩⟩
        · exact absurd hl (not_lt_zero _)
        · have ha : a₁ = zero := hβ.expLt.eq_zero_of_zero
          subst ha
          cases n with
          | zero => exact absurd hl (Nat.not_lt_zero _)
          | succ m =>
            show le (term zero n₁ zero) (term zero m zero)
            rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
            · exact .inl (.inr ⟨rfl, .inl hl⟩)
            · exact .inr rfl
        · exact absurd hl (not_lt_zero _)
  | term (term f p b) n zero, _, hs, _, _, _ => by simp [isSucc] at hs

/-- Normal forms below `ω^E` of norm `≤ k` lie below `ω^E[k]` (given strict Bachmann for `E`). -/
private theorem lt_opowFund {E : CNF} (hE : NF E) (k : ℕ)
    (ihE : isSucc E = false → ∀ β, NF β → lt β E → norm β ≤ k → lt β (fund E k)) :
    ∀ x, NF x → ExpLt x E → norm x ≤ k →
      lt x (if isSucc E then term (fund E k) k zero else term (fund E k) 0 zero)
  | zero, _, _, _ => by split <;> trivial
  | term f p c, hx, hfE, hn => by
      rw [norm_term] at hn
      split
      · next hs =>
        rcases le_fund_of_isSucc k E hE hs f hx.exp hfE with hl | rfl
        · exact .inl hl
        · exact .inr ⟨rfl, .inl (by omega)⟩
      · next hs =>
        exact .inl (ihE (by simpa using hs) f hx.exp hfE (by omega))

/-- **Strict Bachmann property**: below a limit `α`, ordinals of norm `≤ k` lie below `α[k]`. -/
theorem lt_fund_of_limit (k : ℕ) :
    ∀ α : CNF, NF α → α ≠ zero → isSucc α = false → ∀ β, NF β → lt β α → norm β ≤ k → lt β (fund α k)
  | zero, _, h0, _, _, _, _, _ => absurd rfl h0
  | term e n (term e' n' a'), h, _, hs, β, hβ, hlt, hn => by
      have ih := lt_fund_of_limit k (term e' n' a') h.tail (by simp) hs
      cases β with
      | zero => trivial
      | term e₁ n₁ a₁ =>
        show lt (term e₁ n₁ a₁) (term e n (fund (term e' n' a') k))
        rw [norm_term] at hn
        rcases hlt with hl | ⟨rfl, hl | ⟨rfl, hl⟩⟩
        · exact .inl hl
        · exact .inr ⟨rfl, .inl hl⟩
        · exact .inr ⟨rfl, .inr ⟨rfl, ih a₁ hβ.tail hl (by omega)⟩⟩
  | term zero n zero, _, _, hs, _, _, _, _ => by simp [isSucc] at hs
  | term (term f p b) n zero, h, _, _, β, hβ, hlt, hn => by
      have ihE := lt_fund_of_limit k (term f p b) h.exp (by simp)
      have hL := lt_opowFund h.exp k ihE
      cases β with
      | zero => cases n <;> (show lt zero (fund _ k); simp only [fund]; split <;> trivial)
      | term e₁ n₁ a₁ =>
        rw [norm_term] at hn
        cases n with
        | zero =>
          show lt _ (if _ then _ else _)
          rcases hlt with hl | ⟨rfl, hl | ⟨rfl, hl⟩⟩
          · exact hL _ hβ hl (by rw [norm_term]; omega)
          · exact absurd hl (Nat.not_lt_zero _)
          · exact absurd hl (not_lt_zero _)
        | succ m =>
          show lt _ (term (term f p b) m (if _ then _ else _))
          rcases hlt with hl | ⟨rfl, hl | ⟨rfl, hl⟩⟩
          · exact .inl hl
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
            · exact .inr ⟨rfl, .inl hl⟩
            · exact .inr ⟨rfl, .inr ⟨rfl, hL a₁ hβ.tail hβ.expLt (by omega)⟩⟩
          · exact absurd hl (not_lt_zero _)

end CNF

/-! ### The type `E0` and well-foundedness -/

/-- Ordinals below `ε₀`: Cantor normal forms. -/
abbrev E0 : Type := {c : CNF // CNF.NF c}

namespace E0

open CNF

instance : LT E0 := ⟨fun a b => CNF.lt a.1 b.1⟩
instance : LE E0 := ⟨fun a b => CNF.le a.1 b.1⟩
instance : DecidableEq E0 := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
instance (a b : E0) : Decidable (a < b) := CNF.decLt a.1 b.1

theorem lt_def {a b : E0} : a < b ↔ CNF.lt a.1 b.1 := Iff.rfl
theorem le_def {a b : E0} : a ≤ b ↔ CNF.le a.1 b.1 := Iff.rfl

private theorem acc_zero (h : NF zero) : Acc (· < ·) (⟨zero, h⟩ : E0) :=
  ⟨_, fun y hy => absurd hy (not_lt_zero _)⟩

/-- All normal forms `ω^e·(n+1) + a` with a fixed accessible exponent `e` are accessible. -/
private theorem acc_term (e : E0) (he : Acc (· < ·) e) :
    ∀ (n : ℕ) (a : CNF) (h : NF (term e.1 n a)), Acc (· < ·) (⟨term e.1 n a, h⟩ : E0) := by
  induction he with
  | intro e _ ihe =>
    -- tails below `ω^e` are accessible
    have hTail : ∀ (a : CNF) (ha : NF a), ExpLt a e.1 → Acc (· < ·) (⟨a, ha⟩ : E0) := by
      intro a ha hlt
      cases a with
      | zero => exact acc_zero ha
      | term f m b => exact ihe ⟨f, ha.exp⟩ hlt m b ha
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro a h
      have hacc := hTail a h.tail h.expLt
      generalize hA : (⟨a, h.tail⟩ : E0) = A at hacc
      induction hacc generalizing a with
      | intro A _ iha =>
        subst hA
        refine ⟨_, fun y hy => ?_⟩
        obtain ⟨y', hyNF⟩ := y
        cases y' with
        | zero => exact acc_zero hyNF
        | term e' n' a' =>
          rcases hy with hy | ⟨rfl, hy | ⟨rfl, hy⟩⟩
          · exact ihe ⟨e', hyNF.exp⟩ hy n' a' hyNF
          · exact ihn n' hy a' hyNF
          · exact iha ⟨a', hyNF.tail⟩ hy a' hyNF rfl

theorem acc : ∀ (x : CNF) (hx : NF x), Acc (· < ·) (⟨x, hx⟩ : E0)
  | zero, hx => acc_zero hx
  | term e n a, hx => acc_term ⟨e, hx.exp⟩ (acc e hx.exp) n a hx

/-- **The order on `E0` is well-founded.** -/
theorem wf : WellFounded ((· < ·) : E0 → E0 → Prop) := ⟨fun x => acc x.1 x.2⟩

instance : WellFoundedRelation E0 := ⟨(· < ·), wf⟩

end E0

end PAIndep
