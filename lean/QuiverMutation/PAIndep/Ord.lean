import QuiverMutation.PAIndep.FGH
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Ordinal constructions below `ε₀`

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 4 (continued).

`E0` as a linear order; finite ordinals, successor, `ω^μ`, `ω^μ·(n+1) + β`; norm and order facts used by the
infinitary calculus; the parameter step `stepParam k = k² + 2k` and `F_bump_step`
(`F β (stepParam k) ≤ F α k` for `0 < β < α`, `N(β) ≤ k`, `1 ≤ k`).
-/

namespace PAIndep

namespace CNF

/-- `1 = ω^0`. -/
def one : CNF := term zero 0 zero

/-- Successor `α + 1`. -/
def succ : CNF → CNF
  | zero => one
  | term e n a => if e = zero then term zero (n + 1) zero else term e n (succ a)

/-- Finite ordinals. -/
def ofNat : ℕ → CNF
  | 0 => zero
  | n + 1 => term zero n zero

theorem lt_zero_iff_ne {e : CNF} : lt zero e ↔ e ≠ zero := by
  cases e <;> simp

theorem expLt_succ {a e : CNF} (h : ExpLt a e) (he : e ≠ zero) : ExpLt (succ a) e := by
  cases a with
  | zero => exact lt_zero_iff_ne.2 he
  | term f m b =>
    simp only [succ]
    split
    · exact lt_zero_iff_ne.2 he
    · exact h

theorem NF.succ : ∀ {α : CNF}, NF α → NF (succ α)
  | zero, _ => .cons .nil .nil trivial
  | term e n a, h => by
      simp only [CNF.succ]
      split
      · next he => exact .cons .nil .nil trivial
      · next he => exact .cons h.exp h.tail.succ (expLt_succ h.expLt he)

theorem lt_succ : ∀ α : CNF, lt α (succ α)
  | zero => trivial
  | term e n a => by
      simp only [succ]
      split
      · next he => subst he; exact .inr ⟨rfl, .inl (Nat.lt_succ_self n)⟩
      · exact .inr ⟨rfl, .inr ⟨rfl, lt_succ a⟩⟩

theorem succ_ne_zero : ∀ α : CNF, succ α ≠ zero
  | zero => by simp [succ, one]
  | term e n a => by simp only [succ]; split <;> simp

theorem isSucc_term_of_ne {e : CNF} {n : ℕ} {t : CNF} (ht : t ≠ zero) :
    isSucc (term e n t) = isSucc t := by
  cases t with
  | zero => exact absurd rfl ht
  | term e' n' a' => rfl

theorem isSucc_succ : ∀ {α : CNF}, NF α → isSucc (succ α) = true
  | zero, _ => rfl
  | term e n a, h => by
      simp only [succ]
      split
      · rfl
      · rw [isSucc_term_of_ne (succ_ne_zero a)]; exact isSucc_succ h.tail

theorem fund_succ (k : ℕ) : ∀ {α : CNF}, NF α → fund (succ α) k = α
  | zero, _ => rfl
  | term e n a, h => by
      simp only [succ]
      split
      · next he => subst he; rw [h.expLt.eq_zero_of_zero]; rfl
      · rw [fund_term_of_ne (succ_ne_zero a), fund_succ k h.tail]

theorem norm_succ_le : ∀ α : CNF, norm (succ α) ≤ norm α + 1
  | zero => by simp [succ, one, norm_term]
  | term e n a => by
      simp only [succ]
      split
      · simp only [norm_term, norm_zero]; omega
      · have := norm_succ_le a
        simp only [norm_term]; omega

theorem NF.ofNat : ∀ n, NF (CNF.ofNat n)
  | 0 => .nil
  | _ + 1 => .cons .nil .nil trivial

@[simp] theorem norm_ofNat : ∀ n, norm (ofNat n) = n
  | 0 => rfl
  | n + 1 => by simp [ofNat, norm_term]

theorem succ_ofNat : ∀ n, succ (ofNat n) = ofNat (n + 1)
  | 0 => rfl
  | n + 1 => by simp [ofNat, succ]

theorem lt_ofNat_iff {m n : ℕ} : lt (ofNat m) (ofNat n) ↔ m < n := by
  cases m <;> cases n <;> simp [ofNat, lt_term_term]

/-- `b < ω^μ` iff the leading exponent of `b` is below `μ`. -/
theorem lt_opow_iff {b μ : CNF} : lt b (term μ 0 zero) ↔ ExpLt b μ := by
  cases b with
  | zero => simp [ExpLt]
  | term f p c =>
    show (lt f μ ∨ (f = μ ∧ (p < 0 ∨ (p = 0 ∧ lt c zero)))) ↔ lt f μ
    constructor
    · rintro (h | ⟨-, h | ⟨-, h⟩⟩)
      · exact h
      · exact absurd h (Nat.not_lt_zero _)
      · exact absurd h (not_lt_zero _)
    · exact .inl

end CNF

namespace E0

open CNF

instance : LinearOrder E0 where
  le := fun a b => CNF.le a.1 b.1
  lt := fun a b => CNF.lt a.1 b.1
  le_refl a := CNF.le_refl a.1
  le_trans _ _ _ := CNF.le_trans
  le_antisymm a b h h' := by
    rcases h with h | h
    · exact absurd h (CNF.not_lt_iff_le.2 h')
    · exact Subtype.ext h
  le_total a b := by
    rcases CNF.lt_trichotomy a.1 b.1 with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h; exact ⟨.inl h, fun h' => CNF.le_iff_not_lt.1 h' h⟩
    · rintro ⟨h, h'⟩
      rcases h with h | h
      · exact h
      · exact absurd (.inr h.symm) h'
  toDecidableLE := fun a b => inferInstanceAs (Decidable (CNF.lt a.1 b.1 ∨ a.1 = b.1))

theorem zero_le' (a : E0) : (0 : E0) ≤ a := CNF.zero_le a.1

theorem pos_iff {a : E0} : 0 < a ↔ a.1 ≠ CNF.zero := by
  show CNF.lt CNF.zero a.1 ↔ _
  exact CNF.lt_zero_iff_ne

/-- The norm on `E0`. -/
def N (a : E0) : ℕ := a.1.norm

@[simp] theorem N_zero : N 0 = 0 := rfl

theorem N_max_le {a b : E0} {k : ℕ} (ha : N a ≤ k) (hb : N b ≤ k) : N (max a b) ≤ k := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

/-- Finite ordinals. -/
def ofNat (n : ℕ) : E0 := ⟨CNF.ofNat n, NF.ofNat n⟩

@[simp] theorem N_ofNat (n : ℕ) : N (ofNat n) = n := norm_ofNat n

theorem ofNat_lt_ofNat {m n : ℕ} : ofNat m < ofNat n ↔ m < n := lt_ofNat_iff

/-- Successor. -/
def succ (a : E0) : E0 := ⟨CNF.succ a.1, a.2.succ⟩

theorem lt_succ (a : E0) : a < succ a := CNF.lt_succ a.1

theorem succ_pos (a : E0) : 0 < succ a := pos_iff.2 (succ_ne_zero a.1)

theorem N_succ_le (a : E0) : N (succ a) ≤ N a + 1 := norm_succ_le a.1

theorem le_of_lt_succ {a b : E0} (h : b < succ a) : b ≤ a := by
  have := CNF.le_fund_of_isSucc 0 _ (succ a).2 (isSucc_succ a.2) b.1 b.2 h
  rwa [show CNF.fund (succ a).1 0 = a.1 from fund_succ 0 a.2] at this

theorem succ_le_of_lt {a b : E0} (h : a < b) : succ a ≤ b := by
  by_contra h'
  exact absurd (le_of_lt_succ (lt_of_not_ge h')) (not_le_of_gt h)

theorem lt_succ_iff {a b : E0} : b < succ a ↔ b ≤ a :=
  ⟨le_of_lt_succ, fun h => _root_.lt_of_le_of_lt h (lt_succ a)⟩

theorem succ_lt_succ {a b : E0} (h : a < b) : succ a < succ b :=
  _root_.lt_of_le_of_lt (succ_le_of_lt h) (lt_succ b)

theorem succ_ofNat (n : ℕ) : succ (ofNat n) = ofNat (n + 1) := Subtype.ext (CNF.succ_ofNat n)

/-- `α + d`. -/
def addNat (a : E0) : ℕ → E0
  | 0 => a
  | d + 1 => succ (addNat a d)

theorem le_addNat (a : E0) : ∀ d, a ≤ addNat a d
  | 0 => le_rfl
  | d + 1 => (le_addNat a d).trans (lt_succ _).le

theorem lt_addNat (a : E0) {d : ℕ} (hd : 0 < d) : a < addNat a d := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hd
  exact _root_.lt_of_le_of_lt (le_addNat a d) (by simpa [addNat] using lt_succ (addNat a d))

theorem N_addNat_le (a : E0) : ∀ d, N (addNat a d) ≤ N a + d
  | 0 => le_rfl
  | d + 1 => (N_succ_le _).trans (by have := N_addNat_le a d; omega)

theorem addNat_lt_addNat (a : E0) {d e : ℕ} (h : d < e) : addNat a d < addNat a e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (ih h).trans (lt_succ _)
    · exact lt_succ _

theorem addNat_pos (a : E0) {d : ℕ} (hd : 0 < d) : 0 < addNat a d :=
  _root_.lt_of_le_of_lt (zero_le' a) (lt_addNat a hd)

/-- `ω^μ`. -/
def opow (μ : E0) : E0 := ⟨term μ.1 0 CNF.zero, .cons μ.2 .nil trivial⟩

theorem N_opow (μ : E0) : N (opow μ) = max 1 (N μ) := by
  simp [N, opow, norm_term]

theorem opow_pos (μ : E0) : 0 < opow μ := pos_iff.2 (by simp [opow])

theorem opow_lt_opow {μ ν : E0} (h : μ < ν) : opow μ < opow ν := Or.inl h

theorem opow_le_opow {μ ν : E0} (h : μ ≤ ν) : opow μ ≤ opow ν := by
  rcases h with h | h
  · exact (opow_lt_opow h).le
  · exact le_of_eq (by rw [Subtype.ext h])

/-- `ω^μ·(n+1) + β` (a normal form when `β < ω^μ`). -/
def oterm (μ : E0) (n : ℕ) (β : E0) (hβ : β < opow μ) : E0 :=
  ⟨term μ.1 n β.1, .cons μ.2 β.2 (lt_opow_iff.1 hβ)⟩

theorem N_oterm (μ : E0) (n : ℕ) (β : E0) (hβ : β < opow μ) :
    N (oterm μ n β hβ) = max (n + 1) (max (N μ) (N β)) := rfl

theorem oterm_lt_opow {μ ν : E0} (h : μ < ν) (n : ℕ) (β : E0) (hβ : β < opow μ) :
    oterm μ n β hβ < opow ν := Or.inl h

theorem opow_le_oterm (μ : E0) (n : ℕ) (β : E0) (hβ : β < opow μ) : opow μ ≤ oterm μ n β hβ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases eq_or_ne β.1 CNF.zero with h | h
    · exact le_of_eq (Subtype.ext (by simp [opow, oterm, h]))
    · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, CNF.lt_zero_iff_ne.2 h⟩⟩)
  · exact Or.inl (Or.inr ⟨rfl, Or.inl hn⟩)

theorem oterm_lt_oterm_right (μ : E0) (n : ℕ) {β γ : E0} (hβ : β < opow μ) (hγ : γ < opow μ)
    (h : β < γ) : oterm μ n β hβ < oterm μ n γ hγ := Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩

theorem oterm_lt_oterm_coeff (μ : E0) {n m : ℕ} (β γ : E0) (hβ : β < opow μ) (hγ : γ < opow μ)
    (h : n < m) : oterm μ n β hβ < oterm μ m γ hγ := Or.inr ⟨rfl, Or.inl h⟩

theorem zero_lt_opow' (μ : E0) : (0 : E0) < opow μ := opow_pos μ

/-- `ω^μ·(n+1)`. -/
def omul (μ : E0) (n : ℕ) : E0 := oterm μ n 0 (opow_pos μ)

theorem N_omul (μ : E0) (n : ℕ) : N (omul μ n) = max (n + 1) (N μ) := by
  simp [omul, N_oterm]

/-- Iterated `ω`-powers `ω^(ω^(⋯α))` (`r` times). -/
def iterOpow : ℕ → E0 → E0
  | 0, a => a
  | r + 1, a => iterOpow r (opow a)

/-! ### `F` facts -/

theorem F_succ (a : E0) (x : ℕ) : F (succ a) x = (F a)^[x + 1] x := by
  rw [F_succ_eq (succ_ne_zero a.1) (isSucc_succ a.2)]
  rw [show (succ a).fund 0 = a from Subtype.ext (fund_succ 0 a.2)]

theorem F_zero (x : ℕ) : F 0 x = x + 1 := F_zero_eq rfl x

theorem iterate_add_one (j y : ℕ) : (fun z => z + 1)^[j] y = y + j := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih]; omega

theorem F_one (x : ℕ) : F (succ 0) x = 2 * x + 1 := by
  rw [F_succ]
  have : F 0 = fun z => z + 1 := funext F_zero
  rw [this, iterate_add_one]; omega

/-- The parameter step of the `bump` rule. -/
def stepParam (k : ℕ) : ℕ := k * k + 2 * k

theorem le_stepParam (k : ℕ) : k ≤ stepParam k := by unfold stepParam; nlinarith

theorem stepParam_mono {k k' : ℕ} (h : k ≤ k') : stepParam k ≤ stepParam k' := by
  unfold stepParam; nlinarith

theorem two_mul_add_one_le_F {β : E0} (hβ : 0 < β) {y : ℕ} (hy : 1 ≤ y) : 2 * y + 1 ≤ F β y := by
  rcases eq_or_lt_of_le (succ_le_of_lt hβ) with h | h
  · rw [← h, F_one]
  · rw [← F_one]
    exact F_le_of_lt h (by simp [succ, CNF.succ, one, norm_term]; omega)

/-- **Bump step**: `F β (stepParam k) ≤ F α k` for `0 < β < α`, `N(β) ≤ k`, `1 ≤ k`. -/
theorem F_bump_step {α β : E0} {k : ℕ} (hk : 1 ≤ k) (hβ0 : 0 < β) (h : β < α) (hn : N β ≤ k) :
    F β (stepParam k) ≤ F α k := by
  have hit : ∀ j, (k + 1) * 2 ^ j ≤ (F β)^[j] k + 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hge : k ≤ (F β)^[j] k := iter_ge (lt_F β) j k
      have := two_mul_add_one_le_F hβ0 (le_trans hk hge)
      rw [pow_succ]; nlinarith
  have h2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hsp : stepParam k ≤ (F β)^[k] k := by
    have := hit k
    unfold stepParam; nlinarith
  calc F β (stepParam k) ≤ F β ((F β)^[k] k) := F_mono β hsp
    _ = (F β)^[k + 1] k := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ F α k := F_step_iter k α β h hn

end E0

end PAIndep
