import QuiverMutation.PAIndep.Family
import Mathlib.Computability.Primrec.List

/-!
# The Hardy growth source

`docs/formalization-survey/mira2/BLUEPRINT.md`, §3 (source F) and §4 file 10.

The Hardy iteration `(α, x) ↦ (α - 1, x + 1)` (successor `α`), `(α[x], x)` (limit `α`) on ordinals below `ε₀`
reaches `0` from every start (well-foundedness); its final value is the Hardy function `H α x`, and
`H (ω^β) = F β` (`E0.H_opow`). The stage predicate "the iteration from `(τ_{n+1}, n)` has reached `0` after
`t` steps" (`τ_0 = 0`, `τ_{k+1} = ω^{τ_k}`) needs at least `F (τ_n) n - n` steps, which eventually exceeds
every `F α n`; it is primitive recursive on the codes of Cantor normal forms (`Growth.lean`, part 2).
This gives the growth source `hardySource` for the generic theorems of `Family.lean`.
-/

namespace PAIndep

open CNF

namespace E0

/-! ### The Hardy function -/

/-- The Hardy hierarchy: `H 0 x = x`, `H (α+1) x = H α (x+1)`, `H λ x = H λ[x] x`. -/
def H (α : E0) (x : ℕ) : ℕ :=
  if h : α.1 = CNF.zero then x
  else if α.1.isSucc then H (α.fund 0) (x + 1)
  else H (α.fund x) x
termination_by α
decreasing_by
  · exact fund_lt h 0
  · exact fund_lt h x

theorem H_zero_eq {α : E0} (h : α.1 = CNF.zero) (x : ℕ) : H α x = x := by
  rw [H]; simp [h]

theorem H_succ_eq {α : E0} (h0 : α.1 ≠ CNF.zero) (hs : α.1.isSucc = true) (x : ℕ) :
    H α x = H (α.fund 0) (x + 1) := by
  rw [H]; simp [h0, hs]

theorem H_limit_eq {α : E0} (h0 : α.1 ≠ CNF.zero) (hs : α.1.isSucc = false) (x : ℕ) :
    H α x = H (α.fund x) x := by
  rw [H]; simp [h0, hs]

/-- **Prefix law**: `H (ω^e·(n+1) + a) x = H (ω^e·(n+1)) (H a x)`. -/
theorem H_prefix {e : CNF} {n : ℕ} (a : E0) (h : NF (term e n a.1)) (x : ℕ) :
    H ⟨term e n a.1, h⟩ x = H ⟨term e n CNF.zero, .cons h.exp .nil trivial⟩ (H a x) := by
  induction a using E0.wf.induction generalizing x with
  | _ a ih =>
    by_cases ha : a.1 = CNF.zero
    · have : (⟨term e n a.1, h⟩ : E0) = ⟨term e n CNF.zero, .cons h.exp .nil trivial⟩ :=
        Subtype.ext (by simp [ha])
      rw [this, H_zero_eq ha]
    · have hne : (term e n a.1) ≠ CNF.zero := by simp
      have hfund : ∀ k, E0.fund ⟨term e n a.1, h⟩ k = ⟨term e n (a.fund k).1,
          .cons h.exp (a.fund k).2 (h.expLt.of_lt (fund_lt ha k))⟩ :=
        fun k => Subtype.ext (fund_term_of_ne ha k)
      cases hs : a.1.isSucc
      · have hs' : (term e n a.1).isSucc = false := by rw [isSucc_term_of_ne ha]; exact hs
        rw [H_limit_eq hne hs', hfund, ih _ (fund_lt ha x), ← H_limit_eq ha hs]
      · have hs' : (term e n a.1).isSucc = true := by rw [isSucc_term_of_ne ha]; exact hs
        rw [H_succ_eq hne hs', hfund, ih _ (fund_lt ha 0), ← H_succ_eq ha hs]

/-- **Coefficient law**: `H (ω^e·(n+2)) x = H (ω^e·(n+1)) (H (ω^e) x)`. -/
theorem H_coeff {e : CNF} (he : NF e) (n x : ℕ) :
    H ⟨term e (n + 1) CNF.zero, .cons he .nil trivial⟩ x =
      H ⟨term e n CNF.zero, .cons he .nil trivial⟩ (H ⟨term e 0 CNF.zero, .cons he .nil trivial⟩ x) := by
  by_cases he0 : e = CNF.zero
  · subst he0
    have h1 : H ⟨term CNF.zero 0 CNF.zero, .cons .nil .nil trivial⟩ x = x + 1 := by
      rw [H_succ_eq (by simp) rfl]; exact H_zero_eq rfl _
    rw [h1, H_succ_eq (by simp) rfl]; rfl
  · have hs : (term e (n + 1) CNF.zero).isSucc = false := by simp [isSucc, he0]
    have hs0 : (term e 0 CNF.zero).isSucc = false := by simp [isSucc, he0]
    have hW : NF (wfun e x) := he.wfun x
    have hWne : wfun e x ≠ CNF.zero := by
      cases e with
      | zero => exact absurd rfl he0
      | term f p b => simp only [wfun]; split <;> simp
    have hWlt : ExpLt (wfun e x) e := by
      cases e with
      | zero => exact absurd rfl he0
      | term f p b => simp only [wfun]; split <;> exact CNF.fund_lt he (by simp) x
    rw [H_limit_eq (by simp) hs, H_limit_eq (α := ⟨term e 0 CNF.zero, _⟩) (by simp) hs0]
    have e1 : E0.fund ⟨term e (n + 1) CNF.zero, .cons he .nil trivial⟩ x =
        ⟨term e n (wfun e x), .cons he hW hWlt⟩ := Subtype.ext (fund_opow_succ e n x)
    have e2 : E0.fund ⟨term e 0 CNF.zero, .cons he .nil trivial⟩ x = ⟨wfun e x, hW⟩ :=
      Subtype.ext (fund_opow_zero e x)
    rw [e1, e2]
    exact H_prefix ⟨wfun e x, hW⟩ (.cons he hW hWlt) x

/-- `H (ω^e·(n+1)) = (H ω^e)^[n+1]`. -/
theorem H_mul {e : CNF} (he : NF e) : ∀ (n x : ℕ),
    H ⟨term e n CNF.zero, .cons he .nil trivial⟩ x = (H ⟨term e 0 CNF.zero, .cons he .nil trivial⟩)^[n + 1] x
  | 0, x => rfl
  | n + 1, x => by
      simp only [H_coeff he n x, H_mul he n, Function.iterate_succ_apply]

/-- **`H (ω^β) = F β`.** -/
theorem H_opow (β : E0) : ∀ x, H (opow β) x = F β x := by
  induction β using E0.wf.induction with
  | _ β ih =>
    intro x
    by_cases hβ : β.1 = CNF.zero
    · have : opow β = succ 0 := Subtype.ext (by simp [opow, succ, CNF.succ, one, hβ])
      rw [this, F_zero_eq hβ, H_succ_eq (succ_ne_zero _) (isSucc_succ NF.nil)]
      rw [show (succ (0 : E0)).fund 0 = 0 from Subtype.ext (fund_succ 0 NF.nil), H_zero_eq rfl]
    · have hs0 : (opow β).1.isSucc = false := by
        show (term β.1 0 CNF.zero).isSucc = false
        simp [isSucc, hβ]
      rw [H_limit_eq (by simp [opow]) hs0]
      have hf : (opow β).fund x = ⟨wfun β.1 x, β.2.wfun x⟩ := Subtype.ext (fund_opow_zero β.1 x)
      rw [hf]
      obtain ⟨b, hb⟩ := β
      cases b with
      | zero => exact absurd rfl hβ
      | term f p c =>
        cases hsb : (term f p c).isSucc
        · -- limit exponent: `ω^β[x] = ω^{β[x]}`
          have hw : (⟨wfun (term f p c) x, hb.wfun x⟩ : E0) = opow (E0.fund ⟨term f p c, hb⟩ x) :=
            Subtype.ext (by simp [wfun, hsb, opow, fund])
          rw [hw, ih _ (fund_lt hβ x), F_limit_eq hβ hsb]
        · -- successor exponent: `ω^β[x] = ω^{β-1}·(x+1)`
          have hp : E0.fund ⟨term f p c, hb⟩ x = E0.fund ⟨term f p c, hb⟩ 0 :=
            Subtype.ext (fund_isSucc_indep _ hsb x 0)
          have hw : (⟨wfun (term f p c) x, hb.wfun x⟩ : E0) =
              ⟨term (CNF.fund (term f p c) 0) x CNF.zero, .cons (hb.fund 0) .nil trivial⟩ := by
            apply Subtype.ext
            simp only [wfun, hsb, if_true]
            rw [fund_isSucc_indep _ hsb x 0]
          rw [hw, H_mul (hb.fund 0) x x, F_succ_eq hβ hsb]
          have hfun : H ⟨term (CNF.fund (term f p c) 0) 0 CNF.zero, .cons (hb.fund 0) .nil trivial⟩ =
              F (E0.fund ⟨term f p c, hb⟩ 0) := by
            funext y
            exact ih _ (fund_lt hβ 0) y
          rw [hfun]

/-! ### The Hardy iteration -/

/-- One step of the Hardy iteration. -/
def hstep (p : E0 × ℕ) : E0 × ℕ :=
  if p.1.1 = CNF.zero then p else if p.1.1.isSucc then (p.1.fund 0, p.2 + 1) else (p.1.fund p.2, p.2)

theorem eq_zero_iff {α : E0} : α = 0 ↔ α.1 = CNF.zero :=
  ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- Reaching `0` within `t` steps forces `H α x ≤ x + t`. -/
theorem H_le_of_iter (α : E0) : ∀ x t, (hstep^[t] (α, x)).1 = 0 → H α x ≤ x + t := by
  induction α using E0.wf.induction with
  | _ α ih =>
    intro x t ht
    by_cases h0 : α.1 = CNF.zero
    · rw [H_zero_eq h0]; omega
    · cases t with
      | zero => exact absurd (eq_zero_iff.1 ht) h0
      | succ t =>
        rw [Function.iterate_succ_apply] at ht
        cases hs : α.1.isSucc
        · have hstp : hstep (α, x) = (α.fund x, x) := by simp [hstep, h0, hs]
          rw [hstp] at ht
          rw [H_limit_eq h0 hs]
          have := ih _ (fund_lt h0 x) x t ht
          omega
        · have hstp : hstep (α, x) = (α.fund 0, x + 1) := by simp [hstep, h0, hs]
          rw [hstp] at ht
          rw [H_succ_eq h0 hs]
          have := ih _ (fund_lt h0 0) (x + 1) t ht
          omega

/-- The iteration reaches `0`. -/
theorem iter_reaches (α : E0) : ∀ x, ∃ t, (hstep^[t] (α, x)).1 = 0 := by
  induction α using E0.wf.induction with
  | _ α ih =>
    intro x
    by_cases h0 : α.1 = CNF.zero
    · exact ⟨0, eq_zero_iff.2 h0⟩
    · cases hs : α.1.isSucc
      · obtain ⟨t, ht⟩ := ih _ (fund_lt h0 x) x
        refine ⟨t + 1, ?_⟩
        rw [Function.iterate_succ_apply, show hstep (α, x) = (α.fund x, x) by simp [hstep, h0, hs]]
        exact ht
      · obtain ⟨t, ht⟩ := ih _ (fund_lt h0 0) (x + 1)
        refine ⟨t + 1, ?_⟩
        rw [Function.iterate_succ_apply, show hstep (α, x) = (α.fund 0, x + 1) by simp [hstep, h0, hs]]
        exact ht

/-! ### Towers and domination -/

/-- `τ_0 = 0`, `τ_{k+1} = ω^{τ_k}`. -/
def tau : ℕ → E0
  | 0 => 0
  | k + 1 => opow (tau k)

theorem exists_lt_tau : ∀ (c : CNF) (hc : NF c), ∃ m, (⟨c, hc⟩ : E0) < tau m
  | CNF.zero, _ => ⟨1, opow_pos 0⟩
  | term e n a, hc => by
      obtain ⟨m, hm⟩ := exists_lt_tau e hc.exp
      exact ⟨m + 1, Or.inl hm⟩

theorem tau_lt_succ : ∀ k, tau k < tau (k + 1)
  | 0 => opow_pos 0
  | k + 1 => opow_lt_opow (tau_lt_succ k)

theorem tau_mono {m n : ℕ} (h : m ≤ n) : tau m ≤ tau n := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (Nat.lt_succ_iff.1 h')).trans (tau_lt_succ n).le
    · rw [h']

theorem tau_limit (k : ℕ) : (tau (k + 2)).1 ≠ CNF.zero ∧ (tau (k + 2)).1.isSucc = false := by
  refine ⟨by simp [tau, opow], ?_⟩
  show (term (tau (k + 1)).1 0 CNF.zero).isSucc = false
  simp [isSucc, tau, opow]

theorem succ_lt_of_limit {β γ : E0} (h : β < γ) (hγ : γ.1.isSucc = false) : succ β < γ := by
  rcases lt_or_eq_of_le (succ_le_of_lt h) with h' | h'
  · exact h'
  · have hs : (succ β).1.isSucc = true := isSucc_succ β.2
    rw [h', hγ] at hs; exact absurd hs (by simp)

/-- **Domination**: the iteration from `(τ_{n+1}, n)` is infinitely often longer than `F α n`. -/
theorem iter_dominates (α : E0) (K : ℕ) :
    ∃ n, K ≤ n ∧ ∀ t, t ≤ F α n → (hstep^[t] (tau (n + 1), n)).1 ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_lt_tau α.1 α.2
  let n := max K (max (m + 2) (N α + 3))
  have hK : K ≤ n := le_max_left _ _
  have hmn : m + 2 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hNn : N α + 3 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n, hK, fun t ht hz => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hlim := tau_limit k
  have hα : α < tau n := _root_.lt_of_lt_of_le hm (tau_mono (by omega))
  have h1 : succ α < tau n := succ_lt_of_limit hα (by rw [hk]; exact hlim.2)
  have h2 : succ (succ α) < tau n := succ_lt_of_limit h1 (by rw [hk]; exact hlim.2)
  have hN2 : N (succ (succ α)) ≤ n := by
    have := N_succ_le (succ α); have := N_succ_le α; omega
  have hF : F (succ (succ α)) n ≤ F (tau n) n := F_le_of_lt h2 hN2
  have hA : F α n ≤ F (succ α) n := by rw [F_succ]; exact le_iter_succ (lt_F α) n n
  have hB : 2 * F (succ α) n + 1 ≤ F (succ (succ α)) n := by
    rw [F_succ (succ α) n]
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [show n + 1 = n' + 1 + 1 by omega, Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine (two_mul_add_one_le_F (succ_pos α) (by have := lt_F (succ α) n; omega)).trans ?_
    exact iter_ge (lt_F _) n' _
  have hC : n < F α n := lt_F α n
  have hH := H_le_of_iter (tau (n + 1)) n t hz
  rw [show tau (n + 1) = opow (tau n) from rfl, H_opow] at hH
  omega

end E0

/-! ### Codes of Cantor normal forms -/

namespace CNF

/-- Codes: `0 ↦ 0`, `ω^e·(n+1) + a ↦ pair (code e) (pair n (code a)) + 1`. -/
def enc : CNF → ℕ
  | zero => 0
  | term e n a => Nat.pair (enc e) (Nat.pair n (enc a)) + 1

/-- Decoding: exponent, coefficient, tail. -/
def dE (c : ℕ) : ℕ := (c - 1).unpair.1
def dN (c : ℕ) : ℕ := (c - 1).unpair.2.unpair.1
def dA (c : ℕ) : ℕ := (c - 1).unpair.2.unpair.2

theorem dE_lt {c : ℕ} (h : c ≠ 0) : dE c < c :=
  Nat.lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)

theorem dA_lt {c : ℕ} (h : c ≠ 0) : dA c < c :=
  Nat.lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _)) (by omega)

theorem enc_term_ne_zero (e : CNF) (n : ℕ) (a : CNF) : enc (term e n a) ≠ 0 := by simp [enc]
@[simp] theorem enc_zero : enc zero = 0 := rfl

@[simp] theorem dE_enc (e : CNF) (n : ℕ) (a : CNF) : dE (enc (term e n a)) = enc e := by
  simp [dE, enc, Nat.unpair_pair]
@[simp] theorem dN_enc (e : CNF) (n : ℕ) (a : CNF) : dN (enc (term e n a)) = n := by
  simp [dN, enc, Nat.unpair_pair]
@[simp] theorem dA_enc (e : CNF) (n : ℕ) (a : CNF) : dA (enc (term e n a)) = enc a := by
  simp [dA, enc, Nat.unpair_pair]

theorem enc_eq_zero {c : CNF} : enc c = 0 ↔ c = zero := by
  cases c <;> simp [enc]

/-- `isSucc` on codes. -/
def isSuccC (c : ℕ) : Bool :=
  if h : c = 0 then false else if dA c = 0 then (dE c == 0) else isSuccC (dA c)
termination_by c
decreasing_by exact dA_lt h

/-- `fund` on codes. -/
def fundC (k c : ℕ) : ℕ :=
  if h : c = 0 then 0 else
  if hA : dA c = 0 then
    if dE c = 0 then (if dN c = 0 then 0 else Nat.pair 0 (Nat.pair (dN c - 1) 0) + 1)
    else
      if dN c = 0 then Nat.pair (fundC k (dE c)) (Nat.pair (if isSuccC (dE c) then k else 0) 0) + 1
      else Nat.pair (dE c) (Nat.pair (dN c - 1)
        (Nat.pair (fundC k (dE c)) (Nat.pair (if isSuccC (dE c) then k else 0) 0) + 1)) + 1
  else Nat.pair (dE c) (Nat.pair (dN c) (fundC k (dA c))) + 1
termination_by c
decreasing_by
  all_goals first | exact dE_lt h | exact dA_lt h

theorem isSuccC_enc : ∀ c : CNF, isSuccC (enc c) = isSucc c
  | zero => by rw [isSuccC]; simp [isSucc]
  | term e n zero => by
      rw [isSuccC, dif_neg (enc_term_ne_zero _ _ _), dA_enc, enc_zero, if_pos rfl, dE_enc]
      cases e <;> simp [enc, isSucc]
  | term e n (term e' n' a') => by
      rw [isSuccC, dif_neg (enc_term_ne_zero _ _ _), dA_enc, if_neg (enc_term_ne_zero _ _ _),
        isSuccC_enc (term e' n' a')]
      rfl

theorem fundC_enc (k : ℕ) : ∀ c : CNF, fundC k (enc c) = enc (fund c k)
  | zero => by rw [fundC]; simp
  | term e n (term e' n' a') => by
      rw [fundC, dif_neg (enc_term_ne_zero _ _ _), dA_enc, dif_neg (enc_term_ne_zero _ _ _), dE_enc, dN_enc,
        fundC_enc k (term e' n' a')]
      rfl
  | term zero 0 zero => by
      rw [fundC, dif_neg (enc_term_ne_zero _ _ _), dA_enc, enc_zero, dif_pos rfl, dE_enc, enc_zero,
        if_pos rfl, dN_enc, if_pos rfl]
      rfl
  | term zero (m + 1) zero => by
      rw [fundC, dif_neg (enc_term_ne_zero _ _ _), dA_enc, enc_zero, dif_pos rfl, dE_enc, enc_zero,
        if_pos rfl, dN_enc, if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      rfl
  | term (term f p b) n zero => by
      rw [fundC, dif_neg (enc_term_ne_zero _ _ _), dA_enc, enc_zero, dif_pos rfl, dE_enc,
        if_neg (enc_term_ne_zero _ _ _), dN_enc, fundC_enc k (term f p b), isSuccC_enc]
      cases n with
      | zero =>
        rw [if_pos rfl]
        simp only [fund]
        split <;> simp_all [enc]
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]
        simp only [fund]
        split <;> simp_all [enc]

end CNF

/-! ### Primitive recursiveness on codes -/

namespace CNF

theorem getD_range_map {σ : Type*} (f : ℕ → σ) {c i : ℕ} (h : i < c) (d : σ) :
    ((List.range c).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem primrec_dE : Primrec dE :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
theorem primrec_dN : Primrec dN :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))))
theorem primrec_dA : Primrec dA :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))))

/-- One course-of-values step of `isSuccC`. -/
def isSuccBody (L : List Bool) : Bool :=
  bif L.length == 0 then false else
  bif dA L.length == 0 then (dE L.length == 0) else L.getD (dA L.length) false

theorem beq_false_of_ne' {a b : ℕ} (h : a ≠ b) : (a == b) = false := by simp [h]

theorem isSuccBody_eq (c : ℕ) : isSuccBody ((List.range c).map isSuccC) = isSuccC c := by
  rw [isSuccC]
  simp only [isSuccBody, List.length_map, List.length_range]
  by_cases h : c = 0
  · subst h; rfl
  · rw [dif_neg h, beq_false_of_ne' h, cond_false]
    by_cases hA : dA c = 0
    · rw [if_pos hA, show (dA c == 0) = true by simp [hA], cond_true]
    · rw [if_neg hA, beq_false_of_ne' hA, cond_false, getD_range_map _ (dA_lt h)]

theorem primrec_isSuccC : Primrec isSuccC := by
  have hlen : Primrec (List.length : List Bool → ℕ) := Primrec.list_length
  have hbody : Primrec isSuccBody := by
    refine Primrec.cond (Primrec.beq.comp hlen (Primrec.const 0)) (Primrec.const false) ?_
    refine Primrec.cond (Primrec.beq.comp (primrec_dA.comp hlen) (Primrec.const 0))
      (Primrec.beq.comp (primrec_dE.comp hlen) (Primrec.const 0)) ?_
    exact (Primrec.list_getD false).comp Primrec.id (primrec_dA.comp hlen)
  have h2 : Primrec₂ fun (_ : Unit) (c : ℕ) => isSuccC c :=
    Primrec.nat_strong_rec (fun (_ : Unit) c => isSuccC c)
      (g := fun _ L => some (isSuccBody L)) (Primrec.option_some.comp (hbody.comp Primrec.snd))
      (fun _ c => congrArg some (isSuccBody_eq c))
  exact h2.comp (Primrec.const ()) Primrec.id

/-- One course-of-values step of `fundC k`. -/
def fundBody (k : ℕ) (L : List ℕ) : ℕ :=
  let c := L.length
  let W := Nat.pair (L.getD (dE c) 0) (Nat.pair (bif isSuccC (dE c) then k else 0) 0) + 1
  bif c == 0 then 0 else
  bif dA c == 0 then
    (bif dE c == 0 then (bif dN c == 0 then 0 else Nat.pair 0 (Nat.pair (dN c - 1) 0) + 1)
     else bif dN c == 0 then W else Nat.pair (dE c) (Nat.pair (dN c - 1) W) + 1)
  else Nat.pair (dE c) (Nat.pair (dN c) (L.getD (dA c) 0)) + 1

theorem fundBody_eq (k c : ℕ) : fundBody k ((List.range c).map (fundC k)) = fundC k c := by
  rw [fundC]
  simp only [fundBody, List.length_map, List.length_range]
  by_cases h : c = 0
  · subst h; rfl
  · rw [dif_neg h, beq_false_of_ne' h, cond_false, getD_range_map _ (dE_lt h), getD_range_map _ (dA_lt h)]
    by_cases hA : dA c = 0
    · rw [dif_pos hA, show (dA c == 0) = true by simp [hA], cond_true]
      by_cases he : dE c = 0
      · rw [if_pos he, show (dE c == 0) = true by simp [he], cond_true]
        by_cases hn : dN c = 0
        · rw [if_pos hn, show (dN c == 0) = true by simp [hn], cond_true]
        · rw [if_neg hn, beq_false_of_ne' hn, cond_false]
      · rw [if_neg he, beq_false_of_ne' he, cond_false]
        have hk : (bif isSuccC (dE c) then k else 0) = if isSuccC (dE c) then k else 0 := by
          cases isSuccC (dE c) <;> rfl
        rw [hk]
        by_cases hn : dN c = 0
        · rw [if_pos hn, show (dN c == 0) = true by simp [hn], cond_true]
        · rw [if_neg hn, beq_false_of_ne' hn, cond_false]
    · rw [dif_neg hA, beq_false_of_ne' hA, cond_false]

theorem primrec_fundC : Primrec₂ fundC := by
  have hlen : Primrec fun p : ℕ × List ℕ => p.2.length := Primrec.list_length.comp Primrec.snd
  have hdE : Primrec fun p : ℕ × List ℕ => dE p.2.length := primrec_dE.comp hlen
  have hdN : Primrec fun p : ℕ × List ℕ => dN p.2.length := primrec_dN.comp hlen
  have hdA : Primrec fun p : ℕ × List ℕ => dA p.2.length := primrec_dA.comp hlen
  have hsucc : ∀ {f : ℕ × List ℕ → ℕ}, Primrec f → Primrec fun p => f p + 1 :=
    fun hf => Primrec.succ.comp hf
  have hpair : ∀ {f g : ℕ × List ℕ → ℕ}, Primrec f → Primrec g → Primrec fun p => Nat.pair (f p) (g p) :=
    fun hf hg => Primrec₂.natPair.comp hf hg
  have hW : Primrec fun p : ℕ × List ℕ =>
      Nat.pair (p.2.getD (dE p.2.length) 0) (Nat.pair (bif isSuccC (dE p.2.length) then p.1 else 0) 0) + 1 :=
    hsucc (hpair ((Primrec.list_getD 0).comp Primrec.snd hdE)
      (hpair (Primrec.cond (primrec_isSuccC.comp hdE) Primrec.fst (Primrec.const 0)) (Primrec.const 0)))
  have hbody : Primrec fun p : ℕ × List ℕ => fundBody p.1 p.2 := by
    refine Primrec.cond (Primrec.beq.comp hlen (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.cond (Primrec.beq.comp hdA (Primrec.const 0)) ?_ ?_
    · refine Primrec.cond (Primrec.beq.comp hdE (Primrec.const 0)) ?_ ?_
      · exact Primrec.cond (Primrec.beq.comp hdN (Primrec.const 0)) (Primrec.const 0)
          (hsucc (hpair (Primrec.const 0) (hpair (Primrec.nat_sub.comp hdN (Primrec.const 1))
            (Primrec.const 0))))
      · exact Primrec.cond (Primrec.beq.comp hdN (Primrec.const 0)) hW
          (hsucc (hpair hdE (hpair (Primrec.nat_sub.comp hdN (Primrec.const 1)) hW)))
    · exact hsucc (hpair hdE (hpair hdN ((Primrec.list_getD 0).comp Primrec.snd hdA)))
  exact Primrec.nat_strong_rec fundC (g := fun k L => some (fundBody k L))
    (Primrec.option_some.comp hbody) (fun k c => congrArg some (fundBody_eq k c))

/-- One Hardy step on codes. -/
def hstepC (p : ℕ × ℕ) : ℕ × ℕ :=
  bif p.1 == 0 then p else bif isSuccC p.1 then (fundC 0 p.1, p.2 + 1) else (fundC p.2 p.1, p.2)

theorem primrec_hstepC : Primrec hstepC := by
  refine Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 0)) Primrec.id ?_
  refine Primrec.cond (primrec_isSuccC.comp Primrec.fst) ?_ ?_
  · exact (primrec_fundC.comp (Primrec.const 0) Primrec.fst).pair (Primrec.succ.comp Primrec.snd)
  · exact (primrec_fundC.comp Primrec.snd Primrec.fst).pair Primrec.snd

/-- Codes of the towers `τ_k`. -/
def tauC (k : ℕ) : ℕ := (fun c => Nat.pair c 0 + 1)^[k] 0

/-- The stage predicate on codes. -/
def stageC (n t : ℕ) : Bool := (hstepC^[t] (tauC (n + 1), n)).1 == 0

theorem primrec_stageC : Primrec₂ stageC := by
  have htau : Primrec tauC :=
    Primrec.nat_iterate Primrec.id (Primrec.const 0)
      (Primrec.succ.comp (Primrec₂.natPair.comp Primrec.snd (Primrec.const 0)))
  have hit : Primrec fun p : ℕ × ℕ => hstepC^[p.2] (tauC (p.1 + 1), p.1) :=
    Primrec.nat_iterate Primrec.snd ((htau.comp (Primrec.succ.comp Primrec.fst)).pair Primrec.fst)
      (primrec_hstepC.comp Primrec.snd)
  exact Primrec.beq.comp (Primrec.fst.comp hit) (Primrec.const 0)

end CNF

namespace E0

open CNF

theorem hstepC_enc (α : E0) (x : ℕ) :
    hstepC (enc α.1, x) = (enc (hstep (α, x)).1.1, (hstep (α, x)).2) := by
  by_cases h0 : α.1 = CNF.zero
  · simp [hstepC, hstep, h0]
  · have hne : enc α.1 ≠ 0 := fun h => h0 (enc_eq_zero.1 h)
    cases hs : α.1.isSucc
    · simp [hstepC, hstep, h0, beq_false_of_ne' hne, hs, isSuccC_enc, fundC_enc, fund]
    · simp [hstepC, hstep, h0, beq_false_of_ne' hne, hs, isSuccC_enc, fundC_enc, fund]

theorem iterC_enc (t : ℕ) : ∀ (α : E0) (x : ℕ),
    hstepC^[t] (enc α.1, x) = (enc (hstep^[t] (α, x)).1.1, (hstep^[t] (α, x)).2) := by
  induction t with
  | zero => intro α x; rfl
  | succ t ih =>
    intro α x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstepC_enc]
    exact ih _ _

theorem tauC_eq (k : ℕ) : tauC k = enc (tau k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (fun c => Nat.pair c 0 + 1)^[k + 1] 0 = _
    rw [Function.iterate_succ_apply']
    show Nat.pair (tauC k) 0 + 1 = _
    rw [ih]
    show _ = Nat.pair (enc (tau k).1) (Nat.pair 0 (enc CNF.zero)) + 1
    simp [Nat.pair]

theorem stageC_iff (n t : ℕ) : stageC n t = true ↔ (hstep^[t] (tau (n + 1), n)).1 = 0 := by
  rw [stageC, tauC_eq, iterC_enc]
  simp [eq_zero_iff, enc_eq_zero]

end E0

open E0 CNF in
/-- **The Hardy growth source** (`stage n t`: the Hardy iteration from `(τ_{n+1}, n)` has reached `0`). -/
def hardySource : GrowthSource where
  stage := stageC
  computable := primrec_stageC.to_comp
  total n := by
    obtain ⟨t, ht⟩ := iter_reaches (tau (n + 1)) n
    exact ⟨t, (stageC_iff n t).2 ht⟩
  dominates α K := by
    obtain ⟨n, hn, h⟩ := iter_dominates α K
    refine ⟨n, hn, fun t ht => ?_⟩
    cases hs : stageC n t
    · rfl
    · exact absurd ((stageC_iff n t).1 hs) (h t ht)

end PAIndep
