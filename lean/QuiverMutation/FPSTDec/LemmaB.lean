import Mathlib

/-!
# Lemma B: the Brieskorn polynomial of `x^a + y^b` determines `{a, b}`

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §3; FPC's `docs/formalization-survey/fpst/DECIDABILITY-NOTE.md`
§4 (Lemma B).

For `a, b ≥ 1` with `d = gcd a b`, `L = lcm a b`, the characteristic polynomial of the monodromy of `x^a + y^b`
(Brieskorn–Milnor) is `Δ_{a,b}(t) = (t^L - 1)^d (t - 1) / ((t^a - 1)(t^b - 1))`. We work with the
division-free identity `P · (1 - t^a)(1 - t^b) = (1 - t^L)^d (1 - t)` (`IsBrieskorn a b P`; this pins `P` down
up to nothing, since `ℤ[t]` is a domain, and `P = ± Δ_{a,b}`).

* `oneSub M = ∏_{m ∈ M} (1 - t^m)` for a multiset `M` of positive integers; **`oneSub_inj`**: `M` is determined by
  `oneSub M` (compare the coefficient of `t^{m₀}`, `m₀` the least element; an elementary replacement for unique
  factorization into cyclotomic polynomials).
* **`lemmaB`**: if `a, b, a', b' ≥ 2` and `P` satisfies both `IsBrieskorn a b P` and `IsBrieskorn a' b' P`, then
  `{a, b} = {a', b'}`. (Proof: the exponent multisets `d·{L} + {a', b'}` and `d'·{L'} + {a, b}` agree; a count
  argument at `max L L'` gives `L = L'`, then cancel.)
-/

namespace QuiverMutation.FPSTDec

open Polynomial

/-- `∏_{m ∈ M} (1 - t^m)`. -/
noncomputable def oneSub (M : Multiset ℕ) : ℤ[X] := (M.map fun m => (1 - X ^ m : ℤ[X])).prod

lemma oneSub_zero : oneSub 0 = 1 := by simp [oneSub]

lemma oneSub_cons (m : ℕ) (M : Multiset ℕ) : oneSub (m ::ₘ M) = (1 - X ^ m) * oneSub M := by
  simp [oneSub]

lemma oneSub_add (M M' : Multiset ℕ) : oneSub (M + M') = oneSub M * oneSub M' := by
  simp [oneSub, Multiset.map_add, Multiset.prod_add]

lemma oneSub_replicate (d m : ℕ) : oneSub (Multiset.replicate d m) = (1 - X ^ m) ^ d := by
  simp [oneSub, Multiset.map_replicate, Multiset.prod_replicate]

lemma oneSub_pair (a b : ℕ) : oneSub {a, b} = (1 - X ^ a) * (1 - X ^ b) := by
  simp [oneSub]

lemma oneSub_coeff_zero (M : Multiset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) : (oneSub M).coeff 0 = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [oneSub]
  | cons m M ih =>
    have hm := hM m (Multiset.mem_cons_self _ _)
    rw [oneSub_cons, sub_mul, one_mul, coeff_sub, ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx)),
      coeff_X_pow_mul', if_neg (by omega)]
    simp

/-- If every element of `M` is `≥ m₀ ≥ 1`, the coefficient of `t^{m₀}` in `∏ (1 - t^m)` is `-count m₀ M`. -/
lemma oneSub_coeff_min (m₀ : ℕ) (h0 : 1 ≤ m₀) (M : Multiset ℕ) (hM : ∀ m ∈ M, m₀ ≤ m) :
    (oneSub M).coeff m₀ = -(M.count m₀ : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp [oneSub, coeff_one]; omega
  | cons m M ih =>
    have hm := hM m (Multiset.mem_cons_self _ _)
    have hM' : ∀ x ∈ M, m₀ ≤ x := fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    rw [oneSub_cons, sub_mul, one_mul, coeff_sub, ih hM', coeff_X_pow_mul']
    by_cases hmm : m = m₀
    · subst hmm
      rw [if_pos le_rfl, Nat.sub_self, oneSub_coeff_zero M (fun x hx => le_trans h0 (hM' x hx)),
        Multiset.count_cons_self]
      push_cast; ring
    · rw [if_neg (by omega), Multiset.count_cons_of_ne (Ne.symm hmm)]; ring

lemma oneSub_ne_zero (M : Multiset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) : oneSub M ≠ 0 := by
  intro h
  have := oneSub_coeff_zero M hM
  rw [h, coeff_zero] at this
  exact zero_ne_one this

/-- **Exponent uniqueness.** A multiset of positive integers is determined by `∏_{m ∈ M} (1 - t^m)`. -/
theorem oneSub_inj : ∀ (n : ℕ) (M M' : Multiset ℕ), M.card + M'.card ≤ n → (∀ m ∈ M, 1 ≤ m) →
    (∀ m ∈ M', 1 ≤ m) → oneSub M = oneSub M' → M = M'
  | 0, M, M', hn, _, _, _ => by
    have h1 : M = 0 := Multiset.card_eq_zero.mp (by omega)
    have h2 : M' = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [h1, h2]
  | n + 1, M, M', hn, hM, hM', h => by
    by_cases he : M + M' = 0
    · rw [add_eq_zero] at he; rw [he.1, he.2]
    -- the least element of `M + M'`
    obtain ⟨m₀, hm₀, hmin⟩ : ∃ m₀ ∈ M + M', ∀ x ∈ M + M', m₀ ≤ x := by
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero he
      classical
      refine ⟨(M + M').toFinset.min' ⟨y, Multiset.mem_toFinset.mpr hy⟩,
        Multiset.mem_toFinset.mp (Finset.min'_mem _ _), fun x hx => Finset.min'_le _ _ ?_⟩
      exact Multiset.mem_toFinset.mpr hx
    have hpos : 1 ≤ m₀ := by
      rcases Multiset.mem_add.mp hm₀ with h1 | h1
      · exact hM _ h1
      · exact hM' _ h1
    have hA : ∀ x ∈ M, m₀ ≤ x := fun x hx => hmin x (Multiset.mem_add.mpr (Or.inl hx))
    have hB : ∀ x ∈ M', m₀ ≤ x := fun x hx => hmin x (Multiset.mem_add.mpr (Or.inr hx))
    have hc := congrArg (fun P => P.coeff m₀) h
    simp only [oneSub_coeff_min m₀ hpos M hA, oneSub_coeff_min m₀ hpos M' hB, neg_inj, Nat.cast_inj] at hc
    have hin : m₀ ∈ M ∧ m₀ ∈ M' := by
      rcases Multiset.mem_add.mp hm₀ with h1 | h1
      · exact ⟨h1, Multiset.count_pos.mp (hc ▸ Multiset.count_pos.mpr h1)⟩
      · exact ⟨Multiset.count_pos.mp (hc.symm ▸ Multiset.count_pos.mpr h1), h1⟩
    obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem hin.1
    obtain ⟨M₁', rfl⟩ := Multiset.exists_cons_of_mem hin.2
    rw [oneSub_cons, oneSub_cons] at h
    have hne : (1 - X ^ m₀ : ℤ[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun P => P.coeff 0) h0
      simp only [coeff_sub, coeff_one, coeff_X_pow, if_true] at this
      rw [if_neg (by omega)] at this
      simp at this
    have h' := mul_left_cancel₀ hne h
    rw [oneSub_inj n M₁ M₁' (by simp at hn; omega) (fun x hx => hM x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hM' x (Multiset.mem_cons_of_mem hx)) h']

/-- `P · (1 - t^a)(1 - t^b) = (1 - t^L)^d (1 - t)` with `d = gcd a b`, `L = lcm a b`: `P = ± Δ_{a,b}`, the
characteristic polynomial of the monodromy of `x^a + y^b`. -/
def IsBrieskorn (a b : ℕ) (P : ℤ[X]) : Prop :=
  P * ((1 - X ^ a) * (1 - X ^ b)) = (1 - X ^ (Nat.lcm a b)) ^ (Nat.gcd a b) * (1 - X)

lemma one_sub_X_ne_zero : (1 - X : ℤ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun P => P.coeff 0) h
  simp at this

/-- The exponent multisets of two Brieskorn polynomials agree. -/
lemma exps_eq {a b a' b' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : 1 ≤ a') (hb' : 1 ≤ b') {P : ℤ[X]}
    (h : IsBrieskorn a b P) (h' : IsBrieskorn a' b' P) :
    Multiset.replicate (Nat.gcd a b) (Nat.lcm a b) + {a', b'} =
      Multiset.replicate (Nat.gcd a' b') (Nat.lcm a' b') + {a, b} := by
  have hL : 1 ≤ Nat.lcm a b := Nat.lcm_pos ha hb
  have hL' : 1 ≤ Nat.lcm a' b' := Nat.lcm_pos ha' hb'
  have key : oneSub (Multiset.replicate (Nat.gcd a b) (Nat.lcm a b) + {a', b'}) * (1 - X) =
      oneSub (Multiset.replicate (Nat.gcd a' b') (Nat.lcm a' b') + {a, b}) * (1 - X) := by
    rw [oneSub_add, oneSub_add, oneSub_replicate, oneSub_replicate, oneSub_pair, oneSub_pair]
    unfold IsBrieskorn at h h'
    calc (1 - X ^ Nat.lcm a b) ^ Nat.gcd a b * ((1 - X ^ a') * (1 - X ^ b')) * (1 - X)
        = ((1 - X ^ Nat.lcm a b) ^ Nat.gcd a b * (1 - X)) * ((1 - X ^ a') * (1 - X ^ b')) := by ring
      _ = P * ((1 - X ^ a) * (1 - X ^ b)) * ((1 - X ^ a') * (1 - X ^ b')) := by rw [h]
      _ = (P * ((1 - X ^ a') * (1 - X ^ b'))) * ((1 - X ^ a) * (1 - X ^ b)) := by ring
      _ = _ := by rw [h']; ring
  have key' := mul_right_cancel₀ one_sub_X_ne_zero key
  refine oneSub_inj _ _ _ le_rfl ?_ ?_ key'
  · intro m hm
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hm
    omega
  · intro m hm
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hm
    omega

lemma le_lcm_left' {a b : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) : a ≤ Nat.lcm a b :=
  Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_left a b)

lemma le_lcm_right' {a b : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) : b ≤ Nat.lcm a b :=
  Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_right a b)

/-- Key step: `lcm a' b' < lcm a b` is impossible when the exponent multisets agree. -/
lemma not_lcm_lt {a b a' b' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : 2 ≤ a') (hb' : 2 ≤ b')
    (hE : Multiset.replicate (Nat.gcd a b) (Nat.lcm a b) + {a', b'} =
      Multiset.replicate (Nat.gcd a' b') (Nat.lcm a' b') + {a, b}) :
    ¬ Nat.lcm a' b' < Nat.lcm a b := by
  intro hlt
  set L := Nat.lcm a b
  have hc := congrArg (Multiset.count L) hE
  have h1 : a' ≤ Nat.lcm a' b' := le_lcm_left' (by omega) (by omega)
  have h2 : b' ≤ Nat.lcm a' b' := le_lcm_right' (by omega) (by omega)
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton, if_true] at hc
  have hd : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega)
  have haL : a ≤ L := le_lcm_left' (by omega) (by omega)
  have hbL : b ≤ L := le_lcm_right' (by omega) (by omega)
  rcases eq_or_ne a L with hA | hA <;> rcases eq_or_ne b L with hB | hB
  · have hg : Nat.gcd a b = a := by rw [show b = a by omega]; exact Nat.gcd_self a
    split_ifs at hc <;> omega
  · have hg : Nat.gcd a b = b := Nat.gcd_eq_right (hA ▸ Nat.dvd_lcm_right a b)
    split_ifs at hc <;> omega
  · have hg : Nat.gcd a b = a := Nat.gcd_eq_left (hB ▸ Nat.dvd_lcm_left a b)
    split_ifs at hc <;> omega
  · split_ifs at hc <;> omega

/-- **Lemma B** (DECIDABILITY-NOTE §4). For `a, b, a', b' ≥ 2`, the Brieskorn polynomial determines the unordered
pair: if `P · (1 - t^a)(1 - t^b) = (1 - t^L)^d (1 - t)` and likewise for `(a', b')`, then `{a, b} = {a', b'}`. -/
theorem lemmaB {a b a' b' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : 2 ≤ a') (hb' : 2 ≤ b') {P : ℤ[X]}
    (h : IsBrieskorn a b P) (h' : IsBrieskorn a' b' P) : ({a, b} : Multiset ℕ) = {a', b'} := by
  have hE := exps_eq (by omega) (by omega) (by omega) (by omega) h h'
  have hL : Nat.lcm a b = Nat.lcm a' b' := by
    rcases lt_trichotomy (Nat.lcm a b) (Nat.lcm a' b') with hlt | heq | hgt
    · exact absurd hlt (not_lcm_lt ha' hb' ha hb hE.symm)
    · exact heq
    · exact absurd hgt (not_lcm_lt ha hb ha' hb' hE)
  have hcard := congrArg Multiset.card hE
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.insert_eq_cons, Multiset.card_cons,
    Multiset.card_singleton] at hcard
  have hd : Nat.gcd a b = Nat.gcd a' b' := by omega
  rw [hL, hd] at hE
  exact (add_left_cancel hE).symm

end QuiverMutation.FPSTDec
