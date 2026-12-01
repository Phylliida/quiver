import Mathlib

/-!
# Lin28 §6: the causal-chain lemma (abstract form)

Prover log 28, §6. A run is a sequence of states `g t : ι → α` (the root at each position), with a height
`ht : α → ℝ` and a "positive pairing" relation `Pos` on roots.

Hypotheses on the time window `[t₀, t₁]`:
* heights are positive and nonincreasing;
* whenever position `i` changes at step `t`, some partner position `j ≠ i` has `Pos (g t i) (g t j)` and
  `ht (g t j) ≤ 2 · ht (g t i)` (for every macro-step type of log 28 the pivot of the first elementary
  operation is such a partner);
* the positions of `S` are pairwise non-positively paired at time `t₀`;
* every position outside `S` has height at least `H / 2` at time `t₀`.

Conclusion (`causal_chain_mul`): if a position `i ∈ S` changes in `[t₀, t₁)`, then
`H / h_i(t₁) ≤ 2 ^ n · ∏_k h_k(t₀) / h_k(t₁)`, with `n = card ι`.

In logarithms (`causal_chain_log`, `causal_chain_L`):
`log₂ (H / h_i(t₁)) ≤ n + L(t₀) − L(t₁) ≤ n + 1 + L(t₀) − L(t₁)`, with `L t = Σ_k log₂ (h_k(t) / h_min)`.
The chain `i₀, …, i_s = i` consists of distinct positions, so `s + 1 ≤ n`; this gives the exponent `n`,
one better than the `n + 1` of log 28.

The proof is a strong induction on the time of the first change of a position, carrying the invariant
`H ≤ 2 ^ |C| · ∏_{k ∈ C \ {i}} r_k · h_i(t₀)` for a chain set `C ∋ i`, where `r_k = h_k(t₀) / h_k(t₁) ≥ 1`.
-/

namespace QuiverMutation.Lin28

open Finset

set_option linter.unusedSectionVars false

section Causal

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ℕ → ι → α) (ht : α → ℝ) (Pos : α → α → Prop) (t₀ t₁ : ℕ)

/-- The hypotheses of the causal-chain lemma on the window `[t₀, t₁]`. -/
structure CausalHyp : Prop where
  /-- Heights are positive on the window. -/
  pos : ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ k, 0 < ht (g t k)
  /-- Heights are nonincreasing on the window. -/
  mono : ∀ t, t₀ ≤ t → t < t₁ → ∀ k, ht (g (t + 1) k) ≤ ht (g t k)
  /-- A changing position has a positively paired partner of at most twice its height. -/
  partner : ∀ t, t₀ ≤ t → t < t₁ → ∀ i, g (t + 1) i ≠ g t i →
    ∃ j, j ≠ i ∧ Pos (g t i) (g t j) ∧ ht (g t j) ≤ 2 * ht (g t i)

variable {g ht Pos t₀ t₁}

namespace CausalHyp

variable (hc : CausalHyp g ht Pos t₀ t₁)
include hc

lemma mono_le {t t' : ℕ} (h0 : t₀ ≤ t) (htt : t ≤ t') (h1 : t' ≤ t₁) (k : ι) :
    ht (g t' k) ≤ ht (g t k) := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    exact (hc.mono s (h0.trans hs) (by omega) k).trans (ih (by omega))

/-- The height ratio `r_k = h_k(t₀) / h_k(t₁)` is at least one. -/
lemma one_le_ratio (h01 : t₀ ≤ t₁) (k : ι) : 1 ≤ ht (g t₀ k) / ht (g t₁ k) := by
  rw [one_le_div (hc.pos t₁ h01 le_rfl k)]
  exact hc.mono_le le_rfl h01 le_rfl k

end CausalHyp

/-- A position that does not change on `[t₀, τ)` keeps its root up to time `τ`. -/
lemma eq_of_unchanged {i : ι} {τ : ℕ} (hu : ∀ s, t₀ ≤ s → s < τ → g (s + 1) i = g s i) :
    ∀ s, t₀ ≤ s → s ≤ τ → g s i = g t₀ i := by
  intro s hs hsτ
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [hu s hs (by omega), ih (by omega)]

/-- The induction invariant of the causal chain: if `τ` is the first change of `i ∈ S` in the window, there is
a chain set `C ∋ i`, all of whose other members are outside `S` or changed before `τ`, with
`H ≤ 2 ^ |C| · ∏_{k ∈ C \ {i}} r_k · h_i(t₀)`. -/
theorem causal_chain_aux (hc : CausalHyp g ht Pos t₀ t₁) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Pos (g t₀ a) (g t₀ b))
    (H : ℝ) (hout : ∀ k ∉ S, H / 2 ≤ ht (g t₀ k)) :
    ∀ τ, ∀ i ∈ S, t₀ ≤ τ → τ < t₁ → (∀ s, t₀ ≤ s → s < τ → g (s + 1) i = g s i) →
      g (τ + 1) i ≠ g τ i →
      ∃ C : Finset ι, i ∈ C ∧
        (∀ k ∈ C, k ≠ i → k ∉ S ∨ ∃ s, t₀ ≤ s ∧ s < τ ∧ g (s + 1) k ≠ g s k) ∧
        H ≤ 2 ^ C.card * (∏ k ∈ C.erase i, ht (g t₀ k) / ht (g t₁ k)) * ht (g t₀ i) := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
  intro i hiS h0 h1 hu hch
  have h01 : t₀ ≤ t₁ := by omega
  set r : ι → ℝ := fun k => ht (g t₀ k) / ht (g t₁ k) with hr
  have hrpos : ∀ k, 0 < r k := fun k => div_pos (hc.pos t₀ le_rfl h01 k) (hc.pos t₁ h01 le_rfl k)
  have hgi : g τ i = g t₀ i := eq_of_unchanged hu τ h0 le_rfl
  obtain ⟨j, hji, hpos, hle⟩ := hc.partner τ h0 h1 i hch
  -- the key inequality `h_j(t₀) ≤ 2 r_j h_i(t₀)`
  have key : ht (g t₀ j) ≤ 2 * r j * ht (g t₀ i) := by
    have e1 : ht (g t₀ j) = r j * ht (g t₁ j) := by
      simp only [hr]; field_simp [(hc.pos t₁ h01 le_rfl j).ne']
    have e2 : ht (g t₁ j) ≤ ht (g τ j) := hc.mono_le h0 h1.le le_rfl j
    rw [e1, ← hgi]
    nlinarith [hrpos j]
  by_cases hjS : j ∈ S
  · -- the partner lies in `S`, so it changed before `τ`
    have hjch : ∃ s, t₀ ≤ s ∧ s < τ ∧ g (s + 1) j ≠ g s j := by
      by_contra hno
      push Not at hno
      have hgj : g τ j = g t₀ j := eq_of_unchanged hno τ h0 le_rfl
      rw [hgi, hgj] at hpos
      exact hS i hiS j hjS (Ne.symm hji) hpos
    classical
    let τ' := Nat.find hjch
    have hτ' : t₀ ≤ τ' ∧ τ' < τ ∧ g (τ' + 1) j ≠ g τ' j := Nat.find_spec hjch
    have hmin : ∀ s, t₀ ≤ s → s < τ' → g (s + 1) j = g s j := by
      intro s hs hsτ
      by_contra hne
      exact Nat.find_min hjch hsτ ⟨hs, by omega, hne⟩
    obtain ⟨C, hjC, hCprop, hCH⟩ := ih τ' hτ'.2.1 j hjS hτ'.1 (by omega) hmin hτ'.2.2
    have hiC : i ∉ C := by
      intro hiC
      rcases hCprop i hiC (Ne.symm hji) with h | ⟨s, hs0, hs1, hs2⟩
      · exact h hiS
      · exact hs2 (by rw [hu s hs0 (by omega)])
    refine ⟨insert i C, mem_insert_self i C, ?_, ?_⟩
    · intro k hk hki
      rcases mem_insert.1 hk with rfl | hkC
      · exact absurd rfl hki
      · by_cases hkj : k = j
        · subst hkj; exact Or.inr ⟨τ', hτ'.1, hτ'.2.1, hτ'.2.2⟩
        · rcases hCprop k hkC hkj with h | ⟨s, hs0, hs1, hs2⟩
          · exact Or.inl h
          · exact Or.inr ⟨s, hs0, by omega, hs2⟩
    · rw [card_insert_of_notMem hiC, erase_insert hiC, ← mul_prod_erase C r hjC, pow_succ]
      have hP : 0 ≤ ∏ k ∈ C.erase j, r k := prod_nonneg fun k _ => (hrpos k).le
      calc H ≤ 2 ^ C.card * (∏ k ∈ C.erase j, r k) * ht (g t₀ j) := hCH
        _ ≤ 2 ^ C.card * (∏ k ∈ C.erase j, r k) * (2 * r j * ht (g t₀ i)) := by gcongr
        _ = 2 ^ C.card * 2 * (r j * ∏ k ∈ C.erase j, r k) * ht (g t₀ i) := by ring
  · -- the partner lies outside `S`: the chain is `{i, j}`
    refine ⟨{i, j}, by simp, ?_, ?_⟩
    · intro k hk hki
      have : k = j := by simpa [hki] using hk
      exact Or.inl (this ▸ hjS)
    · have hji' : j ∉ ({i} : Finset ι) := by simpa using hji
      have hcard : ({i, j} : Finset ι).card = 2 := card_pair (Ne.symm hji)
      have herase : ({i, j} : Finset ι).erase i = {j} := by
        ext k; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hk, rfl | rfl⟩; exact absurd rfl hk; rfl
        · rintro rfl; exact ⟨hji, Or.inr rfl⟩
      rw [hcard, herase, prod_singleton]
      have := hout j hjS
      linarith

/-- **Causal-chain lemma** (log 28 §6), multiplicative form. -/
theorem causal_chain_mul (hc : CausalHyp g ht Pos t₀ t₁) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Pos (g t₀ a) (g t₀ b))
    (H : ℝ) (hout : ∀ k ∉ S, H / 2 ≤ ht (g t₀ k))
    (i : ι) (hiS : i ∈ S) (hch : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ g (t + 1) i ≠ g t i) :
    H / ht (g t₁ i) ≤ 2 ^ Fintype.card ι * ∏ k, ht (g t₀ k) / ht (g t₁ k) := by
  classical
  have h01 : t₀ ≤ t₁ := by obtain ⟨t, h0, h1, -⟩ := hch; omega
  set r : ι → ℝ := fun k => ht (g t₀ k) / ht (g t₁ k) with hr
  have hrpos : ∀ k, 0 < r k := fun k => div_pos (hc.pos t₀ le_rfl h01 k) (hc.pos t₁ h01 le_rfl k)
  let τ := Nat.find hch
  have hτ : t₀ ≤ τ ∧ τ < t₁ ∧ g (τ + 1) i ≠ g τ i := Nat.find_spec hch
  have hmin : ∀ s, t₀ ≤ s → s < τ → g (s + 1) i = g s i := by
    intro s hs hsτ
    by_contra hne
    exact Nat.find_min hch hsτ ⟨hs, by omega, hne⟩
  obtain ⟨C, hiC, -, hCH⟩ := causal_chain_aux hc S hS H hout τ i hiS hτ.1 hτ.2.1 hmin hτ.2.2
  have h1pos := hc.pos t₁ h01 le_rfl i
  rw [div_le_iff₀ h1pos]
  have ei : ht (g t₀ i) = r i * ht (g t₁ i) := by
    simp only [hr]; field_simp [h1pos.ne']
  have hsub : ∏ k ∈ C, r k ≤ ∏ k, r k :=
    prod_le_prod_of_subset_of_one_le (subset_univ C) (fun k _ => (hrpos k).le)
      (fun k _ _ => hc.one_le_ratio h01 k)
  have hcard : (2 : ℝ) ^ C.card ≤ 2 ^ Fintype.card ι :=
    pow_le_pow_right₀ (by norm_num) (card_le_univ C)
  have hPC : 0 ≤ ∏ k ∈ C, r k := prod_nonneg fun k _ => (hrpos k).le
  calc H ≤ 2 ^ C.card * (∏ k ∈ C.erase i, r k) * ht (g t₀ i) := hCH
    _ = 2 ^ C.card * (∏ k ∈ C, r k) * ht (g t₁ i) := by
        rw [ei, ← mul_prod_erase C r hiC]; ring
    _ ≤ 2 ^ Fintype.card ι * (∏ k, r k) * ht (g t₁ i) := by gcongr

/-- **Causal-chain lemma**, logarithmic form: `log₂ (H / h_i(t₁)) ≤ n + Σ_k log₂ (h_k(t₀) / h_k(t₁))`. -/
theorem causal_chain_log (hc : CausalHyp g ht Pos t₀ t₁) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Pos (g t₀ a) (g t₀ b))
    (H : ℝ) (hH : 0 < H) (hout : ∀ k ∉ S, H / 2 ≤ ht (g t₀ k))
    (i : ι) (hiS : i ∈ S) (hch : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ g (t + 1) i ≠ g t i) :
    Real.logb 2 (H / ht (g t₁ i)) ≤
      Fintype.card ι + ∑ k, Real.logb 2 (ht (g t₀ k) / ht (g t₁ k)) := by
  have h01 : t₀ ≤ t₁ := by obtain ⟨t, h0, h1, -⟩ := hch; omega
  have hm := causal_chain_mul hc S hS H hout i hiS hch
  have hrpos : ∀ k, 0 < ht (g t₀ k) / ht (g t₁ k) :=
    fun k => div_pos (hc.pos t₀ le_rfl h01 k) (hc.pos t₁ h01 le_rfl k)
  have hpos : 0 < H / ht (g t₁ i) := div_pos hH (hc.pos t₁ h01 le_rfl i)
  have hprod : 0 < ∏ k, ht (g t₀ k) / ht (g t₁ k) := prod_pos fun k _ => hrpos k
  calc Real.logb 2 (H / ht (g t₁ i))
      ≤ Real.logb 2 (2 ^ Fintype.card ι * ∏ k, ht (g t₀ k) / ht (g t₁ k)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hm
    _ = Fintype.card ι + ∑ k, Real.logb 2 (ht (g t₀ k) / ht (g t₁ k)) := by
        rw [Real.logb_mul (by positivity) hprod.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num),
          mul_one, Real.logb_prod _ _ fun k _ => (hrpos k).ne']

/-- The global height potential `L(t) = Σ_k log₂ (h_k(t) / h_min)`. -/
noncomputable def heightPot (g : ℕ → ι → α) (ht : α → ℝ) (hmin : ℝ) (t : ℕ) : ℝ :=
  ∑ k, Real.logb 2 (ht (g t k) / hmin)

lemma heightPot_sub (hmin : ℝ) (hmin0 : 0 < hmin) {t t' : ℕ} (hp : ∀ k, 0 < ht (g t k))
    (hp' : ∀ k, 0 < ht (g t' k)) :
    heightPot g ht hmin t - heightPot g ht hmin t' = ∑ k, Real.logb 2 (ht (g t k) / ht (g t' k)) := by
  unfold heightPot
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← Real.logb_div (div_pos (hp k) hmin0).ne' (div_pos (hp' k) hmin0).ne']
  congr 1
  field_simp

/-- **Causal-chain lemma** in the form of log 28 §6:
`log₂ (H / h_i(t₁)) ≤ n + 1 + L(t₀) − L(t₁)` (in fact with `n` in place of `n + 1`). -/
theorem causal_chain_L (hc : CausalHyp g ht Pos t₀ t₁) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Pos (g t₀ a) (g t₀ b))
    (H : ℝ) (hH : 0 < H) (hout : ∀ k ∉ S, H / 2 ≤ ht (g t₀ k))
    (i : ι) (hiS : i ∈ S) (hch : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ g (t + 1) i ≠ g t i)
    (hmin : ℝ) (hmin0 : 0 < hmin) :
    Real.logb 2 (H / ht (g t₁ i)) ≤
      Fintype.card ι + heightPot g ht hmin t₀ - heightPot g ht hmin t₁ := by
  have h01 : t₀ ≤ t₁ := by obtain ⟨t, h0, h1, -⟩ := hch; omega
  rw [add_sub_assoc, heightPot_sub hmin hmin0 (hc.pos t₀ le_rfl h01) (hc.pos t₁ h01 le_rfl)]
  exact causal_chain_log hc S hS H hH hout i hiS hch

theorem causal_chain_L' (hc : CausalHyp g ht Pos t₀ t₁) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Pos (g t₀ a) (g t₀ b))
    (H : ℝ) (hH : 0 < H) (hout : ∀ k ∉ S, H / 2 ≤ ht (g t₀ k))
    (i : ι) (hiS : i ∈ S) (hch : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ g (t + 1) i ≠ g t i)
    (hmin : ℝ) (hmin0 : 0 < hmin) :
    Real.logb 2 (H / ht (g t₁ i)) ≤
      Fintype.card ι + 1 + heightPot g ht hmin t₀ - heightPot g ht hmin t₁ := by
  have := causal_chain_L hc S hS H hH hout i hiS hch hmin hmin0
  linarith

end Causal

end QuiverMutation.Lin28
