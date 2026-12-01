import QuiverMutation.Lin28.Causal

/-!
# Theorem N, Lemma 3.1: the height-loss-paid causal chain `log₂(H/h_i(t₀)) ≤ 1 + 2(L(t₀) − L(t₁))`

`docs/lean-ug/LINN-BLUEPRINT.md` §7 (reduce-n-power Lemma 3.1; item C of the n⁵ part). Abstract, in the shape of
`Lin28.CausalHyp`, with one refinement (`CausalHypN`): the partner of a changing position is **not taller**,
except at a compression step (`Comp t`), where it is at most twice as tall; and a compression divides the product of
all heights by at least `4` (`compression_height`: `4 h(a) h(b) < h(x) h(y)`).

* `causal_chain_auxN`: along the chain of first modifications, `H ≤ 2 · 2^c · ∏_{chain} r_k · h_i(t₀)`, where `c` is
  the number of compression steps up to the first change of `i` and `r_k = h_k(t₀)/h_k(t₁)`;
* `prod_drop`: `4^c ∏_k h_k(t₁) ≤ ∏_k h_k(t₀)` for `c` compressions in `[t₀, t₁)`;
* **`causal_chain_N`**: `log₂(H / h_i(t₀)) ≤ 1 + 2(L(t₀) − L(t₁))` (in fact `1 + (3/2)ΔL`), with no `+ n` term.
-/

namespace QuiverMutation.LinN

open Finset Lin28

set_option linter.unusedSectionVars false

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
variable {g : ℕ → ι → α} {ht : α → ℝ} {Pos : α → α → Prop} {Comp : ℕ → Prop} {t₀ t₁ : ℕ}

/-- The hypotheses of Lemma 3.1 on the window `[t₀, t₁]`. -/
structure CausalHypN (g : ℕ → ι → α) (ht : α → ℝ) (Pos : α → α → Prop) (Comp : ℕ → Prop) (t₀ t₁ : ℕ) :
    Prop where
  pos : ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ k, 0 < ht (g t k)
  mono : ∀ t, t₀ ≤ t → t < t₁ → ∀ k, ht (g (t + 1) k) ≤ ht (g t k)
  partner : ∀ t, t₀ ≤ t → t < t₁ → ∀ i, g (t + 1) i ≠ g t i →
    ∃ j, j ≠ i ∧ Pos (g t i) (g t j) ∧ (ht (g t j) ≤ ht (g t i) ∨ (Comp t ∧ ht (g t j) ≤ 2 * ht (g t i)))
  comp_drop : ∀ t, t₀ ≤ t → t < t₁ → Comp t → 4 * ∏ k, ht (g (t + 1) k) ≤ ∏ k, ht (g t k)

lemma CausalHypN.toCausalHyp (hc : CausalHypN g ht Pos Comp t₀ t₁) : CausalHyp g ht Pos t₀ t₁ :=
  ⟨hc.pos, hc.mono, fun t h0 h1 i hch => by
    obtain ⟨j, hji, hp, hle⟩ := hc.partner t h0 h1 i hch
    refine ⟨j, hji, hp, ?_⟩
    rcases hle with h | ⟨-, h⟩
    · have := hc.pos t h0 h1.le i; linarith
    · exact h⟩

open Classical in
/-- The number of compression steps in `[t₀, τ]`. -/
noncomputable def ncomp (Comp : ℕ → Prop) (t₀ τ : ℕ) : ℕ := ((Ico t₀ (τ + 1)).filter Comp).card

lemma ncomp_mono {Comp : ℕ → Prop} {t₀ τ τ' : ℕ} (h : τ' ≤ τ) : ncomp Comp t₀ τ' ≤ ncomp Comp t₀ τ := by
  classical
  unfold ncomp
  exact card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega)))

lemma ncomp_lt {Comp : ℕ → Prop} {t₀ τ τ' : ℕ} (h0 : t₀ ≤ τ) (h : τ' < τ) (hC : Comp τ) :
    ncomp Comp t₀ τ' + 1 ≤ ncomp Comp t₀ τ := by
  classical
  unfold ncomp
  have hsub : insert τ ((Ico t₀ (τ' + 1)).filter Comp) ⊆ (Ico t₀ (τ + 1)).filter Comp := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨mem_Ico.2 ⟨h0, by omega⟩, hC⟩
    · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨Ico_subset_Ico le_rfl (by omega) hx1, hx2⟩
  have := card_le_card hsub
  rwa [card_insert_of_notMem (by simp; omega)] at this

/-- **The chain invariant.** -/
theorem causal_chain_auxN (hc : CausalHypN g ht Pos Comp t₀ t₁) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Pos (g t₀ a) (g t₀ b))
    (H : ℝ) (hout : ∀ k ∉ S, H / 2 ≤ ht (g t₀ k)) :
    ∀ τ, ∀ i ∈ S, t₀ ≤ τ → τ < t₁ → (∀ s, t₀ ≤ s → s < τ → g (s + 1) i = g s i) →
      g (τ + 1) i ≠ g τ i →
      ∃ C : Finset ι, i ∈ C ∧
        (∀ k ∈ C, k ≠ i → k ∉ S ∨ ∃ s, t₀ ≤ s ∧ s < τ ∧ g (s + 1) k ≠ g s k) ∧
        H ≤ 2 * 2 ^ ncomp Comp t₀ τ * (∏ k ∈ C.erase i, ht (g t₀ k) / ht (g t₁ k)) * ht (g t₀ i) := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
  classical
  intro i hiS h0 h1 hu hch
  have h01 : t₀ ≤ t₁ := by omega
  set r : ι → ℝ := fun k => ht (g t₀ k) / ht (g t₁ k) with hr
  have hrpos : ∀ k, 0 < r k := fun k => div_pos (hc.pos t₀ le_rfl h01 k) (hc.pos t₁ h01 le_rfl k)
  have hgi : g τ i = g t₀ i := eq_of_unchanged hu τ h0 le_rfl
  obtain ⟨j, hji, hpos, hle⟩ := hc.partner τ h0 h1 i hch
  -- the key inequality `h_j(t₀) ≤ 2^{[Comp τ]} r_j h_i(t₀)`, with `[Comp τ] ≤` the compressions up to `τ`
  set η : ℕ := if Comp τ then 1 else 0 with hη
  have key : ht (g t₀ j) ≤ 2 ^ η * r j * ht (g t₀ i) := by
    have e1 : ht (g t₀ j) = r j * ht (g t₁ j) := by
      simp only [hr]; field_simp [(hc.pos t₁ h01 le_rfl j).ne']
    have e2 : ht (g t₁ j) ≤ ht (g τ j) := (hc.toCausalHyp).mono_le h0 h1.le le_rfl j
    rw [e1, ← hgi]
    have hjpos := hc.pos τ h0 h1.le j
    rcases hle with hle | ⟨hC, hle⟩
    · have h2 : (1 : ℝ) ≤ 2 ^ η := one_le_pow₀ (by norm_num)
      have hi := hc.pos τ h0 h1.le i
      have h3 : 0 ≤ r j * ht (g τ i) := mul_nonneg (hrpos j).le hi.le
      calc r j * ht (g t₁ j) ≤ r j * ht (g τ i) := mul_le_mul_of_nonneg_left (e2.trans hle) (hrpos j).le
        _ = 1 * (r j * ht (g τ i)) := by ring
        _ ≤ 2 ^ η * (r j * ht (g τ i)) := mul_le_mul_of_nonneg_right h2 h3
        _ = 2 ^ η * r j * ht (g τ i) := by ring
    · have : η = 1 := by simp [hη, hC]
      rw [this, pow_one]
      nlinarith [hrpos j]
  have hηle : ∀ τ', τ' < τ → ncomp Comp t₀ τ' + η ≤ ncomp Comp t₀ τ := by
    intro τ' hτ'
    by_cases hC : Comp τ
    · have : η = 1 := by simp [hη, hC]
      rw [this]; exact ncomp_lt h0 hτ' hC
    · have : η = 0 := by simp [hη, hC]
      rw [this, add_zero]; exact ncomp_mono hτ'.le
  have hηle0 : η ≤ ncomp Comp t₀ τ := by
    classical
    by_cases hC : Comp τ
    · have : η = 1 := by simp [hη, hC]
      rw [this]; unfold ncomp
      exact card_pos.2 ⟨τ, mem_filter.2 ⟨mem_Ico.2 ⟨h0, by omega⟩, hC⟩⟩
    · have : η = 0 := by simp [hη, hC]
      omega
  by_cases hjS : j ∈ S
  · have hjch : ∃ s, t₀ ≤ s ∧ s < τ ∧ g (s + 1) j ≠ g s j := by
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
    · rw [erase_insert hiC, ← mul_prod_erase C r hjC]
      have hP : 0 ≤ ∏ k ∈ C.erase j, r k := prod_nonneg fun k _ => (hrpos k).le
      have hpow : (2 : ℝ) ^ ncomp Comp t₀ τ' * 2 ^ η ≤ 2 ^ ncomp Comp t₀ τ := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (hηle τ' hτ'.2.1)
      have hi0 := hc.pos t₀ le_rfl h01 i
      calc H ≤ 2 * 2 ^ ncomp Comp t₀ τ' * (∏ k ∈ C.erase j, r k) * ht (g t₀ j) := hCH
        _ ≤ 2 * 2 ^ ncomp Comp t₀ τ' * (∏ k ∈ C.erase j, r k) * (2 ^ η * r j * ht (g t₀ i)) := by gcongr
        _ = 2 * (2 ^ ncomp Comp t₀ τ' * 2 ^ η) * (r j * ∏ k ∈ C.erase j, r k) * ht (g t₀ i) := by ring
        _ ≤ 2 * 2 ^ ncomp Comp t₀ τ * (r j * ∏ k ∈ C.erase j, r k) * ht (g t₀ i) := by
            have : 0 ≤ r j * ∏ k ∈ C.erase j, r k := mul_nonneg (hrpos j).le hP
            gcongr
  · refine ⟨{i, j}, by simp, ?_, ?_⟩
    · intro k hk hki
      have : k = j := by simpa [hki] using hk
      exact Or.inl (this ▸ hjS)
    · have herase : ({i, j} : Finset ι).erase i = {j} := by
        ext k; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hk, rfl | rfl⟩; exact absurd rfl hk; rfl
        · rintro rfl; exact ⟨hji, Or.inr rfl⟩
      rw [herase, prod_singleton]
      have := hout j hjS
      have hpow : (2 : ℝ) ^ η ≤ 2 ^ ncomp Comp t₀ τ := pow_le_pow_right₀ (by norm_num) hηle0
      have hi0 := hc.pos t₀ le_rfl h01 i
      have : 0 ≤ r j * ht (g t₀ i) := mul_nonneg (hrpos j).le hi0.le
      nlinarith

/-- **Compressions divide the product of all heights by `4` each.** -/
theorem prod_drop (hc : CausalHypN g ht Pos Comp t₀ t₁) (hlt : t₀ < t₁) :
    4 ^ ncomp Comp t₀ (t₁ - 1) * ∏ k, ht (g t₁ k) ≤ ∏ k, ht (g t₀ k) := by
  classical
  have h01 : t₀ ≤ t₁ := hlt.le
  have key : ∀ t, t₀ ≤ t → t ≤ t₁ →
      4 ^ ((Ico t₀ t).filter Comp).card * ∏ k, ht (g t k) ≤ ∏ k, ht (g t₀ k) := by
    intro t ht0 ht1
    induction t, ht0 using Nat.le_induction with
    | base => simp
    | succ t ht0 ih =>
      have ih := ih (by omega)
      have hmono : ∏ k, ht (g (t + 1) k) ≤ ∏ k, ht (g t k) :=
        prod_le_prod (fun k _ => (hc.pos (t + 1) (by omega) ht1 k).le)
          (fun k _ => hc.mono t ht0 (by omega) k)
      have hp1 : 0 ≤ ∏ k, ht (g (t + 1) k) := prod_nonneg fun k _ => (hc.pos (t + 1) (by omega) ht1 k).le
      rw [Nat.Ico_succ_right_eq_insert_Ico ht0, filter_insert]
      by_cases hC : Comp t
      · rw [if_pos hC, card_insert_of_notMem (by simp), pow_succ]
        have := hc.comp_drop t ht0 (by omega) hC
        have h4 : (0 : ℝ) ≤ 4 ^ ((Ico t₀ t).filter Comp).card := by positivity
        calc (4 : ℝ) ^ ((Ico t₀ t).filter Comp).card * 4 * ∏ k, ht (g (t + 1) k)
            = 4 ^ ((Ico t₀ t).filter Comp).card * (4 * ∏ k, ht (g (t + 1) k)) := by ring
          _ ≤ 4 ^ ((Ico t₀ t).filter Comp).card * ∏ k, ht (g t k) := by gcongr
          _ ≤ _ := ih
      · rw [if_neg hC]
        have h4 : (0 : ℝ) ≤ 4 ^ ((Ico t₀ t).filter Comp).card := by positivity
        calc (4 : ℝ) ^ ((Ico t₀ t).filter Comp).card * ∏ k, ht (g (t + 1) k)
            ≤ 4 ^ ((Ico t₀ t).filter Comp).card * ∏ k, ht (g t k) := by gcongr
          _ ≤ _ := ih
  have := key t₁ h01 le_rfl
  unfold ncomp
  rwa [show t₁ - 1 + 1 = t₁ by omega]

/-- **Lemma 3.1.** If the positions of `S` are pairwise non-positively paired at `t₀`, every position outside `S`
has height `≥ H/2` at `t₀`, and `i ∈ S` changes in `[t₀, t₁)`, then
`log₂(H / h_i(t₀)) ≤ 1 + 2(L(t₀) − L(t₁))`. -/
theorem causal_chain_N (hc : CausalHypN g ht Pos Comp t₀ t₁) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Pos (g t₀ a) (g t₀ b))
    (H : ℝ) (hH : 0 < H) (hout : ∀ k ∉ S, H / 2 ≤ ht (g t₀ k))
    (i : ι) (hiS : i ∈ S) (hch : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ g (t + 1) i ≠ g t i)
    (hmin : ℝ) (hmin0 : 0 < hmin) :
    Real.logb 2 (H / ht (g t₀ i)) ≤ 1 + 2 * (heightPot g ht hmin t₀ - heightPot g ht hmin t₁) := by
  classical
  have h01 : t₀ ≤ t₁ := by obtain ⟨t, h0, h1, -⟩ := hch; omega
  set r : ι → ℝ := fun k => ht (g t₀ k) / ht (g t₁ k) with hr
  have hrpos : ∀ k, 0 < r k := fun k => div_pos (hc.pos t₀ le_rfl h01 k) (hc.pos t₁ h01 le_rfl k)
  let τ := Nat.find hch
  have hτ : t₀ ≤ τ ∧ τ < t₁ ∧ g (τ + 1) i ≠ g τ i := Nat.find_spec hch
  have hmin' : ∀ s, t₀ ≤ s → s < τ → g (s + 1) i = g s i := by
    intro s hs hsτ
    by_contra hne
    exact Nat.find_min hch hsτ ⟨hs, by omega, hne⟩
  obtain ⟨C, hiC, -, hCH⟩ := causal_chain_auxN hc S hS H hout τ i hiS hτ.1 hτ.2.1 hmin' hτ.2.2
  set c := ncomp Comp t₀ (t₁ - 1)
  have hc' : ncomp Comp t₀ τ ≤ c := ncomp_mono (by omega)
  have hsub : ∏ k ∈ C.erase i, r k ≤ ∏ k, r k :=
    prod_le_prod_of_subset_of_one_le (subset_univ _) (fun k _ => (hrpos k).le)
      (fun k _ _ => (hc.toCausalHyp).one_le_ratio h01 k)
  have hi0 := hc.pos t₀ le_rfl h01 i
  have hPr : 0 < ∏ k, r k := prod_pos fun k _ => hrpos k
  -- multiplicative bound `H / h_i(t₀) ≤ 2 · 2^c · ∏ r`
  have hmul : H / ht (g t₀ i) ≤ 2 * 2 ^ c * ∏ k, r k := by
    rw [div_le_iff₀ hi0]
    have hpow : (2 : ℝ) ^ ncomp Comp t₀ τ ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hc'
    have hP0 : 0 ≤ ∏ k ∈ C.erase i, r k := prod_nonneg fun k _ => (hrpos k).le
    calc H ≤ 2 * 2 ^ ncomp Comp t₀ τ * (∏ k ∈ C.erase i, r k) * ht (g t₀ i) := hCH
      _ ≤ 2 * 2 ^ c * (∏ k, r k) * ht (g t₀ i) := by gcongr
  -- `4^c ≤ ∏ r`
  have h4 : (4 : ℝ) ^ c ≤ ∏ k, r k := by
    have hd := prod_drop hc (by omega : t₀ < t₁)
    have hP1 : 0 < ∏ k, ht (g t₁ k) := prod_pos fun k _ => hc.pos t₁ h01 le_rfl k
    have : ∏ k, r k = (∏ k, ht (g t₀ k)) / ∏ k, ht (g t₁ k) := by simp only [hr]; rw [prod_div_distrib]
    rw [this, le_div_iff₀ hP1]; exact hd
  -- logarithms
  have hΔ : heightPot g ht hmin t₀ - heightPot g ht hmin t₁ = Real.logb 2 (∏ k, r k) := by
    rw [heightPot_sub hmin hmin0 (hc.pos t₀ le_rfl h01) (hc.pos t₁ h01 le_rfl),
      Real.logb_prod _ _ fun k _ => (hrpos k).ne']
  rw [hΔ]
  have hl4 : 2 * (c : ℝ) ≤ Real.logb 2 (∏ k, r k) := by
    have := Real.logb_le_logb_of_le one_lt_two (by positivity) h4
    rwa [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one, Nat.cast_mul, Nat.cast_ofNat] at this
  have hlm : Real.logb 2 (H / ht (g t₀ i)) ≤ 1 + c + Real.logb 2 (∏ k, r k) := by
    have := Real.logb_le_logb_of_le one_lt_two (div_pos hH hi0) hmul
    rwa [Real.logb_mul (by positivity) hPr.ne', Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one one_lt_two, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  linarith

end QuiverMutation.LinN
