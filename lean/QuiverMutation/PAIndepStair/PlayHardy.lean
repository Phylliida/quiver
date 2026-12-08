import QuiverMutation.PAIndepStair.Plays

/-!
# A Hardy bound for plays

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. Our formalization of
A. Kapila (hexagonmath.org 2611.00281v1), **Theorem 6.19**, for the zero-led size norm `nz`:
for `α ≠ 0` and `t ≥ 8‖α‖² + 1000`, some play from `(α, t)` ends at a time `≥ H_α(⌊t / (8‖α‖)⌋)`.
The proof follows Kapila's transfinite induction (finite / successor / limit with last exponent `1`, `2`,
or larger, where the play moves to `λ[y] + ω²` and spends the cheap summand `ω²` first to regain time).
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF PAIndep.E0

/-! ### Arithmetic -/

theorem exp_big : ∀ d, 100 ≤ d → (10 * d + 10) ^ 2 + 1000 ≤ 2 ^ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h2 : (10 * (d + 1) + 10) ^ 2 + 1000 ≤ 2 * ((10 * d + 10) ^ 2 + 1000) := by ring_nf; nlinarith
    calc (10 * (d + 1) + 10) ^ 2 + 1000 ≤ 2 * ((10 * d + 10) ^ 2 + 1000) := h2
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by ring

/-! ### Hardy values -/

theorem H_ofNat : ∀ (k y : ℕ), H ⟨CNF.ofNat k, NF.ofNat k⟩ y = y + k
  | 0, y => H_zero_eq rfl y
  | k + 1, y => by
      have h0 : (CNF.ofNat (k + 1)) ≠ zero := by simp [CNF.ofNat]
      have hs : (CNF.ofNat (k + 1)).isSucc = true := by simp [CNF.ofNat, isSucc]
      rw [H_succ_eq (α := ⟨_, NF.ofNat (k + 1)⟩) h0 hs]
      have : E0.fund ⟨CNF.ofNat (k + 1), NF.ofNat (k + 1)⟩ 0 = ⟨CNF.ofNat k, NF.ofNat k⟩ := by
        apply Subtype.ext
        cases k with
        | zero => rfl
        | succ k => rfl
      rw [this, H_ofNat k (y + 1)]; ring

theorem H_omega (y : ℕ) : H ⟨omul 1, nf_omul 1⟩ y = 2 * y + 1 := by
  have : (⟨omul 1, nf_omul 1⟩ : E0) = opow (succ 0) := Subtype.ext rfl
  rw [this, H_opow, F_one]

theorem H_osq (y : ℕ) : H ⟨osq, nf_osq⟩ y + 1 = 2 ^ (y + 1) * (y + 1) := by
  have : (⟨osq, nf_osq⟩ : E0) = opow (succ (succ 0)) := Subtype.ext rfl
  rw [this, H_opow, F_two_le]

/-! ### Norm facts -/

theorem nz_pos {α : CNF} (h : α ≠ zero) : 1 ≤ nz α := by
  cases α with
  | zero => exact absurd rfl h
  | term e n a => rw [nz, sz_term']; simp

/-- Ordinals with a positive leading exponent have norm at least `3`. -/
theorem nz_ge_three {e : CNF} (he : e ≠ zero) (n : ℕ) (a : CNF) : 3 ≤ nz (term e n a) := by
  cases e with
  | zero => exact absurd rfl he
  | term f p b =>
    rw [nz, sz_term', sz_term']
    simp only [lift_cons, cost_cons, cost_append, List.cons_append]
    omega

theorem lt_oadd_right {ρ X : CNF} (hρ : NF ρ) (hX : NF X) (hall : AllGe ρ X) (h : X ≠ zero) :
    lt ρ (oadd ρ X) := by
  refine lt_of_sz_lt hρ (hρ.oadd hX hall) ?_
  rw [sz_oadd]
  obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (show sz X ≠ [] by
    cases X with
    | zero => exact absurd rfl h
    | term e n a => exact sz_term_ne_nil e n a)
  rw [hx]
  have := List.append_left_lt (l₁ := sz ρ) (List.nil_lt_cons x t)
  simpa using this

theorem lt_two_of {δ : CNF} (hδ : NF δ) (h0 : δ ≠ zero) (h1 : δ ≠ CNF.ofNat 1) (h2 : δ ≠ CNF.ofNat 2) :
    lt (CNF.ofNat 2) δ := by
  rcases lt_trichotomy (CNF.ofNat 2) δ with h | h | h
  · exact h
  · exact absurd h.symm h2
  · exfalso
    cases δ with
    | zero => exact h0 rfl
    | term e k b =>
      simp only [CNF.ofNat] at h
      rcases h with h | ⟨rfl, hk | ⟨rfl, hb⟩⟩
      · exact not_lt_zero _ h
      · have hb0 : b = zero := ExpLt.eq_zero_of_zero hδ.expLt
        subst hb0
        have : k = 0 := by omega
        subst this
        exact h1 rfl
      · exact not_lt_zero _ hb


/-! ### Arithmetic for the cases of Theorem 6.19 -/

theorem ar_div {n t : ℕ} (hn : 1 ≤ n) (ht : 8 * n ^ 2 + 1000 ≤ t) :
    8 * n * (t / (8 * n)) ≤ t ∧ n ≤ t / (8 * n) := by
  refine ⟨Nat.mul_div_le t (8 * n), (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)⟩

theorem ar_3a_time {m t : ℕ} (ht : 8 * (m + 3) ^ 2 + 1000 ≤ t) : 8 * m ^ 2 + 1000 ≤ 2 * t + 2 - m := by
  apply Nat.le_sub_of_add_le; nlinarith

theorem ar_3a {m y t : ℕ} (hyt : 8 * (m + 3) * y ≤ t) (hny : m + 3 ≤ y) :
    (2 * y + 1) * (8 * m) ≤ 2 * t + 2 - m := by
  apply Nat.le_sub_of_add_le; nlinarith

theorem ar_3b0 {y t : ℕ} (h40 : 40 * y ≤ t) (ht : 1000 ≤ t) :
    2 ^ (y + 1) * (y + 1) - 1 ≤ 0 + 2 ^ ((t - 5 + 6) / 6) * (2 * (t - 5 + 6 - 3 * ((t - 5 + 6) / 6)) + 8) - 8 := by
  have hk : y + 1 ≤ (t - 5 + 6) / 6 := by omega
  have hpow : 2 ^ (y + 1) ≤ 2 ^ ((t - 5 + 6) / 6) := Nat.pow_le_pow_right (by norm_num) hk
  have hK : t + 9 ≤ 2 * (t - 5 + 6 - 3 * ((t - 5 + 6) / 6)) + 8 := by omega
  have h1 : 2 ^ (y + 1) * (y + 1) ≤ 2 ^ ((t - 5 + 6) / 6) * (t + 1) := Nat.mul_le_mul hpow (by omega)
  have h3 : 1 ≤ 2 ^ ((t - 5 + 6) / 6) := Nat.one_le_two_pow
  have h2 := Nat.mul_le_mul_left (2 ^ ((t - 5 + 6) / 6)) hK
  generalize 2 ^ ((t - 5 + 6) / 6) = A at h1 h2 h3 ⊢
  generalize 2 * (t - 5 + 6 - 3 * ((t - 5 + 6) / 6)) + 8 = B at h2 ⊢
  generalize 2 ^ (y + 1) * (y + 1) = C at h1 ⊢
  have : A * (t + 1) + 8 ≤ A * B := by nlinarith
  omega

theorem ar_3b {m y t : ℕ} (hm3 : 3 ≤ m) (hyt : 8 * (m + 5) * y ≤ t) (hny : m + 5 ≤ y)
    (ht : 8 * (m + 5) ^ 2 + 1000 ≤ t) :
    8 * m ^ 2 + 1000 ≤ m + 2 ^ ((t - m - 5 + 6) / 6) * (2 * (t - m - 5 + 6 - 3 * ((t - m - 5 + 6) / 6)) + 8) - 8 ∧
    (2 ^ (y + 1) * (y + 1) - 1) * (8 * m) ≤
      m + 2 ^ ((t - m - 5 + 6) / 6) * (2 * (t - m - 5 + 6 - 3 * ((t - m - 5 + 6) / 6)) + 8) - 8 := by
  have hy64 : 64 * y ≤ t := by nlinarith
  have hn64 : 64 * (m + 5) ≤ t := by nlinarith
  have hd100 : 100 ≤ t / 10 := by omega
  have hkd : y + 1 + t / 10 ≤ (t - m - 5 + 6) / 6 := by omega
  have hexp := exp_big (t / 10) hd100
  have hpow : 2 ^ (y + 1) * 2 ^ (t / 10) ≤ 2 ^ ((t - m - 5 + 6) / 6) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have htd : t ≤ 10 * (t / 10) + 10 := by omega
  have ht2 : t ^ 2 + 1000 ≤ 2 ^ (t / 10) :=
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left htd 2) 1000) hexp
  have hmy : m * (y + 1) ≤ t ^ 2 := by nlinarith
  have hm2 : m ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : 2 ^ (y + 1) * (t ^ 2 + 1000) ≤ 2 ^ ((t - m - 5 + 6) / 6) :=
    le_trans (Nat.mul_le_mul_left _ ht2) hpow
  have h3 : 1 ≤ 2 ^ (y + 1) := Nat.one_le_two_pow
  have hK8 : 8 ≤ 2 * (t - m - 5 + 6 - 3 * ((t - m - 5 + 6) / 6)) + 8 := by omega
  have h4 := Nat.mul_le_mul_left (2 ^ ((t - m - 5 + 6) / 6)) hK8
  generalize 2 ^ ((t - m - 5 + 6) / 6) = A at h1 h4 ⊢
  generalize 2 * (t - m - 5 + 6 - 3 * ((t - m - 5 + 6) / 6)) + 8 = B at h4 ⊢
  generalize 2 ^ (y + 1) = P at h1 h3 ⊢
  have h5 : P * (y + 1) * (8 * m) + 8 * m ^ 2 + 1000 + 8 ≤ A * 8 := by nlinarith
  have h6 : (P * (y + 1) - 1) * (8 * m) ≤ P * (y + 1) * (8 * m) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  constructor <;> omega

theorem ar_3c {n p y t : ℕ} (hn3 : 3 ≤ n) (hp1 : 1 ≤ p) (hpb : p ≤ (y + 1) * n) (hyt : 8 * n * y ≤ t)
    (hny : n ≤ y) (ht : 8 * n ^ 2 + 1000 ≤ t) :
    4 * p ≤ t ∧ 5 ≤ t + 1 - p ∧
    8 * p ^ 2 + 1000 ≤ 0 + 2 ^ ((t + 1 - p - 5 + 6) / 6) * (2 * (t + 1 - p - 5 + 6 - 3 * ((t + 1 - p - 5 + 6) / 6)) + 8) - 8 + p ∧
    y * (8 * p) ≤ 0 + 2 ^ ((t + 1 - p - 5 + 6) / 6) * (2 * (t + 1 - p - 5 + 6 - 3 * ((t + 1 - p - 5 + 6) / 6)) + 8) - 8 + p := by
  have hp4 : 4 * p ≤ t := by nlinarith
  have hk100 : 100 ≤ (t + 1 - p - 5 + 6) / 6 := by omega
  have hexp := exp_big _ hk100
  have htk : t ≤ 10 * ((t + 1 - p - 5 + 6) / 6) + 10 := by omega
  have hY : t ^ 2 + 1000 ≤ 2 ^ ((t + 1 - p - 5 + 6) / 6) :=
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left htk 2) 1000) hexp
  have hK8 : 8 ≤ 2 * (t + 1 - p - 5 + 6 - 3 * ((t + 1 - p - 5 + 6) / 6)) + 8 := by omega
  have h4 := Nat.mul_le_mul_left (2 ^ ((t + 1 - p - 5 + 6) / 6)) hK8
  have hp2 : 16 * p ^ 2 ≤ t ^ 2 := by nlinarith
  have hyp : 8 * y * p ≤ t ^ 2 := by nlinarith
  generalize 2 ^ ((t + 1 - p - 5 + 6) / 6) = A at hY h4 ⊢
  generalize 2 * (t + 1 - p - 5 + 6 - 3 * ((t + 1 - p - 5 + 6) / 6)) + 8 = B at h4 ⊢
  refine ⟨hp4, by omega, ?_, ?_⟩
  · have : 8 * p ^ 2 + 1000 + 8 ≤ A * 8 := by nlinarith
    omega
  · have : y * (8 * p) + 8 ≤ A * 8 := by nlinarith
    omega

theorem ar_succ {g y t : ℕ} (hyt : 8 * (g + 1) * y ≤ t) (hny : g + 1 ≤ y)
    (ht : 8 * (g + 1) ^ 2 + 1000 ≤ t) : (y + 1) * (8 * g) ≤ t + 1 ∧ 8 * g ^ 2 + 1000 ≤ t + 1 := by
  constructor <;> nlinarith

theorem oadd_zero_left (ζ : CNF) : oadd zero ζ = ζ := rfl

/-! ### Theorem 6.19 -/

/-- **Kapila, Theorem 6.19** (for the zero-led size norm). -/
theorem play_hardy : ∀ (a : E0), a.1 ≠ zero → ∀ t, 8 * nz a.1 ^ 2 + 1000 ≤ t →
    PlayGe a.1 t (H a (t / (8 * nz a.1))) := by
  intro a
  induction a using E0.wf.induction with
  | _ a ih =>
  intro ha0 t ht
  obtain ⟨α, hα⟩ := a
  simp only at ha0 ht ⊢
  have hn1 : 1 ≤ nz α := nz_pos ha0
  obtain ⟨hyt, hny⟩ := ar_div hn1 ht
  generalize hy : t / (8 * nz α) = y at hyt hny ⊢
  have htn : 8 * nz α + 1000 ≤ t := by nlinarith
  have hyt' : y ≤ t := le_trans (by nlinarith) hyt
  cases α with
  | zero => exact absurd rfl ha0
  | term e k b =>
  by_cases he : e = zero
  · -- Case 1: finite
    subst he
    have hb : b = zero := ExpLt.eq_zero_of_zero hα.expLt
    subst hb
    have hfin : term zero k zero = CNF.ofNat (k + 1) := rfl
    have hnk : nz (term zero k zero) = k + 1 := by rw [hfin, nz_ofNat]
    have := playGe_finite (m := k + 1) (t := t) (by nlinarith)
    rw [← hfin] at this
    refine this.mono ?_
    have hH : H ⟨term zero k zero, hα⟩ y = y + (k + 1) := H_ofNat (k + 1) y
    rw [hH]; nlinarith
  · have hinf : 3 ≤ nz (term e k b) := nz_ge_three he k b
    cases hs : (term e k b).isSucc
    · -- Case 3: limit
      obtain ⟨ρ, δ, hρ, hδ, hδ0, hall, heq⟩ := limit_decomp (term e k b) hα (by simp) hs
      have hHlim := H_limit_eq (α := ⟨term e k b, hα⟩) (by simp) hs y
      have hρlt : (⟨ρ, hρ⟩ : E0) < ⟨term e k b, hα⟩ := by
        show lt ρ (term e k b)
        rw [heq]; exact lt_oadd_right hρ (.cons hδ .nil trivial) hall (by simp)
      have hnρ : nz (term e k b) = nz ρ + nz (term δ 0 zero) := by rw [heq, nz_oadd]
      by_cases hδ1 : δ = CNF.ofNat 1
      · -- 3a: last exponent `1`
        subst hδ1
        have hω : term (CNF.ofNat 1) 0 zero = omul 1 := rfl
        rw [hω] at heq hall hnρ
        rw [nz_omul] at hnρ
        have hHa : H ⟨term e k b, hα⟩ y = H ⟨ρ, hρ⟩ (2 * y + 1) := by
          have := H_oadd hρ (nf_omul 1) hall y
          rw [H_omega] at this
          rw [← this]; congr 1; exact Subtype.ext heq
        rw [hHa, heq]
        by_cases hρ0 : ρ = zero
        · subst hρ0
          refine playGe_add_omega .nil trivial (by simp [nz]; omega) (playGe_zero ?_)
          have : H ⟨zero, hρ⟩ (2 * y + 1) = 2 * y + 1 := H_zero_eq rfl _
          rw [this]; simp [nz]; omega
        · have hm1 : 1 ≤ nz ρ := nz_pos hρ0
          rw [hnρ] at hyt hny ht
          refine playGe_add_omega hρ hall (by omega) ?_
          have hIH := ih ⟨ρ, hρ⟩ hρlt hρ0 (2 * t + 2 - nz ρ) (ar_3a_time ht)
          refine hIH.mono (H_mono _ ?_)
          rw [Nat.le_div_iff_mul_le (by show 0 < 8 * nz ρ; omega)]
          exact ar_3a hyt hny
      by_cases hδ2 : δ = CNF.ofNat 2
      · -- 3b: last exponent `2`
        subst hδ2
        have hq : term (CNF.ofNat 2) 0 zero = osq := rfl
        rw [hq] at heq hall hnρ
        rw [nz_osq] at hnρ
        have hHa : H ⟨term e k b, hα⟩ y = H ⟨ρ, hρ⟩ (2 ^ (y + 1) * (y + 1) - 1) := by
          have := H_oadd hρ nf_osq hall y
          have h2 := H_osq y
          rw [show H ⟨osq, nf_osq⟩ y = 2 ^ (y + 1) * (y + 1) - 1 by omega] at this
          rw [← this]; congr 1; exact Subtype.ext heq
        rw [hHa, heq]
        by_cases hρ0 : ρ = zero
        · subst hρ0
          have hn5 : nz (term e k b) = 5 := by rw [hnρ]; rfl
          rw [hn5] at hyt
          refine playGe_add_osq .nil trivial (σ := t - 5) (by simp [nz]; omega) (playGe_zero ?_)
          have : H ⟨zero, hρ⟩ (2 ^ (y + 1) * (y + 1) - 1) = 2 ^ (y + 1) * (y + 1) - 1 := H_zero_eq rfl _
          rw [this]
          simp only [nz, sz_zero, cost_nil]
          exact ar_3b0 (by omega) (by omega)
        · have hm3 : 3 ≤ nz ρ := by
            cases ρ with
            | zero => exact absurd rfl hρ0
            | term f p c =>
              have hf : f ≠ zero := by
                intro hf; subst hf
                have := hall.1
                simp only [ExpLe, osq] at this
                rcases this with h | h
                · exact not_lt_zero _ h
                · simp [CNF.ofNat] at h
              exact nz_ge_three hf p c
          rw [hnρ] at hyt hny ht
          obtain ⟨hX, hfin⟩ := ar_3b hm3 hyt hny ht
          refine playGe_add_osq hρ hall (σ := t - nz ρ - 5) (by omega) ?_
          have hIH := ih ⟨ρ, hρ⟩ hρlt hρ0 _ hX
          refine hIH.mono (H_mono _ ?_)
          rw [Nat.le_div_iff_mul_le (by show 0 < 8 * nz ρ; omega)]
          exact hfin
      · -- 3c: last exponent at least `3`, or a limit
        have h2δ : lt (CNF.ofNat 2) δ := lt_two_of hδ hδ0 hδ1 hδ2
        have hfund : CNF.fund (term e k b) y = oadd ρ (wfun δ y) := by
          rw [heq, fund_oadd_opow hρ hδ hδ0 hall, fund_opow_zero]
        have hwN : NF (wfun δ y) := by
          rw [← fund_opow_zero]; exact (NF.cons hδ .nil trivial).fund y
        have hδ'2 : le (CNF.ofNat 2) (CNF.fund δ y) := by
          cases hsδ : δ.isSucc
          · refine .inl (lt_fund_of_limit y δ hδ hδ0 hsδ _ (NF.ofNat 2) h2δ ?_)
            simp [CNF.ofNat, CNF.norm]; omega
          · exact le_fund_of_isSucc y δ hδ hsδ _ (NF.ofNat 2) h2δ
        obtain ⟨j, hj⟩ : ∃ j, wfun δ y = term (CNF.fund δ y) j zero := by
          cases δ with
          | zero => exact absurd rfl hδ0
          | term f p c =>
            simp only [wfun]
            split_ifs
            · exact ⟨y, rfl⟩
            · exact ⟨0, rfl⟩
        have hallw : AllGe (wfun δ y) osq := by rw [hj]; exact ⟨hδ'2, trivial⟩
        have hallρ : AllGe ρ osq := hall.of_le (.inl (Or.inl h2δ))
        have hall' : AllGe (oadd ρ (wfun δ y)) osq := allGe_oadd hallρ hallw
        have hlN : NF (oadd ρ (wfun δ y)) :=
          hρ.oadd hwN (hall.of_le (.inl (by rw [hj]; exact Or.inl (CNF.fund_lt hδ hδ0 y))))
        have hlam0 : oadd ρ (wfun δ y) ≠ zero := by
          intro h0
          have := congrArg sz h0
          rw [sz_oadd, hj, sz_term'] at this
          simp at this
        have hβN : NF (oadd (oadd ρ (wfun δ y)) osq) := hlN.oadd nf_osq hall'
        have hβlt : lt (oadd (oadd ρ (wfun δ y)) osq) (term e k b) := by
          refine lt_of_sz_lt hβN hα ?_
          rw [heq, sz_oadd, sz_oadd, sz_oadd, List.append_assoc]
          refine List.append_left_lt ?_
          have hlt' : sz (CNF.fund δ y) < sz δ := sz_lt (hδ.fund y) (CNF.fund_lt hδ hδ0 y)
          rw [hj, sz_term', sz_osq, sz_term' δ 0 zero]
          simp only [List.replicate_zero, List.flatten_nil, sz_zero, List.append_nil, List.nil_append,
            List.cons_append, List.cons_lt_cons_iff, lt_self_iff_false, false_or, true_and, List.append_assoc]
          have := lift_append_lt hlt'
            (zl_rep_append (lift (sz (CNF.fund δ y))) j (X := [0, 1, 1]) (.inr ⟨[1, 1], rfl⟩)) []
          simpa using this
        have hp1 : 1 ≤ nz (oadd ρ (wfun δ y)) := nz_pos hlam0
        have hpb : nz (oadd ρ (wfun δ y)) ≤ (y + 1) * nz (term e k b) := by
          rw [← hfund]; exact nz_fund_le hα y
        obtain ⟨hp4, hs5, hYt, hYy⟩ := ar_3c hinf hp1 hpb hyt hny ht
        have hHa : H ⟨term e k b, hα⟩ y = H ⟨oadd ρ (wfun δ y), hlN⟩ y := by
          rw [hHlim]; congr 1; exact Subtype.ext hfund
        rw [hHa]
        refine playGe_move hβN (by omega) hβlt ?_
        generalize hp : nz (oadd ρ (wfun δ y)) = p at hp1 hpb hp4 hs5 hYt hYy
        have hζ := playGe_add_osq (ρ := zero) .nil trivial (σ := t + 1 - p - 5) (t := t + 1 - p)
          (X := 0 + 2 ^ ((t + 1 - p - 5 + 6) / 6) * (2 * (t + 1 - p - 5 + 6 - 3 * ((t + 1 - p - 5 + 6) / 6)) + 8) - 8)
          (by simp [nz]; omega) (playGe_zero (by simp [nz]))
        rw [oadd_zero_left] at hζ
        rw [show t + 1 = (t + 1 - p) + nz (oadd ρ (wfun δ y)) by omega]
        refine playGe_oadd hlN nf_osq hall' hζ ?_
        rw [hp]
        have hIH := ih ⟨oadd ρ (wfun δ y), hlN⟩ (show lt (oadd ρ (wfun δ y)) (term e k b) from
          CNF.lt_trans (lt_oadd_right hlN nf_osq hall' (by simp [osq])) hβlt) hlam0
          (0 + 2 ^ ((t + 1 - p - 5 + 6) / 6) * (2 * (t + 1 - p - 5 + 6 - 3 * ((t + 1 - p - 5 + 6) / 6)) + 8) - 8 + p)
          (by simp only; rw [hp]; exact hYt)
        refine hIH.mono (H_mono _ ?_)
        simp only
        rw [hp, Nat.le_div_iff_mul_le (by omega)]
        exact hYy
    · -- Case 2: successor (infinite)
      have hsz := sz_of_isSucc (term e k b) hα hs 0
      have hnγ : nz (term e k b) = nz (E0.fund ⟨term e k b, hα⟩ 0).1 + 1 := by
        show cost (sz (term e k b)) = cost (sz (CNF.fund (term e k b) 0)) + 1
        rw [hsz]; simp
      have hγ0 : (E0.fund ⟨term e k b, hα⟩ 0).1 ≠ zero := by
        intro h0
        rw [h0] at hnγ
        have : nz zero = 0 := rfl
        omega
      have hγlt : E0.fund ⟨term e k b, hα⟩ 0 < ⟨term e k b, hα⟩ := E0.fund_lt (by simp) 0
      rw [H_succ_eq (α := ⟨term e k b, hα⟩) (by simp) hs]
      refine playGe_move (E0.fund ⟨term e k b, hα⟩ 0).2 (by omega) hγlt ?_
      rw [hnγ] at hyt hny ht
      obtain ⟨h1, h2⟩ := ar_succ hyt hny ht
      have hIH := ih _ hγlt hγ0 (t + 1) h2
      refine hIH.mono (H_mono _ ?_)
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact h1

end PAIndepStair
