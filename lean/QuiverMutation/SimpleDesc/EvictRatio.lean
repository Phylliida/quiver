import QuiverMutation.SimpleDesc.EvictCausal
import QuiverMutation.SimpleDesc.PhaseLinRatio

/-!
# LEVICT (copy of `PhaseLinRatio.lean`): the eanchor ratio and its sums (`LPB-PROOF.md` Definition 5.5, Lemmas 5.6, 5.7)

For a listed time `t` on slot `ℓ`: `u_t = enxt t` the next listed time on `ℓ` (if any), `λ_t = A(t) − A(u_t)`,
`D_t = log₂ h_ℓ(s_t) − log₂ h_ℓ(t)`, and `μ_t = D_t + 1 + 2λ_t` (non-last) or `Z` (last).

* `eanchor_ratio` (Lemma 5.6): `h_ℓ(s_t) ≤ 2^μ_t · h_α` for every member of the group of `t` with eanchor `α`;
* `esum_Dl`, `esum_lam`, `elast_card`, `eapot_le`: the sums of Lemma 5.7.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

section Ratio

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ} {d : WData n}

open Classical in
/-- The elater listed times on the slot of `t`. -/
noncomputable def elater (F : EvFuel) (s : OSt n) (B : ℕ) (t : ℕ) : Finset ℕ :=
  (ELst F s B (ectxAt F s t).y).filter (fun t' => t < t')

open Classical in
/-- The next listed time `u_t` on the slot of `t` (`B` if there is none). -/
noncomputable def enxt (F : EvFuel) (s : OSt n) (B : ℕ) (t : ℕ) : ℕ :=
  if h : (elater F s B t).Nonempty then (elater F s B t).min' h else B

open Classical in
/-- `λ_t = A(t) − A(u_t)` for a non-last listed time, `0` for the last one. -/
noncomputable def elam (F : EvFuel) (s : OSt n) (B : ℕ) (t : ℕ) : ℝ :=
  if (elater F s B t).Nonempty then EApot F s t - EApot F s (enxt F s B t) else 0

/-- `D_t = log₂ h_ℓ(s_t) − log₂ h_ℓ(t)`. -/
noncomputable def eDl (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : ℝ :=
  Real.logb 2 ((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) -
    Real.logb 2 ((etraj F s t).h (ectxAt F s t).y : ℝ)

open Classical in
/-- The exponent of the eanchor ratio: `M_t = 2^μ_t`. -/
noncomputable def emu (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (Z : ℕ) (t : ℕ) : ℝ :=
  if (elater F s B t).Nonempty then eDl F s B d t + 1 + 2 * elam F s B t else Z

lemma enxt_spec {t : ℕ} (h : (elater F s B t).Nonempty) :
    enxt F s B t ∈ ELst F s B (ectxAt F s t).y ∧ t < enxt F s B t ∧
      ∀ t' ∈ ELst F s B (ectxAt F s t).y, t < t' → enxt F s B t ≤ t' := by
  classical
  have hm := (elater F s B t).min'_mem h
  unfold enxt; rw [dif_pos h]
  simp only [elater, mem_filter] at hm
  exact ⟨hm.1, hm.2, fun t' h1 h2 => min'_le _ _ (by simp only [elater, mem_filter]; exact ⟨h1, h2⟩)⟩

lemma efirst_le (t : ℕ) : (efirst F s B d t).1 ≤ t := by
  classical
  by_cases h : (EGrp F s B d t).Nonempty
  · exact (efirst_spec h).2 _ (efirst_spec h).1 |>.trans (egrp_spec (efirst_spec h).1).2.2.1
  · unfold efirst; rw [dif_neg h]; exact Nat.zero_le _

variable (hr : ERunOK U h₀ P F s)
include hr

lemma elogb_h_nonneg (τ : ℕ) (k : Fin n) : 0 ≤ Real.logb 2 ((etraj F s τ).h k : ℝ) := by
  apply Real.logb_nonneg (by norm_num)
  have := (hr.finv τ).pos k
  exact_mod_cast this

lemma elogb_h_anti {τ τ' : ℕ} (hle : τ ≤ τ') (k : Fin n) :
    Real.logb 2 ((etraj F s τ').h k : ℝ) ≤ Real.logb 2 ((etraj F s τ).h k : ℝ) := by
  apply Real.logb_le_logb_of_le (by norm_num)
  · have := (hr.finv τ').pos k; exact_mod_cast this
  · exact_mod_cast hr.hanti hle k

lemma eapot_anti {τ τ' : ℕ} (hle : τ ≤ τ') : EApot F s τ' ≤ EApot F s τ :=
  sum_le_sum fun k _ => elogb_h_anti hr hle k

lemma eapot_nonneg (τ : ℕ) : 0 ≤ EApot F s τ := sum_nonneg fun k _ => elogb_h_nonneg hr τ k

/-- One slot's log-height drop is at most the drop of `A`. -/
lemma eslot_le_apot {τ τ' : ℕ} (hle : τ ≤ τ') (k : Fin n) :
    Real.logb 2 ((etraj F s τ).h k : ℝ) - Real.logb 2 ((etraj F s τ').h k : ℝ) ≤ EApot F s τ - EApot F s τ' := by
  unfold EApot
  rw [← sum_sub_distrib]
  exact single_le_sum (f := fun k => Real.logb 2 ((etraj F s τ).h k : ℝ) - Real.logb 2 ((etraj F s τ').h k : ℝ))
    (fun k _ => by have := elogb_h_anti hr hle k; simp only; linarith) (mem_univ k)

lemma elam_nonneg (t : ℕ) : 0 ≤ elam F s B t := by
  classical
  unfold elam
  split_ifs with h
  · have := eapot_anti hr (enxt_spec h).2.1.le; linarith
  · exact le_rfl

lemma eDl_nonneg (t : ℕ) : 0 ≤ eDl F s B d t := by
  have := elogb_h_anti hr (efirst_le (F := F) (s := s) (B := B) (d := d) t) (ectxAt F s t).y
  unfold eDl; linarith

lemma emu_nonneg (Z t : ℕ) : 0 ≤ emu F s B d Z t := by
  classical
  unfold emu
  split_ifs
  · have := eDl_nonneg hr (B := B) (d := d) t; have := elam_nonneg hr (B := B) t; linarith
  · exact Nat.cast_nonneg Z

/-- **Lemma 5.6 (eanchor ratio)**: `h_ℓ(s_t) ≤ 2^μ_t · h_α` for every member of the group of `t` with eanchor `α`. -/
theorem eanchor_ratio (hd : EWOK F s B d) {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) {t : ℕ} {R : ℕ × ℕ}
    (hR : R ∈ EGrp F s B d t) :
    ((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) ≤
      (2 : ℝ) ^ (emu F s B d Z t) * (etraj F s R.1).h (eanchor F s d R) := by
  classical
  obtain ⟨hRs, htL, hRt, hsv, hsl⟩ := egrp_spec hR
  have href : eref F s B d R = t := (mem_filter.1 hR).2
  have hα : eanchor F s d R ∈ d.K R := eanchor_mem (hd.mem R hRs)
  have hposα : (0 : ℝ) < (etraj F s R.1).h (eanchor F s d R) := by exact_mod_cast (hr.finv R.1).pos _
  have hposs : (0 : ℝ) < (etraj F s (efirst F s B d t).1).h (ectxAt F s t).y := by
    exact_mod_cast (hr.finv _).pos _
  unfold emu
  split_ifs with hl
  · obtain ⟨huL, htu, -⟩ := enxt_spec hl
    have hns : ¬ ESurvR F s d R (enxt F s B t) := fun hs => by
      have := le_eref (d := d) (by rw [hsl]; exact huL) (by omega) hs
      omega
    obtain ⟨σ, htσ, hσu, hfail⟩ := eanchor_fail hRt hsv hns
    have htr := (hd.rw R hRs).transfer hr hRt hsv (eanchor F s d R) hα
    have hyR : (ectxAt F s R.1).y = (ectxAt F s t).y := hsl
    have hht : (etraj F s t).h (eanchor F s d R) = (etraj F s R.1).h (eanchor F s d R) := by
      rw [← eh_colAt hr, ← eh_colAt hr, htr.1]
    have h2t : 2 * (etraj F s t).h (eanchor F s d R) ≤ (etraj F s t).h (ectxAt F s t).y := by
      have := htr.2; rwa [hyR] at this
    have hpt : (0 : ℝ) < (etraj F s t).h (ectxAt F s t).y := by exact_mod_cast (hr.finv t).pos _
    have hpα : (0 : ℝ) < (etraj F s t).h (eanchor F s d R) := by exact_mod_cast (hr.finv t).pos _
    have hA0 : 0 ≤ EApot F s t - EApot F s (σ + 1) := by have := eapot_anti hr (show t ≤ σ + 1 by omega); linarith
    have hkey : Real.logb 2 (((etraj F s t).h (ectxAt F s t).y : ℝ) / (etraj F s t).h (eanchor F s d R)) ≤
        1 + 2 * (EApot F s t - EApot F s (σ + 1)) := by
      by_cases hch : col (etraj F s (σ + 1)).Mt (eanchor F s d R) = col (etraj F s σ).Mt (eanchor F s d R)
      · have hlt : (etraj F s (σ + 1)).h (ectxAt F s t).y < 2 * (etraj F s (σ + 1)).h (eanchor F s d R) := by
          unfold EFailA at hfail
          rw [hsl] at hfail
          simp only [not_and, not_le] at hfail
          exact hfail hch
        have hmono := hr.hanti (show t ≤ σ + 1 by omega) (eanchor F s d R)
        have hlt' : ((etraj F s (σ + 1)).h (ectxAt F s t).y : ℝ) / 2 < (etraj F s t).h (eanchor F s d R) := by
          have : ((etraj F s (σ + 1)).h (ectxAt F s t).y : ℝ) < 2 * (etraj F s t).h (eanchor F s d R) := by
            exact_mod_cast lt_of_lt_of_le hlt (by omega)
          linarith
        have hpσ : (0 : ℝ) < (etraj F s (σ + 1)).h (ectxAt F s t).y := by exact_mod_cast (hr.finv _).pos _
        have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt'
        rw [Real.logb_div (ne_of_gt hpσ) (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlog
        have hsl' := eslot_le_apot hr (show t ≤ σ + 1 by omega) (ectxAt F s t).y
        rw [Real.logb_div (ne_of_gt hpt) (ne_of_gt hpα)]
        linarith
      · exact eanchor_causal hr (elst_spec htL).2.1 h2t htσ hch
    have hAu : EApot F s (enxt F s B t) ≤ EApot F s (σ + 1) := eapot_anti hr (by omega)
    have hlam : elam F s B t = EApot F s t - EApot F s (enxt F s B t) := by unfold elam; rw [if_pos hl]
    have hratio : Real.logb 2 (((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) /
        (etraj F s R.1).h (eanchor F s d R)) ≤ eDl F s B d t + 1 + 2 * elam F s B t := by
      rw [Real.logb_div (ne_of_gt hposs) (ne_of_gt hposα)]
      rw [Real.logb_div (ne_of_gt hpt) (ne_of_gt hpα), hht] at hkey
      unfold eDl; rw [hlam]; linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) (div_pos hposs hposα), div_le_iff₀ hposα] at hratio
    exact hratio
  · rw [Real.rpow_natCast]
    have h1 : (etraj F s (efirst F s B d t).1).h (ectxAt F s t).y ≤ (etraj F s 0).h (ectxAt F s t).y :=
      hr.hanti (Nat.zero_le _) _
    have h2 := hZ (ectxAt F s t).y
    have h3 : (1 : ℝ) ≤ (etraj F s R.1).h (eanchor F s d R) := by
      have := (hr.finv R.1).pos (eanchor F s d R); exact_mod_cast this
    have h4 : ((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) < 2 ^ Z := by
      exact_mod_cast lt_of_le_of_lt h1 h2
    have h5 : (0 : ℝ) < 2 ^ Z := by positivity
    nlinarith

/-! ### Sums (Lemma 5.7) -/

/-- `log₂ h_k(0) ≤ Z`. -/
lemma elogb_h0_le {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) (k : Fin n) :
    Real.logb 2 ((etraj F s 0).h k : ℝ) ≤ Z := by
  have hp : (0 : ℝ) < (etraj F s 0).h k := by exact_mod_cast (hr.finv 0).pos k
  rw [Real.logb_le_iff_le_rpow (by norm_num) hp, Real.rpow_natCast]
  have := hZ k
  exact_mod_cast this.le

lemma eapot_le {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) : EApot F s 0 ≤ n * Z := by
  unfold EApot
  calc ∑ k, Real.logb 2 ((etraj F s 0).h k : ℝ) ≤ ∑ _k : Fin n, (Z : ℝ) :=
        sum_le_sum fun k _ => elogb_h0_le hr hZ k
    _ = n * Z := by simp

/-- `Σ_t D_t ≤ (n − 1) log₂ h_ℓ(0)` over the groups on `ℓ` (overlap). -/
theorem esum_Dl (hd : EWOK F s B d) (ℓ : Fin n) :
    ∑ t ∈ (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty), eDl F s B d t ≤
      ((n - 1 : ℕ) : ℝ) * Real.logb 2 ((etraj F s 0).h ℓ : ℝ) := by
  classical
  set f : ℕ → ℝ := fun τ => Real.logb 2 ((etraj F s τ).h ℓ : ℝ) - Real.logb 2 ((etraj F s (τ + 1)).h ℓ : ℝ)
  have hf : ∀ τ, 0 ≤ f τ := fun τ => by have := elogb_h_anti hr (Nat.le_succ τ) ℓ; simp only [f]; linarith
  have h1 := eoverlap_sum hr hd ℓ f hf
  have e : ∀ t ∈ (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty),
      eDl F s B d t = ∑ τ ∈ Ico (efirst F s B d t).1 t, f τ := fun t ht => by
    have hy : (ectxAt F s t).y = ℓ := (elst_spec (mem_filter.1 ht).1).1
    rw [sum_Ico_tele (fun τ => Real.logb 2 ((etraj F s τ).h ℓ : ℝ)) (efirst_le t)]
    unfold eDl; rw [hy]
  rw [sum_congr rfl e]
  have e2 : ∑ τ ∈ range B, f τ = Real.logb 2 ((etraj F s 0).h ℓ : ℝ) - Real.logb 2 ((etraj F s B).h ℓ : ℝ) := by
    rw [range_eq_Ico]; exact sum_Ico_tele (fun τ => Real.logb 2 ((etraj F s τ).h ℓ : ℝ)) (Nat.zero_le B)
  rw [e2] at h1
  have h3 := elogb_h_nonneg hr B ℓ
  have h4 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `Σ_t λ_t ≤ A(0)` over the listed times on `ℓ` (disjoint windows `[t, u_t)`). -/
theorem esum_lam (ℓ : Fin n) (T : Finset ℕ) (hT : T ⊆ ELst F s B ℓ) :
    ∑ t ∈ T, elam F s B t ≤ EApot F s 0 := by
  classical
  set f : ℕ → ℝ := fun τ => EApot F s τ - EApot F s (τ + 1)
  have hf : ∀ τ, 0 ≤ f τ := fun τ => by have := eapot_anti hr (Nat.le_succ τ); simp only [f]; linarith
  have e : ∀ t ∈ T, elam F s B t =
      ∑ τ ∈ range B, if (elater F s B t).Nonempty ∧ t ≤ τ ∧ τ < enxt F s B t then f τ else 0 := fun t ht => by
    rw [← sum_filter]
    unfold elam
    split_ifs with hl
    · obtain ⟨huL, htu, -⟩ := enxt_spec hl
      have huB : enxt F s B t < B := (elst_spec huL).2.2
      rw [← sum_Ico_tele (fun τ => EApot F s τ) htu.le]
      congr 1; ext τ; simp only [mem_Ico, mem_filter, mem_range, hl, true_and]; omega
    · symm; apply sum_eq_zero; intro τ hτ; simp [hl] at hτ
  rw [sum_congr rfl e, sum_comm]
  have hcount : ∀ τ, ∑ t ∈ T, (if (elater F s B t).Nonempty ∧ t ≤ τ ∧ τ < enxt F s B t then f τ else 0) ≤ f τ := by
    intro τ
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hle : (T.filter (fun t => (elater F s B t).Nonempty ∧ t ≤ τ ∧ τ < enxt F s B t)).card ≤ 1 := by
      rw [card_le_one]
      intro t₁ h₁ t₂ h₂
      simp only [mem_filter] at h₁ h₂
      have hy₁ : (ectxAt F s t₁).y = ℓ := (elst_spec (hT h₁.1)).1
      have hy₂ : (ectxAt F s t₂).y = ℓ := (elst_spec (hT h₂.1)).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := (enxt_spec h₁.2.1).2.2 t₂ (by rw [hy₁]; exact hT h₂.1) hlt; omega
      · have := (enxt_spec h₂.2.1).2.2 t₁ (by rw [hy₂]; exact hT h₁.1) hlt; omega
    have : ((T.filter (fun t => (elater F s B t).Nonempty ∧ t ≤ τ ∧ τ < enxt F s B t)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle
    nlinarith [hf τ]
  calc ∑ τ ∈ range B, ∑ t ∈ T, (if (elater F s B t).Nonempty ∧ t ≤ τ ∧ τ < enxt F s B t then f τ else 0)
      ≤ ∑ τ ∈ range B, f τ := sum_le_sum fun τ _ => hcount τ
    _ = EApot F s 0 - EApot F s B := by rw [range_eq_Ico]; exact sum_Ico_tele (fun τ => EApot F s τ) (Nat.zero_le B)
    _ ≤ EApot F s 0 := by have := eapot_nonneg hr B; linarith

omit hr in
/-- At most one last listed time per slot. -/
theorem elast_card (ℓ : Fin n) :
    ((ELst F s B ℓ).filter (fun t => ¬ (elater F s B t).Nonempty)).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro t₁ h₁ t₂ h₂
  simp only [mem_filter] at h₁ h₂
  have hy₁ : (ectxAt F s t₁).y = ℓ := (elst_spec h₁.1).1
  have hy₂ : (ectxAt F s t₂).y = ℓ := (elst_spec h₂.1).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h₁.2 ⟨t₂, by simp only [elater, mem_filter]; rw [hy₁]; exact ⟨h₂.1, hlt⟩⟩
  · exact h₂.2 ⟨t₁, by simp only [elater, mem_filter]; rw [hy₂]; exact ⟨h₁.1, hlt⟩⟩

end Ratio

end QuiverMutation.SimpleDesc.Evict
