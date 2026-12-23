import QuiverMutation.SimpleDesc.PhaseLinCausal

/-!
# LPB: the anchor ratio and its sums (`LPB-PROOF.md` Definition 5.5, Lemmas 5.6, 5.7)

For a listed time `t` on slot `ℓ`: `u_t = nxt t` the next listed time on `ℓ` (if any), `λ_t = A(t) − A(u_t)`,
`D_t = log₂ h_ℓ(s_t) − log₂ h_ℓ(t)`, and `μ_t = D_t + 1 + 2λ_t` (non-last) or `Z` (last).

* `anchor_ratio` (Lemma 5.6): `h_ℓ(s_t) ≤ 2^μ_t · h_α` for every member of the group of `t` with anchor `α`;
* `sum_Dl`, `sum_lam`, `last_card`, `apot_le`: the sums of Lemma 5.7.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

/-- Telescoping over an interval. -/
lemma sum_Ico_tele (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) : ∑ τ ∈ Ico a b, (g τ - g (τ + 1)) = g a - g b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

section Ratio

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n} {B : ℕ} {d : WData n}

open Classical in
/-- The later listed times on the slot of `t`. -/
noncomputable def later (F : Fuel) (s : OSt n) (B : ℕ) (t : ℕ) : Finset ℕ :=
  (Lst F s B (ctxAt F s t).y).filter (fun t' => t < t')

open Classical in
/-- The next listed time `u_t` on the slot of `t` (`B` if there is none). -/
noncomputable def nxt (F : Fuel) (s : OSt n) (B : ℕ) (t : ℕ) : ℕ :=
  if h : (later F s B t).Nonempty then (later F s B t).min' h else B

open Classical in
/-- `λ_t = A(t) − A(u_t)` for a non-last listed time, `0` for the last one. -/
noncomputable def lam (F : Fuel) (s : OSt n) (B : ℕ) (t : ℕ) : ℝ :=
  if (later F s B t).Nonempty then Apot F s t - Apot F s (nxt F s B t) else 0

/-- `D_t = log₂ h_ℓ(s_t) − log₂ h_ℓ(t)`. -/
noncomputable def Dl (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : ℝ :=
  Real.logb 2 ((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) -
    Real.logb 2 ((traj F s t).h (ctxAt F s t).y : ℝ)

open Classical in
/-- The exponent of the anchor ratio: `M_t = 2^μ_t`. -/
noncomputable def mu (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (Z : ℕ) (t : ℕ) : ℝ :=
  if (later F s B t).Nonempty then Dl F s B d t + 1 + 2 * lam F s B t else Z

lemma nxt_spec {t : ℕ} (h : (later F s B t).Nonempty) :
    nxt F s B t ∈ Lst F s B (ctxAt F s t).y ∧ t < nxt F s B t ∧
      ∀ t' ∈ Lst F s B (ctxAt F s t).y, t < t' → nxt F s B t ≤ t' := by
  classical
  have hm := (later F s B t).min'_mem h
  unfold nxt; rw [dif_pos h]
  simp only [later, mem_filter] at hm
  exact ⟨hm.1, hm.2, fun t' h1 h2 => min'_le _ _ (by simp only [later, mem_filter]; exact ⟨h1, h2⟩)⟩

lemma first_le (t : ℕ) : (first F s B d t).1 ≤ t := by
  classical
  by_cases h : (Grp F s B d t).Nonempty
  · exact (first_spec h).2 _ (first_spec h).1 |>.trans (grp_spec (first_spec h).1).2.2.1
  · unfold first; rw [dif_neg h]; exact Nat.zero_le _

variable (hr : RunOK U h₀ P F s)
include hr

lemma logb_h_nonneg (τ : ℕ) (k : Fin n) : 0 ≤ Real.logb 2 ((traj F s τ).h k : ℝ) := by
  apply Real.logb_nonneg (by norm_num)
  have := (hr.finv τ).pos k
  exact_mod_cast this

lemma logb_h_anti {τ τ' : ℕ} (hle : τ ≤ τ') (k : Fin n) :
    Real.logb 2 ((traj F s τ').h k : ℝ) ≤ Real.logb 2 ((traj F s τ).h k : ℝ) := by
  apply Real.logb_le_logb_of_le (by norm_num)
  · have := (hr.finv τ').pos k; exact_mod_cast this
  · exact_mod_cast hr.hanti hle k

lemma apot_anti {τ τ' : ℕ} (hle : τ ≤ τ') : Apot F s τ' ≤ Apot F s τ :=
  sum_le_sum fun k _ => logb_h_anti hr hle k

lemma apot_nonneg (τ : ℕ) : 0 ≤ Apot F s τ := sum_nonneg fun k _ => logb_h_nonneg hr τ k

/-- One slot's log-height drop is at most the drop of `A`. -/
lemma slot_le_apot {τ τ' : ℕ} (hle : τ ≤ τ') (k : Fin n) :
    Real.logb 2 ((traj F s τ).h k : ℝ) - Real.logb 2 ((traj F s τ').h k : ℝ) ≤ Apot F s τ - Apot F s τ' := by
  unfold Apot
  rw [← sum_sub_distrib]
  exact single_le_sum (f := fun k => Real.logb 2 ((traj F s τ).h k : ℝ) - Real.logb 2 ((traj F s τ').h k : ℝ))
    (fun k _ => by have := logb_h_anti hr hle k; simp only; linarith) (mem_univ k)

lemma lam_nonneg (t : ℕ) : 0 ≤ lam F s B t := by
  classical
  unfold lam
  split_ifs with h
  · have := apot_anti hr (nxt_spec h).2.1.le; linarith
  · exact le_rfl

lemma Dl_nonneg (t : ℕ) : 0 ≤ Dl F s B d t := by
  have := logb_h_anti hr (first_le (F := F) (s := s) (B := B) (d := d) t) (ctxAt F s t).y
  unfold Dl; linarith

lemma mu_nonneg (Z t : ℕ) : 0 ≤ mu F s B d Z t := by
  classical
  unfold mu
  split_ifs
  · have := Dl_nonneg hr (B := B) (d := d) t; have := lam_nonneg hr (B := B) t; linarith
  · exact Nat.cast_nonneg Z

/-- **Lemma 5.6 (anchor ratio)**: `h_ℓ(s_t) ≤ 2^μ_t · h_α` for every member of the group of `t` with anchor `α`. -/
theorem anchor_ratio (hd : WOK F s B d) {Z : ℕ} (hZ : ∀ k, (traj F s 0).h k < 2 ^ Z) {t : ℕ} {R : ℕ × ℕ}
    (hR : R ∈ Grp F s B d t) :
    ((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) ≤
      (2 : ℝ) ^ (mu F s B d Z t) * (traj F s R.1).h (anchor F s d R) := by
  classical
  obtain ⟨hRs, htL, hRt, hsv, hsl⟩ := grp_spec hR
  have href : ref F s B d R = t := (mem_filter.1 hR).2
  have hα : anchor F s d R ∈ d.K R := anchor_mem (hd.mem R hRs)
  have hposα : (0 : ℝ) < (traj F s R.1).h (anchor F s d R) := by exact_mod_cast (hr.finv R.1).pos _
  have hposs : (0 : ℝ) < (traj F s (first F s B d t).1).h (ctxAt F s t).y := by
    exact_mod_cast (hr.finv _).pos _
  unfold mu
  split_ifs with hl
  · obtain ⟨huL, htu, -⟩ := nxt_spec hl
    have hns : ¬ SurvR F s d R (nxt F s B t) := fun hs => by
      have := le_ref (d := d) (by rw [hsl]; exact huL) (by omega) hs
      omega
    obtain ⟨σ, htσ, hσu, hfail⟩ := anchor_fail hRt hsv hns
    have htr := (hd.rw R hRs).transfer hr hRt hsv (anchor F s d R) hα
    have hyR : (ctxAt F s R.1).y = (ctxAt F s t).y := hsl
    have hht : (traj F s t).h (anchor F s d R) = (traj F s R.1).h (anchor F s d R) := by
      rw [← h_colAt hr, ← h_colAt hr, htr.1]
    have h2t : 2 * (traj F s t).h (anchor F s d R) ≤ (traj F s t).h (ctxAt F s t).y := by
      have := htr.2; rwa [hyR] at this
    have hpt : (0 : ℝ) < (traj F s t).h (ctxAt F s t).y := by exact_mod_cast (hr.finv t).pos _
    have hpα : (0 : ℝ) < (traj F s t).h (anchor F s d R) := by exact_mod_cast (hr.finv t).pos _
    have hA0 : 0 ≤ Apot F s t - Apot F s (σ + 1) := by have := apot_anti hr (show t ≤ σ + 1 by omega); linarith
    have hkey : Real.logb 2 (((traj F s t).h (ctxAt F s t).y : ℝ) / (traj F s t).h (anchor F s d R)) ≤
        1 + 2 * (Apot F s t - Apot F s (σ + 1)) := by
      by_cases hch : col (traj F s (σ + 1)).Mt (anchor F s d R) = col (traj F s σ).Mt (anchor F s d R)
      · have hlt : (traj F s (σ + 1)).h (ctxAt F s t).y < 2 * (traj F s (σ + 1)).h (anchor F s d R) := by
          unfold FailA at hfail
          rw [hsl] at hfail
          simp only [not_and, not_le] at hfail
          exact hfail hch
        have hmono := hr.hanti (show t ≤ σ + 1 by omega) (anchor F s d R)
        have hlt' : ((traj F s (σ + 1)).h (ctxAt F s t).y : ℝ) / 2 < (traj F s t).h (anchor F s d R) := by
          have : ((traj F s (σ + 1)).h (ctxAt F s t).y : ℝ) < 2 * (traj F s t).h (anchor F s d R) := by
            exact_mod_cast lt_of_lt_of_le hlt (by omega)
          linarith
        have hpσ : (0 : ℝ) < (traj F s (σ + 1)).h (ctxAt F s t).y := by exact_mod_cast (hr.finv _).pos _
        have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt'
        rw [Real.logb_div (ne_of_gt hpσ) (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlog
        have hsl' := slot_le_apot hr (show t ≤ σ + 1 by omega) (ctxAt F s t).y
        rw [Real.logb_div (ne_of_gt hpt) (ne_of_gt hpα)]
        linarith
      · exact anchor_causal hr (lst_spec htL).2.1 h2t htσ hch
    have hAu : Apot F s (nxt F s B t) ≤ Apot F s (σ + 1) := apot_anti hr (by omega)
    have hlam : lam F s B t = Apot F s t - Apot F s (nxt F s B t) := by unfold lam; rw [if_pos hl]
    have hratio : Real.logb 2 (((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) /
        (traj F s R.1).h (anchor F s d R)) ≤ Dl F s B d t + 1 + 2 * lam F s B t := by
      rw [Real.logb_div (ne_of_gt hposs) (ne_of_gt hposα)]
      rw [Real.logb_div (ne_of_gt hpt) (ne_of_gt hpα), hht] at hkey
      unfold Dl; rw [hlam]; linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) (div_pos hposs hposα), div_le_iff₀ hposα] at hratio
    exact hratio
  · rw [Real.rpow_natCast]
    have h1 : (traj F s (first F s B d t).1).h (ctxAt F s t).y ≤ (traj F s 0).h (ctxAt F s t).y :=
      hr.hanti (Nat.zero_le _) _
    have h2 := hZ (ctxAt F s t).y
    have h3 : (1 : ℝ) ≤ (traj F s R.1).h (anchor F s d R) := by
      have := (hr.finv R.1).pos (anchor F s d R); exact_mod_cast this
    have h4 : ((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) < 2 ^ Z := by
      exact_mod_cast lt_of_le_of_lt h1 h2
    have h5 : (0 : ℝ) < 2 ^ Z := by positivity
    nlinarith

/-! ### Sums (Lemma 5.7) -/

/-- `log₂ h_k(0) ≤ Z`. -/
lemma logb_h0_le {Z : ℕ} (hZ : ∀ k, (traj F s 0).h k < 2 ^ Z) (k : Fin n) :
    Real.logb 2 ((traj F s 0).h k : ℝ) ≤ Z := by
  have hp : (0 : ℝ) < (traj F s 0).h k := by exact_mod_cast (hr.finv 0).pos k
  rw [Real.logb_le_iff_le_rpow (by norm_num) hp, Real.rpow_natCast]
  have := hZ k
  exact_mod_cast this.le

lemma apot_le {Z : ℕ} (hZ : ∀ k, (traj F s 0).h k < 2 ^ Z) : Apot F s 0 ≤ n * Z := by
  unfold Apot
  calc ∑ k, Real.logb 2 ((traj F s 0).h k : ℝ) ≤ ∑ _k : Fin n, (Z : ℝ) :=
        sum_le_sum fun k _ => logb_h0_le hr hZ k
    _ = n * Z := by simp

/-- `Σ_t D_t ≤ (n − 1) log₂ h_ℓ(0)` over the groups on `ℓ` (overlap). -/
theorem sum_Dl (hd : WOK F s B d) (ℓ : Fin n) :
    ∑ t ∈ (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty), Dl F s B d t ≤
      ((n - 1 : ℕ) : ℝ) * Real.logb 2 ((traj F s 0).h ℓ : ℝ) := by
  classical
  set f : ℕ → ℝ := fun τ => Real.logb 2 ((traj F s τ).h ℓ : ℝ) - Real.logb 2 ((traj F s (τ + 1)).h ℓ : ℝ)
  have hf : ∀ τ, 0 ≤ f τ := fun τ => by have := logb_h_anti hr (Nat.le_succ τ) ℓ; simp only [f]; linarith
  have h1 := overlap_sum hr hd ℓ f hf
  have e : ∀ t ∈ (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty),
      Dl F s B d t = ∑ τ ∈ Ico (first F s B d t).1 t, f τ := fun t ht => by
    have hy : (ctxAt F s t).y = ℓ := (lst_spec (mem_filter.1 ht).1).1
    rw [sum_Ico_tele (fun τ => Real.logb 2 ((traj F s τ).h ℓ : ℝ)) (first_le t)]
    unfold Dl; rw [hy]
  rw [sum_congr rfl e]
  have e2 : ∑ τ ∈ range B, f τ = Real.logb 2 ((traj F s 0).h ℓ : ℝ) - Real.logb 2 ((traj F s B).h ℓ : ℝ) := by
    rw [range_eq_Ico]; exact sum_Ico_tele (fun τ => Real.logb 2 ((traj F s τ).h ℓ : ℝ)) (Nat.zero_le B)
  rw [e2] at h1
  have h3 := logb_h_nonneg hr B ℓ
  have h4 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `Σ_t λ_t ≤ A(0)` over the listed times on `ℓ` (disjoint windows `[t, u_t)`). -/
theorem sum_lam (ℓ : Fin n) (T : Finset ℕ) (hT : T ⊆ Lst F s B ℓ) :
    ∑ t ∈ T, lam F s B t ≤ Apot F s 0 := by
  classical
  set f : ℕ → ℝ := fun τ => Apot F s τ - Apot F s (τ + 1)
  have hf : ∀ τ, 0 ≤ f τ := fun τ => by have := apot_anti hr (Nat.le_succ τ); simp only [f]; linarith
  have e : ∀ t ∈ T, lam F s B t =
      ∑ τ ∈ range B, if (later F s B t).Nonempty ∧ t ≤ τ ∧ τ < nxt F s B t then f τ else 0 := fun t ht => by
    rw [← sum_filter]
    unfold lam
    split_ifs with hl
    · obtain ⟨huL, htu, -⟩ := nxt_spec hl
      have huB : nxt F s B t < B := (lst_spec huL).2.2
      rw [← sum_Ico_tele (fun τ => Apot F s τ) htu.le]
      congr 1; ext τ; simp only [mem_Ico, mem_filter, mem_range, hl, true_and]; omega
    · symm; apply sum_eq_zero; intro τ hτ; simp [hl] at hτ
  rw [sum_congr rfl e, sum_comm]
  have hcount : ∀ τ, ∑ t ∈ T, (if (later F s B t).Nonempty ∧ t ≤ τ ∧ τ < nxt F s B t then f τ else 0) ≤ f τ := by
    intro τ
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hle : (T.filter (fun t => (later F s B t).Nonempty ∧ t ≤ τ ∧ τ < nxt F s B t)).card ≤ 1 := by
      rw [card_le_one]
      intro t₁ h₁ t₂ h₂
      simp only [mem_filter] at h₁ h₂
      have hy₁ : (ctxAt F s t₁).y = ℓ := (lst_spec (hT h₁.1)).1
      have hy₂ : (ctxAt F s t₂).y = ℓ := (lst_spec (hT h₂.1)).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := (nxt_spec h₁.2.1).2.2 t₂ (by rw [hy₁]; exact hT h₂.1) hlt; omega
      · have := (nxt_spec h₂.2.1).2.2 t₁ (by rw [hy₂]; exact hT h₁.1) hlt; omega
    have : ((T.filter (fun t => (later F s B t).Nonempty ∧ t ≤ τ ∧ τ < nxt F s B t)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle
    nlinarith [hf τ]
  calc ∑ τ ∈ range B, ∑ t ∈ T, (if (later F s B t).Nonempty ∧ t ≤ τ ∧ τ < nxt F s B t then f τ else 0)
      ≤ ∑ τ ∈ range B, f τ := sum_le_sum fun τ _ => hcount τ
    _ = Apot F s 0 - Apot F s B := by rw [range_eq_Ico]; exact sum_Ico_tele (fun τ => Apot F s τ) (Nat.zero_le B)
    _ ≤ Apot F s 0 := by have := apot_nonneg hr B; linarith

omit hr in
/-- At most one last listed time per slot. -/
theorem last_card (ℓ : Fin n) :
    ((Lst F s B ℓ).filter (fun t => ¬ (later F s B t).Nonempty)).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro t₁ h₁ t₂ h₂
  simp only [mem_filter] at h₁ h₂
  have hy₁ : (ctxAt F s t₁).y = ℓ := (lst_spec h₁.1).1
  have hy₂ : (ctxAt F s t₂).y = ℓ := (lst_spec h₂.1).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h₁.2 ⟨t₂, by simp only [later, mem_filter]; rw [hy₁]; exact ⟨h₂.1, hlt⟩⟩
  · exact h₂.2 ⟨t₁, by simp only [later, mem_filter]; rw [hy₂]; exact ⟨h₁.1, hlt⟩⟩

end Ratio

end QuiverMutation.SimpleDesc.Phase
