import QuiverMutation.SimpleDesc.EvictIncGroups
import QuiverMutation.SimpleDesc.EvictIncWin
import QuiverMutation.SimpleDesc.EvictIncCount

/-!
# LEVICT §7: the fold items as tracked items; Lemma 7.4 and the bounds of the recorded values

The large continuing folds `FIs F s B` with their supports `fK F s` satisfy `GOK` (`fis_gok`), so the generic groups
of `EvictIncGroups.lean` apply to them (`LEVICT-PROOF.md` §7, "Grouping").

* `fht_anti`: the height of the tracked vector after a fold does not increase along a later fold of the same slot with
  no `ℓ`-drop in between;
* `fnu_upper` (**Lemma 7.4**): for a member `σ` of the group of `t` with anchor `a`, `64 m_σ L_σ < 2^μ_t`, and the
  recorded value satisfies `ν_σ ≤ h_ℓ(s_t)(8n + 2^μ_t/64)`;
* `fnu_lower`: `ν_σ > (279/32) h_ℓ(t)`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge EvictInc

variable {n : ℕ}

section Chain

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}

/-- The height of the tracked vector just after the fold of item `R`. -/
def fht (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : ℤ :=
  (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1))

variable (hr : ERunOK U h₀ P F s)
include hr

/-- The fold items are admissible tracked items. -/
theorem fis_gok : GOK F s B (FIs F s B) (fK F s) := by
  refine ⟨fun R hR => (mem_FIs.1 hR).1.1, fun R hR => (mem_FIs.1 hR).2.1, fun R hR => ?_, fun R hR => ?_,
    fun R hR => (fis_local hr hR).2.2.2.2.2.2.2⟩
  · have h1 := (mem_FIs.1 hR).1.2
    have h2 : F.adm ≤ F.adm * n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
    omega
  · obtain ⟨o, ho, -⟩ := (fis_local hr hR).2.2.1
    exact ⟨o, ho⟩

/-- `ht` is antitone in the subtraction vector. -/
lemma ht_anti_W {τ : ℕ} {W W' : Vec n} (h : ∀ l, W l ≤ W' l) :
    (ectxAt F s τ).ht W' ≤ (ectxAt F s τ).ht W := by
  unfold Ctx.ht
  have : (ectxAt F s τ).h ⬝ᵥ W ≤ (ectxAt F s τ).h ⬝ᵥ W' := by
    unfold dotProduct
    refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l) ?_
    have := (hr.finv τ).pos l
    exact this.le
  linarith

lemma ht_le_H {τ : ℕ} {W : Vec n} (h : ∀ l, 0 ≤ W l) :
    (ectxAt F s τ).ht W ≤ (etraj F s τ).h (ectxAt F s τ).y := by
  have := ht_anti_W hr (τ := τ) (W := 0) (W' := W) h
  have e : (ectxAt F s τ).ht 0 = (etraj F s τ).h (ectxAt F s τ).y := by
    simp only [Ctx.ht, dotProduct_zero, sub_zero]; rfl
  linarith

/-- **Heights along a segment**: the height after a later fold of the same slot, with no `ℓ`-drop in between, is at
most the height after the earlier fold. -/
theorem fht_anti {R R' : ℕ × ℕ} (hR : R ∈ FIs F s B) (hR' : R' ∈ FIs F s B)
    (hy : (ectxAt F s R'.1).y = (ectxAt F s R.1).y) (hlex : R.1 < R'.1 ∨ (R.1 = R'.1 ∧ R.2 < R'.2))
    (hnd : ENoDrop F s (ectxAt F s R.1).y R.1 R'.1) : fht F s R' ≤ fht F s R := by
  obtain ⟨-, hC, -⟩ := mem_FIs.1 hR
  obtain ⟨-, hC', -⟩ := mem_FIs.1 hR'
  obtain ⟨-, -, hlt⟩ := fis_fold hR
  obtain ⟨-, -, hlt'⟩ := fis_fold hR'
  obtain ⟨hnn, -, hmo⟩ := ews_facts hr hC
  obtain ⟨hnn', -, hmo'⟩ := ews_facts hr hC'
  unfold fht
  rcases hlex with h | ⟨h1, h2⟩
  · have hN : EIsNext F (etraj F s R.1) := hC'.1 R.1 h
    have hcol := nodrop_col hr hC rfl hN (hnd R.1 le_rfl h)
    have a1 := ht_le_H hr (τ := R'.1) (hnn' (R'.2 + 1) hlt')
    rw [hy] at a1
    have a2 := hr.hanti (show R.1 + 1 ≤ R'.1 by omega) (ectxAt F s R.1).y
    have a3 : (etraj F s (R.1 + 1)).h (ectxAt F s R.1).y =
        (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F ((ectxAt F s R.1).nadm F)) := by
      rw [← eh_colAt hr, hcol, ht_eq hr.hU (hr.finv R.1)]; rfl
    have a4 := ht_anti_W hr (τ := R.1) (hmo (R.2 + 1) _ hlt le_rfl)
    linarith
  · rw [← h1] at hlt' ⊢
    exact ht_anti_W hr (hmo _ _ (by omega) hlt')

/-- **Lemma 7.4 (anchor)** and the upper bound of the recorded value: a member `R` of the group of `t` has
`64 |J_R| L_R < 2^μ_t` and `ν_R ≤ h_ℓ(s_t)(8n + 2^μ_t/64)`. -/
theorem fnu_upper {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) {t : ℕ} {R : ℕ × ℕ}
    (hR : R ∈ gGrp F s (FIs F s B) (fK F s) t) :
    64 * ((fK F s R).card : ℝ) * (fL F s R : ℝ) < (2 : ℝ) ^ (gmu F s (FIs F s B) (fK F s) Z t) ∧
    (fnu F s R : ℝ) ≤ ((etraj F s (gfirst F s (FIs F s B) (fK F s) t).1).h (ectxAt F s t).y : ℝ) *
      (8 * n + (2 : ℝ) ^ (gmu F s (FIs F s B) (fK F s) Z t) / 64) := by
  have hg : GOK F s B (FIs F s B) (fK F s) := fis_gok hr
  obtain ⟨hRs, -, -, -, hsl⟩ := ggrp_spec hg hR
  obtain ⟨-, hC, -⟩ := mem_FIs.1 hRs
  obtain ⟨-, -, hlt⟩ := fis_fold hRs
  obtain ⟨-, -, -, hnu, hht, hL, hlg, -⟩ := fis_local hr hRs
  obtain ⟨hnn, -, hmo⟩ := ews_facts hr hC
  have hrat := ganchor_ratio hr hg hZ hR
  have ha : ganchor F s (fK F s) R ∈ fK F s R := ganchor_mem (hg.ne R hRs)
  have hfs : (gfirst F s (FIs F s B) (fK F s) t).1 ≤ R.1 := (gfirst_spec hg ⟨R, hR⟩).2 R hR
  -- the heights
  have hHs : (etraj F s R.1).h (ectxAt F s R.1).y ≤
      (etraj F s (gfirst F s (FIs F s B) (fK F s) t).1).h (ectxAt F s t).y := by
    have : (ectxAt F s R.1).y = (ectxAt F s t).y := hsl
    rw [this]; exact hr.hanti hfs _
  have hW0 := ht_le_H hr (τ := R.1) (hnn R.2 hlt.le)
  have hW1 := ht_le_H hr (τ := R.1) (hnn (R.2 + 1) hlt)
  have hΔ : ∀ l, (ectxAt F s R.1).ewsq F R.2 l ≤ (ectxAt F s R.1).ewsq F (R.2 + 1) l :=
    hmo R.2 (R.2 + 1) (Nat.le_succ _) hlt
  have e : (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F R.2) -
      (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) =
      ∑ l, (etraj F s R.1).h l * ((ectxAt F s R.1).ewsq F (R.2 + 1) l - (ectxAt F s R.1).ewsq F R.2 l) := by
    have hce : (ectxAt F s R.1).h = (etraj F s R.1).h := rfl
    simp only [Ctx.ht, hce, dotProduct, mul_sub, sum_sub_distrib]; ring
  have hsingle : (etraj F s R.1).h (ganchor F s (fK F s) R) *
      ((ectxAt F s R.1).ewsq F (R.2 + 1) (ganchor F s (fK F s) R) -
        (ectxAt F s R.1).ewsq F R.2 (ganchor F s (fK F s) R)) ≤
      ∑ l, (etraj F s R.1).h l * ((ectxAt F s R.1).ewsq F (R.2 + 1) l - (ectxAt F s R.1).ewsq F R.2 l) :=
    single_le_sum (f := fun l => (etraj F s R.1).h l *
        ((ectxAt F s R.1).ewsq F (R.2 + 1) l - (ectxAt F s R.1).ewsq F R.2 l))
      (fun l _ => mul_nonneg ((hr.finv R.1).pos l).le (by have := hΔ l; omega)) (mem_univ _)
  -- in `ℝ`
  set ha' : ℝ := ((etraj F s R.1).h (ganchor F s (fK F s) R) : ℝ) with hha'
  set Δ : ℝ := (((ectxAt F s R.1).ewsq F (R.2 + 1) (ganchor F s (fK F s) R) -
    (ectxAt F s R.1).ewsq F R.2 (ganchor F s (fK F s) R) : ℤ) : ℝ) with hΔdef
  set H : ℝ := ((etraj F s R.1).h (ectxAt F s R.1).y : ℝ) with hH
  set hs : ℝ := ((etraj F s (gfirst F s (FIs F s B) (fK F s) t).1).h (ectxAt F s t).y : ℝ) with hhs
  set M : ℝ := (2 : ℝ) ^ (gmu F s (FIs F s B) (fK F s) Z t) with hM
  set m : ℝ := ((fK F s R).card : ℝ) with hm
  set L : ℝ := (fL F s R : ℝ) with hLdef
  have hpa : 0 < ha' := by rw [hha']; exact_mod_cast (hr.finv R.1).pos _
  have h1 : ha' * Δ < H := by
    have : (etraj F s R.1).h (ganchor F s (fK F s) R) *
        ((ectxAt F s R.1).ewsq F (R.2 + 1) (ganchor F s (fK F s) R) -
          (ectxAt F s R.1).ewsq F R.2 (ganchor F s (fK F s) R)) < (etraj F s R.1).h (ectxAt F s R.1).y := by
      have := hW0; omega
    rw [hha', hΔdef, hH]; exact_mod_cast this
  have h2 : 64 * m * L < Δ := hlg _ ha
  have h3 : H ≤ hs := by rw [hH, hhs]; exact_mod_cast hHs
  have h4 : hs ≤ M * ha' := hrat
  have hlt1 : 64 * m * L < M := by
    have : ha' * (64 * m * L) < ha' * M := by nlinarith
    exact lt_of_mul_lt_mul_left this hpa.le
  refine ⟨hlt1, ?_⟩
  have hm1 : 1 ≤ m := by
    rw [hm]; exact_mod_cast card_pos.2 (hg.ne R hRs)
  have hmn : m ≤ n := by
    rw [hm]; exact_mod_cast (card_le_univ _).trans (Fintype.card_fin n).le
  have hL0 : 0 < L := by rw [hLdef]; exact_mod_cast hL
  have hLM : L ≤ M / 64 := by
    have : 64 * L ≤ 64 * m * L := by nlinarith
    linarith
  have hnuR : (fnu F s R : ℝ) = ((ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) : ℝ) * (8 * m + L) := by
    rw [hnu]; push_cast; rfl
  have hh1 : (((ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) : ℤ) : ℝ) ≤ H := by
    rw [hH]; exact_mod_cast hW1
  have hh0 : (0 : ℝ) < (((ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) : ℤ) : ℝ) := by
    exact_mod_cast hht
  rw [hnuR]
  have h5 : 8 * m + L ≤ 8 * n + M / 64 := by linarith
  have h6 : 0 < 8 * m + L := by linarith
  calc _ ≤ H * (8 * m + L) := mul_le_mul_of_nonneg_right hh1 h6.le
    _ ≤ hs * (8 * n + M / 64) := mul_le_mul h3 h5 h6.le (by linarith)

/-- The lower bound of the recorded value: `32 ν_R > 279 h_ℓ(t)` for a member `R` of the group of `t`. -/
theorem fnu_lower {t : ℕ} {R : ℕ × ℕ} (hR : R ∈ gGrp F s (FIs F s B) (fK F s) t) :
    279 * ((etraj F s t).h (ectxAt F s t).y : ℝ) < 32 * (fnu F s R : ℝ) := by
  have hg : GOK F s B (FIs F s B) (fK F s) := fis_gok hr
  obtain ⟨hRs, -, hRt, -, hsl⟩ := ggrp_spec hg hR
  obtain ⟨-, hC, -⟩ := mem_FIs.1 hRs
  obtain ⟨-, -, hlt⟩ := fis_fold hRs
  obtain ⟨-, -, -, hnu, hht, hL, -, -⟩ := fis_local hr hRs
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hbig := ewsq_big hr.hU hF hc hcall (show R.2 + 1 ≤ (ectxAt F s R.1).nadm F from hlt)
  have hHt : (etraj F s t).h (ectxAt F s t).y ≤ (ectxAt F s R.1).H := by
    have : (ectxAt F s R.1).y = (ectxAt F s t).y := hsl
    show (etraj F s t).h (ectxAt F s t).y ≤ (etraj F s R.1).h (ectxAt F s R.1).y
    rw [this]; exact hr.hanti hRt _
  have hm1 : 1 ≤ ((fK F s R).card : ℤ) := by exact_mod_cast card_pos.2 (hg.ne R hRs)
  have hz : 279 * (etraj F s t).h (ectxAt F s t).y < 32 * fnu F s R := by
    rw [hnu]
    have : 9 * (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) ≤
        (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) * (8 * ((fK F s R).card : ℤ) + fL F s R) := by
      nlinarith
    omega
  exact_mod_cast hz

omit hr in
/-- Listing a finite set in increasing order of an injective key. -/
lemma exists_sorted {X : Finset (ℕ × ℕ)} (key : ℕ × ℕ → ℕ) (hinj : Set.InjOn key (X : Set (ℕ × ℕ))) :
    ∃ σ : ℕ → ℕ × ℕ, (∀ k < X.card, σ k ∈ X) ∧ ∀ k, k + 1 < X.card → key (σ k) < key (σ (k + 1)) := by
  classical
  have hY : (X.image key).card = X.card := card_image_of_injOn hinj
  have hmem : ∀ k (hk : k < X.card), ∃ R ∈ X, key R = (X.image key).orderEmbOfFin hY ⟨k, hk⟩ := fun k hk => by
    have := (X.image key).orderEmbOfFin_mem hY ⟨k, hk⟩
    rw [mem_image] at this
    exact this
  refine ⟨fun k => if hk : k < X.card then (hmem k hk).choose else (0, 0), fun k hk => ?_, fun k hk => ?_⟩
  · simp only [dif_pos hk]; exact (hmem k hk).choose_spec.1
  · simp only [dif_pos (show k < X.card by omega), dif_pos hk]
    rw [(hmem k (by omega)).choose_spec.2, (hmem (k + 1) hk).choose_spec.2]
    exact ((X.image key).orderEmbOfFin hY).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))

/-- **The count of one group and one label** (proof of Theorem 7.7): the members of the group of `t` whose support
contains `i` number at most `(D'_t + 1 + D_t + μ_t + b)(1 + (b + 3)/4)`, for any `b` with `2n ≤ 2^b`
(`D'_t`: `ℓ`-drops in the window of the group, so at most `D'_t + 1` segments). -/
theorem grp_label_count {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) {b : ℕ} (hb : 2 * n ≤ 2 ^ b) (t : ℕ)
    (i : Fin n) :
    (((gGrp F s (FIs F s B) (fK F s) t).filter (fun R => i ∈ fK F s R)).card : ℝ) ≤
      ((gDd F s (FIs F s B) (fK F s) t : ℝ) + 1 + gDl F s (FIs F s B) (fK F s) t +
        gmu F s (FIs F s B) (fK F s) Z t + b) * (1 + ((b : ℝ) + 3) / 4) := by
  classical
  have hg : GOK F s B (FIs F s B) (fK F s) := fis_gok hr
  have hD0 := gDl_nonneg hr hg t
  have hμ0 := gmu_nonneg hr hg Z t
  set X := (gGrp F s (FIs F s B) (fK F s) t).filter (fun R => i ∈ fK F s R) with hXdef
  have hXG : ∀ R ∈ X, R ∈ gGrp F s (FIs F s B) (fK F s) t ∧ i ∈ fK F s R := fun R hR => mem_filter.1 hR
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  have hkey : ∀ R ∈ X, R.2 < F.adm * n := fun R hR => hg.key R (ggrp_spec hg (hXG R hR).1).1
  have hinj : Set.InjOn (ekey n F) (X : Set (ℕ × ℕ)) := fun R hR R' hR' he =>
    ekey_inj (hkey R hR) (hkey R' hR') he
  obtain ⟨σ, hσX, hσlt⟩ := exists_sorted (ekey n F) hinj
  set N := X.card with hNdef
  have hσ : ∀ k < N, σ k ∈ gGrp F s (FIs F s B) (fK F s) t ∧ i ∈ fK F s (σ k) := fun k hk => hXG _ (hσX k hk)
  have hspec := fun k (hk : k < N) => ggrp_spec hg (hσ k hk).1
  have hFI : ∀ k < N, σ k ∈ FIs F s B := fun k hk => (hspec k hk).1
  have hlex : ∀ k, k + 1 < N →
      (σ k).1 < (σ (k + 1)).1 ∨ ((σ k).1 = (σ (k + 1)).1 ∧ (σ k).2 < (σ (k + 1)).2) :=
    fun k hk => ekey_lt (hkey _ (hσX _ hk)) (hσlt k hk)
  have hle1 : ∀ k, k + 1 < N → (σ k).1 ≤ (σ (k + 1)).1 := fun k hk => by
    rcases hlex k hk with h | ⟨h, -⟩ <;> omega
  have hsl : ∀ k < N, (ectxAt F s (σ k).1).y = (ectxAt F s t).y := fun k hk => (hspec k hk).2.2.2.2
  have hy : ∀ k, k + 1 < N → (ectxAt F s (σ (k + 1)).1).y = (ectxAt F s (σ k).1).y := fun k hk => by
    rw [hsl _ hk, hsl k (by omega)]
  have hsv : ∀ k, k + 1 < N →
      ESurv F s (ectxAt F s (σ k).1).y (fK F s (σ k)) (σ k).1 (σ (k + 1)).1 := fun k hk =>
    ESurv.mono (hspec k (by omega)).2.2.2.1 (hspec (k + 1) hk).2.2.1
  set κ : ℕ → ℕ := fun k => gkap F s (FIs F s B) (fK F s) t (σ k) with hκdef
  have hnd : ∀ k, k + 1 < N → κ (k + 1) = κ k →
      ENoDrop F s (ectxAt F s (σ k).1).y (σ k).1 (σ (k + 1)).1 := fun k hk he => by
    rw [hsl k (by omega)]; exact gseg_nodrop hg (hσ k (by omega)).1 he.symm (hle1 k hk)
  -- the kinds of the transitions
  set kind : ℕ → Step := fun k => if fK F s (σ (k + 1)) ≠ fK F s (σ k) then .supp
    else if κ (k + 1) ≠ κ k then .bdry else .piece with hkind
  have hpiece : ∀ k, kind k = .piece → fK F s (σ (k + 1)) = fK F s (σ k) ∧ κ (k + 1) = κ k := by
    intro k hk
    simp only [hkind] at hk
    split_ifs at hk with h1 h2
    exact ⟨not_not.1 h1, not_not.1 h2⟩
  have hsupp : ∀ k, kind k = .supp → fK F s (σ (k + 1)) ≠ fK F s (σ k) := by
    intro k hk
    simp only [hkind] at hk
    split_ifs at hk with h1 h2
    exact h1
  have hbdry : ∀ k, kind k = .bdry → κ (k + 1) ≠ κ k := by
    intro k hk
    simp only [hkind] at hk
    split_ifs at hk with h1 h2
    exact h2
  -- the hypotheses of `chain_count`
  have hν : ∀ k < N, (fnu F s (σ k) : ℝ) =
      (fht F s (σ k) : ℝ) * (8 * ((fK F s (σ k)).card : ℝ) + (fL F s (σ k) : ℝ)) := fun k hk => by
    have := (fis_local hr (hFI k hk)).2.2.2.1
    unfold fht; rw [this]; push_cast; ring
  have hh : ∀ k < N, (0 : ℝ) < (fht F s (σ k) : ℝ) := fun k hk => by
    have := (fis_local hr (hFI k hk)).2.2.2.2.1
    unfold fht; exact_mod_cast this
  have hhm : ∀ k, k + 1 < N → kind k = .piece → (fht F s (σ (k + 1)) : ℝ) ≤ (fht F s (σ k) : ℝ) :=
    fun k hk hp => by
      have := fht_anti hr (hFI k (by omega)) (hFI (k + 1) hk) (hy k hk) (hlex k hk) (hnd k hk (hpiece k hp).2)
      exact_mod_cast this
  have hL : ∀ k < N, (1 : ℝ) ≤ (fL F s (σ k) : ℝ) := fun k hk => by
    have := (fis_local hr (hFI k hk)).2.2.2.2.2.1
    exact_mod_cast this
  have hm1 : ∀ k < N, (1 : ℝ) ≤ ((fK F s (σ k)).card : ℝ) := fun k hk => by
    exact_mod_cast card_pos.2 (hg.ne _ (hFI k hk))
  have hmn : ∀ k < N, ((fK F s (σ k)).card : ℝ) ≤ n := fun k hk => by
    exact_mod_cast (card_le_univ _).trans (Fintype.card_fin n).le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have h2b : (2 * n : ℝ) ≤ 2 ^ b := by exact_mod_cast hb
  have hc : Real.logb 2 (1 + 8 * (n : ℝ)) ≤ (b : ℝ) + 3 := by
    have h1 : 1 + 8 * (n : ℝ) ≤ (2 : ℝ) ^ (b + 3) := by rw [pow_add]; nlinarith
    calc _ ≤ Real.logb 2 ((2 : ℝ) ^ (b + 3)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = (b : ℝ) + 3 := by rw [logb_two_pow]; push_cast; ring
  have hmono : ∀ k, k + 1 < N → (fnu F s (σ (k + 1)) : ℝ) ≤ (fnu F s (σ k) : ℝ) := fun k hk => by
    have := (consec_ab hr (hFI k (by omega)) (hFI (k + 1) hk) (hy k hk) (hlex k hk) (hsv k hk)
      (hσ k (by omega)).2 (hσ (k + 1) hk).2).1
    exact_mod_cast this
  have hP : ∀ k, k + 1 < N → kind k = .piece → 16 * (fL F s (σ (k + 1)) : ℝ) < (fL F s (σ k) : ℝ) :=
    fun k hk hp => by
      have := consec_c hr (hFI k (by omega)) (hFI (k + 1) hk) (hy k hk) (hlex k hk) (hsv k hk)
        (hnd k hk (hpiece k hp).2) (hpiece k hp).1
      exact_mod_cast this
  have hS : ∀ k, k + 1 < N → kind k = .supp → 64 * (fnu F s (σ (k + 1)) : ℝ) < 9 * (fnu F s (σ k) : ℝ) :=
    fun k hk hs => by
      have := (consec_ab hr (hFI k (by omega)) (hFI (k + 1) hk) (hy k hk) (hlex k hk) (hsv k hk)
        (hσ k (by omega)).2 (hσ (k + 1) hk).2).2 (hsupp k hs)
      exact_mod_cast this
  -- segment boundaries
  have hcount : ∀ T, T + 1 ≤ N → ((range T).filter (fun k => kind k = .bdry)).card + κ 0 ≤ κ T := by
    intro T
    induction T with
    | zero => intro _; simp
    | succ T ih =>
      intro hT
      have ih := ih (by omega)
      have hm : κ T ≤ κ (T + 1) := gkap_mono (hle1 T (by omega))
      rw [range_add_one, filter_insert]
      split_ifs with hbd
      · have hne := hbdry T hbd
        rw [card_insert_of_notMem (by simp)]; omega
      · omega
  have hB : (((range (N - 1)).filter (fun k => kind k = .bdry)).card : ℝ) ≤
      ((gDd F s (FIs F s B) (fK F s) t : ℝ) + 1) - 1 := by
    have h1 := hcount (N - 1) (by omega)
    have h2 : κ (N - 1) ≤ gDd F s (FIs F s B) (fK F s) t := gkap_le hg (hσ (N - 1) (by omega)).1
    have : ((range (N - 1)).filter (fun k => kind k = .bdry)).card ≤ gDd F s (FIs F s B) (fK F s) t := by
      omega
    rw [add_sub_cancel_right]; exact_mod_cast this
  have hcc := chain_count (N := N) hpos (fun k => (fnu F s (σ k) : ℝ)) (fun k => (fht F s (σ k) : ℝ))
    (fun k => (fL F s (σ k) : ℝ)) (fun k => ((fK F s (σ k)).card : ℝ)) n ((b : ℝ) + 3)
    ((gDd F s (FIs F s B) (fK F s) t : ℝ) + 1) kind hν hh hhm hL hm1 hmn hc hmono hP hS hB
  simp only at hcc
  -- the range of the recorded values
  have hΛ : Real.logb 2 (fnu F s (σ 0) : ℝ) - Real.logb 2 (fnu F s (σ (N - 1)) : ℝ) ≤
      gDl F s (FIs F s B) (fK F s) t + gmu F s (FIs F s B) (fK F s) Z t + b := by
    have hup := (fnu_upper hr hZ (hσ 0 hpos).1).2
    have hlo := fnu_lower hr (hσ (N - 1) (by omega)).1
    have hlo0 := fnu_lower hr (hσ 0 hpos).1
    set A : ℝ := (fnu F s (σ 0) : ℝ)
    set V : ℝ := (fnu F s (σ (N - 1)) : ℝ)
    set hs : ℝ := ((etraj F s (gfirst F s (FIs F s B) (fK F s) t).1).h (ectxAt F s t).y : ℝ) with hhsdef
    set ht' : ℝ := ((etraj F s t).h (ectxAt F s t).y : ℝ) with hhtdef
    set μ := gmu F s (FIs F s B) (fK F s) Z t
    have hM1 : (1 : ℝ) ≤ (2 : ℝ) ^ μ := Real.one_le_rpow (by norm_num) hμ0
    have hhs : 0 < hs := by rw [hhsdef]; exact_mod_cast (hr.finv _).pos _
    have hht : 0 < ht' := by rw [hhtdef]; exact_mod_cast (hr.finv _).pos _
    have hA : 0 < A := by linarith
    have hV : 0 < V := by linarith
    have h2b' : (0 : ℝ) < 2 ^ b := by positivity
    have hMpos : (0 : ℝ) < (2 : ℝ) ^ μ := Real.rpow_pos_of_pos (by norm_num) μ
    have hX : (0 : ℝ) < hs * (2 : ℝ) ^ μ * 2 ^ b := mul_pos (mul_pos hhs hMpos) h2b'
    have hkey : A * ht' ≤ V * (hs * (2 : ℝ) ^ μ * 2 ^ b) := by
      have e1 : A * ht' ≤ hs * (8 * n + (2 : ℝ) ^ μ / 64) * ht' := mul_le_mul_of_nonneg_right hup hht.le
      have k1 : (2 : ℝ) ^ μ * (2 * n) ≤ (2 : ℝ) ^ μ * 2 ^ b := mul_le_mul_of_nonneg_left h2b (by linarith)
      have k1' : (2 : ℝ) ^ μ * (2 * n) = 2 * ((n : ℝ) * (2 : ℝ) ^ μ) := by ring
      have k2 : (n : ℝ) * 1 ≤ n * (2 : ℝ) ^ μ := mul_le_mul_of_nonneg_left hM1 (by linarith)
      have k3 : 1 * (2 : ℝ) ^ μ ≤ n * (2 : ℝ) ^ μ := mul_le_mul_of_nonneg_right hn1 (by linarith)
      have k4 : (0 : ℝ) ≤ n * (2 : ℝ) ^ μ := mul_nonneg (by linarith) hMpos.le
      have hmid : 8 * (n : ℝ) + (2 : ℝ) ^ μ / 64 ≤ 279 / 32 * ((2 : ℝ) ^ μ * 2 ^ b) := by
        rw [k1'] at k1; rw [mul_one] at k2; rw [one_mul] at k3; linarith
      have e2 : hs * (8 * n + (2 : ℝ) ^ μ / 64) * ht' ≤ (279 / 32 * ht') * (hs * (2 : ℝ) ^ μ * 2 ^ b) := by
        calc hs * (8 * n + (2 : ℝ) ^ μ / 64) * ht' = (hs * ht') * (8 * n + (2 : ℝ) ^ μ / 64) := by ring
          _ ≤ (hs * ht') * (279 / 32 * ((2 : ℝ) ^ μ * 2 ^ b)) :=
            mul_le_mul_of_nonneg_left hmid (mul_pos hhs hht).le
          _ = _ := by ring
      have e3 : (279 / 32 * ht') * (hs * (2 : ℝ) ^ μ * 2 ^ b) ≤ V * (hs * (2 : ℝ) ^ μ * 2 ^ b) :=
        mul_le_mul_of_nonneg_right (by linarith) hX.le
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos hA hht) hkey
    rw [Real.logb_mul hA.ne' hht.ne', Real.logb_mul hV.ne' hX.ne',
      Real.logb_mul (mul_pos hhs hMpos).ne' h2b'.ne', Real.logb_mul hhs.ne' hMpos.ne',
      Real.logb_rpow (by norm_num) (by norm_num), logb_two_pow] at hlog
    unfold gDl
    rw [← hhsdef, ← hhtdef]
    linarith
  have hpos' : (0 : ℝ) < 1 + ((b : ℝ) + 3) / 4 := by positivity
  calc (N : ℝ) ≤ _ := hcc
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hpos'.le

end Chain

end QuiverMutation.SimpleDesc.Evict
