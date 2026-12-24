import QuiverMutation.SimpleDesc.EvictCountTotal

/-!
# LEVICT §7: groups, anchors, ratios and segments for an arbitrary family of tracked items

`LEVICT-PROOF.md` §7 "Grouping": the construction of §5.2 (LPB Definition 5.1, Lemmas 5.2–5.7) with the large
continuing folds as items and their supports as tracked sets. Here it is done once for an arbitrary finite family of
items `I` (pairs `(τ, α)` of a call time and an index) with tracked sets `K R`, under the hypotheses `GOK` (a call at
`R.1 < B`, `R.2 < F.adm·n`, `K R` nonempty and inside `S`). This is a generic copy of `EvictGroups.lean`,
`EvictRatio.lean`, `EvictProp.lean` and the drop count of `EvictBfs.lean`/`EvictCountTotal.lean` (prefix `g`), whose
proofs never use the size or the indefiniteness of the tracked set.

* `gref`, `gGrp`, `gfirst`, `ganchor`: reference times, groups, first members, anchors;
* `goverlap_le`, `goverlap_sum`: at most `n − 1` groups of one slot overlap (Lemma 5.4);
* `ganchor_ratio`: `h_ℓ(s_t) ≤ 2^μ_t · h_a` for the anchor `a` of a member (Lemma 5.6);
* `gsum_Dl`, `gsum_lam`, `glast_card`: the sums of Lemma 5.7;
* `gkap`, `gDd`, `gseg_nodrop`, `gsum_Dd`: segment keys, drops in a group window and their sum.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

section GGroups

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}
  {I : Finset (ℕ × ℕ)} {K : ℕ × ℕ → Finset (Fin n)}

/-- **Admissible tracked items**: a call at `R.1 < B`, `R.2 < F.adm·n`, a nonempty tracked set inside `S`. -/
structure GOK (F : EvFuel) (s : OSt n) (B : ℕ) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n)) : Prop where
  lt : ∀ R ∈ I, R.1 < B
  call : ∀ R ∈ I, ECallAt F s R.1
  key : ∀ R ∈ I, R.2 < F.adm * n
  ne : ∀ R ∈ I, (K R).Nonempty
  inS : ∀ R ∈ I, ∀ a ∈ K R, (ectxAt F s R.1).inS a

/-- Survival of the tracked set of `R` up to `τ`. -/
def gSurv (F : EvFuel) (s : OSt n) (K : ℕ × ℕ → Finset (Fin n)) (R : ℕ × ℕ) (τ : ℕ) : Prop :=
  ESurv F s (elslot F s R) (K R) R.1 τ

open Classical in
/-- Listed call times on `ℓ`: calls on `ℓ` with at least one item. -/
noncomputable def gLst (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (ℓ : Fin n) : Finset ℕ :=
  (I.filter (fun R => elslot F s R = ℓ)).image Prod.fst

open Classical in
/-- **Reference time** of `R`: the last listed call time on its slot up to which its tracked set survives. -/
noncomputable def gref (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n))
    (R : ℕ × ℕ) : ℕ :=
  ((gLst F s I (elslot F s R)).filter (fun t => R.1 ≤ t ∧ gSurv F s K R t)).sup id

open Classical in
/-- The group of the listed time `t`. -/
noncomputable def gGrp (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n)) (t : ℕ) :
    Finset (ℕ × ℕ) :=
  I.filter (fun R => gref F s I K R = t)

lemma gelst_spec (hg : GOK F s B I K) {ℓ : Fin n} {t : ℕ} (ht : t ∈ gLst F s I ℓ) :
    (ectxAt F s t).y = ℓ ∧ ECallAt F s t ∧ t < B := by
  classical
  simp only [gLst, mem_image, mem_filter] at ht
  obtain ⟨R, ⟨hR, hl⟩, rfl⟩ := ht
  exact ⟨hl, hg.call R hR, hg.lt R hR⟩

lemma gref_spec {R : ℕ × ℕ} (hR : R ∈ I) :
    gref F s I K R ∈ gLst F s I (elslot F s R) ∧ R.1 ≤ gref F s I K R ∧ gSurv F s K R (gref F s I K R) := by
  classical
  have hmem : R.1 ∈ (gLst F s I (elslot F s R)).filter (fun t => R.1 ≤ t ∧ gSurv F s K R t) := by
    simp only [mem_filter, gLst, mem_image]
    exact ⟨⟨R, ⟨hR, rfl⟩, rfl⟩, le_rfl, fun σ h1 h2 => absurd h2 (by omega)⟩
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup _ ⟨_, hmem⟩ id
  unfold gref; rw [he]
  simp only [mem_filter] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2⟩

lemma gle_ref {R : ℕ × ℕ} {t : ℕ} (ht : t ∈ gLst F s I (elslot F s R)) (h1 : R.1 ≤ t) (h2 : gSurv F s K R t) :
    t ≤ gref F s I K R := by
  classical
  exact le_sup (f := id) (mem_filter.2 ⟨ht, h1, h2⟩)

lemma ggrp_spec (hg : GOK F s B I K) {R : ℕ × ℕ} {t : ℕ} (hR : R ∈ gGrp F s I K t) :
    R ∈ I ∧ t ∈ gLst F s I (elslot F s R) ∧ R.1 ≤ t ∧ gSurv F s K R t ∧ elslot F s R = (ectxAt F s t).y := by
  classical
  simp only [gGrp, mem_filter] at hR
  obtain ⟨hR, rfl⟩ := hR
  obtain ⟨h1, h2, h3⟩ := gref_spec (K := K) hR
  exact ⟨hR, h1, h2, h3, (gelst_spec hg h1).1.symm⟩

lemma gsurv_iff {R : ℕ × ℕ} {τ : ℕ} :
    gSurv F s K R τ ↔ ∀ σ, R.1 ≤ σ → σ < τ → ∀ a ∈ K R, ¬ EFailA F s (elslot F s R) a σ := by
  unfold gSurv ESurv EFailA; simp only [not_not]

/-- Survival transfers the columns and keeps `2 h_a ≤ h_ℓ`. -/
lemma gtransfer (hg : GOK F s B I K) {R : ℕ × ℕ} (hR : R ∈ I) {τ : ℕ} (hτ : R.1 ≤ τ) (hs : gSurv F s K R τ) :
    ∀ a ∈ K R, col (etraj F s τ).Mt a = col (etraj F s R.1).Mt a ∧
      2 * (etraj F s τ).h a ≤ (etraj F s τ).h (elslot F s R) := by
  induction τ, hτ using Nat.le_induction with
  | base => exact fun a ha => ⟨rfl, hg.inS R hR a ha⟩
  | succ τ hτ ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := hs τ hτ (by omega) a ha
    exact ⟨h1.trans (ih (hs.mono (by omega)) a ha).1, h2⟩

/-! ### Anchors and overlap -/

open Classical in
/-- The **anchor** of `R`: a failing member at the first failure, if any. -/
noncomputable def ganchor (F : EvFuel) (s : OSt n) (K : ℕ × ℕ → Finset (Fin n)) (R : ℕ × ℕ) : Fin n :=
  if h : ∃ σ, R.1 ≤ σ ∧ ∃ a ∈ K R, EFailA F s (elslot F s R) a σ then Classical.choose (Nat.find_spec h).2
  else if h' : (K R).Nonempty then h'.choose else 0

lemma ganchor_mem {R : ℕ × ℕ} (hne : (K R).Nonempty) : ganchor F s K R ∈ K R := by
  classical
  unfold ganchor
  split_ifs with h
  · exact (Classical.choose_spec (Nat.find_spec h).2).1
  · exact hne.choose_spec

/-- If the tracked set of `R` fails before `τ` (and survives up to `t ≥ R.1`), its anchor fails in `[t, τ)`. -/
lemma ganchor_fail {R : ℕ × ℕ} {t τ : ℕ} (_ht : R.1 ≤ t) (hs : gSurv F s K R t) (hns : ¬ gSurv F s K R τ) :
    ∃ σ, t ≤ σ ∧ σ < τ ∧ EFailA F s (elslot F s R) (ganchor F s K R) σ := by
  classical
  rw [gsurv_iff] at hns hs
  push Not at hns
  obtain ⟨σ₀, h1, h2, a, ha, hf⟩ := hns
  have h : ∃ σ, R.1 ≤ σ ∧ ∃ a ∈ K R, EFailA F s (elslot F s R) a σ := ⟨σ₀, h1, a, ha, hf⟩
  have hspec := Nat.find_spec h
  have hle : Nat.find h ≤ σ₀ := Nat.find_min' h ⟨h1, a, ha, hf⟩
  refine ⟨Nat.find h, ?_, by omega, ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨b, hb, hfb⟩ := hspec.2
    exact hs _ hspec.1 hlt b hb hfb
  · unfold ganchor; rw [dif_pos h]
    exact (Classical.choose_spec hspec.2).2

open Classical in
/-- The first member of the group of `t` (least key). -/
noncomputable def gfirst (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n)) (t : ℕ) :
    ℕ × ℕ :=
  if h : (gGrp F s I K t).Nonempty then Classical.choose ((gGrp F s I K t).exists_min_image (ekey n F) h)
  else (0, 0)

lemma gfirst_spec (hg : GOK F s B I K) {t : ℕ} (h : (gGrp F s I K t).Nonempty) :
    gfirst F s I K t ∈ gGrp F s I K t ∧ ∀ R ∈ gGrp F s I K t, (gfirst F s I K t).1 ≤ R.1 := by
  classical
  have hs := Classical.choose_spec ((gGrp F s I K t).exists_min_image (ekey n F) h)
  unfold gfirst; rw [dif_pos h]
  refine ⟨hs.1, fun R hR => ?_⟩
  have hk := hs.2 R hR
  set R₀ := Classical.choose ((gGrp F s I K t).exists_min_image (ekey n F) h)
  have h0 := hg.key R (ggrp_spec hg hR).1
  by_contra hlt; push Not at hlt
  unfold ekey at hk
  have h1 : (R.1 + 1) * ((F.adm * n) + 1) ≤ R₀.1 * ((F.adm * n) + 1) := Nat.mul_le_mul_right _ hlt
  have e : (R.1 + 1) * ((F.adm * n) + 1) = R.1 * ((F.adm * n) + 1) + ((F.adm * n) + 1) := by ring
  omega

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **Lemma 5.4 (overlap)**: at most `n − 1` groups on `ℓ` have `s_t ≤ τ < t`. -/
theorem goverlap_le (hg : GOK F s B I K) (ℓ : Fin n) (τ : ℕ) :
    ((gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty ∧ (gfirst F s I K t).1 ≤ τ ∧ τ < t)).card ≤
      n - 1 := by
  classical
  set T := (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty ∧ (gfirst F s I K t).1 ≤ τ ∧ τ < t)
  have hfacts : ∀ t ∈ T, gfirst F s I K t ∈ gGrp F s I K t ∧ (gfirst F s I K t).1 ≤ τ ∧ τ < t ∧
      elslot F s (gfirst F s I K t) = ℓ := fun t ht => by
    simp only [T, mem_filter] at ht
    obtain ⟨hL, hne, h1, h2⟩ := ht
    have hf := (gfirst_spec hg hne).1
    exact ⟨hf, h1, h2, by rw [(ggrp_spec hg hf).2.2.2.2]; exact (gelst_spec hg hL).1⟩
  have hmaps : ∀ t ∈ T, ganchor F s K (gfirst F s I K t) ∈ (univ.erase ℓ : Finset (Fin n)) := by
    intro t ht
    obtain ⟨hf, -, -, hsl⟩ := hfacts t ht
    have hRs := (ggrp_spec hg hf).1
    have ha := ganchor_mem (F := F) (s := s) (hg.ne _ hRs)
    have hin := hg.inS _ hRs _ ha
    have hpos := (hr.finv (gfirst F s I K t).1).pos (ganchor F s K (gfirst F s I K t))
    refine mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
    unfold Ctx.inS Ctx.H at hin
    unfold elslot at hsl
    rw [e, ← hsl] at hin
    simp only [ectxAt] at hin hpos
    rw [e, ← hsl] at hpos
    simp only [ectxAt] at hpos
    omega
  have hord : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ < t₂ →
      ganchor F s K (gfirst F s I K t₁) ≠ ganchor F s K (gfirst F s I K t₂) := by
    intro t₁ h₁ t₂ h₂ hlt he
    obtain ⟨hf₁, hτ₁, hτt₁, hsl₁⟩ := hfacts t₁ h₁
    obtain ⟨hf₂, hτ₂, hτt₂, hsl₂⟩ := hfacts t₂ h₂
    set R₁ := gfirst F s I K t₁
    set R₂ := gfirst F s I K t₂
    obtain ⟨hRs₁, -, hle₁, hsv₁, -⟩ := ggrp_spec hg hf₁
    obtain ⟨hRs₂, -, -, hsv₂, -⟩ := ggrp_spec hg hf₂
    have hL₂ : t₂ ∈ gLst F s I (elslot F s R₁) := by
      rw [hsl₁]; simp only [T, mem_filter] at h₂; exact h₂.1
    have href₁ : gref F s I K R₁ = t₁ := by simp only [gGrp, mem_filter] at hf₁; exact hf₁.2
    have hns : ¬ gSurv F s K R₁ t₂ := fun h => by
      have := gle_ref hL₂ (by omega) h; omega
    obtain ⟨σ, hσ1, hσ2, hfail⟩ := ganchor_fail hle₁ hsv₁ hns
    rw [gsurv_iff] at hsv₂
    refine hsv₂ σ (by omega) hσ2 _ (ganchor_mem (F := F) (s := s) (hg.ne _ hRs₂)) ?_
    rw [← he, hsl₂, ← hsl₁]; exact hfail
  have hinj : Set.InjOn (fun t => ganchor F s K (gfirst F s I K t)) (T : Set ℕ) := by
    intro t₁ h₁ t₂ h₂ he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hord t₁ h₁ t₂ h₂ h he
    · exact hord t₂ h₂ t₁ h₁ h he.symm
  calc T.card ≤ (univ.erase ℓ : Finset (Fin n)).card := card_le_card_of_injOn _ hmaps hinj
    _ = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- **Sums over overlapping group windows**: `Σ_t Σ_{τ ∈ [s_t, t)} f τ ≤ (n − 1) Σ_{τ < B} f τ`. -/
theorem goverlap_sum (hg : GOK F s B I K) (ℓ : Fin n) (f : ℕ → ℝ) (hf : ∀ τ, 0 ≤ f τ) :
    ∑ t ∈ (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty), ∑ τ ∈ Ico (gfirst F s I K t).1 t, f τ ≤
      ((n - 1 : ℕ) : ℝ) * ∑ τ ∈ range B, f τ := by
  classical
  set T := (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty)
  have h1 : ∀ t ∈ T, ∑ τ ∈ Ico (gfirst F s I K t).1 t, f τ =
      ∑ τ ∈ range B, if (gfirst F s I K t).1 ≤ τ ∧ τ < t then f τ else 0 := fun t ht => by
    rw [← sum_filter]
    have htB : t < B := (gelst_spec hg (mem_filter.1 ht).1).2.2
    congr 1; ext τ; simp only [mem_Ico, mem_filter, mem_range]; omega
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun τ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf τ)
  have := goverlap_le hr hg ℓ τ
  rw [filter_filter] at *
  exact_mod_cast this

end GGroups

/-! ### Ratios (copy of `EvictRatio.lean`) -/

section GRatio

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}
  {I : Finset (ℕ × ℕ)} {K : ℕ × ℕ → Finset (Fin n)}

open Classical in
/-- The later listed times on the slot of `t`. -/
noncomputable def glater (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (t : ℕ) : Finset ℕ :=
  (gLst F s I (ectxAt F s t).y).filter (fun t' => t < t')

open Classical in
/-- The next listed time `u_t` on the slot of `t` (`0` if there is none). -/
noncomputable def gnxt (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (t : ℕ) : ℕ :=
  if h : (glater F s I t).Nonempty then (glater F s I t).min' h else 0

open Classical in
/-- `λ_t = A(t) − A(u_t)` for a non-last listed time, `0` for the last one. -/
noncomputable def glam (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (t : ℕ) : ℝ :=
  if (glater F s I t).Nonempty then EApot F s t - EApot F s (gnxt F s I t) else 0

/-- `D_t = log₂ h_ℓ(s_t) − log₂ h_ℓ(t)`. -/
noncomputable def gDl (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n)) (t : ℕ) : ℝ :=
  Real.logb 2 ((etraj F s (gfirst F s I K t).1).h (ectxAt F s t).y : ℝ) -
    Real.logb 2 ((etraj F s t).h (ectxAt F s t).y : ℝ)

open Classical in
/-- The exponent of the anchor ratio: `M_t = 2^μ_t`. -/
noncomputable def gmu (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n)) (Z : ℕ)
    (t : ℕ) : ℝ :=
  if (glater F s I t).Nonempty then gDl F s I K t + 1 + 2 * glam F s I t else Z

lemma gnxt_spec {t : ℕ} (h : (glater F s I t).Nonempty) :
    gnxt F s I t ∈ gLst F s I (ectxAt F s t).y ∧ t < gnxt F s I t ∧
      ∀ t' ∈ gLst F s I (ectxAt F s t).y, t < t' → gnxt F s I t ≤ t' := by
  classical
  have hm := (glater F s I t).min'_mem h
  unfold gnxt; rw [dif_pos h]
  simp only [glater, mem_filter] at hm
  exact ⟨hm.1, hm.2, fun t' h1 h2 => min'_le _ _ (by simp only [glater, mem_filter]; exact ⟨h1, h2⟩)⟩

lemma gfirst_le (hg : GOK F s B I K) (t : ℕ) : (gfirst F s I K t).1 ≤ t := by
  classical
  by_cases h : (gGrp F s I K t).Nonempty
  · exact (gfirst_spec hg h).2 _ (gfirst_spec hg h).1 |>.trans (ggrp_spec hg (gfirst_spec hg h).1).2.2.1
  · unfold gfirst; rw [dif_neg h]; exact Nat.zero_le _

variable (hr : ERunOK U h₀ P F s)
include hr

lemma glam_nonneg (t : ℕ) : 0 ≤ glam F s I t := by
  classical
  unfold glam
  split_ifs with h
  · have := eapot_anti hr (gnxt_spec h).2.1.le; linarith
  · exact le_rfl

lemma gDl_nonneg (hg : GOK F s B I K) (t : ℕ) : 0 ≤ gDl F s I K t := by
  have := elogb_h_anti hr (gfirst_le hg t) (ectxAt F s t).y
  unfold gDl; linarith

lemma gmu_nonneg (hg : GOK F s B I K) (Z t : ℕ) : 0 ≤ gmu F s I K Z t := by
  classical
  unfold gmu
  split_ifs
  · have := gDl_nonneg hr hg t; have := glam_nonneg hr (I := I) t; linarith
  · exact Nat.cast_nonneg Z

/-- **Lemma 5.6 (anchor ratio)**: `h_ℓ(s_t) ≤ 2^μ_t · h_a` for every member of the group of `t` with anchor `a`
(heights at the member's call). -/
theorem ganchor_ratio (hg : GOK F s B I K) {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) {t : ℕ} {R : ℕ × ℕ}
    (hR : R ∈ gGrp F s I K t) :
    ((etraj F s (gfirst F s I K t).1).h (ectxAt F s t).y : ℝ) ≤
      (2 : ℝ) ^ (gmu F s I K Z t) * (etraj F s R.1).h (ganchor F s K R) := by
  classical
  obtain ⟨hRs, htL, hRt, hsv, hsl⟩ := ggrp_spec hg hR
  have href : gref F s I K R = t := (mem_filter.1 hR).2
  have hα : ganchor F s K R ∈ K R := ganchor_mem (hg.ne R hRs)
  have hposα : (0 : ℝ) < (etraj F s R.1).h (ganchor F s K R) := by exact_mod_cast (hr.finv R.1).pos _
  have hposs : (0 : ℝ) < (etraj F s (gfirst F s I K t).1).h (ectxAt F s t).y := by
    exact_mod_cast (hr.finv _).pos _
  unfold gmu
  split_ifs with hl
  · obtain ⟨huL, htu, -⟩ := gnxt_spec hl
    have hns : ¬ gSurv F s K R (gnxt F s I t) := fun hs => by
      have := gle_ref (K := K) (by rw [hsl]; exact huL) (by omega) hs
      omega
    obtain ⟨σ, htσ, hσu, hfail⟩ := ganchor_fail hRt hsv hns
    have htr := gtransfer hg hRs hRt hsv (ganchor F s K R) hα
    have hht : (etraj F s t).h (ganchor F s K R) = (etraj F s R.1).h (ganchor F s K R) := by
      rw [← eh_colAt hr, ← eh_colAt hr, htr.1]
    have h2t : 2 * (etraj F s t).h (ganchor F s K R) ≤ (etraj F s t).h (ectxAt F s t).y := by
      have := htr.2; rwa [hsl] at this
    have hpt : (0 : ℝ) < (etraj F s t).h (ectxAt F s t).y := by exact_mod_cast (hr.finv t).pos _
    have hpα : (0 : ℝ) < (etraj F s t).h (ganchor F s K R) := by exact_mod_cast (hr.finv t).pos _
    have hA0 : 0 ≤ EApot F s t - EApot F s (σ + 1) := by
      have := eapot_anti hr (show t ≤ σ + 1 by omega); linarith
    have hkey : Real.logb 2 (((etraj F s t).h (ectxAt F s t).y : ℝ) / (etraj F s t).h (ganchor F s K R)) ≤
        1 + 2 * (EApot F s t - EApot F s (σ + 1)) := by
      by_cases hch : col (etraj F s (σ + 1)).Mt (ganchor F s K R) = col (etraj F s σ).Mt (ganchor F s K R)
      · have hlt : (etraj F s (σ + 1)).h (ectxAt F s t).y < 2 * (etraj F s (σ + 1)).h (ganchor F s K R) := by
          unfold EFailA at hfail
          rw [hsl] at hfail
          simp only [not_and, not_le] at hfail
          exact hfail hch
        have hmono := hr.hanti (show t ≤ σ + 1 by omega) (ganchor F s K R)
        have hlt' : ((etraj F s (σ + 1)).h (ectxAt F s t).y : ℝ) / 2 < (etraj F s t).h (ganchor F s K R) := by
          have : ((etraj F s (σ + 1)).h (ectxAt F s t).y : ℝ) < 2 * (etraj F s t).h (ganchor F s K R) := by
            exact_mod_cast lt_of_lt_of_le hlt (by omega)
          linarith
        have hpσ : (0 : ℝ) < (etraj F s (σ + 1)).h (ectxAt F s t).y := by exact_mod_cast (hr.finv _).pos _
        have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt'
        rw [Real.logb_div (ne_of_gt hpσ) (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlog
        have hsl' := eslot_le_apot hr (show t ≤ σ + 1 by omega) (ectxAt F s t).y
        rw [Real.logb_div (ne_of_gt hpt) (ne_of_gt hpα)]
        linarith
      · exact eanchor_causal hr (gelst_spec hg htL).2.1 h2t htσ hch
    have hAu : EApot F s (gnxt F s I t) ≤ EApot F s (σ + 1) := eapot_anti hr (by omega)
    have hlam : glam F s I t = EApot F s t - EApot F s (gnxt F s I t) := by unfold glam; rw [if_pos hl]
    have hratio : Real.logb 2 (((etraj F s (gfirst F s I K t).1).h (ectxAt F s t).y : ℝ) /
        (etraj F s R.1).h (ganchor F s K R)) ≤ gDl F s I K t + 1 + 2 * glam F s I t := by
      rw [Real.logb_div (ne_of_gt hposs) (ne_of_gt hposα)]
      rw [Real.logb_div (ne_of_gt hpt) (ne_of_gt hpα), hht] at hkey
      unfold gDl; rw [hlam]; linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) (div_pos hposs hposα), div_le_iff₀ hposα] at hratio
    exact hratio
  · rw [Real.rpow_natCast]
    have h1 : (etraj F s (gfirst F s I K t).1).h (ectxAt F s t).y ≤ (etraj F s 0).h (ectxAt F s t).y :=
      hr.hanti (Nat.zero_le _) _
    have h2 := hZ (ectxAt F s t).y
    have h3 : (1 : ℝ) ≤ (etraj F s R.1).h (ganchor F s K R) := by
      have := (hr.finv R.1).pos (ganchor F s K R); exact_mod_cast this
    have h4 : ((etraj F s (gfirst F s I K t).1).h (ectxAt F s t).y : ℝ) < 2 ^ Z := by
      exact_mod_cast lt_of_le_of_lt h1 h2
    have h5 : (0 : ℝ) < 2 ^ Z := by positivity
    nlinarith

/-- `Σ_t D_t ≤ (n − 1) log₂ h_ℓ(0)` over the groups on `ℓ` (overlap). -/
theorem gsum_Dl (hg : GOK F s B I K) (ℓ : Fin n) :
    ∑ t ∈ (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty), gDl F s I K t ≤
      ((n - 1 : ℕ) : ℝ) * Real.logb 2 ((etraj F s 0).h ℓ : ℝ) := by
  classical
  set f : ℕ → ℝ := fun τ => Real.logb 2 ((etraj F s τ).h ℓ : ℝ) - Real.logb 2 ((etraj F s (τ + 1)).h ℓ : ℝ)
  have hf : ∀ τ, 0 ≤ f τ := fun τ => by have := elogb_h_anti hr (Nat.le_succ τ) ℓ; simp only [f]; linarith
  have h1 := goverlap_sum hr hg ℓ f hf
  have e : ∀ t ∈ (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty),
      gDl F s I K t = ∑ τ ∈ Ico (gfirst F s I K t).1 t, f τ := fun t ht => by
    have hy : (ectxAt F s t).y = ℓ := (gelst_spec hg (mem_filter.1 ht).1).1
    rw [sum_Ico_tele (fun τ => Real.logb 2 ((etraj F s τ).h ℓ : ℝ)) (gfirst_le hg t)]
    unfold gDl; rw [hy]
  rw [sum_congr rfl e]
  have e2 : ∑ τ ∈ range B, f τ = Real.logb 2 ((etraj F s 0).h ℓ : ℝ) - Real.logb 2 ((etraj F s B).h ℓ : ℝ) := by
    rw [range_eq_Ico]; exact sum_Ico_tele (fun τ => Real.logb 2 ((etraj F s τ).h ℓ : ℝ)) (Nat.zero_le B)
  rw [e2] at h1
  have h3 := elogb_h_nonneg hr B ℓ
  have h4 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `Σ_t λ_t ≤ A(0)` over the listed times on `ℓ` (disjoint windows `[t, u_t)`). -/
theorem gsum_lam (hg : GOK F s B I K) (ℓ : Fin n) (T : Finset ℕ) (hT : T ⊆ gLst F s I ℓ) :
    ∑ t ∈ T, glam F s I t ≤ EApot F s 0 := by
  classical
  set f : ℕ → ℝ := fun τ => EApot F s τ - EApot F s (τ + 1)
  have hf : ∀ τ, 0 ≤ f τ := fun τ => by have := eapot_anti hr (Nat.le_succ τ); simp only [f]; linarith
  have e : ∀ t ∈ T, glam F s I t =
      ∑ τ ∈ range B, if (glater F s I t).Nonempty ∧ t ≤ τ ∧ τ < gnxt F s I t then f τ else 0 := fun t ht => by
    rw [← sum_filter]
    unfold glam
    split_ifs with hl
    · obtain ⟨huL, htu, -⟩ := gnxt_spec hl
      have huB : gnxt F s I t < B := (gelst_spec hg huL).2.2
      rw [← sum_Ico_tele (fun τ => EApot F s τ) htu.le]
      congr 1; ext τ; simp only [mem_Ico, mem_filter, mem_range, hl, true_and]; omega
    · symm; apply sum_eq_zero; intro τ hτ; simp [hl] at hτ
  rw [sum_congr rfl e, sum_comm]
  have hcount : ∀ τ, ∑ t ∈ T, (if (glater F s I t).Nonempty ∧ t ≤ τ ∧ τ < gnxt F s I t then f τ else 0) ≤
      f τ := by
    intro τ
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hle : (T.filter (fun t => (glater F s I t).Nonempty ∧ t ≤ τ ∧ τ < gnxt F s I t)).card ≤ 1 := by
      rw [card_le_one]
      intro t₁ h₁ t₂ h₂
      simp only [mem_filter] at h₁ h₂
      have hy₁ : (ectxAt F s t₁).y = ℓ := (gelst_spec hg (hT h₁.1)).1
      have hy₂ : (ectxAt F s t₂).y = ℓ := (gelst_spec hg (hT h₂.1)).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := (gnxt_spec h₁.2.1).2.2 t₂ (by rw [hy₁]; exact hT h₂.1) hlt; omega
      · have := (gnxt_spec h₂.2.1).2.2 t₁ (by rw [hy₂]; exact hT h₁.1) hlt; omega
    have : ((T.filter (fun t => (glater F s I t).Nonempty ∧ t ≤ τ ∧ τ < gnxt F s I t)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle
    nlinarith [hf τ]
  calc ∑ τ ∈ range B, ∑ t ∈ T, (if (glater F s I t).Nonempty ∧ t ≤ τ ∧ τ < gnxt F s I t then f τ else 0)
      ≤ ∑ τ ∈ range B, f τ := sum_le_sum fun τ _ => hcount τ
    _ = EApot F s 0 - EApot F s B := by
        rw [range_eq_Ico]; exact sum_Ico_tele (fun τ => EApot F s τ) (Nat.zero_le B)
    _ ≤ EApot F s 0 := by have := eapot_nonneg hr B; linarith

omit hr in
/-- At most one last listed time per slot. -/
theorem glast_card (hg : GOK F s B I K) (ℓ : Fin n) :
    ((gLst F s I ℓ).filter (fun t => ¬ (glater F s I t).Nonempty)).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro t₁ h₁ t₂ h₂
  simp only [mem_filter] at h₁ h₂
  have hy₁ : (ectxAt F s t₁).y = ℓ := (gelst_spec hg h₁.1).1
  have hy₂ : (ectxAt F s t₂).y = ℓ := (gelst_spec hg h₂.1).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h₁.2 ⟨t₂, by simp only [glater, mem_filter]; rw [hy₁]; exact ⟨h₂.1, hlt⟩⟩
  · exact h₂.2 ⟨t₁, by simp only [glater, mem_filter]; rw [hy₂]; exact ⟨h₁.1, hlt⟩⟩

end GRatio

/-! ### Segments -/

section GSeg

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}
  {I : Finset (ℕ × ℕ)} {K : ℕ × ℕ → Finset (Fin n)}

open Classical in
/-- Segment key: the number of `ℓ`-drops in `[s_t, R.1)`. -/
noncomputable def gkap (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n)) (t : ℕ)
    (R : ℕ × ℕ) : ℕ :=
  ((Ico (gfirst F s I K t).1 R.1).filter (ELDrop F s (ectxAt F s t).y)).card

open Classical in
/-- The number of `ℓ`-drops in `[s_t, t)`. -/
noncomputable def gDd (F : EvFuel) (s : OSt n) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ → Finset (Fin n)) (t : ℕ) : ℕ :=
  ((Ico (gfirst F s I K t).1 t).filter (ELDrop F s (ectxAt F s t).y)).card

/-- No `ℓ`-drop between two members of a group with the same segment key. -/
lemma gseg_nodrop (hg : GOK F s B I K) {t : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ gGrp F s I K t)
    (hk : gkap F s I K t R = gkap F s I K t R') (hle : R.1 ≤ R'.1) :
    ENoDrop F s (ectxAt F s t).y R.1 R'.1 := by
  classical
  have hs : (gfirst F s I K t).1 ≤ R.1 := (gfirst_spec hg ⟨R, hR⟩).2 R hR
  intro σ h1 h2 hD
  have hsplit : (Ico (gfirst F s I K t).1 R'.1).filter (ELDrop F s (ectxAt F s t).y) =
      (Ico (gfirst F s I K t).1 R.1).filter (ELDrop F s (ectxAt F s t).y) ∪
        (Ico R.1 R'.1).filter (ELDrop F s (ectxAt F s t).y) := by
    rw [← filter_union, Ico_union_Ico_eq_Ico hs hle]
  have hdisj : Disjoint ((Ico (gfirst F s I K t).1 R.1).filter (ELDrop F s (ectxAt F s t).y))
      ((Ico R.1 R'.1).filter (ELDrop F s (ectxAt F s t).y)) :=
    disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
  have hc := card_union_of_disjoint hdisj
  rw [← hsplit] at hc
  unfold gkap at hk
  have hpos : 0 < ((Ico R.1 R'.1).filter (ELDrop F s (ectxAt F s t).y)).card :=
    card_pos.2 ⟨σ, mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, hD⟩⟩
  omega

lemma gkap_mono {t : ℕ} {R R' : ℕ × ℕ} (hle : R.1 ≤ R'.1) : gkap F s I K t R ≤ gkap F s I K t R' := by
  classical
  unfold gkap
  exact card_le_card (filter_subset_filter _ (Ico_subset_Ico_right hle))

lemma gkap_le (hg : GOK F s B I K) {t : ℕ} {R : ℕ × ℕ} (hR : R ∈ gGrp F s I K t) :
    gkap F s I K t R ≤ gDd F s I K t := by
  classical
  unfold gkap gDd
  exact card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (ggrp_spec hg hR).2.2.1))

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **The drops in the group windows of one slot**: `Σ_t D'_t ≤ 22 (n − 1) Z`. -/
theorem gsum_Dd (hg : GOK F s B I K) {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) (ℓ : Fin n) :
    ∑ t ∈ (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty), (gDd F s I K t : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) * (22 * Z) := by
  classical
  set T := (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty)
  have hy : ∀ t ∈ T, (ectxAt F s t).y = ℓ := fun t ht => (gelst_spec hg (mem_filter.1 ht).1).1
  set f : ℕ → ℝ := fun τ => if ELDrop F s ℓ τ then 1 else 0
  have hf : ∀ τ, 0 ≤ f τ := fun τ => by simp only [f]; split_ifs <;> norm_num
  have h1 := goverlap_sum hr hg ℓ f hf
  have e : ∀ t ∈ T, (gDd F s I K t : ℝ) = ∑ τ ∈ Ico (gfirst F s I K t).1 t, f τ := fun t ht => by
    unfold gDd; rw [hy t ht, card_filter]; push_cast; rfl
  rw [sum_congr rfl e]
  have e2 : ∑ τ ∈ range B, f τ = (((range B).filter (ELDrop F s ℓ)).card : ℝ) := by
    rw [card_filter]; push_cast; rfl
  have hdr := edrops_le hr ℓ B
  have hb := bin22_lt_Z ((hr.finv 0).pos ℓ) (hZ ℓ)
  have h3 : (((range B).filter (ELDrop F s ℓ)).card : ℝ) ≤ 22 * Z := by
    have : ((range B).filter (ELDrop F s ℓ)).card ≤ 22 * Z := by omega
    exact_mod_cast this
  rw [e2] at h1
  calc _ ≤ ((n - 1 : ℕ) : ℝ) * (((range B).filter (ELDrop F s ℓ)).card : ℝ) := h1
    _ ≤ ((n - 1 : ℕ) : ℝ) * (22 * Z) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

end GSeg

end QuiverMutation.SimpleDesc.Evict
