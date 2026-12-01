import QuiverMutation.LinN.Batched

/-!
# Theorem N, Lemma 2.2: a phase of batched witnessed folding costs at most `4n² + 3n ≤ 6n²` macro-steps

`docs/lean-ug/LINN-BLUEPRINT.md` §3 (reduce-n-power Lemma 2.2). Macro-steps are batch firings, firings on finite
(positive definite) components, and affine blocks (counted once each, `IsMacro`); every firing of the fold is one
of these or an internal firing of an affine block, so this bounds all the primitive steps of a phase.

A phase is a run segment `[s, e)` starting with `I = ∅` and `rst = false`, with no completed reset before its last
step (`phase_cost`, hypothesis `hph`). Its PSD portion `[s, m)` (`rst = false`) has a final PSD set `F = I(m)`; the
sets `I(t)` are nested. For a component `D` of `F` (`cost_comp`):
* `D` positive definite: the firings at `D` form one positive play on `D` (firings elsewhere in `F` do not move the
  pairings on `D`), so at most `4|D|²` (Lemma 2.1, `firings_le`);
* `D` not positive definite: before the round `t_c` completing `D`, the firings at `D` are a play on the proper,
  hence positive definite, subset `D ∩ I(t_c)` (`pdOn_of_ssubset`): `≤ 4|D|²`; after it, no finite-component firing
  at `D`, at most one batch firing per node of `D` (`D` is never positive at a later round), and at most one affine
  block (afterwards `D` stays nonpositive).
Summing over the components (`cost_portion`) gives `4|F|² + 2|F|`; the reset batch adds at most `n` firings.
-/

namespace QuiverMutation.LinN

open UGFinite UGStrategy Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {hα : ι → ℝ}

/-! ### Step facts -/

section StepFacts

variable {c c' : BCfg ι} {k : Kind} {σ : ι}

lemma BStep.rst_false (hc : Good A c) (h : BStep A hα c k σ c') (hk : k ≠ .round) (hkb : k ≠ .batch) :
    c.rst = false := by
  by_contra hr
  have hne := hc.rstB (by simpa using hr)
  cases h with
  | round => exact hk rfl
  | batch => exact hkb rfl
  | fold hB => rw [hB] at hne; simp at hne
  | affStart hB => rw [hB] at hne; simp at hne
  | affCont haff => rw [(hc.aff _ haff).1] at hne; simp at hne

lemma BStep.I_mono (h : BStep A hα c k σ c') (hr : c.rst = false) : c.I ⊆ c'.I := by
  cases h with
  | round hB haff hI hT hp hh hB' haff' hpsd hrst =>
    by_cases hq : PSDon A (c.I ∪ posSet c.p)
    · rw [(hpsd hq).1]; exact subset_union_left
    · rw [(hrst hq).1]
  | batch hσ hT hp hh hB' haff' hdone hcont => rw [(hcont (by simp [hr])).1]
  | fold hB haff hT hσ hpos hpd hp hh hI' => rw [hI']
  | affStart hB haff hT hσ hpos hnpd hp hh hI' => rw [hI']
  | affCont haff hT hσ hpos hp hh hI' => rw [hI']

lemma BStep.I_eq (h : BStep A hα c k σ c') (hr : c.rst = false) (hk : k ≠ .round) : c'.I = c.I := by
  cases h with
  | round => exact absurd rfl hk
  | batch hσ hT hp hh hB' haff' hdone hcont => rw [(hcont (by simp [hr])).1]
  | fold hB haff hT hσ hpos hpd hp hh hI' => rw [hI']
  | affStart hB haff hT hσ hpos hnpd hp hh hI' => rw [hI']
  | affCont haff hT hσ hpos hp hh hI' => rw [hI']

lemma BStep.B_mem (h : BStep A hα c k σ c') {τ : ι} (hτ : τ ∈ c'.B) :
    τ ∈ c.B ∨ (k = .round ∧ (∀ x ∈ c.I, c.p x ≤ 0) ∧ 0 < c.p τ) := by
  cases h with
  | round hB haff hI hT hp hh hB' => right; rw [hB', mem_posSet] at hτ; exact ⟨rfl, hI, hτ⟩
  | batch hσ hT hp hh hB' => left; rw [hB'] at hτ; exact mem_of_mem_erase hτ
  | fold hB haff hT hσ hpos hpd hp hh hI' hB' => rw [hB'] at hτ; simp at hτ
  | affStart hB haff hT hσ hpos hnpd hp hh hI' hB' => rw [hB'] at hτ; simp at hτ
  | affCont haff hT hσ hpos hp hh hI' hB' => left; rwa [hB'] at hτ

lemma BStep.batch_data (h : BStep A hα c .batch σ c') : σ ∈ c.B ∧ c'.B = c.B.erase σ := by
  cases h with
  | batch hσ hT hp hh hB' => exact ⟨hσ, hB'⟩

lemma BStep.fold_pd (h : BStep A hα c .fold σ c') : PDon A (compOf A c.I σ) := by
  cases h with
  | fold hB haff hT hσ hpos hpd => exact hpd

lemma BStep.affStart_data (h : BStep A hα c .affStart σ c') :
    c.aff = none ∧ c'.aff = if ∃ τ ∈ compOf A c.I σ, 0 < c'.p τ then some (compOf A c.I σ) else none := by
  cases h with
  | affStart hB haff hT hσ hpos hnpd hp hh hI' hB' hrst' haff' => exact ⟨haff, haff'⟩

lemma BStep.aff_some (hc : Good A c) (h : BStep A hα c k σ c') {C : Finset ι} (hC : c.aff = some C) :
    k = .affCont ∧ c'.aff = if ∃ τ ∈ C, 0 < c'.p τ then some C else none := by
  cases h with
  | round hB haff => rw [haff] at hC; simp at hC
  | batch hσ => rw [(hc.aff _ hC).1] at hσ; simp at hσ
  | fold hB haff => rw [haff] at hC; simp at hC
  | affStart hB haff => rw [haff] at hC; simp at hC
  | affCont haff hT hσ hpos hp hh hI' hB' hrst' haff' =>
    rw [haff] at hC; cases hC; exact ⟨rfl, haff'⟩

lemma BStep.rst_persist (hc : Good A c) (h : BStep A hα c k σ c') (hr : c.rst = true)
    (hB : c'.B.Nonempty) : c'.rst = true ∧ k = .batch := by
  have hk := (h.batch_of_ne hc (hc.rstB hr)).1
  subst hk
  cases h with
  | batch hσ hT hp hh hB' haff' hdone hcont =>
    refine ⟨?_, rfl⟩
    rw [(hcont fun hq => by rw [hB', hq.1] at hB; simp at hB).2, hr]

end StepFacts

/-! ### Firings on a positive definite set -/

section Run

variable {g : ℕ → BCfg ι} {kk : ℕ → Kind} {nn : ℕ → ι}

/-- **Firings at nodes of a positive definite set `D`**, while the other firings do not touch `D`: at most
`4|D|²` (Lemma 2.1). -/
theorem firings_le (hA : GCM A) {a b : ℕ} (hr : BRun A hα g kk nn a b)
    (hg : ∀ t, a ≤ t → t ≤ b → Good A (g t)) {D : Finset ι} (hD : PDon A D)
    (hzero : ∀ t, a ≤ t → t < b → kk t ≠ .round → nn t ∉ D → ∀ d ∈ D, A d (nn t) = 0) :
    ((Ico a b).filter fun t => kk t ≠ .round ∧ nn t ∈ D).card ≤ 4 * D.card ^ 2 := by
  classical
  let fires : ℕ → Option D := fun t => if h : kk t ≠ .round ∧ nn t ∈ D then some ⟨nn t, h.2⟩ else none
  have key := stutter_play (gcm_subM hA D) hD.posDefZ (P := fun t (d : D) => (g t).p d) (a := a) (b := b) fires
    (fun t h1 h2 σ hσ => by
      by_cases h : kk t ≠ .round ∧ nn t ∈ D
      · rw [show fires t = some ⟨nn t, h.2⟩ from dif_pos h] at hσ
        cases Option.some.inj hσ
        refine ⟨(step_pos (hg t h1 h2.le) (hr t h1 h2) h.1).1, ?_⟩
        rcases (hr t h1 h2).p_eq with ⟨hk, -⟩ | ⟨-, hp⟩
        · exact absurd hk h.1
        · funext d; simp only [hp, UGCharge.fire, subM]
      · simp [fires, h] at hσ)
    (fun t h1 h2 hσ => by
      by_cases h : kk t ≠ .round ∧ nn t ∈ D
      · simp [fires, h] at hσ
      · rcases (hr t h1 h2).p_eq with ⟨-, hp⟩ | ⟨hk, hp⟩
        · funext d; simp [hp]
        · have hnD : nn t ∉ D := fun hm => h ⟨hk, hm⟩
          funext d; simp only [hp]; exact fire_zero (hzero t h1 h2 hk hnD d d.2))
  rw [Fintype.card_coe] at key
  refine le_trans (le_of_eq ?_) key
  congr 1; ext t
  by_cases h : kk t ≠ .round ∧ nn t ∈ D <;> simp [fires, h]

/-! ### The PSD portion of a phase -/

/-- The PSD portion of a phase: a run on `[s, m)` with `rst = false`, from `I = ∅`. -/
structure Portion (A : Matrix ι ι ℤ) (hα : ι → ℝ) (g : ℕ → BCfg ι) (kk : ℕ → Kind) (nn : ℕ → ι)
    (s m : ℕ) : Prop where
  run : BRun A hα g kk nn s m
  good : ∀ t, s ≤ t → t ≤ m → Good A (g t)
  rst : ∀ t, s ≤ t → t < m → (g t).rst = false
  I0 : (g s).I = ∅
  le : s ≤ m

variable {s m : ℕ} (P : Portion A hα g kk nn s m)
include P

lemma Portion.I_mono {t t' : ℕ} (hst : s ≤ t) (htt : t ≤ t') (ht' : t' ≤ m) : (g t).I ⊆ (g t').I := by
  induction t', htt using Nat.le_induction with
  | base => exact Subset.rfl
  | succ u hu ih =>
    exact (ih (by omega)).trans ((P.run u (by omega) (by omega)).I_mono (P.rst u (by omega) (by omega)))

lemma Portion.mem_F {t : ℕ} (h1 : s ≤ t) (h2 : t < m) (hk : kk t ≠ .round) : nn t ∈ (g t).I :=
  (P.run t h1 h2).mem_I (P.good t h1 h2.le) hk (P.rst t h1 h2)

/-- Firings outside a component `D` of `F` do not touch `D`. -/
lemma Portion.zero_out {σ₀ : ι} {t : ℕ} (h1 : s ≤ t) (h2 : t < m) (hk : kk t ≠ .round)
    (hn : nn t ∉ compOf A (g m).I σ₀) : ∀ d ∈ compOf A (g m).I σ₀, A d (nn t) = 0 := by
  intro d hd
  by_contra hne
  exact hn (compOf_closed hd (P.I_mono h1 h2.le le_rfl (P.mem_F h1 h2 hk)) hne)

/-- **The cost of one component** of the final PSD set. -/
theorem Portion.cost_comp (hA : GCM A) {σ₀ : ι} (hσ₀ : σ₀ ∈ (g m).I) :
    ((Ico s m).filter fun t => IsMacro (kk t) ∧ nn t ∈ compOf A (g m).I σ₀).card ≤
      4 * (compOf A (g m).I σ₀).card ^ 2 + (compOf A (g m).I σ₀).card + 1 := by
  classical
  set F := (g m).I with hF
  set D := compOf A F σ₀ with hDdef
  have hDF : D ⊆ F := compOf_sub _ _
  have hmac : ∀ t, IsMacro (kk t) → kk t ≠ .round := by
    intro t h; rcases h with h | h | h <;> rw [h] <;> decide
  by_cases hpd : PDon A D
  · -- positive definite component
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans (card_le_card fun t ht => ?_) (firings_le hA P.run P.good hpd
      fun t h1 h2 hk hn => P.zero_out h1 h2 hk hn)
    obtain ⟨ht1, ht2, ht3⟩ := by simpa only [mem_filter] using ht
    exact mem_filter.2 ⟨ht1, hmac t ht2, ht3⟩
  -- affine component
  have hDne : D.Nonempty := ⟨σ₀, self_mem_compOf hσ₀⟩
  have hsm : s < m := by
    rcases Nat.lt_or_ge s m with h' | h'
    · exact h'
    · exfalso
      have hms : m = s := le_antisymm h' P.le
      obtain ⟨d, hd⟩ := hDne
      have hdF := hDF hd
      rw [hF, hms, P.I0] at hdF; simp at hdF
  have hex : ∃ t, s ≤ t ∧ t < m ∧ D ⊆ (g (t + 1)).I := ⟨m - 1, by omega, by omega, by
    rw [show m - 1 + 1 = m by omega]; exact hDF⟩
  obtain ⟨tc, ⟨htc1, htc2, htc3⟩, hmin⟩ : ∃ tc, (s ≤ tc ∧ tc < m ∧ D ⊆ (g (tc + 1)).I) ∧
      ∀ t, t < tc → ¬ (s ≤ t ∧ t < m ∧ D ⊆ (g (t + 1)).I) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hnot : ¬ D ⊆ (g tc).I := by
    intro hsub
    rcases Nat.eq_or_lt_of_le htc1 with heq | hlt
    · rw [← heq, P.I0] at hsub; obtain ⟨d, hd⟩ := hDne; exact absurd (hsub hd) (by simp)
    · exact hmin (tc - 1) (by omega) ⟨by omega, by omega, by rw [show tc - 1 + 1 = tc by omega]; exact hsub⟩
  have hround : kk tc = .round := by
    by_contra hk
    exact hnot ((P.run tc htc1 htc2).I_eq (P.rst tc htc1 htc2) hk ▸ htc3)
  set D' := D ∩ (g tc).I
  have hpsdD : PSDon A D := fun x hx => (P.good m (by omega) le_rfl).psd x fun i hi => hx i fun h' => hi (hDF h')
  have hD'ne : D' ≠ D := fun h' => hnot (h' ▸ inter_subset_right)
  have hD'pd : PDon A D' := pdOn_of_ssubset hA (compOf_conn hA) hpsdD inter_subset_left hD'ne
  have hcompD : ∀ σ ∈ D, compOf A F σ = D := fun σ hσ => compOf_eq hA hσ
  -- part 1: before `tc`
  have part1 : ((Ico s tc).filter fun t => kk t ≠ .round ∧ nn t ∈ D).card ≤ 4 * D.card ^ 2 := by
    have hrun1 : BRun A hα g kk nn s tc := fun t h1 h2 => P.run t h1 (by omega)
    have hsub : ∀ t, s ≤ t → t < tc → kk t ≠ .round → nn t ∈ D → nn t ∈ D' := fun t h1 h2 hk hn =>
      mem_inter.2 ⟨hn, P.I_mono h1 h2.le htc2.le (P.mem_F h1 (by omega) hk)⟩
    calc _ ≤ ((Ico s tc).filter fun t => kk t ≠ .round ∧ nn t ∈ D').card := by
          refine card_le_card fun t ht => ?_
          obtain ⟨ht1, ht2, ht3⟩ := by simpa only [mem_filter, mem_Ico] using ht
          exact mem_filter.2 ⟨mem_Ico.2 ht1, ht2, hsub t ht1.1 ht1.2 ht2 ht3⟩
      _ ≤ 4 * D'.card ^ 2 := firings_le hA hrun1 (fun t h1 h2 => P.good t h1 (by omega)) hD'pd
          fun t h1 h2 hk hn d hd => by
            have hnD : nn t ∉ D := fun hm => hn (hsub t h1 h2 hk hm)
            exact P.zero_out h1 (by omega) hk hnD d (inter_subset_left hd)
      _ ≤ 4 * D.card ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (card_le_card inter_subset_left) 2)
  -- after `tc`, `D ⊆ I(t)` and the component of a node of `D` in `I(t)` is `D`
  have hDI : ∀ t, tc + 1 ≤ t → t ≤ m → D ⊆ (g t).I := fun t h1 h2 =>
    htc3.trans (P.I_mono (by omega) h1 h2)
  have hcompI : ∀ t, tc + 1 ≤ t → t ≤ m → ∀ σ ∈ D, compOf A (g t).I σ = D := by
    intro t h1 h2 σ hσ
    rw [compOf_eq_of_sub (P.I_mono (by omega) h2 le_rfl) (by rw [hcompD σ hσ]; exact hDI t h1 h2)]
    exact hcompD σ hσ
  -- part 2a: batch firings at `D` after `tc` hit distinct nodes
  have part2a : ((Ico (tc + 1) m).filter fun t => kk t = .batch ∧ nn t ∈ D).card ≤ D.card := by
    refine card_le_card_of_injOn nn (fun t ht => (mem_filter.1 ht).2.2) ?_
    intro t ht t' ht' heq
    obtain ⟨⟨ht1, ht2⟩, hk, hn⟩ := by simpa only [coe_filter, Set.mem_setOf_eq, mem_Ico] using ht
    obtain ⟨⟨ht1', ht2'⟩, hk', hn'⟩ := by simpa only [coe_filter, Set.mem_setOf_eq, mem_Ico] using ht'
    by_contra hne
    -- WLOG `t < t'`
    have main : ∀ a b, tc + 1 ≤ a → a < b → b < m → kk a = .batch → kk b = .batch → nn a = nn b →
        nn a ∈ D → False := by
      intro a b ha hab hb hka hkb hnab hna
      have hstepa := P.run a (by omega) (by omega)
      rw [hka] at hstepa
      obtain ⟨-, hBa⟩ := hstepa.batch_data
      have hnot : ∀ u, a + 1 ≤ u → u ≤ b → nn a ∉ (g u).B := by
        intro u hu hub
        induction u, hu using Nat.le_induction with
        | base => rw [hBa]; simp
        | succ u hu ih =>
          intro hmem
          rcases (P.run u (by omega) (by omega)).B_mem hmem with h' | ⟨-, hI, hpos⟩
          · exact ih (by omega) h'
          · have := hI _ (hDI u (by omega) (by omega) hna); omega
      have hstepb := P.run b (by omega) hb
      rw [hkb] at hstepb
      exact hnot b (by omega) le_rfl (hnab ▸ hstepb.batch_data.1)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact main t t' ht1 hlt ht2' hk hk' heq hn
    · exact main t' t ht1' hlt ht2 hk' hk heq.symm hn'
  -- part 2b: at most one affine block on `D` after `tc`
  have part2b : ((Ico (tc + 1) m).filter fun t => kk t = .affStart ∧ nn t ∈ D).card ≤ 1 := by
    refine card_le_one.2 fun t ht t' ht' => ?_
    obtain ⟨⟨ht1, ht2⟩, hk, hn⟩ := by simpa only [mem_filter, mem_Ico] using ht
    obtain ⟨⟨ht1', ht2'⟩, hk', hn'⟩ := by simpa only [mem_filter, mem_Ico] using ht'
    by_contra hne
    have main : ∀ a b, tc + 1 ≤ a → a < b → b < m → kk a = .affStart → kk b = .affStart → nn a ∈ D →
        nn b ∈ D → False := by
      intro a b ha hab hb hka hkb hna hnb
      -- after the block started at `a`, `D` is in the block or nonpositive
      have inv : ∀ u, a + 1 ≤ u → u ≤ m → (g u).aff = some D ∨ ∀ d ∈ D, (g u).p d ≤ 0 := by
        intro u hu hum
        induction u, hu using Nat.le_induction with
        | base =>
          have hstepa := P.run a (by omega) (by omega)
          rw [hka] at hstepa
          obtain ⟨-, haff'⟩ := hstepa.affStart_data
          rw [hcompI a (by omega) (by omega) _ hna] at haff'
          by_cases hq : ∃ τ ∈ D, 0 < (g (a + 1)).p τ
          · left; rw [haff', if_pos hq]
          · right; push Not at hq; exact hq
        | succ u hu ih =>
          have hstep := P.run u (by omega) (by omega)
          have hgu := P.good u (by omega) (by omega)
          rcases ih (by omega) with hA' | hneg
          · obtain ⟨-, haff'⟩ := hstep.aff_some hgu hA'
            by_cases hq : ∃ τ ∈ D, 0 < (g (u + 1)).p τ
            · left; rw [haff', if_pos hq]
            · right; push Not at hq; exact hq
          · right
            intro d hd
            rcases hstep.p_eq with ⟨-, hp⟩ | ⟨hk, hp⟩
            · rw [hp]; exact hneg d hd
            · have hpos := (step_pos hgu hstep hk).1
              have hnD : nn u ∉ D := fun hm => by have := hneg _ hm; omega
              rw [hp, fire_zero (P.zero_out (by omega) (by omega) hk hnD d hd)]
              exact hneg d hd
      have hstepb := P.run b (by omega) hb
      rw [hkb] at hstepb
      have hposb := (step_pos (P.good b (by omega) (by omega)) hstepb (by decide)).1
      rcases inv b (by omega) (by omega) with h' | h'
      · rw [hstepb.affStart_data.1] at h'; simp at h'
      · have := h' _ hnb; omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact main t t' ht1 hlt ht2' hk hk' hn hn'
    · exact main t' t ht1' hlt ht2 hk' hk hn' hn
  -- part 2: macro-steps at `D` after `tc`
  have part2 : ((Ico (tc + 1) m).filter fun t => IsMacro (kk t) ∧ nn t ∈ D).card ≤ D.card + 1 := by
    calc _ ≤ ((Ico (tc + 1) m).filter (fun t => kk t = .batch ∧ nn t ∈ D) ∪
          (Ico (tc + 1) m).filter (fun t => kk t = .affStart ∧ nn t ∈ D)).card := by
          refine card_le_card fun t ht => ?_
          obtain ⟨ht1, ht2, ht3⟩ := by simpa only [mem_filter] using ht
          obtain ⟨h1, h2⟩ := mem_Ico.1 ht1
          rw [mem_union, mem_filter, mem_filter]
          rcases ht2 with hk | hk | hk
          · exact Or.inl ⟨ht1, hk, ht3⟩
          · exfalso
            have hstep := P.run t (by omega) h2
            rw [hk] at hstep
            have := hstep.fold_pd
            rw [hcompI t h1 h2.le _ ht3] at this
            exact hpd this
          · exact Or.inr ⟨ht1, hk, ht3⟩
      _ ≤ _ := (card_union_le _ _).trans (by omega)
  -- assembly
  calc _ ≤ ((Ico s tc).filter fun t => kk t ≠ .round ∧ nn t ∈ D).card +
        ((Ico (tc + 1) m).filter fun t => IsMacro (kk t) ∧ nn t ∈ D).card := by
        refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
        obtain ⟨ht1, ht2, ht3⟩ := by simpa only [mem_filter] using ht
        obtain ⟨h1, h2⟩ := mem_Ico.1 ht1
        rw [mem_union, mem_filter, mem_filter, mem_Ico, mem_Ico]
        rcases lt_trichotomy t tc with hlt | heq | hgt
        · exact Or.inl ⟨⟨h1, hlt⟩, hmac t ht2, ht3⟩
        · exfalso; rw [heq, hround] at ht2; rcases ht2 with h | h | h <;> exact absurd h (by decide)
        · exact Or.inr ⟨⟨hgt, h2⟩, ht2, ht3⟩
    _ ≤ _ := by have := part1; have := part2; omega

/-- **The PSD portion costs at most `4|F|² + 2|F|`.** -/
theorem Portion.cost (hA : GCM A) :
    ((Ico s m).filter fun t => IsMacro (kk t)).card ≤ 4 * (g m).I.card ^ 2 + 2 * (g m).I.card := by
  classical
  set F := (g m).I with hF
  set comps := F.image (compOf A F)
  set MS := (Ico s m).filter fun t => IsMacro (kk t)
  have hmac : ∀ t, IsMacro (kk t) → kk t ≠ .round := by
    intro t h; rcases h with h | h | h <;> rw [h] <;> decide
  have hnF : ∀ t ∈ MS, nn t ∈ F := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    obtain ⟨h1, h2⟩ := mem_Ico.1 ht1
    exact P.I_mono h1 h2.le le_rfl (P.mem_F h1 h2 (hmac t ht2))
  have h1 : MS.card = ∑ D ∈ comps, (MS.filter fun t => compOf A F (nn t) = D).card :=
    card_eq_sum_card_fiberwise fun t ht => mem_image.2 ⟨nn t, hnF t ht, rfl⟩
  have h2 : ∀ D ∈ comps, (MS.filter fun t => compOf A F (nn t) = D).card ≤ 4 * D.card ^ 2 + D.card + 1 := by
    intro D hD
    obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.1 hD
    refine le_trans (card_le_card fun t ht => ?_) (P.cost_comp hA hσ₀)
    obtain ⟨htM, hc⟩ := mem_filter.1 ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 htM
    exact mem_filter.2 ⟨ht1, ht2, hc ▸ self_mem_compOf (hnF t htM)⟩
  have h3 : F.card = ∑ D ∈ comps, D.card := by
    rw [card_eq_sum_card_fiberwise (f := compOf A F) (t := comps) fun σ hσ => mem_image.2 ⟨σ, hσ, rfl⟩]
    refine sum_congr rfl fun D hD => ?_
    obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.1 hD
    congr 1
    ext τ
    simp only [mem_filter]
    constructor
    · rintro ⟨hτ, he⟩; rw [← he]; exact self_mem_compOf hτ
    · intro hτ; exact ⟨compOf_sub _ _ hτ, compOf_eq hA hτ⟩
  have h4 : ∑ D ∈ comps, D.card ^ 2 ≤ F.card ^ 2 := by
    calc ∑ D ∈ comps, D.card ^ 2 ≤ ∑ D ∈ comps, D.card * F.card := by
          refine sum_le_sum fun D hD => ?_
          obtain ⟨σ₀, -, rfl⟩ := mem_image.1 hD
          rw [sq]; exact Nat.mul_le_mul_left _ (card_le_card (compOf_sub _ _))
      _ = F.card ^ 2 := by rw [← sum_mul, ← h3, sq]
  have h5 : comps.card ≤ F.card := card_image_le
  calc MS.card ≤ ∑ D ∈ comps, (4 * D.card ^ 2 + D.card + 1) := h1 ▸ sum_le_sum h2
    _ = 4 * ∑ D ∈ comps, D.card ^ 2 + ∑ D ∈ comps, D.card + comps.card := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, card_eq_sum_ones]
    _ ≤ _ := by rw [← h3]; omega

omit P

/-! ### A whole phase -/

/-- **Lemma 2.2.** A phase (from `I = ∅`, with no completed reset before its last step) has at most
`4n² + 3n` macro-steps, `n = |ι|`. -/
theorem phase_cost (hA : GCM A) {e : ℕ} (hr : BRun A hα g kk nn s e) (h0 : Good A (g s))
    (hI0 : (g s).I = ∅) (hph : ∀ t, s ≤ t → t + 1 < e → ¬ ((g t).rst = true ∧ (g (t + 1)).B = ∅)) :
    ((Ico s e).filter fun t => IsMacro (kk t)).card ≤ 4 * Fintype.card ι ^ 2 + 3 * Fintype.card ι := by
  classical
  rcases le_or_gt e s with hes | hse
  · rw [Ico_eq_empty_of_le hes]; simp
  have hg := hr.good hA h0
  -- the first time with `rst = true`
  obtain ⟨m, hsm, hme, hfalse, htrue⟩ : ∃ m, s ≤ m ∧ m ≤ e ∧ (∀ t, s ≤ t → t < m → (g t).rst = false) ∧
      (∀ t, m ≤ t → t < e → (g t).rst = true) := by
    by_cases hex : ∃ t, s ≤ t ∧ t < e ∧ (g t).rst = true
    · set m := Nat.find hex
      obtain ⟨hm1, hm2, hm3⟩ := Nat.find_spec hex
      refine ⟨m, hm1, hm2.le, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
      · by_contra h'
        exact Nat.find_min hex h2 ⟨h1, by omega, by simpa using h'⟩
      · induction t, h1 using Nat.le_induction with
        | base => exact hm3
        | succ u hu ih =>
          have ih := ih (by omega)
          have hne : (g (u + 1)).B.Nonempty := by
            rw [nonempty_iff_ne_empty]; exact fun h' => hph u (by omega) (by omega) ⟨ih, h'⟩
          exact ((hr u (by omega) (by omega)).rst_persist (hg u (by omega) (by omega)) ih hne).1
    · push Not at hex
      exact ⟨e, hse.le, le_rfl, fun t h1 h2 => by simpa using hex t h1 h2, fun t h1 h2 => by omega⟩
  have P : Portion A hα g kk nn s m :=
    ⟨fun t h1 h2 => hr t h1 (by omega), fun t h1 h2 => hg t h1 (by omega), hfalse, hI0, hsm⟩
  have hpart := P.cost hA
  -- the reset batch: distinct nodes
  have hbatch : ((Ico m e).filter fun t => IsMacro (kk t)).card ≤ Fintype.card ι := by
    have hkb : ∀ t, m ≤ t → t < e → kk t = .batch ∧ nn t ∈ (g t).B ∧ (g (t + 1)).B = (g t).B.erase (nn t) := by
      intro t h1 h2
      have hgt := hg t (by omega) (by omega)
      exact (hr t (by omega) h2).batch_of_ne hgt (hgt.rstB (htrue t h1 h2))
    refine le_trans (card_le_card_of_injOn nn (fun _ _ => mem_univ _) ?_) (by rw [card_univ])
    intro t ht t' ht' heq
    obtain ⟨⟨ht1, ht2⟩, -⟩ := by simpa only [coe_filter, Set.mem_setOf_eq, mem_Ico] using ht
    obtain ⟨⟨ht1', ht2'⟩, -⟩ := by simpa only [coe_filter, Set.mem_setOf_eq, mem_Ico] using ht'
    by_contra hne
    have main : ∀ a b, m ≤ a → a < b → b < e → nn a = nn b → False := by
      intro a b ha hab hb hab'
      have hnot : ∀ u, a + 1 ≤ u → u ≤ b → nn a ∉ (g u).B := by
        intro u hu hub
        induction u, hu using Nat.le_induction with
        | base => rw [(hkb a ha (by omega)).2.2]; simp
        | succ u hu ih =>
          rw [(hkb u (by omega) (by omega)).2.2]
          exact fun h' => ih (by omega) (mem_of_mem_erase h')
      exact hnot b (by omega) le_rfl (hab' ▸ (hkb b (by omega) hb).2.1)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact main t t' ht1 hlt ht2' heq
    · exact main t' t ht1' hlt ht2 heq.symm
  have hsplit : ((Ico s e).filter fun t => IsMacro (kk t)) =
      ((Ico s m).filter fun t => IsMacro (kk t)) ∪ ((Ico m e).filter fun t => IsMacro (kk t)) := by
    rw [← filter_union, Ico_union_Ico_eq_Ico hsm hme]
  have hF : (g m).I.card ≤ Fintype.card ι := card_le_univ _
  rw [hsplit]
  refine (card_union_le _ _).trans ?_
  have := Nat.pow_le_pow_left hF 2
  omega

/-- **Lemma 2.2, `6n²` form** (`n ≥ 2`). -/
theorem phase_cost_six (hA : GCM A) {e : ℕ} (hr : BRun A hα g kk nn s e) (h0 : Good A (g s))
    (hI0 : (g s).I = ∅) (hph : ∀ t, s ≤ t → t + 1 < e → ¬ ((g t).rst = true ∧ (g (t + 1)).B = ∅))
    (hn : 2 ≤ Fintype.card ι) :
    ((Ico s e).filter fun t => IsMacro (kk t)).card ≤ 6 * Fintype.card ι ^ 2 := by
  have := phase_cost hA hr h0 hI0 hph
  nlinarith

end Run

end QuiverMutation.LinN
