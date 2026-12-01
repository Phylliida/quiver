import QuiverMutation.LinN.TotalEG
import QuiverMutation.LinN.CausalWire
import QuiverMutation.LinN.EpochN

/-!
# Theorem N, n⁵ form: the group data of a run of the batched strategy

`docs/lean-ug/LINN-BLUEPRINT.md`, assembly steps E–G (wiring). For a run `g` of the batched strategy
(`StrategyN.lean`) from a configuration with `cur = none`:

* `coreN`: the `RunCore` (roots `rootsN g`, heights `ev φ`, the bins of `Lin28.bin`, `CausalHypN` from
  `causalHypN_of_run`);
* `resetsN ℓ`: the completed resets of `ℓ` (end times `t + 1` of the steps `t` with `ResetDone`), phase starts
  `phStart`, patterns `resetPat`, from `reset_data`; `Lst` = the resets after which the fold of `ℓ` does not continue
  quietly to a further completed reset;
* `Lst_card_le`: `|Lst_ℓ| ≤ #non-calm + 1` (two such resets are separated by a non-calm step: `never_returnN`);
* `ExN ℓ`: the steps changing `ℓ` that are not fold steps of `ℓ` (the Euclidean steps on `ℓ`), and
  `sum_ExN_le`: `Σ_ℓ |ExN ℓ| ≤ 2·#non-calm`.
-/

namespace QuiverMutation.LinN

open Finset Lin28 Matrix Kac Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

section Core

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {H0 : ℝ}
  (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n)

/-- **The run core of a run of the batched strategy.** -/
noncomputable def coreN : RunCore (Fin n) (Vec n) where
  T := T
  g := rootsN g
  ht := ev φ
  bin := fun a => ⌊lg hmin (ev φ a)⌋
  Pos := fun x y => 0 < bil (cartan B) x y
  Comp := CompN g
  hmin := hmin
  H0 := H0
  hmin_pos := hs.hm
  hmin_H0 := (Lin28.hmin_le hs (g 0).st ⟨0, hn⟩).trans (hH0 _)
  causal := causalHypN_of_run hs hrun le_rfl
  hmin_le := fun t _ k => Lin28.hmin_le hs (g t).st k
  H0_ge := hH0
  bin_half := fun t _ t' _ i j h => by
    have := half_lt_of_floor_le hs.hm (Lin28.ev_pos (g t).st i) (Lin28.ev_pos (g t').st j) h
    show ev φ ((g t).st.1 i) < 2 * ev φ ((g t').st.1 j)
    linarith

lemma coreN_g (t : ℕ) (k : Fin n) : (coreN hs hrun hH0 hn).g t k = (g t).st.1 k := rfl
lemma coreN_bin (t : ℕ) (k : Fin n) : (coreN hs hrun hH0 hn).bin ((coreN hs hrun hH0 hn).g t k) = bin hmin (g t).st k :=
  rfl
lemma coreN_T : (coreN hs hrun hH0 hn).T = T := rfl

/-- A calm fold step of `ℓ` is quiet. -/
lemma quiet_of_calmFold {ℓ : Fin n} {u : ℕ} (h : CalmFold hmin g ℓ u) : Quiet (coreN hs hrun hH0 hn) ℓ u := by
  obtain ⟨⟨k, σ, hf⟩, hc⟩ := h
  exact ⟨fun j hj => fold_other hs hf hj, hc ℓ⟩

end Core

section Resets

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none)
  {H0 : ℝ} (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n)

open Classical in
/-- The end times of the completed resets of `ℓ`. -/
noncomputable def RsN (hmin : ℝ) (g : ℕ → CfgN B φ) (T : ℕ) (ℓ : Fin n) : Finset ℕ :=
  ((range T).filter fun t => ResetDone hmin g ℓ t).image (· + 1)

lemma mem_RsN {ℓ : Fin n} {R : ℕ} : R ∈ RsN hmin g T ℓ ↔ 0 < R ∧ R - 1 < T ∧ ResetDone hmin g ℓ (R - 1) := by
  classical
  unfold RsN
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by simpa using h1, by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨R - 1, ⟨h1, h2⟩, by omega⟩

include hs hrun h0 in
lemma rdN {ℓ : Fin n} {R : ℕ} (hR : R ∈ RsN hmin g T ℓ) :
    ResetData hmin g ℓ (R - 1) (phStart hmin g ℓ (R - 1)) (lastRound hmin g ℓ (R - 1)) :=
  reset_data hs hrun h0 (mem_RsN.1 hR).2.1 (mem_RsN.1 hR).2.2

include hs hrun h0 in
/-- The pattern facts at a completed reset, transported to the phase start. -/
lemma patt_low {ℓ : Fin n} {R : ℕ} (hR : R ∈ RsN hmin g T ℓ) {i : Fin n} (hi : i ∈ resetPat hmin g ℓ (R - 1)) :
    bin hmin (g (phStart hmin g ℓ (R - 1))).st i < bin hmin (g (phStart hmin g ℓ (R - 1))).st ℓ := by
  have hd := rdN hs hrun h0 hR
  have hlow := mem_low.1 (hd.patt.2.1 hi)
  have hr := hd.rt
  rw [hd.bins _ hd.sr (by omega) i, hd.bins _ hd.sr (by omega) ℓ] at hlow
  exact hlow

open Classical in
/-- **The completed resets of `ℓ`** as abstract group data. -/
noncomputable def resetsN (ℓ : Fin n) : Resets (coreN hs hrun hH0 hn) ℓ where
  Rs := RsN hmin g T ℓ
  st := fun R => phStart hmin g ℓ (R - 1)
  K := fun R => resetPat hmin g ℓ (R - 1)
  Lst := (RsN hmin g T ℓ).filter fun R =>
    ¬ ∃ R' ∈ RsN hmin g T ℓ, R < R' ∧ ∀ u, R ≤ u → u < R' → Quiet (coreN hs hrun hH0 hn) ℓ u
  st_lt := fun R hR => by
    have hd := rdN hs hrun h0 hR
    have := (mem_RsN.1 hR).1
    have := hd.sr; have := hd.rt; omega
  le_T := fun R hR => by have := mem_RsN.1 hR; show R ≤ T; omega
  disj := fun R hR R' hR' hlt => by
    have hd' := rdN hs hrun h0 hR'
    have h1 := mem_RsN.1 hR
    have h2 := mem_RsN.1 hR'
    by_contra hc
    exact hd'.noreset (R - 1) (by omega) (by omega) h1.2.2
  K_ne := fun R hR => (rdN hs hrun h0 hR).patt.2.2.1
  K_low := fun R hR i hi => by
    have h := patt_low hs hrun h0 hR hi
    refine ⟨fun e => by rw [e] at h; exact lt_irrefl _ h, h⟩
  phase_quiet := fun R hR u h1 h2 => by
    have hd := rdN hs hrun h0 hR
    exact quiet_of_calmFold hs hrun hH0 hn (hd.calm u h1 (by have := (mem_RsN.1 hR).1; omega))
  call_quiet := fun t ht hL => by
    rw [mem_filter, not_and, not_not] at hL
    exact hL ht
  clean := fun R hR a b hab ha hb hp => by
    have hRd := mem_RsN.1 hR
    have hd := rdN hs hrun h0 hR
    have hcf := hd.calm (R - 1) (by have := hd.sr; have := hd.rt; omega) le_rfl
    obtain ⟨⟨k, σ, hf⟩, hc⟩ := hcf
    have hR1 : R - 1 + 1 = R := by omega
    have ha' : bin hmin (g (R - 1)).st a < bin hmin (g (R - 1)).st ℓ := by
      have := hc a; have := hc ℓ; rw [hR1] at *; show _ < _; simp only [coreN_bin] at ha; omega
    have hb' : bin hmin (g (R - 1)).st b < bin hmin (g (R - 1)).st ℓ := by
      have := hc b; have := hc ℓ; rw [hR1] at *; simp only [coreN_bin] at hb; omega
    have hob := clean_obtuse hs _ hf.1.2.1 ha' hb' hab
    have ea : (g R).st.1 a = (g (R - 1)).st.1 a := by
      rw [← hR1]; exact fold_other hs hf (fun e => by rw [e] at ha'; exact lt_irrefl _ ha')
    have eb : (g R).st.1 b = (g (R - 1)).st.1 b := by
      rw [← hR1]; exact fold_other hs hf (fun e => by rw [e] at hb'; exact lt_irrefl _ hb')
    change 0 < bil (cartan B) ((g R).st.1 a) ((g R).st.1 b) at hp
    rw [ea, eb] at hp
    unfold pr at hob
    omega

lemma resetsN_Rs (ℓ : Fin n) : (resetsN hs hrun h0 hH0 hn ℓ).Rs = RsN hmin g T ℓ := rfl

open Classical in
/-- The non-calm steps of the run. -/
noncomputable def NCN (hmin : ℝ) (g : ℕ → CfgN B φ) (T : ℕ) : Finset ℕ := (range T).filter fun t => ¬ CalmN hmin g t

/-- **Two last resets of fold calls are separated by a non-calm step.** -/
theorem Lst_sep (ℓ : Fin n) {R R' : ℕ} (hR : R ∈ (resetsN hs hrun h0 hH0 hn ℓ).Lst)
    (hR' : R' ∈ (resetsN hs hrun h0 hH0 hn ℓ).Lst) (hlt : R < R') :
    ∃ c ∈ NCN hmin g T, R ≤ c ∧ c < R' := by
  classical
  set D := resetsN hs hrun h0 hH0 hn ℓ
  have hRL := mem_filter.1 hR
  have hRs : R ∈ RsN hmin g T ℓ := hRL.1
  have hR's : R' ∈ RsN hmin g T ℓ := (mem_filter.1 hR').1
  have hR1 := mem_RsN.1 hRs
  have hR1' := mem_RsN.1 hR's
  by_contra hno
  push Not at hno
  have hcalm : ∀ u, R ≤ u → u < R' → CalmN hmin g u := by
    intro u h1 h2
    by_contra hc
    exact absurd (hno u (mem_filter.2 ⟨mem_range.2 (by omega), hc⟩) h1) (by omega)
  -- some step of `[R, R')` is not quiet
  obtain ⟨u, hu1, hu2, hnq⟩ : ∃ u, R ≤ u ∧ u < R' ∧ ¬ Quiet (coreN hs hrun hH0 hn) ℓ u := by
    by_contra hall; push Not at hall
    exact hRL.2 ⟨R', hR's, hlt, hall⟩
  have hd := rdN hs hrun h0 hRs
  have hd' := rdN hs hrun h0 hR's
  -- it changes a position `k ≠ ℓ`
  obtain ⟨k, hkℓ, hk⟩ : ∃ k, k ≠ ℓ ∧ (g (u + 1)).st.1 k ≠ (g u).st.1 k := by
    by_contra hall; push Not at hall
    exact hnq ⟨fun k hk => hall k hk, hcalm u hu1 hu2 ℓ⟩
  -- so it is a firing of the fold root `k`
  have hstep := hrun u (by omega)
  have hfrk : FoldRoot hmin (g u).st k := by
    rcases step_shapeN hs hstep with he | ⟨y, σ, hfr, -, hf⟩ | ⟨i, j, hmv⟩
    · exact absurd (by rw [he]) hk
    · have hyk : y = k := by
        by_contra hne
        exact hk ((congrFun hf.2.2.2 k).trans (fireV_of_ne _ (Ne.symm hne)))
      exact hyk ▸ hfr
    · exact absurd (hcalm u hu1 hu2) (move_not_calmN hs hmv)
  -- `u` lies before the phase of `R'`
  have hus : u < phStart hmin g ℓ (R' - 1) := by
    by_contra hc; push Not at hc
    obtain ⟨⟨k', σ', hf'⟩, -⟩ := hd'.calm u hc (by omega)
    exact hk (fold_other hs hf' hkℓ)
  have hfr1 : FoldRoot hmin (g (R - 1)).st ℓ := by
    obtain ⟨⟨k', σ', hf'⟩, -⟩ := hd.calm (R - 1) (by have := hd.sr; have := hd.rt; omega) le_rfl
    exact hf'.1
  have hfr3 : FoldRoot hmin (g (phStart hmin g ℓ (R' - 1))).st ℓ := by
    obtain ⟨⟨k', σ', hf'⟩, -⟩ := hd'.start.1
    exact hf'.1
  refine never_returnN hs hrun (t₁ := R - 1) (t₂ := u) (t₃ := phStart hmin g ℓ (R' - 1)) (by omega) hus
    (by have := hd'.sr; have := hd'.rt; omega) (fun v h1 h2 => ?_) hfr1 hfrk hfr3 hkℓ
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · rw [← h]; exact (hd.calm (R - 1) (by have := hd.sr; have := hd.rt; omega) le_rfl).2
  · exact hcalm v (by omega) (by have := hd'.sr; have := hd'.rt; omega)

/-- **At most `#non-calm + 1` fold calls of `ℓ` end with a completed reset.** -/
theorem Lst_card_le (ℓ : Fin n) : (resetsN hs hrun h0 hH0 hn ℓ).Lst.card ≤ (NCN hmin g T).card + 1 := by
  rcases Finset.eq_empty_or_nonempty (resetsN hs hrun h0 hH0 hn ℓ).Lst with he | hne
  · rw [he]; simp
  · exact (sep_card _ _ (fun a ha a' ha' h => Lst_sep hs hrun h0 hH0 hn ℓ ha ha' h) hne).trans
      (by have := card_filter_le (NCN hmin g T) (· < (resetsN hs hrun h0 hH0 hn ℓ).Lst.max' hne); omega)

end Resets

section Ex

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T)

open Classical in
/-- **The exceptional steps of `ℓ`**: steps changing `ℓ` that are not fold steps of `ℓ`. -/
noncomputable def ExN (hmin : ℝ) (g : ℕ → CfgN B φ) (T : ℕ) (ℓ : Fin n) : Finset ℕ :=
  (range T).filter fun x => (g (x + 1)).st.1 ℓ ≠ (g x).st.1 ℓ ∧ ¬ ∃ k σ, FoldStep hmin (g x) (g (x + 1)) ℓ k σ

include hs hrun in
/-- An exceptional step is a Euclidean step on `ℓ` and a partner. -/
lemma ExN_move {ℓ : Fin n} {x : ℕ} (hx : x ∈ ExN hmin g T ℓ) :
    ∃ i j, MoveStep (g x).base (g (x + 1)).base i j ∧ (ℓ = i ∨ ℓ = j) := by
  classical
  obtain ⟨hxT, hch, hnf⟩ := by simpa only [ExN, mem_filter, mem_range] using hx
  rcases hrun x hxT with ⟨hfr, hb, hth, hst, -⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -⟩ | ⟨hf⟩
  · refine ⟨_, _, Lin28.blocked_move (c := (g x).base) (c' := (g (x + 1)).base) hs hb hth hst, ?_⟩
    by_contra hc; push Not at hc
    exact hch ((congrFun hst ℓ).trans (moveV_of_ne _ hc.1 hc.2))
  · refine ⟨_, _, ⟨⟨hij, hp, hlt⟩, hth, hst⟩, ?_⟩
    by_contra hc; push Not at hc
    exact hch ((congrFun hst ℓ).trans (moveV_of_ne _ hc.1 hc.2))
  · rename_i y σ k
    by_cases hy : y = ℓ
    · exact absurd ⟨k, σ, hy ▸ hf⟩ hnf
    · exact absurd (fold_other hs hf (Ne.symm hy)) hch

include hs hrun in
lemma ExN_sub_NC (ℓ : Fin n) : ExN hmin g T ℓ ⊆ NCN hmin g T := by
  classical
  intro x hx
  obtain ⟨i, j, hmv, -⟩ := ExN_move hs hrun hx
  have hxT : x < T := mem_range.1 (mem_filter.1 hx).1
  exact mem_filter.2 ⟨mem_range.2 hxT, move_not_calmN hs hmv⟩

include hs hrun in
/-- **Each Euclidean step is exceptional for at most two positions**: `Σ_ℓ |Ex_ℓ| ≤ 2·#non-calm`. -/
theorem sum_ExN_le : ∑ ℓ, (ExN hmin g T ℓ).card ≤ 2 * (NCN hmin g T).card := by
  classical
  have h : ∀ ℓ, (ExN hmin g T ℓ).card = ∑ x ∈ NCN hmin g T, if x ∈ ExN hmin g T ℓ then 1 else 0 := by
    intro ℓ
    rw [← card_filter]
    congr 1; ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨ExN_sub_NC hs hrun ℓ hx, hx⟩, fun hx => hx.2⟩
  simp only [h]
  rw [sum_comm]
  calc ∑ x ∈ NCN hmin g T, ∑ ℓ, (if x ∈ ExN hmin g T ℓ then 1 else 0)
      ≤ ∑ _x ∈ NCN hmin g T, 2 := by
        refine sum_le_sum fun x _ => ?_
        rw [← card_filter]
        by_cases hex : ∃ ℓ, x ∈ ExN hmin g T ℓ
        · obtain ⟨ℓ, hℓ⟩ := hex
          obtain ⟨i, j, hmv, -⟩ := ExN_move hs hrun hℓ
          have hsub : (univ.filter fun ℓ => x ∈ ExN hmin g T ℓ) ⊆ {i, j} := by
            intro ℓ' hℓ'
            obtain ⟨i', j', hmv', hor⟩ := ExN_move hs hrun (mem_filter.1 hℓ').2
            have hch := (mem_filter.1 (mem_filter.1 hℓ').2).2.1
            have hst := hmv.2.2
            by_contra hc
            simp only [mem_insert, mem_singleton, not_or] at hc
            exact hch ((congrFun hst ℓ').trans (moveV_of_ne _ hc.1 hc.2))
          exact (card_le_card hsub).trans (card_le_two)
        · push Not at hex
          rw [filter_false_of_mem fun ℓ _ => hex ℓ]; simp
    _ = 2 * (NCN hmin g T).card := by rw [sum_const, smul_eq_mul, mul_comm]

end Ex

end QuiverMutation.LinN
