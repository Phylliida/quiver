import QuiverMutation.LinN.ProjectN
import QuiverMutation.LinN.Count

/-!
# Theorem N, assembly step C: epochs and phases

`docs/lean-ug/LINN-BLUEPRINT.md`, "Assembly", step C, for a run of the batched strategy from a configuration
without control (`(g 0).cur = none`, e.g. `initN Γ₀`):

* `noncalm_leN` (StrategyN): at most `n·X` non-calm steps, so `E = #non-calm + 1 ≤ nX + 1` epochs;
* `counted_le`: `N_counted ≤ 6n²·N_phase + #non-calm`: Euclidean steps are not calm, and every calm counted step lies
  in the window of its phase (`phase_back`), which has at most `6n²` counted steps (`phase_costN`);
* `phases_le`: `N_phase ≤ N_reset + n·E`: a phase starts after a completed reset of its root, or at a fold call,
  and two fold calls of one root are separated by a bin change (`call_sepN`);
* `counted_total`: with the reset bound `N_reset ≤ 4·10⁶ n³ (X+1)` (steps E–F), `N_counted ≤ 3·10⁷ n⁵ (X+1)`
  (`LinN.macro_total_n5`).
-/

namespace QuiverMutation.LinN

open Matrix Kac Accel Finset
open Lin28 (pr lg bin Bad WBad Clean FoldRoot Blocked low PSDsel fireV moveV Setting FireStep MoveStep binsum)

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

section Epochs

/-- After a step into fresh-like control, the reset flag was set: the step completed a reset. -/
lemma BStep.rst_of_fresh {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {k : Kind}
    {σ : Fin n} (hd : Good A d) (h : BStep A hα d k σ d') (hI : d'.I = ∅) (hB : d'.B = ∅) : d.rst = true := by
  cases h with
  | round hB0 haff hI' hT hp hh hB' =>
    exfalso; rw [hB'] at hB
    exact hT (Or.inl fun τ => by
      by_contra h'; push Not at h'
      have : τ ∈ posSet d.p := mem_posSet.2 h'
      rw [hB] at this; simp at this)
  | batch hσ hT hp hh hB' haff' hdone hcont =>
    by_contra hr
    have hr' : d.rst = false := by simpa using hr
    have hσI : σ ∈ d.I := hd.bsub hr' hσ
    rw [(hcont fun hq => hr hq.2).1] at hI
    rw [hI] at hσI; simp at hσI
  | fold hB0 haff hT hσ hpos hpd hp hh hI' => rw [hI'] at hI; rw [hI] at hσ; simp at hσ
  | affStart hB0 haff hT hσ hpos hnpd hp hh hI' => rw [hI'] at hI; rw [hI] at hσ; simp at hσ
  | affCont haff hT hσ hpos hp hh hI' =>
    obtain ⟨-, τ, hτ, hC, -⟩ := hd.aff _ haff
    rw [hC] at hσ
    have := compOf_sub _ _ hσ
    rw [hI'] at hI; rw [hI] at this; simp at this

variable (hmin) in
open Classical in
/-- The end of the phase window of `ℓ` starting at `s`: the first later time that is past the run, not a calm fold
step of `ℓ`, or a new phase start. -/
noncomputable def phEnd (g : ℕ → CfgN B φ) (T : ℕ) (ℓ : Fin n) (s : ℕ) : ℕ :=
  Nat.find (⟨s + 1 + T, by omega, Or.inl (by omega)⟩ :
    ∃ u, s < u ∧ (T ≤ u ∨ ¬ CalmFold hmin g ℓ u ∨ PhaseStart hmin g ℓ u))

lemma phEnd_spec {g : ℕ → CfgN B φ} {T : ℕ} {ℓ : Fin n} {s : ℕ} :
    s < phEnd hmin g T ℓ s ∧ ∀ u, s < u → u < phEnd hmin g T ℓ s →
      u < T ∧ CalmFold hmin g ℓ u ∧ ¬ PhaseStart hmin g ℓ u := by
  classical
  have hex : ∃ u, s < u ∧ (T ≤ u ∨ ¬ CalmFold hmin g ℓ u ∨ PhaseStart hmin g ℓ u) :=
    ⟨s + 1 + T, by omega, Or.inl (by omega)⟩
  refine ⟨(Nat.find_spec hex).1, fun u h1 h2 => ?_⟩
  have := Nat.find_min hex h2
  push Not at this
  exact this h1

variable (hs : Setting B φ w0 hmin)
include hs

/-- The phase window starting at a phase start `s < T`. -/
lemma phEnd_window {g : ℕ → CfgN B φ} {T : ℕ} {ℓ : Fin n} {s : ℕ} (hps : PhaseStart hmin g ℓ s) :
    (∀ u, s ≤ u → u < phEnd hmin g T ℓ s → CalmFold hmin g ℓ u) ∧
      ∀ u, s ≤ u → u + 1 < phEnd hmin g T ℓ s → ¬ ResetDone hmin g ℓ u := by
  obtain ⟨hlt, hmid⟩ := phEnd_spec (hmin := hmin) (g := g) (T := T) (ℓ := ℓ) (s := s)
  have hw : ∀ u, s ≤ u → u < phEnd hmin g T ℓ s → CalmFold hmin g ℓ u := by
    intro u h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact hps.1
    · exact (hmid u h1' h2).2.1
  refine ⟨hw, fun u h1 h2 hR => ?_⟩
  have hfr := fresh_after_reset hs hR
  exact (hmid (u + 1) (by omega) h2).2.2 ⟨(hmid (u + 1) (by omega) h2).2.1, hfr⟩

open Classical in
/-- **Counted steps**: `N_counted ≤ 6n²·N_phase + #non-calm`. -/
theorem counted_le {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none) :
    ((range T).filter fun t => CountedN hmin (g t) (g (t + 1))).card ≤
      6 * n ^ 2 * ((range T).filter fun t => ∃ ℓ, PhaseStart hmin g ℓ t).card +
        ((range T).filter fun t => ¬ CalmN hmin g t).card := by
  set Cs := (range T).filter fun t => CountedN hmin (g t) (g (t + 1))
  set PS := (range T).filter fun t => ∃ ℓ, PhaseStart hmin g ℓ t
  set NC := (range T).filter fun t => ¬ CalmN hmin g t
  let E : ℕ → ℕ := fun s => if h : ∃ ℓ, PhaseStart hmin g ℓ s then phEnd hmin g T h.choose s else s
  let F : ℕ → Finset ℕ := fun s => (Ico s (E s)).filter fun t => CountedN hmin (g t) (g (t + 1))
  have hsub : Cs ⊆ NC ∪ PS.biUnion F := by
    intro t ht
    obtain ⟨htT, hc⟩ := mem_filter.1 ht
    by_cases hcalm : CalmN hmin g t
    · refine mem_union_right _ (mem_biUnion.2 ?_)
      -- the counted step is a calm fold step of its root
      obtain ⟨ℓ, hcf⟩ : ∃ ℓ, CalmFold hmin g ℓ t := by
        rcases hc with ⟨-, hb, hth, hst, -⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -⟩ | ⟨hf, -⟩
        · exact absurd hcalm (move_not_calmN hs
            (Lin28.blocked_move (c := (g t).base) (c' := (g (t + 1)).base) hs hb hth hst))
        · exact absurd hcalm (move_not_calmN hs (g := g) (t := t) ⟨⟨hij, hp, hlt⟩, hth, hst⟩)
        · exact ⟨_, ⟨_, _, hf⟩, hcalm⟩
      obtain ⟨s, hst, hps, hall, hno⟩ := phase_back hs hrun h0 t (mem_range.1 htT).le hcf
      have hex : ∃ ℓ, PhaseStart hmin g ℓ s := ⟨ℓ, hps⟩
      have hℓ : hex.choose = ℓ :=
        foldRoot_unique hex.choose_spec.1.1.choose_spec.choose_spec.1 hps.1.1.choose_spec.choose_spec.1
      refine ⟨s, mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 htT; omega), hex⟩, ?_⟩
      have hEs : E s = phEnd hmin g T ℓ s := by simp only [E, dif_pos hex, hℓ]
      refine mem_filter.2 ⟨mem_Ico.2 ⟨hst, ?_⟩, hc⟩
      rw [hEs]
      by_contra hle; push Not at hle
      obtain ⟨hlt, -⟩ := phEnd_spec (hmin := hmin) (g := g) (T := T) (ℓ := ℓ) (s := s)
      classical
      have hex' : ∃ u, s < u ∧ (T ≤ u ∨ ¬ CalmFold hmin g ℓ u ∨ PhaseStart hmin g ℓ u) :=
        ⟨s + 1 + T, by omega, Or.inl (by omega)⟩
      have hspec : s < phEnd hmin g T ℓ s ∧ (T ≤ phEnd hmin g T ℓ s ∨ ¬ CalmFold hmin g ℓ (phEnd hmin g T ℓ s) ∨
          PhaseStart hmin g ℓ (phEnd hmin g T ℓ s)) := by
        unfold phEnd; exact Nat.find_spec hex'
      rcases hspec.2 with h | h | h
      · have := mem_range.1 htT; omega
      · exact h (hall _ (by omega) hle)
      · exact hno _ hspec.1 hle h
    · exact mem_union_left _ (mem_filter.2 ⟨htT, hcalm⟩)
  have hF : ∀ s ∈ PS, (F s).card ≤ 6 * n ^ 2 := by
    intro s hs'
    have hex : ∃ ℓ, PhaseStart hmin g ℓ s := (mem_filter.1 hs').2
    have hEs : E s = phEnd hmin g T hex.choose s := by simp only [E, dif_pos hex]
    have hps := hex.choose_spec
    obtain ⟨hw, hph⟩ := phEnd_window hs (T := T) hps
    show ((Ico s (E s)).filter fun t => CountedN hmin (g t) (g (t + 1))).card ≤ _
    rw [hEs]
    exact phase_costN hs hw hps.2.1 hph
  calc Cs.card ≤ (NC ∪ PS.biUnion F).card := card_le_card hsub
    _ ≤ NC.card + (PS.biUnion F).card := card_union_le _ _
    _ ≤ NC.card + ∑ s ∈ PS, (F s).card := by have := card_biUnion_le (s := PS) (t := F); omega
    _ ≤ NC.card + ∑ _s ∈ PS, 6 * n ^ 2 := by have := sum_le_sum hF; omega
    _ = 6 * n ^ 2 * PS.card + NC.card := by rw [sum_const, smul_eq_mul]; ring

open Classical in
/-- **Phases**: `N_phase ≤ N_reset + n·E`, `E = #non-calm + 1`. -/
theorem phases_le {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none) :
    ((range T).filter fun t => ∃ ℓ, PhaseStart hmin g ℓ t).card ≤
      ((range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t).card +
        n * (((range T).filter fun t => ¬ CalmN hmin g t).card + 1) := by
  set PS := (range T).filter fun t => ∃ ℓ, PhaseStart hmin g ℓ t
  set Rs := (range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t
  set NC := (range T).filter fun t => ¬ CalmN hmin g t
  set CS := (range T).filter fun t => ∃ ℓ, CallStart hmin g ℓ t
  have hsub : PS ⊆ Rs.image (· + 1) ∪ CS := by
    intro s hs'
    obtain ⟨hsT, ℓ, hps⟩ := mem_filter.1 hs'
    by_cases hcur : (g s).cur = some ℓ
    · have hs0 : s ≠ 0 := fun h => by rw [h, h0] at hcur; simp at hcur
      have hss : s - 1 + 1 = s := by omega
      have hstep := hrun (s - 1) (by have := mem_range.1 hsT; omega)
      have hcf := calmFold_of_cur hs hstep (by rw [hss]; exact hcur)
      obtain ⟨⟨k, σ, hf⟩, hc⟩ := hcf
      have hc' : bin hmin (g (s - 1 + 1)).st ℓ = bin hmin (g (s - 1)).st ℓ := hc ℓ
      obtain ⟨-, -, -, hbs⟩ := fold_view hs hf hc'
      have hv := (bcfg_of_fold hs hf hc').2.1
      obtain ⟨-, hI, hB, -⟩ := hps
      rw [← hss, hv] at hI hB
      have hr := hbs.rst_of_fresh (bcfg_goodN (hmin := hmin) (g (s - 1)) ℓ).good hI hB
      refine mem_union_left _ (mem_image.2 ⟨s - 1, ?_, hss⟩)
      exact mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hsT; omega), ℓ, ⟨⟨k, σ, hf⟩, hc⟩, hr, hB⟩
    · exact mem_union_right _ (mem_filter.2 ⟨hsT, ℓ, hps.1, hcur⟩)
  have hCS : CS.card ≤ n * (NC.card + 1) := by
    have hsub' : CS ⊆ univ.biUnion fun ℓ => (range T).filter fun t => CallStart hmin g ℓ t := by
      intro t ht
      obtain ⟨htT, ℓ, hℓ⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨ℓ, mem_univ _, mem_filter.2 ⟨htT, hℓ⟩⟩
    have hy : ∀ ℓ, ((range T).filter fun t => CallStart hmin g ℓ t).card ≤ NC.card + 1 := by
      intro ℓ
      set A := (range T).filter fun t => CallStart hmin g ℓ t
      by_cases hA : A.Nonempty
      · have h := Lin28.sep_card A NC (fun t ht t' ht' hlt => by
          obtain ⟨u, h1, h2, h3⟩ := call_sepN hs hrun hlt (mem_range.1 (mem_filter.1 ht').1)
            (mem_filter.1 ht).2 (mem_filter.1 ht').2
          exact ⟨u, mem_filter.2 ⟨mem_range.2 (lt_trans h2 (mem_range.1 (mem_filter.1 ht').1)), h3⟩, h1, h2⟩) hA
        have := card_le_card (filter_subset (· < A.max' hA) NC)
        omega
      · rw [not_nonempty_iff_eq_empty.1 hA]; simp
    have h1 := card_le_card hsub'
    have h2 := card_biUnion_le (s := univ) (t := fun ℓ => (range T).filter fun t => CallStart hmin g ℓ t)
    have h3 : ∑ ℓ ∈ (univ : Finset (Fin n)), ((range T).filter fun t => CallStart hmin g ℓ t).card ≤
        ∑ _ℓ ∈ (univ : Finset (Fin n)), (NC.card + 1) := sum_le_sum fun ℓ _ => hy ℓ
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
    omega
  calc PS.card ≤ (Rs.image (· + 1) ∪ CS).card := card_le_card hsub
    _ ≤ (Rs.image (· + 1)).card + CS.card := card_union_le _ _
    _ ≤ Rs.card + CS.card := by have := card_image_le (s := Rs) (f := (· + 1)); omega
    _ ≤ Rs.card + n * (NC.card + 1) := by omega

open Classical in
/-- **The count of counted steps, given the reset bound** (n⁵ part §8): if the completed resets of a run from a
configuration without control number at most `4·10⁶ n³ (X+1)`, its counted steps number at most
`3·10⁷ n⁵ (X+1)`, `X = log₂(H₀/h_min)`. -/
theorem counted_total {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none) (hn : 1 ≤ n)
    {H0 : ℝ} (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0)
    (hreset : ((((range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t).card : ℕ) : ℝ) ≤
      4000000 * (n : ℝ) ^ 3 * (Real.logb 2 (H0 / hmin) + 1)) :
    ((((range T).filter fun t => CountedN hmin (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
      3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (H0 / hmin) + 1) := by
  set X := Real.logb 2 (H0 / hmin)
  have hmH : hmin ≤ H0 := (Lin28.hmin_le hs (g 0).st ⟨0, hn⟩).trans (hH0 _)
  have hX : 0 ≤ X := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hs.hm]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set NC := (range T).filter fun t => ¬ CalmN hmin g t
  have hNC : (NC.card : ℝ) ≤ n * X := noncalm_leN hs hrun hH0
  have hC := counted_le hs hrun h0
  have hP := phases_le hs hrun h0
  have hC' : ((((range T).filter fun t => CountedN hmin (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
      6 * (n : ℝ) ^ 2 * (((range T).filter fun t => ∃ ℓ, PhaseStart hmin g ℓ t).card : ℝ) + (NC.card + 1) := by
    have : ((((range T).filter fun t => CountedN hmin (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
        6 * (n : ℝ) ^ 2 * (((range T).filter fun t => ∃ ℓ, PhaseStart hmin g ℓ t).card : ℝ) + NC.card := by
      exact_mod_cast hC
    linarith
  have hP' : ((((range T).filter fun t => ∃ ℓ, PhaseStart hmin g ℓ t).card : ℕ) : ℝ) ≤
      (((range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t).card : ℝ) + n * (NC.card + 1) := by
    exact_mod_cast hP
  have hE : (NC.card : ℝ) + 1 ≤ n * (X + 1) := by nlinarith
  have := macro_total_n5 hn' hX hE (by positivity) hreset hP' hC'
  linarith

end Epochs

end QuiverMutation.LinN
