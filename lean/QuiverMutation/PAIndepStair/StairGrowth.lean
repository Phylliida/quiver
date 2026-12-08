import QuiverMutation.PAIndepStair.Markers

/-!
# Staircase battles dominate every `F_α`

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. Combining the comparison principle
(`Battle.lean`), Kapila's Hardy bound for plays (`play_hardy`, hexagonmath.org 2611.00281v1, Theorem 6.19)
and the limit markers (`Markers.lean`):

* `run_play`: a play from `(δ, t)` ending at `T` keeps the battle positive for `T - t` steps;
* **`stair_battle_long`**: for every `α < ε₀`, for all large `r`, the battle from the staircase `stair r`
  has more than `F_α(2r)` positive states (Mira-Cult/math `machines/M26/PROOF.md` §3, "eventual domination").
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF PAIndep.E0

/-- One step of the comparison principle. -/
theorem battle_step {W V V' : Word} (hW : Canon W) (hV : EndsPos V) (hle : ¬ 0 :: W < V)
    (hV' : ∃ δ, NF δ ∧ sz δ = V') (hlt : V' < V) (hc : cost V' ≤ cost W + 2) :
    allZero W = false ∧ ¬ 0 :: nextW W < V' ∧ cost (nextW W) = cost W + 1 ∧ Canon (nextW W) := by
  have hz : allZero W = false := by
    cases hZ : allZero W
    · rfl
    · exfalso; apply hle
      have : 0 :: W = List.replicate (W.length + 1) 0 := by
        rw [List.replicate_succ]
        congr 1
        exact List.eq_replicate_iff.2 ⟨rfl, (allZero_iff W).1 hZ⟩
      rw [this]
      exact replicate_zero_lt _ _ hV.exists_pos
  obtain ⟨hcan, hc1, -, Y, z, hYz, -, hgr⟩ := canon_next_pos hW hz
  have hle' : ¬ Y < V := not_lt_of_endsPos hV (by rw [← hYz]; exact hle)
  obtain ⟨δ, hδ, hδq⟩ := hV'
  refine ⟨hz, ?_, hc1, hcan⟩
  rw [← hδq]
  exact hgr δ hδ (by rw [hδq]; exact lt_of_lt_of_not_lt hlt hle') (by rw [hδq]; exact hc)

/-- `R + 1` marker steps. -/
theorem run_markers {W V : Word} {δ' : CNF} (hδ' : NF δ') (hδ'0 : δ' ≠ zero) (R : ℕ) (hW : Canon W)
    (hV : EndsPos V) (hle : ¬ 0 :: W < V) (hlt : marker δ' R < V)
    (hcost : 5 * nz δ' + 3 * R ≤ cost W + 2) : ∀ s, s ≤ R + 1 → 1 ≤ s →
    ¬ 0 :: nextW^[s] W < marker δ' (R + 1 - s) ∧ cost (nextW^[s] W) = cost W + s ∧
      Canon (nextW^[s] W) ∧ ∀ i < s, allZero (nextW^[i] W) = false := by
  intro s
  induction s with
  | zero => intro _ h; omega
  | succ s ih =>
    intro hs _
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · obtain ⟨hz, h1, h2, h3⟩ := battle_step hW hV hle (marker_canon hδ' R) (by simpa using hlt)
        (le_trans (marker_cost hδ' R) hcost)
      refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact hz
    · obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hs0
      obtain ⟨hz, h1', h2', h3'⟩ := battle_step h3 (marker_endsPos hδ'0 _) h1
        (marker_canon hδ' (R + 1 - (s + 1)))
        (by rw [show R + 1 - s = (R + 1 - (s + 1)) + 1 by omega]; exact marker_lt_succ _ _)
        (by rw [h2]; have := marker_cost hδ' (R + 1 - (s + 1)); omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact h1'
      · rw [Function.iterate_succ_apply', h2', h2]; ring
      · rw [Function.iterate_succ_apply']; exact h3'
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact h4 i hi
        · exact hz

theorem marker_zero (δ : CNF) : marker δ 0 = sz (omul2 δ) := by simp [marker]

theorem pos_of_not_lt {W V : Word} (hV : EndsPos V) (hle : ¬ 0 :: W < V) : allZero W = false := by
  cases hZ : allZero W
  · rfl
  · exfalso; apply hle
    have : 0 :: W = List.replicate (W.length + 1) 0 := by
      rw [List.replicate_succ]
      congr 1
      exact List.eq_replicate_iff.2 ⟨rfl, (allZero_iff W).1 hZ⟩
    rw [this]
    exact replicate_zero_lt _ _ hV.exists_pos

theorem ar_run {t n c : ℕ} (hn : n ≤ t + 1) (hc : 3 * t ^ 2 + 3 * t + 100 ≤ c) :
    5 * n + 3 * (6 * t + 6) ≤ c + 2 := by
  rcases Nat.lt_or_ge t 7 with h | h
  · interval_cases t <;> omega
  · nlinarith

/-- **A play keeps the battle alive.** -/
theorem run_play {δ : CNF} {t T : ℕ} (p : Play δ t T) : ∀ W, Canon W → NF δ → δ ≠ zero →
    ¬ 0 :: W < marker δ 0 → 3 * t ^ 2 + 3 * t + 100 ≤ cost W →
    ∀ i, i + t < T → allZero (nextW^[i] W) = false := by
  induction p with
  | done t => intro _ _ _ h; exact absurd rfl h
  | @step α β t T hβ hα hlt p ih =>
    intro W hW hαN hα0 hle hc i hi
    by_cases hβ0 : β = zero
    · subst hβ0
      cases p with
      | done =>
        obtain rfl : i = 0 := by omega
        exact pos_of_not_lt (marker_endsPos hα0 0) hle
      | step _ _ h _ => exact absurd h (CNF.not_lt_zero _)
    · have hnβ : nz β ≤ t + 1 := by
        cases p with
        | done => exact absurd rfl hβ0
        | step _ h _ _ => exact h
      have hmlt : marker β (6 * t + 6) < marker α 0 := by
        rw [marker_zero]; exact marker_lt hβ hαN hlt _
      obtain ⟨h1, h2, h3, h4⟩ := run_markers hβ hβ0 (6 * t + 6) hW (marker_endsPos hα0 0) hle hmlt
        (ar_run hnβ hc) (6 * t + 6 + 1) le_rfl (by omega)
      by_cases hiR : i < 6 * t + 6 + 1
      · exact h4 i hiR
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + (6 * t + 6 + 1) := ⟨i - (6 * t + 6 + 1), by omega⟩
        rw [Function.iterate_add_apply]
        exact ih _ h3 hβ hβ0 (by simpa using h1) (by rw [h2]; nlinarith) i' (by omega)

/-! ### Fast-growing estimates -/

theorem F_succ_ge_comp (γ : E0) {y : ℕ} (hy : 1 ≤ y) : F γ (F γ y) ≤ F (E0.succ γ) y := by
  rw [F_succ, show y + 1 = (y - 1) + 2 by omega, Function.iterate_add_apply]
  exact iter_ge (lt_F γ) _ _

theorem F_le_F_succ (γ : E0) (z : ℕ) : F γ z ≤ F (E0.succ γ) z := by
  rw [F_succ]; exact le_iter_succ (lt_F γ) z z

theorem iterate_le_of_le {f g : ℕ → ℕ} (hfg : ∀ x, 1 ≤ x → g x ≤ f x) (hf : Monotone f)
    (hg : ∀ x, x ≤ g x) : ∀ n x, 1 ≤ x → g^[n] x ≤ f^[n] x
  | 0, _, _ => le_rfl
  | n + 1, x, hx => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := iterate_le_of_le hfg hf hg n x hx
      have h2 : x ≤ g^[n] x := by
        clear h1
        induction n with
        | zero => exact le_rfl
        | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hg _)
      exact (hfg _ (hx.trans h2)).trans (hf h1)

theorem F_two_step (γ : E0) {y : ℕ} (hy : 1 ≤ y) : 2 ^ (y + 1) * (y + 1) ≤ F (E0.succ (E0.succ γ)) y + 1 := by
  have hpos : (0 : E0) < E0.succ γ := succ_pos γ
  have h := iterate_le_of_le (f := F (E0.succ γ)) (g := fun x => 2 * x + 1)
    (fun x hx => two_mul_add_one_le_F hpos hx) (fun _ _ h => F_mono (E0.succ γ) h) (fun x => show x ≤ 2 * x + 1 by omega) (y + 1) y hy
  rw [F_succ]
  have := iter_two_mul_add_one (y + 1) y
  omega

theorem F_add_le (α : E0) (x : ℕ) : ∀ d, F α x + d ≤ F α (x + d)
  | 0 => le_rfl
  | d + 1 => by
      have h1 := F_add_le α x d
      have h2 := F_lt_succ α (x + d)
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      omega

/-! ### Staircases -/

theorem cost_spre_succ_le : ∀ (k i : ℕ), cost (spre (fun m => m + 1) i k) ≤ k * (i + k + 1)
  | 0, _ => by simp [spre]
  | k + 1, i => by
      simp only [spre, cost_cons]
      have := cost_spre_succ_le k (i + 1)
      nlinarith

theorem stair_shape {r : ℕ} (hr : 0 < r) :
    ∃ k d, 0 :: stair r = List.range (k + 1) ++ [d] ∧ r ≤ (k + 2) ^ 2 := by
  obtain ⟨k, d, hk, hd⟩ := clip_struct (fun i => i + 1) r 0 hr
  refine ⟨k, d, ?_, ?_⟩
  · rw [stair, hk, ← zero_cons_spre_succ]; simp
  · have hc := cost_clip (fun i => i + 1) r 0
    rw [hk, cost_append] at hc
    have := cost_spre_succ_le k 0
    simp only [cost_cons, cost_nil] at hc
    simp only [Nat.zero_add] at hd this
    nlinarith

theorem lt_of_proper_prefix {P Q : Word} (h : P <+: Q) (hl : P.length < Q.length) : P < Q := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (show R ≠ [] by rintro rfl; simp at hl)
  rw [hx]
  have := List.append_left_lt (l₁ := P) (List.nil_lt_cons x t)
  simpa using this

theorem marker_tau (j₀ : ℕ) : marker (E0.tau (j₀ + 3)).1 0 = List.range (j₀ + 3) := by
  rw [marker_zero, show omul2 (E0.tau (j₀ + 3)).1 = (E0.tau (j₀ + 3)).1 from rfl, sz_tau]

/-! ### Arithmetic for the growth theorem -/

theorem ar_sqrt {r T₀ : ℕ} (hr : 7 * T₀ ^ 2 ≤ r) :
    T₀ ≤ Nat.sqrt (r / 7) ∧ r < 7 * (Nat.sqrt (r / 7) + 1) ^ 2 + 7 ∧ 7 * Nat.sqrt (r / 7) ^ 2 ≤ r := by
  refine ⟨Nat.le_sqrt.2 (by rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith), ?_, ?_⟩
  · have h1 := Nat.lt_succ_sqrt (r / 7)
    have h2 := Nat.div_add_mod r 7
    have h3 := Nat.mod_lt r (show 7 > 0 by norm_num)
    nlinarith
  · have h1 := Nat.sqrt_le' (r / 7)
    have h2 := Nat.div_mul_le_self r 7
    nlinarith

theorem ar_height {j k r t : ℕ} (h7 : 7 * t ^ 2 ≤ r) (ht : (j + 4) ^ 2 ≤ t) (hrk : r ≤ (k + 2) ^ 2) :
    j + 2 ≤ k := by
  by_contra hk
  have h1 : (k + 2) ^ 2 ≤ (j + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : j + 4 ≤ t := le_trans (by nlinarith) ht
  nlinarith

theorem ar_exp {r t c y : ℕ} (hr : r < 7 * (t + 1) ^ 2 + 7) (ht : t < 8 * c * (y + 1))
    (hy : 10 * (c + 1) ^ 2 + 100 ≤ y) : 2 * r + t + 1 ≤ 2 ^ (y + 1) * (y + 1) - 1 := by
  have hexp := exp_big (y + 1) (by omega)
  set u := y + 1 with hu
  have hu1 : 10 * (c + 1) ^ 2 + 1 ≤ u := by omega
  have h1 : t + 1 ≤ 8 * c * u := by omega
  have h2 : 2 * r + t + 1 ≤ 14 * (8 * c * u) ^ 2 + 8 * c * u + 15 := by nlinarith
  have h3 : 14 * (8 * c * u) ^ 2 + 8 * c * u + 15 ≤ 1000 * (c + 1) ^ 2 * u ^ 2 := by nlinarith
  have h4 : 100 * u ^ 2 ≤ 2 ^ u := le_trans (by nlinarith) hexp
  have h5 : 1000 * (c + 1) ^ 2 * u ^ 2 + 1 ≤ 100 * u ^ 2 * u := by nlinarith
  have h6 : 100 * u ^ 2 * u ≤ 2 ^ u * u := Nat.mul_le_mul_right _ h4
  omega

/-! ### The growth theorem -/

/-- **Staircase battles dominate `F_α`** (Mira-Cult/math `machines/M26/PROOF.md` §3; growth through
Kapila's Theorem 6.19): for every `α < ε₀` there is `R₀` such that for all `r ≥ R₀`, the first
`F_α(2r) + 1` states of the battle from `stair r` are positive. -/
theorem stair_battle_long (α : E0) :
    ∃ R₀, ∀ r, R₀ ≤ r → ∀ i ≤ F α (2 * r), allZero (nextW^[i] (stair r)) = false := by
  obtain ⟨j₀, hj₀⟩ := exists_lt_tau (E0.succ (E0.succ (E0.succ α))).1 (E0.succ (E0.succ (E0.succ α))).2
  have hβτ : E0.succ (E0.succ (E0.succ α)) < E0.tau (j₀ + 2) :=
    _root_.lt_of_lt_of_le hj₀ (tau_mono (by omega))
  have hδ₀0 : (E0.tau (j₀ + 3)).1 ≠ zero := by simp [E0.tau, opow]
  have hc1 : 1 ≤ nz (E0.tau (j₀ + 3)).1 := nz_pos hδ₀0
  generalize hc : nz (E0.tau (j₀ + 3)).1 = c at hc1
  generalize hy₀ : 10 * (c + 1) ^ 2 + 100 + (E0.succ (E0.succ (E0.succ α))).1.norm = y₀
  refine ⟨7 * (8 * c * (y₀ + 1) + 8 * c ^ 2 + 1000 + (j₀ + 4) ^ 2) ^ 2, fun r hr i hi => ?_⟩
  obtain ⟨hT₀t, hrt, h7⟩ := ar_sqrt hr
  generalize ht₀ : Nat.sqrt (r / 7) = t₀ at hT₀t hrt h7
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨k, d, hkd, hrk⟩ := stair_shape hr0
  have hk : j₀ + 2 ≤ k := ar_height h7 (le_trans (Nat.le_add_left _ _) hT₀t) hrk
  have hstart : ¬ 0 :: stair r < marker (E0.tau (j₀ + 3)).1 0 := by
    rw [marker_tau, hkd]
    refine List.lt_asymm (lt_of_proper_prefix ?_ (by simp; omega))
    have : List.range (j₀ + 3) <+: List.range (k + 1) := by
      have := List.take_prefix (j₀ + 3) (List.range (k + 1))
      rwa [List.take_range, Nat.min_eq_left (by omega)] at this
    exact this.trans (List.prefix_append _ [d])
  have htime : 8 * nz (E0.tau (j₀ + 3)).1 ^ 2 + 1000 ≤ t₀ := by rw [hc]; nlinarith
  obtain ⟨T, hXT, p⟩ := play_hardy (E0.tau (j₀ + 3)) hδ₀0 t₀ htime
  refine run_play p (stair r) (canon_stair (by nlinarith)) (E0.tau (j₀ + 3)).2 hδ₀0 hstart
    (by rw [cost_stair]; nlinarith) i ?_
  rw [hc] at hXT
  generalize hy : t₀ / (8 * c) = y at hXT
  have hy1 : y₀ ≤ y := by
    rw [← hy, Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hty : t₀ < 8 * c * (y + 1) := by
    have := Nat.lt_mul_div_succ t₀ (show 0 < 8 * c by omega)
    rw [hy] at this; linarith
  have hH : H (E0.tau (j₀ + 3)) y = F (E0.tau (j₀ + 2)) y := H_opow _ y
  rw [hH] at hXT
  have hFτ : F (E0.succ (E0.succ (E0.succ α))) y ≤ F (E0.tau (j₀ + 2)) y := F_le_of_lt hβτ (by omega)
  have hF3 := F_succ_ge_comp (E0.succ (E0.succ α)) (y := y) (by omega)
  have hF2 := F_two_step α (y := y) (by omega)
  have hQ := ar_exp hrt hty (by omega)
  have hmono : F α (2 * r + t₀ + 1) ≤ F α (F (E0.succ (E0.succ α)) y) := F_mono α (by omega)
  have hFα : F α (F (E0.succ (E0.succ α)) y) ≤ F (E0.succ (E0.succ α)) (F (E0.succ (E0.succ α)) y) :=
    (F_le_F_succ α _).trans (F_le_F_succ (E0.succ α) _)
  have hadd := F_add_le α (2 * r) (t₀ + 1)
  rw [← Nat.add_assoc] at hadd
  calc i + t₀ < F α (2 * r) + (t₀ + 1) := by omega
    _ ≤ F α (2 * r + t₀ + 1) := hadd
    _ ≤ F α (F (E0.succ (E0.succ α)) y) := hmono
    _ ≤ F (E0.succ (E0.succ α)) (F (E0.succ (E0.succ α)) y) := hFα
    _ ≤ F (E0.succ (E0.succ (E0.succ α))) y := hF3
    _ ≤ F (E0.tau (j₀ + 2)) y := hFτ
    _ ≤ T := hXT

end PAIndepStair
