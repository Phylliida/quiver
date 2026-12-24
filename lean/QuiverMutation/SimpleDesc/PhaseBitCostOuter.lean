import QuiverMutation.SimpleDesc.PhaseBitCostPhase
import QuiverMutation.SimpleDesc.PhaseBitCostAgree
import QuiverMutation.SimpleDesc.PhaseCostKBound2

/-!
# PHASE with bit costs: calls, the outer loop, and the headline bounds

On every input with unit diagonal, `|U i j| ≤ s`, `|h₀ j| < 2^Z` (`1 ≤ n`, `1 ≤ Z`), every operand bound recorded by
the bit-costed runs `descendPhKB` / `descendPhKLB` at the standard fuels is at most `Vb s n Z = 2^(8100·bitE)`
(`descendPhKB_mx`, `descendPhKLB_mx`). The outer states are reachable states of PHASE (`ReachPh`), because the
budgeted phase agrees with the phase at phase starts (`phaseK_agreesB`, a copy of PCOST's `phaseK_agrees`; `stepPhG_eq`, `stepPhLG_eq` of PCOST); the call
states are phase starts (`phaseK_eq`, `phase_tok`, `TR.reset`). With PCOST's operation counts this gives the
headlines `descendPhKLB_bitCost_le` (`≤ 2^66·n⁶·Z·(size s + n²Z²)²`) and `descendPhKB_bitCost_le`
(`≤ 2^60·n⁶·Z²·(size s + n²Z²)²`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

lemma opX_mono {a b : ℕ} (h : a ≤ b) : opX a ≤ opX b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)

lemma val_phaseKB (c : Ctx n) (F : Fuel) (W : Vec n) : (c.phaseKB F W).val = c.phaseK F W := by
  rw [← BC.toC_val, Ctx.toC_phaseKB, Ctx.val_phaseKC]

lemma val_callLoopKB (F : Fuel) (c : Ctx n) (k : ℕ) (W : Vec n) :
    (callLoopGB (fun c W => c.phaseKB F W) c k W).val = callLoopG (fun c W => c.phaseK F W) c k W := by
  rw [← BC.toC_val, toC_callLoopGB _ (fun c W => c.phaseKC F W) (fun c W => c.toC_phaseKB F W),
    val_callLoopGC (fun c W => c.val_phaseKC F W)]

lemma val_stepPhKB (F : Fuel) (E : Mat n) (h : Vec n) :
    (stepPhGB (fun c W => c.phaseKB F W) F E h).val = stepPhG (fun c W => c.phaseK F W) F E h := by
  rw [← BC.toC_val, toC_stepPhGB _ (fun c W => c.phaseKC F W) (fun c W => c.toC_phaseKB F W),
    val_stepPhGC (fun c W => c.val_phaseKC F W)]

lemma val_callLoopLKB (F : Fuel) (c : Ctx n) (k N : ℕ) (W : Vec n) :
    (callLoopLGB (fun c W => c.phaseKB F W) c k N W).val = callLoopLG (fun c W => c.phaseK F W) c k N W := by
  rw [← BC.toC_val, toC_callLoopLGB _ (fun c W => c.phaseKC F W) (fun c W => c.toC_phaseKB F W),
    val_callLoopLGC (fun c W => c.val_phaseKC F W)]

lemma val_stepPhLKB (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) :
    (stepPhLGB (fun c W => c.phaseKB F W) F E h N).val = stepPhLG (fun c W => c.phaseK F W) F E h N := by
  rw [← BC.toC_val, toC_stepPhLGB _ (fun c W => c.phaseKC F W) (fun c W => c.toC_phaseKB F W),
    val_stepPhLGC (fun c W => c.val_phaseKC F W)]

/-- The global phase budget is small: `2^25 n³ Z ≤ lam^2004`. -/
lemma N0_le {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) : ((2 ^ 25 * n ^ 3 * Z : ℕ) : ℤ) ≤ lam s n Z ^ 2004 := by
  have hL := lam_two (s := s) hn hZ
  have hnl := n_le_lam (s := s) (n := n) hZ
  have hZl : (Z : ℤ) ≤ lam s n Z := by
    have h1 : (Z : ℤ) < 2 ^ Z := by exact_mod_cast Nat.lt_two_pow_self
    linarith [twoZ_le_lam (s := s) (n := n) (Z := Z) hn]
  have h25 : (2 : ℤ) ^ 25 ≤ lam s n Z ^ 25 := pow_le_pow_left₀ (by norm_num) hL 25
  have h3 : (n : ℤ) ^ 3 ≤ lam s n Z ^ 3 := pow_le_pow_left₀ (by positivity) hnl 3
  have hl0 : (0 : ℤ) ≤ lam s n Z := by linarith
  push_cast
  calc (2 : ℤ) ^ 25 * (n : ℤ) ^ 3 * Z ≤ lam s n Z ^ 25 * lam s n Z ^ 3 * lam s n Z := by gcongr
    _ = lam s n Z ^ 29 := by ring
    _ ≤ lam s n Z ^ 2004 := pow_le_L4 hn hZ (by norm_num)

section Outer

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z)
include hU hs hZ

/-- A call (phases until the call ends) from a phase start. -/
lemma callLoopKB_ok {τ : ℕ} {c : Ctx n} (hR : ReachPh (phaseFuel n Z) U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) :
    ∀ (k : ℕ) (W : Vec n), TP c W ∅ W →
      (callLoopGB (fun c W => c.phaseKB (phaseFuel n Z) W) c k W).mx ≤ Vb s n Z
  | 0, _, _ => by simp [callLoopGB]
  | k + 1, W, hW => by
    obtain ⟨hcO, hE⟩ := reach_elem hU hs hZ hR hc
    simp only [callLoopGB, BC.mx_bind]
    refine max_le (phaseKB_ok hU hs hZ hR hc hW) ?_
    rw [val_phaseKB, Ctx.phaseK_eqB hcO hE (phaseFuel_ok n Z).fuel hW]
    obtain ⟨A, hA⟩ := phase_tok hcO hE (phaseFuel_ok n Z).fuel hW
    rcases hph : c.phase (phaseFuel n Z) W with W' | ⟨W', ε⟩ | ⟨W', A'⟩ | _ | _
    · simp
    · simp
    · rw [hph] at hA
      exact callLoopKB_ok hR hc k W' (TR.reset hA)
    · simp
    · simp

/-- A call with a phase budget `N ≤ N₀`. -/
lemma callLoopLKB_ok {τ : ℕ} {c : Ctx n} (hR : ReachPh (phaseFuel n Z) U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {N₀ : ℕ} (hN₀ : opX (N₀ + 1) ≤ Vb s n Z) :
    ∀ (k N : ℕ) (W : Vec n), TP c W ∅ W → N ≤ N₀ →
      (callLoopLGB (fun c W => c.phaseKB (phaseFuel n Z) W) c k N W).mx ≤ Vb s n Z
  | 0, _, _, _, _ => by simp [callLoopLGB]
  | _ + 1, 0, _, _, _ => by
    simp only [callLoopLGB, BC.mx_bind, mx_btick, BC.mx_pure]
    exact max_le (le_trans (opX_mono (Nat.zero_le _)) hN₀) (Nat.zero_le _)
  | k + 1, N + 1, W, hW, hN => by
    obtain ⟨hcO, hE⟩ := reach_elem hU hs hZ hR hc
    simp only [callLoopLGB, BC.mx_bind, mx_btick]
    refine max_le (le_trans (opX_mono (by omega)) hN₀) (max_le (phaseKB_ok hU hs hZ hR hc hW) ?_)
    rw [val_phaseKB, Ctx.phaseK_eqB hcO hE (phaseFuel_ok n Z).fuel hW]
    obtain ⟨A, hA⟩ := phase_tok hcO hE (phaseFuel_ok n Z).fuel hW
    rcases hph : c.phase (phaseFuel n Z) W with W' | ⟨W', ε⟩ | ⟨W', A'⟩ | _ | _
    · simp
    · simp
    · rw [hph] at hA
      simp only [BC.mx_bind, BC.mx_pure]
      exact max_le (callLoopLKB_ok hR hc hN₀ k N W' (TR.reset hA) (by omega)) (Nat.zero_le _)
    · simp
    · simp

include hn hZ1

lemma reach_mags {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) :
    (nrmM E : ℤ) ≤ lam s n Z ^ 2004 ∧ (nrmZ h : ℤ) ≤ lam s n Z ^ 2004 := by
  obtain ⟨-, hh, hEb, -⟩ := phaseBits_outer hU hs hZ hR
  refine ⟨nrmM_le_V hn hZ1 (fun a b => (hEb a b).1), nrmZ_le_V hn hZ1 (fun j => ?_)⟩
  have h1 := twoZ_le_lam (s := s) (n := n) (Z := Z) hn
  rw [abs_of_pos (hh j).1]
  exact le_bitV hn hZ1 (k := 1) (by norm_num) (by rw [pow_one]; linarith [(hh j).2])

/-- The close-pair part and the pair choice of an outer step. -/
lemma step_ticks {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) (x y : Fin n) :
    opX (n + nrmM E + nrmZ h) ≤ Vb s n Z ∧ opX (n + nrmM E + nrmZ h + (h x / (h y - h x)).natAbs) ≤ Vb s n Z := by
  obtain ⟨hEn, hhn⟩ := reach_mags hU hs hZ hn hZ1 hR
  have hq := V_le_L4 hn hZ1 (phaseBits_pdiv hU hs hZ hR x y).2.1
  have hnL := n_le_L4 (s := s) hn hZ1
  exact ⟨opX_le_Vb hn hZ1 (by push_cast; linarith), opX_le_Vb hn hZ1 (by push_cast; linarith)⟩

/-- The new column `ε(e_y − W)` of a finished call. -/
lemma end_tick {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) {x y : Fin n}
    (hcp : choosePair E h = some (x, y)) (hcall : ∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j)
    {W : Vec n} {ε : ℤ}
    (hcl : (⟨E, h, y⟩ : Ctx n).callLoop (phaseFuel n Z) (phaseFuel n Z).phases 0 = .ok W ε) :
    opX (n + nrmZ W + ε.natAbs) ≤ Vb s n Z := by
  obtain ⟨hε, hW⟩ := phaseBits_callEnd hU hs hZ hR hcp hcall hcl
  have hnL := n_le_L4 (s := s) hn hZ1
  have h1 : (1 : ℤ) ≤ lam s n Z ^ 2004 := one_le_pow₀ (by linarith [lam_two (s := s) hn hZ1])
  refine opX_le_Vb hn hZ1 ?_
  push_cast
  linarith [nrmZ_le_V hn hZ1 hW]

lemma call_facts {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) {x y : Fin n}
    (hcp : choosePair E h = some (x, y)) (h2 : ¬ ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) :
    (∃ Mt, FInv U h₀ E h Mt) ∧ TP (⟨E, h, y⟩ : Ctx n) 0 ∅ 0 ∧
      ∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j := by
  obtain ⟨⟨Mt, hFi⟩, -, -, -⟩ := hR.bounds hU (phaseFuel_ok n Z) hZ hs
  have hA := phaseK_agreesB (n := n) (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr
  refine ⟨⟨Mt, hFi⟩, call_start hA (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr hU hFi hcp h2, ?_⟩
  push Not at h2
  obtain ⟨j, hj1, hj2⟩ := h2
  exact ⟨j, hj1, by simpa [Ctx.p, Ctx.G] using hj2⟩

/-- One outer step at a reachable state. -/
lemma stepPhKB_ok {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) :
    (stepPhGB (fun c W => c.phaseKB (phaseFuel n Z) W) (phaseFuel n Z) E h).mx ≤ Vb s n Z := by
  simp only [stepPhGB, BC.mx_bind, mx_btick]
  rcases hcp : choosePair E h with _ | ⟨x, y⟩
  · simp only [BC.mx_pure]
    exact max_le (step_ticks hU hs hZ hn hZ1 hR ⟨0, hn⟩ ⟨0, hn⟩).1 (Nat.zero_le _)
  · obtain ⟨hX1, hX2⟩ := step_ticks hU hs hZ hn hZ1 hR x y
    refine max_le hX1 ?_
    simp only
    by_cases h1 : h x = h y
    · rw [if_pos h1]; simp
    · rw [if_neg h1]
      simp only [BC.mx_bind, mx_btick]
      refine max_le hX2 ?_
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · rw [if_pos h2]; simp
      · rw [if_neg h2]
        simp only [BC.mx_bind]
        obtain ⟨⟨Mt, hFi⟩, hTP, hcall⟩ := call_facts hU hs hZ hn hZ1 hR hcp h2
        have hA := phaseK_agreesB (n := n) (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr
        refine max_le (callLoopKB_ok hU hs hZ (c := ⟨E, h, y⟩) hR hcp _ 0 hTP) ?_
        rw [val_callLoopKB, callLoopG_eq hA (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr hU
          (c := ⟨E, h, y⟩) hFi hcp _ 0 hTP]
        rcases hcl : (⟨E, h, y⟩ : Ctx n).callLoop (phaseFuel n Z) (phaseFuel n Z).phases 0 with ⟨W, ε⟩ | _ | _
        · simp only [BC.mx_bind, mx_btick, BC.mx_pure]
          exact max_le (end_tick hU hs hZ hn hZ1 hR hcp hcall hcl) (Nat.zero_le _)
        · simp
        · simp

/-- One outer step with a phase budget `N ≤ 2^25 n³ Z`. -/
lemma stepPhLKB_ok {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) {N : ℕ}
    (hN : N ≤ 2 ^ 25 * n ^ 3 * Z) :
    (stepPhLGB (fun c W => c.phaseKB (phaseFuel n Z) W) (phaseFuel n Z) E h N).mx ≤ Vb s n Z := by
  have hN₀ : opX (2 ^ 25 * n ^ 3 * Z + 1) ≤ Vb s n Z := by
    refine opX_le_Vb hn hZ1 ?_
    have h1 : (1 : ℤ) ≤ lam s n Z ^ 2004 := one_le_pow₀ (by linarith [lam_two (s := s) hn hZ1])
    have := N0_le (s := s) hn hZ1
    push_cast at this ⊢; linarith
  simp only [stepPhLGB, BC.mx_bind, mx_btick]
  rcases hcp : choosePair E h with _ | ⟨x, y⟩
  · simp only [BC.mx_pure]
    exact max_le (step_ticks hU hs hZ hn hZ1 hR ⟨0, hn⟩ ⟨0, hn⟩).1 (Nat.zero_le _)
  · obtain ⟨hX1, hX2⟩ := step_ticks hU hs hZ hn hZ1 hR x y
    refine max_le hX1 ?_
    simp only
    by_cases h1 : h x = h y
    · rw [if_pos h1]; simp
    · rw [if_neg h1]
      simp only [BC.mx_bind, mx_btick]
      refine max_le hX2 ?_
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · rw [if_pos h2]; simp
      · rw [if_neg h2]
        simp only [BC.mx_bind]
        obtain ⟨⟨Mt, hFi⟩, hTP, hcall⟩ := call_facts hU hs hZ hn hZ1 hR hcp h2
        have hA := phaseK_agreesB (n := n) (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr
        refine max_le (callLoopLKB_ok hU hs hZ (c := ⟨E, h, y⟩) hR hcp hN₀ _ N 0 hTP hN) ?_
        rw [val_callLoopLKB, callLoopLG_eq hA (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr hU
          (c := ⟨E, h, y⟩) hFi hcp _ N 0 hTP, Ctx.callLoopL_eq]
        split_ifs with hcnt
        · rcases hcl : (⟨E, h, y⟩ : Ctx n).callLoop (phaseFuel n Z) (phaseFuel n Z).phases 0 with ⟨W, ε⟩ | _ | _
          · simp only [BC.mx_bind, mx_btick, BC.mx_pure]
            exact max_le (end_tick hU hs hZ hn hZ1 hR hcp hcall hcl) (Nat.zero_le _)
          · simp
          · simp
        · simp

/-- The outer loop from a reachable state. -/
lemma loopPhKB_ok : ∀ (f τ : ℕ) (E : Mat n) (h : Vec n), ReachPh (phaseFuel n Z) U h₀ τ E h →
    (loopPhGB (fun c W => c.phaseKB (phaseFuel n Z) W) (phaseFuel n Z) f E h).mx ≤ Vb s n Z
  | 0, _, _, _, _ => by simp [loopPhGB]
  | f + 1, τ, E, h, hR => by
    obtain ⟨⟨Mt, hFi⟩, -, -, -⟩ := hR.bounds hU (phaseFuel_ok n Z) hZ hs
    obtain ⟨-, -, -, hM⟩ := phaseBits_outer hU hs hZ hR
    obtain ⟨hEn, hhn⟩ := reach_mags hU hs hZ hn hZ1 hR
    have hA := phaseK_agreesB (n := n) (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr
    simp only [loopPhGB, BC.mx_bind]
    refine max_le (stepPhKB_ok hU hs hZ hn hZ1 hR) ?_
    rw [val_stepPhKB, stepPhG_eq hA (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr hU hFi]
    rcases hst : stepPh (phaseFuel n Z) E h with _ | _ | M | _
    · simp
    · simp
    · simp only [BC.mx_bind, mx_btick]
      have hM' := hM M hst
      refine max_le (opX_le_Vb hn hZ1 ?_) (loopPhKB_ok f (τ + 1) _ _ (hR.step hst))
      push_cast
      linarith [nrmM_le_V hn hZ1 (fun a b => (hM' a b).1), nrmM_le_V hn hZ1 (fun a b => (hM' a b).2.1),
        n_le_L4 (s := s) hn hZ1]
    · simp

/-- The outer loop with a global phase budget `N ≤ 2^25 n³ Z`. -/
lemma loopPhLKB_ok : ∀ (f τ : ℕ) (E : Mat n) (h : Vec n) (N : ℕ), ReachPh (phaseFuel n Z) U h₀ τ E h →
    N ≤ 2 ^ 25 * n ^ 3 * Z →
    (loopPhLGB (fun c W => c.phaseKB (phaseFuel n Z) W) (phaseFuel n Z) f E h N).mx ≤ Vb s n Z
  | 0, _, _, _, _, _, _ => by simp [loopPhLGB]
  | f + 1, τ, E, h, N, hR, hN => by
    obtain ⟨⟨Mt, hFi⟩, -, -, -⟩ := hR.bounds hU (phaseFuel_ok n Z) hZ hs
    obtain ⟨-, -, -, hM⟩ := phaseBits_outer hU hs hZ hR
    obtain ⟨hEn, hhn⟩ := reach_mags hU hs hZ hn hZ1 hR
    have hA := phaseK_agreesB (n := n) (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr
    simp only [loopPhLGB, BC.mx_bind]
    refine max_le (stepPhLKB_ok hU hs hZ hn hZ1 hR hN) ?_
    rw [val_stepPhLKB, stepPhLG_eq hA (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr hU hFi, stepPhL_eq]
    split_ifs with hcnt
    · rcases hst : stepPh (phaseFuel n Z) E h with _ | _ | M | _
      · simp
      · simp
      · simp only [BC.mx_bind, mx_btick, BC.mx_pure]
        have hM' := hM M hst
        have hN0 := N0_le (s := s) hn hZ1
        have hNc : (N : ℤ) ≤ ((2 ^ 25 * n ^ 3 * Z : ℕ) : ℤ) := by exact_mod_cast hN
        have hmc : (stepCnt (phaseFuel n Z) E h : ℤ) ≤ N := by exact_mod_cast hcnt
        refine max_le (opX_le_Vb hn hZ1 ?_) (max_le (loopPhLKB_ok f (τ + 1) _ _ _ (hR.step hst) (by omega))
          (Nat.zero_le _))
        push_cast at hNc hN0 ⊢
        linarith [nrmM_le_V hn hZ1 (fun a b => (hM' a b).1), nrmM_le_V hn hZ1 (fun a b => (hM' a b).2.1),
          n_le_L4 (s := s) hn hZ1]
      · simp
    · simp

omit hU in
lemma input_tick : opX (n + nrmM U + nrmZ h₀) ≤ Vb s n Z := by
  have hsl : (s : ℤ) ≤ bitV s n Z := le_bitV hn hZ1 (k := 1) (by norm_num) (by rw [pow_one]; exact s_le_lam)
  have hU' := nrmM_le_V hn hZ1 (fun a b => le_trans (hs a b) hsl)
  have hh' := nrmZ_le_V (s := s) hn hZ1 (v := h₀) (fun j => by
    have h1 := twoZ_le_lam (s := s) (n := n) (Z := Z) hn
    exact le_bitV hn hZ1 (k := 1) (by norm_num) (by rw [pow_one]; linarith [hZ j]))
  exact opX_le_Vb hn hZ1 (by push_cast; linarith [n_le_L4 (s := s) hn hZ1])

omit hU hs hZ hn hZ1 in
lemma start_reach (hz : ¬ ((List.finRange n).any fun j => decide (h₀ j = 0)) = true) :
    ReachPh (phaseFuel n Z) U h₀ 0 ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) := by
  refine ReachPh.start fun j hj => hz ?_
  simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
  exact ⟨j, hj⟩

/-- **Operand bound of `descendPhKB`** (standard phase fuels, any outer fuel). -/
theorem descendPhKB_mx (fuel : ℕ) : (descendPhKB (phaseFuel n Z) U h₀ fuel).mx ≤ Vb s n Z := by
  simp only [descendPhKB, descendPhGB, BC.mx_bind, mx_btick]
  refine max_le (input_tick hs hZ hn hZ1) ?_
  by_cases hz : ((List.finRange n).any fun j => decide (h₀ j = 0)) = true
  · rw [if_pos hz]; simp
  · rw [if_neg hz]
    exact loopPhKB_ok hU hs hZ hn hZ1 fuel 0 _ _ (start_reach hz)

/-- **Operand bound of `descendPhKLB`** (standard phase fuels, phase budget `2^25 n³ Z`). -/
theorem descendPhKLB_mx (fuel : ℕ) :
    (descendPhKLB (phaseFuel n Z) U h₀ fuel (2 ^ 25 * n ^ 3 * Z)).mx ≤ Vb s n Z := by
  simp only [descendPhKLB, descendPhLRunGB, BC.mx_bind, mx_btick, BC.mx_pure]
  refine max_le (max_le (input_tick hs hZ hn hZ1) ?_) (Nat.zero_le _)
  by_cases hz : ((List.finRange n).any fun j => decide (h₀ j = 0)) = true
  · rw [if_pos hz]; simp
  · rw [if_neg hz]
    exact loopPhLKB_ok hU hs hZ hn hZ1 fuel 0 _ _ _ (start_reach hz) le_rfl

end Outer

/-- The charge per operation at operand bound `Vb`: `uBill (size Vb) ≤ 2100556928 · (size s + n²Z²)²`. -/
lemma uBill_Vb_le {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) {m : ℕ} (hm : m ≤ Vb s n Z) :
    uBill (Nat.size m) ≤ 2100556928 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
  have h1 : Nat.size m ≤ 8100 * bitE s n Z + 1 := by
    calc Nat.size m ≤ Nat.size (Vb s n Z) := Nat.size_le_size hm
      _ = 8100 * bitE s n Z + 1 := Nat.size_pow
  have hE1 : 1 ≤ bitE s n Z := by unfold bitE; have := one_le_nZ hn hZ; omega
  have h2 : Nat.size m + 1 ≤ 8102 * bitE s n Z := by omega
  unfold uBill
  have h3 : (Nat.size m + 1) ^ 2 ≤ (8102 * bitE s n Z) ^ 2 := Nat.pow_le_pow_left h2 2
  unfold bitE at h3
  nlinarith

/-- **Bit cost of PHASE with per-phase budgets and the global phase budget** (`descendPhKL`, every input with unit
diagonal): with schoolbook arithmetic (`uBill`), at most `2^66 · n⁶ · Z · (size s + n²Z²)²` bit operations, for
`|U i j| ≤ s`, `|h₀ j| < 2^Z`, `1 ≤ n`, `1 ≤ Z`, at the standard fuels and budget. The run's value is
`descendPhKL` (`descendPhKLB_val`), which is PHASE on valid inputs (`descendPhKL_phaseFuel_valid`). -/
theorem descendPhKLB_bitCost_le {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ))
    {h₀ : Vec n} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) :
    bitCost (descendPhKLB (phaseFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z)) ≤
      2 ^ 66 * n ^ 6 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
  unfold bitCost
  have hc : (descendPhKLB (phaseFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z)).cost ≤
      27000000000 * n ^ 6 * Z := by
    rw [← BC.toC_cost, descendPhKLB_toC]; exact descendPhKLC_cost_le hn hZ1 U h₀
  have hb := uBill_Vb_le hn hZ1 (descendPhKLB_mx hU hs hZ hn hZ1 (outerFuel n Z))
  calc _ ≤ (27000000000 * n ^ 6 * Z) * (2100556928 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) := Nat.mul_le_mul hc hb
    _ ≤ 2 ^ 66 * n ^ 6 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
      have : (27000000000 : ℕ) * 2100556928 ≤ 2 ^ 66 := by norm_num
      have e : 27000000000 * n ^ 6 * Z * (2100556928 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) =
          (27000000000 * 2100556928) * (n ^ 6 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) := by ring
      have e2 : 2 ^ 66 * n ^ 6 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 =
          2 ^ 66 * (n ^ 6 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) := by ring
      rw [e, e2]; exact Nat.mul_le_mul_right _ this

/-- **Bit cost of PHASE with per-phase budgets** (`descendPhK`, every input with unit diagonal): at most
`2^60 · n⁶ · Z² · (size s + n²Z²)²` bit operations (schoolbook), at the standard fuels. The run's value is
`descendPhK` (`descendPhKB_val`), which is `descendPh` on inputs with unit diagonal (`descendPhK_phaseFuel_eq`). -/
theorem descendPhKB_bitCost_le {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ))
    {h₀ : Vec n} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) :
    bitCost (descendPhKB (phaseFuel n Z) U h₀ (outerFuel n Z)) ≤
      2 ^ 60 * n ^ 6 * Z ^ 2 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
  unfold bitCost
  have hc : (descendPhKB (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ 420000000 * n ^ 6 * Z ^ 2 := by
    rw [← BC.toC_cost, descendPhKB_toC]; exact descendPhKC_cost_le hn hZ1 U h₀
  have hb := uBill_Vb_le hn hZ1 (descendPhKB_mx hU hs hZ hn hZ1 (outerFuel n Z))
  calc _ ≤ (420000000 * n ^ 6 * Z ^ 2) * (2100556928 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) := Nat.mul_le_mul hc hb
    _ ≤ 2 ^ 60 * n ^ 6 * Z ^ 2 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
      have : (420000000 : ℕ) * 2100556928 ≤ 2 ^ 60 := by norm_num
      have e : 420000000 * n ^ 6 * Z ^ 2 * (2100556928 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) =
          (420000000 * 2100556928) * (n ^ 6 * Z ^ 2 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) := by ring
      have e2 : 2 ^ 60 * n ^ 6 * Z ^ 2 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 =
          2 ^ 60 * (n ^ 6 * Z ^ 2 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) := by ring
      rw [e, e2]; exact Nat.mul_le_mul_right _ this

end QuiverMutation.SimpleDesc.Phase
