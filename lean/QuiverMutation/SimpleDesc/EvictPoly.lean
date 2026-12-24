import QuiverMutation.SimpleDesc.EvictCountTotal

/-!
# LEVICT: termination with a polynomial admission fuel (valid inputs)

`descendEv_terminates` (Step 1) needs `2^Z` admissions per call. With the admission count of Theorem LEVICT item 3
(`descendEv_counts_le`), a per-call admission fuel `F.adm > 2^28 n³ Z` suffices on valid inputs:

* `admCnt_stop`: when the loop stops before its fuel, the last selection step is not a continuation;
* `evCall_oof`: with `AdmGood` a call runs out of fuel only after `F.adm` completed admissions;
* `loopEv_oof_cnt`: if the outer loop (with outer fuel `> Phi`) runs out of fuel, it counted `≥ F.adm` admissions;
* `descendEv_terminates_poly`, `descendEv_evFuelP` (fuels `evFuelP n Z`, all polynomial in `n`, `Z`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

lemma admCnt_stop (c : Ctx n) (F : EvFuel) : ∀ (k : ℕ) (s : St n), admCnt c F k s < k →
    ∀ s', sel c F (esqFrom c F s (admCnt c F k s)) ≠ .next s'
  | 0, _, h => absurd h (Nat.lt_irrefl _)
  | k + 1, s, h => by
    intro s' hs'
    unfold admCnt at h hs'
    rcases hsel : sel c F s with s₁ | _ | _ | _ <;> rw [hsel] at h hs'
    · simp only at h hs'
      rw [esqFrom_succ' c F hsel] at hs'
      exact admCnt_stop c F k s₁ (by omega) s' hs'
    all_goals simp only [esqFrom] at hs'; rw [hsel] at hs'; simp at hs'

section Call

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
  {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hU hF hc hcall

/-- **A call runs out of fuel only after `F.adm` admissions** (with the admission fuels `AdmGood`). -/
lemma evCall_oof (hG : AdmGood F n) (h : evCall c F = .oof) : F.adm ≤ (evCnt c F F.adm St.init).2 := by
  have hnadm : c.nadm F = F.adm := by
    by_contra hne
    have hlt : c.nadm F < F.adm := lt_of_le_of_ne (nadm_le c F) hne
    rw [evCall_eq, if_pos hlt] at h
    have hI := ci_esq hU hF hc hcall (c.nadm F) le_rfl
    have hs := sel_spec hU hF hc F hI
    revert h hs
    rcases hsel : sel c F (c.esq F (c.nadm F)) with s' | ⟨W, ε⟩ | _ | _ <;> intro h hs
    · exact admCnt_stop c F F.adm St.init hlt s' hsel
    · simp [SR.toCO] at h
    · simp [SR.toCO] at h
    · exact hs hG
  rw [evCnt_eq, Prod.snd_sum]
  have hmin : min (admCnt c F F.adm St.init + 1) F.adm = F.adm := by
    have : admCnt c F F.adm St.init = F.adm := hnadm
    omega
  rw [hmin]
  calc F.adm = ∑ α ∈ range F.adm, 1 := by simp
    _ ≤ _ := sum_le_sum fun α hα => by
      have hα' : α < c.nadm F := by rw [hnadm]; exact mem_range.1 hα
      obtain ⟨hex, -, -, -, ⟨A', b, evs, hp, -⟩, -⟩ := step_at hU hF hc hcall hα'
      show 1 ≤ admN c F (c.esq F α)
      unfold admN; rw [if_neg hex, hp]

end Call

section Loop

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **If the outer loop runs out of fuel** (outer fuel `> Phi`, admission fuels `AdmGood`), it counted at least
`F.adm` admissions. -/
lemma loopEv_oof_cnt {F : EvFuel} (hG : AdmGood F n) :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt → Phi E h < fuel →
      loopEv F fuel E h = .outOfFuel → F.adm ≤ (loopEvCnt F fuel E h).2
  | 0, _, _, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, E, h, Mt, hFi, hf, hl => by
    simp only [loopEv] at hl
    simp only [loopEvCnt, Prod.snd_add]
    rcases hs : stepEv F E h with _ | _ | M | _ <;> rw [hs] at hl
    · simp at hl
    · simp at hl
    · obtain ⟨hlt, -⟩ := Phi_stepEv hU hFi hs
      have := loopEv_oof_cnt hG f _ _ _ (stepEv_frame hU hFi hs) (by omega) hl
      simp only
      omega
    · -- the step itself ran out of fuel: a call that ran out of fuel
      have hcnt : F.adm ≤ (stepEvCnt F E h).2 := by
        unfold stepEv at hs
        unfold stepEvCnt
        rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
        · simp at hs
        simp only at hs ⊢
        by_cases h1 : h x = h y
        · rw [if_pos h1] at hs; simp at hs
        rw [if_neg h1] at hs ⊢
        by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
        · rw [if_pos h2] at hs
          split_ifs at hs <;> simp at hs
        rw [if_neg h2] at hs ⊢
        unfold callSO at hs
        split at hs
        · simp at hs
        · simp at hs
        · rename_i hoof
          exact evCall_oof hU (c := ⟨E, h, y⟩) hFi hc (call_pos h2) hG hoof
      omega

end Loop

/-- Polynomial fuels of LEVICT: those of `evFuel` with `2^28 n³ Z + 1` admissions per call (instead of `2^Z`). -/
def evFuelP (n Z : ℕ) : EvFuel :=
  { grow := 6 * n + 1, pd := 4 * n ^ 2 + 1, corr := 96 * n ^ 2 + 1, adm := 2 ^ 28 * n ^ 3 * Z + 1, prune := n + 1 }

lemma evFuelP_good (n Z : ℕ) : AdmGood (evFuelP n Z) n :=
  ⟨by simp [evFuelP], by simp [evFuelP], by simp [evFuelP], by simp [evFuelP]⟩

/-- **Termination of LEVICT with a polynomial admission fuel** (valid inputs): with the admission fuels `AdmGood`,
more than `2^28 n³ Z` admissions per call and outer fuel `> 22 n (n + 1) Z + n`, LEVICT never runs out of fuel.
(This replaces the exponential admission fuel `2^Z` of `descendEv_terminates` on valid inputs; on every input,
`descendEvL` bounds the work by its counters.) -/
theorem descendEv_terminates_poly {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1)
    (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n)
    (hadm : 2 ^ 28 * n ^ 3 * Z < F.adm) {fuel : ℕ} (hfuel : 22 * n * (n + 1) * Z + n < fuel) :
    descendEv F U h₀ fuel ≠ .outOfFuel := by
  intro hd
  have hcnt := (descendEv_counts_le hU hV hZ hZ1 hF fuel).2
  unfold descendEv at hd
  unfold descendEvCnt at hcnt
  split_ifs at hd hcnt with hz
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  have hFi := finv_init hU h0
  have hval : ∀ j, (h₀ ᵥ* signMat h₀) j = |h₀ j| := fun j => by
    simp only [signMat, vecMul_diagonal]
    split_ifs with hj
    · rw [abs_of_neg hj]; ring
    · rw [abs_of_nonneg (not_lt.1 hj)]; ring
  have hPhi : Phi ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) < fuel := by
    have hb : ∀ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ 22 * Z := fun j => by
      have := bin22_lt_Z (hFi.pos j) (by rw [hval]; exact hZ j)
      omega
    have hsum : ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ n * (22 * Z) := by
      calc ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ ∑ _j : Fin n, 22 * Z := sum_le_sum fun j _ => hb j
        _ = n * (22 * Z) := by simp
    have hpsi := psi_le ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)
    unfold Phi
    have : (n + 1) * ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ (n + 1) * (n * (22 * Z)) :=
      Nat.mul_le_mul_left _ hsum
    nlinarith
  have := loopEv_oof_cnt hU hF fuel _ _ _ hFi hPhi hd
  omega

/-- With the polynomial fuels `evFuelP n Z` and outer fuel `outerFuel n Z`, LEVICT never runs out of fuel on valid
inputs. -/
theorem descendEv_evFuelP {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) :
    descendEv (evFuelP n Z) U h₀ (outerFuel n Z) ≠ .outOfFuel :=
  descendEv_terminates_poly hU hV hZ hZ1 (evFuelP_good n Z) (by simp [evFuelP]) (by unfold outerFuel; omega)

end QuiverMutation.SimpleDesc.Evict
