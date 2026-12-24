import QuiverMutation.SimpleDesc.EvictCostOuter
import QuiverMutation.SimpleDesc.EvictSort5IdFinal

/-!
# LEVICT costs: the bound for the whole run, every input

With `K = sort5K·(n(⌊log₂ n⌋ + 1) + 1)` (oracle), an outer iteration costs at most `Qit n F K` plus, for its call,
`Aa = 2n + 5 + 8200(n + 1) + K` per counted admission and `Ae = 8200(n + 1)` per counted event (`stepEvLC_cost`,
`callC_cost`). Summing over at most `fuel` iterations, with the counted admissions/events bounded by the budgets
(`loopEvL_le`):
`descendEvKRunC_cost`: cost ≤ `2n + 2 + 4n³ + 2n² + fuel·Qit + Aa·Na + Ae·Ne` on **every** input (`AdmGood F n`).
The oracle's identification hypothesis is discharged by LEVICT4c's `EvictSort5.idOK_of_block`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

lemma idAll_of {c : Ctx n} (hc : CtxOK c) : IdAll c :=
  fun _ _ _ _ _ _ _ hgi hj hB => EvictSort5.idOK_of_block hc hgi hj hB

/-- The oracle constant. -/
def Kor (n : ℕ) : ℕ := EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1)

/-- Cost of an outer iteration apart from the counted admissions and events (pair choice, close test, frame write,
the constant part of a call). -/
def Qit (n : ℕ) (F : EvFuel) : ℕ :=
  9 * n * n + 1 + (n + 10) + 2 * n + (16 * n * n + 2 * n) + (3 * n + 2) + (2 * n + 5) * (n + 1) +
    8200 * (n + 1) + Kor n + Xend n F

/-- Cost per counted admission. -/
def Aa (n : ℕ) : ℕ := 2 * n + 5 + 8200 * (n + 1) + Kor n

/-- Cost per counted event. -/
def Ae (n : ℕ) : ℕ := 8200 * (n + 1)

section Cost

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **One outer iteration, cost** (frame invariant at the iteration). -/
theorem stepEvLC_cost (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFr : FInv U h₀ E h Mt) (Ne Na : ℕ) :
    (stepEvLC F E h Ne Na).cost + (16 * n * n + 2 * n) ≤
      Qit n F + Aa n * (stepEvLC F E h Ne Na).val.2.1.2 + Ae n * (stepEvLC F E h Ne Na).val.2.1.1 := by
  have hQ : 9 * n * n + 1 + (n + 10) + (16 * n * n + 2 * n) ≤ Qit n F := by unfold Qit; omega
  unfold stepEvLC
  simp only [cost_bind, cost_tick, val_bind, val_tick]
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · simp only [cost_pure, val_pure, mul_zero, add_zero]; omega
  · simp only
    by_cases h1 : h x = h y
    · rw [if_pos h1]; simp only [cost_pure, val_pure, mul_zero, add_zero]; omega
    · rw [if_neg h1]
      simp only [cost_bind, cost_tick, val_bind, val_tick]
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · rw [if_pos h2]
        split_ifs <;> simp only [cost_pure, val_pure, mul_zero, add_zero] <;> omega
      · rw [if_neg h2]
        simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure]
        have hc0 := ctxOK_of_frame (c := ⟨E, h, y⟩) hU hFr hc
        have hcc := callC_cost (c := ⟨E, h, y⟩) hU hFr hc hn (idAll_of hc0) hF hrep (call_pos h2) Ne Na
        have e : callBound n F (EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1)) n
            (callC ⟨E, h, y⟩ F Ne Na).val.2.1 (callC ⟨E, h, y⟩ F Ne Na).val.2.2 =
            (2 * n + 5) * (n + 1) + 8200 * (n + 1) + Kor n + Xend n F +
              Aa n * (callC ⟨E, h, y⟩ F Ne Na).val.2.2 + Ae n * (callC ⟨E, h, y⟩ F Ne Na).val.2.1 := by
          unfold callBound Aa Ae Kor; ring
        rw [e] at hcc
        unfold Qit
        omega

/-- **The outer loop, cost** (frame invariant at the start). -/
theorem loopEvLC_cost (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n),
    FInv U h₀ E h Mt → ∀ Ne Na, (loopEvLC F f E h Ne Na).cost ≤
      f * Qit n F + Aa n * (loopEvLC F f E h Ne Na).val.2.2 + Ae n * (loopEvLC F f E h Ne Na).val.2.1
  | 0, _, _, _, _, _, _ => by simp [loopEvLC]
  | f + 1, E, h, Mt, hFr, Ne, Na => by
    obtain ⟨v1, v2⟩ := stepEvLC_val hU hF hrep hFr Ne Na
    have hs := stepEvLC_cost hU hn hF hrep hFr Ne Na
    simp only [loopEvLC, cost_bind, val_bind]
    rcases hr : (stepEvLC F E h Ne Na) with ⟨⟨o, m, T⟩, cs⟩
    rw [hr] at v1 v2 hs
    simp only at v1 v2 hs ⊢
    rcases o with _ | _ | M | _
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure, Prod.fst_add, Prod.snd_add]
      have hT := v2 M rfl
      have hst : stepEv F E h = .next M := stepEvL_next (by rw [← v1])
      have hFr' := stepEv_frame hU hFr hst
      rw [conjM_eq E M T hT, vecM_eq h M T hT] at *
      have ih := loopEvLC_cost hn hF hrep f _ _ _ hFr' (Ne - m.1) (Na - m.2)
      nlinarith
    · simp only [cost_pure, val_pure]; nlinarith

end Cost

/-- **The whole run, cost on every input**: at most `2n + 2 + 4n³ + 2n² + fuel·Qit + Aa·Na + Ae·Ne`. -/
theorem descendEvKRunC_cost (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) (U : Mat n) (h₀ : Vec n)
    (fuel Ne Na : ℕ) :
    (descendEvKRunC F U h₀ fuel Ne Na).cost ≤
      2 * n + 2 + (4 * n ^ 3 + 2 * n ^ 2) + fuel * Qit n F + Aa n * Na + Ae n * Ne := by
  unfold descendEvKRunC
  simp only [cost_bind, cost_tick, val_bind, val_tick]
  by_cases hU : unitDiag U = true
  · rw [if_pos hU]
    simp only [cost_bind, cost_tick, val_bind, val_tick]
    split_ifs with h0
    · simp only [cost_pure]; omega
    · simp only [cost_bind, cost_tick, val_bind, val_tick]
      have hU' := (unitDiag_iff U).1 hU
      have h0' : ∀ j, h₀ j ≠ 0 := fun j hj => h0 (by simp only [List.any_eq_true]; exact ⟨j, by simp, by simp [hj]⟩)
      have hfr := finv_init hU' h0'
      have hc := loopEvLC_cost hU' hn hF hrep fuel _ _ _ hfr Ne Na
      have hv := loopEvLC_val hU' hF hrep fuel _ _ _ hfr Ne Na
      have hfit := loopEvL_le F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) Ne Na
      rw [← hv] at hfit
      obtain ⟨f1, f2⟩ := hfit
      have := Nat.mul_le_mul_left (Aa n) f2
      have := Nat.mul_le_mul_left (Ae n) f1
      omega
  · rw [if_neg hU]; simp only [cost_pure]; omega

theorem descendEvKC_cost (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) (U : Mat n) (h₀ : Vec n)
    (fuel Ne Na : ℕ) :
    (descendEvKC F U h₀ fuel Ne Na).cost ≤
      2 * n + 2 + (4 * n ^ 3 + 2 * n ^ 2) + fuel * Qit n F + Aa n * Na + Ae n * Ne := by
  have := descendEvKRunC_cost hn hF hrep U h₀ fuel Ne Na
  simp only [descendEvKC, cost_bind, cost_pure, add_zero]; exact this

end QuiverMutation.SimpleDesc.Evict
