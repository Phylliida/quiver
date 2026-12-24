import QuiverMutation.SimpleDesc.EvictCostWOuter

/-!
# LEVB3 costs: the bound for the whole run, every input

With the oracle constant `K = O.K`, an outer iteration costs at most `QitW` plus, for its call, `AaW = 2n + 5 +
8300(n + 1) + 3K(n + 1)` per counted admission, `AeW = 8300(n + 1)` per counted event and `AiW = K(⌊log₂ n⌋ + 1)` per
counted incidence (`stepEvL3C_cost`, `callCW_cost`). Summing over at most `fuel` iterations, with the counted
events/admissions/incidences bounded by the budgets (`loopEvL3_le`):
`descendEvWKRunCO_cost`: cost ≤ `2n + 2 + 4n³ + 2n² + fuel·QitW + AaW·Na + AeW·Ne + AiW·Ni` on **every** input.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- Cost of an outer iteration apart from the counted admissions, events and incidences. -/
def QitW (O : Orc) (n : ℕ) (F : EvFuel) : ℕ :=
  9 * n * n + 1 + (n + 10) + 2 * n + (16 * n * n + 2 * n) + (3 * n + 2) + (2 * n + 5) * (n + 1) +
    8300 * (n + 1) + 3 * (O.K * (n + 1)) + XendW O n F

/-- Cost per counted admission. -/
def AaW (O : Orc) (n : ℕ) : ℕ := 2 * n + 5 + 8300 * (n + 1) + 3 * (O.K * (n + 1))

/-- Cost per counted event. -/
def AeW (n : ℕ) : ℕ := 8300 * (n + 1)

/-- Cost per counted incidence (`|C|` of a large continuing fold). -/
def AiW (O : Orc) (n : ℕ) : ℕ := O.K * (Nat.log 2 n + 1)

section Cost

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **One outer iteration, cost** (frame invariant at the iteration). -/
theorem stepEvL3C_cost (O : Orc) (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work)
    {E : Mat n} {h : Vec n} {Mt : Mat n} (hFr : FInv U h₀ E h Mt) (Ne Na Ni : ℕ) :
    (stepEvL3C O F E h Ne Na Ni).cost + (16 * n * n + 2 * n) ≤
      QitW O n F + AaW O n * (stepEvL3C O F E h Ne Na Ni).val.2.1.2.1 +
        AeW n * (stepEvL3C O F E h Ne Na Ni).val.2.1.1 + AiW O n * (stepEvL3C O F E h Ne Na Ni).val.2.1.2.2 := by
  have hQ : 9 * n * n + 1 + (n + 10) + (16 * n * n + 2 * n) ≤ QitW O n F := by unfold QitW; omega
  unfold stepEvL3C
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
        have hcc := callCW_cost (c := ⟨E, h, y⟩) hU hFr hc O hn hF hrep (call_pos h2) Ne Na Ni
        have e : callBoundW O n F n (callCW O ⟨E, h, y⟩ F Ne Na Ni).val.2.1
            (callCW O ⟨E, h, y⟩ F Ne Na Ni).val.2.2.1 (callCW O ⟨E, h, y⟩ F Ne Na Ni).val.2.2.2 =
            (2 * n + 5) * (n + 1) + 8300 * (n + 1) + 3 * (O.K * (n + 1)) + XendW O n F +
              AaW O n * (callCW O ⟨E, h, y⟩ F Ne Na Ni).val.2.2.1 +
              AeW n * (callCW O ⟨E, h, y⟩ F Ne Na Ni).val.2.1 +
              AiW O n * (callCW O ⟨E, h, y⟩ F Ne Na Ni).val.2.2.2 := by
          unfold callBoundW AaW AeW AiW; ring
        rw [e] at hcc
        unfold QitW
        omega

/-- **The outer loop, cost** (frame invariant at the start). -/
theorem loopEvL3C_cost (O : Orc) (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work) :
    ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt → ∀ Ne Na Ni,
      (loopEvL3C O F f E h Ne Na Ni).cost ≤ f * QitW O n F + AaW O n * (loopEvL3C O F f E h Ne Na Ni).val.2.2.1 +
        AeW n * (loopEvL3C O F f E h Ne Na Ni).val.2.1 + AiW O n * (loopEvL3C O F f E h Ne Na Ni).val.2.2.2
  | 0, _, _, _, _, _, _, _ => by simp [loopEvL3C]
  | f + 1, E, h, Mt, hFr, Ne, Na, Ni => by
    obtain ⟨v1, v2⟩ := stepEvL3C_val hU O hF hrep hFr Ne Na Ni
    have hs := stepEvL3C_cost hU O hn hF hrep hFr Ne Na Ni
    simp only [loopEvL3C, cost_bind, val_bind]
    rcases hr : (stepEvL3C O F E h Ne Na Ni) with ⟨⟨o, m, T⟩, cs⟩
    rw [hr] at v1 v2 hs
    simp only at v1 v2 hs ⊢
    rcases o with _ | _ | M | _
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure, Prod.fst_add, Prod.snd_add]
      have hT := v2 M rfl
      have hst : stepEv F E h = .next M := stepEvL3_next (by rw [← v1])
      have hFr' := stepEv_frame hU hFr hst
      rw [conjM_eq E M T hT, vecM_eq h M T hT] at *
      have ih := loopEvL3C_cost O hn hF hrep f _ _ _ hFr' (Ne - m.1) (Na - m.2.1) (Ni - m.2.2)
      nlinarith
    · simp only [cost_pure, val_pure]; nlinarith

end Cost

/-- **The whole run, cost on every input**: at most `2n + 2 + 4n³ + 2n² + fuel·QitW + AaW·Na + AeW·Ne + AiW·Ni`. -/
theorem descendEvWKRunCO_cost (O : Orc) (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (U : Mat n) (h₀ : Vec n)
    (fuel Ne Na Ni : ℕ) :
    (descendEvWKRunCO O F U h₀ fuel Ne Na Ni).cost ≤
      2 * n + 2 + (4 * n ^ 3 + 2 * n ^ 2) + fuel * QitW O n F.work + AaW O n * Na + AeW n * Ne + AiW O n * Ni := by
  unfold descendEvWKRunCO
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
      have hF' : AdmGood F.work n := admGood_withRep Rep.work hF
      have hc := loopEvL3C_cost hU' O hn hF' rfl fuel _ _ _ hfr Ne Na Ni
      have hv := loopEvL3C_val hU' O hF' rfl fuel _ _ _ hfr Ne Na Ni
      have hfit := loopEvL3_le F.work fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) Ne Na Ni
      rw [← hv] at hfit
      obtain ⟨f1, f2, f3⟩ := hfit
      have := Nat.mul_le_mul_left (AaW O n) f2
      have := Nat.mul_le_mul_left (AeW n) f1
      have := Nat.mul_le_mul_left (AiW O n) f3
      omega
  · rw [if_neg hU]; simp only [cost_pure]; omega

theorem descendEvWKC_costO (O : Orc) (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (U : Mat n) (h₀ : Vec n)
    (fuel Ne Na Ni : ℕ) :
    (descendEvWKCO O F U h₀ fuel Ne Na Ni).cost ≤
      2 * n + 2 + (4 * n ^ 3 + 2 * n ^ 2) + fuel * QitW O n F.work + AaW O n * Na + AeW n * Ne + AiW O n * Ni := by
  have := descendEvWKRunCO_cost O hn hF U h₀ fuel Ne Na Ni
  simp only [descendEvWKCO, cost_bind, cost_pure, add_zero]; exact this

end QuiverMutation.SimpleDesc.Evict
