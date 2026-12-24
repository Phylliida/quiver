import QuiverMutation.SimpleDesc.EvictOuter
import QuiverMutation.SimpleDesc.EvictTotal
import QuiverMutation.SimpleDesc.EvictCountTotal
import QuiverMutation.SimpleDesc.EvictPoly

/-!
# LEVICT with a free PD replay order: items 1–3 (`LEVICT-PROOF.md` §0.2 "(any)", Theorem LEVICT items 1–3)

The replay of the PD step is the field `EvFuel.rep : Rep` (default `Rep.least` = PHASE's least-first `Ctx.pdSort`,
the original rule). Every replay carries its specification `ReplayOK` (`EvictRep.lean`: a checked positive play on
the component in *any* order, no fuel exhaustion while every positive play is shorter than the fuel), and all
LEVICT theorems are proved for an arbitrary `F : EvFuel`, hence **for every replay**: `descendEv_sound`,
`descendEv_valid`, `descendEv_terminates`, `descendEv_counts_le`, `descendEvL_valid`, `descendEv_terminates_poly`
(and LEVICT4b's in `EvictRepInc.lean`). This file states them for the rule with an explicit replay
`descendEvR r` and for the **worklist replay** `descendEvW = descendEvR Rep.work` (`pdRepW`, `EvictRepW.lean`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- The fuel conditions do not involve the replay. -/
lemma admGood_withRep {F : EvFuel} (r : Rep) (hF : AdmGood F n) : AdmGood (F.withRep r) n := hF

lemma evFuelOK_withRep {F : EvFuel} {Z : ℕ} (r : Rep) (hF : EvFuelOK F n Z) : EvFuelOK (F.withRep r) n Z :=
  ⟨hF.grow, hF.pd, hF.corr, hF.prune, hF.adm⟩

/-- The counter-limited rule of LEVICT3 with the worklist replay. -/
def descendEvWL (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) : Res n := descendEvL F.work U h₀ fuel Ne Na

variable {U : Mat n} {h₀ : Vec n} {P : Mat n}

/-! ### Any replay -/

/-- **Soundness of LEVICT for any PD replay** (`descendEv_sound` for `F.withRep r`). -/
theorem descendEvR_sound (r : Rep) (hU : ∀ i, U i i = 1) {F : EvFuel} {fuel : ℕ} {E : Mat n} {h : Vec n}
    (hd : descendEvR r F U h₀ fuel = .ok E h) :
    (∀ j, 0 < h j) ∧ (∀ j, symA E j j = 2) ∧ (∀ i j, i ≠ j → symA E i j ≤ 0) ∧
    ∃ Mt : Mat n, (Mt.det = 1 ∨ Mt.det = -1) ∧ E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧
      (∀ j, IsRealRoot (U + Uᵀ) (col Mt j)) ∧
      (∀ W, IsWgen (U + Uᵀ) (col Mt) W ↔ IsW (U + Uᵀ) W) ∧
      (∀ k, ∃ (W : Mat n) (l : Fin n) (ε : ℤ), IsWgen (U + Uᵀ) (col Mt) W ∧ (ε = 1 ∨ ε = -1) ∧
        simple k = ε • (W *ᵥ col Mt l)) :=
  descendEv_sound (F := F.withRep r) hU hd

/-- **Validity of LEVICT for any PD replay.** -/
theorem descendEvR_valid (r : Rep) (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) (F : EvFuel) (fuel : ℕ) :
    descendEvR r F U h₀ fuel ≠ .rejected ∧
      ∀ E h, descendEvR r F U h₀ fuel = .ok E h → ∃ (Mt : Mat n) (σ : Equiv.Perm (Fin n)),
        E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧ ∀ j, col Mt j = col P (σ j) :=
  descendEv_valid hU hV (F.withRep r) fuel

/-- **Termination of LEVICT for any PD replay.** -/
theorem descendEvR_terminates (r : Rep) (hU : ∀ i, U i i = 1) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
    (hF : EvFuelOK F n Z) {fuel : ℕ} (hfuel : 22 * n * (n + 1) * Z + n < fuel) :
    descendEvR r F U h₀ fuel ≠ .outOfFuel :=
  descendEv_terminates hU hZ (evFuelOK_withRep r hF) hfuel

/-- **Event and admission counts of LEVICT for any PD replay** (Theorem LEVICT item 3). -/
theorem descendEvR_counts_le (r : Rep) (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    (descendEvCnt (F.withRep r) U h₀ fuel).1 ≤ 2 ^ 25 * n ^ 3 * Z ∧
      (descendEvCnt (F.withRep r) U h₀ fuel).2 ≤ 2 ^ 28 * n ^ 3 * Z :=
  descendEv_counts_le hU hV hZ hZ1 (admGood_withRep r hF) fuel

/-! ### The worklist replay -/

/-- **Soundness of LEVICT with the worklist replay** (Theorem LEVICT item 2, soundness). -/
theorem descendEvW_sound (hU : ∀ i, U i i = 1) {F : EvFuel} {fuel : ℕ} {E : Mat n} {h : Vec n}
    (hd : descendEvW F U h₀ fuel = .ok E h) :
    (∀ j, 0 < h j) ∧ (∀ j, symA E j j = 2) ∧ (∀ i j, i ≠ j → symA E i j ≤ 0) ∧
    ∃ Mt : Mat n, (Mt.det = 1 ∨ Mt.det = -1) ∧ E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧
      (∀ j, IsRealRoot (U + Uᵀ) (col Mt j)) ∧
      (∀ W, IsWgen (U + Uᵀ) (col Mt) W ↔ IsW (U + Uᵀ) W) ∧
      (∀ k, ∃ (W : Mat n) (l : Fin n) (ε : ℤ), IsWgen (U + Uᵀ) (col Mt) W ∧ (ε = 1 ∨ ε = -1) ∧
        simple k = ε • (W *ᵥ col Mt l)) :=
  descendEvR_sound Rep.work hU hd

/-- **Validity of LEVICT with the worklist replay** (Theorem LEVICT item 2, valid inputs). -/
theorem descendEvW_valid (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) (F : EvFuel) (fuel : ℕ) :
    descendEvW F U h₀ fuel ≠ .rejected ∧
      ∀ E h, descendEvW F U h₀ fuel = .ok E h → ∃ (Mt : Mat n) (σ : Equiv.Perm (Fin n)),
        E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧ ∀ j, col Mt j = col P (σ j) :=
  descendEvR_valid Rep.work hU hV F fuel

/-- **Termination of LEVICT with the worklist replay** (Theorem LEVICT item 1). -/
theorem descendEvW_terminates (hU : ∀ i, U i i = 1) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
    (hF : EvFuelOK F n Z) {fuel : ℕ} (hfuel : 22 * n * (n + 1) * Z + n < fuel) :
    descendEvW F U h₀ fuel ≠ .outOfFuel :=
  descendEvR_terminates Rep.work hU hZ hF hfuel

/-- With the explicit fuels, LEVICT with the worklist replay never runs out of fuel. -/
theorem descendEvW_evFuel (hU : ∀ i, U i i = 1) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) :
    descendEvW (evFuel n Z) U h₀ (outerFuel n Z) ≠ .outOfFuel :=
  descendEvW_terminates hU hZ (evFuel_ok n Z) (by unfold outerFuel; omega)

/-- **Event and admission counts of LEVICT with the worklist replay** (Theorem LEVICT item 3): at most
`2²⁵ n³ Z` events and `2²⁸ n³ Z` admissions on valid inputs. -/
theorem descendEvW_counts_le (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    (descendEvCnt F.work U h₀ fuel).1 ≤ 2 ^ 25 * n ^ 3 * Z ∧ (descendEvCnt F.work U h₀ fuel).2 ≤ 2 ^ 28 * n ^ 3 * Z :=
  descendEvR_counts_le Rep.work hU hV hZ hZ1 hF fuel

/-- **The counter-limited rule with the worklist replay** equals `descendEvW` on valid inputs. -/
theorem descendEvWL_valid (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvLRun F.work U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) =
        (descendEvW F U h₀ fuel, descendEvCnt F.work U h₀ fuel) ∧
      descendEvWL F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) = descendEvW F U h₀ fuel :=
  descendEvL_valid hU hV hZ hZ1 (admGood_withRep Rep.work hF) fuel

/-- On every input the counters of the limited worklist rule stay within their budgets. -/
theorem descendEvWL_cnt_le (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) :
    (descendEvLRun F.work U h₀ fuel Ne Na).2.1 ≤ Ne ∧ (descendEvLRun F.work U h₀ fuel Ne Na).2.2 ≤ Na :=
  descendEvL_cnt_le F.work U h₀ fuel Ne Na

/-- **Polynomial termination with the worklist replay**: more than `2²⁸ n³ Z` admissions per call suffice. -/
theorem descendEvW_terminates_poly (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (hadm : 2 ^ 28 * n ^ 3 * Z < F.adm) {fuel : ℕ}
    (hfuel : 22 * n * (n + 1) * Z + n < fuel) : descendEvW F U h₀ fuel ≠ .outOfFuel :=
  descendEv_terminates_poly hU hV hZ hZ1 (admGood_withRep Rep.work hF) hadm hfuel

/-- With the polynomial fuels, LEVICT with the worklist replay never runs out of fuel on valid inputs. -/
theorem descendEvW_evFuelP (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    (hZ1 : 1 ≤ Z) : descendEvW (evFuelP n Z) U h₀ (outerFuel n Z) ≠ .outOfFuel :=
  descendEvW_terminates_poly hU hV hZ hZ1 (evFuelP_good n Z) (by simp [evFuelP]) (by unfold outerFuel; omega)

end QuiverMutation.SimpleDesc.Evict
