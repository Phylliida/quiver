import QuiverMutation.SimpleDesc.EvictIncTotal
import QuiverMutation.SimpleDesc.EvictRepMain

/-!
# LEVICT with a free PD replay order: Theorem 7.7 (`LEVICT-PROOF.md` §7, §8.3)

LEVICT4b's incidence bound and incidence-limited rule are proved for an arbitrary `F : EvFuel`, hence for every PD
replay `F.rep` (`EvictRep.lean`). Here: the instances for an explicit replay `r` and for the worklist replay
(`F.work`, `pdRepW`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ} {U : Mat n} {h₀ : Vec n} {P : Mat n}

/-- The incidence-limited rule of LEVICT4b with the worklist replay. -/
def descendEvWL3 (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : Res n :=
  descendEvL3 F.work U h₀ fuel Ne Na Ni

/-- **Theorem 7.7 for any PD replay**: the incidences of large continuing folds are `≤ 348 b² n³ Z`. -/
theorem descendEvR_inc_le (r : Rep) (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvInc (F.withRep r) U h₀ fuel ≤ 348 * incB n ^ 2 * n ^ 3 * Z :=
  descendEv_inc_le hU hV hZ hZ1 (admGood_withRep r hF) fuel

/-- **Theorem 7.7 with the worklist replay** (`LEVICT-PROOF.md` §7): on valid inputs the sum of `|J_σ|` over the
continuing large folds of the run is `≤ 348 b² n³ Z`, `b = ⌈log₂ 2n⌉`. -/
theorem descendEvW_inc_le (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvInc F.work U h₀ fuel ≤ 348 * incB n ^ 2 * n ^ 3 * Z :=
  descendEvR_inc_le Rep.work hU hV hZ hZ1 hF fuel

/-- Theorem 7.7 with the worklist replay, exact form. -/
theorem descendEvW_inc_le_exact (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    4 * descendEvInc F.work U h₀ fuel ≤ (826 + 440 * incB n + 46 * incB n ^ 2) * n ^ 3 * Z :=
  descendEv_inc_le_exact hU hV hZ hZ1 (admGood_withRep Rep.work hF) fuel

/-- **The incidence-limited rule with the worklist replay** equals `descendEvW` on valid inputs (§8.3). -/
theorem descendEvWL3_valid (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvL3Run F.work U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) (4096 * incB n ^ 2 * n ^ 3 * Z) =
        (descendEvW F U h₀ fuel, descendEvCnt3 F.work U h₀ fuel) ∧
      descendEvWL3 F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) (4096 * incB n ^ 2 * n ^ 3 * Z) =
        descendEvW F U h₀ fuel :=
  descendEvL3_valid hU hV hZ hZ1 (admGood_withRep Rep.work hF) fuel

/-- On every input the three counters of the incidence-limited worklist rule stay within their budgets. -/
theorem descendEvWL3_cnt_le (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvL3Run F.work U h₀ fuel Ne Na Ni).2.1 ≤ Ne ∧ (descendEvL3Run F.work U h₀ fuel Ne Na Ni).2.2.1 ≤ Na ∧
      (descendEvL3Run F.work U h₀ fuel Ne Na Ni).2.2.2 ≤ Ni :=
  descendEvL3_cnt_le F.work U h₀ fuel Ne Na Ni

end QuiverMutation.SimpleDesc.Evict
