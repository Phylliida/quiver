import QuiverMutation.SimpleDesc.EvictBitCostOuter
import QuiverMutation.SimpleDesc.EvictBitsOrcBLarge

/-!
# Local eviction with bit costs: the headline

LEVB2's step-5 oracle with operand bounds (LBITS2: `sortBlockC2B`, `largeCB`, same values and operation counts
`toC_sortBlockC2B`, `toC_largeCB`; operand bounds `≤ 2^(10000·(size s + n²Z²))` at every step-5 call,
`mx_sortBlockC2B`, `mx_largeCB`) as an instrumented oracle `orcWB : OrcB orcW`, and the instrumented budgeted
worklist rule `descendEvWKB := descendEvWKBO orcWB`:
* `descendEvWKB_toC`: `(descendEvWKB …).toC = descendEvWKC …` on every input (LEVB3's costed rule: same value, same
  operation count); `descendEvWKB_val`: the value is `descendEvWK`;
* **`descendEvWKB_bitCost_le`**: on every input with `|U i j| ≤ s`, `|h₀ j| < 2^Z`, `1 ≤ n`, `1 ≤ Z`, at the standard
  fuels and budgets, with schoolbook arithmetic (BCOST's `uBill`), at most `2^90 · n⁴ · Z · (size s + n²Z²)²` bit
  operations.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

lemma oracle_le_VbE (s n Z : ℕ) : 2 ^ (10000 * bitE s n Z) ≤ VbE s n Z :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by norm_num))

/-- **LEVB2's step-5 oracle with operand bounds** (LBITS2) as an instrumented oracle for `orcW`. -/
def orcWB : OrcB orcW where
  sortB := fun c F C b W Cl nb pv hY => EvictSort5.sortBlockC2B c F C b W Cl nb pv hY
  largeB := fun c C b W Cl nb pv => EvictSort5.largeCB c C b W Cl nb pv
  sort_toC := by
    intro n c F C b W Cl nb pv hY
    exact EvictSort5.toC_sortBlockC2B c F C b W Cl nb pv hY
  large_toC := by
    intro n c C b W Cl nb pv
    exact EvictSort5.toC_largeCB c C b W Cl nb pv
  sort_mx := by
    intro n s Z U h₀ F τ c x A b j W pv Cl nb hY hU hs hZ hn hZ1 hR hcp hc hgi hj hB hP hhY hFc hFc' hFpd
    exact le_trans (EvictSort5.mx_sortBlockC2B hU hs hZ hn hZ1 hR hcp hc hgi hj hB hP hhY hFc hFc' hFpd)
      (oracle_le_VbE s n Z)
  large_mx := by
    intro n s Z U h₀ F τ c x A b j W pv Cl nb hU hs hZ hn hZ1 hR hcp hc hgi hj hB hP hFc hFc' hFpd haff
    exact le_trans (EvictSort5.mx_largeCB hU hs hZ hn hZ1 hR hcp hc hgi hj hB hP hFc hFc' hFpd haff)
      (oracle_le_VbE s n Z)

/-- **The budgeted worklist rule with bit costs** (LEVB3's `descendEvWKC`, every tick with its operand bound). -/
def descendEvWKB (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : BC (Res n) :=
  descendEvWKBO orcWB F U h₀ fuel Ne Na Ni

/-- **Same value and operation count as LEVB3's costed rule**, on every input. -/
theorem descendEvWKB_toC (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKB F U h₀ fuel Ne Na Ni).toC = descendEvWKC F U h₀ fuel Ne Na Ni :=
  toC_descendEvWKBO orcWB F U h₀ fuel Ne Na Ni

/-- **The value is the budgeted worklist rule** `descendEvWK` (every input, `AdmGood F n`). -/
theorem descendEvWKB_val {F : EvFuel} (hF : AdmGood F n) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKB F U h₀ fuel Ne Na Ni).val = descendEvWK F U h₀ fuel Ne Na Ni :=
  descendEvWKBO_val orcWB hF U h₀ fuel Ne Na Ni

/-- **Every recorded operand bound is `≤ 2^(65536·(size s + n²Z²))`** at the standard fuels and budgets, on every
input with `|U i j| ≤ s`, `|h₀ j| < 2^Z`. -/
theorem descendEvWKB_mx {s Z : ℕ} {U : Mat n} (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) :
    (descendEvWKB (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
      (4096 * incB n ^ 2 * n ^ 3 * Z)).mx ≤ VbE s n Z := by
  obtain ⟨b1, b2, b3, -⟩ := evBits_budget (s := s) hn hZ1
  have hbv : bitV s n Z ≤ lamE s n Z ^ 5000 := by rw [bitV_eq]; exact lam_pow_mono hn hZ1 (by norm_num)
  exact descendEvWKBO_mx hs hZ hn hZ1 (F := evFuel n Z) (by simp [evFuel]) (admGood_evFuel n Z)
    (by simp [evFuel]) orcWB (outerFuel n Z) (le_trans b1 hbv) (le_trans b2 hbv) (le_trans b3 hbv)

/-- **Bit cost of local eviction with the worklist replay** (`descendEvWK`, `LEVICT-PROOF.md` §8, Corollary 8.2;
BCOST's schoolbook model `uBill`): on every input with `|U i j| ≤ s`, `|h₀ j| < 2^Z`, `1 ≤ n`, `1 ≤ Z` (no unit
diagonal needed: the rule rejects otherwise), at the standard fuels and budgets, at most
`2^90 · n⁴ · Z · (size s + n²Z²)²` bit operations. -/
theorem descendEvWKB_bitCost_le {s Z : ℕ} {U : Mat n} (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) :
    bitCost (descendEvWKB (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
      (4096 * incB n ^ 2 * n ^ 3 * Z)) ≤ 2 ^ 90 * n ^ 4 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 :=
  descendEvWKBO_bitCost_le orcWB hs hZ hn hZ1

end QuiverMutation.SimpleDesc.Evict
