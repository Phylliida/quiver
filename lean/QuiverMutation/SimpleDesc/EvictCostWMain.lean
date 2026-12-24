import QuiverMutation.SimpleDesc.EvictCostWBound
import QuiverMutation.SimpleDesc.EvictSmallFinal
import QuiverMutation.SimpleDesc.EvictCostMain

/-!
# LEVB3: local eviction with the worklist replay in `O(n⁴Z)` operations on every input

`LEVICT-PROOF.md` §8, Corollary 8.2, for the rule with the worklist PD replay (LEVB1's `descendEvW`), without a
logarithmic factor.
* `orcW`: LEVB2's refined step-5 oracle (`EvictSort5.sortBlockC2`, `EvictSort5.largeC`, `sort5K2 = 10⁶`) as an `Orc`.
* `descendEvWKC F U h₀ fuel Ne Na Ni`: the costed run (`descendEvWKCO orcW`).
* **`descendEvWKC_val`** (every input, `AdmGood F n`): `(descendEvWKC F U h₀ fuel Ne Na Ni).val = descendEvWK F U h₀ fuel
  Ne Na Ni`; `descendEvWKC_val_std` at the standard fuels.
* **`descendEvWKC_cost_le`** (every input, `1 ≤ n`, `1 ≤ Z`): at the standard fuels (`evFuel n Z`, `outerFuel n Z`,
  budgets `2²⁵n³Z`, `2²⁸n³Z`, `4096 b² n³ Z`) the cost is `≤ 2⁵² n⁴ Z`.
* **`descendEvWK_valid_std`**: on valid inputs `descendEvWK = descendEvW` at the standard fuels (`descendEvWK_valid`).
The logarithm of the large-fold sorts is paid by the incidence budget: `(⌊log₂ n⌋ + 1) · b² ≤ b³ ≤ 16 n`
(`b = incB n = ⌈log₂ 2n⌉`, `incB_cube_le`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- **LEVB2's refined step-5 oracle** as an `Orc`. -/
def orcW : Orc where
  sort := fun c F C b W Cl nb pv hY => EvictSort5.sortBlockC2 c F C b W Cl nb pv hY
  large := fun c C b W Cl nb pv => EvictSort5.largeC c C b W Cl nb pv
  K := EvictSort5.sort5K2
  sort_val := by
    intro n c A b j U hU h₀ Mt hFr x₀ hcp hgi hj W pv Cl nb hB hY hhY F hF
    exact EvictSort5.sortBlockC2_val hU hFr hcp hgi hj hB hhY hF
  sort_cost := by
    intro n c A b j hc hgi hj W pv Cl nb hB F hY
    exact EvictSort5.sortBlockC2_cost_large hc hgi hj hB F hY
  sort_cost_pd := by
    intro n c A b j hc hgi hj W pv Cl nb hB hpd W₀ hW hx hle F hY
    exact EvictSort5.sortBlockC2_cost_pd hc hgi hj hB hpd hW hx hle F hY
  sort_cost_small := by
    intro n c A b j hc hgi hj W pv Cl nb hB hsm W₀ hW hx hle F hY
    exact EvictSort5.sortBlockC2_cost_small hc hgi hj hB hsm hW hx hle F hY
  sort_cost_lev := by
    intro n c A b j hc hgi hj W pv Cl nb hB haff hlev F hY
    exact EvictSort5.sortBlockC2_cost_lev hc hgi hj hB haff hlev F hY
  large_val := by
    intro n c A b j hc hgi hj W pv Cl nb hB haff
    exact EvictSort5.largeC_val hc hgi hj hB haff
  large_cost := by
    intro n c A b j hc hgi hj W pv Cl nb hB haff
    exact EvictSort5.largeC_cost hc hgi hj hB haff

/-- **The budgeted worklist rule, costed** (LEVB2's oracle). -/
def descendEvWKC (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : Costed (Res n) :=
  descendEvWKCO orcW F U h₀ fuel Ne Na Ni

/-- **Value equality on every input**: the costed run computes `descendEvWK`. -/
theorem descendEvWKC_val {F : EvFuel} (hF : AdmGood F n) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKC F U h₀ fuel Ne Na Ni).val = descendEvWK F U h₀ fuel Ne Na Ni :=
  descendEvWKC_valO orcW hF U h₀ fuel Ne Na Ni

/-- **Value equality on every input** at the standard fuels. -/
theorem descendEvWKC_val_std (U : Mat n) (h₀ : Vec n) (Z : ℕ) :
    (descendEvWKC (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
        (4096 * incB n ^ 2 * n ^ 3 * Z)).val =
      descendEvWK (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
        (4096 * incB n ^ 2 * n ^ 3 * Z) :=
  descendEvWKC_val (admGood_evFuel n Z) U h₀ _ _ _ _

/-- **On valid inputs the budgets never fire** at the standard fuels: `descendEvWK = descendEvW`. -/
theorem descendEvWK_valid_std {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) :
    descendEvWK (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
        (4096 * incB n ^ 2 * n ^ 3 * Z) = descendEvW (evFuel n Z) U h₀ (outerFuel n Z) :=
  descendEvWK_valid hU hV hZ hZ1 (admGood_evFuel n Z) _

/-! ### `b³ ≤ 16 n` -/

lemma cube_le_four_pow : ∀ b : ℕ, b ^ 3 ≤ 4 * 2 ^ b
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | b + 5 => by
    have ih := cube_le_four_pow (b + 4)
    have e : 2 * (b + 4) ^ 3 = (b + 5) ^ 3 + (b ^ 3 + 9 * b ^ 2 + 21 * b + 3) := by ring
    have h : (b + 5) ^ 3 ≤ 2 * (b + 4) ^ 3 := by omega
    rw [show 2 ^ (b + 5) = 2 ^ (b + 4) * 2 from pow_succ 2 (b + 4)]; omega

/-- `b = ⌈log₂ 2n⌉` satisfies `b³ ≤ 16 n`. -/
lemma incB_cube_le {n : ℕ} (hn : 1 ≤ n) : incB n ^ 3 ≤ 16 * n := by
  have h1 : 2 ^ (incB n).pred < 2 * n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hb := incB_pos hn
  have h2 : 2 ^ incB n < 4 * n := by
    obtain ⟨k, hk⟩ : ∃ k, incB n = k + 1 := ⟨incB n - 1, by omega⟩
    rw [hk] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]; omega
  have := cube_le_four_pow (incB n)
  omega

/-- `⌊log₂ n⌋ + 1 ≤ ⌈log₂ 2n⌉`. -/
lemma log_succ_le_incB {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ incB n := by
  have : Nat.log 2 (n * 2) = Nat.log 2 n + 1 := Nat.log_mul_base (by norm_num) (by omega)
  rw [← this, incB, mul_comm]
  exact Nat.log_le_clog _ _

/-! ### The cost bound -/

/-- **Every-input cost bound** at the standard fuels: `≤ 2⁵² n⁴ Z` operations (`LEVICT-PROOF.md` Corollary 8.2, worklist
replay; no logarithmic factor). -/
theorem descendEvWKC_cost_le (hn : 1 ≤ n) {Z : ℕ} (hZ : 1 ≤ Z) (U : Mat n) (h₀ : Vec n) :
    (descendEvWKC (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
        (4096 * incB n ^ 2 * n ^ 3 * Z)).cost ≤ 2 ^ 52 * n ^ 4 * Z := by
  have hc := descendEvWKC_costO orcW hn (admGood_evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z)
    (2 ^ 28 * n ^ 3 * Z) (4096 * incB n ^ 2 * n ^ 3 * Z)
  unfold descendEvWKC
  have hK : orcW.K = 1000000 := rfl
  have hlogn : Nat.log 2 n + 1 ≤ n := by
    have := Nat.log_lt_self 2 (show n ≠ 0 by omega); omega
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hp : 0 < n := by omega
  -- the per-iteration cost
  have hXS : XS orcW n ≤ 2 ^ 21 * n ^ 2 := by
    unfold XS; rw [hK]
    have : n * (Nat.log 2 n + 1) ≤ n ^ 2 := by nlinarith
    nlinarith
  have hXe : XendW orcW n (evFuel n Z).work ≤ 2 ^ 24 * n ^ 2 := by
    unfold XendW; rw [hK]
    have hpr : (evFuel n Z).work.prune = n + 1 := rfl
    rw [hpr]
    have : 1000000 * (Nat.log 2 n + 1) * n ≤ 1000000 * n ^ 2 := by nlinarith
    nlinarith
  have hQ : QitW orcW n (evFuel n Z).work ≤ 2 ^ 25 * n ^ 2 := by
    unfold QitW; rw [hK]; nlinarith
  have hF : outerFuel n Z ≤ 64 * (n ^ 2 * Z) := by
    unfold outerFuel; nlinarith
  have hA : AaW orcW n ≤ 2 ^ 23 * n := by unfold AaW; rw [hK]; nlinarith
  have hE : AeW n ≤ 2 ^ 15 * n := by unfold AeW; nlinarith
  -- the incidence term: `(⌊log₂ n⌋ + 1) b² ≤ b³ ≤ 16 n`
  have hb3 := incB_cube_le hn
  have hlb := log_succ_le_incB hn
  have hI : AiW orcW n * (4096 * incB n ^ 2 * n ^ 3 * Z) ≤ 2 ^ 36 * (n ^ 4 * Z) := by
    unfold AiW; rw [hK]
    have h1 : (Nat.log 2 n + 1) * incB n ^ 2 ≤ 16 * n := by
      have : (Nat.log 2 n + 1) * incB n ^ 2 ≤ incB n * incB n ^ 2 := Nat.mul_le_mul_right _ hlb
      have e : incB n * incB n ^ 2 = incB n ^ 3 := by ring
      omega
    calc 1000000 * (Nat.log 2 n + 1) * (4096 * incB n ^ 2 * n ^ 3 * Z)
        = 1000000 * 4096 * ((Nat.log 2 n + 1) * incB n ^ 2) * (n ^ 3 * Z) := by ring
      _ ≤ 1000000 * 4096 * (16 * n) * (n ^ 3 * Z) := by gcongr
      _ = 65536000000 * (n ^ 4 * Z) := by ring
      _ ≤ 2 ^ 36 * (n ^ 4 * Z) := by gcongr; norm_num
  have t1 : outerFuel n Z * QitW orcW n (evFuel n Z).work ≤ 2 ^ 31 * (n ^ 4 * Z) := by
    calc outerFuel n Z * QitW orcW n (evFuel n Z).work ≤ (64 * (n ^ 2 * Z)) * (2 ^ 25 * n ^ 2) :=
          Nat.mul_le_mul hF hQ
      _ = 2 ^ 31 * (n ^ 4 * Z) := by ring
  have t2 : AaW orcW n * (2 ^ 28 * n ^ 3 * Z) ≤ 2 ^ 51 * (n ^ 4 * Z) := by
    calc AaW orcW n * (2 ^ 28 * n ^ 3 * Z) ≤ (2 ^ 23 * n) * (2 ^ 28 * n ^ 3 * Z) := Nat.mul_le_mul_right _ hA
      _ = 2 ^ 51 * (n ^ 4 * Z) := by ring
  have t3 : AeW n * (2 ^ 25 * n ^ 3 * Z) ≤ 2 ^ 40 * (n ^ 4 * Z) := by
    calc AeW n * (2 ^ 25 * n ^ 3 * Z) ≤ (2 ^ 15 * n) * (2 ^ 25 * n ^ 3 * Z) := Nat.mul_le_mul_right _ hE
      _ = 2 ^ 40 * (n ^ 4 * Z) := by ring
  have t4 : 2 * n + 2 + (4 * n ^ 3 + 2 * n ^ 2) ≤ 16 * (n ^ 4 * Z) := by
    have a1 : n ^ 1 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have a2 : n ^ 0 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have a3 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have a4 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have h4 : n ^ 4 ≤ n ^ 4 * Z := Nat.le_mul_of_pos_right _ (by omega)
    simp only [pow_one, pow_zero] at a1 a2
    omega
  have e : 2 ^ 52 * n ^ 4 * Z = 2 ^ 52 * (n ^ 4 * Z) := by ring
  rw [e]
  omega

end QuiverMutation.SimpleDesc.Evict
