import QuiverMutation.Paper.Time.CapCorrect
import QuiverMutation.Paper.Time.Thm83

/-!
# Remark 8.4, capped variant: the cost

Paper, Remark 8.4: "abandoning every run whose numbers exceed this bound would give `O(n¹⁸λ³)` in total when `S` is
indefinite, and `O(n¹⁹λ³)` in general."

* `Z63_le`: `Z63 n β ≤ 162 n⁴λ`; `capRowBound_le`: one capped row costs `≤ 2·10¹¹·n¹⁷λ³`;
* `runCap_cost_le`: a capped run (steps 1 and 3–6) costs `≤ 3·10¹²·n¹⁸λ³`;
* `algCapConn_cost_indef`: Algorithm 8.1, capped, on a connected quiver with `S` indefinite: `≤ 4·10¹²·n¹⁸λ³`;
* `algCapConn_cost`: on every connected quiver `≤ 7·10¹⁸·n¹⁹λ³`;
* `rem_8_4_capped_time`: `algCapC` decides mutation-acyclicity and costs `≤ 8·10¹⁸·n¹⁹λ³` on every input, and
  `≤ 4·10¹²·n¹⁸λ³` per connected input with `S` indefinite.
-/

namespace QuiverMutation.Paper

open Matrix

variable {m : ℕ}

section

variable {n β : ℕ}

local notation "Λ" => lam n β

/-- **The bit bound of Theorem 6.3 is `O(n⁴λ)`**: `Z63 n β ≤ 162 n⁴λ`. -/
lemma Z63_le (hn : 2 ≤ n) : MB n Λ (Z63 n β) 162 4 1 := by
  have hL := two_le_lam (β := β) hn
  have hn' : MB n Λ n 1 1 0 := MB.nn
  have hsum := MB.addk hn (MB.add' (by omega) (by omega) (MB_sn (n := n) (β := β)) (MB_s (β := β) (by omega))) 2
  have h1 := MB.mul (MB.addk hn hn' 1) hsum
  have h2 := MB.mul (MB.cmul 2 (MB.npow (n := n) (β := β) 2)) h1
  have h3 := MB.addk hn (MB.mul (MB.addk hn (MB.cmul 4 hn') 6) h2) 2
  unfold Z63
  rw [show 2 + (4 * n + 6) * (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) =
    (4 * n + 6) * (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) + 2 by ring]
  exact MB.mono (by omega) (by omega) h3 (by norm_num) (by norm_num) (by norm_num)

/-- **One capped row costs `O(n¹⁷λ³)`** (paper: `O(n⁵Z³) = O(n¹⁷λ³)`). -/
theorem capRowBound_le (hn : 2 ≤ n) : capRowBound n β ≤ 200000000000 * n ^ 17 * Λ ^ 3 := by
  have hL := two_le_lam (β := β) hn
  have hZ := MB_Z (β := β) hn
  have hs := MB_s (β := β) (n := n) (by omega)
  have h63 := Z63_le (β := β) hn
  have hset : MB n Λ (capSetupBill n β) 327 4 1 := by
    have := MB.add' (by omega) (by omega) (MB.mul (MB.npow (n := n) (β := β) 2) (MB.addk hn hs 1))
      (MB.addk hn (MB.cmul 2 h63) 1)
    unfold capSetupBill
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have hin : MB n Λ (Zrow n β + (2 * Z63 n β + 1) + Nat.size n + 3) 358 4 1 := by
    have := MB.addk hn (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) hZ
      (MB.addk hn (MB.cmul 2 h63) 1)) (MB_sn (n := n) (β := β))) 3
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have hcap : MB n Λ (capBound n (Zrow n β) (2 * Z63 n β + 1) (Nat.size β)) (700 * 358 ^ 3 + 12) 17 3 := by
    have := MB.add' (by omega) (by omega) (MB.mul (MB.cmul 700 (MB.npow (n := n) (β := β) 5)) (MB.pow hin 3))
      (MB.mul (MB.cmul 6 (MB.npow (n := n) (β := β) 2)) (MB.addk hn hs 1))
    unfold capBound
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have hchk : MB n Λ (checkBound n (Nat.size β + 1 + 40 * n ^ 4 * Zrow n β ^ 2)) 100000000000 14 2 :=
    checkPart_le hn
  have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) hset hcap) hchk
  show MB n Λ (capRowBound n β) 200000000000 17 3
  unfold capRowBound
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

end

/-! ### Plain arithmetic -/

lemma arith_runCap {k k' L a b : ℕ} (hk' : k' = k + 1) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (ha : a ≤ 2000000000000 * k ^ 15 * L ^ 3) (hb : b ≤ 200000000000 * k ^ 17 * L ^ 3) :
    a + k' * b ≤ 3000000000000 * k ^ 18 * L ^ 3 := by
  subst hk'
  have e1 : k ^ 15 ≤ k ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc a + (k + 1) * b ≤ 2000000000000 * k ^ 18 * L ^ 3 + (2 * k) * (200000000000 * k ^ 17 * L ^ 3) := by
        refine Nat.add_le_add (ha.trans ?_) (Nat.mul_le_mul (by omega) hb)
        gcongr
    _ = 2400000000000 * k ^ 18 * L ^ 3 := by ring
    _ ≤ 3000000000000 * k ^ 18 * L ^ 3 := by gcongr; norm_num

lemma arith_leafCap {k k' L L' x : ℕ} (hk' : k' = k + 1) (hL' : L' ≤ L + 2) (hL : 2 ≤ L) (hk : 1 ≤ k)
    (hx : x ≤ 3000000000000 * k' ^ 18 * L' ^ 3) :
    k * x ≤ 6291456000000000000 * k ^ 19 * L ^ 3 := by
  subst hk'
  have e1 : (k + 1) ^ 18 ≤ 2 ^ 18 * k ^ 18 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 18
  have e2 : L' ^ 3 ≤ 2 ^ 3 * L ^ 3 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 3
  calc k * x ≤ k * (3000000000000 * (2 ^ 18 * k ^ 18) * (2 ^ 3 * L ^ 3)) :=
        Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) e2))
    _ = 6291456000000000000 * k ^ 19 * L ^ 3 := by ring

/-! ### A capped run and Algorithm 8.1, capped -/

/-- The capped rows of a run on `B` cost `≤ capRowBound n (betaB B)`. -/
lemma rowCapC_cost_B {β : ℕ} (hβ1 : 1 ≤ β) {U : Mat (m + 1)} {w : Vec (m + 1)} (hU : IsUnitri U)
    (hUβ : ∀ i j, i ≠ j → |U i j| ≤ β) (hw : ∀ ℓ, w ℓ ≠ 0)
    (hwb : ∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn (m + 1) β ^ (4 * (m + 1) + 6)) :
    (rowCapC U w).cost ≤ capRowBound (m + 1) β :=
  rowCapC_cost hU hw (betaB_le hβ1 (abs_le_of_unitri hU hβ1 hUβ)) hwb

/-- **A capped run costs `O(n¹⁸λ³)`** (`n = m + 1`, connected `B`). -/
theorem runCap_cost_le {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (runCB mulBill rowCapC B).cost ≤ 3000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 := by
  have h : (runCB mulBill rowCapC B).cost ≤
      ndBill mulBill (m + 1) (betaB B) + (m + 2) * capRowBound (m + 1) (betaB B) :=
    runCB_cost monoBill_mulBill rowCapC hb co hm
      (fun _ _ hU hUβ hw hwb => rowCapC_cost_B (one_le_betaB B) hU hUβ hw hwb)
  exact h.trans (arith_runCap (by omega) (by omega) (two_le_lam (by omega)) (ndBill_le (by omega))
    (capRowBound_le (by omega)))

/-- **Algorithm 8.1, capped, costs `O(n¹⁸λ³)` when `S` is indefinite** (connected `B`, `n = m + 1`). -/
theorem algCapConn_cost_indef {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m)
    (hS : Indefinite (Smat B)) :
    (algCB mulBill rowCapC B).cost ≤ 4000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 := by
  have h : (algCB mulBill rowCapC B).cost ≤ psdBill mulBill (m + 1) (Nat.size (betaB B)) +
      (ndBill mulBill (m + 1) (betaB B) + (m + 2) * capRowBound (m + 1) (betaB B)) :=
    algCB_cost_indef monoBill_mulBill rowCapC hb co hm hS
      (fun _ _ hU hUβ hw hwb => rowCapC_cost_B (one_le_betaB B) hU hUβ hw hwb)
  have hL := two_le_lam (β := betaB B) (by omega : 2 ≤ m + 1)
  have h1 : ndBill mulBill (m + 1) (betaB B) + (m + 2) * capRowBound (m + 1) (betaB B) ≤
      3000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 :=
    arith_runCap (by omega) (by omega) hL (ndBill_le (by omega)) (capRowBound_le (by omega))
  have h2 := psdBill_le (β := betaB B) (by omega : 2 ≤ m + 1)
  have e : 392 * (m + 1) ^ 5 * lam (m + 1) (betaB B) ^ 2 ≤
      1000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 := by
    gcongr
    · norm_num
    · omega
    · norm_num
    · omega
    · norm_num
  have e' : 4000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 =
      1000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 +
      3000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 := by ring
  omega

/-- **Algorithm 8.1, capped, costs `O(n¹⁹λ³)`** on every connected quiver (`n = m + 1`). -/
theorem algCapConn_cost {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (algCB mulBill rowCapC B).cost ≤ 7000000000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 := by
  have h : (algCB mulBill rowCapC B).cost ≤ psdBill mulBill (m + 1) (Nat.size (betaB B)) +
      max (ndBill mulBill (m + 1) (betaB B) + (m + 2) * capRowBound (m + 1) (betaB B))
        ((m + 1) * (ndBill mulBill (m + 2) 3 + (m + 3) * capRowBound (m + 2) 3)) :=
    algCB_cost monoBill_mulBill rowCapC hb co hm
      (fun _ _ hU hUβ hw hwb => rowCapC_cost_B (one_le_betaB B) hU hUβ hw hwb)
      (fun _ _ hU hUβ hw hwb => rowCapC_cost_B (by norm_num) hU (fun i j hij => by exact_mod_cast hUβ i j hij)
        hw hwb)
  have hL := two_le_lam (β := betaB B) (by omega : 2 ≤ m + 1)
  have h1 : ndBill mulBill (m + 1) (betaB B) + (m + 2) * capRowBound (m + 1) (betaB B) ≤
      3000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 :=
    arith_runCap (by omega) (by omega) hL (ndBill_le (by omega)) (capRowBound_le (by omega))
  have h2 : ndBill mulBill (m + 2) 3 + (m + 3) * capRowBound (m + 2) 3 ≤
      3000000000000 * (m + 2) ^ 18 * lam (m + 2) 3 ^ 3 :=
    arith_runCap (by omega) (by omega) (two_le_lam (by omega)) (ndBill_le (by omega)) (capRowBound_le (by omega))
  have h3 : (m + 1) * (ndBill mulBill (m + 2) 3 + (m + 3) * capRowBound (m + 2) 3) ≤
      6291456000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 :=
    arith_leafCap (by omega) (lam_leaf_le (β := betaB B) (by omega)) hL (by omega) h2
  have h4 := psdBill_le (β := betaB B) (by omega : 2 ≤ m + 1)
  have e1 : 392 * (m + 1) ^ 5 * lam (m + 1) (betaB B) ^ 2 ≤
      1000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 := by
    gcongr
    · norm_num
    · omega
    · norm_num
    · omega
    · norm_num
  have e2 : 3000000000000 * (m + 1) ^ 18 * lam (m + 1) (betaB B) ^ 3 ≤
      6291456000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 := by
    gcongr
    · norm_num
    · omega
    · norm_num
  have hmax := max_le (h1.trans e2) h3
  have e' : 7000000000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 =
      1000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 +
      6291456000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 +
      708543000000000000 * (m + 1) ^ 19 * lam (m + 1) (betaB B) ^ 3 := by ring
  omega

/-! ### Remark 8.4, capped variant: the whole algorithm -/

/-- **The capped variant costs `O(n¹⁹λ³)`** on every skew-symmetric input with `n ≥ 2` vertices and
`|b_ij| ≤ β`, `β ≥ 1` (each connected component, then the splits). -/
theorem algCapC_cost {n β : ℕ} {B : Mat n} (hn : 2 ≤ n) (hβ : 1 ≤ β) (hB : IsSkew B) (hBβ : ∀ i j, |B i j| ≤ β) :
    (algCapC B).cost ≤ 8000000000000000000 * n ^ 19 * lam n β ^ 3 := by
  have hL := two_le_lam (β := β) hn
  have h := componentsCB_cost (mb := mulBill) rowCapC (N := n) (β := β)
    (g := fun k => 7000000000000000000 * k ^ 19 * lam n β ^ 3)
    (fun a b => superadd_pow _ _ 19 a b (by norm_num))
    (fun k B' hk hs hc hb' => by
      calc (algCB mulBill rowCapC B').cost
          ≤ 7000000000000000000 * (k + 1 + 1) ^ 19 * lam (k + 1 + 1) (betaB B') ^ 3 :=
            algCapConn_cost (m := k + 1) hs hc (by omega)
        _ ≤ 7000000000000000000 * (k + 2) ^ 19 * lam n β ^ 3 := by
            gcongr
            exact lam_mono (by omega) hb')
    n B le_rfl hB (betaB_le hβ hBβ)
  have hsplit := nsplit_le (β := β) hn
  have e4 : 3 * (n ^ 4 * lam n β) ≤ 1000000000000000000 * n ^ 19 * lam n β ^ 3 := by
    have : n ^ 4 * lam n β ≤ n ^ 19 * lam n β ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
        (by calc lam n β = lam n β ^ 1 := (pow_one _).symm
              _ ≤ lam n β ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num))
    calc 3 * (n ^ 4 * lam n β) ≤ 1000000000000000000 * (n ^ 19 * lam n β ^ 3) := by gcongr; norm_num
      _ = 1000000000000000000 * n ^ 19 * lam n β ^ 3 := by ring
  have e5 : 8000000000000000000 * n ^ 19 * lam n β ^ 3 = 7000000000000000000 * n ^ 19 * lam n β ^ 3 +
      1000000000000000000 * n ^ 19 * lam n β ^ 3 := by ring
  have h' : (algCapC B).cost ≤ 7000000000000000000 * n ^ 19 * lam n β ^ 3 + n * splitBill n (Nat.size β) := h
  omega

/-- **Remark 8.4, capped variant (decision and cost)**, schoolbook bill, explicit constants
(`λ = size (n(β + 2))`): the variant `algCapC` of the algorithm of Theorem 1.1 that abandons every descent of
step 6 as soon as a vector entry or a contact exceeds `2^{2Z}` (`Z = Z63 n β`, the bit bound of Theorem 6.3)
(a) decides mutation-acyclicity, and uses `≤ 8·10¹⁸·n¹⁹λ³` bit operations on every input with `n ≥ 2` vertices and
`|b_ij| ≤ β`, `β ≥ 1`;
(b) on a connected input with `S` indefinite, Algorithm 8.1 with abandoning uses `≤ 4·10¹²·n¹⁸λ³`;
(c) each capped row of step 6 costs `≤ 2·10¹¹·n¹⁷λ³` (paper: `O(n⁵Z³) = O(n¹⁷λ³)`). -/
theorem rem_8_4_capped_time :
    (∀ {n β : ℕ} (B : Mat n), 2 ≤ n → 1 ≤ β → IsSkew B → (∀ i j, |B i j| ≤ β) →
      ((algCapC B).val = true ↔ MutationAcyclic B) ∧
        (algCapC B).cost ≤ 8000000000000000000 * n ^ 19 * lam n β ^ 3) ∧
    (∀ {m β : ℕ} (B : Mat (m + 1)), 1 ≤ m → 1 ≤ β → IsSkew B → (∀ i j, |B i j| ≤ β) → IsConnected B →
      Indefinite (Smat B) →
        (algCB mulBill rowCapC B).cost ≤ 4000000000000 * (m + 1) ^ 18 * lam (m + 1) β ^ 3) ∧
    (∀ {k β : ℕ} (U : Mat k) (w : Vec k), 2 ≤ k → IsUnitri U → betaB U ≤ β → (∀ ℓ, w ℓ ≠ 0) →
      (∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn k β ^ (4 * k + 6)) →
        (rowCapC U w).cost ≤ 200000000000 * k ^ 17 * lam k β ^ 3) := by
  refine ⟨fun B hn hβ hB hBβ => ⟨rem_8_4_capped hB, algCapC_cost hn hβ hB hBβ⟩,
    fun {m β} B hm hβ hB hBβ hc hS => ?_,
    fun U w hk hU hβ hw hwb => (rowCapC_cost hU hw hβ hwb).trans (capRowBound_le hk)⟩
  refine (algCapConn_cost_indef hB hc hm hS).trans ?_
  gcongr
  exact lam_mono le_rfl (betaB_le hβ hBβ)

end QuiverMutation.Paper
