import QuiverMutation.Paper.TimeFast.Transfer
import QuiverMutation.Paper.TimeFast.Step6
import QuiverMutation.Paper.Time.Thm83

/-!
# Remark 8.4, last claim: with fast multiplication, Algorithm 8.1 uses `Õ(n²³λ³)` bit operations

`algMainCB fastBill` is PAPF's costed Algorithm 8.1 (applied to each connected component, step 6 through
`runCheckCB fastBill`) with every multiplication and division charged by the fast bill `fastBill`. With
`λ = lam n β = size (n(β + 2))` and the logarithmic factor `G = ⌊log₂(nλ)⌋ + 1` (`lgF n β`):

* `ndFast_le`: the steps other than the descents cost `≤ 2.32·10¹⁴ n¹⁵λ³G` per run (`tr_ndBill`, PAPF's `ndBill_le`);
* `rowF_le`: one row of step 6 (descent and check) costs `≤ 2.472·10¹¹ n²¹λ³G`;
* `algF_cost_indef`: on a connected quiver with `S` indefinite, `≤ 2.34·10¹⁴ n²²λ³G`;
* `algF_cost`: on every connected quiver (with the `n` leaf runs of step 2), `≤ 2.4·10²² n²³λ³G`;
* `algMainF_cost`, `rem_8_4_fast`: on every quiver with `n ≥ 2` vertices, `≤ 2.5·10²² n²³λ³G`.
-/

namespace QuiverMutation.Paper

open Matrix

/-- The logarithmic factor `⌊log₂(nλ)⌋ + 1` of `Õ` (`λ = lam n β`). -/
def lgF (n β : ℕ) : ℕ := Nat.log 2 (n * lam n β) + 1

lemma one_le_lgF (n β : ℕ) : 1 ≤ lgF n β := by unfold lgF; omega

lemma lgF_mono {k n β' β : ℕ} (hk : k ≤ n) (hβ : β' ≤ β) : lgF k β' ≤ lgF n β := by
  unfold lgF
  have := log_mono (Nat.mul_le_mul hk (lam_mono hk hβ))
  omega

/-- `⌊log₂ Y⌋ + 1 ≤ (e + 1) + k(⌊log₂ x⌋ + 1)` when `Y ≤ 2ᵉ xᵏ`, `k ≥ 1`. -/
lemma log_bound {e k x Y : ℕ} (hk : 1 ≤ k) (hY : Y ≤ 2 ^ e * x ^ k) :
    Nat.log 2 Y + 1 ≤ (e + 1) + k * (Nat.log 2 x + 1) := by
  have h1 := log_mono hY
  have h2 := log_mul_le (2 ^ e) (x ^ k)
  have h3 := log_pow_le x hk
  have h4 : Nat.log 2 (2 ^ e) ≤ e := log_le_of_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (by omega))
  omega

/-- The leaf quivers: `G(n + 1, 3) ≤ 3 G(n, β)`. -/
lemma lgF_leaf {n β : ℕ} (hn : 2 ≤ n) : lgF (n + 1) 3 ≤ 3 * lgF n β := by
  have hL := two_le_lam (β := β) hn
  have h1 := lam_leaf_le (β := β) hn
  have h2 : (n + 1) * lam (n + 1) 3 ≤ 4 * (n * lam n β) := by
    calc (n + 1) * lam (n + 1) 3 ≤ (2 * n) * (2 * lam n β) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (n * lam n β) := by ring
  have h3 : Nat.log 2 (4 * (n * lam n β)) ≤ Nat.log 2 (n * lam n β) + 2 := by
    apply log_le_of_lt_two_pow
    have := lt_two_pow_log (n * lam n β)
    rw [pow_succ] at this
    rw [pow_succ, pow_succ, pow_succ]
    omega
  have h4 := log_mono h2
  unfold lgF
  omega

section

variable {n β : ℕ}

local notation "Λ" => lam n β

/-! ### Steps 1–5 and step 2's test under the fast bill -/

/-- **The steps other than the descents, fast bill**: `ndBill fastBill n β ≤ 2.32·10¹⁴ n¹⁵λ³G`. -/
theorem ndFast_le (hn : 2 ≤ n) : ndBill fastBill n β ≤ 232000000000000 * (n ^ 15 * Λ ^ 3 * lgF n β) := by
  have hL := two_le_lam (β := β) hn
  have h1 := (tr_ndBill n β).le_right (ndBill_le (β := β) hn)
  have hYb : 2000000000000 * n ^ 15 * Λ ^ 3 ≤ 2 ^ 41 * (n * Λ) ^ 15 := by
    have : Λ ^ 3 ≤ Λ ^ 15 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 2000000000000 * n ^ 15 * Λ ^ 3 = 2000000000000 * (n ^ 15 * Λ ^ 3) := by ring
      _ ≤ 2 ^ 41 * (n ^ 15 * Λ ^ 15) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ this)
      _ = 2 ^ 41 * (n * Λ) ^ 15 := by ring
  have hlog := log_bound (by norm_num : 1 ≤ 15) hYb
  have hG : Nat.log 2 (2000000000000 * n ^ 15 * Λ ^ 3) + 2 ≤ 58 * lgF n β := by unfold lgF; omega
  calc ndBill fastBill n β ≤ phiB (2000000000000 * n ^ 15 * Λ ^ 3) := h1
    _ = 2 * (2000000000000 * n ^ 15 * Λ ^ 3) * (Nat.log 2 (2000000000000 * n ^ 15 * Λ ^ 3) + 2) := rfl
    _ ≤ 2 * (2000000000000 * n ^ 15 * Λ ^ 3) * (58 * lgF n β) := Nat.mul_le_mul_left _ hG
    _ = 232000000000000 * (n ^ 15 * Λ ^ 3 * lgF n β) := by ring

/-- **Step 2's semidefiniteness test, fast bill**: `≤ 12544 n⁵λ²G`. -/
theorem psdFast_le (hn : 2 ≤ n) : psdBill fastBill n (Nat.size β) ≤ 12544 * (n ^ 5 * Λ ^ 2 * lgF n β) := by
  have hL := two_le_lam (β := β) hn
  have h1 := (tr_psdBill n (Nat.size β)).le_right (psdBill_le (β := β) hn)
  have hYb : 392 * n ^ 5 * Λ ^ 2 ≤ 2 ^ 9 * (n * Λ) ^ 5 := by
    have : Λ ^ 2 ≤ Λ ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 392 * n ^ 5 * Λ ^ 2 = 392 * (n ^ 5 * Λ ^ 2) := by ring
      _ ≤ 2 ^ 9 * (n ^ 5 * Λ ^ 5) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ this)
      _ = 2 ^ 9 * (n * Λ) ^ 5 := by ring
  have hlog := log_bound (by norm_num : 1 ≤ 5) hYb
  have hG : Nat.log 2 (392 * n ^ 5 * Λ ^ 2) + 2 ≤ 16 * lgF n β := by unfold lgF; omega
  calc psdBill fastBill n (Nat.size β) ≤ phiB (392 * n ^ 5 * Λ ^ 2) := h1
    _ = 2 * (392 * n ^ 5 * Λ ^ 2) * (Nat.log 2 (392 * n ^ 5 * Λ ^ 2) + 2) := rfl
    _ ≤ 2 * (392 * n ^ 5 * Λ ^ 2) * (16 * lgF n β) := Nat.mul_le_mul_left _ hG
    _ = 12544 * (n ^ 5 * Λ ^ 2 * lgF n β) := by ring

end

/-! ### One row of step 6 under the fast bill -/

/-- The bound for one row of step 6 under the fast bill (descent and check, rows of `Zrow n β` bits). -/
def rowF (n β : ℕ) : ℕ :=
  fastDescentBound n (Zrow n β) (Nat.size β) + checkBound n (Nat.size β + 1 + 40 * n ^ 4 * Zrow n β ^ 2)

/-- **One row of step 6, fast bill**: `rowF n β ≤ 2.472·10¹¹ n²¹λ³G` (`Z ≤ 29n⁴λ`: `Zrow_le`; `size β ≤ λ`). -/
theorem rowF_le {n β : ℕ} (hn : 2 ≤ n) : rowF n β ≤ 247200000000 * (n ^ 21 * lam n β ^ 3 * lgF n β) := by
  have hL := two_le_lam (β := β) hn
  have hZ : Zrow n β ≤ 29 * n ^ 4 * lam n β := by
    have := Zrow_le (β := β) hn; rw [mul_assoc]; exact this
  have hs := size_beta_le_lam (β := β) (n := n) (by omega)
  have h1 := fastDescentBound_lam (by omega) (by omega) hZ hs
  have h2 := checkBound_lam (by omega) (by omega) hZ hs
  unfold rowF lgF
  omega

variable {m : ℕ}

/-- **One row of step 6 costs at most `rowF`** under the fast bill (rows of step 6 on a quiver with entries
`≤ β`). -/
theorem runCheckFast_cost_le {β : ℕ} (hβ : 1 ≤ β) {U : Mat (m + 1)} {w : Vec (m + 1)} (hU : IsUnitri U)
    (hUβ : ∀ i j, i ≠ j → |U i j| ≤ β) (hw : ∀ ℓ, w ℓ ≠ 0)
    (hwb : ∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn (m + 1) β ^ (4 * (m + 1) + 6)) :
    (runCheckCB fastBill U w).cost ≤ rowF (m + 1) β := by
  have hUb : ∀ i j, |U i j| ≤ (β : ℤ) := abs_le_of_unitri hU hβ hUβ
  refine (runCheckFast_cost hU hw hUb).trans ?_
  have hZ : Nat.size (hbar w) ≤ Zrow (m + 1) β := Nat.size_le_size (hbar_le_of hwb)
  unfold rowF
  have h1 := fastDescentBound_mono (m + 1) hZ (le_refl (Nat.size β))
  have h2 : Nat.size (hbar w) ^ 2 ≤ Zrow (m + 1) β ^ 2 := Nat.pow_le_pow_left hZ 2
  have h3 := checkBound_mono (m + 1) (show Nat.size β + 1 + 40 * (m + 1) ^ 4 * Nat.size (hbar w) ^ 2 ≤
    Nat.size β + 1 + 40 * (m + 1) ^ 4 * Zrow (m + 1) β ^ 2 by
      have := Nat.mul_le_mul_left (40 * (m + 1) ^ 4) h2; omega)
  omega

/-! ### Plain arithmetic -/

lemma arith_runF {k k' L G a b : ℕ} (hk' : k' = k + 1) (hk : 2 ≤ k)
    (ha : a ≤ 232000000000000 * (k ^ 15 * L ^ 3 * G)) (hb : b ≤ 247200000000 * (k ^ 21 * L ^ 3 * G)) :
    a + k' * b ≤ 233000000000000 * (k ^ 22 * L ^ 3 * G) := by
  subst hk'
  have e1 : k ^ 15 * L ^ 3 * G ≤ k ^ 22 * L ^ 3 * G :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num)))
  have e2 : (k + 1) * b ≤ (2 * k) * (247200000000 * (k ^ 21 * L ^ 3 * G)) := Nat.mul_le_mul (by omega) hb
  have e3 : (2 * k) * (247200000000 * (k ^ 21 * L ^ 3 * G)) = 494400000000 * (k ^ 22 * L ^ 3 * G) := by ring
  omega

lemma arith_leafF {k k' L L' G G' x : ℕ} (hk' : k' = k + 1) (hL' : L' ≤ L + 2) (hL : 2 ≤ L) (hG' : G' ≤ 3 * G)
    (hk : 1 ≤ k) (hx : x ≤ 233000000000000 * (k' ^ 22 * L' ^ 3 * G')) :
    k * x ≤ 23500000000000000000000 * (k ^ 23 * L ^ 3 * G) := by
  subst hk'
  have e1 : (k + 1) ^ 22 ≤ 2 ^ 22 * k ^ 22 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 22
  have e2 : L' ^ 3 ≤ 2 ^ 3 * L ^ 3 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 3
  calc k * x ≤ k * (233000000000000 * ((2 ^ 22 * k ^ 22) * (2 ^ 3 * L ^ 3) * (3 * G))) :=
        Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) hG')))
    _ = 23454547968000000000000 * (k ^ 23 * L ^ 3 * G) := by ring
    _ ≤ 23500000000000000000000 * (k ^ 23 * L ^ 3 * G) := Nat.mul_le_mul_right _ (by norm_num)

/-! ### A run, and Algorithm 8.1 on a connected quiver, fast bill -/

/-- **Cost of a run (steps 1 and 3–6), fast bill**: `ndBill fastBill + (n + 1)·rowF`. -/
theorem runF_cost {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (runCB fastBill (runCheckCB fastBill) B).cost ≤
      ndBill fastBill (m + 1) (betaB B) + (m + 2) * rowF (m + 1) (betaB B) :=
  runCB_cost monoBill_fastBill (runCheckCB fastBill) hb co hm
    (fun _ _ hU hUβ hw hwb => runCheckFast_cost_le (one_le_betaB B) hU hUβ hw hwb)

/-- **A run costs `Õ(n²²λ³)`**, fast bill (`n = m + 1`). -/
theorem runF_cost_le {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (runCB fastBill (runCheckCB fastBill) B).cost ≤
      233000000000000 * ((m + 1) ^ 22 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) :=
  (runF_cost hb co hm).trans (arith_runF (by omega) (by omega) (ndFast_le (by omega)) (rowF_le (by omega)))

/-- **Algorithm 8.1 with fast multiplication costs `Õ(n²²λ³)` when `S` is indefinite** (`n = m + 1`, connected). -/
theorem algF_cost_indef {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m)
    (hS : Indefinite (Smat B)) :
    (algCB fastBill (runCheckCB fastBill) B).cost ≤
      234000000000000 * ((m + 1) ^ 22 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) := by
  have h : (algCB fastBill (runCheckCB fastBill) B).cost ≤ psdBill fastBill (m + 1) (Nat.size (betaB B)) +
      (ndBill fastBill (m + 1) (betaB B) + (m + 2) * rowF (m + 1) (betaB B)) :=
    algCB_cost_indef monoBill_fastBill (runCheckCB fastBill) hb co hm hS
      (fun _ _ hU hUβ hw hwb => runCheckFast_cost_le (one_le_betaB B) hU hUβ hw hwb)
  have h1 := arith_runF (k := m + 1) (k' := m + 2) (by omega) (by omega)
    (ndFast_le (β := betaB B) (by omega : 2 ≤ m + 1)) (rowF_le (β := betaB B) (by omega : 2 ≤ m + 1))
  have h2 := psdFast_le (β := betaB B) (by omega : 2 ≤ m + 1)
  have hL := two_le_lam (β := betaB B) (by omega : 2 ≤ m + 1)
  have e : 12544 * ((m + 1) ^ 5 * lam (m + 1) (betaB B) ^ 2 * lgF (m + 1) (betaB B)) ≤
      1000000000000 * ((m + 1) ^ 22 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) := by
    gcongr
    · norm_num
    · omega
    · norm_num
    · omega
    · norm_num
  omega

/-- **Algorithm 8.1 with fast multiplication costs `Õ(n²³λ³)`** on every connected quiver (`n = m + 1`): if `S` is
semidefinite, the `n` leaf runs on `n + 1` vertices with `β = 3`, `λ' ≤ λ + 2`. -/
theorem algF_cost {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (algCB fastBill (runCheckCB fastBill) B).cost ≤
      24000000000000000000000 * ((m + 1) ^ 23 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) := by
  have h : (algCB fastBill (runCheckCB fastBill) B).cost ≤ psdBill fastBill (m + 1) (Nat.size (betaB B)) +
      max (ndBill fastBill (m + 1) (betaB B) + (m + 2) * rowF (m + 1) (betaB B))
        ((m + 1) * (ndBill fastBill (m + 2) 3 + (m + 3) * rowF (m + 2) 3)) :=
    algCB_cost monoBill_fastBill (runCheckCB fastBill) hb co hm
      (fun _ _ hU hUβ hw hwb => runCheckFast_cost_le (one_le_betaB B) hU hUβ hw hwb)
      (fun _ _ hU hUβ hw hwb => runCheckFast_cost_le (by norm_num) hU
        (fun i j hij => by exact_mod_cast hUβ i j hij) hw hwb)
  have hL := two_le_lam (β := betaB B) (by omega : 2 ≤ m + 1)
  have h1 := arith_runF (k := m + 1) (k' := m + 2) (by omega) (by omega)
    (ndFast_le (β := betaB B) (by omega : 2 ≤ m + 1)) (rowF_le (β := betaB B) (by omega : 2 ≤ m + 1))
  have h2 : ndBill fastBill (m + 2) 3 + (m + 3) * rowF (m + 2) 3 ≤
      233000000000000 * ((m + 2) ^ 22 * lam (m + 2) 3 ^ 3 * lgF (m + 2) 3) :=
    arith_runF (k := m + 2) (k' := m + 3) (by omega) (by omega) (ndFast_le (by omega)) (rowF_le (by omega))
  have h3 : (m + 1) * (ndBill fastBill (m + 2) 3 + (m + 3) * rowF (m + 2) 3) ≤
      23500000000000000000000 * ((m + 1) ^ 23 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) :=
    arith_leafF (by omega) (lam_leaf_le (β := betaB B) (by omega)) hL
      (lgF_leaf (β := betaB B) (by omega)) (by omega) h2
  have h4 := psdFast_le (β := betaB B) (by omega : 2 ≤ m + 1)
  have e1 : 12544 * ((m + 1) ^ 5 * lam (m + 1) (betaB B) ^ 2 * lgF (m + 1) (betaB B)) ≤
      1000000000000 * ((m + 1) ^ 23 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) := by
    gcongr
    · norm_num
    · omega
    · norm_num
    · omega
    · norm_num
  have e2 : 233000000000000 * ((m + 1) ^ 22 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) ≤
      23500000000000000000000 * ((m + 1) ^ 23 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B)) := by
    gcongr
    · norm_num
    · omega
    · norm_num
  have hmax := max_le (h1.trans e2) h3
  omega

/-! ### Every quiver: the components -/

/-- **Remark 8.4, fast multiplication, main bound**: Algorithm 8.1 applied to each connected component, with every
multiplication and division charged by `fastBill`, costs `≤ 2.5·10²² n²³λ³(⌊log₂(nλ)⌋ + 1)` bit operations, for every
skew-symmetric `B` on `n ≥ 2` vertices with `|b_ij| ≤ β`, `β ≥ 1`. -/
theorem algMainF_cost {n β : ℕ} {B : Mat n} (hn : 2 ≤ n) (hβ : 1 ≤ β) (hB : IsSkew B)
    (hBβ : ∀ i j, |B i j| ≤ β) :
    (algMainCB fastBill B).cost ≤ 25000000000000000000000 * (n ^ 23 * lam n β ^ 3 * lgF n β) := by
  have hL := two_le_lam (β := β) hn
  have h := componentsCB_cost (mb := fastBill) (runCheckCB fastBill) (N := n) (β := β)
    (g := fun k => 24000000000000000000000 * k ^ 23 * (lam n β ^ 3 * lgF n β))
    (fun a b => superadd_pow _ _ 23 a b (by norm_num))
    (fun k B' hk hs hc hb' => by
      calc (algCB fastBill (runCheckCB fastBill) B').cost
          ≤ 24000000000000000000000 * ((k + 1 + 1) ^ 23 * lam (k + 1 + 1) (betaB B') ^ 3 *
              lgF (k + 1 + 1) (betaB B')) :=
            algF_cost (m := k + 1) hs hc (by omega)
        _ ≤ 24000000000000000000000 * ((k + 2) ^ 23 * lam n β ^ 3 * lgF n β) := by
            gcongr
            · exact lam_mono (by omega) hb'
            · exact lgF_mono (by omega) hb'
        _ = 24000000000000000000000 * (k + 2) ^ 23 * (lam n β ^ 3 * lgF n β) := by ring)
    n B le_rfl hB (betaB_le hβ hBβ)
  have hsplit := nsplit_le (β := β) hn
  have hG := one_le_lgF n β
  have e4 : 3 * (n ^ 4 * lam n β) ≤ 1000000000000000000000 * (n ^ 23 * lam n β ^ 3 * lgF n β) := by
    have h1 : n ^ 4 ≤ n ^ 23 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : lam n β ≤ lam n β ^ 3 * lgF n β := by
      calc lam n β = lam n β ^ 1 * 1 := by ring
        _ ≤ lam n β ^ 3 * lgF n β := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num)) hG
    calc 3 * (n ^ 4 * lam n β) ≤ 1000000000000000000000 * (n ^ 23 * (lam n β ^ 3 * lgF n β)) :=
          Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul h1 h2)
      _ = 1000000000000000000000 * (n ^ 23 * lam n β ^ 3 * lgF n β) := by ring
  have e5 : 24000000000000000000000 * n ^ 23 * (lam n β ^ 3 * lgF n β) =
      24000000000000000000000 * (n ^ 23 * lam n β ^ 3 * lgF n β) := by ring
  have h' : (algMainCB fastBill B).cost ≤
      24000000000000000000000 * n ^ 23 * (lam n β ^ 3 * lgF n β) + n * splitBill n (Nat.size β) := h
  omega

/-- **Remark 8.4, last claim (fast integer multiplication lowers the bound for the algorithm as stated to
`Õ(n²³λ³)`)**, with explicit constants. Cost model: PAPF's costed Algorithm 8.1 with every multiplication and
division charged by `fastBill a b = (a + b)(⌊log₂(a + b)⌋ + 1)` (Harvey–van der Hoeven, Ann. of Math. 193 (2021)),
`λ = lam n β = size (n(β + 2))`, `G = lgF n β = ⌊log₂(nλ)⌋ + 1`:
(a) for every skew-symmetric `B` on `n ≥ 2` vertices with `|b_ij| ≤ β`, `β ≥ 1`, the algorithm (`algMainCB fastBill`,
Algorithm 8.1 on each connected component, no cap) decides mutation-acyclicity and uses
`≤ 2.5·10²² n²³λ³G` bit operations;
(b) if `B` is connected and `S` is indefinite, Algorithm 8.1 uses `≤ 2.34·10¹⁴ n²²λ³G`;
(c) the steps other than the descents cost `≤ 2.32·10¹⁴ n¹⁵λ³G` per run, and one row of step 6 (descent and check)
`≤ 2.472·10¹¹ n²¹λ³G`. -/
theorem rem_8_4_fast :
    (∀ {n β : ℕ} (B : Mat n), 2 ≤ n → 1 ≤ β → IsSkew B → (∀ i j, |B i j| ≤ β) →
      ((algMainCB fastBill B).val = true ↔ MutationAcyclic B) ∧
      (algMainCB fastBill B).cost ≤
        25000000000000000000000 * n ^ 23 * lam n β ^ 3 * (Nat.log 2 (n * lam n β) + 1)) ∧
    (∀ {m β : ℕ} (B : Mat (m + 1)), 1 ≤ m → 1 ≤ β → IsSkew B → (∀ i j, |B i j| ≤ β) → IsConnected B →
      Indefinite (Smat B) → (algCB fastBill (runCheckCB fastBill) B).cost ≤
        234000000000000 * (m + 1) ^ 22 * lam (m + 1) β ^ 3 * (Nat.log 2 ((m + 1) * lam (m + 1) β) + 1)) ∧
    (∀ {n β : ℕ}, 2 ≤ n →
      ndBill fastBill n β ≤ 232000000000000 * n ^ 15 * lam n β ^ 3 * (Nat.log 2 (n * lam n β) + 1)) ∧
    (∀ {n β : ℕ}, 2 ≤ n →
      rowF n β ≤ 247200000000 * n ^ 21 * lam n β ^ 3 * (Nat.log 2 (n * lam n β) + 1)) := by
  refine ⟨fun {n β} B hn hβ hB hBβ => ⟨algMainCB_val fastBill hB, ?_⟩, fun {m β} B hm hβ hB hBβ hc hS => ?_,
    fun {n β} hn => ?_, fun {n β} hn => ?_⟩
  · have := algMainF_cost hn hβ hB hBβ
    unfold lgF at this
    exact le_of_le_of_eq this (by ring)
  · refine (algF_cost_indef hB hc hm hS).trans ?_
    have hb := betaB_le hβ hBβ
    calc 234000000000000 * ((m + 1) ^ 22 * lam (m + 1) (betaB B) ^ 3 * lgF (m + 1) (betaB B))
        ≤ 234000000000000 * ((m + 1) ^ 22 * lam (m + 1) β ^ 3 * lgF (m + 1) β) := by
          gcongr
          · exact lam_mono le_rfl hb
          · exact lgF_mono le_rfl hb
      _ = _ := by unfold lgF; ring
  · have := ndFast_le (β := β) hn
    unfold lgF at this
    exact le_of_le_of_eq this (by ring)
  · have := rowF_le (β := β) hn
    unfold lgF at this
    exact le_of_le_of_eq this (by ring)

end QuiverMutation.Paper
