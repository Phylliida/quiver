import QuiverMutation.Paper.Time.CostArith
import QuiverMutation.Paper.Time.CostGen
import QuiverMutation.Paper.TimeD.Step6

/-!
# Theorem 8.3: the cost of a run (schoolbook bill)

* `rowBound n β`: the bound for one row of step 6 (PAPG's `runCheckC_cost` at rows of `Zrow n β` bits);
* `rowBound_le`: `rowBound n β ≤ C n²⁵λ⁴`;
* `runC_cost`: a run of steps 1 and 3–6 costs at most `ndBill + (n + 1)·rowBound`, hence `O(n²⁶λ⁴)`
  (`runC_cost_le`);
* `psdBill_le` (step 2's test, `O(n⁵λ²)`), `lam_leaf_le` (`λ' ≤ λ + 2` for the leaf quivers);
* `algC_cost_indef`: Algorithm 8.1 on a connected quiver with `S` indefinite costs `≤ 5·10¹²·n²⁶λ⁴`;
* `algC_cost`: Algorithm 8.1 on every connected quiver costs `≤ 5·10²¹·n²⁷λ⁴`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {m : ℕ}

/-- The bound for one row of step 6 (the descent of Algorithm 5.2 and the check). -/
def rowBound (n β : ℕ) : ℕ :=
  descentBound n (Zrow n β) (Nat.size β) + checkBound n (Nat.size β + 1 + 40 * n ^ 4 * Zrow n β ^ 2)

lemma hbar_le_of {n : ℕ} {w : Vec n} {X : ℕ} (h : ∀ ℓ, (w ℓ).natAbs ≤ X) : hbar w ≤ X :=
  Finset.sup_le fun ℓ _ => h ℓ

/-- **One row of step 6 costs at most `rowBound`** (rows of step 6 on a quiver with entries `≤ β`). -/
theorem runCheckC_cost_le {β : ℕ} (hβ : 1 ≤ β) {U : Mat (m + 1)} {w : Vec (m + 1)} (hU : IsUnitri U)
    (hUβ : ∀ i j, i ≠ j → |U i j| ≤ β) (hw : ∀ ℓ, w ℓ ≠ 0)
    (hwb : ∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn (m + 1) β ^ (4 * (m + 1) + 6)) :
    (runCheckCB mulBill U w).cost ≤ rowBound (m + 1) β := by
  rw [runCheckCB_mulBill]
  have hUb : ∀ i j, |U i j| ≤ (β : ℤ) := abs_le_of_unitri hU hβ hUβ
  refine (runCheckC_cost hU hw hUb).trans ?_
  have hZ : Nat.size (hbar w) ≤ Zrow (m + 1) β := Nat.size_le_size (hbar_le_of hwb)
  unfold rowBound descentBound
  have h1 : Nat.size (hbar w) ^ 4 ≤ Zrow (m + 1) β ^ 4 := Nat.pow_le_pow_left hZ 4
  have h2 : Nat.size (hbar w) ^ 2 ≤ Zrow (m + 1) β ^ 2 := Nat.pow_le_pow_left hZ 2
  have h3 := checkBound_mono (m + 1) (show Nat.size β + 1 + 40 * (m + 1) ^ 4 * Nat.size (hbar w) ^ 2 ≤
    Nat.size β + 1 + 40 * (m + 1) ^ 4 * Zrow (m + 1) β ^ 2 by
      have := Nat.mul_le_mul_left (40 * (m + 1) ^ 4) h2; omega)
  have h4 := Nat.mul_le_mul_left (70000 * (m + 1) ^ 9) h1
  have h5 := Nat.mul_le_mul_right (Nat.size β + 1) (Nat.mul_le_mul_left (1700 * (m + 1) ^ 5) h2)
  omega

section

variable {n β : ℕ}

local notation "Λ" => lam n β

/-- **The check of step 6 costs `O(n¹⁴λ²)`** (on `V` with entries of `size β + 1 + 40n⁴Z²` bits). -/
theorem checkPart_le (hn : 2 ≤ n) :
    checkBound n (Nat.size β + 1 + 40 * n ^ 4 * Zrow n β ^ 2) ≤ 100000000000 * n ^ 14 * Λ ^ 2 := by
  have hL := two_le_lam (β := β) hn
  have hZ := MB_Z (β := β) hn
  have hs := MB_s (β := β) (n := n) (by omega)
  have hK := MB.add' (by omega) (by omega) (MB.addk hn hs 1)
    (MB.mul (MB.cmul 40 (MB.npow (n := n) (β := β) 4)) (MB.pow hZ 2))
  have hn' : MB n Λ n 1 1 0 := MB.nn
  have c1 := MB.mul hn' (MB.mul hn' (MB.addk hn (MB.cmul 2 hK) 1))
  have c2 := MB.mul hn' (MB.mul hn' (MB.addk hn hK 2))
  have c3 := MB.mul (MB.npow (n := n) (β := β) 3) (MB.addk hn (MB_sn (n := n) (β := β)) 1)
  have c4 := MB.mul hn' (MB.mul hn' (MB.addk hn hK 3))
  have c5 := MB.mul hn' (MB.mul hn' (MB.const (n := n) (L := Λ) 5))
  -- the pivot term
  have he : MB n Λ (2 * (Plane.Bit.ratW n 2 + 1)) 20 2 0 := by
    have h1 : 2 * (Plane.Bit.ratW n 2 + 1) = 2 * (n * n) + 6 * n + 6 := by
      unfold Plane.Bit.ratW Plane.Bit.detW; ring
    rw [h1]
    have := MB.addk hn (MB.add' (by omega) (by omega) (MB.cmul 2 (MB.mul hn' hn')) (MB.cmul 6 hn')) 6
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have hq : MB n Λ (4 * (2 * (Plane.Bit.ratW n 2 + 1) + 2) + n) 90 2 0 := by
    have := MB.add' (by omega) (by omega) (MB.cmul 4 (MB.addk hn he 2)) hn'
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have hpiv : MB n Λ (Plane.Bit.pivotBill n (2 * (Plane.Bit.ratW n 2 + 1))) (256 * 3 ^ 4 * 90 ^ 3) 10 0 := by
    have := MB.mul (MB.cmul 256 (MB.pow (MB.addk hn hn' 2) 4)) (MB.pow hq 3)
    unfold Plane.Bit.pivotBill
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have c6 := MB.mul hn' hpiv
  have hcheck : MB n Λ (checkBound n (Nat.size β + 1 + 40 * n ^ 4 * Zrow n β ^ 2)) 100000000000 14 2 := by
    have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
      (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) c1 c2) c3) c4) c5) c6
    unfold checkBound
    exact MB.mono (by omega) (by omega) (MB.le (le_of_eq (by ring)) this) (by norm_num) (by norm_num) (by norm_num)
  exact hcheck

/-- **One row of step 6 costs `O(n²⁵λ⁴)`** (paper: `O(n⁹Z⁴) = O(n²⁵λ⁴)`). -/
theorem rowBound_le (hn : 2 ≤ n) : rowBound n β ≤ 1000000000000 * n ^ 25 * Λ ^ 4 := by
  have hL := two_le_lam (β := β) hn
  have hZ := MB_Z (β := β) hn
  have hs := MB_s (β := β) (n := n) (by omega)
  have d1 := MB.mul (MB.cmul 70000 (MB.npow (n := n) (β := β) 9)) (MB.pow hZ 4)
  have d2 := MB.mul (MB.mul (MB.cmul 1700 (MB.npow (n := n) (β := β) 5)) (MB.pow hZ 2)) (MB.addk hn hs 1)
  have hcheck := checkPart_le (β := β) hn
  have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) d1 d2) hcheck
  show MB n Λ (rowBound n β) 1000000000000 25 4
  unfold rowBound descentBound
  exact MB.mono (by omega) (by omega) (MB.le (le_of_eq (by ring)) this)
    (by norm_num) (by norm_num) (by norm_num)

end

/-! ### Plain arithmetic -/

lemma arith_run {k k' L a b : ℕ} (hk' : k' = k + 1) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (ha : a ≤ 2000000000000 * k ^ 15 * L ^ 3)
    (hb : b ≤ 1000000000000 * k ^ 25 * L ^ 4) : a + k' * b ≤ 4000000000000 * k ^ 26 * L ^ 4 := by
  subst hk'
  have e1 : k ^ 15 * L ^ 3 ≤ k ^ 26 * L ^ 4 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num)) (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc a + (k + 1) * b ≤ 2000000000000 * (k ^ 26 * L ^ 4) + (2 * k) * (1000000000000 * k ^ 25 * L ^ 4) := by
        refine Nat.add_le_add (ha.trans ?_) (Nat.mul_le_mul (by omega) hb)
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ e1
    _ = 4000000000000 * k ^ 26 * L ^ 4 := by ring

lemma arith_leaf {k k' L L' x : ℕ} (hk' : k' = k + 1) (hL' : L' ≤ L + 2) (hL : 2 ≤ L) (hk : 1 ≤ k)
    (hx : x ≤ 4000000000000 * k' ^ 26 * L' ^ 4) :
    k * x ≤ 4294967296000000000000 * k ^ 27 * L ^ 4 := by
  subst hk'
  have e1 : (k + 1) ^ 26 ≤ 2 ^ 26 * k ^ 26 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 26
  have e2 : L' ^ 4 ≤ 2 ^ 4 * L ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 4
  calc k * x ≤ k * (4000000000000 * (2 ^ 26 * k ^ 26) * (2 ^ 4 * L ^ 4)) :=
        Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) e2))
    _ = 4294967296000000000000 * k ^ 27 * L ^ 4 := by ring

/-- `size (4x) ≤ size x + 2`. -/
lemma size_four_mul_le (x : ℕ) : Nat.size (4 * x) ≤ Nat.size x + 2 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self x
  rw [pow_add]; omega

/-- **`λ` of the leaf quivers**: `λ(n + 1, 3) ≤ λ(n, β) + 2` (paper: `log₂(5(n + 1)) ≤ λ + 2`). -/
lemma lam_leaf_le {n β : ℕ} (hn : 2 ≤ n) : lam (n + 1) 3 ≤ lam n β + 2 := by
  unfold lam
  refine (Nat.size_le_size (show (n + 1) * (3 + 2) ≤ 4 * (n * (β + 2)) by nlinarith)).trans ?_
  exact size_four_mul_le _

lemma lam_mono {n n' β β' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') : lam n β ≤ lam n' β' :=
  Nat.size_le_size (Nat.mul_le_mul hn (by omega))

/-! ### A run, schoolbook bill -/

/-- **Cost of a run (steps 1 and 3–6)**: `ndBill + (n + 1)·rowBound`. -/
theorem runC_cost {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (runCB mulBill (runCheckCB mulBill) B).cost ≤
      ndBill mulBill (m + 1) (betaB B) + (m + 2) * rowBound (m + 1) (betaB B) :=
  runCB_cost monoBill_mulBill (runCheckCB mulBill) hb co hm
    (fun _ _ hU hUβ hw hwb => runCheckC_cost_le (one_le_betaB B) hU hUβ hw hwb)

/-- **A run costs `O(n²⁶λ⁴)`** (`n = m + 1`). -/
theorem runC_cost_le {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (runCB mulBill (runCheckCB mulBill) B).cost ≤ 4000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 :=
  (runC_cost hb co hm).trans (arith_run (by omega) (by omega) (two_le_lam (by omega)) (ndBill_le (by omega))
    (rowBound_le (by omega)))

/-! ### Step 2 and Algorithm 8.1 on a connected quiver, schoolbook bill -/

/-- **The semidefiniteness test of step 2 costs `O(n⁵λ²)`.** -/
theorem psdBill_le {n β : ℕ} (hn : 2 ≤ n) : psdBill mulBill n (Nat.size β) ≤ 392 * n ^ 5 * lam n β ^ 2 := by
  have hx := MB.addk hn (MB_s (n := n) (β := β) (by omega)) 2
  exact MB_elim hn hx le_rfl

/-- **Algorithm 8.1 costs `O(n²⁶λ⁴)` when `S` is indefinite** (`n = m + 1`, connected `B`). -/
theorem algC_cost_indef {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m)
    (hS : Indefinite (Smat B)) :
    (algC B).cost ≤ 5000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 := by
  have h : (algC B).cost ≤ psdBill mulBill (m + 1) (Nat.size (betaB B)) +
      (ndBill mulBill (m + 1) (betaB B) + (m + 2) * rowBound (m + 1) (betaB B)) :=
    algCB_cost_indef monoBill_mulBill (runCheckCB mulBill) hb co hm hS
      (fun _ _ hU hUβ hw hwb => runCheckC_cost_le (one_le_betaB B) hU hUβ hw hwb)
  have hL := two_le_lam (β := betaB B) (by omega : 2 ≤ m + 1)
  have h1 : ndBill mulBill (m + 1) (betaB B) + (m + 2) * rowBound (m + 1) (betaB B) ≤
      4000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 :=
    arith_run (by omega) (by omega) hL (ndBill_le (by omega)) (rowBound_le (by omega))
  have h2 := psdBill_le (β := betaB B) (by omega : 2 ≤ m + 1)
  have e : 392 * (m + 1) ^ 5 * lam (m + 1) (betaB B) ^ 2 ≤
      1000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 := by
    gcongr
    · norm_num
    · omega
    · norm_num
    · omega
    · norm_num
  have e' : 5000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 =
      1000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 +
      4000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 := by ring
  omega

/-- **Algorithm 8.1 costs `O(n²⁷λ⁴)`** on every connected quiver (`n = m + 1`): if `S` is semidefinite, the `n` leaf
runs on `n + 1` vertices with `β = 3`, `λ' ≤ λ + 2`. -/
theorem algC_cost {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) :
    (algC B).cost ≤ 5000000000000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 := by
  have h : (algC B).cost ≤ psdBill mulBill (m + 1) (Nat.size (betaB B)) +
      max (ndBill mulBill (m + 1) (betaB B) + (m + 2) * rowBound (m + 1) (betaB B))
        ((m + 1) * (ndBill mulBill (m + 2) 3 + (m + 3) * rowBound (m + 2) 3)) :=
    algCB_cost monoBill_mulBill (runCheckCB mulBill) hb co hm
      (fun _ _ hU hUβ hw hwb => runCheckC_cost_le (one_le_betaB B) hU hUβ hw hwb)
      (fun _ _ hU hUβ hw hwb => runCheckC_cost_le (by norm_num) hU (fun i j hij => by exact_mod_cast hUβ i j hij)
        hw hwb)
  have hL := two_le_lam (β := betaB B) (by omega : 2 ≤ m + 1)
  have h1 : ndBill mulBill (m + 1) (betaB B) + (m + 2) * rowBound (m + 1) (betaB B) ≤
      4000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 :=
    arith_run (by omega) (by omega) hL (ndBill_le (by omega)) (rowBound_le (by omega))
  have h2 : ndBill mulBill (m + 2) 3 + (m + 3) * rowBound (m + 2) 3 ≤
      4000000000000 * (m + 2) ^ 26 * lam (m + 2) 3 ^ 4 :=
    arith_run (by omega) (by omega) (two_le_lam (by omega)) (ndBill_le (by omega)) (rowBound_le (by omega))
  have h3 : (m + 1) * (ndBill mulBill (m + 2) 3 + (m + 3) * rowBound (m + 2) 3) ≤
      4294967296000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 :=
    arith_leaf (by omega) (lam_leaf_le (β := betaB B) (by omega)) hL (by omega) h2
  have h4 := psdBill_le (β := betaB B) (by omega : 2 ≤ m + 1)
  have e1 : 392 * (m + 1) ^ 5 * lam (m + 1) (betaB B) ^ 2 ≤
      1000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 := by
    gcongr
    · norm_num
    · omega
    · norm_num
    · omega
    · norm_num
  have e2 : 4000000000000 * (m + 1) ^ 26 * lam (m + 1) (betaB B) ^ 4 ≤
      4294967296000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 := by
    gcongr
    · norm_num
    · omega
    · norm_num
  have hmax := max_le (h1.trans e2) h3
  have e' : 5000000000000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 =
      1000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 +
      4294967296000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 +
      705032703000000000000 * (m + 1) ^ 27 * lam (m + 1) (betaB B) ^ 4 := by ring
  omega

end QuiverMutation.Paper
