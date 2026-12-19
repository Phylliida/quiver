import QuiverMutation.Paper.Time.CostMain

/-!
# Theorem 8.3 (running time) and the bit bound of Theorem 1.1

Bit operations are counted by the schoolbook bill `mulBill` (multiplying an `a`-bit by a `b`-bit integer costs
`ab`); `λ = lam n β = size (n(β + 2))` (`= ⌊log₂ (n(β + 2))⌋ + 1`).

* `algMainC_cost`: Algorithm 8.1 on each connected component costs `≤ 6·10²¹·n²⁷λ⁴` on every skew-symmetric input
  with `n ≥ 2` vertices and entries `|b_ij| ≤ β`, `β ≥ 1`;
* `algMainC_cost_N`: hence `cost² ≤ (96·10²¹)²·N³⁵` (`O(N^{17.5})`), `N = n²·size (β + 2)` the input size;
* `thm_8_3`: the above, `≤ 5·10¹²·n²⁶λ⁴` for Algorithm 8.1 on a connected quiver with `S` indefinite, and the
  decomposition of a run: steps 1 and 3–5 cost `ndBill ≤ 2·10¹²·n¹⁵λ³`, each of the `n + 1` rows of step 6 costs
  `rowBound ≤ 10¹²·n²⁵λ⁴`;
* `thm_1_1_time`: Theorem 1.1 — `algMainC` decides mutation-acyclicity and costs `≤ 6·10²¹·n²⁷λ⁴`.
-/

namespace QuiverMutation.Paper

open Matrix

/-- `betaB B ≤ β` when `β ≥ 1` bounds the entries. -/
lemma betaB_le {n β : ℕ} {B : Mat n} (hβ : 1 ≤ β) (h : ∀ i j, |B i j| ≤ β) : betaB B ≤ β := by
  unfold betaB
  refine max_le hβ (Finset.sup_le fun p _ => ?_)
  have := h p.1 p.2
  rw [abs_le] at this
  omega

/-- The bounds `g k = C kᵖ L` (`p ≥ 1`) are superadditive. -/
lemma superadd_pow (C L p a b : ℕ) (hp : p ≠ 0) : C * a ^ p * L + C * b ^ p * L ≤ C * (a + b) ^ p * L := by
  have := pow_add_pow_le (Nat.zero_le a) (Nat.zero_le b) hp
  have := Nat.mul_le_mul_right L (Nat.mul_le_mul_left C this)
  calc C * a ^ p * L + C * b ^ p * L = C * (a ^ p + b ^ p) * L := by ring
    _ ≤ C * (a + b) ^ p * L := this

/-- The component splits cost `n·splitBill n (size β) ≤ 3n⁴λ`. -/
lemma nsplit_le {n β : ℕ} (hn : 2 ≤ n) : n * splitBill n (Nat.size β) ≤ 3 * (n ^ 4 * lam n β) := by
  have hL := two_le_lam (β := β) hn
  have hs : Nat.size β ≤ lam n β := size_beta_le_lam (by omega)
  unfold splitBill
  have e1 : n ^ 4 ≤ n ^ 4 * lam n β := Nat.le_mul_of_pos_right _ (by omega)
  have e2 : n * (2 * n ^ 2 * (Nat.size β + 1)) ≤ 2 * (n ^ 4 * lam n β) := by
    calc n * (2 * n ^ 2 * (Nat.size β + 1)) ≤ n * (2 * n ^ 2 * (2 * lam n β)) := by gcongr; omega
      _ = (4 * n ^ 3) * lam n β := by ring
      _ ≤ (2 * n ^ 4) * lam n β := by
          have : 4 * n ^ 3 ≤ 2 * n ^ 4 := by
            calc 4 * n ^ 3 = 2 * (2 * n ^ 3) := by ring
              _ ≤ 2 * (n * n ^ 3) := by gcongr
              _ = 2 * n ^ 4 := by ring
          exact Nat.mul_le_mul_right _ this
      _ = 2 * (n ^ 4 * lam n β) := by ring
  have e3 : n * (n ^ 3 + 2 * n ^ 2 * (Nat.size β + 1)) = n ^ 4 + n * (2 * n ^ 2 * (Nat.size β + 1)) := by ring
  omega

/-- **Theorem 8.3, main bound**: Algorithm 8.1 applied to each connected component costs `≤ 6·10²¹·n²⁷λ⁴` bit
operations, for every skew-symmetric `B` on `n ≥ 2` vertices with `|b_ij| ≤ β`, `β ≥ 1`. -/
theorem algMainC_cost {n β : ℕ} {B : Mat n} (hn : 2 ≤ n) (hβ : 1 ≤ β) (hB : IsSkew B) (hBβ : ∀ i j, |B i j| ≤ β) :
    (algMainC B).cost ≤ 6000000000000000000000 * n ^ 27 * lam n β ^ 4 := by
  have hL := two_le_lam (β := β) hn
  have h := componentsCB_cost (mb := mulBill) (runCheckCB mulBill) (N := n) (β := β)
    (g := fun k => 5000000000000000000000 * k ^ 27 * lam n β ^ 4)
    (fun a b => superadd_pow _ _ 27 a b (by norm_num))
    (fun k B' hk hs hc hb' => by
      calc (algCB mulBill (runCheckCB mulBill) B').cost
          ≤ 5000000000000000000000 * (k + 1 + 1) ^ 27 * lam (k + 1 + 1) (betaB B') ^ 4 :=
            algC_cost (m := k + 1) hs hc (by omega)
        _ ≤ 5000000000000000000000 * (k + 2) ^ 27 * lam n β ^ 4 := by
            gcongr
            exact lam_mono (by omega) hb')
    n B le_rfl hB (betaB_le hβ hBβ)
  have hsplit := nsplit_le (β := β) hn
  have e4 : 3 * (n ^ 4 * lam n β) ≤ 1000000000000000000000 * n ^ 27 * lam n β ^ 4 := by
    have : n ^ 4 * lam n β ≤ n ^ 27 * lam n β ^ 4 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
        (by calc lam n β = lam n β ^ 1 := (pow_one _).symm
              _ ≤ lam n β ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num))
    calc 3 * (n ^ 4 * lam n β) ≤ 1000000000000000000000 * (n ^ 27 * lam n β ^ 4) := by gcongr; norm_num
      _ = 1000000000000000000000 * n ^ 27 * lam n β ^ 4 := by ring
  have e5 : 6000000000000000000000 * n ^ 27 * lam n β ^ 4 = 5000000000000000000000 * n ^ 27 * lam n β ^ 4 +
      1000000000000000000000 * n ^ 27 * lam n β ^ 4 := by ring
  have h' : (algMainC B).cost ≤ 5000000000000000000000 * n ^ 27 * lam n β ^ 4 + n * splitBill n (Nat.size β) := h
  omega

/-- The input size `N = n²·size (β + 2)` (paper: `N = n² log₂ (β + 2)`). -/
def inputBits (n β : ℕ) : ℕ := n ^ 2 * Nat.size (β + 2)

lemma lam_le_two_inputBits {n β : ℕ} (hn : 1 ≤ n) : lam n β ≤ 2 * inputBits n β := by
  unfold lam inputBits
  have h1 := size_mul_le2 n (β + 2)
  have h2 : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have h3 : n ≤ n ^ 2 := by nlinarith
  have h4 : 1 ≤ Nat.size (β + 2) := Nat.size_pos.2 (by omega)
  have h5 : n ^ 2 ≤ n ^ 2 * Nat.size (β + 2) := Nat.le_mul_of_pos_right _ h4
  have h6 : Nat.size (β + 2) ≤ n ^ 2 * Nat.size (β + 2) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- **Theorem 8.3, in the input size**: `cost ≤ 96·10²¹·N^{17.5}`, i.e. `cost² ≤ (96·10²¹)²·N³⁵`. -/
theorem algMainC_cost_N {n β : ℕ} {B : Mat n} (hn : 2 ≤ n) (hβ : 1 ≤ β) (hB : IsSkew B)
    (hBβ : ∀ i j, |B i j| ≤ β) :
    (algMainC B).cost ^ 2 ≤ 96000000000000000000000 ^ 2 * inputBits n β ^ 35 := by
  have h := algMainC_cost hn hβ hB hBβ
  have hN : n ^ 2 ≤ inputBits n β := Nat.le_mul_of_pos_right _ (Nat.size_pos.2 (by omega))
  have hL := lam_le_two_inputBits (β := β) (by omega : 1 ≤ n)
  calc (algMainC B).cost ^ 2 ≤ (6000000000000000000000 * n ^ 27 * lam n β ^ 4) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 6000000000000000000000 ^ 2 * (n ^ 2) ^ 27 * (lam n β ^ 8) := by ring
    _ ≤ 6000000000000000000000 ^ 2 * inputBits n β ^ 27 * ((2 * inputBits n β) ^ 8) := by gcongr
    _ = 96000000000000000000000 ^ 2 * inputBits n β ^ 35 := by ring

/-- **Theorem 8.3 (running time)**, schoolbook bill, explicit constants (`λ = size (n(β + 2))`):
(a) on every skew-symmetric input with `n ≥ 2` vertices and `|b_ij| ≤ β`, `β ≥ 1`, Algorithm 8.1 applied to each
connected component (`algMainC`) uses `≤ 6·10²¹·n²⁷λ⁴` bit operations, hence `cost² ≤ (96·10²¹)²·N³⁵`
(`O(N^{17.5})`, `N = n²·size (β + 2)`);
(b) if the input is connected and `S` is indefinite, Algorithm 8.1 (`algC`) uses `≤ 5·10¹²·n²⁶λ⁴`;
(c) a run (steps 1 and 3–6) on a connected input costs at most `ndBill + (n + 1)·rowBound`, where the steps other
than the descents cost `ndBill ≤ 2·10¹²·n¹⁵λ³` and each row of step 6 (descent and check) `rowBound ≤ 10¹²·n²⁵λ⁴`. -/
theorem thm_8_3 :
    (∀ {n β : ℕ} (B : Mat n), 2 ≤ n → 1 ≤ β → IsSkew B → (∀ i j, |B i j| ≤ β) →
      (algMainC B).cost ≤ 6000000000000000000000 * n ^ 27 * lam n β ^ 4 ∧
      (algMainC B).cost ^ 2 ≤ 96000000000000000000000 ^ 2 * inputBits n β ^ 35) ∧
    (∀ {m β : ℕ} (B : Mat (m + 1)), 1 ≤ m → 1 ≤ β → IsSkew B → (∀ i j, |B i j| ≤ β) → IsConnected B →
      Indefinite (Smat B) → (algC B).cost ≤ 5000000000000 * (m + 1) ^ 26 * lam (m + 1) β ^ 4) ∧
    (∀ {m : ℕ} (B : Mat (m + 1)), 1 ≤ m → IsSkew B → IsConnected B →
      (runCB mulBill (runCheckCB mulBill) B).cost ≤
        ndBill mulBill (m + 1) (betaB B) + (m + 2) * rowBound (m + 1) (betaB B)) ∧
    (∀ {n β : ℕ}, 2 ≤ n → ndBill mulBill n β ≤ 2000000000000 * n ^ 15 * lam n β ^ 3) ∧
    (∀ {n β : ℕ}, 2 ≤ n → rowBound n β ≤ 1000000000000 * n ^ 25 * lam n β ^ 4) := by
  refine ⟨fun B hn hβ hB hBβ => ⟨algMainC_cost hn hβ hB hBβ, algMainC_cost_N hn hβ hB hBβ⟩,
    fun {m β} B hm hβ hB hBβ hc hS => ?_, fun B hm hB hc => runC_cost hB hc hm,
    fun hn => ndBill_le hn, fun hn => rowBound_le hn⟩
  refine (algC_cost_indef hB hc hm hS).trans ?_
  gcongr
  exact lam_mono le_rfl (betaB_le hβ hBβ)

/-- **Theorem 1.1** (main theorem, with its bit bound): the deterministic algorithm `algMainC` (Algorithm 8.1 on
each connected component, schoolbook arithmetic) decides whether a quiver is mutation-acyclic, and on a quiver with
`n ≥ 2` vertices and at most `β ≥ 1` arrows between any two vertices it uses at most
`6·10²¹·n²⁷·λ⁴` bit operations, `λ = size (n(β + 2)) ≤ log₂ (n(β + 2)) + 1`. -/
theorem thm_1_1_time {n β : ℕ} {B : Mat n} (hB : IsSkew B) :
    ((algMainC B).val = true ↔ MutationAcyclic B) ∧
      (2 ≤ n → 1 ≤ β → (∀ i j, |B i j| ≤ β) →
        (algMainC B).cost ≤ 6000000000000000000000 * n ^ 27 * lam n β ^ 4) :=
  ⟨algMainC_val hB, fun hn hβ hBβ => algMainC_cost hn hβ hB hBβ⟩

end QuiverMutation.Paper
