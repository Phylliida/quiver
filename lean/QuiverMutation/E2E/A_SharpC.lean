import QuiverMutation.E2E.A_Sharp

/-!
# E2E (A): sharp constants for the macro-step and the descent run

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A3) cost audit. Same code as `decidePolyN`; only the bounds change.

`A_Sharp.lean` gives the sharp exponents (`Z⁴²` per macro-step, `Z⁵³` per run) with the constants of
`A_DecidePoly` (`size EW ≤ 104 Z⁷`, `size VN ≤ 1030 Z⁷`, `CoN ≤ 289·10⁹ Z³³`, `NN + 2 ≤ 4·10⁹ Z¹¹`). Those
constants come from bounding `(n+1)^a (s+1)^b` by `Z^{a+b}` factor by factor. With `N + S ≤ Z`, AM-GM gives
`N^k S ≤ k^k/(k+1)^{k+1} Z^{k+1}` (`amgm5`, `amgm6`, `amgm10`: exact factorizations
`k^k (a+b)^{k+1} − (k+1)^{k+1} a^k b = (a − kb)² G(a, b)` with `G` of positive coefficients), so:

* `size BnC ≤ 7 Z⁶` (`PH.bsC`), `size EW ≤ 6 Z⁷` (`PH.ewC`), `XW ≤ 8 Z⁶` (`PH.xwC`), `size (max E1 1) ≤ 19 Z⁷`;
* **`size VN ≤ 61 Z⁷`** (`PH.sVNC`, was `1030 Z⁷`) and **`CoN ≤ 64011000 Z³³`** (`PH.CoNC`, was `289·10⁹ Z³³`);
* the coefficient of the oracle charge in one macro-step `≤ 1310 Z⁹` (was `20758 Z⁹`): **`PH.cJumpC`**:
  `cJumpS ≤ 8386·10⁷ Z⁴²`; `cost_jumpC_sharpC`;
* `NN n s + 2 ≤ 140197561 Z¹¹` (`NN_le_C`, was `4·10⁹ Z¹¹`); **`PH.cRunDC`**: `cRunD ≤ 11757·10¹⁵ Z⁵³ ≤ Z⁷⁸`
  (`cost_runOneG_sharpC`, `cost_runOneG_powC`);
* the wild branch with an arbitrary certificate family: **`cost_decidePWG_sharpC`**: `≤ 10583·10¹⁶ Z⁵⁶ + 9 Z³ Cc`,
  **`cost_decidePWG_powC`**: `≤ Z⁸² + 9 Z³ Cc` (was `Z⁹⁰` in `A_Sharp`, the descent part of `Z¹¹⁷` before).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac DecideW Accel Affine Costed CertStage

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### AM-GM for two factors -/

/-- `6⁶ a⁵ b ≤ 5⁵ (a + b)⁶`. -/
lemma amgm5 (a b : ℕ) : 46656 * (a ^ 5 * b) ≤ 3125 * (a + b) ^ 6 := by
  have key : (3125 : ℤ) * ((a : ℤ) + b) ^ 6 - 46656 * ((a : ℤ) ^ 5 * b) = ((a : ℤ) - 5 * b) ^ 2 *
      (3125 * (a : ℤ) ^ 4 + 3344 * (a : ℤ) ^ 3 * b + 2190 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 800 * (a : ℤ) * (b : ℤ) ^ 3 +
        125 * (b : ℤ) ^ 4) := by ring
  have hG : (0 : ℤ) ≤ 3125 * (a : ℤ) ^ 4 + 3344 * (a : ℤ) ^ 3 * b + 2190 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 +
      800 * (a : ℤ) * (b : ℤ) ^ 3 + 125 * (b : ℤ) ^ 4 := by positivity
  have h2 := mul_nonneg (sq_nonneg ((a : ℤ) - 5 * b)) hG
  zify
  linarith

/-- `7⁷ a⁶ b ≤ 6⁶ (a + b)⁷`. -/
lemma amgm6 (a b : ℕ) : 823543 * (a ^ 6 * b) ≤ 46656 * (a + b) ^ 7 := by
  have key : (46656 : ℤ) * ((a : ℤ) + b) ^ 7 - 823543 * ((a : ℤ) ^ 6 * b) = ((a : ℤ) - 6 * b) ^ 2 *
      (46656 * (a : ℤ) ^ 5 + 62921 * (a : ℤ) ^ 4 * b + 55212 * (a : ℤ) ^ 3 * (b : ℤ) ^ 2 +
        30348 * (a : ℤ) ^ 2 * (b : ℤ) ^ 3 + 9504 * (a : ℤ) * (b : ℤ) ^ 4 + 1296 * (b : ℤ) ^ 5) := by ring
  have hG : (0 : ℤ) ≤ 46656 * (a : ℤ) ^ 5 + 62921 * (a : ℤ) ^ 4 * b + 55212 * (a : ℤ) ^ 3 * (b : ℤ) ^ 2 +
      30348 * (a : ℤ) ^ 2 * (b : ℤ) ^ 3 + 9504 * (a : ℤ) * (b : ℤ) ^ 4 + 1296 * (b : ℤ) ^ 5 := by positivity
  have h2 := mul_nonneg (sq_nonneg ((a : ℤ) - 6 * b)) hG
  zify
  linarith

/-- `11¹¹ a¹⁰ b ≤ 10¹⁰ (a + b)¹¹`. -/
lemma amgm10 (a b : ℕ) : 285311670611 * (a ^ 10 * b) ≤ 10000000000 * (a + b) ^ 11 := by
  have key : (10000000000 : ℤ) * ((a : ℤ) + b) ^ 11 - 285311670611 * ((a : ℤ) ^ 10 * b) =
      ((a : ℤ) - 10 * b) ^ 2 *
      (10000000000 * (a : ℤ) ^ 9 + 24688329389 * (a : ℤ) ^ 8 * b + 43766587780 * (a : ℤ) ^ 7 * (b : ℤ) ^ 2 +
        56498816700 * (a : ℤ) ^ 6 * (b : ℤ) ^ 3 + 53317556000 * (a : ℤ) ^ 5 * (b : ℤ) ^ 4 +
        36469450000 * (a : ℤ) ^ 4 * (b : ℤ) ^ 5 + 17633400000 * (a : ℤ) ^ 3 * (b : ℤ) ^ 6 +
        5723000000 * (a : ℤ) ^ 2 * (b : ℤ) ^ 7 + 1120000000 * (a : ℤ) * (b : ℤ) ^ 8 + 100000000 * (b : ℤ) ^ 9) := by
    ring
  have hG : (0 : ℤ) ≤ 10000000000 * (a : ℤ) ^ 9 + 24688329389 * (a : ℤ) ^ 8 * b +
      43766587780 * (a : ℤ) ^ 7 * (b : ℤ) ^ 2 + 56498816700 * (a : ℤ) ^ 6 * (b : ℤ) ^ 3 +
      53317556000 * (a : ℤ) ^ 5 * (b : ℤ) ^ 4 + 36469450000 * (a : ℤ) ^ 4 * (b : ℤ) ^ 5 +
      17633400000 * (a : ℤ) ^ 3 * (b : ℤ) ^ 6 + 5723000000 * (a : ℤ) ^ 2 * (b : ℤ) ^ 7 +
      1120000000 * (a : ℤ) * (b : ℤ) ^ 8 + 100000000 * (b : ℤ) ^ 9 := by positivity
  have h2 := mul_nonneg (sq_nonneg ((a : ℤ) - 10 * b)) hG
  zify
  linarith

/-! ### The parameters of the runner, with AM-GM constants -/

section Params

variable {n β Z : ℕ} (h : PH n β Z)
include h

/-- `size BnC ≤ 7 Z⁶` (`103 (n+1)⁵ (size β + 1)` and AM-GM). -/
lemma PH.bsC : Nat.size (Caps.BnC n β) ≤ 7 * Z ^ 6 := by
  have h1 := Caps.size_BnC n β
  have h2 := amgm5 (n + 1) (Nat.size β + 1)
  have h3 : (n + 1 + (Nat.size β + 1)) ^ 6 ≤ Z ^ 6 := Nat.pow_le_pow_left (by have := h.hZ; omega) 6
  have e : 103 * (n + 1) ^ 5 * (Nat.size β + 1) = 103 * ((n + 1) ^ 5 * (Nat.size β + 1)) := by ring
  omega

/-- `n · size BnC ≤ (103·6⁶/7⁷) Z⁷ ≈ 5.84 Z⁷`. -/
lemma PH.nbsC : 823543 * (n * Nat.size (Caps.BnC n β)) ≤ 4805568 * Z ^ 7 := by
  have h1 := Caps.size_BnC n β
  have h2 := amgm6 (n + 1) (Nat.size β + 1)
  have h3 : (n + 1 + (Nat.size β + 1)) ^ 7 ≤ Z ^ 7 := Nat.pow_le_pow_left (by have := h.hZ; omega) 7
  have a1 : n * Nat.size (Caps.BnC n β) ≤ 103 * ((n + 1) ^ 6 * (Nat.size β + 1)) := by
    calc n * Nat.size (Caps.BnC n β) ≤ n * (103 * (n + 1) ^ 5 * (Nat.size β + 1)) := Nat.mul_le_mul_left n h1
      _ = 103 * ((n * (n + 1) ^ 5) * (Nat.size β + 1)) := by ring
      _ ≤ 103 * ((n + 1) ^ 6 * (Nat.size β + 1)) := by
          gcongr
          calc n * (n + 1) ^ 5 ≤ (n + 1) * (n + 1) ^ 5 := Nat.mul_le_mul_right _ (by omega)
            _ = (n + 1) ^ 6 := by ring
  omega

/-- `XW ≤ 8 Z⁶`. -/
lemma PH.xwC : XW n β ≤ 8 * Z ^ 6 := by
  have h1 := h.xw; have h2 := h.bsC; have h3 := h.nZ; have h4 := h.Z6
  have e1 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 h.Z6 (i := 1) (k := 6) (by norm_num)
  omega

/-- The entry cap: `EW < 2^k`, `k ≤ 6 Z⁷`. -/
lemma PH.ewC : ∃ k, EW n β < 2 ^ k ∧ k ≤ 6 * Z ^ 7 := by
  have hf : n.factorial < 2 ^ (n * n + 1) :=
    lt_of_le_of_lt (Nat.factorial_le_pow n) (t2_pow n (t2_self n))
  have hd : DW n β ^ n < 2 ^ ((n + Nat.size (Caps.BnC n β)) * n + 1) := t2_pow n h.dw
  refine ⟨_, t2_mul hf hd, ?_⟩
  have h1 := h.nbsC; have h3 := h.nZ
  have hnn : n * n ≤ Z * Z := Nat.mul_le_mul h3 h3
  have e1 : (n + Nat.size (Caps.BnC n β)) * n = n * n + n * Nat.size (Caps.BnC n β) := by ring
  have e2 : 7776 * (Z * Z) ≤ Z ^ 7 := by
    have := pw6 h.Z6 (i := 2) (k := 7) (by norm_num); rw [sq] at this; simpa using this
  have e3 : 279936 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 0) (k := 7) (by norm_num)
  rw [e1]; omega

lemma PH.e1C : ∃ kE k, EW n β < 2 ^ kE ∧ k = n + n + (Nat.size β + 1) + kE + kE + kE + 1 ∧
    E1 n (aW β) (EW n β) < 2 ^ k ∧ max (E1 n (aW β) (EW n β)) 1 < 2 ^ k ∧ kE ≤ 6 * Z ^ 7 := by
  obtain ⟨kE, hE, hkE⟩ := h.ewC
  have h1 : E1 n (aW β) (EW n β) < 2 ^ (n + n + (Nat.size β + 1) + kE + kE + kE + 1) := by
    unfold E1; rw [add_comm]; exact t2_cube (t2_self n) h.aw hE (t2_mono hE (by omega))
  exact ⟨kE, _, hE, rfl, h1, t2_max h1 (one_lt_t2 (by omega)), hkE⟩

/-- `size (max E1 1) ≤ 19 Z⁷`. -/
lemma PH.sE1C : Nat.size (max (E1 n (aW β) (EW n β)) 1) ≤ 19 * Z ^ 7 := by
  obtain ⟨kE, k, -, rfl, -, hm, hkE⟩ := h.e1C
  refine (size_le_t2 hm).trans ?_
  have h1 := h.nZ; have h2 := h.bZ
  have e3 : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 1) (k := 7) (by norm_num)
  have e4 : 279936 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 0) (k := 7) (by norm_num)
  omega

/-- **The query bound of the runner**: `size (VN n β) ≤ 61 Z⁷` (was `1030 Z⁷`). -/
theorem PH.sVNC : Nat.size (VN n β) ≤ 61 * Z ^ 7 := by
  obtain ⟨kE, k1, hE, hk1, h1, h1m, hkE⟩ := h.e1C
  set X := XW n β with hXdef
  set BS := Nat.size (Caps.BnC n β) with hBS
  set b := Nat.size β with hb
  have hn := t2_self n
  have hn2 : n + 2 < 2 ^ (n + 2) := t2_self _
  have hX2 : 2 ^ (X + 1) + 1 < 2 ^ (X + 2) := by
    rw [pow_succ 2 (X + 1)]; have := Nat.one_le_two_pow (n := X + 1); omega
  have hee : max (E1 n (aW β) (EW n β)) 1 * (2 ^ (X + 1) + 1) < 2 ^ (k1 + (X + 2)) := t2_mul h1m hX2
  set kee := k1 + (X + 2) with hkee
  have h2 : E2 n (aW β) (EW n β) X < 2 ^ (n + n + (b + 1) + kee + kee + kee + 1) := by
    unfold E2 Ee; rw [add_comm]; exact t2_cube hn h.aw hee (t2_mono hee (by omega))
  have hv : V1 n (aW β) (EW n β) X < 2 ^ ((n + 2) + (n + 2) + (b + 1) + kee + kee + kee + 1) := by
    unfold V1 Vq Vw EsB; exact t2_cube hn2 h.aw2 hee (t2_mono hee (by omega))
  have hq : qV n (aW β) (EW n β) < 2 ^ ((n + n + (b + 1) + 1) + ((kE + 1) * 3 + 1)) := by
    unfold qV
    have h8 : n * n * aW β + 8 < 2 ^ (n + n + (b + 1) + 1) := by
      have h0 : n * n * aW β < 2 ^ (n + n + (b + 1)) := t2_mul (t2_mul hn hn) h.aw
      have h8' : 8 ≤ 2 ^ (n + n + (b + 1)) := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by have := h.n3; omega)
      rw [pow_succ]; omega
    exact t2_mul h8 (t2_pow 3 (t2_succ hE))
  have hD := h.dw
  set kv := (n + 2) + (n + 2) + (b + 1) + kee + kee + kee + 1 with hkv
  set M := (n + BS) + kv + X + 3 with hM
  have ht1 := t2_mul hD h2
  have ht2 : 2 ^ X * 1 < 2 ^ (X + 1) := by rw [mul_one, pow_succ]; have := Nat.one_le_two_pow (n := X); omega
  have h2' : (2 : ℕ) < 2 ^ 2 := by norm_num
  have ht5 := t2_mul (t2_mul h2' hD) hv
  have ht6 := t2_mul (t2_mul h2' hv) ht2
  have s1 := t2_add' ht1 ht2 (k := M) (by omega) (by omega)
  have s2 := t2_add' s1 hq (k := M + 1) le_rfl (by omega)
  have s3 := t2_add' s2 h2 (k := M + 2) le_rfl (by omega)
  have s4 := t2_add' s3 ht5 (k := M + 3) le_rfl (by omega)
  have s5 := t2_add' s4 ht6 (k := M + 4) le_rfl (by omega)
  have hVN : VN n β < 2 ^ (M + 4 + 1) := by unfold VN VJ; exact s5
  refine (size_le_t2 hVN).trans ?_
  have e1 := h.nZ; have e2 := h.bZ; have e3 := h.bsC; have e4 := h.xwC
  have f1 : 6 * Z ^ 6 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 6) (k := 7) (by norm_num)
  have f2 : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 1) (k := 7) (by norm_num)
  have f3 : 279936 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 0) (k := 7) (by norm_num)
  have hsum : M + 4 + 1 = 9 * n + 4 * b + BS + 9 * kE + 4 * X + 26 := by
    simp only [hM, hkv, hkee, hk1]; ring
  rw [hsum]
  omega

end Params

/-! ### The oracle charge -/

section Oracle

variable {n β Z : ℕ} (h : PH n β Z)
include h

/-- **The oracle charge of the runner**: `CoN n β ≤ 64011000 Z³³` (was `289·10⁹ Z³³`). -/
theorem PH.CoNC : CoN n β ≤ 64011000 * Z ^ 33 := by
  have hsV := h.sVNC
  have hkS' := h.kS
  have hkB' := h.kbB
  have hl := h.ell
  have hm := h.m1
  have hq := h.qn
  have hnZ := h.nZ
  have hZ6 := h.Z6
  unfold CoN CoV
  rw [signCostB_nat]
  set b := Nat.size β with hb
  set S := Sb n β with hSdef
  set ℓ := ellW n with hℓdef
  set m := qW n * n - 1 with hmdef
  set q := qW n with hqdef
  set V := VN n β with hVdef
  set lam := 3 * Exact.gW n n V (betaB n β) ^ 2 with hlamdef
  set kS := n + ((n + (b + 2)) * n + 1) + 1 with hkS
  set kB := ((2 + (n + 1)) + ((n + (b + 2)) * n + 1 + 1)) * n + 1 with hkB
  have hS : S < 2 ^ kS := h.sb
  have hBB : betaB n β < 2 ^ kB := h.betaB_lt
  have hV : V < 2 ^ Nat.size V := Nat.lt_size_self V
  have h2 : (2 : ℕ) < 2 ^ 2 := by norm_num
  have h3 : (3 : ℕ) < 2 ^ 2 := by norm_num
  have h4 : (4 : ℕ) < 2 ^ 3 := by norm_num
  have hg : Exact.gW n n V (betaB n β) < 2 ^ ((2 + n) + (n + Nat.size V + kB)) := by
    unfold Exact.gW
    exact t2_mul (t2_mul h2 (t2_self n)) (t2_mul (t2_mul (t2_self n) hV) hBB)
  set kg := (2 + n) + (n + Nat.size V + kB) with hkg
  have hlam : lam < 2 ^ (2 + (kg * 2 + 1)) := t2_mul h3 (t2_pow 2 hg)
  set kl := 2 + (kg * 2 + 1) with hkl
  have hSl : S ^ ℓ < 2 ^ (kS * ℓ + 1) := t2_pow ℓ hS
  have hu : lam * S ^ ℓ < 2 ^ (kl + (kS * ℓ + 1)) := t2_mul hlam hSl
  set ku := kl + (kS * ℓ + 1) with hku
  have hN : S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m) < 2 ^ (kS + 3 + ℓ + (ku + (ku * m + 1))) :=
    t2_mul (t2_mul (t2_mul hS h4) (t2_self ℓ)) (t2_mul hu (t2_pow m hu))
  have hsN := size_le_t2 hN
  have hsS := size_le_t2 hS
  have hsl := size_le_t2 hlam
  have hkl : kl ≤ 123 * Z ^ 7 := by
    have : kl = 4 * n + 2 * Nat.size V + 2 * kB + 7 := by simp only [hkl, hkg]; ring
    rw [this]
    have f1 : 36 * Z ^ 3 ≤ Z ^ 5 := by simpa using pw6 hZ6 (i := 3) (k := 5) (by norm_num)
    have f2 : 36 * Z ^ 5 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 5) (k := 7) (by norm_num)
    have f3 : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 1) (k := 7) (by norm_num)
    have f4 : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
    omega
  have hkSl : kS * ℓ ≤ 16 * Z ^ 4 := by
    calc kS * ℓ ≤ (2 * Z ^ 2) * (8 * Z ^ 2) := Nat.mul_le_mul hkS' hl
      _ = 16 * Z ^ 4 := by ring
  have hku' : ku ≤ 124 * Z ^ 7 := by
    have : ku = kl + kS * ℓ + 1 := by simp only [hku]; ring
    rw [this]
    have f1 : 216 * Z ^ 4 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 4) (k := 7) (by norm_num)
    have f3 : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
    omega
  have hkum : ku * (m + 1) ≤ 248 * Z ^ 9 := by
    calc ku * (m + 1) ≤ (124 * Z ^ 7) * (2 * Z ^ 2) := Nat.mul_le_mul hku' hm
      _ = 248 * Z ^ 9 := by ring
  have f9a : 1296 * Z ^ 7 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 7) (k := 11) (by norm_num)
  have f9c : 36 * Z ^ 7 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 7) (k := 9) (by norm_num)
  have f9d : 1679616 * Z ^ 2 ≤ Z ^ 10 := by simpa using pw6 hZ6 (i := 2) (k := 10) (by norm_num)
  have f9e : 6 * Z ^ 9 ≤ Z ^ 10 := by simpa using pw6 hZ6 (i := 9) (k := 10) (by norm_num)
  have f9f : 10077696 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 0) (k := 9) (by norm_num)
  have f9g : 279936 * Z ^ 2 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 2) (k := 9) (by norm_num)
  have hkN : kS + 3 + ℓ + (ku + (ku * m + 1)) ≤ 249 * Z ^ 9 := by
    have : kS + 3 + ℓ + (ku + (ku * m + 1)) = kS + ℓ + 4 + ku * (m + 1) := by ring
    rw [this]; omega
  have hA : Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + 1 ≤ 250 * Z ^ 9 := by omega
  have hD : Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S + Nat.size lam + 2 ≤
      253 * Z ^ 9 := by omega
  have hB : (n + 2) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by have := h.n3Z; omega) 2
  have hE : ℓ + 1 ≤ 9 * Z ^ 2 := by
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have T1 : (Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + 1) * (n + 2) ^ 2 *
      (q * (n + 1) * (Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S +
        Nat.size lam + 2)) ^ 2 ≤ (250 * 4 * 253 ^ 2) * Z ^ 33 := by
    calc _ ≤ (250 * Z ^ 9) * Z ^ 2 * ((2 * Z ^ 2) * (253 * Z ^ 9)) ^ 2 := by gcongr
      _ = (250 * 4 * 253 ^ 2) * Z ^ 33 := by ring
  have T2 : (ℓ + 1) ^ 2 * (ℓ * (Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S +
      Nat.size lam + 2)) ^ 2 ≤ (81 * 64 * 253 ^ 2) * Z ^ 26 := by
    calc _ ≤ (9 * Z ^ 2) ^ 2 * ((8 * Z ^ 2) * (253 * Z ^ 9)) ^ 2 := by gcongr
      _ = (81 * 64 * 253 ^ 2) * Z ^ 26 := by ring
  have f33 : 279936 * Z ^ 26 ≤ Z ^ 33 := by simpa using pw6 hZ6 (i := 26) (k := 33) (by norm_num)
  norm_num at T1 T2
  calc _ ≤ 64009000 * Z ^ 33 + 331822656 * Z ^ 26 := Nat.add_le_add T1 T2
    _ ≤ 64011000 * Z ^ 33 := by omega

end Oracle

/-! ### One macro-step -/

lemma coefCF_le21 {d sa sE X Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 21 * Z ^ 7) : coefCF d sa sE X ≤ 1303 * Z ^ 9 := by
  have hd' : d ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hnb : nbPS d sa sE X ≤ 1302 * Z ^ 7 + 2 := by unfold nbPS; omega
  have hcb : classBound d ≤ 2 * Z ^ 3 := by
    unfold classBound; have := Nat.pow_le_pow_left hd 3; omega
  unfold coefCF
  calc d * (((d + 1) ^ 3 + 1) * d + (d + 1) * (nbPS d sa sE X + classBound d + 3))
      ≤ Z * ((Z ^ 3 + 1) * Z + Z * (1302 * Z ^ 7 + 2 + 2 * Z ^ 3 + 3)) := by gcongr
    _ = 1302 * Z ^ 9 + 3 * Z ^ 5 + 6 * Z ^ 2 := by ring
    _ ≤ 1303 * Z ^ 9 := by
        have : 1296 * Z ^ 5 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 5) (k := 9) (by norm_num)
        have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
        omega

/-- `CFPS ≤ 1303 Z⁹ Co + Z³³` at the runner's parameters. -/
theorem CFPS_sharpC {d sa sE X Co Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 21 * Z ^ 7) : CFPS d sa sE X Co ≤ 1303 * (Z ^ 9 * Co) + Z ^ 33 := by
  rw [CFPS_affine]
  have h1 := coefCF_le21 hZ6 hd hsum
  have h2 := CFPS0_le (sa := sa) (sE := sE) (X := X) hZ6 hd (by omega)
  have h3 : coefCF d sa sE X * Co ≤ 1303 * Z ^ 9 * Co := Nat.mul_le_mul_right Co h1
  have e : 1303 * Z ^ 9 * Co = 1303 * (Z ^ 9 * Co) := by ring
  omega

section Step

variable {n β Z : ℕ} (h : PH n β Z)
include h

lemma PH.sumC : n + 2 + Nat.size (max (aW β) 2) + Nat.size (max (E1 n (aW β) (EW n β)) 1) + (XW n β + 1) + 1 ≤
    21 * Z ^ 7 := by
  have hZ6 := h.Z6
  have hnZ := h.nZ
  have hX := h.xwC
  have h1 := size_le_t2 h.aw2
  have h2 := h.sE1C
  have hb := h.bZ
  have g : 6 * Z ^ 6 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 6) (k := 7) (by norm_num)
  have g' : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 1) (k := 7) (by norm_num)
  have g'' : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
  omega

lemma PH.divFuel_leC : divFuel (EW n β) ≤ 6 * Z ^ 7 + 1 := by
  obtain ⟨kE, hE, hkE⟩ := h.ewC
  unfold divFuel
  have h1 : 2 * EW n β + 1 < 2 ^ (kE + 1) := by rw [pow_succ]; omega
  have h2 := Nat.log_lt_of_lt_pow (by omega) h1
  omega

lemma PH.coefJ_leC : coefJ n (XW n β) (EW n β) ≤ 7 * Z ^ 9 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hn3 := h.n3Z
  have hdf := h.divFuel_leC
  have hs : Nat.size (XW n β) + 1 ≤ 8 * Z ^ 6 + 1 := by
    have := size_le_t2 (t2_self (XW n β))
    have := h.xwC
    omega
  have hq : n * n + n + 2 ≤ Z ^ 2 := by rw [sq]; nlinarith
  have hA : (n * n + n + 2) * divFuel (EW n β) ≤ Z ^ 2 * (6 * Z ^ 7 + 1) := Nat.mul_le_mul hq hdf
  have hB : n * (Nat.size (XW n β) + 1) ≤ Z * (8 * Z ^ 6 + 1) := Nat.mul_le_mul (by omega) hs
  have e : coefJ n (XW n β) (EW n β) = (n * n + n + 2) * divFuel (EW n β) + n * (Nat.size (XW n β) + 1) +
      (4 * (n * n) + 6 * n + 7) := by unfold coefJ; ring
  rw [e]
  have e1 : Z ^ 2 * (6 * Z ^ 7 + 1) = 6 * Z ^ 9 + Z ^ 2 := by ring
  have e2 : Z * (8 * Z ^ 6 + 1) = 8 * Z ^ 7 + Z := by ring
  have hnn : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have g1 : 36 * Z ^ 7 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 7) (k := 9) (by norm_num)
  have g2 : 7776 * Z ^ 2 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 2) (k := 7) (by norm_num)
  have g3 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num)
  omega

/-- **One macro-step, linear in the oracle charge, AM-GM constants**: `cJumpS ≤ 1310 Z⁹ Co + 6 Z⁴²`. -/
theorem PH.cJumpCoC (Co : ℕ) : cJumpS n (aW β) (EW n β) (XW n β) Co ≤ 1310 * (Z ^ 9 * Co) + 6 * Z ^ 42 := by
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  rw [cJumpS_eq]
  have h1 := CFPS_sharpC (Co := Co) h.Z6 (d := n + 2) (by have := h.n3Z; omega) h.sumC
  have h2 : coefJ n (XW n β) (EW n β) * Co ≤ 7 * (Z ^ 9 * Co) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right Co h.coefJ_leC
  have h3 := h.constJ_le
  have g : Z ^ 33 ≤ Z ^ 42 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- **One macro-step**: `cJumpS ≤ 8386·10⁷ Z⁴²` (`A_Sharp`: `6·10¹⁵ Z⁴²`; `A_DecidePoly`: `9 Z⁶³`). -/
theorem PH.cJumpC : cJumpS n (aW β) (EW n β) (XW n β) (CoN n β) ≤ 8386 * 10 ^ 7 * Z ^ 42 := by
  have h1 := h.cJumpCoC (CoN n β)
  have h2 : Z ^ 9 * CoN n β ≤ 64011000 * Z ^ 42 := by
    calc Z ^ 9 * CoN n β ≤ Z ^ 9 * (64011000 * Z ^ 33) := Nat.mul_le_mul_left _ h.CoNC
      _ = 64011000 * Z ^ 42 := by ring
  norm_num
  omega

end Step

/-- **The cost of one macro-step of the runner, AM-GM constants**: `≤ 8386·10⁷ Z⁴²`. -/
theorem cost_jumpC_sharpC {U : Mat n} {β Z : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (h : PH n β Z)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) {w : Vec n} (hw : Small 1 w) {c : GCfg n}
    (hc : ∀ i, Small (EW n β) (c.st i)) :
    (jumpC (U + Uᵀ) (rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β)
      (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2)
      (DW n β) w (XW n β) (EW n β) c).cost ≤ 8386 * 10 ^ 7 * Z ^ 42 := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Small (VN n β) v → (O.lin v).cost ≤ CoN n β :=
    fun v hv => cost_rawO_lin_V hU hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a →
      Small (VN n β) b → (O.quad x y a b).cost ≤ CoN n β :=
    fun x y a b hx hy ha hb => cost_rawO_quad_V hU hε' hj x y a b hx hy ha hb
  exact (cost_jumpC_leS O hlin hquad (abs_add_transpose_le hU) hw le_rfl hc).trans h.cJumpC

/-! ### One run -/

/-- **The counted budget with AM-GM**: `NN n s + 2 ≤ 140197561 Z¹¹` for `n + s + 3 ≤ Z` (`10¹⁰/11¹¹ ≈ 0.035`). -/
lemma NN_le_C {n s Z : ℕ} (hs : n + s + 3 ≤ Z) (hZ : 6 ≤ Z) : NN n s + 2 ≤ 140197561 * Z ^ 11 := by
  have h1 := amgm10 (n + 1) (s + 2)
  have h2 : (n + 1 + (s + 2)) ^ 11 ≤ Z ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have h3 : Z ≤ Z ^ 11 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Z) (show 1 ≤ 11 by norm_num)
  unfold NN
  have e : 4 * 10 ^ 9 * (n + 1) ^ 10 * (s + 2) = 4000000000 * ((n + 1) ^ 10 * (s + 2)) := by ring
  rw [e]
  omega

/-- **One descent run, AM-GM constants**: `cRunD ≤ 11757·10¹⁵ Z⁵³` (`A_Sharp`: `241·10²³ Z⁵³`). -/
theorem PH.cRunDC {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cRunD n β s ≤ 11757 * 10 ^ 15 * Z ^ 53 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hNN := NN_le_C hs hZ6
  have hJ := h.cJumpC
  have hJ2 : n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β) ≤ 83860000001 * Z ^ 42 := by
    have : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have : Z ^ 2 ≤ Z ^ 42 := Nat.pow_le_pow_right hZ1 (by norm_num)
    norm_num at hJ
    omega
  have hM : (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) ≤
      11756967465600197561 * Z ^ 53 := by
    calc _ ≤ (140197561 * Z ^ 11) * (83860000001 * Z ^ 42) := Nat.mul_le_mul hNN hJ2
      _ = 11756967465600197561 * Z ^ 53 := by ring
  have hS : n * (CoN n β + n) ≤ 64011001 * Z ^ 34 := by
    have hCo := h.CoNC
    have : n ≤ Z ^ 33 := hnZ.trans (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 33 by norm_num))
    calc n * (CoN n β + n) ≤ Z * (64011001 * Z ^ 33) := Nat.mul_le_mul hnZ (by omega)
      _ = 64011001 * Z ^ 34 := by ring
  unfold cRunD
  have g1 : 279936 * Z ^ 34 ≤ Z ^ 41 := by simpa using pw6 hZ6 (i := 34) (k := 41) (by norm_num)
  have g2 : Z ^ 41 ≤ Z ^ 53 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num
  omega

/-- **One run with an arbitrary certificate stage, AM-GM constants**: `≤ 11757·10¹⁵ Z⁵³ + Cc`. -/
theorem cost_runOneG_sharpC {U : Mat n} {β s : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (hn : 3 ≤ n) (hβ : 1 ≤ β)
    (hb : Nat.size β ≤ s + 1) (cert : (Fin n → Vec n) → Costed Bool) {Cc : ℕ} (hc : ∀ Γ, (cert Γ).cost ≤ Cc)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneG U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s
      cert ch).cost ≤ 11757 * 10 ^ 15 * (n + s + 3) ^ 53 + Cc := by
  have h : PH n β (n + s + 3) := ⟨hn, hβ, by omega⟩
  have := cost_runOneG_le hU s cert hc hch
  have := h.cRunDC (s := s) le_rfl
  omega

/-- **One run with an arbitrary certificate stage, as a single power**: `≤ Z⁷⁸ + Cc` (`11757·10¹⁵ ≤ 6²⁵`). -/
theorem cost_runOneG_powC {U : Mat n} {β s : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (hn : 3 ≤ n) (hβ : 1 ≤ β)
    (hb : Nat.size β ≤ s + 1) (cert : (Fin n → Vec n) → Costed Bool) {Cc : ℕ} (hc : ∀ Γ, (cert Γ).cost ≤ Cc)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneG U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s
      cert ch).cost ≤ (n + s + 3) ^ 78 + Cc := by
  have h1 := cost_runOneG_sharpC hU hn hβ hb cert hc hch
  have hZ6 : 6 ≤ n + s + 3 := by omega
  have h2 : 11757 * 10 ^ 15 * (n + s + 3) ^ 53 ≤ (n + s + 3) ^ 78 := by
    calc 11757 * 10 ^ 15 * (n + s + 3) ^ 53 ≤ 6 ^ 25 * (n + s + 3) ^ 53 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := pw6 hZ6 (i := 53) (k := 78) (by norm_num)
  omega

/-! ### The wild branch -/

/-- **At the candidate order, AM-GM constants**: `cSeedG ≤ 105814·10¹⁵ Z⁵⁶ + 9 Z³ Cc`. -/
theorem PH.cSeedGC {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) (Cc : ℕ) :
    cSeedG n β s Cc ≤ 105814 * 10 ^ 15 * Z ^ 56 + 9 * (Z ^ 3 * Cc) := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.cRunDC hs
  have hch : n * (n * (2 * (2 * (2 * n + 1)))) ≤ 9 * Z ^ 3 := by
    calc n * (n * (2 * (2 * (2 * n + 1)))) ≤ Z * (Z * (2 * (2 * (2 * Z + 1)))) := by gcongr
      _ = 8 * Z ^ 3 + 4 * Z ^ 2 := by ring
      _ ≤ 9 * Z ^ 3 := by
          have : 6 * Z ^ 2 ≤ Z ^ 3 := by simpa using pw6 hZ6 (i := 2) (k := 3) (by norm_num)
          omega
  have hmain : n * (n * (2 * (2 * (2 * n + 1)))) * (cRunD n β s + Cc) ≤
      105813 * 10 ^ 15 * Z ^ 56 + 9 * (Z ^ 3 * Cc) := by
    calc _ ≤ (9 * Z ^ 3) * (11757 * 10 ^ 15 * Z ^ 53 + Cc) := Nat.mul_le_mul hch (by omega)
      _ = 105813 * 10 ^ 15 * Z ^ 56 + 9 * (Z ^ 3 * Cc) := by ring
  have hE : (DecideW.ePhi n β).size + 1 ≤ 2 * Z ^ 2 := by
    have h1 := size_le_t2 h.ePhi_lt
    have h2 := h.nbn
    have : 2 ≤ Z * Z := by nlinarith
    rw [sq]; omega
  have hn1 := h.n1Z
  have hE2 : 384 * (n + 1) ^ 8 * ((DecideW.ePhi n β).size + 1) ^ 2 +
      576 * (n + 1) ^ 8 * ((DecideW.ePhi n β).size + 1) ^ 2 ≤ 3840 * Z ^ 12 := by
    calc _ ≤ 384 * Z ^ 8 * (2 * Z ^ 2) ^ 2 + 576 * Z ^ 8 * (2 * Z ^ 2) ^ 2 := by gcongr
      _ = 3840 * Z ^ 12 := by ring
  have hpre : cPre n ≤ 7 * Z ^ 4 := by
    unfold cPre
    calc 3 * n * n + n * (2 * n * n + 2 * n * n * n) ≤ 3 * Z * Z + Z * (2 * Z * Z + 2 * Z * Z * Z) := by gcongr
      _ = 3 * Z ^ 2 + 2 * Z ^ 3 + 2 * Z ^ 4 := by ring
      _ ≤ 7 * Z ^ 4 := by
          have : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          omega
  have hpar : cParam n β ≤ 500 * Z ^ 6 := by
    unfold cParam xW bnW
    have h1 := h.bs; have h2 := h.fuel
    have h3 : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have g1 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g3 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
    omega
  have hparN : cParamN n β s ≤ 500 * Z ^ 6 := by
    unfold cParamN
    have h1 := h.xw'
    have g3 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
    have g4 : 46656 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 0) (k := 6) (by norm_num)
    omega
  unfold cSeedG
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : 46656 * Z ^ 12 ≤ Z ^ 18 := by simpa using pw6 hZ6 (i := 12) (k := 18) (by norm_num)
  have g4 : Z ^ 18 ≤ Z ^ 56 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at hmain ⊢
  omega

/-- **The wild branch with an arbitrary certificate family, AM-GM constants**:
`≤ 10583·10¹⁶ Z⁵⁶ + 9 Z³ Cc` for `n ≥ 3`, `Z = n + size (maxAbs B') + 3`. -/
theorem cost_decidePWG_sharpC (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) (hn : 3 ≤ n)
    {Cc : ℕ} (hc : ∀ U : Mat n, (∀ i k, |U i k| ≤ (betaW B' : ℤ)) → ∀ Γ, (certF U (betaW B') Γ).cost ≤ Cc) :
    (decidePWG certF B').cost ≤ 10583 * 10 ^ 16 * (n + Nat.size (maxAbs B') + 3) ^ 56 +
      9 * ((n + Nat.size (maxAbs B') + 3) ^ 3 * Cc) := by
  have h1 := cost_decidePWG_le certF B' hc
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  have hb := size_betaW_le B'
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeedGC (s := s) le_rfl Cc
  have h3 : SelC.SelP n s ≤ 524288 * Z ^ 21 := by
    refine (SelC.SelP_le n s).trans ?_
    calc 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 524288 * Z ^ 21 := by ring
  have g1 : 1679616 * Z ^ 21 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 21) (k := 29) (by norm_num)
  have g2 : Z ^ 29 ≤ Z ^ 56 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at h2 ⊢
  omega

/-- **The wild branch with an arbitrary certificate family, as a single power**: `≤ Z⁸² + 9 Z³ Cc` for `n ≥ 3`
(`10583·10¹⁶ ≤ 6²⁶`). -/
theorem cost_decidePWG_powC (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) (hn : 3 ≤ n)
    {Cc : ℕ} (hc : ∀ U : Mat n, (∀ i k, |U i k| ≤ (betaW B' : ℤ)) → ∀ Γ, (certF U (betaW B') Γ).cost ≤ Cc) :
    (decidePWG certF B').cost ≤ (n + Nat.size (maxAbs B') + 3) ^ 82 +
      9 * ((n + Nat.size (maxAbs B') + 3) ^ 3 * Cc) := by
  have h1 := cost_decidePWG_sharpC certF B' hn hc
  have hZ6 : 6 ≤ n + Nat.size (maxAbs B') + 3 := by omega
  have h2 : 10583 * 10 ^ 16 * (n + Nat.size (maxAbs B') + 3) ^ 56 ≤ (n + Nat.size (maxAbs B') + 3) ^ 82 := by
    calc 10583 * 10 ^ 16 * (n + Nat.size (maxAbs B') + 3) ^ 56 ≤ 6 ^ 26 * (n + Nat.size (maxAbs B') + 3) ^ 56 :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := pw6 hZ6 (i := 56) (k := 82) (by norm_num)
  omega

end QuiverMutation.E2E.A
