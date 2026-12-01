import QuiverMutation.E2E.A_DecideCost

/-!
# E2E (A): the cost of `decidePolyN` as a single power

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A) status, item 4. With `Z = n + s + 3` (`s = size (maxAbs B')`) and
`n ≥ 3` (so `Z ≥ 6`), every parameter of the wild branch is bounded explicitly:

* bit sizes (`x < 2^k` calculus `t2_*`): `size DW`, `XW ≤ 104 Z⁶`, `size EW ≤ 104 Z⁷`, the entry bounds of one
  macro-step (`E1`, `Ee`, `E2`, `V1`), and the query bound **`size (VN n β) ≤ 1030 Z⁷`** (`size_VN_le`);
* the oracle charge **`CoN n β ≤ 289·10⁹ Z³³`** (`CoN_le`, from `signCostB`);
* the fueled affine macro in dimension `n + 2`, `CFPS ≤ (20648 C + 3) Z⁴²` (`CFPS_le'`), and one macro-step
  **`cJumpS ≤ 6·10¹⁵ Z⁷⁵`** (`cJumpS_le`);
* one run, the grid, SELECT: **`cost_decidePWN'_poly`**: `(decidePWN' B').cost ≤ (n + s + 3)^123` for `n ≥ 3`.

Coefficients are tracked explicitly (`c · Z^k`); `Z ≥ 6` absorbs lower powers (`pw6`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac DecideW Accel Affine

set_option linter.unusedSectionVars false

/-! ### The `x < 2^k` calculus -/

lemma t2_mul {x y a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) : x * y < 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_lt_mul'' hx hy

lemma t2_add {x y a : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ a) : x + y < 2 ^ (a + 1) := by
  rw [pow_succ]; omega

lemma t2_mono {x a b : ℕ} (hx : x < 2 ^ a) (h : a ≤ b) : x < 2 ^ b :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) h)

lemma t2_add' {x y a b k : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) (ha : a ≤ k) (hb : b ≤ k) : x + y < 2 ^ (k + 1) :=
  t2_add (t2_mono hx ha) (t2_mono hy hb)

lemma t2_pow {x a : ℕ} (m : ℕ) (hx : x < 2 ^ a) : x ^ m < 2 ^ (a * m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · calc x ^ m < (2 ^ a) ^ m := Nat.pow_lt_pow_left hx (by omega)
      _ = 2 ^ (a * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (a * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma t2_self (x : ℕ) : x < 2 ^ x := Nat.lt_two_pow_self

lemma t2_succ {x a : ℕ} (hx : x < 2 ^ a) : x + 1 < 2 ^ (a + 1) := by
  rw [pow_succ]; omega

lemma t2_max {x y k : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) : max x y < 2 ^ k := max_lt hx hy

lemma one_lt_t2 {k : ℕ} (hk : 1 ≤ k) : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)

lemma size_le_t2 {x k : ℕ} (h : x < 2 ^ k) : Nat.size x ≤ k := Nat.size_le.2 h

/-- Lower powers are absorbed: `6^(k-i) Z^i ≤ Z^k` for `Z ≥ 6`. -/
lemma pw6 {Z : ℕ} (hZ : 6 ≤ Z) {i k : ℕ} (h : i ≤ k) : 6 ^ (k - i) * Z ^ i ≤ Z ^ k := by
  calc 6 ^ (k - i) * Z ^ i ≤ Z ^ (k - i) * Z ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hZ _)
    _ = Z ^ k := by rw [← pow_add, Nat.sub_add_cancel h]

/-! ### The parameters of the runner -/

/-- The standing hypotheses of the bounds: `n ≥ 3`, `β ≥ 1`, `n + size β + 2 ≤ Z`. -/
structure PH (n β Z : ℕ) : Prop where
  n3 : 3 ≤ n
  β1 : 1 ≤ β
  hZ : n + Nat.size β + 2 ≤ Z

section Params

variable {n β Z : ℕ} (h : PH n β Z)
include h

lemma PH.b1 : 1 ≤ Nat.size β := Nat.size_pos.2 h.β1
lemma PH.Z6 : 6 ≤ Z := by have := h.n3; have := h.b1; have := h.hZ; omega
lemma PH.nZ : n ≤ Z := by have := h.hZ; omega
lemma PH.n1Z : n + 1 ≤ Z := by have := h.hZ; omega
lemma PH.n3Z : n + 3 ≤ Z := by have := h.hZ; have := h.b1; omega
lemma PH.bZ : Nat.size β + 1 ≤ Z := by have := h.hZ; omega

lemma PH.bs : Nat.size (Caps.BnC n β) ≤ 103 * Z ^ 6 := by
  refine (Caps.size_BnC n β).trans ?_
  have h1 : (n + 1) ^ 5 ≤ Z ^ 5 := Nat.pow_le_pow_left h.n1Z 5
  calc 103 * (n + 1) ^ 5 * (Nat.size β + 1) ≤ 103 * Z ^ 5 * Z := by gcongr; exact h.bZ
    _ = 103 * Z ^ 6 := by ring

lemma PH.nbs : n * Nat.size (Caps.BnC n β) ≤ 103 * Z ^ 7 :=
  calc n * Nat.size (Caps.BnC n β) ≤ Z * (103 * Z ^ 6) := Nat.mul_le_mul h.nZ h.bs
    _ = 103 * Z ^ 7 := by ring

lemma PH.dw : DW n β < 2 ^ (n + Nat.size (Caps.BnC n β)) := by
  unfold DW; exact t2_mul (t2_self n) (Nat.lt_size_self _)

lemma PH.xw : XW n β ≤ n + Nat.size (Caps.BnC n β) + 1 := by
  unfold XW; have := size_le_t2 h.dw; omega

lemma PH.xw' : XW n β ≤ 104 * Z ^ 6 := by
  have h1 := h.xw; have h2 := h.bs; have h3 := h.nZ
  have e1 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 h.Z6 (i := 1) (k := 6) (by norm_num)
  have e2 : 46656 ≤ Z ^ 6 := by simpa using pw6 h.Z6 (i := 0) (k := 6) (by norm_num)
  omega

/-- The entry cap: `EW < 2^k`, `k ≤ 104 Z⁷`. -/
lemma PH.ew : ∃ k, EW n β < 2 ^ k ∧ k ≤ 104 * Z ^ 7 := by
  have hf : n.factorial < 2 ^ (n * n + 1) :=
    lt_of_le_of_lt (Nat.factorial_le_pow n) (t2_pow n (t2_self n))
  have hd : DW n β ^ n < 2 ^ ((n + Nat.size (Caps.BnC n β)) * n + 1) := t2_pow n h.dw
  refine ⟨_, t2_mul hf hd, ?_⟩
  have h1 := h.nbs; have h3 := h.nZ
  have hnn : n * n ≤ Z * Z := Nat.mul_le_mul h3 h3
  have e1 : (n + Nat.size (Caps.BnC n β)) * n = n * n + n * Nat.size (Caps.BnC n β) := by ring
  have e2 : 7776 * (Z * Z) ≤ Z ^ 7 := by
    have := pw6 h.Z6 (i := 2) (k := 7) (by norm_num); rw [sq] at this; simpa using this
  have e3 : 279936 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 0) (k := 7) (by norm_num)
  rw [e1]; omega

lemma PH.aw : aW β < 2 ^ (Nat.size β + 1) := by
  unfold aW; rw [pow_succ]; have := Nat.lt_size_self β; omega

lemma PH.aw2 : max (aW β) 2 < 2 ^ (Nat.size β + 1) := by
  refine max_lt h.aw ?_
  have := h.b1
  calc 2 < 2 ^ 2 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end Params

/-! ### The query bound of the runner -/

lemma t2_cube {d a x y k ka kd : ℕ} (hd : d < 2 ^ kd) (ha : a < 2 ^ ka) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    d * d * a * x * x * x + y < 2 ^ (kd + kd + ka + k + k + k + 1) :=
  t2_add' (t2_mul (t2_mul (t2_mul (t2_mul (t2_mul hd hd) ha) hx) hx) hx) hy le_rfl (by omega)

section Sizes

variable {n β Z : ℕ} (h : PH n β Z)
include h

lemma PH.e1 : ∃ kE k, EW n β < 2 ^ kE ∧ k = n + n + (Nat.size β + 1) + kE + kE + kE + 1 ∧
    E1 n (aW β) (EW n β) < 2 ^ k ∧ max (E1 n (aW β) (EW n β)) 1 < 2 ^ k ∧ kE ≤ 104 * Z ^ 7 := by
  obtain ⟨kE, hE, hkE⟩ := h.ew
  have h1 : E1 n (aW β) (EW n β) < 2 ^ (n + n + (Nat.size β + 1) + kE + kE + kE + 1) := by
    unfold E1; rw [add_comm]; exact t2_cube (t2_self n) h.aw hE (t2_mono hE (by omega))
  exact ⟨kE, _, hE, rfl, h1, t2_max h1 (one_lt_t2 (by omega)), hkE⟩

/-- The bit size of the entry bound of the fired vectors: `size (max E1 1) ≤ 313 Z⁷`. -/
lemma PH.sE1 : Nat.size (max (E1 n (aW β) (EW n β)) 1) ≤ 313 * Z ^ 7 := by
  obtain ⟨kE, k, -, rfl, -, hm, hkE⟩ := h.e1
  refine (size_le_t2 hm).trans ?_
  have h1 := h.nZ; have h2 := h.bZ
  have e3 : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 1) (k := 7) (by norm_num)
  have e4 : 279936 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 0) (k := 7) (by norm_num)
  linarith

/-- **The query bound of the runner**: `size (VN n β) ≤ 1030 Z⁷`. -/
theorem PH.sVN : Nat.size (VN n β) ≤ 1030 * Z ^ 7 := by
  obtain ⟨kE, k1, hE, hk1, h1, h1m, hkE⟩ := h.e1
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
  have e1 := h.nZ; have e2 := h.bZ; have e3 := h.bs; have e4 := h.xw'
  have f1 : 6 * Z ^ 6 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 6) (k := 7) (by norm_num)
  have f2 : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 1) (k := 7) (by norm_num)
  have f3 : 279936 ≤ Z ^ 7 := by simpa using pw6 h.Z6 (i := 0) (k := 7) (by norm_num)
  have hsum : M + 4 + 1 = 9 * n + 4 * b + BS + 9 * kE + 4 * X + 26 := by
    simp only [hM, hkv, hkee, hk1]; ring
  rw [hsum]
  linarith

end Sizes

/-! ### The oracle charge -/

section Oracle

variable {n β Z : ℕ} (h : PH n β Z)
include h

lemma PH.ePhi_lt : ePhi n β < 2 ^ ((n + (Nat.size β + 2)) * n + 1) := by
  unfold ePhi
  have h1 : 1 + aW β < 2 ^ (Nat.size β + 2) := by
    have := h.aw; rw [pow_succ]; omega
  exact t2_pow n (t2_mul (t2_self n) h1)

lemma PH.sb : Sb n β < 2 ^ (n + ((n + (Nat.size β + 2)) * n + 1) + 1) := by
  unfold Sb; exact t2_succ (t2_mul (t2_self n) h.ePhi_lt)

lemma PH.betaB_lt : betaB n β < 2 ^ (((2 + (n + 1)) + ((n + (Nat.size β + 2)) * n + 1 + 1)) * n + 1) := by
  unfold betaB
  have h2 : (2 : ℕ) < 2 ^ 2 := by norm_num
  exact t2_pow n (t2_mul (t2_mul h2 (t2_self (n + 1))) (t2_succ h.ePhi_lt))

/-- `(n + b + 2) n ≤ Z²`. -/
lemma PH.nbn : (n + (Nat.size β + 2)) * n ≤ Z * Z := Nat.mul_le_mul (by have := h.hZ; omega) h.nZ

lemma PH.kS : n + ((n + (Nat.size β + 2)) * n + 1) + 1 ≤ 2 * Z ^ 2 := by
  have h1 := h.nbn; have h2 := h.nZ; have h3 := h.Z6
  have : Z + 2 ≤ Z * Z := by nlinarith
  rw [sq]; omega

lemma PH.kbB : ((2 + (n + 1)) + ((n + (Nat.size β + 2)) * n + 1 + 1)) * n + 1 ≤ 2 * Z ^ 3 := by
  have h1 := h.nbn; have h2 := h.nZ; have h3 := h.Z6
  have e : ((2 + (n + 1)) + ((n + (Nat.size β + 2)) * n + 1 + 1)) * n + 1 ≤ (Z + 5 + Z * Z) * Z + 1 := by
    have : (2 + (n + 1)) + ((n + (Nat.size β + 2)) * n + 1 + 1) ≤ Z + 5 + Z * Z := by omega
    have := Nat.mul_le_mul this h2
    omega
  have f1 : 6 * Z ^ 2 ≤ Z ^ 3 := by simpa using pw6 h.Z6 (i := 2) (k := 3) (by norm_num)
  have f2 : 36 * Z ≤ Z ^ 3 := by simpa using pw6 h.Z6 (i := 1) (k := 3) (by norm_num)
  have f3 : 216 ≤ Z ^ 3 := by simpa using pw6 h.Z6 (i := 0) (k := 3) (by norm_num)
  have e2 : (Z + 5 + Z * Z) * Z + 1 = Z ^ 3 + Z ^ 2 + 5 * Z + 1 := by ring
  omega

lemma PH.ell : ellW n ≤ 8 * Z ^ 2 := by
  have h1 : ellW n ≤ 4 * ((2 * n + 1) * n + 2 * n) + 2 := by
    unfold ellW Exact.Nsh qW
    have := Nat.mul_le_mul_left (2 * n + 1) (Nat.sub_le n 1)
    omega
  have h2 := Nat.mul_le_mul h.n3Z h.n3Z
  rw [sq]; nlinarith

lemma PH.m1 : qW n * n - 1 + 1 ≤ 2 * Z ^ 2 := by
  have h2 := Nat.mul_le_mul h.n3Z h.n3Z
  unfold qW; rw [sq]
  have : 1 ≤ (2 * n + 1) * n := by have := h.n3; nlinarith
  have : (2 * n + 1) * n ≤ 2 * (Z * Z) := by nlinarith
  omega

lemma PH.qn : qW n * (n + 1) ≤ 2 * Z ^ 2 := by
  have h2 := Nat.mul_le_mul h.n3Z h.n3Z
  unfold qW; rw [sq]; nlinarith

/-- **The oracle charge of the runner**: `CoN n β ≤ 289·10⁹ Z³³`. -/
theorem PH.CoN_le : CoN n β ≤ 289000000000 * Z ^ 33 := by
  have hsV := h.sVN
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
  -- the pieces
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
  -- the bounds in `Z`
  have g7a : 6 * Z ^ 3 ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 3) (k := 4) (by norm_num)
  have g7b : 6 * Z ^ 4 ≤ Z ^ 5 := by simpa using pw6 hZ6 (i := 4) (k := 5) (by norm_num)
  have g7c : 36 * Z ^ 5 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 5) (k := 7) (by norm_num)
  have g7d : 279936 * Z ≤ Z ^ 8 := by simpa using pw6 hZ6 (i := 1) (k := 8) (by norm_num)
  have g7e : 6 * Z ^ 7 ≤ Z ^ 8 := by simpa using pw6 hZ6 (i := 7) (k := 8) (by norm_num)
  have hkl : kl ≤ 2061 * Z ^ 7 := by
    have : kl = 4 * n + 2 * Nat.size V + 2 * kB + 7 := by simp only [hkl, hkg]; ring
    rw [this]
    have f1 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
    have f2 : 6 * Z ^ 6 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 6) (k := 7) (by norm_num)
    have f3 : 46656 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 0) (k := 6) (by norm_num)
    linarith
  have hkSl : kS * ℓ ≤ 16 * Z ^ 4 := by
    calc kS * ℓ ≤ (2 * Z ^ 2) * (8 * Z ^ 2) := Nat.mul_le_mul hkS' hl
      _ = 16 * Z ^ 4 := by ring
  have hku' : ku ≤ 2062 * Z ^ 7 := by
    have : ku = kl + kS * ℓ + 1 := by simp only [hku]; ring
    rw [this]
    have f1 : 36 * Z ^ 4 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 4) (k := 6) (by norm_num)
    have f2 : 6 * Z ^ 6 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 6) (k := 7) (by norm_num)
    have f3 : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
    linarith
  have hkum : ku * (m + 1) ≤ 4124 * Z ^ 9 := by
    calc ku * (m + 1) ≤ (2062 * Z ^ 7) * (2 * Z ^ 2) := Nat.mul_le_mul hku' hm
      _ = 4124 * Z ^ 9 := by ring
  have f9a : 46656 * Z ^ 3 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 3) (k := 9) (by norm_num)
  have f9b : 1679616 * Z ^ 1 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 1) (k := 9) (by norm_num)
  have f9c : 36 * Z ^ 7 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 7) (k := 9) (by norm_num)
  have f9d : 1296 * Z ^ 5 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 5) (k := 9) (by norm_num)
  have f9e : 10077696 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 0) (k := 9) (by norm_num)
  have f9f : 7776 * Z ^ 4 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 4) (k := 9) (by norm_num)
  have f9g : 279936 * Z ^ 2 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 2) (k := 9) (by norm_num)
  have hkN : kS + 3 + ℓ + (ku + (ku * m + 1)) ≤ 4125 * Z ^ 9 := by
    have : kS + 3 + ℓ + (ku + (ku * m + 1)) = kS + ℓ + 4 + ku * (m + 1) := by ring
    rw [this]; linarith
  have hA : Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + 1 ≤ 4126 * Z ^ 9 := by linarith
  have hD : Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S + Nat.size lam + 2 ≤
      4183 * Z ^ 9 := by linarith
  have hB : (n + 2) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by have := h.n3Z; omega) 2
  have hE : ℓ + 1 ≤ 9 * Z ^ 2 := by
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have T1 : (Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + 1) * (n + 2) ^ 2 *
      (q * (n + 1) * (Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S +
        Nat.size lam + 2)) ^ 2 ≤ (4126 * 4 * 4183 ^ 2) * Z ^ 33 := by
    calc _ ≤ (4126 * Z ^ 9) * Z ^ 2 * ((2 * Z ^ 2) * (4183 * Z ^ 9)) ^ 2 := by gcongr
      _ = (4126 * 4 * 4183 ^ 2) * Z ^ 33 := by ring
  have T2 : (ℓ + 1) ^ 2 * (ℓ * (Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S +
      Nat.size lam + 2)) ^ 2 ≤ (81 * 64 * 4183 ^ 2) * Z ^ 26 := by
    calc _ ≤ (9 * Z ^ 2) ^ 2 * ((8 * Z ^ 2) * (4183 * Z ^ 9)) ^ 2 := by gcongr
      _ = (81 * 64 * 4183 ^ 2) * Z ^ 26 := by ring
  have f33 : 279936 * Z ^ 26 ≤ Z ^ 33 := by simpa using pw6 hZ6 (i := 26) (k := 33) (by norm_num)
  norm_num at T1 T2
  calc _ ≤ 288778558456 * Z ^ 33 + 90706982976 * Z ^ 26 := Nat.add_le_add T1 T2
    _ ≤ 289000000000 * Z ^ 33 := by
      have e : 90706982976 * Z ^ 26 ≤ 324031 * Z ^ 33 :=
        calc 90706982976 * Z ^ 26 ≤ 324031 * (279936 * Z ^ 26) := by omega
          _ ≤ 324031 * Z ^ 33 := Nat.mul_le_mul_left _ f33
      omega

end Oracle

end QuiverMutation.E2E.A
