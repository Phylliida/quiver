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

/-! ### The fueled affine macro in dimension `n + 2` -/

/-- **`CFPS` in dimension `d` with `d + 1 ≤ Z`**: `≤ 7 Z⁶³` when the bit lengths sum to `≤ 333 Z⁷` and one oracle
query costs `≤ Z⁴⁸`. -/
theorem CFPS_le' {d sa sE X Co Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 333 * Z ^ 7) (hCo : Co ≤ Z ^ 48) :
    CFPS d sa sE X Co ≤ 7 * Z ^ 63 := by
  have hd' : d ≤ Z := by omega
  have p2 : Z * Z = Z ^ 2 := by ring
  have p3 : Z * Z * Z = Z ^ 3 := by ring
  have hZ1 : 1 ≤ Z := by omega
  have hcb : classBound d ≤ 2 * Z ^ 3 := by
    unfold classBound; have := Nat.pow_le_pow_left hd 3; omega
  have hFl : cFl d Co ≤ 2 * Z ^ 49 := by
    have e : cFl d Co = (d + 1) * Co + (2 * d * d * d + 2 * d * d) := by unfold cFl cTp; ring
    rw [e]
    have h1 : (d + 1) * Co ≤ Z * Z ^ 48 := Nat.mul_le_mul hd hCo
    have h2 : 2 * d * d * d + 2 * d * d ≤ 2 * Z * Z * Z + 2 * Z * Z := by gcongr
    have e1 : Z * Z ^ 48 = Z ^ 49 := by ring
    have e2 : 2 * Z * Z * Z + 2 * Z * Z ≤ Z ^ 49 := by
      have f1 : 1296 * Z ^ 3 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 3) (k := 7) (by norm_num)
      have f2 : Z ^ 7 ≤ Z ^ 49 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have e : 2 * Z * Z * Z + 2 * Z * Z = 2 * Z ^ 3 + 2 * Z ^ 2 := by ring
      have : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
      omega
    omega
  have hTp : cTp d Co ≤ 2 * Z ^ 49 := le_trans (by unfold cFl; omega) hFl
  have hX : cXBnd d Co ≤ 3 * Z ^ 49 := by
    unfold cXBnd
    have : 2 * d * d ≤ 2 * Z ^ 2 := by
      calc 2 * d * d ≤ 2 * Z * Z := by gcongr
        _ = 2 * Z ^ 2 := by ring
    have f : 2 * Z ^ 2 ≤ Z ^ 49 := by
      have : Z ^ 2 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have : 2 * Z ^ 48 ≤ Z ^ 49 := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  have f137 : 1296 * Z ^ 7 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 7) (k := 11) (by norm_num)
  have hnb : nbPS d sa sE X ≤ Z ^ 13 := by
    unfold nbPS
    have f : 36 * Z ^ 11 ≤ Z ^ 13 := by simpa using pw6 hZ6 (i := 11) (k := 13) (by norm_num)
    have : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ hZ1
    omega
  have hePS : ePS d sa sE X ≤ 6327 * Z ^ 8 := by
    unfold ePS
    calc (19 * d + 12) * (d + sa + sE + X + 1) ≤ (19 * Z) * (333 * Z ^ 7) := Nat.mul_le_mul (by omega) hsum
      _ = 6327 * Z ^ 8 := by ring
  have f3 : 6 * Z ^ 2 ≤ Z ^ 3 := by simpa using pw6 hZ6 (i := 2) (k := 3) (by norm_num)
  have f3' : 36 * Z ≤ Z ^ 3 := by simpa using pw6 hZ6 (i := 1) (k := 3) (by norm_num)
  have f3'' : 216 ≤ Z ^ 3 := by simpa using pw6 hZ6 (i := 0) (k := 3) (by norm_num)
  have hLw : LwB d ≤ 13 * Z ^ 3 := by unfold LwB; omega
  have hδ : δBnd d ≤ 9 * Z ^ 3 := by unfold δBnd; omega
  have hbd : bdBnd d ≤ 18 * Z ^ 4 := by
    unfold bdBnd
    calc 2 * d * δBnd d ≤ 2 * Z * (9 * Z ^ 3) := by gcongr
      _ = 18 * Z ^ 4 := by ring
  have hfu : fuelBnd d ≤ 37 * Z ^ 8 := by
    unfold fuelBnd
    have h1 : d * bdBnd d + 1 ≤ 18 * Z ^ 5 + 1 := by
      have : d * bdBnd d ≤ Z * (18 * Z ^ 4) := Nat.mul_le_mul hd' hbd
      have e : Z * (18 * Z ^ 4) = 18 * Z ^ 5 := by ring
      omega
    have h2 : classBound d * (d * bdBnd d + 1) ≤ (2 * Z ^ 3) * (18 * Z ^ 5 + 1) := Nat.mul_le_mul hcb h1
    have e : (2 * Z ^ 3) * (18 * Z ^ 5 + 1) = 36 * Z ^ 8 + 2 * Z ^ 3 := by ring
    have f : 2 * Z ^ 3 + 1 ≤ Z ^ 8 := by
      have : Z ^ 3 * 7776 ≤ Z ^ 8 := by simpa [mul_comm] using pw6 hZ6 (i := 3) (k := 8) (by norm_num)
      omega
    omega
  have hRPS : RPS d sa sE X ≤ Z ^ 19 := by
    unfold RPS
    have t1 : d * (LwB d + 1) * 5 * d ^ 3 ≤ Z * (13 * Z ^ 3 + 1) * 5 * Z ^ 3 := by gcongr
    have t2 : d * (2 * ePS d sa sE X + 3) * 5 * d ^ 3 ≤ Z * (2 * (6327 * Z ^ 8) + 3) * 5 * Z ^ 3 := by gcongr
    have t3 : 5 * d ^ 3 ≤ 5 * Z ^ 3 := by gcongr
    have t4 : fuelBnd d * (5 * d ^ 3 + 5 * d) ≤ 37 * Z ^ 8 * (5 * Z ^ 3 + 5 * Z) := by gcongr
    have e1 : Z * (13 * Z ^ 3 + 1) * 5 * Z ^ 3 = 65 * Z ^ 7 + 5 * Z ^ 4 := by ring
    have e2 : Z * (2 * (6327 * Z ^ 8) + 3) * 5 * Z ^ 3 = 63270 * Z ^ 12 + 15 * Z ^ 4 := by ring
    have e4 : 37 * Z ^ 8 * (5 * Z ^ 3 + 5 * Z) = 185 * Z ^ 11 + 185 * Z ^ 9 := by ring
    have g1 : 46656 * Z ^ 12 ≤ Z ^ 18 := by simpa using pw6 hZ6 (i := 12) (k := 18) (by norm_num)
    have g2 : 6 * Z ^ 18 ≤ Z ^ 19 := by simpa using pw6 hZ6 (i := 18) (k := 19) (by norm_num)
    have g3 : Z ^ 4 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g4 : Z ^ 7 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g5 : Z ^ 9 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g6 : Z ^ 11 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g7 : Z ^ 3 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hpre : preCostF d d ≤ Z ^ 22 := by
    unfold preCostF
    have t1 : 4 * d ^ 2 * d ^ 2 ≤ 4 * Z ^ 2 * Z ^ 2 := by gcongr
    have t2 : 100 * (classBound d + 2) ^ 4 * (d + 1) ^ 4 ≤ 100 * (3 * Z ^ 3) ^ 4 * Z ^ 4 := by
      have : classBound d + 2 ≤ 3 * Z ^ 3 := by omega
      gcongr
    have e1 : 4 * Z ^ 2 * Z ^ 2 = 4 * Z ^ 4 := by ring
    have e2 : 100 * (3 * Z ^ 3) ^ 4 * Z ^ 4 = 8100 * Z ^ 16 := by ring
    have g1 : 46656 * Z ^ 16 ≤ Z ^ 22 := by simpa using pw6 hZ6 (i := 16) (k := 22) (by norm_num)
    have g2 : Z ^ 4 ≤ Z ^ 16 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hblk : blkBnd d Co ≤ 9 * Z ^ 52 := by
    unfold blkBnd
    have h1 : classBound d + 1 ≤ 3 * Z ^ 3 := by omega
    have h2 : 2 * d * d + 6 * d + 8 * d + 2 + cFl d Co ≤ 3 * Z ^ 49 := by
      have : 2 * d * d ≤ 2 * Z ^ 2 := by
        calc 2 * d * d ≤ 2 * Z * Z := by gcongr
          _ = 2 * Z ^ 2 := by ring
      have g : Z ^ 3 ≤ Z ^ 49 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have g' : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
      omega
    calc (classBound d + 1) * (2 * d * d + 6 * d + 8 * d + 2 + cFl d Co) ≤ (3 * Z ^ 3) * (3 * Z ^ 49) :=
          Nat.mul_le_mul h1 h2
      _ = 9 * Z ^ 52 := by ring
  have hfast : fastPS d sa sE X Co ≤ 5 * Z ^ 62 := by
    unfold fastPS
    have h1 : nbPS d sa sE X * (RPS d sa sE X + 4 + cXBnd d Co) ≤ Z ^ 13 * (4 * Z ^ 49) := by
      refine Nat.mul_le_mul hnb ?_
      have g : Z ^ 19 + 4 ≤ Z ^ 49 := by
        have : 6 * Z ^ 19 ≤ Z ^ 20 := by simpa using pw6 hZ6 (i := 19) (k := 20) (by norm_num)
        have : Z ^ 20 ≤ Z ^ 49 := Nat.pow_le_pow_right hZ1 (by norm_num)
        have : 1 ≤ Z ^ 19 := Nat.one_le_pow _ _ hZ1
        omega
      omega
    have e1 : Z ^ 13 * (4 * Z ^ 49) = 4 * Z ^ 62 := by ring
    have g1 : Z ^ 22 ≤ Z ^ 52 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : 6 * Z ^ 49 ≤ Z ^ 50 := by simpa using pw6 hZ6 (i := 49) (k := 50) (by norm_num)
    have g3 : Z ^ 50 ≤ Z ^ 52 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g4 : 36 * Z ^ 52 ≤ Z ^ 54 := by simpa using pw6 hZ6 (i := 52) (k := 54) (by norm_num)
    have g5 : Z ^ 54 ≤ Z ^ 62 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g6 : Z ^ 19 ≤ Z ^ 49 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g7 : Z ^ 49 ≤ Z ^ 52 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hcomp : compPS d sa sE X Co ≤ 6 * Z ^ 62 := by
    unfold compPS
    have h1 : (d + 1) ^ 3 + 1 ≤ 2 * Z ^ 3 := by have := Nat.pow_le_pow_left hd 3; omega
    have h2 : cTp d Co + 4 * d * d * d + 4 ≤ 3 * Z ^ 49 := by
      have : 4 * d * d * d ≤ 4 * Z ^ 3 := by
        calc 4 * d * d * d ≤ 4 * Z * Z * Z := by gcongr
          _ = 4 * Z ^ 3 := by ring
      have g : Z ^ 3 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have g' : 6 * Z ^ 48 ≤ Z ^ 49 := by simpa using pw6 hZ6 (i := 48) (k := 49) (by norm_num)
      omega
    have h3 : ((d + 1) ^ 3 + 1) * (cTp d Co + 4 * d * d * d + 4) ≤ (2 * Z ^ 3) * (3 * Z ^ 49) := Nat.mul_le_mul h1 h2
    have e : (2 * Z ^ 3) * (3 * Z ^ 49) = 6 * Z ^ 52 := by ring
    have g : 6 * Z ^ 52 ≤ Z ^ 62 := by
      have : 6 * Z ^ 52 ≤ Z ^ 53 := by simpa using pw6 hZ6 (i := 52) (k := 53) (by norm_num)
      have : Z ^ 53 ≤ Z ^ 62 := Nat.pow_le_pow_right hZ1 (by norm_num)
      omega
    omega
  unfold CFPS
  have h1 : 4 * d ^ 5 + d * d + compPS d sa sE X Co ≤ 7 * Z ^ 62 := by
    have : 4 * d ^ 5 + d * d ≤ 4 * Z ^ 5 + Z ^ 2 := by
      calc 4 * d ^ 5 + d * d ≤ 4 * Z ^ 5 + Z * Z := by gcongr
        _ = 4 * Z ^ 5 + Z ^ 2 := by ring
    have g : 4 * Z ^ 5 + Z ^ 2 ≤ Z ^ 62 := by
      have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have : 6 * Z ^ 5 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 5) (k := 6) (by norm_num)
      have : Z ^ 6 ≤ Z ^ 62 := Nat.pow_le_pow_right hZ1 (by norm_num)
      omega
    omega
  calc d * (4 * d ^ 5 + d * d + compPS d sa sE X Co) ≤ Z * (7 * Z ^ 62) := Nat.mul_le_mul hd' h1
    _ = 7 * Z ^ 63 := by ring

/-! ### One macro-step, one run, the wild branch -/

section Step

variable {n β Z : ℕ} (h : PH n β Z)
include h

lemma PH.Co48 : CoN n β ≤ Z ^ 48 := by
  have h1 := h.CoN_le
  have h2 : 470184984576 * Z ^ 33 ≤ Z ^ 48 := by simpa using pw6 h.Z6 (i := 33) (k := 48) (by norm_num)
  omega

/-- **One macro-step**: `cJumpS ≤ 9 Z⁶³`. -/
theorem PH.cJump : cJumpS n (aW β) (EW n β) (XW n β) (CoN n β) ≤ 9 * Z ^ 63 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hCo := h.Co48
  have hX := h.xw'
  obtain ⟨kE, hE, hkE⟩ := h.ew
  have p2 : Z ^ 2 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have p1 : Z ≤ Z ^ 48 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 48 by norm_num)
  have p2' : 2 * Z ≤ Z ^ 2 := by nlinarith
  have hC2 : CoN n β + 2 * n ≤ 2 * Z ^ 48 := by omega
  -- the bins
  have hbins : cBins n (XW n β) (CoN n β) ≤ 210 * Z ^ 55 := by
    unfold cBins
    have hs : Nat.size (XW n β) + 1 ≤ 105 * Z ^ 6 := by
      have := size_le_t2 (t2_self (XW n β))
      have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
      omega
    calc n * ((Nat.size (XW n β) + 1) * (CoN n β + 2 * n)) ≤ Z * ((105 * Z ^ 6) * (2 * Z ^ 48)) :=
          Nat.mul_le_mul hnZ (Nat.mul_le_mul hs hC2)
      _ = 210 * Z ^ 55 := by ring
  -- the macro-move
  have hdf : divFuel (EW n β) ≤ 105 * Z ^ 7 := by
    unfold divFuel
    have h1 : 2 * EW n β + 1 < 2 ^ (kE + 1) := by rw [pow_succ]; omega
    have h2 := Nat.log_lt_of_lt_pow (by omega) h1
    have : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ hZ1
    omega
  have hMac : cMac n (CoN n β) (EW n β) ≤ 212 * Z ^ 55 := by
    unfold cMac cDiv
    have h1 : divFuel (EW n β) * (CoN n β + 2 * n) ≤ (105 * Z ^ 7) * (2 * Z ^ 48) := Nat.mul_le_mul hdf hC2
    have e : (105 * Z ^ 7) * (2 * Z ^ 48) = 210 * Z ^ 55 := by ring
    have h2 : 2 * n * n ≤ 2 * Z ^ 2 := by
      calc 2 * n * n ≤ 2 * Z * Z := by gcongr
        _ = 2 * Z ^ 2 := by ring
    have g : 6 * Z ^ 48 ≤ Z ^ 49 := by simpa using pw6 hZ6 (i := 48) (k := 49) (by norm_num)
    have g' : Z ^ 49 ≤ Z ^ 55 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hBlk : cBlk n (CoN n β) (EW n β) ≤ 250 * Z ^ 56 := by
    unfold cBlk
    have h1 : n * (CoN n β + 2 * n) ≤ Z * (2 * Z ^ 48) := Nat.mul_le_mul hnZ hC2
    have h2 : n * (CoN n β + 2 * n + (cMac n (CoN n β) (EW n β) + CoN n β)) ≤ Z * (2 * Z ^ 48 + (212 * Z ^ 55 + Z ^ 48)) :=
      Nat.mul_le_mul hnZ (by omega)
    have e1 : Z * (2 * Z ^ 48) = 2 * Z ^ 49 := by ring
    have e2 : Z * (2 * Z ^ 48 + (212 * Z ^ 55 + Z ^ 48)) = 3 * Z ^ 49 + 212 * Z ^ 56 := by ring
    have g : Z ^ 49 ≤ Z ^ 55 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g' : 6 * Z ^ 55 ≤ Z ^ 56 := by simpa using pw6 hZ6 (i := 55) (k := 56) (by norm_num)
    omega
  have hWithin : cWithin n (CoN n β) (EW n β) ≤ 220 * Z ^ 57 := by
    unfold cWithin cWB
    have h0 : 8 * n ^ 4 + 1 ≤ 9 * Z ^ 4 := by
      have := Nat.pow_le_pow_left hnZ 4; have : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ1; omega
    have g4 : Z ^ 4 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have h1 : 8 * n ^ 4 + 1 + (CoN n β + n + (cMac n (CoN n β) (EW n β) + CoN n β)) ≤ 213 * Z ^ 55 := by
      have g : 36 * Z ^ 48 ≤ Z ^ 50 := by simpa using pw6 hZ6 (i := 48) (k := 50) (by norm_num)
      have g' : Z ^ 50 ≤ Z ^ 55 := Nat.pow_le_pow_right hZ1 (by norm_num)
      omega
    have h2 : n * n * (8 * n ^ 4 + 1 + (CoN n β + n + (cMac n (CoN n β) (EW n β) + CoN n β))) ≤
        Z * Z * (213 * Z ^ 55) := Nat.mul_le_mul (Nat.mul_le_mul hnZ hnZ) h1
    have e : Z * Z * (213 * Z ^ 55) = 213 * Z ^ 57 := by ring
    have g : 36 * Z ^ 55 ≤ Z ^ 57 := by simpa using pw6 hZ6 (i := 55) (k := 57) (by norm_num)
    omega
  -- the affine jump
  have hsum : n + 2 + Nat.size (max (aW β) 2) + Nat.size (max (E1 n (aW β) (EW n β)) 1) + (XW n β + 1) + 1 ≤
      333 * Z ^ 7 := by
    have h1 := size_le_t2 h.aw2
    have h2 := h.sE1
    have hb := h.bZ
    have g : 6 * Z ^ 6 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 6) (k := 7) (by norm_num)
    have g' : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 1) (k := 7) (by norm_num)
    have g'' : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
    omega
  have hCF := CFPS_le' hZ6 (d := n + 2) (by have := h.n3Z; omega) hsum hCo
  have hRest : cRestS n (aW β) (EW n β) (XW n β) (CoN n β) ≤ 8 * Z ^ 63 := by
    unfold cRestS cContS cFix cFire cCtl psdCost
    have h1 : (n + 1) ^ 12 * 231 ^ 10 ≤ Z ^ 12 * Z ^ 31 := by
      have a1 := Nat.pow_le_pow_left h.n1Z 12
      have a2 : 231 ^ 10 ≤ 6 ^ 31 := by norm_num
      have a3 := Nat.pow_le_pow_left hZ6 31
      exact Nat.mul_le_mul a1 (a2.trans a3)
    have e1 : Z ^ 12 * Z ^ 31 = Z ^ 43 := by ring
    have h2 : 2 * (4 * n ^ 2 + 1) * (2 * n + 2) + (n + 2) * (n ^ 4 + 1) + 16 * n ^ 4 + 1 ≤
        2 * (4 * Z ^ 2 + 1) * (2 * Z + 2) + (Z + 2) * (Z ^ 4 + 1) + 16 * Z ^ 4 + 1 := by gcongr
    have e2 : 2 * (4 * Z ^ 2 + 1) * (2 * Z + 2) + (Z + 2) * (Z ^ 4 + 1) + 16 * Z ^ 4 + 1 =
        Z ^ 5 + 18 * Z ^ 4 + 16 * Z ^ 3 + 16 * Z ^ 2 + 5 * Z + 7 := by ring
    have h3 : n * (CoN n β + 2 * n) ≤ Z * (2 * Z ^ 48) := Nat.mul_le_mul hnZ hC2
    have e3 : Z * (2 * Z ^ 48) = 2 * Z ^ 49 := by ring
    have h4 : 8 * n ^ 4 + 1 ≤ 9 * Z ^ 4 := by
      have := Nat.pow_le_pow_left hnZ 4; have : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ1; omega
    have q1 : Z ^ 5 ≤ Z ^ 43 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have q2 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have q3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have q4 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have q5 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num)
    have q6 : Z ^ 43 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have q7 : 1296 * Z ^ 49 ≤ Z ^ 53 := by simpa using pw6 hZ6 (i := 49) (k := 53) (by norm_num)
    have q8 : Z ^ 53 ≤ Z ^ 63 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have q9 : Z ^ 48 ≤ Z ^ 49 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  unfold cJumpS
  have h4n : 4 * n ^ 3 * (n * n + 1) ≤ 8 * Z ^ 5 := by
    calc 4 * n ^ 3 * (n * n + 1) ≤ 4 * Z ^ 3 * (Z * Z + Z * Z) := by
          gcongr; exact Nat.one_le_iff_ne_zero.2 (by positivity)
      _ = 8 * Z ^ 5 := by ring
  have q1 : Z ^ 5 ≤ Z ^ 55 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q2 : 6 * Z ^ 55 ≤ Z ^ 56 := by simpa using pw6 hZ6 (i := 55) (k := 56) (by norm_num)
  have q3 : 6 * Z ^ 56 ≤ Z ^ 57 := by simpa using pw6 hZ6 (i := 56) (k := 57) (by norm_num)
  have q4 : 1296 * Z ^ 57 ≤ Z ^ 61 := by simpa using pw6 hZ6 (i := 57) (k := 61) (by norm_num)
  have q5 : Z ^ 61 ≤ Z ^ 63 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

end Step

section Run

variable {n β Z : ℕ} (h : PH n β Z)
include h

lemma PH.fuel : fuelW n β ≤ 11 * Z ^ 4 := by
  unfold fuelW
  refine (CertStage.size_mStar n β).trans ?_
  have h1 : (n + 1) ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left h.n1Z 3
  calc 11 * (n + 1) ^ 3 * (Nat.size β + 1) ≤ 11 * Z ^ 3 * Z := by gcongr; exact h.bZ
    _ = 11 * Z ^ 4 := by ring

/-- **The certificate stage**: `cCert' ≤ 37 Z¹¹⁰` (root tests `RP ≤ Z¹⁰⁵`, `RP_capW_le`). -/
theorem PH.cCert : cCert' n (capW n β) (fuelW n β) ≤ 37 * Z ^ 110 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hRP := DecideW.RP_capW_le (n := n) (β := β) (by omega : 2 ≤ Z) (by have := h.n3Z; omega) h.bZ
  have hf := h.fuel
  have hcb : checkBase n ≤ 64 * Z ^ 4 := (checkBase_le n).trans (by
    have := Nat.pow_le_pow_left h.n1Z 4; omega)
  have hT : cTry' n (capW n β) ≤ 7 * Z ^ 2 + 64 * Z ^ 4 + Z ^ 106 := by
    unfold cTry' cTry
    simp only [mul_zero, zero_mul, add_zero]
    have h1 : 2 * n * n + n * (5 * n) ≤ 7 * Z ^ 2 := by
      calc 2 * n * n + n * (5 * n) ≤ 2 * Z * Z + Z * (5 * Z) := by gcongr
        _ = 7 * Z ^ 2 := by ring
    have h2 : n * RootTest.RP n (Nat.size (capW n β)) ≤ Z * Z ^ 105 := Nat.mul_le_mul hnZ hRP
    have e : Z * Z ^ 105 = Z ^ 106 := by ring
    omega
  have hin : 2 * n * n * n + n * n + 2 * cTry' n (capW n β) + 2 * n * n * n ≤ 3 * Z ^ 106 := by
    have h1 : 2 * n * n * n + n * n + 2 * n * n * n ≤ 4 * Z ^ 3 + Z ^ 2 := by
      calc 2 * n * n * n + n * n + 2 * n * n * n ≤ 2 * Z * Z * Z + Z * Z + 2 * Z * Z * Z := by gcongr
        _ = 4 * Z ^ 3 + Z ^ 2 := by ring
    have g1 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g3 : 1296 * Z ^ 4 ≤ Z ^ 8 := by simpa using pw6 hZ6 (i := 4) (k := 8) (by norm_num)
    have g4 : Z ^ 8 ≤ Z ^ 106 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hS : cSearch' n (capW n β) (fuelW n β) ≤ 36 * Z ^ 110 := by
    unfold cSearch'
    have h1 : fuelW n β + 1 ≤ 12 * Z ^ 4 := by have : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ1; omega
    calc (fuelW n β + 1) * (2 * n * n * n + n * n + 2 * cTry' n (capW n β) + 2 * n * n * n) ≤
          (12 * Z ^ 4) * (3 * Z ^ 106) := Nat.mul_le_mul h1 hin
      _ = 36 * Z ^ 110 := by ring
  unfold cCert' cTri
  have hp : 4 * n * n * n + n * (n * n + n) + 2 * n * n + 4 * n * n * n + (n * (2 * n * n * n + 2 * n * n) + n * n) +
      (4 * n * n * n + n * n) ≤ 2 * Z ^ 4 + 15 * Z ^ 3 + 5 * Z ^ 2 := by
    calc _ ≤ 4 * Z * Z * Z + Z * (Z * Z + Z) + 2 * Z * Z + 4 * Z * Z * Z + (Z * (2 * Z * Z * Z + 2 * Z * Z) + Z * Z) +
          (4 * Z * Z * Z + Z * Z) := by gcongr
      _ = 2 * Z ^ 4 + 15 * Z ^ 3 + 5 * Z ^ 2 := by ring
  have g1 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : 1296 * Z ^ 4 ≤ Z ^ 8 := by simpa using pw6 hZ6 (i := 4) (k := 8) (by norm_num)
  have g4 : Z ^ 8 ≤ Z ^ 110 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- **One run**: `cRunN ≤ 38 Z¹¹⁰`. -/
theorem PH.cRun {s : ℕ} (hs : n + s + 3 ≤ Z) : cRunN n β s ≤ 38 * Z ^ 110 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hNN : NN n s + 2 ≤ 5000000000 * Z ^ 11 := by
    unfold NN
    have h1 : 4 * 10 ^ 9 * (n + 1) ^ 10 * (s + 2) ≤ 4 * 10 ^ 9 * Z ^ 10 * Z := by
      gcongr
      · exact h.n1Z
      · omega
    have e : 4 * 10 ^ 9 * Z ^ 10 * Z = 4000000000 * Z ^ 11 := by ring
    have : 1 ≤ Z ^ 11 := Nat.one_le_pow _ _ hZ1
    omega
  have hJ := h.cJump
  have hJ2 : n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β) ≤ 10 * Z ^ 63 := by
    have : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have : Z ^ 2 ≤ Z ^ 63 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hM : (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) ≤ Z ^ 88 := by
    calc _ ≤ (5000000000 * Z ^ 11) * (10 * Z ^ 63) := Nat.mul_le_mul hNN hJ2
      _ = 50000000000 * Z ^ 74 := by ring
      _ ≤ 6 ^ 14 * Z ^ 74 := Nat.mul_le_mul_right (Z ^ 74) (by norm_num : 50000000000 ≤ 6 ^ 14)
      _ ≤ Z ^ 88 := pw6 hZ6 (i := 74) (k := 88) (by norm_num)
  have hC := h.cCert
  have hS : n * (CoN n β + n) ≤ 2 * Z ^ 49 := by
    have hCo := h.Co48
    have : Z ≤ Z ^ 48 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 48 by norm_num)
    calc n * (CoN n β + n) ≤ Z * (2 * Z ^ 48) := Nat.mul_le_mul hnZ (by omega)
      _ = 2 * Z ^ 49 := by ring
  unfold cRunN
  have g1 : Z ^ 49 ≤ Z ^ 88 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : 6 * Z ^ 88 ≤ Z ^ 89 := by simpa using pw6 hZ6 (i := 88) (k := 89) (by norm_num)
  have g3 : Z ^ 89 ≤ Z ^ 110 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- **At the candidate order**: `cSeedN ≤ 343 Z¹¹³`. -/
theorem PH.cSeed {s : ℕ} (hs : n + s + 3 ≤ Z) : cSeedN n β s ≤ 343 * Z ^ 113 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.cRun hs
  have hch : n * (n * (2 * (2 * (2 * n + 1)))) ≤ 9 * Z ^ 3 := by
    calc n * (n * (2 * (2 * (2 * n + 1)))) ≤ Z * (Z * (2 * (2 * (2 * Z + 1)))) := by gcongr
      _ = 8 * Z ^ 3 + 4 * Z ^ 2 := by ring
      _ ≤ 9 * Z ^ 3 := by
          have : 6 * Z ^ 2 ≤ Z ^ 3 := by simpa using pw6 hZ6 (i := 2) (k := 3) (by norm_num)
          omega
  have hmain : n * (n * (2 * (2 * (2 * n + 1)))) * cRunN n β s ≤ 342 * Z ^ 113 := by
    calc _ ≤ (9 * Z ^ 3) * (38 * Z ^ 110) := Nat.mul_le_mul hch hR
      _ = 342 * Z ^ 113 := by ring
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
  unfold cSeedN
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : 46656 * Z ^ 12 ≤ Z ^ 18 := by simpa using pw6 hZ6 (i := 12) (k := 18) (by norm_num)
  have g4 : Z ^ 18 ≤ Z ^ 113 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

end Run

/-- **The wild branch is polynomial**: for `n ≥ 3`, `(decidePWN' B').cost ≤ (n + s + 3)^117`,
`s = size (maxAbs B')`. -/
theorem cost_decidePWN'_poly {n : ℕ} (B' : Mat n) (hn : 3 ≤ n) :
    (decidePWN' B').cost ≤ (n + Nat.size (maxAbs B') + 3) ^ 117 := by
  have h1 := cost_decidePWN'_le B'
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  have hb := size_betaW_le B'
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeed (s := s) le_rfl
  have h3 : SelC.SelP n s ≤ 524288 * Z ^ 21 := by
    refine (SelC.SelP_le n s).trans ?_
    calc 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 524288 * Z ^ 21 := by ring
  have g1 : Z ^ 21 ≤ Z ^ 113 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : 1296 * Z ^ 113 ≤ Z ^ 117 := by simpa using pw6 hZ6 (i := 113) (k := 117) (by norm_num)
  have g3 : 1679616 * Z ^ 21 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 21) (k := 29) (by norm_num)
  have g4 : Z ^ 29 ≤ Z ^ 113 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

end QuiverMutation.E2E.A
