import QuiverMutation.E2E.A_N6Cost

/-!
# E2E (A10): the bit sizes of `decidePolyN6`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). With `PH n β Z` (`n ≥ 3`, `β ≥ 1`, `n + size β + 2 ≤ Z`, so `Z ≥ 6`)
every parameter derived from the budget of Theorem X′ is bounded (the `x < 2^k` calculus of `A_DecidePoly`, as in
`A_SharpC`/`A_ClosedCost`, with `size BnC ≈ 7 Z⁶` replaced by `XN ≤ 16 Z³`):

* `XN ≤ 16 Z³`, `DX < 2^{n + XN}`, `XX ≤ 18 Z³`, `EX < 2^{kE}` with `kE ≤ 17 Z⁴`, `size (max E1 1) ≤ 52 Z⁴`,
  **`size VX ≤ 169 Z⁴`** (was `size VN ≤ 61 Z⁷`), the sum of the affine-jump parameters `≤ 56 Z⁴`;
* `size lamX ≤ 340 Z⁴`, `ellB ≤ 4 Z²`, `X₀ < 2^{ku}` with `ku ≤ 349 Z⁴`, `precKB ≤ 700 Z⁶`, `bitsBX ≤ 710 Z⁶`,
  `apxPX ≤ 704 Z⁶`, `bAX ≤ 720 Z⁶`;
* **`PH.CoAXC`: `CoAX ≤ 49300000 Z¹³`** (was `CoAN ≤ 9·10⁶ Z¹⁹`), `PH.setupAXC ≤ 11309·10⁶ Z²⁴`, `PH.cBasXC ≤ 17581 Z²⁷`,
  `PH.NNXC: NNX + 2 ≤ 510000001 Z⁸` (was `NN + 2 ≤ 140197561 Z¹¹`);
* the affine jump with these parameters: `coefCF_leX ≤ 3473 Z⁶`, `PH.coefJX ≤ 18 Z⁶`, `CFPS0_leX ≤ 292001 Z¹⁷`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

section Params

variable {β Z : ℕ} (h : PH n β Z)
include h

lemma PH.xnX : XN n β ≤ 16 * Z ^ 3 := by
  have hsn : Nat.size n ≤ n := size_le_t2 (t2_self n)
  have h1 : Nat.size β + Nat.size n + 2 ≤ Z := by have := h.hZ; omega
  unfold XN
  calc 16 * n * (n + 1) * (Nat.size β + Nat.size n + 2) ≤ 16 * Z * Z * Z := by
        gcongr
        · exact h.nZ
        · exact h.n1Z
    _ = 16 * Z ^ 3 := by ring

lemma PH.dx : DX n β < 2 ^ (n + XN n β) := by
  unfold DX
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (t2_self n) (Nat.two_pow_pos _)

lemma PH.xxX : XX n β ≤ 18 * Z ^ 3 := by
  have h1 := size_le_t2 h.dx
  have h2 := h.xnX
  have h3 := h.nZ
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  have : Z + 1 ≤ 2 * Z ^ 3 := by
    have : Z ≤ Z ^ 3 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 3 by norm_num)
    have : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  unfold XX; omega

/-- The entry cap: `EX < 2^k`, `k ≤ 17 Z⁴`. -/
lemma PH.exX : ∃ k, EX n β < 2 ^ k ∧ k ≤ 17 * Z ^ 4 := by
  have hf : n.factorial < 2 ^ (n * n + 1) :=
    lt_of_le_of_lt (Nat.factorial_le_pow n) (t2_pow n (t2_self n))
  have hd : DX n β ^ n < 2 ^ ((n + XN n β) * n + 1) := t2_pow n h.dx
  refine ⟨_, t2_mul hf hd, ?_⟩
  have h1 := h.xnX; have h3 := h.nZ
  have hnn : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul h3 h3
  have hnX : XN n β * n ≤ 16 * Z ^ 3 * Z := Nat.mul_le_mul h1 h3
  have e1 : (n + XN n β) * n = n * n + XN n β * n := by ring
  have e2 : 16 * Z ^ 3 * Z = 16 * Z ^ 4 := by ring
  have e3 : 36 * Z ^ 2 ≤ Z ^ 4 := by simpa using pw6 h.Z6 (i := 2) (k := 4) (by norm_num)
  have e4 : 1296 ≤ Z ^ 4 := by simpa using pw6 h.Z6 (i := 0) (k := 4) (by norm_num)
  rw [e1]; omega

lemma PH.e1X : ∃ kE k, EX n β < 2 ^ kE ∧ k = n + n + (Nat.size β + 1) + kE + kE + kE + 1 ∧
    E1 n (aW β) (EX n β) < 2 ^ k ∧ max (E1 n (aW β) (EX n β)) 1 < 2 ^ k ∧ kE ≤ 17 * Z ^ 4 := by
  obtain ⟨kE, hE, hkE⟩ := h.exX
  have h1 : E1 n (aW β) (EX n β) < 2 ^ (n + n + (Nat.size β + 1) + kE + kE + kE + 1) := by
    unfold E1; rw [add_comm]; exact t2_cube (t2_self n) h.aw hE (t2_mono hE (by omega))
  exact ⟨kE, _, hE, rfl, h1, t2_max h1 (one_lt_t2 (by omega)), hkE⟩

/-- `size (max E1 1) ≤ 52 Z⁴`. -/
lemma PH.sE1X : Nat.size (max (E1 n (aW β) (EX n β)) 1) ≤ 52 * Z ^ 4 := by
  obtain ⟨kE, k, -, rfl, -, hm, hkE⟩ := h.e1X
  refine (size_le_t2 hm).trans ?_
  have h1 := h.nZ; have h2 := h.bZ
  have e3 : 216 * Z ≤ Z ^ 4 := by simpa using pw6 h.Z6 (i := 1) (k := 4) (by norm_num)
  have e4 : 1296 ≤ Z ^ 4 := by simpa using pw6 h.Z6 (i := 0) (k := 4) (by norm_num)
  omega

/-- **The query bound**: `size (VX n β) ≤ 169 Z⁴`. -/
theorem PH.sVX : Nat.size (VX n β) ≤ 169 * Z ^ 4 := by
  obtain ⟨kE, k1, hE, hk1, h1, h1m, hkE⟩ := h.e1X
  set X := XX n β with hXdef
  set b := Nat.size β with hb
  have hn := t2_self n
  have hn2 : n + 2 < 2 ^ (n + 2) := t2_self _
  have hX2 : 2 ^ (X + 1) + 1 < 2 ^ (X + 2) := by
    rw [pow_succ 2 (X + 1)]; have := Nat.one_le_two_pow (n := X + 1); omega
  have hee : max (E1 n (aW β) (EX n β)) 1 * (2 ^ (X + 1) + 1) < 2 ^ (k1 + (X + 2)) := t2_mul h1m hX2
  set kee := k1 + (X + 2) with hkee
  have h2 : E2 n (aW β) (EX n β) X < 2 ^ (n + n + (b + 1) + kee + kee + kee + 1) := by
    unfold E2 Ee; rw [add_comm]; exact t2_cube hn h.aw hee (t2_mono hee (by omega))
  have hv : V1 n (aW β) (EX n β) X < 2 ^ ((n + 2) + (n + 2) + (b + 1) + kee + kee + kee + 1) := by
    unfold V1 Vq Vw EsB; exact t2_cube hn2 h.aw2 hee (t2_mono hee (by omega))
  have hq : qV n (aW β) (EX n β) < 2 ^ ((n + n + (b + 1) + 1) + ((kE + 1) * 3 + 1)) := by
    unfold qV
    have h8 : n * n * aW β + 8 < 2 ^ (n + n + (b + 1) + 1) := by
      have h0 : n * n * aW β < 2 ^ (n + n + (b + 1)) := t2_mul (t2_mul hn hn) h.aw
      have h8' : 8 ≤ 2 ^ (n + n + (b + 1)) := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by have := h.n3; omega)
      rw [pow_succ]; omega
    exact t2_mul h8 (t2_pow 3 (t2_succ hE))
  have hD := h.dx
  set kv := (n + 2) + (n + 2) + (b + 1) + kee + kee + kee + 1 with hkv
  set M := (n + XN n β) + kv + X + 3 with hM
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
  have hVN : VX n β < 2 ^ (M + 4 + 1) := by unfold VX VJ; exact s5
  refine (size_le_t2 hVN).trans ?_
  have e1 := h.nZ; have e2 := h.bZ; have e3 := h.xnX; have e4 := h.xxX
  have f1 : 6 * Z ^ 3 ≤ Z ^ 4 := by simpa using pw6 h.Z6 (i := 3) (k := 4) (by norm_num)
  have f2 : 216 * Z ≤ Z ^ 4 := by simpa using pw6 h.Z6 (i := 1) (k := 4) (by norm_num)
  have f3 : 1296 ≤ Z ^ 4 := by simpa using pw6 h.Z6 (i := 0) (k := 4) (by norm_num)
  have hsum : M + 4 + 1 = 9 * n + 4 * b + XN n β + 9 * kE + 4 * X + 26 := by
    simp only [hM, hkv, hkee, hk1]; ring
  rw [hsum]
  omega

/-- The parameters of the affine jump: `≤ 56 Z⁴`. -/
lemma PH.sumX : n + 2 + Nat.size (max (aW β) 2) + Nat.size (max (E1 n (aW β) (EX n β)) 1) + (XX n β + 1) + 1 ≤
    56 * Z ^ 4 := by
  have hZ6 := h.Z6
  have hnZ := h.nZ
  have hX := h.xxX
  have h1 := size_le_t2 h.aw2
  have h2 := h.sE1X
  have hb := h.bZ
  have g : 6 * Z ^ 3 ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 3) (k := 4) (by norm_num)
  have g' : 216 * Z ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 1) (k := 4) (by norm_num)
  have g'' : 1296 ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 0) (k := 4) (by norm_num)
  omega

lemma PH.divFuelX : divFuel (EX n β) ≤ 17 * Z ^ 4 + 1 := by
  obtain ⟨kE, hE, hkE⟩ := h.exX
  unfold divFuel
  have h1 : 2 * EX n β + 1 < 2 ^ (kE + 1) := by rw [pow_succ]; omega
  have h2 := Nat.log_lt_of_lt_pow (by omega) h1
  omega

/-- The coefficient of the oracle charge outside the affine jump: `coefJ ≤ 18 Z⁶`. -/
lemma PH.coefJX : coefJ n (XX n β) (EX n β) ≤ 18 * Z ^ 6 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hn3 := h.n3Z
  have hdf := h.divFuelX
  have hs : Nat.size (XX n β) + 1 ≤ 19 * Z ^ 3 := by
    have := size_le_t2 (t2_self (XX n β))
    have := h.xxX
    have : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ1
    omega
  have hq : n * n + n + 2 ≤ Z ^ 2 := by rw [sq]; nlinarith
  have hA : (n * n + n + 2) * divFuel (EX n β) ≤ Z ^ 2 * (17 * Z ^ 4 + 1) := Nat.mul_le_mul hq hdf
  have hB : n * (Nat.size (XX n β) + 1) ≤ Z * (19 * Z ^ 3) := Nat.mul_le_mul (by omega) hs
  have e : coefJ n (XX n β) (EX n β) = (n * n + n + 2) * divFuel (EX n β) + n * (Nat.size (XX n β) + 1) +
      (4 * (n * n) + 6 * n + 7) := by unfold coefJ; ring
  rw [e]
  have e1 : Z ^ 2 * (17 * Z ^ 4 + 1) = 17 * Z ^ 6 + Z ^ 2 := by ring
  have e2 : Z * (19 * Z ^ 3) = 19 * Z ^ 4 := by ring
  have hnn : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have g1 : 36 * Z ^ 4 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 4) (k := 6) (by norm_num)
  have g2 : 36 * Z ^ 2 ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 2) (k := 4) (by norm_num)
  have g3 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num)
  omega

end Params

/-! ### The affine jump at the parameters of Theorem X′ -/

lemma coefCF_leX {d sa sE X Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 56 * Z ^ 4) : coefCF d sa sE X ≤ 3473 * Z ^ 6 := by
  have hd' : d ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hnb : nbPS d sa sE X ≤ 3472 * Z ^ 4 + 2 := by unfold nbPS; omega
  have hcb : classBound d ≤ 2 * Z ^ 3 := by
    unfold classBound; have := Nat.pow_le_pow_left hd 3; omega
  unfold coefCF
  calc d * (((d + 1) ^ 3 + 1) * d + (d + 1) * (nbPS d sa sE X + classBound d + 3))
      ≤ Z * ((Z ^ 3 + 1) * Z + Z * (3472 * Z ^ 4 + 2 + 2 * Z ^ 3 + 3)) := by gcongr
    _ = 3472 * Z ^ 6 + 3 * Z ^ 5 + 6 * Z ^ 2 := by ring
    _ ≤ 3473 * Z ^ 6 := by
        have : 6 * Z ^ 5 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 5) (k := 6) (by norm_num)
        have : 216 * Z ^ 2 ≤ Z ^ 5 := by simpa using pw6 hZ6 (i := 2) (k := 5) (by norm_num)
        omega

/-- **The oracle-free part of the affine jump**: `CFPS₀ ≤ 292001 Z¹⁷`. -/
lemma CFPS0_leX {d sa sE X Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 56 * Z ^ 4) : CFPS d sa sE X 0 ≤ 292001 * Z ^ 17 := by
  have hd' : d ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hcb : classBound d ≤ 2 * Z ^ 3 := by
    unfold classBound; have := Nat.pow_le_pow_left hd 3; omega
  have hnb : nbPS d sa sE X ≤ 3473 * Z ^ 4 := by
    unfold nbPS
    have : 6 ≤ Z ^ 4 := le_trans hZ6 (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 4 by norm_num))
    omega
  have hePS : ePS d sa sE X ≤ 1064 * Z ^ 5 := by
    unfold ePS
    calc (19 * d + 12) * (d + sa + sE + X + 1) ≤ (19 * Z) * (56 * Z ^ 4) := Nat.mul_le_mul (by omega) hsum
      _ = 1064 * Z ^ 5 := by ring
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
  have hRPS : RPS d sa sE X ≤ 490 * Z ^ 11 := by
    unfold RPS
    have t1 : d * (LwB d + 1) * 5 * d ^ 3 ≤ Z * (13 * Z ^ 3 + 1) * 5 * Z ^ 3 := by gcongr
    have t2 : d * (2 * ePS d sa sE X + 3) * 5 * d ^ 3 ≤ Z * (2 * (1064 * Z ^ 5) + 3) * 5 * Z ^ 3 := by gcongr
    have t3 : 5 * d ^ 3 ≤ 5 * Z ^ 3 := by gcongr
    have t4 : fuelBnd d * (5 * d ^ 3 + 5 * d) ≤ 37 * Z ^ 8 * (5 * Z ^ 3 + 5 * Z) := by gcongr
    have e1 : Z * (13 * Z ^ 3 + 1) * 5 * Z ^ 3 = 65 * Z ^ 7 + 5 * Z ^ 4 := by ring
    have e2 : Z * (2 * (1064 * Z ^ 5) + 3) * 5 * Z ^ 3 = 10640 * Z ^ 9 + 15 * Z ^ 4 := by ring
    have e4 : 37 * Z ^ 8 * (5 * Z ^ 3 + 5 * Z) = 185 * Z ^ 11 + 185 * Z ^ 9 := by ring
    have g1 : 36 * Z ^ 9 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 9) (k := 11) (by norm_num)
    have g3 : Z ^ 4 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g4 : Z ^ 7 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g7 : Z ^ 3 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hpre : preCostF d d ≤ 8101 * Z ^ 16 := by
    unfold preCostF
    have t1 : 4 * d ^ 2 * d ^ 2 ≤ 4 * Z ^ 2 * Z ^ 2 := by gcongr
    have t2 : 100 * (classBound d + 2) ^ 4 * (d + 1) ^ 4 ≤ 100 * (3 * Z ^ 3) ^ 4 * Z ^ 4 := by
      have : classBound d + 2 ≤ 3 * Z ^ 3 := by omega
      gcongr
    have e1 : 4 * Z ^ 2 * Z ^ 2 = 4 * Z ^ 4 := by ring
    have e2 : 100 * (3 * Z ^ 3) ^ 4 * Z ^ 4 = 8100 * Z ^ 16 := by ring
    have g2 : 4 * Z ^ 4 ≤ Z ^ 16 := by
      have : Z ^ 4 * 6 ^ 12 ≤ Z ^ 16 := by simpa [mul_comm] using pw6 hZ6 (i := 4) (k := 16) (by norm_num)
      omega
    omega
  have hd3 : d ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hd' 3
  have hd2 : d * d ≤ Z ^ 2 := by
    calc d * d ≤ Z * Z := Nat.mul_le_mul hd' hd'
      _ = Z ^ 2 := by ring
  have hdd : d * d * d ≤ Z ^ 3 := by
    calc d * d * d ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hd' hd') hd'
      _ = Z ^ 3 := by ring
  have hc3 : (d + 1) ^ 3 + 1 ≤ 2 * Z ^ 3 := by have := Nat.pow_le_pow_left hd 3; omega
  have hTp : cTp d 0 + 4 * d * d * d + 4 ≤ 7 * Z ^ 3 := by unfold cTp; nlinarith
  have hFl : cFl d 0 ≤ 4 * Z ^ 3 := by unfold cFl cTp; nlinarith
  have hXB : cXBnd d 0 ≤ 6 * Z ^ 3 := by unfold cXBnd; nlinarith
  have hblk : blkBnd d 0 ≤ 3 * Z ^ 3 * (8 * Z ^ 3) := by
    unfold blkBnd
    have h1 : classBound d + 1 ≤ 3 * Z ^ 3 := by omega
    have h2 : 2 * d * d + 6 * d + 8 * d + 2 + cFl d 0 ≤ 8 * Z ^ 3 := by nlinarith
    exact Nat.mul_le_mul h1 h2
  have hcomp : compPS d sa sE X 0 ≤ 292000 * Z ^ 16 := by
    unfold compPS fastPS
    calc ((d + 1) ^ 3 + 1) * (cTp d 0 + 4 * d * d * d + 4) + (preCostF d d + cFl d 0 + RPS d sa sE X +
          cXBnd d 0 + nbPS d sa sE X * (RPS d sa sE X + 4 + cXBnd d 0) + blkBnd d 0)
        ≤ 2 * Z ^ 3 * (7 * Z ^ 3) + (8101 * Z ^ 16 + 4 * Z ^ 3 + 490 * Z ^ 11 + 6 * Z ^ 3 +
          3473 * Z ^ 4 * (490 * Z ^ 11 + 4 + 6 * Z ^ 3) + 3 * Z ^ 3 * (8 * Z ^ 3)) := by gcongr
      _ = 8101 * Z ^ 16 + 1701770 * Z ^ 15 + 490 * Z ^ 11 + 20838 * Z ^ 7 + 38 * Z ^ 6 + 13892 * Z ^ 4 +
          10 * Z ^ 3 := by ring
      _ ≤ 292000 * Z ^ 16 := by
          have g1 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g2 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g3 : Z ^ 6 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g4 : 1296 * Z ^ 7 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 7) (k := 11) (by norm_num)
          have g5 : 1296 * Z ^ 11 ≤ Z ^ 15 := by simpa using pw6 hZ6 (i := 11) (k := 15) (by norm_num)
          have g6 : 6 * Z ^ 15 ≤ Z ^ 16 := by simpa using pw6 hZ6 (i := 15) (k := 16) (by norm_num)
          omega
  unfold CFPS
  have h5 : 4 * d ^ 5 + d * d ≤ 5 * Z ^ 5 := by
    have : d ^ 5 ≤ Z ^ 5 := Nat.pow_le_pow_left hd' 5
    have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have h6 : 4 * d ^ 5 + d * d + compPS d sa sE X 0 ≤ 292001 * Z ^ 16 := by
    have : Z ^ 5 ≤ Z ^ 16 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have : 6 * Z ^ 5 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 5) (k := 6) (by norm_num)
    have : Z ^ 6 ≤ Z ^ 16 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  calc d * (4 * d ^ 5 + d * d + compPS d sa sE X 0) ≤ Z * (292001 * Z ^ 16) := Nat.mul_le_mul hd' h6
    _ = 292001 * Z ^ 17 := by ring

/-! ### The cheap oracle at the parameters of Theorem X′ -/

section Oracle

variable {β Z : ℕ} (h : PH n β Z)
include h

lemma PH.ellBZ : ellB n ≤ 4 * Z ^ 2 := by
  have h1 := h.n3Z
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h.n3; omega⟩
  unfold ellB qW
  simp only [Nat.add_sub_cancel]
  have e : 2 * ((2 * (k + 1) + 1) * k + 4 * (k + 1) + 1) = 4 * (k + 1) * (k + 1) + 6 * (k + 1) := by ring
  rw [e, sq]
  nlinarith

/-- **The bit calculus of the cheap oracle**: `X₀ < 2^{ku}`, `ku ≤ 349 Z⁴`, `ku (m+1) ≤ 698 Z⁶`, `size lamX ≤ 340 Z⁴`,
`precKB ≤ 700 Z⁶`, `bitsBX ≤ 710 Z⁶`. -/
lemma PH.bitsX : ∃ ku : ℕ, X0X n β < 2 ^ ku ∧ ku ≤ 349 * Z ^ 4 ∧ ku * (qW n * n - 1 + 1) ≤ 698 * Z ^ 6 ∧
    Nat.size (lamX n β) ≤ 340 * Z ^ 4 ∧
    precKB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellB n) (lamX n β) ≤ 700 * Z ^ 6 ∧
    bitsBX n β ≤ 710 * Z ^ 6 := by
  have hsV := h.sVX
  have hkS' := h.kS
  have hkB' := h.kbB
  have hl := h.ellBZ
  have hm := h.m1
  have hnZ := h.nZ
  have hZ6 := h.Z6
  unfold X0X bitsBX lamX lamV
  rw [precKB_nat, bitsB_nat]
  set b := Nat.size β with hb
  set S := Sb n β with hSdef
  set ℓ := ellB n with hℓdef
  set m := qW n * n - 1 with hmdef
  set V := VX n β with hVdef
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
  have hkl' : kl ≤ 340 * Z ^ 4 := by
    have : kl = 4 * n + 2 * Nat.size V + 2 * kB + 7 := by simp only [hkl, hkg]; ring
    rw [this]
    have f1 : 6 * Z ^ 3 ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 3) (k := 4) (by norm_num)
    have f3 : 216 * Z ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 1) (k := 4) (by norm_num)
    have f4 : 1296 ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 0) (k := 4) (by norm_num)
    omega
  have hkSl : kS * ℓ ≤ 8 * Z ^ 4 := by
    calc kS * ℓ ≤ (2 * Z ^ 2) * (4 * Z ^ 2) := Nat.mul_le_mul hkS' hl
      _ = 8 * Z ^ 4 := by ring
  have hku' : ku ≤ 349 * Z ^ 4 := by
    have : ku = kl + kS * ℓ + 1 := by simp only [hku]; ring
    rw [this]
    have f3 : 1296 ≤ Z ^ 4 := by simpa using pw6 hZ6 (i := 0) (k := 4) (by norm_num)
    omega
  have hkum : ku * (m + 1) ≤ 698 * Z ^ 6 := by
    calc ku * (m + 1) ≤ (349 * Z ^ 4) * (2 * Z ^ 2) := Nat.mul_le_mul hku' hm
      _ = 698 * Z ^ 6 := by ring
  have f6a : 36 * Z ^ 4 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 4) (k := 6) (by norm_num)
  have f6b : 1296 * Z ^ 2 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 2) (k := 6) (by norm_num)
  have f6c : 46656 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 0) (k := 6) (by norm_num)
  have hkN : kS + 3 + ℓ + (ku + (ku * m + 1)) ≤ 699 * Z ^ 6 := by
    have : kS + 3 + ℓ + (ku + (ku * m + 1)) = kS + ℓ + 4 + ku * (m + 1) := by ring
    rw [this]; omega
  refine ⟨ku, hu, hku', hkum, by omega, by omega, by omega⟩

/-- The rounding precision: `apxPX ≤ 704 Z⁶`. -/
lemma PH.apxPXC : apxPX n β ≤ 704 * Z ^ 6 := by
  obtain ⟨ku, hu, hku, hkum, -, -, -⟩ := h.bitsX
  have hsV := h.sVX
  have hnZ := h.nZ
  have hZ6 := h.Z6
  have hV : VX n β < 2 ^ Nat.size (VX n β) := Nat.lt_size_self _
  have h24 : (24 : ℕ) < 2 ^ 5 := by norm_num
  have hX2 : 2 * X0X n β + 1 < 2 ^ (ku + 2) := by
    rw [pow_succ, pow_succ]; omega
  have hXm := t2_pow (qW n * n - 1) hu
  have hall : 24 * n * VX n β * (2 * X0X n β + 1) * X0X n β ^ (qW n * n - 1) <
      2 ^ (5 + n + Nat.size (VX n β) + (ku + 2) + (ku * (qW n * n - 1) + 1)) :=
    t2_mul (t2_mul (t2_mul (t2_mul h24 (t2_self n)) hV) hX2) hXm
  unfold apxPX
  refine (size_le_t2 hall).trans ?_
  have e : 5 + n + Nat.size (VX n β) + (ku + 2) + (ku * (qW n * n - 1) + 1) =
      ku * (qW n * n - 1 + 1) + n + Nat.size (VX n β) + 8 := by ring
  rw [e]
  have f1 : 36 * Z ^ 4 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 4) (k := 6) (by norm_num)
  have f2 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
  have f3 : 46656 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 0) (k := 6) (by norm_num)
  omega

/-- The bits of a query: `bAX ≤ 720 Z⁶`. -/
lemma PH.bAXC : bAX n β ≤ 720 * Z ^ 6 := by
  obtain ⟨ku, hu, hku, -, -, -, -⟩ := h.bitsX
  have hP := h.apxPXC
  have hsV := h.sVX
  have hnZ := h.nZ
  have hZ6 := h.Z6
  have hsX := size_le_t2 hu
  have hsn : Nat.size n ≤ n := size_le_t2 (t2_self n)
  have f1 : 36 * Z ^ 4 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 4) (k := 6) (by norm_num)
  have f2 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
  have f3 : 46656 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 0) (k := 6) (by norm_num)
  unfold bAX
  omega

/-- **The charge of one query**: `CoAX ≤ 49300000 Z¹³`. -/
theorem PH.CoAXC : CoAX n β ≤ 49300000 * Z ^ 13 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hl := h.ellBZ
  have hbA := h.bAXC
  obtain ⟨-, -, -, -, hsl, -, -⟩ := h.bitsX
  have hsZ : Nat.size Z ≤ Z := size_le_t2 (t2_self Z)
  have h2 : Z < 2 ^ Nat.size Z := Nat.lt_size_self Z
  have h3 : Z * Z < 2 ^ Nat.size Z * 2 ^ Nat.size Z := Nat.mul_lt_mul'' h2 h2
  have hm : qW n * n - 1 < 2 ^ (1 + Nat.size Z + Nat.size Z) := by
    have h1 : qW n * n - 1 + 1 ≤ 2 * Z ^ 2 := h.m1
    have h4 : (2 : ℕ) ^ (1 + Nat.size Z + Nat.size Z) = 2 * (2 ^ Nat.size Z * 2 ^ Nat.size Z) := by
      rw [pow_add, pow_add, pow_one]; ring
    rw [h4]
    have : Z ^ 2 = Z * Z := sq Z
    omega
  have hsm : Nat.size (qW n * n - 1) ≤ 2 * Z + 1 := by
    have := size_le_t2 hm; omega
  have hlw : ellB n < 2 ^ (2 + Nat.size Z + Nat.size Z) := by
    have h4 : (2 : ℕ) ^ (2 + Nat.size Z + Nat.size Z) = 4 * (2 ^ Nat.size Z * 2 ^ Nat.size Z) := by
      rw [pow_add, pow_add]; ring
    rw [h4]
    have : Z ^ 2 = Z * Z := sq Z
    omega
  have hsw : Nat.size (ellB n) ≤ 2 * Z + 2 := by
    have := size_le_t2 hlw; omega
  have hfac : 8 * n + 2 * Nat.size (qW n * n - 1) + 2 * Nat.size (ellB n) + 16 ≤ 20 * Z := by omega
  have T1 : 16 * (ellB n + 1) ^ 2 * (Nat.size (lamX n β) + 3) ^ 2 ≤ 16 * 25 * 116281 * Z ^ 12 := by
    have a1 : ellB n + 1 ≤ 5 * Z ^ 2 := by
      have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have a2 : Nat.size (lamX n β) + 3 ≤ 341 * Z ^ 4 := by
      have : 3 ≤ Z ^ 4 := by
        have := pw6 hZ6 (i := 0) (k := 4) (by norm_num); simp at this; omega
      omega
    calc 16 * (ellB n + 1) ^ 2 * (Nat.size (lamX n β) + 3) ^ 2 ≤
        16 * (5 * Z ^ 2) ^ 2 * (341 * Z ^ 4) ^ 2 := by gcongr
      _ = 16 * 25 * 116281 * Z ^ 12 := by ring
  have T2 : (8 * n + 2 * Nat.size (qW n * n - 1) + 2 * Nat.size (ellB n) + 16) * (2 * bAX n β) ^ 2 ≤
      20 * 2073600 * Z ^ 13 := by
    calc _ ≤ (20 * Z) * (2 * (720 * Z ^ 6)) ^ 2 := by gcongr
      _ = 20 * 2073600 * Z ^ 13 := by ring
  have g : 6 * Z ^ 12 ≤ Z ^ 13 := by simpa using pw6 hZ6 (i := 12) (k := 13) (by norm_num)
  unfold CoAX
  norm_num at T1 T2 ⊢
  omega

/-- The point: `setupAX ≤ 11309·10⁶ Z²⁴`. -/
theorem PH.setupAXC : setupAX n β ≤ 11309 * 10 ^ 6 * Z ^ 24 := by
  obtain ⟨-, -, -, -, -, hk, hb⟩ := h.bitsX
  have hq := h.qn
  have hn2 : n + 2 ≤ Z := by have := h.n3Z; omega
  have hZ6 := h.Z6
  unfold setupAX setupCost1
  have hb' : bitsB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellB n) (lamX n β) ≤ 710 * Z ^ 6 := hb
  calc (precKB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellB n) (lamX n β) + 2) * (n + 2) ^ 2 *
        (qW n * (n + 1) * (bitsB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellB n) (lamX n β) + 1)) ^ 2 ≤
      (702 * Z ^ 6) * Z ^ 2 * ((2 * Z ^ 2) * (711 * Z ^ 6)) ^ 2 := by
        have : 2 ≤ 2 * Z ^ 6 := by
          have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ (by omega)
          omega
        have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ (by omega)
        gcongr <;> omega
    _ = 702 * 4 * 505521 * Z ^ 24 := by ring
    _ ≤ 11309 * 10 ^ 6 * Z ^ 24 := Nat.mul_le_mul_right _ (by norm_num)

/-- The basis values of one run: `cBasX ≤ 17581 Z²⁷`. -/
theorem PH.cBasXC : cBasX n β ≤ 17581 * Z ^ 27 := by
  obtain ⟨-, -, -, -, -, -, hbits⟩ := h.bitsX
  have hP := h.apxPXC
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hl := h.ellBZ
  have a1 : ellB n + 1 ≤ 5 * Z ^ 2 := by
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have a2 : ellB n * (bitsBX n β + 1) + apxPX n β + 1 ≤ 2864 * Z ^ 8 := by
    have b1 : ellB n * (bitsBX n β + 1) ≤ (4 * Z ^ 2) * (711 * Z ^ 6) := Nat.mul_le_mul hl (by
      have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ (by omega)
      omega)
    have e : (4 * Z ^ 2) * (711 * Z ^ 6) = 2844 * Z ^ 8 := by ring
    have f : 704 * Z ^ 6 + 1 ≤ 20 * Z ^ 8 := by
      have : 36 * Z ^ 6 ≤ Z ^ 8 := by simpa using pw6 hZ6 (i := 6) (k := 8) (by norm_num)
      have : 1 ≤ Z ^ 8 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  unfold cBasX
  calc 2 * (n * (2 * (ellB n + 1) ^ 2 * (ellB n * (bitsBX n β + 1) + apxPX n β + 1) ^ 2)) ≤
      2 * (Z * (2 * (5 * Z ^ 2) ^ 2 * (2864 * Z ^ 8) ^ 2)) := by gcongr
    _ = 820249600 * Z ^ 21 := by ring
    _ ≤ 17581 * (6 ^ 6 * Z ^ 21) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 17581 * Z ^ 27 := Nat.mul_le_mul_left _ (pw6 hZ6 (i := 21) (k := 27) (by norm_num))

/-- The counted fuel: `NNX + 2 ≤ 510000001 Z⁸`. -/
theorem PH.NNXC : NNX n β + 2 ≤ 510000001 * Z ^ 8 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hX := h.xnX
  have h1 : XN n β + n + 1 ≤ 17 * Z ^ 3 := by
    have : Z + 1 ≤ Z ^ 3 := by
      have : 36 * Z ≤ Z ^ 3 := by simpa using pw6 hZ6 (i := 1) (k := 3) (by norm_num)
      omega
    omega
  have h2 : n ^ 5 ≤ Z ^ 5 := Nat.pow_le_pow_left hnZ 5
  unfold NNX
  calc 30000000 * n ^ 5 * (XN n β + n + 1) + 2 ≤ 30000000 * Z ^ 5 * (17 * Z ^ 3) + 2 := by gcongr
    _ = 510000000 * Z ^ 8 + 2 := by ring
    _ ≤ 510000001 * Z ^ 8 := by
        have : 2 ≤ Z ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Z)
        omega

end Oracle

end QuiverMutation.E2E.A
