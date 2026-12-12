import QuiverMutation.SkewUG.AccelGoodCostS
import QuiverMutation.SkewSel.CertSizeS

/-!
# The input-frame ACCEL-R runs in polynomial time (SKEWAFF5)

With `Bn = SkewSel.BnCS n β D` (the species cap of the certificate stage) and `s = size β + size D`:
* bit sizes (`Caps.Bd` calculus): `size_kBS_good` (the bisection length of the affine macro) and `size_VaccS`
  (the entries of the queried vectors) are `O((n+1)⁵ (s+1))`;
* **`cAccS_le`**: the cost bound `cAccS n (aS β D) Bn Co` of `cost_accel_at_goodS` is at most
  `K · Z^k · (Co + 1)` with explicit numerals `K, k` and `Z = n + size β + size D + 3`.
-/

namespace QuiverMutation.SkewUG.AccS

open Caps Accel

variable {n : ℕ}

/-! ### Bit sizes -/

lemma bd_of_le {n s X Y c k : ℕ} (h : X ≤ Y) (hY : Bd n s Y c k) : Bd n s X c k := h.trans hY

lemma bd_const {n s c j : ℕ} (h : c ≤ 2 ^ j) : Bd n s c j 0 := by
  unfold Bd
  refine h.trans (Nat.pow_le_pow_right two_pos ?_)
  rw [pow_zero, one_mul]
  exact Nat.le_mul_of_pos_right j (Nat.succ_pos s)

lemma bd_powN (n s j : ℕ) : Bd n s ((n + 1) ^ j) j 1 := by
  unfold Bd
  have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  calc (n + 1) ^ j ≤ (2 ^ (n + 1)) ^ j := Nat.pow_le_pow_left h1.le j
    _ = 2 ^ (j * (n + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (j * ((n + 1) ^ 1 * (s + 1))) := Nat.pow_le_pow_right two_pos (by
        rw [pow_one]; exact Nat.mul_le_mul_left j (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)))

lemma two_pow_size_le (m : ℕ) : 2 ^ Nat.size m ≤ 2 * m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hs : 0 < Nat.size m := Nat.size_pos.2 hm
    have h1 : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.1 (by omega)
    have : 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by rw [← pow_succ']; congr 1; omega
    omega

lemma size_of_bd {n s X c k : ℕ} (h : Bd n s X c k) : Nat.size X ≤ (c + 1) * (n + 1) ^ k * (s + 1) := by
  unfold Bd at h
  rw [Nat.size_le]
  have hM := Bd.one_le_M n s k
  calc X ≤ 2 ^ (c * ((n + 1) ^ k * (s + 1))) := h
    _ < 2 ^ ((c + 1) * (n + 1) ^ k * (s + 1)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

section Bits

variable (n β D : ℕ)

/-- The bit-size data of the run at `Bn = SkewSel.BnCS n β D`. -/
lemma bd_pieces :
    let s := Nat.size β + Nat.size D
    let Bn := SkewSel.BnCS n β D
    Bd n s (2 ^ Nat.size Bn + 1) 87 5 ∧ Bd n s (eS n Bn) 170 5 ∧ Bd n s (n * n * aS β D) 5 5 ∧
      Bd n s (VL n (aS β D) (eS n Bn)) 688 5 := by
  intro s Bn
  obtain ⟨hb0, hD⟩ := SkewSel.bd_size_sum n β D
  have hBn : Bd n s Bn 84 4 := SkewSel.bd_BnCS n β D
  have h2X : Bd n s (2 ^ Nat.size Bn + 1) 87 5 := by
    have := ((((Bd.two (n := n) (s := s)).mono le_rfl (by omega : 0 ≤ 4)).mul hBn).add_one).add_one
    exact bd_of_le (by have := two_pow_size_le Bn; omega) (this.mono le_rfl (by omega))
  have hE : Bd n s (eS n Bn) 170 5 := by
    have hmax : Bd n s (max 1 Bn) 85 4 := bd_of_le (by omega) hBn.one_add
    have hpow : Bd n s (max 1 Bn ^ n) 85 5 := hmax.pow (by omega)
    have := (hBn.mono le_rfl (by omega : 4 ≤ 5)).mul (((Bd.fact n s).mono le_rfl (by omega)).mul hpow)
    exact this
  have ha : Bd n s (aS β D) 3 0 := by
    have hb1 : Bd n s (β + 1) 1 0 := by rw [add_comm]; exact hb0
    exact (Bd.two.mul hD).mul hb1
  have hnna : Bd n s (n * n * aS β D) 5 5 := by
    have := ((Bd.nat n s).mul (Bd.nat n s)).mul (ha.mono le_rfl (by omega : 0 ≤ 1))
    exact this.mono le_rfl (by omega)
  refine ⟨h2X, hE, hnna, ?_⟩
  unfold VL
  have h1 := (Bd.two.mono le_rfl (by omega : 0 ≤ 5)).mul hE
  have h2 := ((Bd.two.mono le_rfl (by omega : 0 ≤ 5)).mul ((hnna.mul hE).mul hE)).mul hE
  have := h1.add h2
  exact this

/-- **The bisection length of the affine macro** at the run parameters is `O((n+1)⁵ (s+1))`. -/
theorem size_kBS_good :
    kBS n (Nat.size (SkewSel.BnCS n β D)) (PbS n (aS β D) (VL n (aS β D) (eS n (SkewSel.BnCS n β D))) (Nat.size (SkewSel.BnCS n β D))) ≤
      1706 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1) := by
  set s := Nat.size β + Nat.size D
  set Bn := SkewSel.BnCS n β D
  obtain ⟨h2X, -, hnna, hVL⟩ := bd_pieces n β D
  have h4 : Bd n s 4 2 0 := bd_const (by norm_num)
  have hK : Bd n s (Kper n) 12 1 := by
    have := (h4.mono le_rfl (by omega : 0 ≤ 1)).mul (bd_powN n s 10)
    unfold Kper; exact this
  have hDc : Bd n s (Dcap n) 14 1 := by
    have := ((bd_const (n := n) (s := s) (show 13 ≤ 2 ^ 4 by norm_num)).mono le_rfl (by omega : 0 ≤ 1)).mul
      (bd_powN n s 10)
    unfold Dcap; exact this
  have hU : Bd n s (UBS n (Nat.size Bn)) 117 5 := by
    have h3 : Bd n s 3 2 0 := bd_const (by norm_num)
    have := (((h2X.mul (hK.mono le_rfl (by omega))).mul ((Bd.two.mono le_rfl (by omega)).mul
      (hDc.mono le_rfl (by omega)))).add (h3.mono le_rfl (by omega)))
    unfold UBS; exact this.mono (by norm_num) le_rfl
  have hWS : Bd n s (WS (VL n (aS β D) (eS n Bn)) (Nat.size Bn)) 775 5 := by
    have := hVL.mul h2X
    unfold WS; exact this
  have hPb : Bd n s (PbS n (aS β D) (VL n (aS β D) (eS n Bn)) (Nat.size Bn)) 1556 5 := by
    have := (Bd.two.mono le_rfl (by omega : 0 ≤ 5)).mul ((hnna.mul hWS).mul hWS)
    unfold PbS; exact this
  have hH : Bd n s (HBS n (PbS n (aS β D) (VL n (aS β D) (eS n Bn)) (Nat.size Bn))) 1587 5 := by
    have h41 : Bd n s (1 + 4 * (n + 1) ^ 10) 13 1 := ((h4.mono le_rfl (by omega)).mul (bd_powN n s 10)).one_add
    have := (((((Bd.nat n s).mono le_rfl (by omega)).mul (((h4.mono le_rfl (by omega)).mul
      (hDc.mono le_rfl (by omega))).mul hPb)).mul (h41.mono le_rfl (by omega))).add_one)
    unfold HBS; exact this
  have hsz := size_of_bd (hU.mul hH)
  unfold kBS
  calc Nat.size (UBS n (Nat.size Bn) * HBS n _) + 1 ≤ (117 + 1587 + 1) * (n + 1) ^ 5 * (s + 1) + 1 := by omega
    _ ≤ 1706 * (n + 1) ^ 5 * (s + 1) := by have := Bd.one_le_M n s 5; nlinarith

/-- **The entries of the queried vectors** have `O((n+1)⁵ (s+1))` bits. -/
theorem size_VaccS : Nat.size (VaccS n (aS β D) (SkewSel.BnCS n β D)) ≤ 4584 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1) := by
  set s := Nat.size β + Nat.size D
  set Bn := SkewSel.BnCS n β D
  obtain ⟨h2X, hE, hnna, hVL⟩ := bd_pieces n β D
  have hBn : Bd n s Bn 84 4 := SkewSel.bd_BnCS n β D
  have hqV : Bd n s (qV n (aS β D) (eS n Bn)) 522 5 := by
    have h8 : Bd n s 8 3 0 := bd_const (by norm_num)
    have hE1 := hE.add_one
    have := (hnna.add (h8.mono le_rfl (by omega : 0 ≤ 5))).mul (hE1.mul (hE1.mul hE1))
    unfold qV; rw [pow_three]; exact this
  have hVR : Bd n s (VR n (aS β D) (eS n Bn) Bn) 952 5 := by
    have h21 : Bd n s 21 5 0 := bd_const (by norm_num)
    have h6 : Bd n s 6 3 0 := bd_const (by norm_num)
    have hR : Bd n s (6 * Bn + 1) 88 5 := ((h6.mono le_rfl (by omega)).mul (hBn.mono le_rfl (by omega))).add_one
    have := hVL.add ((h21.mono le_rfl (by omega)).mul (hE.mul hR))
    unfold VR VA; exact this
  have hW : Bd n s (VL n (aS β D) (eS n Bn) * (2 ^ Nat.size Bn + 1)) 775 5 := by
    have := hVL.mul h2X
    exact this
  have hVw : Bd n s (VwS n (aS β D) (VL n (aS β D) (eS n Bn) * (2 ^ Nat.size Bn + 1))) 3107 5 := by
    have := (((Bd.two.mono le_rfl (by omega : 0 ≤ 5)).mul ((hnna.mul hW).mul hW)).mul hW).add hW
    unfold VwS; exact this
  have hV : Bd n s (VaccS n (aS β D) Bn) 4583 5 := by
    have := (hqV.add hVR).add hVw
    unfold VaccS; exact this
  exact size_of_bd hV

end Bits

/-! ### Polynomial bounds -/

/-- `X ≤ c · Z^k`. -/
def PB (Z X c k : ℕ) : Prop := X ≤ c * Z ^ k

/-- `X ≤ c · Z^k · (Co + 1)`. -/
def PC (Z Co X c k : ℕ) : Prop := X ≤ c * Z ^ k * (Co + 1)

section PBounds

variable {Z Co X Y c c' k k' : ℕ}

lemma PB.mono (h : PB Z X c k) (hZ : 1 ≤ Z) (hc : c ≤ c') (hk : k ≤ k') : PB Z X c' k' :=
  h.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right hZ hk))

lemma PB.add (h1 : PB Z X c k) (h2 : PB Z Y c' k) : PB Z (X + Y) (c + c') k := by
  unfold PB at *; rw [add_mul]; exact Nat.add_le_add h1 h2

lemma PB.mul (h1 : PB Z X c k) (h2 : PB Z Y c' k') : PB Z (X * Y) (c * c') (k + k') := by
  unfold PB at *
  calc X * Y ≤ (c * Z ^ k) * (c' * Z ^ k') := Nat.mul_le_mul h1 h2
    _ = c * c' * Z ^ (k + k') := by ring

lemma PB.const (c : ℕ) : PB Z c c 0 := by unfold PB; simp

lemma PC.mono (h : PC Z Co X c k) (hZ : 1 ≤ Z) (hc : c ≤ c') (hk : k ≤ k') : PC Z Co X c' k' :=
  h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.pow_le_pow_right hZ hk)))

lemma PC.add (h1 : PC Z Co X c k) (h2 : PC Z Co Y c' k) : PC Z Co (X + Y) (c + c') k := by
  unfold PC at *; rw [add_mul, add_mul]; exact Nat.add_le_add h1 h2

lemma PC.mulP (h1 : PB Z X c k) (h2 : PC Z Co Y c' k') : PC Z Co (X * Y) (c * c') (k + k') := by
  unfold PB PC at *
  calc X * Y ≤ (c * Z ^ k) * (c' * Z ^ k' * (Co + 1)) := Nat.mul_le_mul h1 h2
    _ = c * c' * Z ^ (k + k') * (Co + 1) := by ring

lemma PC.mulP' (h1 : PC Z Co X c k) (h2 : PB Z Y c' k') : PC Z Co (X * Y) (c * c') (k + k') := by
  rw [mul_comm X Y, mul_comm c c', add_comm k k']; exact PC.mulP h2 h1

lemma PC.ofP (h : PB Z X c k) : PC Z Co X c k := h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

lemma PC.co : PC Z Co Co 1 0 := by unfold PC; simp

lemma PC.of_le (h : X ≤ Y) (hY : PC Z Co Y c k) : PC Z Co X c k := h.trans hY

end PBounds

lemma cFastS_eq (n : ℕ) : cFastS n = 240 * (n + 1) ^ 33 + 1144 * (n + 1) ^ 32 + 120 * (n + 1) ^ 23 +
    216 * (n + 1) ^ 22 + 120 * (n + 1) ^ 13 + 108 * (n + 1) ^ 12 + 11 * (n + 1) ^ 11 + 11 * (n + 1) ^ 3 +
    141 * (n + 1) ^ 2 + 35 * (n + 1) + 3 := by
  unfold cFastS FkN FtN Kn; ring


section Poly

set_option linter.unusedSectionVars false

variable {n Z Co : ℕ} (hZ : 1 ≤ Z) (hnZ : n + 1 ≤ Z)
include hZ hnZ

lemma pb_n : PB Z n 1 1 := by unfold PB; rw [pow_one, one_mul]; omega

lemma pb_N : PB Z (n + 1) 1 1 := by unfold PB; rw [pow_one, one_mul]; exact hnZ

lemma pb_Nk (j : ℕ) : PB Z ((n + 1) ^ j) 1 j := by
  unfold PB; rw [one_mul]; exact Nat.pow_le_pow_left hnZ j

lemma pb_nk (j : ℕ) : PB Z (n ^ j) 1 j := by
  unfold PB; rw [one_mul]; exact Nat.pow_le_pow_left (by omega) j

lemma pb_mexp {Bn : ℕ} (hSB : PB Z (Nat.size Bn) 85 5) : PB Z (UGStrategy.mexp 2310 Bn) (2310 * 98) 5 := by
  have hz5 : 1 ≤ Z ^ 5 := Nat.one_le_pow _ _ hZ
  have hl : Nat.log 2 (2310 * Bn) ≤ 12 + Nat.size Bn := by
    rcases Nat.eq_zero_or_pos Bn with h | h
    · rw [h]; simp
    · refine (Nat.log_lt_of_lt_pow (by positivity) ?_).le
      have h1 := Nat.lt_size_self Bn
      calc 2310 * Bn < 2 ^ 12 * 2 ^ Nat.size Bn := by omega
        _ = 2 ^ (12 + Nat.size Bn) := by rw [pow_add]
  have h1 := hSB
  unfold PB at h1 ⊢
  unfold UGStrategy.mexp
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2310 (by omega)

lemma pb_ubd {Bn : ℕ} (hSB : PB Z (Nat.size Bn) 85 5) : PB Z (ubdS n Bn) 452763 16 := by
  have h2m := ((PB.const 2).mul (pb_mexp hZ hnZ hSB)).add ((PB.const 2).mono hZ le_rfl (by norm_num : 0 ≤ 0 + 5))
  have := ((pb_n hZ hnZ).mono hZ le_rfl (by norm_num : 1 ≤ 1 + (10 + (0 + 5)))).add
    ((pb_N hZ hnZ).mul ((pb_Nk hZ hnZ 10).mul h2m))
  unfold ubdS; exact this.mono hZ (by norm_num) (by norm_num)

lemma pb_fac {Bn : ℕ} (hSB : PB Z (Nat.size Bn) 85 5) : PB Z ((budS n Bn + 1) * (n + 1) + n) 38937791 24 := by
  have hn := pb_n hZ hnZ
  have hbud : PB Z (budS n Bn) 38937789 23 := by
    have hnS := hn.mul hSB
    have h1 := (pb_ubd hZ hnZ hSB).add ((PB.const 1).mono hZ le_rfl (by norm_num : 0 ≤ 16))
    have h2 := hnS.add ((PB.const 1).mono hZ le_rfl (by norm_num : 0 ≤ 1 + 5))
    have h3 := (hn.mul h1).mul h2
    have := (hnS.mono hZ le_rfl (by norm_num : 1 + 5 ≤ 1 + 16 + (1 + 5))).add h3
    unfold budS; exact this.mono hZ (by norm_num) (by norm_num)
  have h1 := hbud.add ((PB.const 1).mono hZ le_rfl (by norm_num : 0 ≤ 23))
  have := (h1.mul (pb_N hZ hnZ)).add (hn.mono hZ le_rfl (by norm_num : 1 ≤ 23 + 1))
  exact this.mono hZ (by norm_num) (by norm_num)

lemma pb_fast : PB Z (cFastS n) 2149 33 := by
  have hp : ∀ j ≤ 33, (n + 1) ^ j ≤ Z ^ 33 := fun j hj =>
    (Nat.pow_le_pow_left hnZ j).trans (Nat.pow_le_pow_right hZ hj)
  have h1 : n + 1 ≤ Z ^ 33 := by simpa using hp 1 (by norm_num)
  have h0 : 1 ≤ Z ^ 33 := Nat.one_le_pow _ _ hZ
  unfold PB; rw [cFastS_eq]
  have := hp 33 le_rfl; have := hp 32 (by norm_num); have := hp 23 (by norm_num); have := hp 22 (by norm_num)
  have := hp 13 (by norm_num); have := hp 12 (by norm_num); have := hp 11 (by norm_num)
  have := hp 3 (by norm_num); have := hp 2 (by norm_num)
  linarith

lemma pb_4n3 : PB Z (4 * n * n * n) 4 3 := by
  have hn := pb_n hZ hnZ
  have := (((PB.const 4).mul hn).mul hn).mul hn; exact this.mono hZ (by norm_num) (by norm_num)

lemma pc_tp : PC Z Co (cTpS n Co) 7 3 := by
  have hn := pb_n hZ hnZ
  have h2 := ((PC.co (Z := Z) (Co := Co)).mono hZ le_rfl (by norm_num : 0 ≤ 0 + 1)).add (PC.ofP ((PB.const 2).mul hn))
  have := (PC.ofP (pb_4n3 hZ hnZ)).add ((PC.mulP hn h2).mono hZ le_rfl (by norm_num : 1 + (0 + 1) ≤ 3))
  unfold cTpS; exact this.mono hZ (by norm_num) le_rfl

lemma pc_fl : PC Z Co (cFlS n Co) 8 3 := by
  have := (pc_tp (Co := Co) hZ hnZ).add ((PC.co (Z := Z) (Co := Co)).mono hZ le_rfl (by norm_num : 0 ≤ 3))
  unfold cFlS; exact this.mono hZ (by norm_num) le_rfl

lemma pc_r2 {Bn : ℕ} (hSB : PB Z (Nat.size Bn) 85 5) : PC Z Co (cR2 n Co Bn (fuelR2 Bn)) 17400 7 := by
  have hz5 : 1 ≤ Z ^ 5 := Nat.one_le_pow _ _ hZ
  have hlog : Nat.log 2 Bn ≤ Nat.size Bn := by
    rcases Nat.eq_zero_or_pos Bn with h | h
    · rw [h]; simp
    · exact (Nat.log_lt_of_lt_pow h.ne' (Nat.lt_size_self Bn)).le
  have h1 : PB Z (100 * (Nat.log 2 Bn + 2)) 8700 5 := by
    have := hSB; unfold PB at this ⊢; omega
  have hq : PB Z (n * n + n + 1) 1 2 := by
    have := Nat.pow_le_pow_left hnZ 2; unfold PB; nlinarith
  have h2 := (PC.ofP (Co := Co) hq).add ((PC.co (Z := Z) (Co := Co)).mono hZ le_rfl (by norm_num : 0 ≤ 2))
  have h2' : PC Z Co (n * n + n + Co + 1) (1 + 1) 2 := PC.of_le (by omega) h2
  exact PC.of_le (cR2_le n Co Bn) ((PC.mulP h1 h2').mono hZ (by norm_num) (by norm_num))

lemma pc_top : PC Z Co (cTop n Co) 2 2 := by
  have hn := pb_n hZ hnZ
  have h2 := ((PC.co (Z := Z) (Co := Co)).mono hZ le_rfl (by norm_num : 0 ≤ 1)).add (PC.ofP (Co := Co) hn)
  have := PC.mulP hn h2; unfold cTop; exact this.mono hZ (by norm_num) (by norm_num)

lemma pc_find {Bn : ℕ} (hSB : PB Z (Nat.size Bn) 85 5) : PC Z Co (cFindS n Co Bn (fuelR2 Bn)) 17409 9 := by
  have hn := pb_n hZ hnZ
  have h8 := ((PB.const 8).mul hn).mul hn
  have hin := ((PC.ofP (Co := Co) h8).mono hZ le_rfl (by norm_num : 0 + 1 + 1 ≤ 7)).add
    ((pc_r2 hZ hnZ hSB).add ((PC.co (Z := Z) (Co := Co)).mono hZ le_rfl (by norm_num : 0 ≤ 7)))
  have := PC.mulP (hn.mul hn) hin
  unfold cFindS; exact this.mono hZ (by norm_num) (by norm_num)

lemma pc_core {k : ℕ} (hk : PB Z k 1706 6) : PC Z Co (cCoreS n n k Co) 14700736 39 := by
  have hn := pb_n hZ hnZ
  have hFl := pc_fl (Co := Co) hZ hnZ
  have hA : PC Z Co (2 * n + 2 + cFlS n Co) 12 3 := by
    have h1 := ((PB.const 2).mul hn).add ((PB.const 2).mono hZ le_rfl (by norm_num : 0 ≤ 0 + 1))
    have := ((PC.ofP (Co := Co) h1).mono hZ le_rfl (by norm_num : 0 + 1 ≤ 3)).add hFl
    exact this.mono hZ (by norm_num) le_rfl
  have hrcC : PC Z Co (rcS n) 8596 33 := by
    have := (PB.const 4).mul (pb_fast hZ hnZ)
    unfold rcS; exact PC.ofP (this.mono hZ (by norm_num) (by norm_num))
  have hB := (hrcC.add (PC.ofP ((PB.const 4).mono hZ le_rfl (by norm_num : 0 ≤ 33)))).add
    (hA.mono hZ le_rfl (by norm_num : 3 ≤ 33))
  have hkB := PC.mulP hk hB
  have hP10 := (pb_Nk hZ hnZ 10).add ((PB.const 1).mono hZ le_rfl (by norm_num : 0 ≤ 10))
  have h20 := ((((PB.const 4).mul hn).mul hn).add (((PB.const 8).mul hn).mono hZ le_rfl
    (by norm_num : 0 + 1 ≤ 0 + 1 + 1))).add ((PB.const 8).mono hZ le_rfl (by norm_num : 0 ≤ 0 + 1 + 1))
  have hC := ((PC.ofP (Co := Co) h20).mono hZ le_rfl (by norm_num : 0 + 1 + 1 ≤ 3)).add hFl
  have hD := PC.mulP hP10 hC
  have := (((hrcC.mono hZ le_rfl (by norm_num : 33 ≤ 6 + 33)).add
    (hA.mono hZ le_rfl (by norm_num : 3 ≤ 6 + 33))).add hkB).add
    (hD.mono hZ le_rfl (by norm_num : 10 + 3 ≤ 6 + 33))
  unfold cCoreS; exact this.mono hZ (by norm_num) (by norm_num)

lemma pc_CFS {a E X : ℕ} (hk : PB Z (kBS n X (PbS n a E X)) 1706 6) :
    PC Z Co (CFS n a E X Co) 14702932 40 := by
  have hn := pb_n hZ hnZ
  have h4n3 := pb_4n3 hZ hnZ
  have hFastB : PC Z Co (cFastBS n a E X Co) 14702897 39 := by
    have := ((((PC.ofP (Co := Co) (pb_fast hZ hnZ)).mono hZ le_rfl (by norm_num : 33 ≤ 39)).add
      ((PC.ofP (Co := Co) h4n3).mono hZ le_rfl (by norm_num : 3 ≤ 39))).add
      ((pc_fl hZ hnZ).mono hZ le_rfl (by norm_num : 3 ≤ 39))).add (pc_core hZ hnZ hk)
    unfold cFastBS; exact this.mono hZ (by norm_num) le_rfl
  have hComp : PC Z Co (cCompS n a E X Co) 14702927 39 := by
    have hP8 := (pb_Nk hZ hnZ 8).add ((PB.const 1).mono hZ le_rfl (by norm_num : 0 ≤ 8))
    have hin := ((pc_tp (Co := Co) hZ hnZ).add (PC.ofP h4n3)).add
      (PC.ofP ((PB.const 4).mono hZ le_rfl (by norm_num : 0 ≤ 3)))
    have := ((PC.mulP hP8 hin).mono hZ le_rfl (by norm_num : 8 + 3 ≤ 39)).add hFastB
    unfold cCompS; exact this.mono hZ (by norm_num) le_rfl
  have h5 := (PB.const 4).mul (pb_nk hZ hnZ 5)
  have hin := (((PC.ofP (Co := Co) h5).mono hZ le_rfl (by norm_num : 0 + 5 ≤ 39)).add
    ((PC.ofP (Co := Co) (hn.mul hn)).mono hZ le_rfl (by norm_num : 1 + 1 ≤ 39))).add hComp
  have := PC.mulP hn hin
  unfold CFS; exact this.mono hZ (by norm_num) (by norm_num)

lemma pc_iter {Bn Ca Ub : ℕ} (hSB : PB Z (Nat.size Bn) 85 5) (hCa : PC Z Co Ca 14702932 40)
    (hUb : PB Z Ub 452763 16) :
    PC Z Co (cIterS n Co Bn (fuelR2 Bn) Ca Ub) (34820 + 452764 * (2310 ^ 10 + 14702943)) 56 := by
  have hn := pb_n hZ hnZ
  have hpsd : PB Z (psdCostS n) (2310 ^ 10) 12 := by
    unfold PB psdCostS; rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnZ 12)
  have hRed : PC Z Co (cRedStepS n Co Ca) (2310 ^ 10 + 14702943) 40 := by
    have := ((((pc_tp (Co := Co) hZ hnZ).add (PC.ofP (pb_4n3 hZ hnZ))).mono hZ le_rfl (by norm_num : 3 ≤ 40)).add
      ((PC.ofP (Co := Co) hpsd).mono hZ le_rfl (by norm_num : 12 ≤ 40))).add hCa
    unfold cRedStepS; exact this.mono hZ (by norm_num) le_rfl
  have hUb1 := hUb.add ((PB.const 1).mono hZ le_rfl (by norm_num : 0 ≤ 16))
  have h1 := (hn.mul hn).mul hn
  have h8 := ((PB.const 8).mul hn).mul hn
  have := ((((((PC.ofP (Co := Co) h1).mono hZ le_rfl (by norm_num : 1 + 1 + 1 ≤ 56)).add
    ((pc_find hZ hnZ hSB).mono hZ le_rfl (by norm_num : 9 ≤ 56))).add
    ((PC.ofP (Co := Co) h8).mono hZ le_rfl (by norm_num : 0 + 1 + 1 ≤ 56))).add
    ((pc_r2 hZ hnZ hSB).mono hZ le_rfl (by norm_num : 7 ≤ 56))).add
    ((pc_top hZ hnZ).mono hZ le_rfl (by norm_num : 2 ≤ 56))).add (PC.mulP hUb1 hRed)
  unfold cIterS; exact this.mono hZ (by norm_num) (by norm_num)

end Poly

/-- **The input-frame ACCEL-R runs in polynomial time**: the cost bound of `cost_accel_at_goodS` at
`Bn = BnCS n β D` is at most `10⁵⁰ · Z⁸⁰ · (Co + 1)` with `Z = n + size β + size D + 3`, where `Co` bounds the cost
of an oracle query (on vectors with entries `≤ VaccS`, of `O((n+1)⁵(size β + size D + 1))` bits by `size_VaccS`). -/
theorem cAccS_le (n β D Co : ℕ) :
    cAccS n (aS β D) (SkewSel.BnCS n β D) Co ≤
      10 ^ 50 * (n + Nat.size β + Nat.size D + 3) ^ 80 * (Co + 1) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = n + Nat.size β + Nat.size D + 3 := ⟨_, rfl⟩
  rw [← hZdef]
  have hZ : 1 ≤ Z := by omega
  have hnZ : n + 1 ≤ Z := by omega
  have hsZ : Nat.size β + Nat.size D + 1 ≤ Z := by omega
  have hSB : PB Z (Nat.size (SkewSel.BnCS n β D)) 85 5 := by
    have h1 := size_of_bd (SkewSel.bd_BnCS n β D)
    unfold PB
    calc _ ≤ 85 * (n + 1) ^ 4 * (Nat.size β + Nat.size D + 1) := h1
      _ ≤ 85 * Z ^ 4 * Z := by gcongr
      _ = 85 * Z ^ 5 := by ring
  have hk : PB Z (kBS n (Nat.size (SkewSel.BnCS n β D)) (PbS n (aS β D)
      (VL n (aS β D) (eS n (SkewSel.BnCS n β D))) (Nat.size (SkewSel.BnCS n β D)))) 1706 6 := by
    have h1 := size_kBS_good n β D
    unfold PB
    calc _ ≤ 1706 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1) := h1
      _ ≤ 1706 * Z ^ 5 * Z := by gcongr
      _ = 1706 * Z ^ 6 := by ring
  have hIt := pc_iter hZ hnZ hSB (pc_CFS (Co := Co) hZ hnZ hk) (pb_ubd hZ hnZ hSB)
  have := PC.mulP' hIt (pb_fac hZ hnZ hSB)
  unfold cAccS
  exact this.mono hZ (by norm_num) (by norm_num)

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew in
/-- **The input-frame ACCEL-R at the certificate-stage parameters costs `≤ 10⁵⁰ · Z⁸⁰ · (Co + 1)`** on every input,
`Z = n + size β + size D + 3`, for any oracle whose queries on vectors with entries `≤ VaccS n (aS β D) Bn` (bit size
`≤ 4584 (n+1)⁵ (size β + size D + 1)`, `size_VaccS`) cost `≤ Co`. -/
theorem cost_accel_goodS_poly {d : Fin n → ℤ} {B' : Mat n} (hd : IsSymz d B') {β D : ℕ}
    (hβ : ∀ i j, |B' i j| ≤ β) (hD : ∀ i, d i ≤ D) (σ : Equiv.Perm (Fin n)) (O : RawO n) {Co : ℕ}
    (hlin : ∀ v : Vec n, Small (VaccS n (aS β D) (SkewSel.BnCS n β D)) v → (O.lin v).cost ≤ Co)
    (hquad : ∀ x y p q : Vec n, Small (VaccS n (aS β D) (SkewSel.BnCS n β D)) x →
      Small (VaccS n (aS β D) (SkewSel.BnCS n β D)) y → Small (VaccS n (aS β D) (SkewSel.BnCS n β D)) p →
      Small (VaccS n (aS β D) (SkewSel.BnCS n β D)) q → (O.quad x y p q).cost ≤ Co)
    (Γ : Fin n → Vec n) :
    (accelCS (companionAtS d B' σ + (companionAtS d B' σ)ᵀ) O (Nat.size (SkewSel.BnCS n β D))
      (capOK (eS n (SkewSel.BnCS n β D))) (SkewSel.BnCS n β D) (fuelR2 (SkewSel.BnCS n β D))
      (ubdS n (SkewSel.BnCS n β D)) (budS n (SkewSel.BnCS n β D)) Finset.univ Γ).cost ≤
      10 ^ 50 * (n + Nat.size β + Nat.size D + 3) ^ 80 * (Co + 1) :=
  (cost_accel_at_goodS hd hβ hD σ _ O hlin hquad Γ).trans (cAccS_le n β D Co)

end QuiverMutation.SkewUG.AccS
