import QuiverMutation.SkewSel.CertStageAsmS

/-!
# Bit sizes of the species certificate-stage constants

With `s = size β + size D` (`β` bounds the input entries, `D` the symmetrizer):
* `bd_BnCS`: `BnCS n β D ≤ 2^(84 (n+1)⁴ (s+1))`;
* `size_XcS`: `Nat.size (XcS n β D) ≤ 105 (n+1)⁴ (s+1)`;
* `fuelS n β = size (mStar n β) ≤ 11 (n+1)³ (size β + 1)` (`CertStage.size_mStar`).
All are polynomial in `n` and the bit sizes of `β` and `D`.
-/

namespace QuiverMutation.SkewSel

open Caps

variable {n : ℕ}

lemma bd_size_sum (n β D : ℕ) :
    Bd n (Nat.size β + Nat.size D) (1 + β) 1 0 ∧ Bd n (Nat.size β + Nat.size D) D 1 0 := by
  constructor
  · unfold Bd
    have := Nat.lt_size_self β
    calc 1 + β ≤ 2 ^ Nat.size β := by omega
      _ ≤ 2 ^ (1 * ((n + 1) ^ 0 * (Nat.size β + Nat.size D + 1))) :=
          Nat.pow_le_pow_right two_pos (by simp; omega)
  · unfold Bd
    have := Nat.lt_size_self D
    calc D ≤ 2 ^ Nat.size D := this.le
      _ ≤ 2 ^ (1 * ((n + 1) ^ 0 * (Nat.size β + Nat.size D + 1))) :=
          Nat.pow_le_pow_right two_pos (by simp; omega)

set_option maxHeartbeats 2000000 in
/-- `BnCS n β D ≤ 2^(84 (n+1)⁴ (size β + size D + 1))`. -/
theorem bd_BnCS (n β D : ℕ) : Bd n (Nat.size β + Nat.size D) (BnCS n β D) 84 4 := by
  set s := Nat.size β + Nat.size D
  obtain ⟨hb0, hD⟩ := bd_size_sum n β D
  -- `D · KcN + 1`
  have hK : Bd n s (D * KcN n β + 1) 18 3 :=
    ((hD.mono le_rfl (by omega : 0 ≤ 3)).mul (Bd.KcN' hb0)).add_one
  -- the middle factor
  have hL : Bd n s (LamN n β) 2 1 := Bd.lamN hb0
  have hCn : Bd n s (cCN n β ^ n) 6 3 := (Bd.cCN' hb0).pow (m := n) (by omega)
  have hLL : Bd n s (LamN n β * LamN n β) 4 3 := (hL.mul hL).mono (c' := 4) (k' := 3) le_rfl (by omega)
  have h2' : Bd n s 2 1 3 := Bd.two.mono (c' := 1) (k' := 3) le_rfl (by omega)
  have hY : Bd n s (LamN n β * LamN n β * cCN n β ^ n + cCN n β ^ n + 2) 19 3 :=
    (((hLL.mul hCn).add hCn).add h2').mono le_rfl le_rfl
  -- the log factor
  have h2a : Bd n s 2 1 1 := Bd.two.mono (c' := 1) (k' := 1) le_rfl (by omega)
  have h2n : Bd n s (2 * n + 1) 3 1 := (h2a.mul (Bd.nat n s)).add_one
  have hX2a : Bd n s (2 * (2 * n + 1) * LamN n β) 6 2 :=
    ((h2a.mul h2n).mul hL).mono (c' := 6) (k' := 2) le_rfl (by omega)
  have hX2b : Bd n s ((LamN n β + 1) ^ (n - 1)) 3 2 := hL.add_one.pow (m := n - 1) (by omega)
  have hX2 : Bd n s (2 * (2 * n + 1) * LamN n β * (LamN n β + 1) ^ (n - 1)) 9 2 := hX2a.mul hX2b
  -- the `ν` factor
  have hb1 : Bd n s (1 + wT n β) 5 1 := (Bd.wT' hb0).one_add
  have hcc : Bd n s (cCN n (wT n β)) 14 3 := Bd.cCN' hb1
  have hnD : Bd n s (n * (D * (1 + wT n β)) * cCN n (wT n β)) 21 3 :=
    (((Bd.nat n s).mono le_rfl (by omega : 1 ≤ 3)).mul
      ((hD.mono le_rfl (by omega : 0 ≤ 3)).mul (hb1.mono le_rfl (by omega : 1 ≤ 3)))).mul hcc |>.mono
        (by omega) le_rfl
  have hP1 : Bd n s ((1 + n * (D * (1 + wT n β)) * cCN n (wT n β)) ^ (n - 1)) 22 4 :=
    hnD.one_add.pow (m := n - 1) (by omega)
  have hP2 : Bd n s (n * cCN n (wT n β)) 15 4 :=
    (((Bd.nat n s).mono le_rfl (by omega : 1 ≤ 3)).mul hcc).mono (by omega) (by omega)
  have hX3 : Bd n s (KgSInvN n (wT n β) D + 1) 38 4 := by
    have := (hP1.mul hP2).add_one
    unfold KgSInvN; exact this.mono (by omega) le_rfl
  have := (((hK.mono le_rfl (by omega : 3 ≤ 4)).mul (hY.mono le_rfl (by omega : 3 ≤ 4))).mul
    (hX2.mono le_rfl (by omega : 2 ≤ 4))).mul hX3
  unfold BnCS
  exact this.mono (by norm_num) le_rfl

/-- **The size of the certificate cap**: `Nat.size (XcS n β D) ≤ 105 (n+1)⁴ (size β + size D + 1)`. -/
theorem size_XcS (n β D : ℕ) :
    Nat.size (XcS n β D) ≤ 105 * (n + 1) ^ 4 * (Nat.size β + Nat.size D + 1) := by
  set s := Nat.size β + Nat.size D
  obtain ⟨hb0, -⟩ := bd_size_sum n β D
  have hL : Bd n s (LamN n β) 2 1 := Bd.lamN hb0
  have hCn : Bd n s (cCN n β ^ n) 6 3 := (Bd.cCN' hb0).pow (m := n) (by omega)
  have hLC : Bd n s (LamN n β ^ 2 * cCN n β ^ n) 10 3 := by
    have := ((hL.mul hL).mono (c' := 4) (k' := 3) le_rfl (by omega)).mul hCn
    rw [sq]; exact this
  have hsq : Bd n s ((LamN n β ^ 2 * cCN n β ^ n) ^ 2) 20 3 := by
    have := hLC.mul hLC; rw [sq]; exact this
  have hX : Bd n s (XcS n β D) 104 4 := by
    have := (hsq.mono le_rfl (by omega : 3 ≤ 4)).mul (bd_BnCS n β D)
    unfold XcS; exact this
  unfold Bd at hX
  rw [Nat.size_le]
  have hM := Bd.one_le_M n s 4
  calc XcS n β D ≤ 2 ^ (104 * ((n + 1) ^ 4 * (s + 1))) := hX
    _ < 2 ^ (105 * (n + 1) ^ 4 * (s + 1)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- **The size of the doubling budget**: `fuelS n β ≤ 11 (n+1)³ (size β + 1)`. -/
theorem fuelS_le (n β : ℕ) : fuelS n β ≤ 11 * (n + 1) ^ 3 * (Nat.size β + 1) :=
  CertStage.size_mStar n β

end QuiverMutation.SkewSel
