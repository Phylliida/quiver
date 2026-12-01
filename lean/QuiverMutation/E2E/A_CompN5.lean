import QuiverMutation.E2E.A_Comp
import QuiverMutation.E2E.A_ClosedFinal

/-!
# E2E (A8): `decidePolyN5` at exponent 40

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A8). The procedure `decidePolyN5` (`A_ClosedFinal.lean`) is unchanged; only
its cost bound is sharpened, from `165387·10¹³ Z⁴⁴` to `536016·10¹⁵ Z⁴⁰`.

* **Macro-step at `Z²⁸`** (`PH.cJumpA28`: `≤ 3186·10⁸ Z²⁸`): the oracle-free part of the affine jump
  `CFPS₀ ≤ 5344001 Z²⁰` (`CFPS0_le20`, the internal bound of `CFPS0_le30`); the `1310 Z⁹` queries at
  `CoAN ≤ 9·10⁶ Z¹⁹`, `≤ 1179·10⁷ Z²⁸`; the oracle-free part `constJ ≤ 3068·10⁸ Z²⁸` (`PH.constJ28`), dominated by the
  PSD test `2 (n+1)¹² 231¹⁰ ≤ 306711308257 Z²⁸`.
* **Run at `Z³⁹`** (`PH.run39`: `≤ 44668·10¹⁵ Z³⁹`): the descent `(NN + 2)(n² + cJumpS) + n(CoAN + n) ≤ 44667·10¹⁵ Z³⁹`
  (`PH.cRunA39`), the extras (start check, validity checks `(NN+2)·cValid ≤ 6308892488160976 Z³²`, certificate
  `≤ 3288131 Z³⁴`) `≤ 226·10⁸ Z³⁹` (`PH.cXA39`), the basis values `cBasN ≤ Z³⁹` (`PH.cBasC`; really
  `≤ 844358418 Z²⁷`).
* **Per component** (`cost_decideConnN5_comp`): with the GLOBAL `Z`, `decideConnN5 B' ≤ (2m+1)·F + G`,
  `F = 4·44668·10¹⁵ Z³⁹ = 178672·10¹⁵ Z³⁹`, `G = 579·10⁶ Z³³` (`PH.cSeedA_split39`, SELECT, unit test).
* **Components** (`cost_compRec_le`, `decideCompN5_eq_compRec`): `3n F + n G + n(n+1)⁴ ≤ 3Z·F = 536016·10¹⁵ Z⁴⁰`.

**`mutationAcyclic_in_P_N5_sharp40`**: `cost ≤ 536016·10¹⁵ (n + s + 3)^40`; **`mutationAcyclic_in_P_N5_pow67`**:
`cost ≤ (n + s + 3)^67` (`536016·10¹⁵ ≤ 6²⁷` for `n ≥ 3`; for `n ≤ 2` every component costs nothing).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The macro-step at `Z²⁸` -/

/-- **The oracle-free part of the affine jump**: `CFPS₀ ≤ 5344001 Z²⁰` (the proof of `CFPS0_le30`, stopped before
the last rounding). -/
lemma CFPS0_le20 {d sa sE X Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 21 * Z ^ 7) : CFPS d sa sE X 0 ≤ 5344001 * Z ^ 20 := by
  have hd' : d ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hcb : classBound d ≤ 2 * Z ^ 3 := by
    unfold classBound; have := Nat.pow_le_pow_left hd 3; omega
  have hnb : nbPS d sa sE X ≤ 1303 * Z ^ 7 := by
    unfold nbPS
    have : 6 ≤ Z ^ 7 := le_trans hZ6 (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 7 by norm_num))
    omega
  have hePS : ePS d sa sE X ≤ 399 * Z ^ 8 := by
    unfold ePS
    calc (19 * d + 12) * (d + sa + sE + X + 1) ≤ (19 * Z) * (21 * Z ^ 7) := Nat.mul_le_mul (by omega) hsum
      _ = 399 * Z ^ 8 := by ring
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
  have hRPS : RPS d sa sE X ≤ 4100 * Z ^ 12 := by
    unfold RPS
    have t1 : d * (LwB d + 1) * 5 * d ^ 3 ≤ Z * (13 * Z ^ 3 + 1) * 5 * Z ^ 3 := by gcongr
    have t2 : d * (2 * ePS d sa sE X + 3) * 5 * d ^ 3 ≤ Z * (2 * (399 * Z ^ 8) + 3) * 5 * Z ^ 3 := by gcongr
    have t3 : 5 * d ^ 3 ≤ 5 * Z ^ 3 := by gcongr
    have t4 : fuelBnd d * (5 * d ^ 3 + 5 * d) ≤ 37 * Z ^ 8 * (5 * Z ^ 3 + 5 * Z) := by gcongr
    have e1 : Z * (13 * Z ^ 3 + 1) * 5 * Z ^ 3 = 65 * Z ^ 7 + 5 * Z ^ 4 := by ring
    have e2 : Z * (2 * (399 * Z ^ 8) + 3) * 5 * Z ^ 3 = 3990 * Z ^ 12 + 15 * Z ^ 4 := by ring
    have e4 : 37 * Z ^ 8 * (5 * Z ^ 3 + 5 * Z) = 185 * Z ^ 11 + 185 * Z ^ 9 := by ring
    have g1 : 6 * Z ^ 11 ≤ Z ^ 12 := by simpa using pw6 hZ6 (i := 11) (k := 12) (by norm_num)
    have g3 : Z ^ 4 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g4 : Z ^ 7 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g5 : 36 * Z ^ 9 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 9) (k := 11) (by norm_num)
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
  have hcomp : compPS d sa sE X 0 ≤ 5344000 * Z ^ 19 := by
    unfold compPS fastPS
    calc ((d + 1) ^ 3 + 1) * (cTp d 0 + 4 * d * d * d + 4) + (preCostF d d + cFl d 0 + RPS d sa sE X +
          cXBnd d 0 + nbPS d sa sE X * (RPS d sa sE X + 4 + cXBnd d 0) + blkBnd d 0)
        ≤ 2 * Z ^ 3 * (7 * Z ^ 3) + (8101 * Z ^ 16 + 4 * Z ^ 3 + 4100 * Z ^ 12 + 6 * Z ^ 3 +
          1303 * Z ^ 7 * (4100 * Z ^ 12 + 4 + 6 * Z ^ 3) + 3 * Z ^ 3 * (8 * Z ^ 3)) := by gcongr
      _ = 5342300 * Z ^ 19 + 8101 * Z ^ 16 + 4100 * Z ^ 12 + 7818 * Z ^ 10 + 5212 * Z ^ 7 + 38 * Z ^ 6 +
          10 * Z ^ 3 := by ring
      _ ≤ 5344000 * Z ^ 19 := by
          have g1 : Z ^ 3 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g2 : Z ^ 6 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g3 : Z ^ 7 ≤ Z ^ 10 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g4 : Z ^ 10 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g5 : 216 * Z ^ 12 ≤ Z ^ 15 := by simpa using pw6 hZ6 (i := 12) (k := 15) (by norm_num)
          have g6 : 6 * Z ^ 15 ≤ Z ^ 16 := by simpa using pw6 hZ6 (i := 15) (k := 16) (by norm_num)
          have g7 : 216 * Z ^ 16 ≤ Z ^ 19 := by simpa using pw6 hZ6 (i := 16) (k := 19) (by norm_num)
          omega
  unfold CFPS
  have h5 : 4 * d ^ 5 + d * d ≤ 5 * Z ^ 5 := by
    have : d ^ 5 ≤ Z ^ 5 := Nat.pow_le_pow_left hd' 5
    have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have h6 : 4 * d ^ 5 + d * d + compPS d sa sE X 0 ≤ 5344001 * Z ^ 19 := by
    have : Z ^ 5 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have : 6 * Z ^ 5 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 5) (k := 6) (by norm_num)
    have : Z ^ 6 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  calc d * (4 * d ^ 5 + d * d + compPS d sa sE X 0) ≤ Z * (5344001 * Z ^ 19) := Nat.mul_le_mul hd' h6
    _ = 5344001 * Z ^ 20 := by ring

section Step

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- **The oracle-free part of one macro-step under `Z²⁸`**: `constJ ≤ 3068·10⁸ Z²⁸` (the PSD test
`2 (n+1)¹² 231¹⁰ ≤ 306711308257 Z²⁸`, since `2·231¹⁰ ≤ 306711308257·6¹⁶`; everything else `≤ Z¹⁴`). -/
lemma PH.constJ28 : constJ n (XW n β) (EW n β) ≤ 3068 * 10 ^ 8 * Z ^ 28 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hdf := h.divFuel_le
  have hs : Nat.size (XW n β) + 1 ≤ 105 * Z ^ 6 := by
    have := size_le_t2 (t2_self (XW n β))
    have := h.xw'
    have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
    omega
  have hpsd : 2 * psdCost n ≤ 306711308257 * Z ^ 28 := by
    unfold psdCost
    have a1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left h.n1Z 12
    have a2 : 2 * 231 ^ 10 ≤ 306711308257 * 6 ^ 16 := by norm_num
    have a3 : 6 ^ 16 * Z ^ 12 ≤ Z ^ 28 := pw6 hZ6 (i := 12) (k := 28) (by norm_num)
    calc 2 * ((n + 1) ^ 12 * 231 ^ 10) = (n + 1) ^ 12 * (2 * 231 ^ 10) := by ring
      _ ≤ Z ^ 12 * (306711308257 * 6 ^ 16) := Nat.mul_le_mul a1 a2
      _ = 306711308257 * (6 ^ 16 * Z ^ 12) := by ring
      _ ≤ 306711308257 * Z ^ 28 := Nat.mul_le_mul_left _ a3
  have hn1 : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnZ hnZ
  have hn4 : n ^ 4 ≤ Z ^ 4 := Nat.pow_le_pow_left hnZ 4
  have hn3 : n ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hnZ 3
  have hM : cMac n 0 (EW n β) ≤ 212 * Z ^ 8 := by
    unfold cMac cDiv
    have a1 : divFuel (EW n β) * (0 + 2 * n) ≤ 105 * Z ^ 7 * (2 * Z) := Nat.mul_le_mul hdf (by omega)
    have a2 : 2 * n * n ≤ 2 * Z ^ 2 := by
      calc 2 * n * n ≤ 2 * Z * Z := by gcongr
        _ = 2 * Z ^ 2 := by ring
    have e : 105 * Z ^ 7 * (2 * Z) = 210 * Z ^ 8 := by ring
    have g1 : Z ^ 2 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num)
    have g3 : 6 * Z ^ 7 ≤ Z ^ 8 := by simpa using pw6 hZ6 (i := 7) (k := 8) (by norm_num)
    omega
  unfold constJ cCtl cWB
  set M := cMac n 0 (EW n β) with hMdef
  have T1 : n * ((Nat.size (XW n β) + 1) * (2 * n)) ≤ 210 * Z ^ 8 := by
    calc n * ((Nat.size (XW n β) + 1) * (2 * n)) ≤ Z * ((105 * Z ^ 6) * (2 * Z)) := by gcongr
      _ = 210 * Z ^ 8 := by ring
  have T2 : 4 * n ^ 3 * (n * n + 1) ≤ 8 * Z ^ 5 := by
    calc 4 * n ^ 3 * (n * n + 1) ≤ 4 * Z ^ 3 * (Z * Z + Z * Z) := by
          gcongr; exact Nat.one_le_iff_ne_zero.2 (by positivity)
      _ = 8 * Z ^ 5 := by ring
  have T3 : n * (2 * n + M) ≤ 2 * Z ^ 2 + 212 * Z ^ 9 := by
    calc n * (2 * n + M) ≤ Z * (2 * Z + 212 * Z ^ 8) := Nat.mul_le_mul hnZ (by omega)
      _ = 2 * Z ^ 2 + 212 * Z ^ 9 := by ring
  have T3' : n * (2 * n) ≤ 2 * Z ^ 2 := by
    calc n * (2 * n) ≤ Z * (2 * Z) := Nat.mul_le_mul hnZ (by omega)
      _ = 2 * Z ^ 2 := by ring
  have T4 : n * n * (8 * n ^ 4 + 1 + n + M) ≤ 8 * Z ^ 6 + Z ^ 2 + Z ^ 3 + 212 * Z ^ 10 := by
    calc n * n * (8 * n ^ 4 + 1 + n + M) ≤ Z ^ 2 * (8 * Z ^ 4 + 1 + Z + 212 * Z ^ 8) :=
          Nat.mul_le_mul hn1 (by omega)
      _ = 8 * Z ^ 6 + Z ^ 2 + Z ^ 3 + 212 * Z ^ 10 := by ring
  have T5 : 2 * (4 * n ^ 2 + 1) * (2 * n + 2) + (n + 2) * (n ^ 4 + 1) + 16 * n ^ 4 + 1 ≤
      Z ^ 5 + 18 * Z ^ 4 + 16 * Z ^ 3 + 16 * Z ^ 2 + 5 * Z + 7 := by
    calc _ ≤ 2 * (4 * Z ^ 2 + 1) * (2 * Z + 2) + (Z + 2) * (Z ^ 4 + 1) + 16 * Z ^ 4 + 1 := by gcongr
      _ = Z ^ 5 + 18 * Z ^ 4 + 16 * Z ^ 3 + 16 * Z ^ 2 + 5 * Z + 7 := by ring
  have q1 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num)
  have q2 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q4 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q5 : Z ^ 5 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q6 : Z ^ 6 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q7 : Z ^ 8 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q8 : Z ^ 9 ≤ Z ^ 10 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q9 : 1296 * Z ^ 10 ≤ Z ^ 14 := by simpa using pw6 hZ6 (i := 10) (k := 14) (by norm_num)
  have q10 : Z ^ 14 ≤ Z ^ 28 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q11 : 1 ≤ Z := hZ1
  norm_num
  omega

/-- **One macro-step with the cheap oracle at `Z²⁸`**: `cJumpS … CoAN ≤ 3186·10⁸ Z²⁸` (`CFPS₀ ≤ 4 Z²⁸`, the
`1310 Z⁹` queries `≤ 1179·10⁷ Z²⁸`, `constJ ≤ 3068·10⁸ Z²⁸`). -/
theorem PH.cJumpA28 : cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β) ≤ 3186 * 10 ^ 8 * Z ^ 28 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  rw [cJumpS_eq, CFPS_affine]
  have h0 := CFPS0_le20 hZ6 (d := n + 2) (by have := h.n3Z; omega) h.sumC
  have h1 := coefCF_le21 hZ6 (d := n + 2) (by have := h.n3Z; omega) h.sumC
  have h2 := h.coefJ_leC
  have h3 := h.constJ28
  have hA := h.CoANC
  have hc1 : coefCF (n + 2) (Nat.size (max (aW β) 2)) (Nat.size (max (E1 n (aW β) (EW n β)) 1)) (XW n β + 1) *
      CoAN n β ≤ 1303 * (Z ^ 9 * CoAN n β) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h1
  have hc2 : coefJ n (XW n β) (EW n β) * CoAN n β ≤ 7 * (Z ^ 9 * CoAN n β) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h2
  have hE : Z ^ 9 * CoAN n β ≤ 9 * 10 ^ 6 * Z ^ 28 := by
    calc Z ^ 9 * CoAN n β ≤ Z ^ 9 * (9 * 10 ^ 6 * Z ^ 19) := Nat.mul_le_mul_left _ hA
      _ = 9 * 10 ^ 6 * Z ^ 28 := by ring
  have g1 : 1679616 * Z ^ 20 ≤ Z ^ 28 := by simpa using pw6 hZ6 (i := 20) (k := 28) (by norm_num)
  norm_num at hE h3 ⊢
  omega

/-! ### One run at `Z³⁹` -/

/-- **The descent part of one cheap run at `Z³⁹`**: `cRunA ≤ 44667·10¹⁵ Z³⁹`. -/
theorem PH.cRunA39 {s : ℕ} (hs : n + s + 3 ≤ Z) : cRunA n β s ≤ 44667 * 10 ^ 15 * Z ^ 39 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hNN := NN_le_C hs hZ6
  have hJ := h.cJumpA28
  have hJ2 : n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β) ≤ 318600000001 * Z ^ 28 := by
    have : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have : Z ^ 2 ≤ Z ^ 28 := Nat.pow_le_pow_right hZ1 (by norm_num)
    norm_num at hJ
    omega
  have hM : (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β)) ≤
      44666942934740197561 * Z ^ 39 := by
    calc _ ≤ (140197561 * Z ^ 11) * (318600000001 * Z ^ 28) := Nat.mul_le_mul hNN hJ2
      _ = 44666942934740197561 * Z ^ 39 := by ring
  have hS : n * (CoAN n β + n) ≤ 9000001 * Z ^ 20 := by
    have hCo := h.CoANC
    have : n ≤ Z ^ 19 := hnZ.trans (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 19 by norm_num))
    calc n * (CoAN n β + n) ≤ Z * (9000001 * Z ^ 19) := Nat.mul_le_mul hnZ (by norm_num at hCo; omega)
      _ = 9000001 * Z ^ 20 := by ring
  unfold cRunA
  have g1 : 10077696 * Z ^ 20 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 20) (k := 29) (by norm_num)
  have g2 : Z ^ 29 ≤ Z ^ 39 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num
  omega

/-- **The extras of one cheap run at `Z³⁹`**: `cXA ≤ 226·10⁸ Z³⁹` (validity checks `≤ 6308892488160976 Z³²`,
certificate `≤ 3288131 Z³⁴`, start check `≤ 9·10⁶ Z¹⁹`). -/
theorem PH.cXA39 {s : ℕ} (hs : n + s + 3 ≤ Z) : cXA n β s ≤ 226 * 10 ^ 8 * Z ^ 39 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hNN := NN_le_C hs hZ6
  have hV := h.cValidA
  have hC := h.certTwoC'
  have hCo := h.CoANC
  have hM : (NN n s + 2) * cValid n (CoAN n β) ≤ 6308892488160976 * Z ^ 32 := by
    calc _ ≤ (140197561 * Z ^ 11) * (45000016 * Z ^ 21) := Nat.mul_le_mul hNN hV
      _ = 6308892488160976 * Z ^ 32 := by ring
  have g1 : 279936 * Z ^ 32 ≤ Z ^ 39 := by simpa using pw6 hZ6 (i := 32) (k := 39) (by norm_num)
  have g2 : 7776 * Z ^ 34 ≤ Z ^ 39 := by simpa using pw6 hZ6 (i := 34) (k := 39) (by norm_num)
  have g3 : 6 ^ 20 * Z ^ 19 ≤ Z ^ 39 := pw6 hZ6 (i := 19) (k := 39) (by norm_num)
  unfold cXA
  norm_num at g3 hCo ⊢
  omega

/-- **One cheap run with its basis values at `Z³⁹`**: `cBasN + cRunA + cXA ≤ 44668·10¹⁵ Z³⁹`. -/
theorem PH.run39 {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cBasN n β + (cRunA n β s + cXA n β s) ≤ 44668 * 10 ^ 15 * Z ^ 39 := by
  have h1 := h.cRunA39 hs
  have h2 := h.cXA39 hs
  have h3 := h.cBasC
  norm_num at h1 h2 ⊢
  omega

end Step

/-! ### At a candidate order, and per component -/

/-- **At the candidate order, split, at `Z³⁹` per run**: `cSeedA ≤ 4(2n+1) · 44668·10¹⁵ Z³⁹ + 577·10⁶ Z³³`. -/
theorem PH.cSeedA_split39 {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cSeedA n β s ≤ 2 * (2 * (2 * n + 1)) * (44668 * 10 ^ 15 * Z ^ 39) + 577 * 10 ^ 6 * Z ^ 33 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.run39 hs
  have hmain : 2 * (2 * (2 * n + 1)) * (cBasN n β + (cRunA n β s + cXA n β s)) ≤
      2 * (2 * (2 * n + 1)) * (44668 * 10 ^ 15 * Z ^ 39) := Nat.mul_le_mul_left _ hR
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
  have hparC := h.cParCB
  have hrows := cRows_le hs
  have hset := h.CoSNC
  have hsetA := h.setupAC
  have hA := h.CoANC
  rw [show (577 : ℕ) * 10 ^ 6 = 577000000 by norm_num]
  unfold cSeedA
  generalize 2 * (2 * (2 * n + 1)) * (cBasN n β + (cRunA n β s + cXA n β s)) = L at hmain ⊢
  generalize 2 * (2 * (2 * n + 1)) * (44668 * 10 ^ 15 * Z ^ 39) = R at hmain ⊢
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2a : Z ^ 12 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2b : Z ^ 14 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2c : Z ^ 19 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : 6 ^ 12 * Z ^ 21 ≤ Z ^ 33 := pw6 hZ6 (i := 21) (k := 33) (by norm_num)
  norm_num at g3 hA
  omega

/-- **One component, measured with the global `Z`**: a matrix `B'` of size `m ≤ n` with entries `≤ maxAbs B` costs
`decideConnN5 B' ≤ (2m+1) · 178672·10¹⁵ Z³⁹ + 579·10⁶ Z³³`, `Z = n + size (maxAbs B) + 3`. -/
theorem cost_decideConnN5_comp {n : ℕ} (B : Mat n) {m : ℕ} (B' : Mat m) (hm : m ≤ n)
    (hB' : maxAbs B' ≤ maxAbs B) :
    (decideConnN5 B').cost ≤ (2 * m + 1) * (178672 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 39) +
      579 * 10 ^ 6 * (n + Nat.size (maxAbs B) + 3) ^ 33 := by
  unfold decideConnN5
  split_ifs with h2
  · simp
  · rw [cost_bind]
    have hU := cost_decideUnitC_le B'
    have hW := cost_decidePWN5_le B'
    have hs' : Nat.size (maxAbs B') ≤ Nat.size (maxAbs B) := Nat.size_le_size hB'
    have hb := size_betaW_le B'
    have hβ1 : 1 ≤ betaW B' := le_max_left _ _
    generalize Nat.size (maxAbs B') = s' at hU hW hs' hb
    generalize hZ : n + Nat.size (maxAbs B) + 3 = Z
    have h : PH m (betaW B') Z := ⟨by omega, hβ1, by omega⟩
    have hs : m + s' + 3 ≤ Z := by omega
    have hZ6 := h.Z6
    have hZ1 : 1 ≤ Z := by omega
    have hseed := h.cSeedA_split39 hs
    have hPU : PU m s' ≤ Z ^ 14 := (PU_le m s').trans (Nat.pow_le_pow_left (by omega) 14)
    have hSel : SelC.SelP m s' ≤ 524288 * Z ^ 21 := by
      refine (SelC.SelP_le m s').trans ?_
      calc 2 ^ 19 * (m + 1) ^ 18 * (s' + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
            gcongr
            · omega
            · omega
        _ = 524288 * Z ^ 21 := by ring
    have e : 2 * (2 * (2 * m + 1)) * (44668 * 10 ^ 15 * Z ^ 39) =
        (2 * m + 1) * (178672 * 10 ^ 15 * Z ^ 39) := by ring
    rw [e] at hseed
    have g1 : Z ^ 14 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : 2176782336 * Z ^ 21 ≤ Z ^ 33 := by simpa using pw6 hZ6 (i := 21) (k := 33) (by norm_num)
    generalize (2 * m + 1) * (178672 * 10 ^ 15 * Z ^ 39) = W at hseed ⊢
    rw [show (579 : ℕ) * 10 ^ 6 = 579000000 by norm_num]
    rw [show (577 : ℕ) * 10 ^ 6 = 577000000 by norm_num] at hseed
    split_ifs
    · rw [cost_pure]; omega
    · omega

/-! ### The components -/

/-- **`decideCompN5` is the component recursion of `decideConnN5`.** -/
theorem decideCompN5_eq_compRec : ∀ (n : ℕ) (B : Mat n),
    decideCompN5 n B = compRec (fun _ B => decideConnN5 B) n B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompN5, compRec]
  | succ n => rw [decideCompN5, compRec, ih _ (Comp.length_compl_lt B)]

/-- **The components, summed**: `decideCompN5 ≤ 536016·10¹⁵ Z⁴⁰` (`cost_compRec_le` with `F = 178672·10¹⁵ Z³⁹`,
`G = 579·10⁶ Z³³`: `3n F + n G + n(n+1)⁴ ≤ 3Z·F`). -/
theorem cost_decideCompN5_sharp40 (n : ℕ) (B : Mat n) :
    (decideCompN5 n B).cost ≤ 536016 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 40 := by
  rw [decideCompN5_eq_compRec]
  have h := cost_compRec_le (fun _ B' => decideConnN5 B') (N := n) (M := maxAbs B)
    (F := 178672 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 39)
    (G := 579 * 10 ^ 6 * (n + Nat.size (maxAbs B) + 3) ^ 33)
    (fun B' hm hM => cost_decideConnN5_comp B B' hm hM) n B le_rfl le_rfl
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hnZ ⊢
  generalize (compRec (fun _ B' => decideConnN5 B') n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have h1 : 3 * n * (178672 * 10 ^ 15 * Z ^ 39) + 9 * (178672 * 10 ^ 15 * Z ^ 39) ≤
      536016 * 10 ^ 15 * Z ^ 40 := by
    calc _ = (3 * n + 9) * (178672 * 10 ^ 15 * Z ^ 39) := by ring
      _ ≤ (3 * Z) * (178672 * 10 ^ 15 * Z ^ 39) := Nat.mul_le_mul_right _ (by omega)
      _ = 536016 * 10 ^ 15 * Z ^ 40 := by ring
  have h2 : n * (579 * 10 ^ 6 * Z ^ 33) ≤ 579 * 10 ^ 6 * Z ^ 34 := by
    calc n * (579 * 10 ^ 6 * Z ^ 33) ≤ Z * (579 * 10 ^ 6 * Z ^ 33) := Nat.mul_le_mul_right _ (by omega)
      _ = 579 * 10 ^ 6 * Z ^ 34 := by ring
  have h3 : n * (n + 1) ^ 4 ≤ Z ^ 5 := by
    calc n * (n + 1) ^ 4 ≤ Z * Z ^ 4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = Z ^ 5 := by ring
  have g1 : Z ^ 5 ≤ Z ^ 34 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 34 ≤ Z ^ 39 := Nat.pow_le_pow_right hZ1 (by norm_num)
  generalize 3 * n * (178672 * 10 ^ 15 * Z ^ 39) = A at h h1
  omega

/-- For `n ≤ 2` every component has size `≤ 2` and costs nothing: `decideCompN5 ≤ n(n+1)⁴`. -/
theorem cost_decideCompN5_small (n : ℕ) (B : Mat n) (hn : n ≤ 2) :
    (decideCompN5 n B).cost ≤ n * (n + 1) ^ 4 := by
  rw [decideCompN5_eq_compRec]
  have h := cost_compRec_le (fun _ B' => decideConnN5 B') (N := n) (M := maxAbs B) (F := 0) (G := 0)
    (fun {m} B' hm _ => by
      have h2 : m ≤ 2 := by omega
      simp [decideConnN5, h2]) n B le_rfl le_rfl
  simpa using h

end QuiverMutation.E2E.A

namespace QuiverMutation

open Matrix Costed

/-- **`decidePolyN5` at exponent 40**: `≤ 536016·10¹⁵ (n + s + 3)^40` (vs `165387·10¹³ (n + s + 3)^44` in
`cost_decidePolyN5_sharp`). -/
theorem cost_decidePolyN5_sharp40 {n : ℕ} (B : Mat n) :
    (decidePolyN5 B).cost ≤ 536016 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 40 :=
  E2E.A.cost_decideCompN5_sharp40 n B

/-- **As a single power**: `≤ (n + s + 3)^67`. -/
theorem cost_decidePolyN5_pow67 {n : ℕ} (B : Mat n) :
    (decidePolyN5 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 67 := by
  have hZ1 : 1 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  by_cases hn : n ≤ 2
  · have h := E2E.A.cost_decideCompN5_small n B hn
    show (E2E.A.decideCompN5 n B).cost ≤ _
    calc (E2E.A.decideCompN5 n B).cost ≤ n * (n + 1) ^ 4 := h
      _ ≤ (n + Nat.size (maxAbs B) + 3) * (n + Nat.size (maxAbs B) + 3) ^ 4 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = (n + Nat.size (maxAbs B) + 3) ^ 5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hZ1 (by norm_num)
  · have h := cost_decidePolyN5_sharp40 B
    have hZ6 : 6 ≤ n + Nat.size (maxAbs B) + 3 := by omega
    calc (decidePolyN5 B).cost ≤ 536016 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 40 := h
      _ ≤ 6 ^ 27 * (n + Nat.size (maxAbs B) + 3) ^ 40 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := E2E.A.pw6 hZ6 (i := 40) (k := 67) (by norm_num)

/-- **Mutation-acyclicity is decidable in polynomial time at exponent 40**: `decidePolyN5` (unchanged) costs
`≤ 536016·10¹⁵ (n + s + 3)^40`. -/
theorem mutationAcyclic_in_P_N5_sharp40 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN5 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN5 B).cost ≤ 536016 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 40 :=
  ⟨decidePolyN5_iff hB, cost_decidePolyN5_sharp40 B⟩

/-- **`mutationAcyclic_in_P_N5_sharp40` as a single power**: `k = 67` (vs `68`). -/
theorem mutationAcyclic_in_P_N5_pow67 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN5 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN5 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 67 :=
  ⟨decidePolyN5_iff hB, cost_decidePolyN5_pow67 B⟩

end QuiverMutation
