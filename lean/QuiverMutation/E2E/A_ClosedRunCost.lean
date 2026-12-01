import QuiverMutation.E2E.A_ClosedRun

/-!
# E2E (A6): the cost of `decidePolyN5`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A6). Every query of a run is on `Small (VN n β)` and costs
`CoAN n β ≤ 9·10⁶ Z¹⁹` (`A_ClosedCost`). The structured costs are those of `A_CacheRunCost` with `CoEN` replaced by
`CoAN` in the runs, plus the basis values of each run (`cBasN`) and the point `a₁` per seed (`setupA`); the
certificate keeps the cached `λ₊` oracle (`n` queries at `CoEN`).

Powers of `Z` (`PH n β Z`):

* `CFPS0_le30`: the oracle-free part of the affine jump, `CFPS₀ ≤ Z³⁰` (its true size is `≈ 5.4·10⁶ Z²⁰`:
  `d` components × `nbPS ≈ 1303 Z⁷` bisection steps × one random access `RPS ≤ 4100 Z¹²`; `A_Sharp.CFPS0_le` gave
  `Z³³`);
* **`PH.constJ31`**: the oracle-free part of a macro-step, `constJ ≤ 1419959762 Z³¹` (the PSD test
  `2 (n+1)¹² 231¹⁰ ≤ 1419959761 Z³¹`, since `2·231¹⁰ ≤ 1419959761·6¹⁹`);
* **`PH.cJumpA`**: one macro-step `cJumpS … CoAN ≤ 1474543097 Z³¹` (`1310 Z⁹` queries × `9·10⁶ Z¹⁹ ≤ 54583334 Z³¹`,
  `CFPS₀ ≤ Z³¹`, `constJ`);
* `PH.cRunAC`: the descent `≤ 206727345928983979 Z⁴²`; `PH.cXAB`: the extras `≤ 106·10⁶ Z⁴²`; **`PH.runAC`: one run
  (with its basis values) `≤ 20673·10¹³ Z⁴²`**;
* `PH.cSeedAC`: at a candidate order `≤ 165385·10¹³ Z⁴³` (`4(2n+1) ≤ 8Z` runs; the two points, the row search and the
  parameters are lower order);
* **`cost_decidePWN5_sharp`**: the wild branch `≤ 165386·10¹³ Z⁴³`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The oracle-free parts -/

/-- **The oracle-free part of the affine jump**: `CFPS₀ ≤ Z³⁰` (`≈ 5.4·10⁶ Z²⁰`). -/
lemma CFPS0_le30 {d sa sE X Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 21 * Z ^ 7) : CFPS d sa sE X 0 ≤ Z ^ 30 := by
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
    _ ≤ 6 ^ 10 * Z ^ 20 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ Z ^ 30 := pw6 hZ6 (i := 20) (k := 30) (by norm_num)

section Step

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- **The oracle-free part of one macro-step under `Z³¹`**: `constJ ≤ 1419959762 Z³¹`. -/
lemma PH.constJ31 : constJ n (XW n β) (EW n β) ≤ 1419959762 * Z ^ 31 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hdf := h.divFuel_le
  have hs : Nat.size (XW n β) + 1 ≤ 105 * Z ^ 6 := by
    have := size_le_t2 (t2_self (XW n β))
    have := h.xw'
    have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
    omega
  have hpsd : 2 * psdCost n ≤ 1419959761 * Z ^ 31 := by
    unfold psdCost
    have a1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left h.n1Z 12
    have a2 : 2 * 231 ^ 10 ≤ 1419959761 * 6 ^ 19 := by norm_num
    have a3 : 6 ^ 19 * Z ^ 12 ≤ Z ^ 31 := pw6 hZ6 (i := 12) (k := 31) (by norm_num)
    calc 2 * ((n + 1) ^ 12 * 231 ^ 10) = (n + 1) ^ 12 * (2 * 231 ^ 10) := by ring
      _ ≤ Z ^ 12 * (1419959761 * 6 ^ 19) := Nat.mul_le_mul a1 a2
      _ = 1419959761 * (6 ^ 19 * Z ^ 12) := by ring
      _ ≤ 1419959761 * Z ^ 31 := Nat.mul_le_mul_left _ a3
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
  have q10 : Z ^ 14 ≤ Z ^ 31 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q11 : 1 ≤ Z := hZ1
  omega

/-- **One macro-step with the cheap oracle**: `cJumpS … CoAN ≤ 1474543097 Z³¹`. -/
theorem PH.cJumpA : cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β) ≤ 1474543097 * Z ^ 31 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  rw [cJumpS_eq, CFPS_affine]
  have h0 := CFPS0_le30 hZ6 (d := n + 2) (by have := h.n3Z; omega) h.sumC
  have h1 := coefCF_le21 hZ6 (d := n + 2) (by have := h.n3Z; omega) h.sumC
  have h2 := h.coefJ_leC
  have h3 := h.constJ31
  have hA := h.CoANC
  have hc1 : coefCF (n + 2) (Nat.size (max (aW β) 2)) (Nat.size (max (E1 n (aW β) (EW n β)) 1)) (XW n β + 1) *
      CoAN n β ≤ 1303 * (Z ^ 9 * CoAN n β) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h1
  have hc2 : coefJ n (XW n β) (EW n β) * CoAN n β ≤ 7 * (Z ^ 9 * CoAN n β) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h2
  have hE : Z ^ 9 * CoAN n β ≤ 9 * 10 ^ 6 * Z ^ 28 := by
    calc Z ^ 9 * CoAN n β ≤ Z ^ 9 * (9 * 10 ^ 6 * Z ^ 19) := Nat.mul_le_mul_left _ hA
      _ = 9 * 10 ^ 6 * Z ^ 28 := by ring
  have g1 : 216 * Z ^ 28 ≤ Z ^ 31 := by simpa using pw6 hZ6 (i := 28) (k := 31) (by norm_num)
  have g2 : Z ^ 30 ≤ Z ^ 31 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at hE
  omega

end Step

/-! ### The structured cost -/

/-- **The descent part of one cheap run** at the charge `CoAN`. -/
def cRunA (n β s : ℕ) : ℕ :=
  n * (CoAN n β + n) + (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β))

/-- **The extras of one cheap run**: the start check and the validity checks at `CoAN`, the certificate with the cached
`λ₊` oracle at `CoEN`. -/
def cXA (n β s : ℕ) : ℕ := CoAN n β + ((NN n s + 2) * cValid n (CoAN n β) + cCertTwo n (CoEN n β))

/-- **One cheap run**: `cBasN n β + (cRunA n β s + cXA n β s)`, for all points `a₀`, `a₁`. -/
theorem cost_runOneN5_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (s : ℕ) (a0 a1 : ℚ)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneN5 U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s a0 a1
      ch).cost ≤ cBasN n β + (cRunA n β s + cXA n β s) := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  have hOA := cost_rawOAN hU hch a1
  set O := rawOAN (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a1 ch
    with hO
  have hlin : ∀ v : Vec n, Small (VN n β) v → (O.lin v).cost ≤ CoAN n β := fun v hv => (hOA.1 v hv).le
  have hquad : ∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a →
      Small (VN n β) b → (O.quad x y a b).cost ≤ CoAN n β :=
    fun x y a b hx hy ha hb => (hOA.2 x y a b hx hy ha hb).le
  have hstart : (tupC fun a => normPosC O (simple a)).cost ≤ n * (CoAN n β + n) := by
    simp only [tupC]
    calc ∑ a, (normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoAN n β + n) :=
          Finset.sum_le_sum fun a _ => cost_normPosC O hlin (small_simple_VN β a)
      _ = n * (CoAN n β + n) := by simp
  have hA := abs_add_transpose_le hU
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  have hw : Small 1 (fun a => Γ0 a a) := fun a => by
    simp only [hΓ0, tupC]; exact small_normPosC O a
  have hsw : (O.lin fun a => Γ0 a a).cost ≤ CoAN n β := hlin _ (hw.mono (one_le_VN n β))
  have hV1 : DW n β * EW n β + 2 ^ XW n β * 1 ≤ VN n β := by
    have h1 := bin_le_VJ n (aW β) (EW n β) (XW n β) (DW n β) 1
    have h2 : EW n β ≤ E2 n (aW β) (EW n β) (XW n β) :=
      (E_le_E1 _ _ _).trans ((E1_le_Ee _ _ _ _).trans (Ee_le_E2 _ _ _ _))
    have h3 : DW n β * EW n β ≤ DW n β * E2 n (aW β) (EW n β) (XW n β) := Nat.mul_le_mul_left _ h2
    unfold VN; omega
  have hV2 : qV n 0 (EW n β) ≤ VN n β := by
    refine le_trans ?_ (qV_le_VJ n (aW β) (EW n β) (XW n β) (DW n β) 1)
    unfold qV; exact Nat.mul_le_mul_right _ (by simp)
  have hlam : ∀ k, ((lamOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      β a0 ch.1).lin (simple k)).cost ≤ CoEN n β := fun k => by
    unfold lamOC
    exact (cost_rawOC_lin_hit hU (by norm_num) (Nat.zero_le _) a0 _ (small_simple_VN β k)).le
  have hrun := cost_runWildC2_le (A := U + Uᵀ) (O := O) (D := DW n β) (w := fun a => Γ0 a a) (X := XW n β)
    (E := EW n β) (cert := certTwoC U (lamOC (LinAlg.berk n (reflProd (U + Uᵀ) simple))
      (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a0 ch.1))
    (fun c hc => cost_validC_le O hw hV1 hV2 hlin hc)
    (fun c hc => cost_jumpC_leS O hlin hquad hA hw le_rfl hc)
    (fun Γ => cost_certTwoC_le U _ hlam Γ) (fuelN n s) (ginit Γ0)
  rw [fuelN_def] at hrun
  have e : (NN n s + 2) * (n * n + cValid n (CoAN n β) + cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β)) =
      (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β)) +
        (NN n s + 2) * cValid n (CoAN n β) := by ring
  rw [e] at hrun
  simp only [runOneN5, Costed.cost_bind, cost_tick, ← hO]
  rw [← hΓ0]
  unfold cRunA cXA
  split_ifs
  · rw [fuelN_def] at *
    omega
  · simp only [cost_pure]; omega

/-- At the candidate order: the parameters, Berkowitz and the adjugate data, the row search, the two points, and
`4(2n+1)` cheap runs. -/
def cSeedA (n β s : ℕ) : ℕ :=
  cPre n + cParam n β + cParamN n β s + cParC n β + CoAN n β + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + cRows n s + CoSN n β + setupA n β +
      2 * (2 * (2 * n + 1)) * (cBasN n β + (cRunA n β s + cXA n β s))

/-- **At the candidate order**: `≤ cSeedA`. -/
theorem cost_runSeedN5_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (runSeedN5 B' σ).cost ≤ cSeedA n (betaW B') (Nat.size (maxAbs B')) := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeedN5, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_rowsC_le B' σ
  have h3' := cost_rootN (LinAlg.berk n (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)) n (betaW B')
  have h3'' := cost_rootAN (LinAlg.berk n (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)) n
    (betaW B')
  have h4 : ∀ (a0 a1 : ℚ) (rows : Option (Fin n × Fin n)), (runRowsA (companionAt B' σ)
      (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B')) a0 a1 rows).cost ≤ 2 * (2 * (2 * n + 1)) *
        (cBasN n (betaW B') + (cRunA n (betaW B') (Nat.size (maxAbs B')) +
          cXA n (betaW B') (Nat.size (maxAbs B')))) := by
    intro a0 a1 rows
    cases rows with
    | none => simp [runRowsA]
    | some rr =>
      have h := cost_anyL_le (choicesR n rr.1 rr.2) (runOneN5 (companionAt B' σ)
        (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
          (Nat.size (maxAbs B')) a0 a1)
        (cBasN n (betaW B') + (cRunA n (betaW B') (Nat.size (maxAbs B')) +
          cXA n (betaW B') (Nat.size (maxAbs B'))))
        (fun ch hch => cost_runOneN5_le hU _ a0 a1 (choicesR_sub hch))
      rw [length_choicesR] at h
      exact h
  have h5 := h4 (rootN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
    (rootAN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
    (rowsC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val
  unfold cSeedA; omega

/-- **The cheap wild branch, structured**: SELECT plus `cSeedA`. -/
theorem cost_decidePWN5_le (B' : Mat n) :
    (decidePWN5 B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) + cSeedA n (betaW B') (Nat.size (maxAbs B')) := by
  simp only [decidePWN5, cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := cost_anyL_le (candidates B') (runSeedN5 B') (cSeedA n (betaW B') (Nat.size (maxAbs B')))
    (fun σ _ => cost_runSeedN5_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length * cSeedA n (betaW B') (Nat.size (maxAbs B')) := h
    _ ≤ 1 * cSeedA n (betaW B') (Nat.size (maxAbs B')) := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-! ### Powers of `Z` -/

section Bounds

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- **The descent part of one cheap run**: `cRunA ≤ 206727345928983979 Z⁴²`. -/
theorem PH.cRunAC {s : ℕ} (hs : n + s + 3 ≤ Z) : cRunA n β s ≤ 206727345928983979 * Z ^ 42 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hNN := NN_le_C hs hZ6
  have hJ := h.cJumpA
  have hJ2 : n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β) ≤ 1474543098 * Z ^ 31 := by
    have : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have : Z ^ 2 ≤ Z ^ 31 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hM : (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoAN n β)) ≤
      206727345928983978 * Z ^ 42 := by
    calc _ ≤ (140197561 * Z ^ 11) * (1474543098 * Z ^ 31) := Nat.mul_le_mul hNN hJ2
      _ = 206727345928983978 * Z ^ 42 := by ring
  have hS : n * (CoAN n β + n) ≤ 9000001 * Z ^ 20 := by
    have hCo := h.CoANC
    have : n ≤ Z ^ 19 := hnZ.trans (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 19 by norm_num))
    calc n * (CoAN n β + n) ≤ Z * (9000001 * Z ^ 19) := Nat.mul_le_mul hnZ (by norm_num at hCo; omega)
      _ = 9000001 * Z ^ 20 := by ring
  unfold cRunA
  have g1 : 10077696 * Z ^ 20 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 20) (k := 29) (by norm_num)
  have g2 : Z ^ 29 ≤ Z ^ 42 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- The validity check at `CoAN`: `cValid n CoAN ≤ 45000016 Z²¹`. -/
lemma PH.cValidA : cValid n (CoAN n β) ≤ 45000016 * Z ^ 21 := by
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  have hnZ := h.nZ
  have hCo := h.CoANC
  have h1 : cValid n (CoAN n β) ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoAN n β) := by
    unfold cValid
    have hZZ : n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
    calc n * (2 * n * n + 4 * n + 2 * CoAN n β) + n * (n * (4 * n * n + 6 * n + 3 * CoAN n β)) ≤
        Z * (2 * Z * Z + 4 * Z + 2 * CoAN n β) + Z * (Z * (4 * Z * Z + 6 * Z + 3 * CoAN n β)) := by gcongr
      _ = 2 * Z ^ 3 + 4 * Z ^ 2 + 2 * (Z * CoAN n β) + 4 * Z ^ 4 + 6 * Z ^ 3 + 3 * (Z ^ 2 * CoAN n β) := by ring
      _ ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoAN n β) := by
          have g1 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g2 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g3 : Z * CoAN n β ≤ Z ^ 2 * CoAN n β :=
            Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num))
          omega
  have h2 : Z ^ 2 * CoAN n β ≤ 9 * 10 ^ 6 * Z ^ 21 := by
    calc Z ^ 2 * CoAN n β ≤ Z ^ 2 * (9 * 10 ^ 6 * Z ^ 19) := Nat.mul_le_mul_left _ hCo
      _ = 9 * 10 ^ 6 * Z ^ 21 := by ring
  have g4 : Z ^ 4 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at h2 ⊢
  omega

/-- **The extras of one cheap run**: `cXA ≤ 106·10⁶ Z⁴²`. -/
theorem PH.cXAB {s : ℕ} (hs : n + s + 3 ≤ Z) : cXA n β s ≤ 106 * 10 ^ 6 * Z ^ 42 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hNN := NN_le_C hs hZ6
  have hV := h.cValidA
  have hC := h.certTwoC'
  have hCo := h.CoANC
  have hM : (NN n s + 2) * cValid n (CoAN n β) ≤ 6308892488160976 * Z ^ 32 := by
    calc _ ≤ (140197561 * Z ^ 11) * (45000016 * Z ^ 21) := Nat.mul_le_mul hNN hV
      _ = 6308892488160976 * Z ^ 32 := by ring
  have g1 : 6 ^ 10 * Z ^ 32 ≤ Z ^ 42 := pw6 hZ6 (i := 32) (k := 42) (by norm_num)
  have g2 : 6 ^ 8 * Z ^ 34 ≤ Z ^ 42 := pw6 hZ6 (i := 34) (k := 42) (by norm_num)
  have g3 : 6 ^ 23 * Z ^ 19 ≤ Z ^ 42 := pw6 hZ6 (i := 19) (k := 42) (by norm_num)
  unfold cXA
  norm_num at g1 g2 g3 hCo ⊢
  omega

/-- **One cheap run with its basis values**: `cBasN + cRunA + cXA ≤ 20673·10¹³ Z⁴²`. -/
theorem PH.runAC {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cBasN n β + (cRunA n β s + cXA n β s) ≤ 20673 * 10 ^ 13 * Z ^ 42 := by
  have h1 := h.cRunAC hs
  have h2 := h.cXAB hs
  have h3 := h.cBasC
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  have g : Z ^ 39 ≤ Z ^ 42 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at h2 ⊢
  omega

/-- **At the candidate order**: `cSeedA ≤ 165385·10¹³ Z⁴³` (`4(2n+1) ≤ 8Z` cheap runs). -/
theorem PH.cSeedAC {s : ℕ} (hs : n + s + 3 ≤ Z) : cSeedA n β s ≤ 165385 * 10 ^ 13 * Z ^ 43 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.runAC hs
  have hch : 2 * (2 * (2 * n + 1)) ≤ 8 * Z := by omega
  have hmain : 2 * (2 * (2 * n + 1)) * (cBasN n β + (cRunA n β s + cXA n β s)) ≤ 165384 * 10 ^ 13 * Z ^ 43 := by
    calc _ ≤ (8 * Z) * (20673 * 10 ^ 13 * Z ^ 42) := Nat.mul_le_mul hch hR
      _ = 165384 * 10 ^ 13 * Z ^ 43 := by ring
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
  unfold cSeedA
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2' : Z ^ 12 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2'' : Z ^ 14 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2''' : Z ^ 19 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : Z ^ 21 ≤ Z ^ 33 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g4 : 6 ^ 10 * Z ^ 33 ≤ Z ^ 43 := pw6 hZ6 (i := 33) (k := 43) (by norm_num)
  norm_num at hmain g4 hA ⊢
  omega

end Bounds

/-- **The cheap wild branch is polynomial**: for `n ≥ 3`, `(decidePWN5 B').cost ≤ 165386·10¹³ Z⁴³`,
`Z = n + size (maxAbs B') + 3` (vs `487546·10¹⁵ Z⁴⁷` for `decidePWN4`). -/
theorem cost_decidePWN5_sharp (B' : Mat n) (hn : 3 ≤ n) :
    (decidePWN5 B').cost ≤ 165386 * 10 ^ 13 * (n + Nat.size (maxAbs B') + 3) ^ 43 := by
  have h1 := cost_decidePWN5_le B'
  have hb := size_betaW_le B'
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  clear_value Z s
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeedAC (s := s) hZdef.ge
  have h3 : SelC.SelP n s ≤ 524288 * Z ^ 21 := by
    refine (SelC.SelP_le n s).trans ?_
    calc 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 524288 * Z ^ 21 := by ring
  have g1 : 1679616 * Z ^ 21 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 21) (k := 29) (by norm_num)
  have g2 : Z ^ 29 ≤ Z ^ 43 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at h2 ⊢
  omega

/-- **At the candidate order, per component of the grid**: the `4(2n+1)` runs of `≤ 20673·10¹³ Z⁴²` each, plus
`≤ 577·10⁶ Z³³` (the two points `CoSN + setupA`, the row search, the parameters). -/
theorem PH.cSeedA_split {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cSeedA n β s ≤ 2 * (2 * (2 * n + 1)) * (20673 * 10 ^ 13 * Z ^ 42) + 577 * 10 ^ 6 * Z ^ 33 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.runAC hs
  have hmain : 2 * (2 * (2 * n + 1)) * (cBasN n β + (cRunA n β s + cXA n β s)) ≤
      2 * (2 * (2 * n + 1)) * (20673 * 10 ^ 13 * Z ^ 42) := Nat.mul_le_mul_left _ hR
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
  generalize 2 * (2 * (2 * n + 1)) * (20673 * 10 ^ 13 * Z ^ 42) = R at hmain ⊢
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2a : Z ^ 12 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2b : Z ^ 14 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2c : Z ^ 19 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : 6 ^ 12 * Z ^ 21 ≤ Z ^ 33 := pw6 hZ6 (i := 21) (k := 33) (by norm_num)
  norm_num at g3 hA
  omega

/-- **The cheap wild branch, per component of the grid**: for `n ≥ 3`, `Z = n + size (maxAbs B') + 3`,
`(decidePWN5 B').cost ≤ 4(2n+1) · 20673·10¹³ Z⁴² + 578·10⁶ Z³³` (SELECT included). -/
theorem cost_decidePWN5_split (B' : Mat n) (hn : 3 ≤ n) :
    (decidePWN5 B').cost ≤ 2 * (2 * (2 * n + 1)) * (20673 * 10 ^ 13 * (n + Nat.size (maxAbs B') + 3) ^ 42) +
      578 * 10 ^ 6 * (n + Nat.size (maxAbs B') + 3) ^ 33 := by
  have h1 := cost_decidePWN5_le B'
  have hb := size_betaW_le B'
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  clear_value Z s
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeedA_split (s := s) hZdef.ge
  have h3 : SelC.SelP n s ≤ 524288 * Z ^ 21 := by
    refine (SelC.SelP_le n s).trans ?_
    calc 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 524288 * Z ^ 21 := by ring
  have g3 : 6 ^ 12 * Z ^ 21 ≤ Z ^ 33 := pw6 hZ6 (i := 21) (k := 33) (by norm_num)
  rw [show (578 : ℕ) * 10 ^ 6 = 578000000 by norm_num]
  rw [show (577 : ℕ) * 10 ^ 6 = 577000000 by norm_num] at h2
  generalize 2 * (2 * (2 * n + 1)) * (20673 * 10 ^ 13 * Z ^ 42) = R at h2 ⊢
  norm_num at g3
  omega

/-! ### The connected case and the components -/

theorem cost_decideConnN5_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN5 B).cost ≤ PW m (Nat.size (maxAbs B))) (B : Mat n) :
    (decideConnN5 B).cost ≤ PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B)) := by
  unfold decideConnN5
  split_ifs with hn
  · simp
  · rw [cost_bind]
    have h1 := cost_decideUnitC_le B
    have h2 := hPW B (by omega)
    split_ifs <;> simp <;> omega

theorem cost_decideCompN5_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN5 B).cost ≤ PW m (Nat.size (maxAbs B)))
    (hmono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → PW m s ≤ PW m' s') :
    ∀ (n : ℕ) (B : Mat n), (decideCompN5 n B).cost ≤
      n * ((n + 1) ^ 4 + PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompN5, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompN5]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0))
    have hsD := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0)ᶜ)
    have hmC : (Comp.vlist (Comp.closure B 0)).length ≤ n + 1 := by
      rw [Comp.length_vlist]; simpa using Finset.card_le_univ (Comp.closure B 0)
    have hmD := Comp.length_compl_lt B
    have hconn : (decideConnN5 (Comp.subM B (Comp.closure B 0))).cost ≤
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) := by
      have h1 := cost_decideConnN5_le PW hPW (Comp.subM B (Comp.closure B 0))
      have e1 := PU_mono hmC hsC
      have e2 := hmono hmC hsC
      omega
    have hrec : (decideCompN5 _ (Comp.subM B (Comp.closure B 0)ᶜ)).cost ≤ n * ((n + 1 + 1) ^ 4 +
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) := by
      refine (ih _ hmD _).trans ?_
      have : (Comp.vlist (Comp.closure B 0)ᶜ).length ≤ n := by omega
      gcongr
      · exact PU_mono (by omega) hsD
      · exact hmono (by omega) hsD
    have hK : (n + 1) * ((n + 1 + 1) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) =
        (n + 2) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) +
          n * ((n + 1 + 1) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) := by
      ring
    rw [hK]
    omega

end QuiverMutation.E2E.A
