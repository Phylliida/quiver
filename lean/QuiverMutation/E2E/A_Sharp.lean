import QuiverMutation.E2E.A_DecidePoly

/-!
# E2E (A): sharp cost bounds for one macro-step and one descent run

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A3) cost audit. Same code as `decidePolyN`; only the bounds change.

`A_DecidePoly.PH.cJump` bounds one macro-step by `9 Z⁶³` (`Z = n + s + 3`). The exponent `63` comes from
`CFPS_le'`, which is applied with the crude oracle bound `Co ≤ Z⁴⁸` (from `CoN ≤ 289·10⁹ Z³³`). But the fueled
affine macro is **affine in the oracle charge** (`CFPS_affine`): `CFPS = CFPS₀ + coefCF · Co`, with
`coefCF ≤ 20649 Z⁹` (`d` components, `≤ nbPS ≈ 20646 Z⁷` bisection steps, each a capped-flag test of `d + 1`
queries) and `CFPS₀ ≤ Z³³` (`CFPS_sharp`). The macro-step is affine in `Co` as well (`cJumpS_eq`):
`cJumpS ≤ 20758 Z⁹ Co + 6 Z⁴²` (`PH.cJumpCo`), so with `CoN ≤ 289·10⁹ Z³³`:

* **`PH.cJumpSharp`**: `cJumpS ≤ 6·10¹⁵ Z⁴²` (was `9 Z⁶³`);
* **`cost_jumpC_sharp`**: one call of `jumpC` of the runner, on every state with entries `≤ EW`, costs
  `≤ 6·10¹⁵ Z⁴²`;
* **`PH.cRunD_le`**: the descent part of one run (start + `NN + 2` macro-steps with entry checks)
  `≤ 241·10²³ Z⁵³` (was `Z⁸⁸`); `cRunN = cRunD + cCert'` (`cRunN_eq`);
* **`cost_runOneG_sharp`**: one run with an arbitrary certificate stage `cert` (cost `≤ Cc`) costs
  `≤ 241·10²³ Z⁵³ + Cc`; `runOneN` is `runOneG` at `certStageC'` (`runOneN_eq`, `rfl`);
* **`cost_decidePWG_sharp`**: the wild branch with an arbitrary certificate family (`decidePWG`;
  `decidePWN' = decidePWG certN`, `rfl`) costs `≤ 217·10²⁴ Z⁵⁶ + 9 Z³ Cc` for `n ≥ 3`, and
  `cost_decidePWG_pow`: `≤ Z⁹⁰ + 9 Z³ Cc`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac DecideW Accel Affine Costed CertStage

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The fueled affine macro is affine in the oracle charge -/

/-- The coefficient of the oracle charge in `CFPS`: `d` components, each with `(d+1)³ + 1` T-position tests
(`d` queries) and `nbPS + classBound d + 3` capped-flag tests (`d + 1` queries). -/
def coefCF (d sa sE X : ℕ) : ℕ :=
  d * (((d + 1) ^ 3 + 1) * d + (d + 1) * (nbPS d sa sE X + classBound d + 3))

/-- **`CFPS` is affine in the oracle charge.** -/
lemma CFPS_affine (d sa sE X Co : ℕ) :
    CFPS d sa sE X Co = CFPS d sa sE X 0 + coefCF d sa sE X * Co := by
  unfold CFPS compPS fastPS cXBnd blkBnd cFl cTp coefCF
  ring

lemma coefCF_le {d sa sE X Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 333 * Z ^ 7) : coefCF d sa sE X ≤ 20649 * Z ^ 9 := by
  have hd' : d ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hnb : nbPS d sa sE X ≤ 20646 * Z ^ 7 + 2 := by unfold nbPS; omega
  have hcb : classBound d ≤ 2 * Z ^ 3 := by
    unfold classBound; have := Nat.pow_le_pow_left hd 3; omega
  unfold coefCF
  calc d * (((d + 1) ^ 3 + 1) * d + (d + 1) * (nbPS d sa sE X + classBound d + 3))
      ≤ Z * ((Z ^ 3 + 1) * Z + Z * (20646 * Z ^ 7 + 2 + 2 * Z ^ 3 + 3)) := by gcongr
    _ = 20646 * Z ^ 9 + 3 * Z ^ 5 + 6 * Z ^ 2 := by ring
    _ ≤ 20649 * Z ^ 9 := by
        have : 1296 * Z ^ 5 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 5) (k := 9) (by norm_num)
        have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
        omega

/-- The oracle-free part of `CFPS`: `≤ Z³³` (dominated by `d · nbPS · RPS ≈ Z · Z⁷ · Z¹⁹`). -/
lemma CFPS0_le {d sa sE X Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 333 * Z ^ 7) : CFPS d sa sE X 0 ≤ Z ^ 33 := by
  have hd' : d ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hcb : classBound d ≤ 2 * Z ^ 3 := by
    unfold classBound; have := Nat.pow_le_pow_left hd 3; omega
  have hnb : nbPS d sa sE X ≤ 20647 * Z ^ 7 := by
    unfold nbPS; have : Z ≤ Z ^ 7 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 7 by norm_num)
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
  -- the oracle-free pieces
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
  have hcomp : compPS d sa sE X 0 ≤ 20648 * Z ^ 26 := by
    unfold compPS fastPS
    calc ((d + 1) ^ 3 + 1) * (cTp d 0 + 4 * d * d * d + 4) + (preCostF d d + cFl d 0 + RPS d sa sE X +
          cXBnd d 0 + nbPS d sa sE X * (RPS d sa sE X + 4 + cXBnd d 0) + blkBnd d 0)
        ≤ 2 * Z ^ 3 * (7 * Z ^ 3) + (Z ^ 22 + 4 * Z ^ 3 + Z ^ 19 + 6 * Z ^ 3 +
          20647 * Z ^ 7 * (Z ^ 19 + 4 + 6 * Z ^ 3) + 3 * Z ^ 3 * (8 * Z ^ 3)) := by gcongr
      _ = 20647 * Z ^ 26 + Z ^ 22 + Z ^ 19 + 123882 * Z ^ 10 + 82588 * Z ^ 7 + 38 * Z ^ 6 + 10 * Z ^ 3 := by ring
      _ ≤ 20648 * Z ^ 26 := by
          have g1 : Z ^ 3 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g2 : Z ^ 6 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g3 : 6 * Z ^ 7 ≤ Z ^ 8 := by simpa using pw6 hZ6 (i := 7) (k := 8) (by norm_num)
          have g4 : 216 * Z ^ 8 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 8) (k := 11) (by norm_num)
          have g5 : 1296 * Z ^ 11 ≤ Z ^ 15 := by simpa using pw6 hZ6 (i := 11) (k := 15) (by norm_num)
          have g6 : Z ^ 10 ≤ Z ^ 11 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g7 : Z ^ 15 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g8 : 1296 * Z ^ 19 ≤ Z ^ 23 := by simpa using pw6 hZ6 (i := 19) (k := 23) (by norm_num)
          have g9 : Z ^ 22 ≤ Z ^ 23 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g10 : 216 * Z ^ 23 ≤ Z ^ 26 := by simpa using pw6 hZ6 (i := 23) (k := 26) (by norm_num)
          omega
  unfold CFPS
  have h5 : 4 * d ^ 5 + d * d ≤ 5 * Z ^ 5 := by
    have : d ^ 5 ≤ Z ^ 5 := Nat.pow_le_pow_left hd' 5
    have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have h6 : 4 * d ^ 5 + d * d + compPS d sa sE X 0 ≤ 20649 * Z ^ 26 := by
    have : Z ^ 5 ≤ Z ^ 26 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have : 6 * Z ^ 5 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 5) (k := 6) (by norm_num)
    have : Z ^ 6 ≤ Z ^ 26 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  calc d * (4 * d ^ 5 + d * d + compPS d sa sE X 0) ≤ Z * (20649 * Z ^ 26) := Nat.mul_le_mul hd' h6
    _ = 20649 * Z ^ 27 := by ring
    _ ≤ 46656 * Z ^ 27 := by omega
    _ ≤ Z ^ 33 := by simpa using pw6 hZ6 (i := 27) (k := 33) (by norm_num)

/-- **The fueled affine macro, linear in the oracle charge**: `CFPS ≤ 20649 Z⁹ Co + Z³³` (instead of
`CFPS_le'`: `7 Z⁶³` for `Co ≤ Z⁴⁸`). -/
theorem CFPS_sharp {d sa sE X Co Z : ℕ} (hZ6 : 6 ≤ Z) (hd : d + 1 ≤ Z)
    (hsum : d + sa + sE + X + 1 ≤ 333 * Z ^ 7) : CFPS d sa sE X Co ≤ 20649 * Z ^ 9 * Co + Z ^ 33 := by
  rw [CFPS_affine]
  have h1 := coefCF_le hZ6 hd hsum
  have h2 := CFPS0_le hZ6 hd hsum
  have h3 : coefCF d sa sE X * Co ≤ 20649 * Z ^ 9 * Co := Nat.mul_le_mul_right Co h1
  omega

/-! ### One macro-step is affine in the oracle charge -/

/-- The coefficient of the oracle charge in `cJumpS` outside the affine jump: bins, blocked branch, the firing
and end of a block, within branch (`n² + n + 2` Euclidean macro-moves of `divFuel E` queries each). -/
def coefJ (n X E : ℕ) : ℕ :=
  n * (Nat.size X + 1) + (n + n * (2 + (2 + divFuel E)) + (2 + divFuel E)) + (1 + (2 + n)) +
    (n * n * (2 + (2 + divFuel E)) + (2 + divFuel E))

/-- The oracle-free part of `cJumpS` outside the affine jump. -/
def constJ (n X E : ℕ) : ℕ :=
  n * ((Nat.size X + 1) * (2 * n)) + 4 * n ^ 3 * (n * n + 1) +
    (n * (2 * n) + (n * (2 * n + cMac n 0 E) + cMac n 0 E)) + cCtl n + 2 * n +
    (2 * (2 * n) + n * (2 * n) + (8 * n ^ 4 + 1)) + (n * n * (cWB n + n + cMac n 0 E) + cMac n 0 E)

/-- **`cJumpS` is affine in the oracle charge** (plus the affine jump `CFPS`). -/
lemma cJumpS_eq (n a E X Co : ℕ) :
    cJumpS n a E X Co = CFPS (n + 2) (Nat.size (max a 2)) (Nat.size (max (E1 n a E) 1)) (X + 1) Co +
      coefJ n X E * Co + constJ n X E := by
  unfold cJumpS coefJ constJ cBlk cRestS cContS cWithin cFix cFire cBins cMac cDiv
  ring

section Step

variable {n β Z : ℕ} (h : PH n β Z)
include h

lemma PH.sumS : n + 2 + Nat.size (max (aW β) 2) + Nat.size (max (E1 n (aW β) (EW n β)) 1) + (XW n β + 1) + 1 ≤
    333 * Z ^ 7 := by
  have hZ6 := h.Z6
  have hnZ := h.nZ
  have hX := h.xw'
  have h1 := size_le_t2 h.aw2
  have h2 := h.sE1
  have hb := h.bZ
  have g : 6 * Z ^ 6 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 6) (k := 7) (by norm_num)
  have g' : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 1) (k := 7) (by norm_num)
  have g'' : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
  omega

lemma PH.divFuel_le : divFuel (EW n β) ≤ 105 * Z ^ 7 := by
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  obtain ⟨kE, hE, hkE⟩ := h.ew
  unfold divFuel
  have h1 : 2 * EW n β + 1 < 2 ^ (kE + 1) := by rw [pow_succ]; omega
  have h2 := Nat.log_lt_of_lt_pow (by omega) h1
  have : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ hZ1
  omega

lemma PH.coefJ_le : coefJ n (XW n β) (EW n β) ≤ 109 * Z ^ 9 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hn3 := h.n3Z
  have hdf := h.divFuel_le
  have hs : Nat.size (XW n β) + 1 ≤ 105 * Z ^ 6 := by
    have := size_le_t2 (t2_self (XW n β))
    have := h.xw'
    have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
    omega
  have hq : n * n + n + 2 ≤ Z ^ 2 := by rw [sq]; nlinarith
  have hA : (n * n + n + 2) * divFuel (EW n β) ≤ Z ^ 2 * (105 * Z ^ 7) := Nat.mul_le_mul hq hdf
  have hB : n * (Nat.size (XW n β) + 1) ≤ Z * (105 * Z ^ 6) := Nat.mul_le_mul (by omega) hs
  have e : coefJ n (XW n β) (EW n β) = (n * n + n + 2) * divFuel (EW n β) + n * (Nat.size (XW n β) + 1) +
      (4 * (n * n) + 6 * n + 7) := by unfold coefJ; ring
  rw [e]
  have e1 : Z ^ 2 * (105 * Z ^ 7) = 105 * Z ^ 9 := by ring
  have e2 : Z * (105 * Z ^ 6) = 105 * Z ^ 7 := by ring
  have hnn : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have g1 : 36 * Z ^ 7 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 7) (k := 9) (by norm_num)
  have g2 : Z ^ 2 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num)
  omega

lemma PH.constJ_le : constJ n (XW n β) (EW n β) ≤ 5 * Z ^ 42 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hdf := h.divFuel_le
  have hs : Nat.size (XW n β) + 1 ≤ 105 * Z ^ 6 := by
    have := size_le_t2 (t2_self (XW n β))
    have := h.xw'
    have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
    omega
  -- the PSD tests: `2 psdCost n ≤ 4 Z⁴²`
  have hpsd : 2 * psdCost n ≤ 4 * Z ^ 42 := by
    unfold psdCost
    have a1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left h.n1Z 12
    have a2 : 2 * 231 ^ 10 ≤ 4 * 6 ^ 30 := by norm_num
    have a3 : 6 ^ 30 ≤ Z ^ 30 := Nat.pow_le_pow_left hZ6 30
    calc 2 * ((n + 1) ^ 12 * 231 ^ 10) = (n + 1) ^ 12 * (2 * 231 ^ 10) := by ring
      _ ≤ Z ^ 12 * (4 * Z ^ 30) := Nat.mul_le_mul a1 (a2.trans (by omega))
      _ = 4 * Z ^ 42 := by ring
  -- everything else is `≤ Z²⁰`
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
  have q10 : Z ^ 14 ≤ Z ^ 42 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q11 : 1 ≤ Z := hZ1
  omega

/-- **One macro-step, linear in the oracle charge**: `cJumpS ≤ 20758 Z⁹ Co + 6 Z⁴²` for every `Co`. -/
theorem PH.cJumpCo (Co : ℕ) : cJumpS n (aW β) (EW n β) (XW n β) Co ≤ 20758 * (Z ^ 9 * Co) + 6 * Z ^ 42 := by
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  rw [cJumpS_eq]
  have h1 := CFPS_sharp (Co := Co) h.Z6 (d := n + 2) (by have := h.n3Z; omega) h.sumS
  have h2 : coefJ n (XW n β) (EW n β) * Co ≤ 109 * (Z ^ 9 * Co) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right Co h.coefJ_le
  have h3 := h.constJ_le
  have h4 : 20649 * Z ^ 9 * Co = 20649 * (Z ^ 9 * Co) := by ring
  have g : Z ^ 33 ≤ Z ^ 42 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- **One macro-step**: `cJumpS ≤ 6·10¹⁵ Z⁴²` (was `PH.cJump`: `9 Z⁶³`). -/
theorem PH.cJumpSharp : cJumpS n (aW β) (EW n β) (XW n β) (CoN n β) ≤ 6 * 10 ^ 15 * Z ^ 42 := by
  have h1 := h.cJumpCo (CoN n β)
  have h2 : Z ^ 9 * CoN n β ≤ 289000000000 * Z ^ 42 := by
    calc Z ^ 9 * CoN n β ≤ Z ^ 9 * (289000000000 * Z ^ 33) := Nat.mul_le_mul_left _ h.CoN_le
      _ = 289000000000 * Z ^ 42 := by ring
  norm_num
  omega

end Step

/-! ### The macro-step of the runner -/

/-- **The cost of one macro-step of the runner** (`runOneN`, any grid point): on every state with entries
`≤ EW n β`, one call of `jumpC` with the exact oracle `rawO` costs `≤ 6·10¹⁵ Z⁴²`, `Z ≥ n + size β + 2`,
`n ≥ 3`, `β ≥ 1`. -/
theorem cost_jumpC_sharp {U : Mat n} {β Z : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (h : PH n β Z)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) {w : Vec n} (hw : Small 1 w) {c : GCfg n}
    (hc : ∀ i, Small (EW n β) (c.st i)) :
    (jumpC (U + Uᵀ) (rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β)
      (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2)
      (DW n β) w (XW n β) (EW n β) c).cost ≤ 6 * 10 ^ 15 * Z ^ 42 := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Small (VN n β) v → (O.lin v).cost ≤ CoN n β :=
    fun v hv => cost_rawO_lin_V hU hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a →
      Small (VN n β) b → (O.quad x y a b).cost ≤ CoN n β :=
    fun x y a b hx hy ha hb => cost_rawO_quad_V hU hε' hj x y a b hx hy ha hb
  exact (cost_jumpC_leS O hlin hquad (abs_add_transpose_le hU) hw le_rfl hc).trans h.cJumpSharp

/-! ### One run, with the certificate stage as a parameter -/

/-- The descent part of one run: the start (`n` queries) and `NN n s + 2` macro-steps with their entry checks. -/
def cRunD (n β s : ℕ) : ℕ :=
  n * (CoN n β + n) + (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β))

lemma cRunN_eq (n β s : ℕ) : cRunN n β s = cRunD n β s + cCert' n (capW n β) (fuelW n β) := by
  unfold cRunN cRunD; ring

/-- **One descent run**: `cRunD ≤ 241·10²³ Z⁵³` (was `Z⁸⁸` inside `PH.cRun`). -/
theorem PH.cRunD_le {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cRunD n β s ≤ 241 * 10 ^ 23 * Z ^ 53 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hNN : NN n s + 2 ≤ 4000000001 * Z ^ 11 := by
    unfold NN
    have h1 : 4 * 10 ^ 9 * (n + 1) ^ 10 * (s + 2) ≤ 4 * 10 ^ 9 * Z ^ 10 * Z := by
      gcongr
      · exact h.n1Z
      · omega
    have e : 4 * 10 ^ 9 * Z ^ 10 * Z = 4000000000 * Z ^ 11 := by ring
    have : Z ≤ Z ^ 11 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 11 by norm_num)
    omega
  have hJ := h.cJumpSharp
  have hJ2 : n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β) ≤ 6000000000000001 * Z ^ 42 := by
    have : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have : Z ^ 2 ≤ Z ^ 42 := Nat.pow_le_pow_right hZ1 (by norm_num)
    norm_num at hJ
    omega
  have hM : (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) ≤
      24000000006000004000000001 * Z ^ 53 := by
    calc _ ≤ (4000000001 * Z ^ 11) * (6000000000000001 * Z ^ 42) := Nat.mul_le_mul hNN hJ2
      _ = 24000000006000004000000001 * Z ^ 53 := by ring
  have hS : n * (CoN n β + n) ≤ 289000000001 * Z ^ 34 := by
    have hCo := h.CoN_le
    have : n ≤ Z ^ 33 := hnZ.trans (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 33 by norm_num))
    calc n * (CoN n β + n) ≤ Z * (289000000001 * Z ^ 33) := Nat.mul_le_mul hnZ (by omega)
      _ = 289000000001 * Z ^ 34 := by ring
  unfold cRunD
  have g1 : 279936 * Z ^ 34 ≤ Z ^ 41 := by simpa using pw6 hZ6 (i := 34) (k := 41) (by norm_num)
  have g2 : Z ^ 41 ≤ Z ^ 53 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num
  omega

/-- **One run with an arbitrary certificate stage** `cert`: the exact oracle of the grid point, the normalized
start, the runner with fuel `fuelN n s`, and `cert` on the final basis. `runOneN` is the case
`cert = certStageC' …` (`runOneN_eq`). -/
def runOneG (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ) (cert : (Fin n → Vec n) → Costed Bool)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  let O := rawO fch (Sb n β) Bs ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  let Γ0 ← tupC fun a => normPosC O (simple a)
  runWildC (U + Uᵀ) O (DW n β) (fun a => Γ0 a a) (XW n β) (EW n β) cert (fuelN n s) (ginit Γ0)

/-- The certificate stage of `decidePolyN`. -/
def certN (U : Mat n) (β : ℕ) : (Fin n → Vec n) → Costed Bool :=
  certStageC' U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β)

lemma runOneN_eq (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ) (ch : Fin n × Fin n × ℤ × ℤ × ℕ) :
    runOneN U fch Bs β s ch = runOneG U fch Bs β s (certN U β) ch := rfl

/-- **The cost of one run with an arbitrary certificate stage**: `≤ cRunD n β s + Cc`. -/
theorem cost_runOneG_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (s : ℕ)
    (cert : (Fin n → Vec n) → Costed Bool) {Cc : ℕ} (hc : ∀ Γ, (cert Γ).cost ≤ Cc)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneG U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s
      cert ch).cost ≤ cRunD n β s + Cc := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Small (VN n β) v → (O.lin v).cost ≤ CoN n β :=
    fun v hv => cost_rawO_lin_V hU hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a →
      Small (VN n β) b → (O.quad x y a b).cost ≤ CoN n β :=
    fun x y a b hx hy ha hb => cost_rawO_quad_V hU hε' hj x y a b hx hy ha hb
  have hstart : (tupC fun a => normPosC O (simple a)).cost ≤ n * (CoN n β + n) := by
    simp only [tupC]
    calc ∑ a, (normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoN n β + n) :=
          Finset.sum_le_sum fun a _ => cost_normPosC O hlin (fun i => by
            have := one_le_VN n β
            simp only [simple, Pi.single_apply]; split_ifs <;> (simp; try omega))
      _ = n * (CoN n β + n) := by simp
  have hA := abs_add_transpose_le hU
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  have hw : Small 1 (fun a => Γ0 a a) := fun a => by
    simp only [hΓ0, tupC]; exact small_normPosC O a
  have hrun := cost_runWildC_le (A := U + Uᵀ) (O := O) (D := DW n β) (w := fun a => Γ0 a a) (X := XW n β)
    (E := EW n β) (cert := cert) (fun c hc => cost_jumpC_leS O hlin hquad hA hw le_rfl hc) hc (fuelN n s)
    (ginit Γ0)
  have hrun' : (runWildC (U + Uᵀ) O (DW n β) (fun a => Γ0 a a) (XW n β) (EW n β) cert (fuelN n s)
      (ginit Γ0)).cost ≤ (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) + Cc := by
    rw [← fuelN_def]; exact hrun
  simp only [runOneG, Costed.cost_bind, ← hO]
  rw [← hΓ0]
  unfold cRunD
  omega

/-- **One run with an arbitrary certificate stage, as a power**: `≤ 241·10²³ Z⁵³ + Cc` for `n ≥ 3`, `β ≥ 1`,
`size β ≤ s + 1`, `Z = n + s + 3`. -/
theorem cost_runOneG_sharp {U : Mat n} {β s : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (hn : 3 ≤ n) (hβ : 1 ≤ β)
    (hb : Nat.size β ≤ s + 1) (cert : (Fin n → Vec n) → Costed Bool) {Cc : ℕ} (hc : ∀ Γ, (cert Γ).cost ≤ Cc)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneG U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s
      cert ch).cost ≤ 241 * 10 ^ 23 * (n + s + 3) ^ 53 + Cc := by
  have h : PH n β (n + s + 3) := ⟨hn, hβ, by omega⟩
  have := cost_runOneG_le hU s cert hc hch
  have := h.cRunD_le (s := s) le_rfl
  omega

/-- **One run of `decidePolyN`**: `≤ 241·10²³ Z⁵³ + cCert'` (descent `Z⁵³`; the certificate stage is unchanged). -/
theorem cost_runOneN_sharp {U : Mat n} {β s : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (hn : 3 ≤ n) (hβ : 1 ≤ β)
    (hb : Nat.size β ≤ s + 1) {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneN U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s
      ch).cost ≤ 241 * 10 ^ 23 * (n + s + 3) ^ 53 + cCert' n (capW n β) (fuelW n β) := by
  rw [runOneN_eq]
  exact cost_runOneG_sharp hU hn hβ hb (certN U β)
    (fun Γ => cost_certStageC'_le U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) Γ) hch

/-! ### The wild branch, with the certificate family as a parameter -/

/-- At the candidate order, with the certificate family `certF U β`. -/
def runSeedG (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    Costed Bool := do
  tick (cPre n + cParam n (betaW B') + cParamN n (betaW B') (Nat.size (maxAbs B')))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  anyL (choices n) (runOneG U fch Bs (betaW B') (Nat.size (maxAbs B')) (certF U (betaW B')))

/-- **The wild branch with the n⁵ descent and an arbitrary certificate family** (SELECT charged). -/
def decidePWG (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) : Costed Bool :=
  SelC.candidatesC B' >>= fun cs => anyL cs (runSeedG certF B')

lemma decidePWN'_eq (B' : Mat n) : decidePWN' B' = decidePWG certN B' := rfl

/-- At the candidate order, with certificate cost `Cc`. -/
def cSeedG (n β s Cc : ℕ) : ℕ :=
  cPre n + cParam n β + cParamN n β s + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + n * (n * (2 * (2 * (2 * n + 1)))) * (cRunD n β s + Cc)

theorem cost_runSeedG_le (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) {Cc : ℕ}
    (hc : ∀ U : Mat n, (∀ i k, |U i k| ≤ (betaW B' : ℤ)) → ∀ Γ, (certF U (betaW B') Γ).cost ≤ Cc)
    (σ : Equiv.Perm (Fin n)) :
    (runSeedG certF B' σ).cost ≤ cSeedG n (betaW B') (Nat.size (maxAbs B')) Cc := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeedG, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_anyL_le (choices n) (runOneG (companionAt B' σ)
    (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
    (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B')) (certF (companionAt B' σ) (betaW B')))
    (cRunD n (betaW B') (Nat.size (maxAbs B')) + Cc)
    (fun ch hch => cost_runOneG_le hU _ _ (hc _ hU) hch)
  rw [length_choices] at h3
  unfold cSeedG; omega

/-- **The cost of the wild branch with an arbitrary certificate family, structured.** -/
theorem cost_decidePWG_le (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) {Cc : ℕ}
    (hc : ∀ U : Mat n, (∀ i k, |U i k| ≤ (betaW B' : ℤ)) → ∀ Γ, (certF U (betaW B') Γ).cost ≤ Cc) :
    (decidePWG certF B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) +
      cSeedG n (betaW B') (Nat.size (maxAbs B')) Cc := by
  simp only [decidePWG, cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := cost_anyL_le (candidates B') (runSeedG certF B') (cSeedG n (betaW B') (Nat.size (maxAbs B')) Cc)
    (fun σ _ => cost_runSeedG_le certF B' hc σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length * cSeedG n (betaW B') (Nat.size (maxAbs B')) Cc := h
    _ ≤ 1 * cSeedG n (betaW B') (Nat.size (maxAbs B')) Cc := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-- **At the candidate order, as a power**: `cSeedG ≤ 21691·10²² Z⁵⁶ + 9 Z³ Cc`. -/
theorem PH.cSeedG_le {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) (Cc : ℕ) :
    cSeedG n β s Cc ≤ 21691 * 10 ^ 22 * Z ^ 56 + 9 * (Z ^ 3 * Cc) := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.cRunD_le hs
  have hch : n * (n * (2 * (2 * (2 * n + 1)))) ≤ 9 * Z ^ 3 := by
    calc n * (n * (2 * (2 * (2 * n + 1)))) ≤ Z * (Z * (2 * (2 * (2 * Z + 1)))) := by gcongr
      _ = 8 * Z ^ 3 + 4 * Z ^ 2 := by ring
      _ ≤ 9 * Z ^ 3 := by
          have : 6 * Z ^ 2 ≤ Z ^ 3 := by simpa using pw6 hZ6 (i := 2) (k := 3) (by norm_num)
          omega
  have hmain : n * (n * (2 * (2 * (2 * n + 1)))) * (cRunD n β s + Cc) ≤
      2169 * 10 ^ 23 * Z ^ 56 + 9 * (Z ^ 3 * Cc) := by
    calc _ ≤ (9 * Z ^ 3) * (241 * 10 ^ 23 * Z ^ 53 + Cc) := Nat.mul_le_mul hch (by omega)
      _ = 2169 * 10 ^ 23 * Z ^ 56 + 9 * (Z ^ 3 * Cc) := by ring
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

/-- **The wild branch with an arbitrary certificate family** (cost `≤ Cc` on frames with entries `≤ betaW B'`):
`≤ 217·10²⁴ Z⁵⁶ + 9 Z³ Cc` for `n ≥ 3`, `Z = n + size (maxAbs B') + 3`. -/
theorem cost_decidePWG_sharp (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) (hn : 3 ≤ n)
    {Cc : ℕ} (hc : ∀ U : Mat n, (∀ i k, |U i k| ≤ (betaW B' : ℤ)) → ∀ Γ, (certF U (betaW B') Γ).cost ≤ Cc) :
    (decidePWG certF B').cost ≤ 217 * 10 ^ 24 * (n + Nat.size (maxAbs B') + 3) ^ 56 +
      9 * ((n + Nat.size (maxAbs B') + 3) ^ 3 * Cc) := by
  have h1 := cost_decidePWG_le certF B' hc
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  have hb := size_betaW_le B'
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeedG_le (s := s) le_rfl Cc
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

/-- **The wild branch with an arbitrary certificate family, as a single power** (descent part):
`≤ Z⁹⁰ + 9 Z³ Cc` for `n ≥ 3` (`217·10²⁴ ≤ 6³⁴`). -/
theorem cost_decidePWG_pow (certF : Mat n → ℕ → (Fin n → Vec n) → Costed Bool) (B' : Mat n) (hn : 3 ≤ n)
    {Cc : ℕ} (hc : ∀ U : Mat n, (∀ i k, |U i k| ≤ (betaW B' : ℤ)) → ∀ Γ, (certF U (betaW B') Γ).cost ≤ Cc) :
    (decidePWG certF B').cost ≤ (n + Nat.size (maxAbs B') + 3) ^ 90 +
      9 * ((n + Nat.size (maxAbs B') + 3) ^ 3 * Cc) := by
  have h1 := cost_decidePWG_sharp certF B' hn hc
  have hZ6 : 6 ≤ n + Nat.size (maxAbs B') + 3 := by omega
  have h2 : 217 * 10 ^ 24 * (n + Nat.size (maxAbs B') + 3) ^ 56 ≤ (n + Nat.size (maxAbs B') + 3) ^ 90 := by
    calc 217 * 10 ^ 24 * (n + Nat.size (maxAbs B') + 3) ^ 56 ≤ 6 ^ 34 * (n + Nat.size (maxAbs B') + 3) ^ 56 :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := pw6 hZ6 (i := 56) (k := 90) (by norm_num)
  omega

end QuiverMutation.E2E.A
