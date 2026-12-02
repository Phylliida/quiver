import QuiverMutation.E2E.A_N6Bits

/-!
# E2E (A10): `decidePolyN6` costs `K · Z²⁸`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). With the bit sizes of `A_N6Bits` (`PH n β Z`):

* `PH.constJX`: the oracle-free part of a macro-step `constJ ≤ 3090943324372303400 Z¹⁹` (the PSD test of the view
  `2 (n+1)¹² 231¹⁰`, `2·231¹⁰ ≤ 3090943324372303399·6⁷`; the rest is `≤ Z¹¹`);
* **`PH.cJumpXC`: one macro-step `≤ 30909435·10¹¹ Z¹⁹`** (`(3473 + 18) Z⁶` queries × `CoAX ≤ 49300000 Z¹³`
  `= 172106300000 Z¹⁹`, `CFPS₀ ≤ 292001 Z¹⁷`, `constJ`);
* **`PH.runXC`: one run `≤ 15764·10²³ Z²⁷`** (`NNX + 2 ≤ 510000001 Z⁸` macro-steps; extras and basis values lower
  order);
* `PH.cSeedX_split`: at a candidate order `≤ 4(2n+1)·15764·10²³ Z²⁷ + 12·10⁹ Z²⁴`;
* `cost_decideConnN6_comp`: one component of size `m` (global `Z`) `≤ (2m+1)·63056·10²³ Z²⁷ + 13·10⁹ Z²⁴`;
* **`cost_decideCompN6_sharp`**: `≤ 189168·10²³ Z²⁸` (`cost_compRec_le`, `A_Comp.lean`).

The cost bound needs no hypothesis; correctness needs Theorem X′ (`WildFrameXStmt`, `A_N6Run.lean`):
`mutationAcyclic_in_P_N6_sharp_of_X`, `mutationAcyclic_in_P_N6_of_X`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

section Step

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- **The oracle-free part of one macro-step**: `constJ ≤ 3090943324372303400 Z¹⁹`. -/
lemma PH.constJX : constJ n (XX n β) (EX n β) ≤ 3090943324372303400 * Z ^ 19 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hdf := h.divFuelX
  have hs : Nat.size (XX n β) + 1 ≤ 19 * Z ^ 3 := by
    have := size_le_t2 (t2_self (XX n β))
    have := h.xxX
    have : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ1
    omega
  have hpsd : 2 * psdCost n ≤ 3090943324372303399 * Z ^ 19 := by
    unfold psdCost
    have a1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left h.n1Z 12
    have a2 : 2 * 231 ^ 10 ≤ 3090943324372303399 * 6 ^ 7 := by norm_num
    have a3 : 6 ^ 7 * Z ^ 12 ≤ Z ^ 19 := pw6 hZ6 (i := 12) (k := 19) (by norm_num)
    calc 2 * ((n + 1) ^ 12 * 231 ^ 10) = (n + 1) ^ 12 * (2 * 231 ^ 10) := by ring
      _ ≤ Z ^ 12 * (3090943324372303399 * 6 ^ 7) := Nat.mul_le_mul a1 a2
      _ = 3090943324372303399 * (6 ^ 7 * Z ^ 12) := by ring
      _ ≤ 3090943324372303399 * Z ^ 19 := Nat.mul_le_mul_left _ a3
  have hn1 : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnZ hnZ
  have hn4 : n ^ 4 ≤ Z ^ 4 := Nat.pow_le_pow_left hnZ 4
  have hn3 : n ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hnZ 3
  have hM : cMac n 0 (EX n β) ≤ 37 * Z ^ 5 := by
    unfold cMac cDiv
    have a1 : divFuel (EX n β) * (0 + 2 * n) ≤ (17 * Z ^ 4 + 1) * (2 * Z) := Nat.mul_le_mul hdf (by omega)
    have a2 : 2 * n * n ≤ 2 * Z ^ 2 := by
      calc 2 * n * n ≤ 2 * Z * Z := by gcongr
        _ = 2 * Z ^ 2 := by ring
    have e : (17 * Z ^ 4 + 1) * (2 * Z) = 34 * Z ^ 5 + 2 * Z := by ring
    have g1 : 216 * Z ^ 2 ≤ Z ^ 5 := by simpa using pw6 hZ6 (i := 2) (k := 5) (by norm_num)
    have g2 : 6 * Z ≤ Z ^ 2 := by simpa using pw6 hZ6 (i := 1) (k := 2) (by norm_num)
    omega
  unfold constJ cCtl cWB
  set M := cMac n 0 (EX n β) with hMdef
  have T1 : n * ((Nat.size (XX n β) + 1) * (2 * n)) ≤ 38 * Z ^ 5 := by
    calc n * ((Nat.size (XX n β) + 1) * (2 * n)) ≤ Z * ((19 * Z ^ 3) * (2 * Z)) := by gcongr
      _ = 38 * Z ^ 5 := by ring
  have T2 : 4 * n ^ 3 * (n * n + 1) ≤ 8 * Z ^ 5 := by
    calc 4 * n ^ 3 * (n * n + 1) ≤ 4 * Z ^ 3 * (Z * Z + Z * Z) := by
          gcongr; exact Nat.one_le_iff_ne_zero.2 (by positivity)
      _ = 8 * Z ^ 5 := by ring
  have T3 : n * (2 * n + M) ≤ 2 * Z ^ 2 + 37 * Z ^ 6 := by
    calc n * (2 * n + M) ≤ Z * (2 * Z + 37 * Z ^ 5) := Nat.mul_le_mul hnZ (by omega)
      _ = 2 * Z ^ 2 + 37 * Z ^ 6 := by ring
  have T3' : n * (2 * n) ≤ 2 * Z ^ 2 := by
    calc n * (2 * n) ≤ Z * (2 * Z) := Nat.mul_le_mul hnZ (by omega)
      _ = 2 * Z ^ 2 := by ring
  have T4 : n * n * (8 * n ^ 4 + 1 + n + M) ≤ 8 * Z ^ 6 + Z ^ 2 + Z ^ 3 + 37 * Z ^ 7 := by
    calc n * n * (8 * n ^ 4 + 1 + n + M) ≤ Z ^ 2 * (8 * Z ^ 4 + 1 + Z + 37 * Z ^ 5) :=
          Nat.mul_le_mul hn1 (by omega)
      _ = 8 * Z ^ 6 + Z ^ 2 + Z ^ 3 + 37 * Z ^ 7 := by ring
  have T5 : 2 * (4 * n ^ 2 + 1) * (2 * n + 2) + (n + 2) * (n ^ 4 + 1) + 16 * n ^ 4 + 1 ≤
      Z ^ 5 + 18 * Z ^ 4 + 16 * Z ^ 3 + 16 * Z ^ 2 + 5 * Z + 7 := by
    calc _ ≤ 2 * (4 * Z ^ 2 + 1) * (2 * Z + 2) + (Z + 2) * (Z ^ 4 + 1) + 16 * Z ^ 4 + 1 := by gcongr
      _ = Z ^ 5 + 18 * Z ^ 4 + 16 * Z ^ 3 + 16 * Z ^ 2 + 5 * Z + 7 := by ring
  have q1 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num)
  have q2 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q4 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q5 : Z ^ 5 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q6 : Z ^ 6 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q9 : 1296 * Z ^ 7 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 7) (k := 11) (by norm_num)
  have q10 : Z ^ 11 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q11 : 1 ≤ Z := hZ1
  omega

/-- **One macro-step**: `cJumpS … CoAX ≤ 30909435·10¹¹ Z¹⁹`. -/
theorem PH.cJumpXC : cJumpS n (aW β) (EX n β) (XX n β) (CoAX n β) ≤ 30909435 * 10 ^ 11 * Z ^ 19 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  rw [cJumpS_eq, CFPS_affine]
  have h0 := CFPS0_leX hZ6 (d := n + 2) (by have := h.n3Z; omega) h.sumX
  have h1 := coefCF_leX hZ6 (d := n + 2) (by have := h.n3Z; omega) h.sumX
  have h2 := h.coefJX
  have h3 := h.constJX
  have hA := h.CoAXC
  have hc1 : coefCF (n + 2) (Nat.size (max (aW β) 2)) (Nat.size (max (E1 n (aW β) (EX n β)) 1)) (XX n β + 1) *
      CoAX n β ≤ 3473 * (Z ^ 6 * CoAX n β) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h1
  have hc2 : coefJ n (XX n β) (EX n β) * CoAX n β ≤ 18 * (Z ^ 6 * CoAX n β) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h2
  have hE : Z ^ 6 * CoAX n β ≤ 49300000 * Z ^ 19 := by
    calc Z ^ 6 * CoAX n β ≤ Z ^ 6 * (49300000 * Z ^ 13) := Nat.mul_le_mul_left _ hA
      _ = 49300000 * Z ^ 19 := by ring
  have g1 : 36 * Z ^ 17 ≤ Z ^ 19 := by simpa using pw6 hZ6 (i := 17) (k := 19) (by norm_num)
  norm_num
  omega

/-- **One run with its basis values**: `cBasX + (cRunX + cXX) ≤ 15764·10²³ Z²⁷`. -/
theorem PH.runXC : cBasX n β + (cRunX n β + cXX n β) ≤ 15764 * 10 ^ 23 * Z ^ 27 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hNN := h.NNXC
  have hJ := h.cJumpXC
  have hA := h.CoAXC
  have hB := h.cBasXC
  have hJ2 : n * n + cJumpS n (aW β) (EX n β) (XX n β) (CoAX n β) ≤ 3090943500000000001 * Z ^ 19 := by
    have : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have : Z ^ 2 ≤ Z ^ 19 := Nat.pow_le_pow_right hZ1 (by norm_num)
    norm_num at hJ
    omega
  have hM : (NNX n β + 2) * (n * n + cJumpS n (aW β) (EX n β) (XX n β) (CoAX n β)) ≤
      1576381188090943500510000001 * Z ^ 27 := by
    calc _ ≤ (510000001 * Z ^ 8) * (3090943500000000001 * Z ^ 19) := Nat.mul_le_mul hNN hJ2
      _ = 1576381188090943500510000001 * Z ^ 27 := by ring
  have hS : n * (CoAX n β + n) ≤ 49300001 * Z ^ 14 := by
    have : n ≤ Z ^ 13 := hnZ.trans (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 13 by norm_num))
    calc n * (CoAX n β + n) ≤ Z * (49300001 * Z ^ 13) := Nat.mul_le_mul hnZ (by omega)
      _ = 49300001 * Z ^ 14 := by ring
  -- the validity checks
  have hV : cValid n (CoAX n β) ≤ 246500016 * Z ^ 15 := by
    have h1 : cValid n (CoAX n β) ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoAX n β) := by
      unfold cValid
      have hZZ : n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
      calc n * (2 * n * n + 4 * n + 2 * CoAX n β) + n * (n * (4 * n * n + 6 * n + 3 * CoAX n β)) ≤
          Z * (2 * Z * Z + 4 * Z + 2 * CoAX n β) + Z * (Z * (4 * Z * Z + 6 * Z + 3 * CoAX n β)) := by gcongr
        _ = 2 * Z ^ 3 + 4 * Z ^ 2 + 2 * (Z * CoAX n β) + 4 * Z ^ 4 + 6 * Z ^ 3 + 3 * (Z ^ 2 * CoAX n β) := by ring
        _ ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoAX n β) := by
            have g1 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
            have g2 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
            have g3 : Z * CoAX n β ≤ Z ^ 2 * CoAX n β :=
              Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num))
            omega
    have h2 : Z ^ 2 * CoAX n β ≤ 49300000 * Z ^ 15 := by
      calc Z ^ 2 * CoAX n β ≤ Z ^ 2 * (49300000 * Z ^ 13) := Nat.mul_le_mul_left _ hA
        _ = 49300000 * Z ^ 15 := by ring
    have g4 : Z ^ 4 ≤ Z ^ 15 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hMV : (NNX n β + 2) * cValid n (CoAX n β) ≤ 125715008406500016 * Z ^ 23 := by
    calc _ ≤ (510000001 * Z ^ 8) * (246500016 * Z ^ 15) := Nat.mul_le_mul hNN hV
      _ = 125715008406500016 * Z ^ 23 := by ring
  -- the certificate
  have hC : cCertTwo n (CoAX n β) ≤ 920133924770 * Z ^ 27 + 49300000 * Z ^ 14 + 20 * Z ^ 5 := by
    have hpsd : psdCost n ≤ 920133924770 * Z ^ 27 := by
      unfold psdCost
      have h1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left h.n1Z 12
      have h2 : 6 ^ 15 * Z ^ 12 ≤ Z ^ 27 := pw6 hZ6 (i := 12) (k := 27) (by norm_num)
      calc (n + 1) ^ 12 * 231 ^ 10 ≤ Z ^ 12 * 231 ^ 10 := Nat.mul_le_mul_right _ h1
        _ ≤ Z ^ 12 * (920133924770 * 6 ^ 15) := Nat.mul_le_mul_left _ (by norm_num)
        _ = 920133924770 * (6 ^ 15 * Z ^ 12) := by ring
        _ ≤ 920133924770 * Z ^ 27 := Nat.mul_le_mul_left _ h2
    have hq : n * CoAX n β ≤ 49300000 * Z ^ 14 := by
      calc n * CoAX n β ≤ Z * (49300000 * Z ^ 13) := Nat.mul_le_mul hnZ hA
        _ = 49300000 * Z ^ 14 := by ring
    have hsmall : cTri n + 4 * n * n * n + n * (n + 2) ^ 4 + 2 * n * n ≤ 20 * Z ^ 5 := by
      unfold cTri
      calc 4 * n * n * n + n * (n * n + n) + 2 * n * n + 4 * n * n * n + n * (n + 2) ^ 4 + 2 * n * n ≤
          4 * Z * Z * Z + Z * (Z * Z + Z) + 2 * Z * Z + 4 * Z * Z * Z + Z * Z ^ 4 + 2 * Z * Z := by
            have : n + 2 ≤ Z := by have := h.n3Z; omega
            gcongr
        _ = 9 * Z ^ 3 + 5 * Z ^ 2 + Z ^ 5 := by ring
        _ ≤ 20 * Z ^ 5 := by
            have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
            have : Z ^ 3 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
            omega
    unfold cCertTwo cTwoX
    omega
  unfold cRunX cXX
  have g1 : 6 ^ 13 * Z ^ 14 ≤ Z ^ 27 := pw6 hZ6 (i := 14) (k := 27) (by norm_num)
  have g2 : 6 ^ 4 * Z ^ 23 ≤ Z ^ 27 := pw6 hZ6 (i := 23) (k := 27) (by norm_num)
  have g3 : Z ^ 5 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g4 : Z ^ 13 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at g1 g2 hA ⊢
  omega

end Step

/-- **At the candidate order, per component of the grid**: `4(2n+1)` runs of `≤ 15764·10²³ Z²⁷` each, plus
`≤ 12·10⁹ Z²⁴` (the point, the maximizing rows, the parameters, Berkowitz and the adjugate data). -/
theorem PH.cSeedX_split {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cSeedX n β s ≤ 2 * (2 * (2 * n + 1)) * (15764 * 10 ^ 23 * Z ^ 27) + 12 * 10 ^ 9 * Z ^ 24 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.runXC
  have hmain : 2 * (2 * (2 * n + 1)) * (cBasX n β + (cRunX n β + cXX n β)) ≤
      2 * (2 * (2 * n + 1)) * (15764 * 10 ^ 23 * Z ^ 27) := Nat.mul_le_mul_left _ hR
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
  have hparX : cParX n β s ≤ 8 * 10 ^ 6 * Z ^ 8 + 49300000 * Z ^ 13 := by
    obtain ⟨-, -, -, -, hsl, -, -⟩ := h.bitsX
    have hX := h.xxX
    have hA := h.CoAXC
    have hl2 : 64 * (Nat.size (lamX n β) + 1) ^ 2 ≤ 64 * (341 * Z ^ 4) ^ 2 := by
      have : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ (by omega)
      have : Nat.size (lamX n β) + 1 ≤ 341 * Z ^ 4 := by omega
      gcongr
    have e : 64 * (341 * Z ^ 4) ^ 2 = 7441984 * Z ^ 8 := by ring
    unfold cParX
    have g1 : 4 * Z + 4 * (18 * Z ^ 3) + 44 + 4 * Z ≤ 558016 * Z ^ 8 := by
      have : Z ≤ Z ^ 8 := by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 8 by norm_num)
      have : Z ^ 3 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have : 1 ≤ Z ^ 8 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hrows : cRowsMax n s ≤ 4 * Z ^ 2 + 524288 * Z ^ 20 := by
    have hsig : SelC.sigP n s ≤ 131072 * Z ^ 19 := by
      refine (SelC.sigP_le n s).trans ?_
      calc 2 ^ 17 * (n + 1) ^ 16 * (s + 1) ^ 3 ≤ 2 ^ 17 * Z ^ 16 * Z ^ 3 := by
            gcongr; omega
        _ = 131072 * Z ^ 19 := by ring
    unfold cRowsMax
    calc 2 * (n * (2 * n + 2 * SelC.sigP n s)) ≤ 2 * (Z * (2 * Z + 2 * (131072 * Z ^ 19))) := by gcongr
      _ = 4 * Z ^ 2 + 524288 * Z ^ 20 := by ring
  have hsetA := h.setupAXC
  rw [show (12 : ℕ) * 10 ^ 9 = 12000000000 by norm_num]
  unfold cSeedX
  generalize 2 * (2 * (2 * n + 1)) * (cBasX n β + (cRunX n β + cXX n β)) = L at hmain ⊢
  generalize 2 * (2 * (2 * n + 1)) * (15764 * 10 ^ 23 * Z ^ 27) = R at hmain ⊢
  have g1 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : Z ^ 6 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g4 : Z ^ 8 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g5 : Z ^ 12 ≤ Z ^ 13 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g6 : 6 ^ 4 * Z ^ 20 ≤ Z ^ 24 := pw6 hZ6 (i := 20) (k := 24) (by norm_num)
  have g7 : 6 ^ 11 * Z ^ 13 ≤ Z ^ 24 := pw6 hZ6 (i := 13) (k := 24) (by norm_num)
  have g8 : Z ^ 13 ≤ Z ^ 20 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at g6 g7 hsetA hparX ⊢
  omega

/-- **One component, measured with the global `Z`**: a matrix `B'` of size `m ≤ n` with entries `≤ maxAbs B` costs
`decideConnN6 B' ≤ (2m+1) · 63056·10²³ Z²⁷ + 13·10⁹ Z²⁴`, `Z = n + size (maxAbs B) + 3`. -/
theorem cost_decideConnN6_comp {n : ℕ} (B : Mat n) {m : ℕ} (B' : Mat m) (hm : m ≤ n)
    (hB' : maxAbs B' ≤ maxAbs B) :
    (decideConnN6 B').cost ≤ (2 * m + 1) * (63056 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 27) +
      13 * 10 ^ 9 * (n + Nat.size (maxAbs B) + 3) ^ 24 := by
  unfold decideConnN6
  split_ifs with h2
  · simp
  · rw [cost_bind]
    have hU := cost_decideUnitC_le B'
    have hW := cost_decidePWN6_le B'
    have hs' : Nat.size (maxAbs B') ≤ Nat.size (maxAbs B) := Nat.size_le_size hB'
    have hb := size_betaW_le B'
    have hβ1 : 1 ≤ betaW B' := le_max_left _ _
    generalize Nat.size (maxAbs B') = s' at hU hW hs' hb
    generalize hZ : n + Nat.size (maxAbs B) + 3 = Z
    have h : PH m (betaW B') Z := ⟨by omega, hβ1, by omega⟩
    have hs : m + s' + 3 ≤ Z := by omega
    have hZ6 := h.Z6
    have hZ1 : 1 ≤ Z := by omega
    have hseed := h.cSeedX_split hs
    have hPU : PU m s' ≤ Z ^ 14 := (PU_le m s').trans (Nat.pow_le_pow_left (by omega) 14)
    have hSel : SelC.SelP m s' ≤ 524288 * Z ^ 21 := by
      refine (SelC.SelP_le m s').trans ?_
      calc 2 ^ 19 * (m + 1) ^ 18 * (s' + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
            gcongr
            · omega
            · omega
        _ = 524288 * Z ^ 21 := by ring
    have e : 2 * (2 * (2 * m + 1)) * (15764 * 10 ^ 23 * Z ^ 27) =
        (2 * m + 1) * (63056 * 10 ^ 23 * Z ^ 27) := by ring
    rw [e] at hseed
    have g1 : Z ^ 14 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : 216 * Z ^ 21 ≤ Z ^ 24 := by simpa using pw6 hZ6 (i := 21) (k := 24) (by norm_num)
    generalize (2 * m + 1) * (63056 * 10 ^ 23 * Z ^ 27) = W at hseed ⊢
    rw [show (13 : ℕ) * 10 ^ 9 = 13000000000 by norm_num]
    rw [show (12 : ℕ) * 10 ^ 9 = 12000000000 by norm_num] at hseed
    split_ifs
    · rw [cost_pure]; omega
    · omega

/-- **The components, summed**: `decideCompN6 ≤ 189168·10²³ Z²⁸` (`cost_compRec_le` with `F = 63056·10²³ Z²⁷`,
`G = 13·10⁹ Z²⁴`: `3n F + n G + n(n+1)⁴ ≤ 3Z·F`). -/
theorem cost_decideCompN6_sharp (n : ℕ) (B : Mat n) :
    (decideCompN6 n B).cost ≤ 189168 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 28 := by
  have h := cost_compRec_le (fun _ B' => decideConnN6 B') (N := n) (M := maxAbs B)
    (F := 63056 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 27)
    (G := 13 * 10 ^ 9 * (n + Nat.size (maxAbs B) + 3) ^ 24)
    (fun B' hm hM => cost_decideConnN6_comp B B' hm hM) n B le_rfl le_rfl
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (compRec (fun _ B' => decideConnN6 B') n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hnZ ⊢
  generalize (compRec (fun _ B' => decideConnN6 B') n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have h1 : 3 * n * (63056 * 10 ^ 23 * Z ^ 27) + 9 * (63056 * 10 ^ 23 * Z ^ 27) ≤
      189168 * 10 ^ 23 * Z ^ 28 := by
    calc _ = (3 * n + 9) * (63056 * 10 ^ 23 * Z ^ 27) := by ring
      _ ≤ (3 * Z) * (63056 * 10 ^ 23 * Z ^ 27) := Nat.mul_le_mul_right _ (by omega)
      _ = 189168 * 10 ^ 23 * Z ^ 28 := by ring
  have h2 : n * (13 * 10 ^ 9 * Z ^ 24) ≤ 13 * 10 ^ 9 * Z ^ 25 := by
    calc n * (13 * 10 ^ 9 * Z ^ 24) ≤ Z * (13 * 10 ^ 9 * Z ^ 24) := Nat.mul_le_mul_right _ (by omega)
      _ = 13 * 10 ^ 9 * Z ^ 25 := by ring
  have h3 : n * (n + 1) ^ 4 ≤ Z ^ 5 := by
    calc n * (n + 1) ^ 4 ≤ Z * Z ^ 4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = Z ^ 5 := by ring
  have g1 : Z ^ 5 ≤ Z ^ 25 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 25 ≤ Z ^ 27 := Nat.pow_le_pow_right hZ1 (by norm_num)
  generalize 3 * n * (63056 * 10 ^ 23 * Z ^ 27) = A at h h1
  omega

/-- For `n ≤ 2` every component has size `≤ 2` and costs nothing: `decideCompN6 ≤ n(n+1)⁴`. -/
theorem cost_decideCompN6_small (n : ℕ) (B : Mat n) (hn : n ≤ 2) :
    (decideCompN6 n B).cost ≤ n * (n + 1) ^ 4 := by
  have h := cost_compRec_le (fun _ B' => decideConnN6 B') (N := n) (M := maxAbs B) (F := 0) (G := 0)
    (fun {m} B' hm _ => by
      have h2 : m ≤ 2 := by omega
      simp [decideConnN6, h2]) n B le_rfl le_rfl
  simpa using h

end QuiverMutation.E2E.A

namespace QuiverMutation

open Matrix Costed

/-- **The polynomial-time decision procedure with the balanced grid, the maximizing rows and the budget of
Theorem X′.** -/
def decidePolyN6 {n : ℕ} (B : Mat n) : Costed Bool := E2E.A.decideCompN6 n B

/-- **Correctness, given Theorem X′** (`WildFrameXStmt`). -/
theorem decidePolyN6_iff_of_X (hX : E2E.A.WildFrameXStmt) {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decidePolyN6 B).val = true ↔ MutationAcyclic B :=
  E2E.A.decideCompN6_iff hX n B hB

/-- **Polynomial cost with an explicit constant**: `≤ 189168·10²³ (n + s + 3)^28` (no hypothesis). -/
theorem cost_decidePolyN6_sharp {n : ℕ} (B : Mat n) :
    (decidePolyN6 B).cost ≤ 189168 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 28 :=
  E2E.A.cost_decideCompN6_sharp n B

/-- **As a single power**: `≤ (n + s + 3)^65` (`189168·10²³ ≤ 6³⁷` for `n ≥ 3`; for `n ≤ 2` the components cost
nothing). -/
theorem cost_decidePolyN6_le {n : ℕ} (B : Mat n) :
    (decidePolyN6 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 65 := by
  have hZ1 : 1 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  by_cases hn : n ≤ 2
  · have h := E2E.A.cost_decideCompN6_small n B hn
    show (E2E.A.decideCompN6 n B).cost ≤ _
    calc (E2E.A.decideCompN6 n B).cost ≤ n * (n + 1) ^ 4 := h
      _ ≤ (n + Nat.size (maxAbs B) + 3) * (n + Nat.size (maxAbs B) + 3) ^ 4 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = (n + Nat.size (maxAbs B) + 3) ^ 5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hZ1 (by norm_num)
  · have h := cost_decidePolyN6_sharp B
    have hZ6 : 6 ≤ n + Nat.size (maxAbs B) + 3 := by omega
    calc (decidePolyN6 B).cost ≤ 189168 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 28 := h
      _ ≤ 6 ^ 37 * (n + Nat.size (maxAbs B) + 3) ^ 28 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := E2E.A.pw6 hZ6 (i := 28) (k := 65) (by norm_num)

/-- **Mutation-acyclicity in polynomial time at exponent 28, given Theorem X′**: `decidePolyN6` is correct and costs
`≤ 189168·10²³ (n + s + 3)^28`. -/
theorem mutationAcyclic_in_P_N6_sharp_of_X (hX : E2E.A.WildFrameXStmt) {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN6 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN6 B).cost ≤ 189168 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 28 :=
  ⟨decidePolyN6_iff_of_X hX hB, cost_decidePolyN6_sharp B⟩

/-- **As a single power, given Theorem X′**: `k = 65`. -/
theorem mutationAcyclic_in_P_N6_of_X (hX : E2E.A.WildFrameXStmt) {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN6 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN6 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 65 :=
  ⟨decidePolyN6_iff_of_X hX hB, cost_decidePolyN6_le B⟩

end QuiverMutation
