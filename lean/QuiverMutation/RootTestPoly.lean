import QuiverMutation.RootTest
import QuiverMutation.DecideWildPoly

/-!
# The closed form of the root test's cost

`RP_le : RP n s ≤ (n + 2)^57 · (n + s + 2)^3`, so `cost_rootTestC_poly`:
`(rootTestC B v).cost ≤ (n + 2)^57 · (n + size X + 2)^3` when `|v_i| ≤ X` (every `B`).

The bookkeeping uses two bases, `Z = n + 2` for quantities depending on `n` only and `Y = n + s + 2` for the bit
size `s`, with statements `x ≤ Z^a · Y^b`. The macro bound `CFPS` is quadratic in its bit-size arguments
(`CFPS_le2 : ≤ Z^40 Y^2`) and the number of phases is linear in `s`, so the degree in `s` is `3`.
-/

namespace QuiverMutation

namespace RootTest

open DecideW

section TwoBase

variable {Z Y : ℕ} (hZ : 2 ≤ Z) (hY : 1 ≤ Y)
include hZ hY

lemma qw {x a b a' b' : ℕ} (hx : x ≤ Z ^ a * Y ^ b) (ha : a ≤ a' := by norm_num) (hb : b ≤ b' := by norm_num) :
    x ≤ Z ^ a' * Y ^ b' :=
  hx.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha) (Nat.pow_le_pow_right hY hb))

omit hZ hY in
lemma qm {x y a b c d : ℕ} (hx : x ≤ Z ^ a * Y ^ b) (hy : y ≤ Z ^ c * Y ^ d) :
    x * y ≤ Z ^ (a + c) * Y ^ (b + d) := by
  calc x * y ≤ (Z ^ a * Y ^ b) * (Z ^ c * Y ^ d) := Nat.mul_le_mul hx hy
    _ = _ := by rw [pow_add, pow_add]; ring

lemma qa {x y a b c d : ℕ} (hx : x ≤ Z ^ a * Y ^ b) (hy : y ≤ Z ^ c * Y ^ d) :
    x + y ≤ Z ^ (max a c + 1) * Y ^ (max b d) := by
  have h1 := qw hZ hY hx (le_max_left a c) (le_max_left b d)
  have h2 := qw hZ hY hy (le_max_right a c) (le_max_right b d)
  rw [pow_succ]
  calc x + y ≤ Z ^ max a c * Y ^ max b d + Z ^ max a c * Y ^ max b d := Nat.add_le_add h1 h2
    _ = Z ^ max a c * Y ^ max b d * 2 := by ring
    _ ≤ Z ^ max a c * Y ^ max b d * Z := Nat.mul_le_mul_left _ hZ
    _ = Z ^ max a c * Z * Y ^ max b d := by ring

omit hZ hY in
lemma qz {x a : ℕ} (hx : x ≤ Z ^ a) : x ≤ Z ^ a * Y ^ 0 := by simpa using hx

omit hZ hY in
lemma qy {x b : ℕ} (hx : x ≤ Y ^ b) : x ≤ Z ^ 0 * Y ^ b := by simpa using hx

/-- **The macro bound, two bases**: with `n + 2 ≤ Z`, oracle charge `Co ≤ Z` and the bit sizes summing to
`≤ Z² Y`, `CFPS ≤ Z^40 Y²`. -/
theorem CFPS_le2 {n sa sE X Co : ℕ} (hn : n + 2 ≤ Z) (hCo : Co ≤ Z ^ 1)
    (hW : n + sa + sE + X + 1 ≤ Z ^ 2 * Y ^ 1) : Affine.CFPS n sa sE X Co ≤ Z ^ 40 * Y ^ 2 := by
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  have c3 : 3 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have c4 : 4 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have c5 : 5 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c6 : 6 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c8 : 8 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c12 : 12 ≤ Z ^ 4 := Pc hZ (by norm_num)
  have c19 : 19 ≤ Z ^ 5 := Pc hZ (by norm_num)
  have c62 : 62 ≤ Z ^ 6 := Pc hZ (by norm_num)
  have c100 : 100 ≤ Z ^ 7 := Pc hZ (by norm_num)
  have hnn : n * n ≤ Z ^ 2 := Pw hZ (Pm hZ en en)
  have hn3 : 2 * n * n * n ≤ Z ^ 4 := Pw hZ (Pm hZ (Pm hZ (Pm hZ e2 en) en) en)
  have hcb : Affine.classBound n ≤ Z ^ 4 := by
    unfold Affine.classBound; exact Pw hZ (Pm hZ e2 (Ppow hZ 3 en1))
  have hcTp : Affine.cTp n Co ≤ Z ^ 5 := by
    unfold Affine.cTp
    exact Pw hZ (Pa hZ hn3 (Pm hZ en (Pa hZ hCo (Pm hZ e2 en))))
  have hcFl : Affine.cFl n Co ≤ Z ^ 6 := by unfold Affine.cFl; exact Pw hZ (Pa hZ hcTp hCo)
  have hpre : Affine.preCostF n n ≤ Z ^ 32 := by
    unfold Affine.preCostF
    have g1 : 4 * n ^ 2 * n ^ 2 ≤ Z ^ 6 := Pw hZ (Pm hZ (Pm hZ c4 (Ppow hZ 2 en)) (Ppow hZ 2 en))
    have g2 : Affine.classBound n + 2 ≤ Z ^ 5 := Pw hZ (Pa hZ hcb e2)
    have g3 : 100 * (Affine.classBound n + 2) ^ 4 * (n + 1) ^ 4 ≤ Z ^ 31 :=
      Pw hZ (Pm hZ (Pm hZ c100 (Ppow hZ 4 g2)) (Ppow hZ 4 en1))
    exact Pw hZ (Pa hZ g1 g3)
  have hLw : Affine.LwB n ≤ Z ^ 10 := by
    unfold Affine.LwB
    exact Pw hZ (Pa hZ (Pa hZ (Pm hZ c4 en) (Pm hZ c6 (Pa hZ hcb e1))) c8)
  have hδ : Affine.δBnd n ≤ Z ^ 7 := by
    unfold Affine.δBnd; exact Pw hZ (Pm hZ e2 (Pa hZ e1 (Pm hZ e2 hcb)))
  have hbd : Affine.bdBnd n ≤ Z ^ 9 := by
    unfold Affine.bdBnd; exact Pw hZ (Pm hZ (Pm hZ e2 en) hδ)
  have hfuel : Affine.fuelBnd n ≤ Z ^ 16 := by
    unfold Affine.fuelBnd; exact Pw hZ (Pa hZ (Pm hZ hcb (Pa hZ (Pm hZ en hbd) e1)) e1)
  have hcX : Affine.cXBnd n Co ≤ Z ^ 7 := by
    unfold Affine.cXBnd; exact Pw hZ (Pa hZ (Pm hZ (Pm hZ e2 en) en) hcFl)
  have hblk : Affine.blkBnd n Co ≤ Z ^ 13 := by
    unfold Affine.blkBnd
    have g1 : 2 * n * n + 6 * n + 8 * n + 2 + Affine.cFl n Co ≤ Z ^ 8 :=
      Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ (Pm hZ (Pm hZ e2 en) en) (Pm hZ c6 en)) (Pm hZ c8 en)) e2) hcFl)
    exact Pw hZ (Pm hZ (Pa hZ hcb e1) g1)
  -- the bit-size terms
  have heP : Affine.ePS n sa sE X ≤ Z ^ 9 * Y ^ 1 := by
    unfold Affine.ePS
    exact qw hZ hY (qm (qz (Pa hZ (Pm hZ c19 en) c12)) hW)
  have hnb : Affine.nbPS n sa sE X ≤ Z ^ 9 * Y ^ 1 := by
    unfold Affine.nbPS
    exact qw hZ hY (qa hZ hY (qm (qz c62) hW) (qz e2))
  have hRP : Affine.RPS n sa sE X ≤ Z ^ 24 * Y ^ 1 := by
    unfold Affine.RPS
    have g1 : n * (Affine.LwB n + 1) * 5 * n ^ 3 ≤ Z ^ 18 :=
      Pw hZ (Pm hZ (Pm hZ (Pm hZ en (Pa hZ hLw e1)) c5) (Ppow hZ 3 en))
    have g2 : n * (2 * Affine.ePS n sa sE X + 3) * 5 * n ^ 3 ≤ Z ^ 18 * Y ^ 1 :=
      qw hZ hY (qm (qm (qm (qz en) (qa hZ hY (qm (qz e2) heP) (qz c3))) (qz c5)) (qz (Ppow hZ 3 en)))
    have g3 : 5 * n ^ 3 ≤ Z ^ 6 := Pw hZ (Pm hZ c5 (Ppow hZ 3 en))
    have g4 : Affine.fuelBnd n * (5 * n ^ 3 + 5 * n) ≤ Z ^ 23 :=
      Pw hZ (Pm hZ hfuel (Pa hZ g3 (Pm hZ c5 en)))
    exact qw hZ hY (qa hZ hY (qa hZ hY (qa hZ hY (qz g1) g2) (qz g3)) (qz g4))
  have hfast : Affine.fastPS n sa sE X Co ≤ Z ^ 37 * Y ^ 2 := by
    unfold Affine.fastPS
    have g1 : Affine.RPS n sa sE X + 4 + Affine.cXBnd n Co ≤ Z ^ 26 * Y ^ 1 :=
      qw hZ hY (qa hZ hY (qa hZ hY hRP (qz c4)) (qz hcX))
    have g2 := qm hnb g1
    exact qw hZ hY (qa hZ hY (qa hZ hY (qa hZ hY (qa hZ hY (qa hZ hY (qz hpre) (qz hcFl)) hRP) (qz hcX)) g2)
      (qz hblk))
  have hcomp : Affine.compPS n sa sE X Co ≤ Z ^ 38 * Y ^ 2 := by
    unfold Affine.compPS
    have g1 : (n + 1) ^ 3 + 1 ≤ Z ^ 4 := Pw hZ (Pa hZ (Ppow hZ 3 en1) e1)
    have g2 : Affine.cTp n Co + 4 * n * n * n + 4 ≤ Z ^ 7 :=
      Pw hZ (Pa hZ (Pa hZ hcTp (Pm hZ (Pm hZ (Pm hZ c4 en) en) en)) c4)
    exact qw hZ hY (qa hZ hY (qz (Pm hZ g1 g2)) hfast)
  unfold Affine.CFPS
  exact qw hZ hY (qm (qz en) (qa hZ hY (qz (Pa hZ (Pm hZ c4 (Ppow hZ 5 en)) hnn)) hcomp))

end TwoBase

/-- **The closed form of `RP`**: `RP n s ≤ (n + 2)^57 · (n + s + 2)^3`. -/
theorem RP_le (n s : ℕ) : RP n s ≤ (n + 2) ^ 57 * (n + s + 2) ^ 3 := by
  set Z := n + 2 with hZdef
  set Y := n + s + 2 with hYdef
  have hZ : 2 ≤ Z := by omega
  have hY : 1 ≤ Y := by omega
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  have c4 : 4 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have c6 : 6 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c10 : 10 ≤ Z ^ 4 := Pc hZ (by norm_num)
  have cK : Kd ≤ Z ^ 11 := Pc hZ (by unfold Kd; norm_num)
  have hns : n + s ≤ Z ^ 0 * Y ^ 1 := by simp; omega
  have hW : n + (s + 2) + (s + 1) + (n + s) + 1 ≤ Z ^ 2 * Y ^ 1 := by
    have : 4 * Y ≤ Z ^ 2 * Y := Nat.mul_le_mul_right Y c4
    rw [pow_one]; omega
  have hCF := CFPS_le2 hZ hY (n := n) (sa := s + 2) (sE := s + 1) (X := n + s) (Co := n + 1) (by omega) en1 hW
  have hcPh : cPhase n ≤ Z ^ 9 := by
    unfold cPhase
    exact Pw hZ (Pa hZ (Pa hZ (Pm hZ c4 (Ppow hZ 5 en)) (Pm hZ (Pm hZ c10 en) en)) (Pm hZ c10 en))
  have hph : phaseP n s ≤ Z ^ 41 * Y ^ 2 := by
    unfold phaseP; exact qw hZ hY (qa hZ hY (qz hcPh) hCF)
  have hF : n * (Kd * (n + s) + 1) + 1 ≤ Z ^ 14 * Y ^ 1 :=
    qw hZ hY (qa hZ hY (qm (qz en) (qa hZ hY (qm (qz cK) hns) (qz e1))) (qz e1))
  have h4 : 4 * (n + s) + 4 ≤ Z ^ 3 * Y ^ 1 := qw hZ hY (qa hZ hY (qm (qz c4) hns) (qz c4))
  have hpre : cPreR n ≤ Z ^ 6 := by
    unfold cPreR
    exact Pw hZ (Pa hZ (Pa hZ (Pm hZ (Pm hZ c4 en) en) (Pm hZ c6 en)) c4)
  have := qw hZ hY (qa hZ hY (qz hpre) (qa hZ hY h4 (qm hF hph))) (a' := 57) (b' := 3)
  unfold RP
  exact this

/-- **The root test's cost, closed form**: `(n + 2)^57 · (n + size X + 2)^3` when `|v_i| ≤ X`, for every `B`. -/
theorem cost_rootTestC_poly {n : ℕ} (B : Mat n) (v : Vec n) {X : ℕ} (hv : ∀ i, |v i| ≤ X) :
    (rootTestC B v).cost ≤ (n + 2) ^ 57 * (n + Nat.size X + 2) ^ 3 :=
  (cost_rootTestC_le B v hv).trans (RP_le n (Nat.size X))

end RootTest

end QuiverMutation
