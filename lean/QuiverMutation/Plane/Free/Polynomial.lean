import QuiverMutation.Plane.Free.FullCost
import QuiverMutation.Plane.Bit.Degree
/-! # A polynomial with nonnegative coefficients for the uncapped solver

The graded replica below is checked *definitionally* against the component
charge. Its coefficient sum majorizes all subproblems at once. -/
namespace QuiverMutation.Plane.Free
namespace P
open Bit.Grade

def sky (n d : G) := d*(3*n+10)
def entryExp (n s : G) := n * xBits (n*n+Bit.Grade.normExp n s+2) (aS n s)+1
def extent (n l w : G) := 2*(l+w+n) + (1+2*(4*n+4)) + 1
def spanPoly (n k : G) := (1+n*(k+1))*(n*n+1)
def perCross (n k C : G) := (2*k+17)*C + (37*C + 5*(n*C))
def perGo (D n k C : G) := D + (n*(n*C) + (2*C+n*(D+perCross n k C)))
def descentBill (D n k C : G) := D+(n*C+n*(9*C))+spanPoly n k * perGo D n k C+D
def signBill (n s a depth : G) :=
  (loopW n s a + 2) * exactBlock n s a (depth+2+loopW n s a)
def levelBits (n s : G) := sky n (entryExp n s)
def frameBits (n s : G) :=
  let k := levelBits n s
  n+s+k+spanPoly n k * (n*(k+4))
def polyBits (n s : G) := charW n s + derivW n s +
  extent n (n*n+Bit.Grade.normExp n s) (probeW (6*frameBits n s+4))
def bulk (n s : G) := 1024*(n+4)^6*(n+s+polyBits n s+aS n s+10)^4
def signPay (n s : G) := signBill n (polyBits n s) (aS n s) (loopW n (derivW n s) (aS n s))
def prepPay (n s : G) := buildBill (bulk n s) n s + exactBill n (polyBits n s) (aS n s)
def gatePay (n s : G) := bulk n s + signPay n s + n*signPay n s
def descentPay (n s : G) := P.descentBill (bulk n s) n (levelBits n s) (signPay n s)
def trialPay (n s : G) := prepPay n s + (gatePay n s + descentPay n s)

def partPay (n s : G) := scans n s + (treeBill n s + (n*pivotBill n (2*(ratW n (s+1)+1)) +
  ((findBill n s + trialPay n s) + (n+s+3)^40)))

def total (n s : G) := splitBill n s + partPay n s
end P
open Bit.Grade (X Y)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
lemma graded (i j) : (P.total X Y).fn i j = total i j := rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
lemma degree {i j z : ℕ} (hz : 1 ≤ z) (hi : i ≤ z) (hj : j ≤ z) :
    total i j ≤ total 1 1 * z ^ 210 := by
  have h := (P.total X Y).ok i j z hz hi hj
  rw [graded,graded,show (P.total X Y).deg = 210 by rfl] at h
  exact h

def coefficient := total 1 1 + total 1 1

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
lemma coefficient_le : coefficient ≤ 3^212 := by decide +kernel

/-- Executable, including weights. No box, level, sweep or quotient cutoff. -/
def projectedC {n : ℕ} (B : Mat n) := components meter n B

theorem projectedC_iff {n : ℕ} {B : Mat n} (hb : IsSkew B) :
    (projectedC B).val = true ↔ MutationAcyclic B := components_iff meter hb

theorem projectedC_cost {n : ℕ} {B : Mat n} (hb : IsSkew B) :
    (projectedC B).cost ≤ coefficient * (n+(maxAbs B).size+3)^211 := by
  let z := n+(maxAbs B).size+3
  have hz : 1 ≤ z := by unfold z;omega
  have hn : n ≤ z := by unfold z;omega
  have hs : (maxAbs B).size ≤ z := by unfold z;omega
  apply (components_cost (fun _ _ hi hj => degree hz hi hj) n B hb hn hs).trans
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [←Nat.add_mul]
  change z*(coefficient*z^210) ≤ coefficient*z^211
  rw [mul_comm z, mul_assoc, pow_succ _ 210]

/-- Correctness and an all-input bit-weighted tick bound on the same
well-founded algorithm. The exponent is a coarse majorant, not a bound
on Lean interpreter instructions or a verification of a Python program. -/
theorem projected_in_P {n : ℕ} {B : Mat n} (hb : IsSkew B) :
    ((projectedC B).val = true ↔ MutationAcyclic B) ∧
    (projectedC B).cost ≤ (n+(maxAbs B).size+3)^423 := by
  refine ⟨projectedC_iff hb,(projectedC_cost hb).trans ?_⟩
  have hh : 3 ≤ n+(maxAbs B).size+3 := by omega
  rw [show (423:ℕ) = 212+211 from rfl,pow_add]
  exact Nat.mul_le_mul_right _ (coefficient_le.trans (Nat.pow_le_pow_left hh _))
end QuiverMutation.Plane.Free
