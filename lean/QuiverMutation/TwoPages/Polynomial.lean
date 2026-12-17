import QuiverMutation.TwoPages.Accounting
import QuiverMutation.Plane.Bit.Degree

/-! Polynomiality of the actual charge. The following expression uses the
semantics of graded bounds (`Plane.Bit.Grade.G`): its evaluation is checked
by definitional equality, and its degree and coefficient bound by the kernel. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit

private def budget (n s : Grade.G) : Grade.G :=
  let l := Grade.boxExp n s
  let w := Grade.work n s
  let span := Grade.W n s + (n*n + Grade.normExp n s+(n+6)+Grade.probeW w+n) + (n+2) + l + 1
  let D := Grade.block n s + 128*(n+4)^5*(span+1)*(n+s+span+Grade.aS n s+10)^2
  let C := D + 2*Grade.exactBill n span (Grade.aS n s)
  let cross := (w+w+8)*C + ((n*C+4*C) + 5*(n*C))
  let round := D + n*(n*C) + (2*C+n*(D+cross))
  let trial := D + (n*C + (n*C + ((1+n*(l+1))*((n*n+1)*round)+D)))
  let grid := (n+1)*(D+trial)
  let b := Grade.bill n s
  let inspect := Grade.block n s + (b + (b + (n*b + grid)))
  let order := Grade.buildBill (Grade.block n s) n s + inspect
  Grade.splitBill n s + (Grade.scans n s + (Grade.treeBill n s +
    (n*Grade.pivotBill n (2*(Grade.ratW n (s+1)+1)) +
    ((Grade.findBill n s + order) + Grade.cExt n * Grade.gameWord n))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private lemma budget_eq (i j : ℕ) : (budget Grade.X Grade.Y).fn i j = price i j := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma price_bound {i j z : ℕ} (hz : 1 ≤ z) (hi : i ≤ z) (hj : j ≤ z) :
    price i j ≤ price 1 1 * z^65 := by
  have h := (budget Grade.X Grade.Y).ok i j z hz hi hj
  rw [budget_eq,budget_eq,show (budget Grade.X Grade.Y).deg = 65 by rfl] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma coefficient : price 1 1 + price 1 1 ≤ 3^108 := by decide +kernel

variable {n : ℕ} {B : Mat n}

/-- End-to-end cost including component splitting, failed orders and all
reached trials. The coefficient is independent of both rank and entries. -/
theorem grid_cost (hb : IsSkew B) :
    (decideC B).cost ≤ (price 1 1 + price 1 1)*(n+(maxAbs B).size+3)^66 := by
  let z := n+(maxAbs B).size+3
  have hz : 1 ≤ z := by unfold z;omega
  have hn : n ≤ z := by unfold z;omega
  have hs : (maxAbs B).size ≤ z := by unfold z;omega
  apply (split_cost (fun _ _ hi hj => price_bound hz hi hj) n B hb hn hs).trans
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [←Nat.add_mul]
  change z*((price 1 1 + price 1 1)*z^65) ≤ (price 1 1 + price 1 1)*z^66
  rw [mul_comm z, mul_assoc, pow_succ _ 65]

/-- **The two-page polynomial-time theorem.** For the same computable
procedure, correctness and a uniform bit-weighted charge. This is a coarse
bound in the repository's bit model, not a bound on interpreter steps. -/
theorem two_pages_in_P (hb : IsSkew B) :
    ((decideC B).val = true ↔ MutationAcyclic B) ∧
    (decideC B).cost ≤ (n+(maxAbs B).size+3)^174 := by
  refine ⟨decideC_iff hb,(grid_cost hb).trans ?_⟩
  rw [show (174:ℕ) = 108+66 by rfl,pow_add]
  exact Nat.mul_le_mul_right _ (coefficient.trans (Nat.pow_le_pow_left (by omega) _))
end QuiverMutation.TwoPages
