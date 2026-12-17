import QuiverMutation.Plane.Driver
import QuiverMutation.SelectCost

/-! # Polynomial size of the guarded on-wall sweeps on arbitrary inputs

No assumption of mutation-acyclicity or of a transported order. The bounds
concern the number of iterations, not yet the complete bit cost of the driver.
-/
namespace QuiverMutation.Plane
open Matrix Exact Dyadic
variable {n : ℕ}

/-- Explicit polynomial for the exponent in the coordinate box of §7. -/
def boxExp (n s : ℕ) :=
  let d := (1+n+(s+1))*(2*n)
  let h := d*(5*n)
  let m := 2*n+h*(3*n)
  d + (s+1)*n + (1+(n+d)+m)*2

theorem box_le (n β : ℕ) : box n β ≤ 2 ^ boxExp n β.size := by
  let d := (1+n+(β.size+1))*(2*n)
  let h := d*(5*n)
  let m := 2*n+h*(3*n)
  let D := (2*n*(1+β))^(2*n)
  let H := D^(5*n)
  let M := 4^n * H^(3*n)
  have hn : n ≤ 2^n := Nat.lt_two_pow_self.le
  have hb : 1+β ≤ 2^(β.size+1) := by have := Nat.lt_size_self β; rw [pow_succ]; omega
  have hd : D ≤ 2^d := by
    unfold d D; rw [pow_mul 2 _ (2*n),pow_add,pow_add,pow_one]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hb) _
  have hh : H ≤ 2^h := by unfold h; rw [pow_mul]; exact Nat.pow_le_pow_left hd _
  have hm : M ≤ 2^m := by
    unfold m; rw [pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hh _)
  have hp : 1+n*D ≤ 2^(1+(n+d)) := by
    have := Nat.mul_le_mul hn hd
    rw [pow_add,pow_one,pow_add]
    have : 0 < 2^n * 2^d := by positivity
    omega
  have he : (1+β)^(n-1) ≤ 2^((β.size+1)*n) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  change D * (1+β)^(n-1) * ((1+n*D)*M)^2 ≤ 2 ^ (d+(β.size+1)*n+(1+(n+d)+m)*2)
  rw [pow_add, pow_add, pow_mul 2 (1+(n+d)+m) 2, pow_add _ (1+(n+d))]
  exact Nat.mul_le_mul (Nat.mul_le_mul hd he) (Nat.pow_le_pow_left (Nat.mul_le_mul hp hm) 2)

/-- Uniform bounds for the list representing an entry of `K`. -/
lemma kernel_bounds {U : Mat n} {β : ℕ} (hU : ∀ i j, |U i j| ≤ (β:ℤ)) (i j : Fin n) :
    (kernelPoly U i j).length ≤ n*n ∧
    lnorm (kernelPoly U i j) ≤ ((n * (β * (n * DecideW.betaB n β)) : ℕ):ℤ) := by
  unfold kernelPoly
  constructor
  · apply (length_sumF _).trans
    unfold totalLength
    apply (Finset.sum_le_card_nsmul _ _ n (fun k _ => ?_)).trans (by simp)
    rw [length_scale,lpPoly,adjL]
    exact (SelC.adjEntry_length _ _ _).trans (SelC.length_adjC _).le
  · apply (norm_sumF _).trans
    apply Int.ofNat_le.mpr
    unfold totalNorm
    apply (Finset.sum_le_card_nsmul _ _ (β * (n * DecideW.betaB n β)) (fun k _ => ?_)).trans (by simp)
    rw [Int.toNat_le, lnorm_scale, abs_neg, Nat.cast_mul]
    refine mul_le_mul (hU _ _) ?_ (lnorm_nonneg _) (by positivity)
    have H := SelC.adjEntry_lnorm (LinAlg.adjC n (Dyadic.phiU U)).val k i (fun t => DecideW.abs_adjC_le hU t k i)
    rw [SelC.length_adjC] at H
    exact H

lemma row_bounds {U : Mat n} {β : ℕ} (hU : ∀ i j, |U i j| ≤ (β:ℤ)) (a : Fin n) :
    totalLength (heightPoly U a) ≤ n*(n*n) ∧
    totalNorm (heightPoly U a) ≤ n*(2*(n*(β*(n*DecideW.betaB n β)))) := by
  constructor
  · unfold totalLength
    apply (Finset.sum_le_card_nsmul _ _ (n*n) (fun i _ => ?_)).trans (by simp)
    simp only [heightPoly, length_add, length_scale]
    exact max_le (kernel_bounds hU i a).1 (kernel_bounds hU a i).1
  · unfold totalNorm
    apply (Finset.sum_le_card_nsmul _ _ (2*(n*(β*(n*DecideW.betaB n β))))
      (fun i _ => ?_)).trans (by simp)
    rw [Int.toNat_le]
    unfold heightPoly
    apply (lnorm_add _ _).trans
    rw [lnorm_scale, Nat.cast_mul, Nat.cast_ofNat]
    have h₁ := (kernel_bounds hU i a).2
    have h₂ := (kernel_bounds hU a i).2
    split <;> norm_num only [abs_neg,abs_one,one_mul] <;> linarith

def normExp (n s : ℕ) := n+(1+(n+(s+(n+SelC.bB n s))))

lemma totalNorm_le {U : Mat n} {β s : ℕ} (hU : ∀ i j, |U i j| ≤ (β:ℤ)) (hb : β ≤ 2^s)
    (a : Fin n) : totalNorm (heightPoly U a) ≤ 2 ^ normExp n s := by
  have hn : n ≤ 2^n := Nat.lt_two_pow_self.le
  refine (row_bounds hU a).2.trans ?_
  unfold normExp
  simp only [pow_add, pow_one]
  exact Nat.mul_le_mul hn (Nat.mul_le_mul le_rfl (Nat.mul_le_mul hn
    (Nat.mul_le_mul hb (Nat.mul_le_mul hn (SelC.betaB_le_two_pow hb)))))

def widthPoly (n s : ℕ) :=
  (boxExp n s+1) + (normExp n s+1) + (SelC.aS n s+1) * (n*(n*n))

theorem width_poly (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    width (companionAt B σ) a (box n (maxAbs B)) ≤ widthPoly n (maxAbs B).size := by
  have hU := DecideW.abs_companionAt_le B σ
  have hb := SelC.betaW_le_two_pow B
  exact Nat.add_le_add (Nat.add_le_add (SelC.size_le_of_le_two_pow (box_le _ _))
    (SelC.size_le_of_le_two_pow (totalNorm_le hU hb a)))
    (Nat.mul_le_mul (SelC.size_le_of_le_two_pow
      ((DecideW.rowS_Phi_le hU).trans (SelC.Sb_le_two_pow hb))) (row_bounds hU a).1)

/-- Product of the epoch and per-epoch sweep limits for the order-specific trial. -/
def sweepLimit (U : Mat n) (a : Fin n) (J : ℕ) := (1+n*(levels U a J+1)) * (n*(n-1)/2+1)

def sweepPoly (n s : ℕ) := (1+n*(n*widthPoly n s+1)) * (n*n+1)

theorem sweepLimit_poly (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    sweepLimit (companionAt B σ) a (box n (maxAbs B)) ≤ sweepPoly n (maxAbs B).size := by
  unfold sweepLimit sweepPoly levels
  have hp : n*(n-1)/2 ≤ n*n := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (by omega))
  have hw := width_poly B σ a
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left n
    (Nat.add_le_add_right (Nat.mul_le_mul_left n hw) 1)) 1) (Nat.add_le_add_right hp 1)

end QuiverMutation.Plane
