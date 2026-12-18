import QuiverMutation.Plane.Free.ArithmeticSelect
/-! # The actual front end at a proposed order
The signed bracket is computed using the shared Taylor expansion. Its
derivative and kernel signs are individual rational searches. After these
tests a single signed bisection prepares the point for the entire descent. -/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Exact Dyadic Laurent Costed
variable {n : ℕ} {B U : Mat n} {o : Equiv.Perm (Fin n)} {a : Fin n} {m : Meter}

def gateDepth (n s : ℕ) := depth n (derivW n s) (n+1) (lengthD n s)
def anchorDepth (n s : ℕ) := depth n (n*n+normExp n s) n (lengthD n s)
def setupBill (n s : ℕ) := overhead n + queryBill n (n+1) (gateDepth n s)
def checkBill (n s : ℕ) := overhead n + queryBill n (n+1) (gateDepth n s) + n * queryBill n n (anchorDepth n s)

/-- The setup block covers constructing Φ by dense products, scalar
Berkowitz and the adjugate loop, and the n² lists for the kernel. -/
def setup (U : Mat n) : Costed (Pack U) :=
  let d := (build 0 U).val
  let k := ratSteps n (derivL d.f) d.S
  let bs := bisC (probeCharge n - 16) (taylor n d.f) 0 d.S k
  let p := bs.val
  have eq : d = data U := build_val _ _
  have dep : k = kRho U := by rw [steps_eq];unfold k;rw [eq];rfl
  have ep : (p.1-(p.2-p.1),p.2) = ends U := by
    unfold p bs;rw [bis_val,taylor_eq,dep,eq];rfl
  ⟨⟨d,k,(p.1-(p.2-p.1),p.2),eq,dep,ep⟩,overhead n + (evalCharge n (n+1)+(k+2)*16+bs.cost)⟩
lemma setup_val (m : Meter) (U : Mat n) : (setup U).val = (prepare m U).val := by
  simp only [setup,prepare,bis_val,taylor_eq,build_val]
lemma deriv_len (U : Mat n) : (derivL (charL U)).length ≤ n+1 := by simp [derivL,charL,LinAlg.berk_length]
lemma setup_cost (B : Mat n) (o : Equiv.Perm (Fin n)) :
    (setup (companionAt B o)).cost ≤ setupBill n (maxAbs B).size := by
  have t := depth_bound n (deriv_span B o).mag (deriv_len _) (row_tight B o)
  let k := ratSteps n (derivL (charL (companionAt B o))) (rowS (Dyadic.phiU (companionAt B o)))
  change k ≤ gateDepth n (maxAbs B).size at t
  have v : 16 ≤ probeCharge n := by unfold probeCharge;exact (show 16 ≤ 64 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have q := Nat.mul_le_mul_right (probeCharge n) (Nat.add_le_add_right t 2)
  have lo := Nat.mul_le_mul_left k v
  simp only [setup,build_val,data,bis_cost]
  change overhead n + (evalCharge n (n+1)+(k+2)*16+k*(probeCharge n-16)) ≤ _
  rw [setupBill,queryBill,Nat.mul_sub,Nat.add_mul k 2];rw [Nat.add_mul k 2] at q;omega

def signs (p : Pack U) : Signer := query n p.d.S (positive p.d.f) p.p.1 p.p.2
lemma signs_val (p : Pack U) : plain (signs p) = signU U := by
  funext g;rw [plain,signs,signed_value,p.eq,p.ends_eq];rfl

def check (m : Meter) (p : Pack U) (a : Fin n) (f : Poly) : Costed (Option (Start U a m)) :=
  let t := signs p (derivL p.d.f)
  let sg := batch fun i => signs p (p.d.K i a)
  let cost := overhead n + t.cost + sg.cost
  if h : matchesP f p.d.f ∧ p.certify ∧ t.val ≠ 0 ∧ E2E.A.lamTest U sg.val then
    let d : Forms n := ⟨fun i => p.d.K i a,fun i => LP.scale (if sg.val a = -1 then -1 else 1) (p.d.K a i),
      LP.scale (if sg.val a = -1 then -1 else 1) (p.d.K a a)⟩
    have seen : sg.val = (fun i => signU U (kernelPoly U i a)) := by
      unfold sg;rw [batch_val,p.eq];exact funext fun i => congrFun (signs_val p) _
    have ef : d = actual U a := by unfold d;rw [seen,p.eq];rfl
    ⟨some ⟨p.signer m,d,p.plain m,ef,p.pass ▸ h.2.1,seen ▸ h.2.2.2,p,rfl⟩,cost⟩
  else ⟨none,cost⟩

lemma check_val (m : Meter) (p : Pack U) (a : Fin n) (f : Poly) : (check m p a f).val = (gate m p a f).val := by
  have eq (g) : (signs p g).val = (p.signer m g).val := congrFun ((signs_val p).trans (p.plain m).symm) g
  have uniq (x y : Start U a m) (e : x.s = y.s) : x = y := by
    have q := x.frm.trans y.frm.symm
    cases x; cases y; congr
  have v : (batch fun i => signs p (p.d.K i a)).val = (batch fun i => p.signer m (p.d.K i a)).val := by
    simp only [batch_val,eq]
  unfold check gate;dsimp only
  by_cases h : matchesP f p.d.f ∧ p.certify ∧ (signs p (derivL p.d.f)).val ≠ 0 ∧
      E2E.A.lamTest U (batch fun i => signs p (p.d.K i a)).val
  · rw [dif_pos h];rw [v,eq] at h;rw [dif_pos h];exact congrArg some (uniq _ _ rfl)
  · rw [dif_neg h];rw [v,eq] at h;rw [dif_neg h]
lemma check_cost (m : Meter) (p : Pack (companionAt B o)) (a : Fin n) (f : Poly) :
    (check m p a f).cost ≤ checkBill n (maxAbs B).size := by
  let s := (maxAbs B).size
  have der : (signs p (derivL p.d.f)).cost ≤ queryBill n (n+1) (gateDepth n s) := by
    unfold signs;rw [p.eq];exact query_cost _ _ _ (deriv_span B o).mag (deriv_len _) (row_tight _ _)
  have anchor (i) : (signs p (p.d.K i a)).cost ≤ queryBill n n (anchorDepth n s) := by
    unfold signs;rw [p.eq];exact query_cost _ _ _ (kernel_span B o i a).mag ((Sample.thin _ a).A i) (row_tight _ _)
  unfold check;dsimp only;split <;> exact Nat.add_le_add (Nat.add_le_add_left der _) (batch_le anchor)

def precision (n s : ℕ) := Sample.steps n (lengthD n s) (Sample.size n s) (Sample.len n)
def pointBill (n s : ℕ) := (precision n s + 2) * probeCharge n

def pointC (p : Pack U) (s : ℕ) : Costed Sample.Point := do
  let k := precision n s
  tick ((k+2)*16)
  let x ← bisC (probeCharge n - 16) (positive p.d.f) p.p.1 p.p.2 k
  let b := Sample.expX (lengthD n s) (Sample.size n s) (Sample.len n)
  pure ⟨x.1,(1 / ((2:ℚ)^b)^(n-1))/2⟩
lemma point_val (p : Pack (companionAt B o)) : (pointC p (maxAbs B).size).val = Sample.pair B o := by
  simp only [pointC,val_bind,val_pure,p.eq,p.ends_eq,bis_val];rfl
lemma point_cost (p : Pack U) (s : ℕ) : (pointC p s).cost ≤ pointBill n s := by
  have t : 16 ≤ probeCharge n := by unfold probeCharge;exact (show 16 ≤ 64 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have l := Nat.mul_le_mul_left (precision n s) t
  rw [pointC,cost_bind,cost_tick,cost_bind,bis_cost,cost_pure,pointBill,Nat.mul_sub,Nat.add_mul,Nat.add_mul];omega
end QuiverMutation.Plane.Free.Arithmetic
