import QuiverMutation.Plane.Bit.Prepare
/-! Order-specific spectral tests and on-wall reduction in the bit ledger.
No assumption of transport, no use of sign correctness or halting on YES. -/
namespace QuiverMutation.Plane.Bit
open Matrix Laurent Dyadic Costed
variable {n m : ℕ}

def rootC (s a : ℕ) (d : Data n) : Costed Bool := do
  let k := ratSteps n (derivL d.f) d.S
  let D := exactBlock n s a k
  tick D
  let p ← bisC D (Exact.rootTest d.f n 1) 0 d.S k
  tick D
  let b := p.1 - (p.2 - p.1)
  let f := d.f.map (Int.cast : ℤ → ℚ)
  pure (decide (1 ≤ b) && decide (b ≤ p.2) && decide (LP.eval b f < 0) && decide (0 < LP.eval p.2 f))
@[simp] lemma root_eq (s a : ℕ) (U : Mat n) : rootC s a (data U) = certC U s a := by
  rw [certC,steps_eq];rfl

def cutLevels (d : Data n) (H : Fin n → Poly) (J : ℕ) :=
  n*(J.size + (totalNorm H).size + d.S.size*totalLength H)

def descendC (s : ℕ) (U : Mat n) (d : Data n) (H : Fin n → Poly) (J : ℕ) :=
  reduceC (block n s) U (cached s d H) J (cutLevels d H J)

@[simp] lemma descend_val (s : ℕ) (U : Mat n) (a : Fin n) (J : ℕ) :
    (descendC s U (data U) (heightPoly U a) J).val = reduce U (oracle U a) J (levels U a J) := by
  rw [descendC,reduce_val,raw_cached];rfl

def descendBill (n s : ℕ) :=
  let D := block n s
  let C := D + bill n s
  D + (n*C + (sweepPoly n s * paid D n (work n s) C + D))

lemma descend_cost (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    let U := companionAt B σ;let s := (maxAbs B).size
    (descendC s U (data U) (heightPoly U a) (box n (maxAbs B))).cost ≤ descendBill n s := by
  intro U s
  refine (reduce_cost (block n s) (room B σ) (cache_cheap B σ a) a).trans ?_
  unfold descendBill;dsimp only;gcongr;exact sweepLimit_poly _ _ _

/-- The final dense work charges the formation of the query lists, sign
test on the anchor column, endpoint connectivity, and calculation of the
box and fuel. It uses φ's *actual* coefficient list (not the Laurent one). -/
def withData (s : ℕ) (U : Mat n) (a : Fin n) (J : ℕ) (f : Poly) (d : Data n) : Costed Bool := do
  tick (block n s)
  let root ← rootC (W n s) (SelC.aS n s) d
  let deriv ← testP s d (derivL d.f)
  let signs ← batch fun i => testP s d (d.K i a)
  if matchesP f d.f && root && (deriv != 0) && E2E.A.lamTest U signs then do
    let H ← row s d a
    let out ← descendC s U d H J
    pure (match out with
      | none => false
      | some V => isConnectedB (V+Vᵀ))
  else pure false

def onOrder (B : Mat (m+1)) (σ : Equiv.Perm (Fin (m+1))) (a : Fin (m+1)) (f : Poly) : Costed Bool := do
  let s := (maxAbs B).size
  let U := table (companionAt B σ)
  let d ← build (block (m+1) s) U
  withData s U a (box (m+1) (maxAbs B)) f d

@[simp] theorem onOrder_val (B : Mat (m+1)) (σ : Equiv.Perm (Fin (m+1))) (a : Fin (m+1)) :
    (onOrder B σ a (Laurent.char B)).val = runOrder B σ a := by
  simp only [onOrder,table_eq,val_bind,build_val,withData,root_eq,cert_val,testP_val,batch_val]
  rw [runOrder]
  let U := companionAt B σ
  let g := matchesP (Laurent.char B) (charL U) && rootCert U && (sgnR U (derivL (charL U)) != 0) && E2E.A.lamTest U (anchorSigns U a)
  change (if g then _ else _ : Costed Bool).val = (g && _)
  cases g <;> simp only [Bool.false_eq_true,if_false,val_pure,Bool.false_and,if_true,Bool.true_and,val_bind,row_val,descend_val]
  cases reduce (companionAt B σ) (oracle (companionAt B σ) a) (box (m+1) (maxAbs B)) (levels (companionAt B σ) a (box (m+1) (maxAbs B))) <;> rfl

lemma pre_cost (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) :
    let s := (maxAbs B).size; let U := companionAt B σ
    (withData s U a (box n (maxAbs B)) f (data U)).cost ≤
      block n s + (bill n s + (bill n s + (n*bill n s + (bill n s + descendBill n s)))) := by
  intro s U
  have cr : (rootC (W n s) (SelC.aS n s) (data U)).cost ≤ bill n s := by
    rw [root_eq];exact cert_cost B σ (by unfold W s;omega)
  have cd : (testP s (data U) (derivL (data U).f)).cost ≤ bill n s :=
    testP_cost B σ ((deriv_span B σ).mono (by unfold W;omega))
  have cs : (batch (fun i => testP s (data U) ((data U).K i a))).cost ≤ n * bill n s := by
    apply batch_le;intro i;exact testP_cost B σ ((kernel_span B σ i a).mono (by unfold W;omega))
  simp only [withData,cost_bind,cost_tick]
  refine Nat.add_le_add_left (Nat.add_le_add cr (Nat.add_le_add cd (Nat.add_le_add cs ?_))) _
  split
  · simp only [cost_bind,row_val,cost_pure,add_zero]
    exact Nat.add_le_add (row_cost B σ a) (descend_cost B σ a)
  · exact Nat.zero_le _

def onBill (n s : ℕ) :=
  let b := bill n s
  buildBill (block n s) n s + (block n s + (b + (b + (n*b + (b + descendBill n s)))))

theorem onOrder_cost (B : Mat (m+1)) (σ : Equiv.Perm (Fin (m+1))) (a : Fin (m+1)) :
    (onOrder B σ a (Laurent.char B)).cost ≤ onBill (m+1) (maxAbs B).size := by
  simp only [onOrder,table_eq,cost_bind,build_val]
  exact Nat.add_le_add (build_cost _ B σ) (pre_cost B σ a _)
end QuiverMutation.Plane.Bit
