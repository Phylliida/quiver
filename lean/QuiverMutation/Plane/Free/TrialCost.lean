import QuiverMutation.Plane.Free.ReductionCost
/-! ## The meter and the complete cost of a spectral trial

All widths here are proof bounds and weights in `Costed`. In particular
`frameBits` is not the argument of a run-time comparison. `bulk` pays for
non-oracle work: dense tables, contacts, pre/post guards, vector operations,
query formation by sums and convolutions, and terminal reconstruction. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Laurent Dyadic Costed
variable {n : ℕ}

def levelBits (n s : ℕ) := sky n (entryExp n s)
def frameBits (n s : ℕ) :=
  let k := levelBits n s
  n+s+k+spanPoly n k * (n*(k+4))
def polyBits (n s : ℕ) := charW n s + derivW n s +
  extent n (n*n+normExp n s) (probeW (6*frameBits n s+4))
def bulk (n s : ℕ) := 1024*(n+4)^6*(n+s+polyBits n s+SelC.aS n s+10)^4
def meter (n s : ℕ) : Meter := ⟨bulk n s,polyBits n s,SelC.aS n s⟩
def signPay (n s : ℕ) := signBill n (polyBits n s) (SelC.aS n s) (loopW n (derivW n s) (SelC.aS n s))
def prepPay (n s : ℕ) := buildBill (bulk n s) n s + exactBill n (polyBits n s) (SelC.aS n s)
def gatePay (n s : ℕ) := bulk n s + signPay n s + n*signPay n s
def descentPay (n s : ℕ) := Fees.descentBill (bulk n s) n (levelBits n s) (signPay n s)
def trialPay (n s : ℕ) := prepPay n s + (gatePay n s + descentPay n s)

variable (B : Mat n) (o : Equiv.Perm (Fin n))

lemma prep_cost : let s := (maxAbs B).size
    (prepare (meter n s) (companionAt B o)).cost ≤ prepPay n s := by
  intro s
  have a := cert_cost B o (s:=polyBits n s) (by unfold polyBits s;omega)
  simp only [certC,cost_bind,cost_tick,cost_pure,bis_cost,add_zero,steps_eq] at a
  simp only [prepare,build_val,bis_cost,prepPay,meter,data]
  apply Nat.add_le_add (build_cost _ B o)
  rw [Nat.add_assoc]
  exact a

lemma signs_cost (p : Pack (companionAt B o)) : let s := (maxAbs B).size
    ShortSigns (p.signer (meter n s)) (polyBits n s) (signPay n s) := by
  intro s g hg
  unfold Pack.signer
  rw [p.depth,p.eq]
  have h := sign_cost (n:=n) (kRho (companionAt B o)) p.p
    ((char_span B o).mono (v:=polyBits n s) (by unfold polyBits s;omega)) hg (radius B o)
  exact h.trans (Nat.mul_le_mul_left _ (block_mono (Nat.add_le_add_right (Nat.add_le_add_right (rho_steps B o) 2) _)))

lemma gate_cost (p : Pack (companionAt B o)) (a : Fin n) (f : Poly) : let s := (maxAbs B).size
    (gate (meter n s) p a f).cost ≤ gatePay n s := by
  intro s
  have h := signs_cost B o p
  have t : (p.signer (meter n s) (derivL p.d.f)).cost ≤ signPay n s := by
    apply h;rw [p.eq];exact (deriv_span B o).mono (by unfold polyBits;omega)
  have k : (batch fun i => p.signer (meter n s) (p.d.K i a)).cost ≤ n*signPay n s := by
    apply batch_le;intro i;apply h;rw [p.eq];exact (kernel_span B o i a).mono (by unfold polyBits extent;omega)
  unfold gate;dsimp only;split <;> exact Nat.add_le_add (Nat.add_le_add_left t _) k

lemma fees {a : Fin n} (z : Start (companionAt B o) a (meter n (maxAbs B).size)) :
    let s := (maxAbs B).size
    Fees (companionAt B o) z.device (levelBits n s) (frameBits n s) (signPay n s) := by
  intro s
  have data : Small z.d (n*n+normExp n s) := by rw [z.frm];exact small_actual B o a
  have signs : ShortSigns z.s (polyBits n s) (signPay n s) := by
    obtain ⟨p,pz⟩ := z.link;rw [pz];exact signs_cost B o p
  refine ⟨⟨by unfold frameBits;dsimp only;omega,Nat.one_le_pow _ _ (by decide),le_rfl,?_⟩,
    by unfold frameBits;dsimp only;omega,?_,?_⟩
  · intro i j
    have h := (DecideW.abs_companionAt_le B o i j).trans (Int.ofNat_le.mpr (SelC.betaW_le_two_pow B))
    rw [Int.natCast_pow] at h
    exact near.mono (u:=(maxAbs B).size) h (by unfold frameBits s;dsimp only;omega)
  · intro x hx
    exact ask_cost data (fun g hg => signs _ (hg.mono (by unfold polyBits;omega))) hx
  · intro x hx
    exact verify_cost data (fun g hg => signs _ (hg.mono (by unfold polyBits extent probeW;omega))) hx

lemma run_cost {a : Fin n} (z : Start (companionAt B o) a (meter n (maxAbs B).size))
    (ht : IsUnitri (companionAt B o)) : (z.run ht).cost ≤ descentPay n (maxAbs B).size := by
  obtain ⟨φ,δ,h⟩ := limit B o z
  rw [Start.run,cost_bind,cost_pure,add_zero]
  exact (fees B o z).cost h _ ht _ (Nat.le_add_left _ _)

theorem trial_cost (a : Fin n) (f : Poly) : let s := (maxAbs B).size
    (Free.trial (meter n s) B o a f).cost ≤ trialPay n s := by
  intro s
  rw [trial_eq,scan,cost_bind,cost_bind]
  apply Nat.add_le_add (prep_cost B o)
  apply Nat.add_le_add (gate_cost B o _ _ _)
  split
  · exact Nat.zero_le _
  · exact run_cost B o _ _
end QuiverMutation.Plane.Free
