import QuiverMutation.E2E.A_N6Run

/-!
# E2E (A10): the structured cost of `decidePolyN6`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). Every query of a run is on `Small (VX n β)`, hence a hit of the balanced
cheap oracle, and costs `CoAX n β` (`A_N6Oracle.cost_rawOAB_lin/quad`); the `λ₊` oracle `lamOX` too. The runner,
validity check, macro-step and certificate costs are the generic ones (`cost_runWildC2_le`, `cost_validC_le`,
`cost_jumpC_leS`, `cost_certTwoC_le`) at `D = DX`, `X = XX`, `E = EX`, `V = VX`, `Co = CoAX`:

* `cost_runOneN6_le`: one run `≤ cBasX + (cRunX + cXX)` (descent: start and `fuelX = NNX + 2` macro-steps; extras:
  start check, validity checks, certificate);
* `cost_runSeedN6_le`: at a candidate order `≤ cSeedX` (parameters, Berkowitz, adjugate data, maximizing rows `cRowsMax`,
  the point `setupAX`, `4(2n+1)` runs); `cost_decidePWN6_le`: SELECT plus `cSeedX`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

lemma one_le_VX (n β : ℕ) : 1 ≤ VX n β := by
  have := bin_le_VJ n (aW β) (EX n β) (XX n β) (DX n β) 1
  have : 1 ≤ 2 ^ XX n β * 1 := by rw [mul_one]; exact Nat.one_le_two_pow
  unfold VX; omega

lemma small_simple_VX (β : ℕ) (k : Fin n) : Small (VX n β) (simple k) := fun i => by
  have := one_le_VX n β
  simp only [simple, Pi.single_apply]; split_ifs <;> (simp; try omega)

/-- **The descent part of one run**: the start and `NNX + 2` macro-steps with their entry checks, at `CoAX`. -/
def cRunX (n β : ℕ) : ℕ :=
  n * (CoAX n β + n) + (NNX n β + 2) * (n * n + cJumpS n (aW β) (EX n β) (XX n β) (CoAX n β))

/-- **The extras of one run**: the start check, the validity checks, the certificate (`n` queries of `lamOX`). -/
def cXX (n β : ℕ) : ℕ := CoAX n β + ((NNX n β + 2) * cValid n (CoAX n β) + cCertTwo n (CoAX n β))

/-- **One run**: `cBasX + (cRunX + cXX)`, for every point `a₁`. -/
theorem cost_runOneN6_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (a1 : ℚ)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneN6 U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a1
      ch).cost ≤ cBasX n β + (cRunX n β + cXX n β) := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawOAX (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a1 ch
    with hO
  have hlin : ∀ v : Vec n, Small (VX n β) v → (O.lin v).cost ≤ CoAX n β :=
    fun v hv => (cost_rawOAB_lin hU hε' hj (V0 := VX n β) (cq := CoAX n β) _ v hv).le
  have hquad : ∀ x y a b : Vec n, Small (VX n β) x → Small (VX n β) y → Small (VX n β) a →
      Small (VX n β) b → (O.quad x y a b).cost ≤ CoAX n β :=
    fun x y a b hx hy ha hb => (cost_rawOAB_quad hU hε' hj (V0 := VX n β) (cq := CoAX n β) _ x y a b hx hy ha hb).le
  have hstart : (tupC fun a => normPosC O (simple a)).cost ≤ n * (CoAX n β + n) := by
    simp only [tupC]
    calc ∑ a, (normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoAX n β + n) :=
          Finset.sum_le_sum fun a _ => cost_normPosC O hlin (small_simple_VX β a)
      _ = n * (CoAX n β + n) := by simp
  have hA := abs_add_transpose_le hU
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  have hw : Small 1 (fun a => Γ0 a a) := fun a => by
    simp only [hΓ0, tupC]; exact small_normPosC O a
  have hsw : (O.lin fun a => Γ0 a a).cost ≤ CoAX n β := hlin _ (hw.mono (one_le_VX n β))
  have hV1 : DX n β * EX n β + 2 ^ XX n β * 1 ≤ VX n β := by
    have h1 := bin_le_VJ n (aW β) (EX n β) (XX n β) (DX n β) 1
    have h2 : EX n β ≤ E2 n (aW β) (EX n β) (XX n β) :=
      (E_le_E1 _ _ _).trans ((E1_le_Ee _ _ _ _).trans (Ee_le_E2 _ _ _ _))
    have h3 : DX n β * EX n β ≤ DX n β * E2 n (aW β) (EX n β) (XX n β) := Nat.mul_le_mul_left _ h2
    unfold VX; omega
  have hV2 : qV n 0 (EX n β) ≤ VX n β := by
    refine le_trans ?_ (qV_le_VJ n (aW β) (EX n β) (XX n β) (DX n β) 1)
    unfold qV; exact Nat.mul_le_mul_right _ (by simp)
  have hlam : ∀ k, ((lamOX (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      β a1 ch.1).lin (simple k)).cost ≤ CoAX n β := fun k =>
    (cost_rawOAB_lin hU (by norm_num) (Nat.zero_le _) (V0 := VX n β) (cq := CoAX n β) (sg := 1) _ _
      (small_simple_VX β k)).le
  have hrun := cost_runWildC2_le (A := U + Uᵀ) (O := O) (D := DX n β) (w := fun a => Γ0 a a) (X := XX n β)
    (E := EX n β) (cert := certTwoC U (lamOX (LinAlg.berk n (reflProd (U + Uᵀ) simple))
      (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a1 ch.1))
    (fun c hc => cost_validC_le O hw hV1 hV2 hlin hc)
    (fun c hc => cost_jumpC_leS O hlin hquad hA hw le_rfl hc)
    (fun Γ => cost_certTwoC_le U _ hlam Γ) (fuelX n β) (ginit Γ0)
  rw [fuelX_def] at hrun
  have e : (NNX n β + 2) * (n * n + cValid n (CoAX n β) + cJumpS n (aW β) (EX n β) (XX n β) (CoAX n β)) =
      (NNX n β + 2) * (n * n + cJumpS n (aW β) (EX n β) (XX n β) (CoAX n β)) +
        (NNX n β + 2) * cValid n (CoAX n β) := by ring
  rw [e] at hrun
  simp only [runOneN6, Costed.cost_bind, cost_tick, ← hO]
  rw [← hΓ0]
  unfold cRunX cXX
  split_ifs
  · rw [fuelX_def] at *
    omega
  · simp only [cost_pure]; omega

/-- At the candidate order: the parameters, Berkowitz and the adjugate data, the maximizing rows, the point, and
`4(2n+1)` runs. -/
def cSeedX (n β s : ℕ) : ℕ :=
  cPre n + cParam n β + cParX n β s + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + cRowsMax n s + setupAX n β +
      2 * (2 * (2 * n + 1)) * (cBasX n β + (cRunX n β + cXX n β))

/-- **At the candidate order**: `≤ cSeedX`. -/
theorem cost_runSeedN6_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (runSeedN6 B' σ).cost ≤ cSeedX n (betaW B') (Nat.size (maxAbs B')) := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeedN6, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_rowsMaxC_le B' σ
  have h3' : (rootAX (LinAlg.berk n (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)) n
      (betaW B')).cost = setupAX n (betaW B') := rfl
  have h4 : ∀ (a1 : ℚ) (rows : Option (Fin n × Fin n)), (runRowsX (companionAt B' σ)
      (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B') a1 rows).cost ≤
      2 * (2 * (2 * n + 1)) * (cBasX n (betaW B') + (cRunX n (betaW B') + cXX n (betaW B'))) := by
    intro a1 rows
    cases rows with
    | none => simp [runRowsX]
    | some rr =>
      have h := cost_anyL_le (choicesR n rr.1 rr.2) (runOneN6 (companionAt B' σ)
        (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B') a1)
        (cBasX n (betaW B') + (cRunX n (betaW B') + cXX n (betaW B')))
        (fun ch hch => cost_runOneN6_le hU a1 (choicesR_sub hch))
      rw [length_choicesR] at h
      exact h
  have h5 := h4 (rootAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
    (rowsMaxC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val
  unfold cSeedX; omega

/-- **The wild branch, structured**: SELECT plus `cSeedX`. -/
theorem cost_decidePWN6_le (B' : Mat n) :
    (decidePWN6 B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) + cSeedX n (betaW B') (Nat.size (maxAbs B')) := by
  simp only [decidePWN6, cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := cost_anyL_le (candidates B') (runSeedN6 B') (cSeedX n (betaW B') (Nat.size (maxAbs B')))
    (fun σ _ => cost_runSeedN6_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length * cSeedX n (betaW B') (Nat.size (maxAbs B')) := h
    _ ≤ 1 * cSeedX n (betaW B') (Nat.size (maxAbs B')) := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

end QuiverMutation.E2E.A
