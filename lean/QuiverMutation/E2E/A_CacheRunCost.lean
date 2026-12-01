import QuiverMutation.E2E.A_CacheRun
import QuiverMutation.E2E.A_RowsCost

/-!
# E2E (A5): the cost of `decidePolyN4`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A5) phase 2. Every query of a cached run is on `Small (VN n β)`, so it is a
cache hit and costs `CoEN n β ≤ 331822656 Z²⁶` (`A_CacheCost.cost_rawOC_lin_hit`, `PH.CoENC`) instead of
`CoN n β ≤ 64011000 Z³³`. The structured costs are those of `A_TwoCost` / `A_RowsCost` with `CoN` replaced by `CoEN`:

* `cost_runOneN4_le`: one run `≤ cRunC n β s + cXC n β s` (descent; extras: start check, validity checks,
  certificate);
* `cost_runSeedN4_le`: at a candidate order `≤ cSeedC n β s` (`A_RowsCost.cSeedR` plus the cache parameters `cParC`
  and the one-time setup `CoSN`, with the cached runs).

Powers of `Z` (`PH n β Z`, `Z ≥ 6`):

* **`PH.constJ35`**: the oracle-free part of one macro-step, `constJ ≤ 1095649 Z³⁵` (`A_Sharp.PH.constJ_le` gives
  `5 Z⁴²`; its `Z⁴²` is the PSD test `2·psdCost n = 2 (n+1)¹² 231¹⁰ ≤ 1095648 Z³⁵`, since `2·231¹⁰ ≤ 1095648·6²³`;
  the rest is `≤ Z¹⁴`);
* **`PH.cJumpCache`**: one macro-step `cJumpS … CoEN ≤ 434688775010 Z³⁵` (`1310 Z⁹ · 331822656 Z²⁶` from
  `A_SharpC.CFPS_sharpC`, `PH.coefJ_leC`; `+ constJ`);
* `PH.cRunCC`: the descent `cRunC ≤ 60942306050619948172 Z⁴⁶` (`NN + 2 ≤ 140197561 Z¹¹`); `PH.cXCB`: the extras
  `cXC ≤ 832·10⁹ Z⁴⁶`; `PH.runCC`: one run `≤ 60943·10¹⁵ Z⁴⁶`;
* `PH.cSeedCC`: at a candidate order `≤ 487545·10¹⁵ Z⁴⁷` (`4(2n+1) ≤ 8Z` runs; the setup `CoSN ≤ 64011000 Z³³`, the
  row search and the parameters are lower order);
* **`cost_decidePWN4_sharp`**: the wild branch `≤ 487546·10¹⁵ Z⁴⁷`, `Z = n + size (maxAbs B') + 3`, `n ≥ 3`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### One macro-step with the cached charge -/

section Step

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- **The oracle-free part of one macro-step under `Z³⁵`**: `constJ ≤ 1095649 Z³⁵` (the PSD test
`2 (n+1)¹² 231¹⁰ ≤ 1095648 Z³⁵`, everything else `≤ Z¹⁴`). -/
lemma PH.constJ35 : constJ n (XW n β) (EW n β) ≤ 1095649 * Z ^ 35 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hdf := h.divFuel_le
  have hs : Nat.size (XW n β) + 1 ≤ 105 * Z ^ 6 := by
    have := size_le_t2 (t2_self (XW n β))
    have := h.xw'
    have : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
    omega
  -- the PSD tests: `2 psdCost n ≤ 1095648 Z³⁵`
  have hpsd : 2 * psdCost n ≤ 1095648 * Z ^ 35 := by
    unfold psdCost
    have a1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left h.n1Z 12
    have a2 : 2 * 231 ^ 10 ≤ 1095648 * 6 ^ 23 := by norm_num
    have a3 : 6 ^ 23 * Z ^ 12 ≤ Z ^ 35 := pw6 hZ6 (i := 12) (k := 35) (by norm_num)
    calc 2 * ((n + 1) ^ 12 * 231 ^ 10) = (n + 1) ^ 12 * (2 * 231 ^ 10) := by ring
      _ ≤ Z ^ 12 * (1095648 * 6 ^ 23) := Nat.mul_le_mul a1 a2
      _ = 1095648 * (6 ^ 23 * Z ^ 12) := by ring
      _ ≤ 1095648 * Z ^ 35 := Nat.mul_le_mul_left _ a3
  -- everything else is `≤ Z¹⁴`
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
  have q10 : Z ^ 14 ≤ Z ^ 35 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have q11 : 1 ≤ Z := hZ1
  omega

/-- **One macro-step with the cached charge**: `cJumpS … CoEN ≤ 434688775010 Z³⁵` (was `8386·10⁷ Z⁴²` with
`CoN`, `A_SharpC.PH.cJumpC`). -/
theorem PH.cJumpCache : cJumpS n (aW β) (EW n β) (XW n β) (CoEN n β) ≤ 434688775010 * Z ^ 35 := by
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  rw [cJumpS_eq]
  have h1 := CFPS_sharpC (Co := CoEN n β) h.Z6 (d := n + 2) (by have := h.n3Z; omega) h.sumC
  have h2 : coefJ n (XW n β) (EW n β) * CoEN n β ≤ 7 * (Z ^ 9 * CoEN n β) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h.coefJ_leC
  have h3 := h.constJ35
  have hE : Z ^ 9 * CoEN n β ≤ 331822656 * Z ^ 35 := by
    calc Z ^ 9 * CoEN n β ≤ Z ^ 9 * (331822656 * Z ^ 26) := Nat.mul_le_mul_left _ h.CoENC
      _ = 331822656 * Z ^ 35 := by ring
  have g : Z ^ 33 ≤ Z ^ 35 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- The bits of the cache parameter: `size (lamV n β (VN n β)) ≤ 123 Z⁷`. -/
lemma PH.sLamC : Nat.size (lamV n β (VN n β)) ≤ 123 * Z ^ 7 := by
  have hsV := h.sVNC
  have hkB' := h.kbB
  have hnZ := h.nZ
  have hZ6 := h.Z6
  unfold lamV
  set b := Nat.size β with hb
  set V := VN n β with hVdef
  set kB := ((2 + (n + 1)) + ((n + (b + 2)) * n + 1 + 1)) * n + 1 with hkB
  have hBB : betaB n β < 2 ^ kB := h.betaB_lt
  have hV : V < 2 ^ Nat.size V := Nat.lt_size_self V
  have h2 : (2 : ℕ) < 2 ^ 2 := by norm_num
  have h3 : (3 : ℕ) < 2 ^ 2 := by norm_num
  have hg : Exact.gW n n V (betaB n β) < 2 ^ ((2 + n) + (n + Nat.size V + kB)) := by
    unfold Exact.gW
    exact t2_mul (t2_mul h2 (t2_self n)) (t2_mul (t2_mul (t2_self n) hV) hBB)
  have hlam : 3 * Exact.gW n n V (betaB n β) ^ 2 < 2 ^ (2 + (((2 + n) + (n + Nat.size V + kB)) * 2 + 1)) :=
    t2_mul h3 (t2_pow 2 hg)
  refine (size_le_t2 hlam).trans ?_
  have e : 2 + (((2 + n) + (n + Nat.size V + kB)) * 2 + 1) = 4 * n + 2 * Nat.size V + 2 * kB + 7 := by ring
  rw [e]
  have f1 : 36 * Z ^ 3 ≤ Z ^ 5 := by simpa using pw6 hZ6 (i := 3) (k := 5) (by norm_num)
  have f2 : 36 * Z ^ 5 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 5) (k := 7) (by norm_num)
  have f3 : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 1) (k := 7) (by norm_num)
  have f4 : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
  omega

/-- The cache parameters: `cParC ≤ 984064 Z¹⁴`. -/
lemma PH.cParCB : cParC n β ≤ 984064 * Z ^ 14 := by
  have h1 := h.sLamC
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  have h2 : Nat.size (lamV n β (VN n β)) + 1 ≤ 124 * Z ^ 7 := by
    have : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ hZ1
    omega
  unfold cParC
  calc 64 * (Nat.size (lamV n β (VN n β)) + 1) ^ 2 ≤ 64 * (124 * Z ^ 7) ^ 2 := by gcongr
    _ = 984064 * Z ^ 14 := by ring

end Step

/-! ### The structured cost -/

/-- **The descent part of one cached run**: the start (`n` queries) and `NN n s + 2` macro-steps with their entry
checks, at the cached charge `CoEN`. -/
def cRunC (n β s : ℕ) : ℕ :=
  n * (CoEN n β + n) + (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoEN n β))

/-- **The extras of one cached run**: the start check, the validity checks, the certificate, at the cached
charge. -/
def cXC (n β s : ℕ) : ℕ := CoEN n β + ((NN n s + 2) * cValid n (CoEN n β) + cCertTwo n (CoEN n β))

/-- **One cached run**: `cRunC n β s + cXC n β s`, for every cached point `a₀`. -/
theorem cost_runOneN4_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (s : ℕ) (a0 : ℚ)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneN4 U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s a0
      ch).cost ≤ cRunC n β s + cXC n β s := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawON (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a0 ch
    with hO
  have hlin : ∀ v : Vec n, Small (VN n β) v → (O.lin v).cost ≤ CoEN n β :=
    fun v hv => (cost_rawOC_lin_hit hU hε' hj a0 v hv).le
  have hquad : ∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a →
      Small (VN n β) b → (O.quad x y a b).cost ≤ CoEN n β :=
    fun x y a b hx hy ha hb => (cost_rawOC_quad_hit hU hε' hj a0 x y a b hx hy ha hb).le
  have hstart : (tupC fun a => normPosC O (simple a)).cost ≤ n * (CoEN n β + n) := by
    simp only [tupC]
    calc ∑ a, (normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoEN n β + n) :=
          Finset.sum_le_sum fun a _ => cost_normPosC O hlin (small_simple_VN β a)
      _ = n * (CoEN n β + n) := by simp
  have hA := abs_add_transpose_le hU
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  have hw : Small 1 (fun a => Γ0 a a) := fun a => by
    simp only [hΓ0, tupC]; exact small_normPosC O a
  have hsw : (O.lin fun a => Γ0 a a).cost ≤ CoEN n β := hlin _ (hw.mono (one_le_VN n β))
  have hV1 : DW n β * EW n β + 2 ^ XW n β * 1 ≤ VN n β := by
    have h1 := bin_le_VJ n (aW β) (EW n β) (XW n β) (DW n β) 1
    have h2 : EW n β ≤ E2 n (aW β) (EW n β) (XW n β) :=
      (E_le_E1 _ _ _).trans ((E1_le_Ee _ _ _ _).trans (Ee_le_E2 _ _ _ _))
    have h3 : DW n β * EW n β ≤ DW n β * E2 n (aW β) (EW n β) (XW n β) := Nat.mul_le_mul_left _ h2
    unfold VN; omega
  have hV2 : qV n 0 (EW n β) ≤ VN n β := by
    refine le_trans ?_ (qV_le_VJ n (aW β) (EW n β) (XW n β) (DW n β) 1)
    unfold qV; exact Nat.mul_le_mul_right _ (by simp)
  have hlam : ∀ k, ((lamOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      β a0 ch.1).lin (simple k)).cost ≤ CoEN n β := fun k => by
    unfold lamOC
    exact (cost_rawOC_lin_hit hU (by norm_num) (Nat.zero_le _) a0 _ (small_simple_VN β k)).le
  have hrun := cost_runWildC2_le (A := U + Uᵀ) (O := O) (D := DW n β) (w := fun a => Γ0 a a) (X := XW n β)
    (E := EW n β) (cert := certTwoC U (lamOC (LinAlg.berk n (reflProd (U + Uᵀ) simple))
      (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a0 ch.1))
    (fun c hc => cost_validC_le O hw hV1 hV2 hlin hc)
    (fun c hc => cost_jumpC_leS O hlin hquad hA hw le_rfl hc)
    (fun Γ => cost_certTwoC_le U _ hlam Γ) (fuelN n s) (ginit Γ0)
  rw [fuelN_def] at hrun
  have e : (NN n s + 2) * (n * n + cValid n (CoEN n β) + cJumpS n (aW β) (EW n β) (XW n β) (CoEN n β)) =
      (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoEN n β)) +
        (NN n s + 2) * cValid n (CoEN n β) := by ring
  rw [e] at hrun
  simp only [runOneN4, Costed.cost_bind, ← hO]
  rw [← hΓ0]
  unfold cRunC cXC
  split_ifs
  · rw [fuelN_def] at *
    omega
  · simp only [cost_pure]; omega

/-- At the candidate order: `A_RowsCost.cSeedR` with the cache parameters, the one-time setup `CoSN` and the cached
runs. -/
def cSeedC (n β s : ℕ) : ℕ :=
  cPre n + cParam n β + cParamN n β s + cParC n β + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + cRows n s + CoSN n β +
      2 * (2 * (2 * n + 1)) * (cRunC n β s + cXC n β s)

/-- **At the candidate order**: `≤ cSeedC`. -/
theorem cost_runSeedN4_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (runSeedN4 B' σ).cost ≤ cSeedC n (betaW B') (Nat.size (maxAbs B')) := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeedN4, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_rowsC_le B' σ
  have h3' := cost_rootN (LinAlg.berk n (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)) n (betaW B')
  have h4 : ∀ (a0 : ℚ) (rows : Option (Fin n × Fin n)), (runRowsC (companionAt B' σ)
      (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B')) a0 rows).cost ≤ 2 * (2 * (2 * n + 1)) *
        (cRunC n (betaW B') (Nat.size (maxAbs B')) + cXC n (betaW B') (Nat.size (maxAbs B'))) := by
    intro a0 rows
    cases rows with
    | none => simp [runRowsC]
    | some rr =>
      have h := cost_anyL_le (choicesR n rr.1 rr.2) (runOneN4 (companionAt B' σ)
        (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
          (Nat.size (maxAbs B')) a0)
        (cRunC n (betaW B') (Nat.size (maxAbs B')) + cXC n (betaW B') (Nat.size (maxAbs B')))
        (fun ch hch => cost_runOneN4_le hU _ a0 (choicesR_sub hch))
      rw [length_choicesR] at h
      exact h
  have h5 := h4 (rootN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
    (rowsC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val
  unfold cSeedC; omega

/-- **The cached wild branch, structured**: SELECT plus `cSeedC`. -/
theorem cost_decidePWN4_le (B' : Mat n) :
    (decidePWN4 B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) + cSeedC n (betaW B') (Nat.size (maxAbs B')) := by
  simp only [decidePWN4, cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := cost_anyL_le (candidates B') (runSeedN4 B') (cSeedC n (betaW B') (Nat.size (maxAbs B')))
    (fun σ _ => cost_runSeedN4_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length * cSeedC n (betaW B') (Nat.size (maxAbs B')) := h
    _ ≤ 1 * cSeedC n (betaW B') (Nat.size (maxAbs B')) := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-! ### Powers of `Z` -/

section Bounds

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- **The descent part of one cached run**: `cRunC ≤ 60942306050619948172 Z⁴⁶`. -/
theorem PH.cRunCC {s : ℕ} (hs : n + s + 3 ≤ Z) : cRunC n β s ≤ 60942306050619948172 * Z ^ 46 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hNN := NN_le_C hs hZ6
  have hJ := h.cJumpCache
  have hJ2 : n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoEN n β) ≤ 434688775011 * Z ^ 35 := by
    have : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have : Z ^ 2 ≤ Z ^ 35 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  have hM : (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoEN n β)) ≤
      60942306050619948171 * Z ^ 46 := by
    calc _ ≤ (140197561 * Z ^ 11) * (434688775011 * Z ^ 35) := Nat.mul_le_mul hNN hJ2
      _ = 60942306050619948171 * Z ^ 46 := by ring
  have hS : n * (CoEN n β + n) ≤ 331822657 * Z ^ 27 := by
    have hCo := h.CoENC
    have : n ≤ Z ^ 26 := hnZ.trans (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 26 by norm_num))
    calc n * (CoEN n β + n) ≤ Z * (331822657 * Z ^ 26) := Nat.mul_le_mul hnZ (by omega)
      _ = 331822657 * Z ^ 27 := by ring
  unfold cRunC
  have g1 : 362797056 * Z ^ 27 ≤ Z ^ 38 := by simpa using pw6 hZ6 (i := 27) (k := 38) (by norm_num)
  have g2 : Z ^ 38 ≤ Z ^ 46 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- The validity check at the cached charge: `cValid n CoEN ≤ 1659113296 Z²⁸`. -/
lemma PH.cValidC : cValid n (CoEN n β) ≤ 1659113296 * Z ^ 28 := by
  have hZ1 : 1 ≤ Z := by have := h.Z6; omega
  have hnZ := h.nZ
  have hCo := h.CoENC
  have h1 : cValid n (CoEN n β) ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoEN n β) := by
    unfold cValid
    have hZZ : n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
    calc n * (2 * n * n + 4 * n + 2 * CoEN n β) + n * (n * (4 * n * n + 6 * n + 3 * CoEN n β)) ≤
        Z * (2 * Z * Z + 4 * Z + 2 * CoEN n β) + Z * (Z * (4 * Z * Z + 6 * Z + 3 * CoEN n β)) := by gcongr
      _ = 2 * Z ^ 3 + 4 * Z ^ 2 + 2 * (Z * CoEN n β) + 4 * Z ^ 4 + 6 * Z ^ 3 + 3 * (Z ^ 2 * CoEN n β) := by ring
      _ ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoEN n β) := by
          have g1 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g2 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g3 : Z * CoEN n β ≤ Z ^ 2 * CoEN n β :=
            Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num))
          omega
  have h2 : Z ^ 2 * CoEN n β ≤ 331822656 * Z ^ 28 := by
    calc Z ^ 2 * CoEN n β ≤ Z ^ 2 * (331822656 * Z ^ 26) := Nat.mul_le_mul_left _ hCo
      _ = 331822656 * Z ^ 28 := by ring
  have g4 : Z ^ 4 ≤ Z ^ 28 := Nat.pow_le_pow_right hZ1 (by norm_num)
  omega

/-- The certificate at the cached charge: `cCertTwo n CoEN ≤ 3288131 Z³⁴`. -/
lemma PH.certTwoC' : cCertTwo n (CoEN n β) ≤ 3288131 * Z ^ 34 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hn1 := h.n1Z
  have hCo := h.CoENC
  have hpsd : psdCost n ≤ 3286944 * Z ^ 34 := by
    unfold psdCost
    have h1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left hn1 12
    have h2 : 6 ^ 22 * Z ^ 12 ≤ Z ^ 34 := pw6 hZ6 (i := 12) (k := 34) (by norm_num)
    calc (n + 1) ^ 12 * 231 ^ 10 ≤ Z ^ 12 * 231 ^ 10 := Nat.mul_le_mul_right _ h1
      _ ≤ Z ^ 12 * (3286944 * 6 ^ 22) := Nat.mul_le_mul_left _ (by norm_num)
      _ = 3286944 * (6 ^ 22 * Z ^ 12) := by ring
      _ ≤ 3286944 * Z ^ 34 := Nat.mul_le_mul_left _ h2
  have hq : n * CoEN n β ≤ 331822656 * Z ^ 27 := by
    calc n * CoEN n β ≤ Z * (331822656 * Z ^ 26) := Nat.mul_le_mul hnZ hCo
      _ = 331822656 * Z ^ 27 := by ring
  have hq' : 331822656 * Z ^ 27 ≤ 1186 * Z ^ 34 := by
    have : 279936 * Z ^ 27 ≤ Z ^ 34 := by simpa using pw6 hZ6 (i := 27) (k := 34) (by norm_num)
    omega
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
  have g1 : 20 * Z ^ 5 ≤ Z ^ 34 := by
    have : 7776 * Z ^ 5 ≤ Z ^ 10 := by simpa using pw6 hZ6 (i := 5) (k := 10) (by norm_num)
    have : Z ^ 10 ≤ Z ^ 34 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  unfold cCertTwo cTwoX
  omega

/-- **The extras of one cached run**: `cXC ≤ 832·10⁹ Z⁴⁶`. -/
theorem PH.cXCB {s : ℕ} (hs : n + s + 3 ≤ Z) : cXC n β s ≤ 832 * 10 ^ 9 * Z ^ 46 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hNN := NN_le_C hs hZ6
  have hV := h.cValidC
  have hC := h.certTwoC'
  have hCo := h.CoENC
  have hM : (NN n s + 2) * cValid n (CoEN n β) ≤ 232603637521871056 * Z ^ 39 := by
    calc _ ≤ (140197561 * Z ^ 11) * (1659113296 * Z ^ 28) := Nat.mul_le_mul hNN hV
      _ = 232603637521871056 * Z ^ 39 := by ring
  have g1 : 279936 * Z ^ 39 ≤ Z ^ 46 := by simpa using pw6 hZ6 (i := 39) (k := 46) (by norm_num)
  have g2 : 2176782336 * Z ^ 34 ≤ Z ^ 46 := by simpa using pw6 hZ6 (i := 34) (k := 46) (by norm_num)
  have g3 : 6 ^ 20 * Z ^ 26 ≤ Z ^ 46 := pw6 hZ6 (i := 26) (k := 46) (by norm_num)
  unfold cXC
  norm_num at g3 ⊢
  omega

/-- **One cached run**: `cRunC + cXC ≤ 60943·10¹⁵ Z⁴⁶`. -/
theorem PH.runCC {s : ℕ} (hs : n + s + 3 ≤ Z) : cRunC n β s + cXC n β s ≤ 60943 * 10 ^ 15 * Z ^ 46 := by
  have h1 := h.cRunCC hs
  have h2 := h.cXCB hs
  norm_num at h2 ⊢
  omega

/-- **At the candidate order**: `cSeedC ≤ 487545·10¹⁵ Z⁴⁷` (`4(2n+1) ≤ 8Z` cached runs). -/
theorem PH.cSeedCC {s : ℕ} (hs : n + s + 3 ≤ Z) : cSeedC n β s ≤ 487545 * 10 ^ 15 * Z ^ 47 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.runCC hs
  have hch : 2 * (2 * (2 * n + 1)) ≤ 8 * Z := by omega
  have hmain : 2 * (2 * (2 * n + 1)) * (cRunC n β s + cXC n β s) ≤ 487544 * 10 ^ 15 * Z ^ 47 := by
    calc _ ≤ (8 * Z) * (60943 * 10 ^ 15 * Z ^ 46) := Nat.mul_le_mul hch hR
      _ = 487544 * 10 ^ 15 * Z ^ 47 := by ring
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
  have hparC := h.cParCB
  have hrows := cRows_le hs
  have hset := h.CoSNC
  unfold cSeedC
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2' : Z ^ 12 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2'' : Z ^ 14 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : Z ^ 21 ≤ Z ^ 33 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g4 : 6 ^ 14 * Z ^ 33 ≤ Z ^ 47 := pw6 hZ6 (i := 33) (k := 47) (by norm_num)
  norm_num at hmain g4 ⊢
  omega

end Bounds

/-- **The cached wild branch is polynomial**: for `n ≥ 3`, `(decidePWN4 B').cost ≤ 487546·10¹⁵ Z⁴⁷`,
`Z = n + size (maxAbs B') + 3` (vs `9406·10¹⁶ Z⁵⁴` for `decidePWN3`). -/
theorem cost_decidePWN4_sharp (B' : Mat n) (hn : 3 ≤ n) :
    (decidePWN4 B').cost ≤ 487546 * 10 ^ 15 * (n + Nat.size (maxAbs B') + 3) ^ 47 := by
  have h1 := cost_decidePWN4_le B'
  have hb := size_betaW_le B'
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  clear_value Z s
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeedCC (s := s) hZdef.ge
  have h3 : SelC.SelP n s ≤ 524288 * Z ^ 21 := by
    refine (SelC.SelP_le n s).trans ?_
    calc 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 524288 * Z ^ 21 := by ring
  have g1 : 1679616 * Z ^ 21 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 21) (k := 29) (by norm_num)
  have g2 : Z ^ 29 ≤ Z ^ 47 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at h2 ⊢
  omega

/-! ### The connected case and the components -/

theorem cost_decideConnN4_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN4 B).cost ≤ PW m (Nat.size (maxAbs B))) (B : Mat n) :
    (decideConnN4 B).cost ≤ PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B)) := by
  unfold decideConnN4
  split_ifs with hn
  · simp
  · rw [cost_bind]
    have h1 := cost_decideUnitC_le B
    have h2 := hPW B (by omega)
    split_ifs <;> simp <;> omega

theorem cost_decideCompN4_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN4 B).cost ≤ PW m (Nat.size (maxAbs B)))
    (hmono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → PW m s ≤ PW m' s') :
    ∀ (n : ℕ) (B : Mat n), (decideCompN4 n B).cost ≤
      n * ((n + 1) ^ 4 + PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompN4, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompN4]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0))
    have hsD := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0)ᶜ)
    have hmC : (Comp.vlist (Comp.closure B 0)).length ≤ n + 1 := by
      rw [Comp.length_vlist]; simpa using Finset.card_le_univ (Comp.closure B 0)
    have hmD := Comp.length_compl_lt B
    have hconn : (decideConnN4 (Comp.subM B (Comp.closure B 0))).cost ≤
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) := by
      have h1 := cost_decideConnN4_le PW hPW (Comp.subM B (Comp.closure B 0))
      have e1 := PU_mono hmC hsC
      have e2 := hmono hmC hsC
      omega
    have hrec : (decideCompN4 _ (Comp.subM B (Comp.closure B 0)ᶜ)).cost ≤ n * ((n + 1 + 1) ^ 4 +
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) := by
      refine (ih _ hmD _).trans ?_
      have : (Comp.vlist (Comp.closure B 0)ᶜ).length ≤ n := by omega
      gcongr
      · exact PU_mono (by omega) hsD
      · exact hmono (by omega) hsD
    have hK : (n + 1) * ((n + 1 + 1) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) =
        (n + 2) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) +
          n * ((n + 1 + 1) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) := by
      ring
    rw [hK]
    omega

end QuiverMutation.E2E.A
