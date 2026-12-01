import QuiverMutation.E2E.A_Decide

/-!
# E2E (A): the cost of `decidePolyN`, structured

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A) status, items 3(b), 3(c), 4.

* **Bit-size step bound.** `cost_jumpC_le` (`A_StepCost.lean`) charges the affine jump with
  `CFP (n+2) (max a 2) …`, which is linear in the entry bound `a` of the form (so exponential in the input size).
  `cost_affJump_leS` charges it with `CFPS (n+2) (size (max a 2)) …` instead (`Affine.cost_affMacroF_le` and
  `Affine.CF_le_CFPS`), and `cost_contC_leS`, `cost_restC_leS`, **`cost_jumpC_leS`** are the corresponding copies of
  the `A_StepCost` lemmas (bound `cJumpS`).
* **The oracle on bigger vectors.** `CoV n β V`: the charge of one exact sign query on vectors with entries `≤ V`
  (`cost_rawO_lin_V`, `cost_rawO_quad_V`; `CoW n β = CoV n β (VW n β)`).
* **The chain.** `cost_runOneN_le` (`≤ cRunN n β s`: start, `(NN n s + 2)` macro-steps with the entry check, the
  certificate stage), `cost_runSeedN_le` (`cSeedN`), `cost_decidePWN'_le` (SELECT + `cSeedN`),
  `cost_decideConnN_le`, `cost_decideCompN_le`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The macro-step in bit sizes -/

/-- **Cost of the affine jump in bit sizes**: `CFPS (n+2) (size (max a 2)) (size (max E 1)) (X+1) Co`. -/
theorem cost_affJump_leS {A : Mat n} (O : RawO n) {Co V a D W E X : ℕ} {w : Vec n} (hw : SmallV W w)
    (hO : ∀ v : Vec n, SmallV (2 * D * V + 2 * V * W) v → (O.lin v).cost ≤ Co)
    (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hV : Vq (n + 2) (max a 2) (max E 1) (X + 1) ≤ V)
    {Γ : Fin n → Vec n} (hΓ : ∀ i, SmallV E (Γ i)) (S P : Finset (Fin n)) (y : Fin n) :
    (affJump A O D w S y X Γ P).cost ≤
      CFPS (n + 2) (Nat.size (max a 2)) (Nat.size (max E 1)) (X + 1) Co := by
  have hO' : ∀ v : Vec (n + 2), SmallV V v → ((extO O D w).lin v).cost ≤ Co := fun v hv => by
    rw [cost_extO_lin]; exact hO _ (smallV_tv hw hv)
  have h := Affine.cost_affMacroF_le (extA A) (extO O D w) (extS S) (cc y) hO' (extA_abs_le A hA) hV
    (smallV_lift hΓ y) (extP P)
  have h2 : (affJump A O D w S y X Γ P).cost ≤ CF (n + 2) (max a 2) (max E 1) (X + 1) Co := by
    simpa [affJump] using h
  exact h2.trans (CF_le_CFPS _ _ _ _ _)

/-- A block continuation, in bit sizes. -/
def cContS (n a E X Co : ℕ) : ℕ :=
  CFPS (n + 2) (Nat.size (max a 2)) (Nat.size (max (E1 n a E) 1)) (X + 1) Co + cFix n Co
/-- A fold step without blocked pair, in bit sizes. -/
def cRestS (n a E X Co : ℕ) : ℕ := cCtl n + (cFire n Co + cContS n a E X Co)
/-- **The cost of one macro-step, in bit sizes.** -/
def cJumpS (n a E X Co : ℕ) : ℕ :=
  cBins n X Co + (4 * n ^ 3 * (n * n + 1) + (cBlk n Co E + cRestS n a E X Co + cWithin n Co E))

section Cost

variable {A : Mat n} (O : RawO n) {Co V a D W E X : ℕ} {w : Vec n}
  (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
  (hquad : ∀ x y a' b : Vec n, Small V x → Small V y → Small V a' → Small V b → (O.quad x y a' b).cost ≤ Co)
  (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hw : Small W w) (hV : VJ n a E X D W ≤ V)

include hlin hA hw hV in
lemma cost_contC_leS {bn : Fin n → ℤ} (hbn : ∀ k, 0 ≤ bn k ∧ bn k ≤ X) {Γ0 : Fin n → Vec n}
    (hΓ0 : ∀ i, Small (E1 n a E) (Γ0 i)) (y : Fin n) (I : Finset (Fin n)) (rst : Bool) (C : Finset (Fin n)) :
    (contC A O D w X bn Γ0 y I rst C).cost ≤ cContS n a E X Co := by
  have hb : (bn y).toNat ≤ X := by have := hbn y; omega
  have hw' : SmallV (2 ^ X * W) ((2 : ℤ) ^ (bn y).toNat • w) := hw.smul (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb)
  have hO : ∀ v : Vec n, SmallV (2 * D * V1 n a E X + 2 * V1 n a E X * (2 ^ X * W)) v → (O.lin v).cost ≤ Co :=
    fun v hv => hlin v (fun i => (hv i).trans (by unfold VJ at hV; exact_mod_cast (by omega)))
  have hΓ0' : ∀ i, SmallV (E1 n a E) (Γ0 i) := fun i => hΓ0 i
  have hc := cost_affJump_leS O hw' hO hA le_rfl hΓ0' (lowB bn y) (C.filter (· ∈ lowB bn y)) y
  have hs := small_affJump O hw' hO hA le_rfl hΓ0' (lowB bn y) (C.filter (· ∈ lowB bn y)) y
  have hf := cost_fixC_le O hlin hA hw hV hbn (fun i => hs i) y I rst C (C.filter (· ∈ lowB bn y))
  unfold contC cContS
  simp only [Costed.cost_bind]
  omega

include hlin hA hw hV in
lemma cost_restC_leS {bn : Fin n → ℤ} (hbn : ∀ k, 0 ≤ bn k ∧ bn k ≤ X) {c : GCfg n}
    (hΓ : ∀ i, Small E (c.st i)) (y : Fin n) : (restC A O D w X bn c y).cost ≤ cRestS n a E X Co := by
  have hF : ∀ (c' : GCfg n) (σ : Fin n) (k : Ctl n), c'.st = c.st →
      (fireOutC A O D w bn c' y σ k).cost ≤ cFire n Co := fun c' σ k hst =>
    cost_fireOutC_le O hlin hA hw hV hbn (fun i => hst ▸ hΓ i) y σ k
  have hC : ∀ (Γ0 : Fin n → Vec n) (I : Finset (Fin n)) (rst : Bool) (C : Finset (Fin n)),
      (∀ i, Small (E1 n a E) (Γ0 i)) → (contC A O D w X bn Γ0 y I rst C).cost ≤ cContS n a E X Co :=
    fun Γ0 I rst C h => cost_contC_leS O hlin hA hw hV hbn h y I rst C
  have hΓ1 : ∀ i, Small (E1 n a E) (c.st i) := fun i => (hΓ i).mono (E_le_E1 n a E)
  unfold restC cRestS
  simp only [Costed.cost_bind, cost_tick]
  split
  · rename_i σ _
    simp only [Costed.cost_bind, Costed.cost_pure]
    have := hF c σ (batCtl (ctlOf A bn c y) σ) rfl; omega
  · split
    · rename_i C _
      simp only [Costed.cost_bind, Costed.cost_pure]
      have := hC c.st c.I c.rst C hΓ1; omega
    · split
      · rename_i σ _
        split_ifs
        · simp only [Costed.cost_bind, Costed.cost_pure]
          have := hF c σ ⟨(ctlOf A bn c y).I, ∅, (ctlOf A bn c y).rst, none⟩ rfl; omega
        · simp only [Costed.cost_bind, Costed.cost_pure]
          set c1 := fireOutC A O D w bn c y σ
            ⟨(ctlOf A bn c y).I, ∅, (ctlOf A bn c y).rst, startAff A bn c.st y (ctlOf A bn c y) σ⟩ with hc1
          have h1 : c1.cost ≤ cFire n Co := hF c σ ⟨(ctlOf A bn c y).I, ∅, (ctlOf A bn c y).rst,
            startAff A bn c.st y (ctlOf A bn c y) σ⟩ rfl
          have hst : c1.val.st = gfireV A c.st y σ := by
            rw [hc1]; simp only [fireOutC, Costed.val_bind, Costed.val_pure]; split_ifs <;> rfl
          have h2 : (afterStartC A O D w X bn y c1.val).cost ≤ cContS n a E X Co := by
            unfold afterStartC
            split
            · rename_i C _
              exact hC _ _ _ C (fun i => by rw [hst]; exact small_fireV hA hΓ y σ i)
            · simp
          omega
      · split
        · rename_i σ _
          simp only [Costed.cost_bind, Costed.cost_pure]
          have := hF ⟨c.st, some y, (rndCtl A bn c.st y (ctlOf A bn c y)).I,
            (rndCtl A bn c.st y (ctlOf A bn c y)).B, (rndCtl A bn c.st y (ctlOf A bn c y)).rst, none⟩ σ
            (batCtl (rndCtl A bn c.st y (ctlOf A bn c y)) σ) rfl
          omega
        · simp

include hlin hquad hA hw hV in
/-- **The cost of one macro-step in bit sizes**, on every input whose state has entries `≤ E`. -/
theorem cost_jumpC_leS {c : GCfg n} (hΓ : ∀ i, Small E (c.st i)) :
    (jumpC A O D w X E c).cost ≤ cJumpS n a E X Co := by
  have hbins : (binsC O D w X c.st).cost ≤ cBins n X Co := by
    unfold binsC cBins
    refine cost_tabC_le _ fun k => cost_binC_le O fun b hb => hlin _ ?_
    have h1 : Small (D * E) ((D : ℤ) • c.st k) := (hΓ k).smul (by simp)
    have h2 : Small (2 ^ X * W) ((2 : ℤ) ^ b • w) := hw.smul (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb)
    refine (h1.sub h2).mono (le_trans ?_ hV)
    have := Nat.mul_le_mul_left D (E_le_E2 n a E X)
    have := bin_le_VJ n a E X D W
    omega
  have hbn : ∀ k, 0 ≤ (binsC O D w X c.st).val k ∧ (binsC O D w X c.st).val k ≤ X := fun k => by
    simp only [binsC, val_tabC, binC]
    exact floorSearchC_mem _ _ _ _ (by positivity)
  unfold jumpC cJumpS
  simp only [Costed.cost_bind, cost_foldRootC]
  have hR := cost_restC_leS O hlin hA hw hV hbn hΓ
  have hB := cost_blockedMoveC_le O hlin hquad hA hV (binsC O D w X c.st).val hΓ
  have hW := cost_withinC_le O hlin hquad hA hV (binsC O D w X c.st).val hΓ
  split
  · rename_i y _
    simp only [Costed.cost_bind]
    have hsc := cost_anyC_le (List.finRange n) (blockedC A O (binsC O D w X c.st).val c.st y)
      (c := Co + 2 * n) fun σ => by
        refine cost_blockedC_le A O _ c.st y σ (hlin _ ?_)
        have h1 : Small ((n * n * a * E * E) * E) (gpr A c.st y σ • c.st σ) :=
          (hΓ σ).smul (bil_abs_le hA (hΓ y) (hΓ σ))
        refine (h1.sub (hΓ y)).mono (le_trans ?_ hV)
        exact blk_le_VJ n a E X D W
    rw [List.length_finRange] at hsc
    have hR' := hR y
    unfold cBlk
    split_ifs
    · have := hB y; omega
    · omega
  · unfold cBlk; omega

end Cost

/-! ### The oracle on vectors with entries `≤ V` -/

/-- **The charge of one exact sign query on vectors with entries `≤ V`.** -/
def CoV (n β V : ℕ) : ℕ :=
  Exact.signCostB n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n)
    (3 * Exact.gW n n V (betaB n β) ^ 2)

section Oracle

variable {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) {rp rm : Fin n} {sg ε : ℤ} {j : ℕ}
  (hε : |ε| ≤ 1) (hj : j ≤ 2 * n) {V : ℕ}

include hU hε hj in
lemma cost_rawO_lin_V (v : Vec n) (hv : Small V v) :
    ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      rp rm sg ε j).lin v).cost ≤ CoV n β V := by
  have key : Exact.signCost n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1)
      (Exact.Gv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j v) ≤ CoV n β V := by
    refine Exact.signCost_le _ _ _ _ (Sb_one n β) (by positivity) ?_ ?_
    · refine (Exact.Gv_length _ _ _ _ _ _ _).trans ?_
      rw [length_adjC]
      have := Nsh_le (len := n) (q := qW n) hj
      unfold ellW; omega
    · have h := Exact.Gv_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hv
        (fun k r a => abs_adjC_le hU k r a) hε
      rw [length_adjC] at h
      refine h.trans ?_
      rcases Nat.eq_zero_or_pos (Exact.gW n n V (betaB n β)) with h0 | h0
      · simp [h0]
      · have : (1 : ℤ) ≤ Exact.gW n n V (betaB n β) := by exact_mod_cast h0
        push_cast; nlinarith
  unfold rawO
  split_ifs
  · exact key
  · exact key

include hU hε hj in
lemma cost_rawO_quad_V (x y a b : Vec n) (hx : Small V x) (hy : Small V y) (ha : Small V a) (hb : Small V b) :
    ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      rp rm sg ε j).quad x y a b).cost ≤ CoV n β V := by
  have key : Exact.signCost n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1)
      (Exact.Gquad (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j x y a b) ≤ CoV n β V := by
    refine Exact.signCost_le _ _ _ _ (Sb_one n β) (by positivity) ?_ ?_
    · refine (Exact.Gquad_length _ _ _ _ _ _ _ _ _ _).trans ?_
      rw [length_adjC]
      have := Nsh_le (len := n) (q := qW n) hj
      unfold ellW; omega
    · have h := Exact.Gquad_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hx hy ha hb
        (fun k r a => abs_adjC_le hU k r a) hε
      rw [length_adjC] at h
      push_cast; exact h
  unfold rawO
  split_ifs
  · exact key
  · exact key

end Oracle

/-! ### The chain -/

/-- The query bound of the runner: `VJ` at `a = aW β`, `E = EW`, `X = XW`, `D = DW`, `W = 1`. -/
def VN (n β : ℕ) : ℕ := VJ n (aW β) (EW n β) (XW n β) (DW n β) 1

/-- The charge of one oracle query of the runner. -/
def CoN (n β : ℕ) : ℕ := CoV n β (VN n β)

/-- **One run**: the start (`n` queries), `NN n s + 2` macro-steps with their entry checks, the certificate
stage. -/
def cRunN (n β s : ℕ) : ℕ :=
  n * (CoN n β + n) + ((NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) +
    cCert' n (capW n β) (fuelW n β))

lemma one_le_VN (n β : ℕ) : 1 ≤ VN n β := by
  have := bin_le_VJ n (aW β) (EW n β) (XW n β) (DW n β) 1
  have : 1 ≤ 2 ^ XW n β * 1 := by rw [mul_one]; exact Nat.one_le_two_pow
  unfold VN; omega

lemma small_normPosC (O : RawO n) (a : Fin n) : |(normPosC O (simple a)).val a| ≤ ((1 : ℕ) : ℤ) := by
  simp only [normPosC, Costed.val_bind, Costed.val_pure]
  split_ifs <;> simp [simple]

theorem cost_runOneN_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (s : ℕ)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneN U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s
      ch).cost ≤ cRunN n β s := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Small (VN n β) v → (O.lin v).cost ≤ CoN n β :=
    fun v hv => cost_rawO_lin_V hU hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a →
      Small (VN n β) b → (O.quad x y a b).cost ≤ CoN n β :=
    fun x y a b hx hy ha hb => cost_rawO_quad_V hU hε' hj x y a b hx hy ha hb
  have hstart : (tupC fun a => normPosC O (simple a)).cost ≤ n * (CoN n β + n) := by
    simp only [tupC]
    calc ∑ a, (normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoN n β + n) :=
          Finset.sum_le_sum fun a _ => cost_normPosC O hlin (fun i => by
            have := one_le_VN n β
            simp only [simple, Pi.single_apply]; split_ifs <;> (simp; try omega))
      _ = n * (CoN n β + n) := by simp
  have hA := abs_add_transpose_le hU
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  have hw : Small 1 (fun a => Γ0 a a) := fun a => by
    simp only [hΓ0, tupC]; exact small_normPosC O a
  have hrun := cost_runWildC_le (A := U + Uᵀ) (O := O) (D := DW n β) (w := fun a => Γ0 a a) (X := XW n β)
    (E := EW n β) (cert := certStageC' U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β))
    (fun c hc => cost_jumpC_leS O hlin hquad hA hw le_rfl hc)
    (fun Γ => cost_certStageC'_le U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) Γ) (fuelN n s) (ginit Γ0)
  have hrun' : (runWildC (U + Uᵀ) O (DW n β) (fun a => Γ0 a a) (XW n β) (EW n β)
      (certStageC' U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β)) (fuelN n s) (ginit Γ0)).cost ≤
      (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) +
        cCert' n (capW n β) (fuelW n β) := by
    rw [← fuelN_def]; exact hrun
  simp only [runOneN, Costed.cost_bind, ← hO]
  rw [← hΓ0]
  unfold cRunN
  omega

/-- At the candidate order. -/
def cSeedN (n β s : ℕ) : ℕ :=
  cPre n + cParam n β + cParamN n β s + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + n * (n * (2 * (2 * (2 * n + 1)))) * cRunN n β s

theorem cost_runSeedN_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (runSeedN B' σ).cost ≤ cSeedN n (betaW B') (Nat.size (maxAbs B')) := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeedN, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_anyL_le (choices n) (runOneN (companionAt B' σ)
    (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
    (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B')))
    (cRunN n (betaW B') (Nat.size (maxAbs B'))) (fun ch hch => cost_runOneN_le hU _ hch)
  rw [length_choices] at h3
  unfold cSeedN; omega

/-- **The cost of the wild branch, structured**: SELECT plus `cSeedN`. -/
theorem cost_decidePWN'_le (B' : Mat n) :
    (decidePWN' B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) +
      cSeedN n (betaW B') (Nat.size (maxAbs B')) := by
  simp only [decidePWN', cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := cost_anyL_le (candidates B') (runSeedN B') (cSeedN n (betaW B') (Nat.size (maxAbs B')))
    (fun σ _ => cost_runSeedN_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length * cSeedN n (betaW B') (Nat.size (maxAbs B')) := h
    _ ≤ 1 * cSeedN n (betaW B') (Nat.size (maxAbs B')) := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-- **The connected case**, given a bound `PW` of the wild branch on inputs with at least three vertices. -/
theorem cost_decideConnN_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN' B).cost ≤ PW m (Nat.size (maxAbs B))) (B : Mat n) :
    (decideConnN B).cost ≤ PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B)) := by
  unfold decideConnN
  split_ifs with hn
  · simp
  · rw [cost_bind]
    have h1 := cost_decideUnitC_le B
    have h2 := hPW B (by omega)
    split_ifs <;> simp <;> omega

/-- **The cost of the decision procedure**, given a monotone bound `PW` of the wild branch on inputs with at
least three vertices. -/
theorem cost_decideCompN_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN' B).cost ≤ PW m (Nat.size (maxAbs B)))
    (hmono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → PW m s ≤ PW m' s') :
    ∀ (n : ℕ) (B : Mat n), (decideCompN n B).cost ≤
      n * ((n + 1) ^ 4 + PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompN, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompN]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0))
    have hsD := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0)ᶜ)
    have hmC : (Comp.vlist (Comp.closure B 0)).length ≤ n + 1 := by
      rw [Comp.length_vlist]; simpa using Finset.card_le_univ (Comp.closure B 0)
    have hmD := Comp.length_compl_lt B
    have hconn : (decideConnN (Comp.subM B (Comp.closure B 0))).cost ≤
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) := by
      have h1 := cost_decideConnN_le PW hPW (Comp.subM B (Comp.closure B 0))
      have e1 := PU_mono hmC hsC
      have e2 := hmono hmC hsC
      omega
    have hrec : (decideCompN _ (Comp.subM B (Comp.closure B 0)ᶜ)).cost ≤ n * ((n + 1 + 1) ^ 4 +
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
