import QuiverMutation.E2E.A_N6Param
import QuiverMutation.E2E.A_ClosedRun
import QuiverMutation.E2E.A_Comp

/-!
# E2E (A10): `decidePolyN6`, the procedure and its correctness

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). `decidePolyN6` is `decidePolyN5` with three changes:

1. **balanced grid**: every run queries `σ · ψ_B` (`Exact.psiB`) through the balanced cheap oracle `rawOAX`
   (`A_N6Oracle`, `A_N6Param`), and the `λ₊` row of the certificate through `lamOX` (the same oracle at `ε = 0, j = 0`);
2. **maximizing rows**: the rows come from `rowsMaxC` (`A_N6Rows.lean`);
3. **budget of Theorem X′**: the runner uses `DX n β = n·2^{XN n β}`, `XX`, `EX` (`A_N6Frame`), the fuel
   `fuelX = NNX + 2`, and every derived size (`VX`, `lamX`, `apxPX`, `CoAX`) comes from them.

* **Soundness** (`runOneN6_sound`, `decidePWN6_sound`, all inputs, no Theorem X′): `cert_seed` gives a seed; at it
  `lamOX` and `lamO` agree (`lamOX_exact`, `lamO_exact`), so `certTwo_sound` applies, with `traceV_RR` for the exact
  balanced oracle of `oracle_data_apxB`.
* **Completeness** (`wild_every_run_X`, `runOneN6_complete`, `decidePWN6_complete`): `select_stage`, the maximizing
  rows (`rows_max`), **Theorem X′** (`wild_frame_X`, taken as the hypothesis `WildFrameXStmt` until it is proved),
  `wildRunFactsX_chamber`, `runsDivX_of_frame`, `oracle_data_apxB`, and `certTwo_complete` with `lamOX_exact`.
* `decideCompN6 = compRec decideConnN6` (`A_Comp.lean`); **`decideCompN6_iff`** (given `WildFrameXStmt`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The procedure -/

/-- **One run of `decidePolyN6`**: the basis values (`cBasX`), the balanced cheap oracle `rawOAX … a₁ ch`, the
normalized start, the check `ψ(w) > 0`, the checked runner at the budget of Theorem X′, and the two-test certificate
with the `λ₊` oracle `lamOX … a₁ ch.1`. -/
def runOneN6 (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ) (a1 : ℚ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  tick (cBasX n β)
  let O := rawOAX fch Bs β a1 ch
  let Γ0 ← tupC fun a => normPosC O (simple a)
  let sw ← O.lin (fun a => Γ0 a a)
  if sw = SignType.pos then
    runWildC2 (U + Uᵀ) O (DX n β) (fun a => Γ0 a a) (XX n β) (EX n β) (certTwoC U (lamOX fch Bs β a1 ch.1))
      (fuelX n β) (ginit Γ0)
  else pure false

/-- The runs at the computed rows (`false` if there are no rows). -/
def runRowsX (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ) (a1 : ℚ) :
    Option (Fin n × Fin n) → Costed Bool
  | none => pure false
  | some rr => anyL (choicesR n rr.1 rr.2) (runOneN6 U fch Bs β a1)

/-- **At the candidate order `σ`**: the parameters, Berkowitz and the adjugate coefficients, the maximizing rows, the
point `a₁`, and the `4(2n+1)` runs. -/
def runSeedN6 (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPre n + cParam n (betaW B') + cParX n (betaW B') (Nat.size (maxAbs B')))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  let rows ← rowsMaxC B' σ fch Bs
  let a1 ← rootAX fch n (betaW B')
  runRowsX U fch Bs (betaW B') a1 rows

/-- **The wild branch of `decidePolyN6`** (SELECT charged). -/
def decidePWN6 (B' : Mat n) : Costed Bool :=
  SelC.candidatesC B' >>= fun cs => anyL cs (runSeedN6 B')

/-- The connected case. -/
def decideConnN6 (B : Mat n) : Costed Bool :=
  if n ≤ 2 then pure true else
    decideUnitC B >>= fun a => if a then pure true else decidePWN6 B

/-- The components. -/
def decideCompN6 : (n : ℕ) → Mat n → Costed Bool := compRec (fun _ B => decideConnN6 B)

/-! ### Soundness -/

/-- **Soundness of one run**, for every input and every grid point (Theorem X′ is not needed). -/
theorem runOneN6_sound {B' : Mat n} (hB' : IsSkew B') {σ : Equiv.Perm (Fin n)}
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n)
    (h : (runOneN6 (companionAt B' σ) (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (rootAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      ch).val = true) :
    MutationAcyclic B' := by
  set U := companionAt B' σ with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  have hβ := abs_companionAt_le B' σ
  set F := LinAlg.berk n (reflProd (U + Uᵀ) simple) with hF
  set Bs := (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val with hBs
  set a1 := (rootAX F n (betaW B')).val with ha1
  set O := rawOAX F Bs (betaW B') a1 ch with hOdef
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  simp only [runOneN6, val_bind] at h
  rw [← hOdef, ← hΓ0] at h
  split_ifs at h with hsw
  obtain ⟨Γ, hT, hc⟩ := runWildC2_sound _ _ h
  obtain ⟨Q0, L0, ⟨sd0⟩, hQ0s, hQ0up, hgram0⟩ := cert_seed hU hc
  have hcox0 := cox_of_gram hQ0s hQ0up hU hgram0
  have hc' : (certTwoC U (lamO F Bs (betaW B') ch.1) Γ).val = true := by
    rw [← certTwoC_congr U (fun k => (lamOX_exact sd0 hgram0 hU hcox0 hβ ch.1 k).trans
      (lamO_exact sd0 hgram0 hU hcox0 hβ ch.1 k).symm) Γ]
    exact hc
  refine certTwo_sound hB' hβ hc' fun Q L hsd hQs hQup hQconn hQwild hgram k => ?_
  obtain ⟨sd⟩ := hsd
  have hcox := cox_of_gram hQs hQup hU hgram
  obtain ⟨t, -, -, hOd⟩ := oracle_data_apxB sd hgram hU hcox hβ (ℓ0 := ellB n) (lam0 := lamX n (betaW B'))
    (V0 := VX n (betaW B')) (cq := CoAX n (betaW B')) (apxPX_spec n (betaW B'))
  obtain ⟨hsg, -, -⟩ := mem_choices_inv hch
  obtain ⟨O', hO'⟩ := hOd ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 hsg
  have hO'' : O'.toRawO = O := by rw [hO']; rfl
  have hn : 0 < n := pos_of_spectralData sd
  have hw := pos_of_sign O' hO'' hsw
  have hD : 0 < DX n (betaW B') := Nat.mul_pos hn (by positivity)
  exact traceV_RR O' hO'' (jhyp_of_pos U hD hw) hT _ (start_RR hU O k)

lemma runRowsX_sound {U : Mat n} {fch : List ℤ} {Bs : List (Mat n)} {β : ℕ} {a1 : ℚ}
    {rows : Option (Fin n × Fin n)} (h : (runRowsX U fch Bs β a1 rows).val = true) :
    ∃ ch ∈ choices n, (runOneN6 U fch Bs β a1 ch).val = true := by
  cases rows with
  | none => simp [runRowsX] at h
  | some rr =>
    obtain ⟨ch, hch, hrun⟩ := (val_anyL _ _).1 h
    exact ⟨ch, choicesR_sub hch, hrun⟩

/-- **Soundness of the wild branch** (every input). -/
theorem decidePWN6_sound {B' : Mat n} (hB' : IsSkew B') (h : (decidePWN6 B').val = true) : MutationAcyclic B' := by
  simp only [decidePWN6, val_bind, SelC.val_candidatesC] at h
  obtain ⟨σ, -, hσ⟩ := (val_anyL _ _).1 h
  simp only [runSeedN6, val_bind, LinAlg.val_berkC] at hσ
  obtain ⟨ch, hch, hrun⟩ := runRowsX_sound hσ
  exact runOneN6_sound hB' hch hrun

/-! ### Completeness -/

/-- **The beacon of `decidePolyN6`** at the grid point `ch`: `σ · ψ_B` at `t = tU U`. -/
noncomputable def beaconX (U : Mat n) (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Fin n → ℝ :=
  (ch.2.2.1 : ℝ) • Exact.psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ch.1 ch.2.1 ch.2.2.2.1 (2 * n + 1)
    ch.2.2.2.2 (tU U)

/-- **Every run is fine** at the budget of Theorem X′: at most `N` counted steps, and once halted the two-test
certificate (with `lamOX`, row `r₊ = ch.1`) accepts. -/
def EveryRunOKX (U : Mat n) (β N : ℕ) (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Prop :=
  ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU (beaconX U ch)) →
    GRun (U + Uᵀ) (beaconX U ch) (hminX β (beaconX U ch)) g T →
    gcount (U + Uᵀ) (beaconX U ch) (hminX β (beaconX U ch)) g T ≤ N ∧
      (GHalted (U + Uᵀ) (beaconX U ch) (hminX β (beaconX U ch)) (g T) →
        (certTwoC U (lamOX (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
          β (rootAS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) (ellB n) (lamX n β)) ch.1)
          (g T).st).val = true)

/-- **The statement of Theorem X′** (`wild_frame_X`, `docs/lean-ug/E2E-LINN-BLUEPRINT.md` (A9)), as a proposition. -/
def WildFrameXStmt : Prop :=
  ∀ {n : ℕ} {B : Mat n}, IsSkew B → UpperLabelled B → IsConnected B → IsWild B → ∀ (sd : SpectralData B)
    (_i0 : Fin n) {L U : Mat n}, Lᵀ * companion B * L = U → IsUnitri U →
    coxeter B * L = L * reflProd (U + Uᵀ) simple → (∀ a, IsRealRoot (cartan B) (L *ᵥ simple a)) →
    (∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k))) →
    ∀ {t : ℝ}, 0 < t → t ^ (2 * n + 1) = sd.ρ → ∀ {β : ℕ}, (∀ i k, |U i k| ≤ β) → ∀ {rp rm : Fin n},
    (∀ r a, |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a|) →
    (∀ r a, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a|) →
    (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0) →
    (∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) →
    ∃ (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∃ (w0 : Mat n) (φt : Fin n → ℝ), Lin28.Setting B φt w0 (hminX β (psiX U rp rm σ ε j t)) ∧
        (∀ v, ev (psiX U rp rm σ ε j t) v = ev φt (L *ᵥ v)) ∧
        DInv B φt (tr L (startU (psiX U rp rm σ ε j t))) ∧
        ∀ (Γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ i = w0 *ᵥ simple (π i)) →
          ∃ π' : Equiv.Perm (Fin n),
            IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) ∧
            (∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0) ∧
            ∀ v, IsRealRoot (U + Uᵀ) v →
              IsRealRoot (cartan (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π'))))
                ((colMat (Γ ∘ π'))⁻¹ *ᵥ v)

/-- The positive `(2n+1)`-th root of `ρ` is `tU U`. -/
lemma tU_eq_of_root {B0 L U : Mat n} (sd : SpectralData B0) (hgram : Lᵀ * companion B0 * L = U) (hU : IsUnitri U)
    (hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple) {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) :
    tU U = t := by
  rw [tU, rhoU_eq sd hgram hU hcox, ← htq, one_div, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have : ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    have : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, Real.rpow_one]

/-- **Every run of `decidePolyN6` is fine at some grid point of some candidate order** (given Theorem X′): the rows
of `rowsMaxC`, the every-run property, the run facts, and an exact oracle whose raw part is the run's oracle. -/
theorem wild_every_run_X (hX : WildFrameXStmt) {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B')
    {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (hnpsd : ¬ IsPSD (cartan B0)) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidates B', ∃ rp rm : Fin n,
      (rowsMaxC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val = some (rp, rm) ∧
      ∃ ch ∈ choicesR n rp rm,
        EveryRunOKX (companionAt B' σ) (betaW B') (NNX n (betaW B')) ch ∧
        RunsDivX (companionAt B' σ) (betaW B') (beaconX (companionAt B' σ) ch) ∧
        ∃ O : Oracle (beaconX (companionAt B' σ) ch),
          O.toRawO = rawOAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
            (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
            (rootAS (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n
              (Sb n (betaW B')) (ellB n) (lamX n (betaW B'))) ch := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  obtain ⟨σ, hσmem, L, ⟨hgram, hU, hcox, hroots, hgen⟩, -, -, hpass⟩ :=
    select_stage hB' hconn' hskew hup hconn hwild sd hks
  set U := companionAt B' σ with hUdef
  set β := betaW B' with hβdef
  have hβ : ∀ i k, |U i k| ≤ (β : ℤ) := abs_companionAt_le B' σ
  have hn : 0 < n := pos_of_spectralData sd
  set Φ := reflProd (U + Uᵀ) simple with hΦ
  -- the maximizing rows
  obtain ⟨rp, rm, hrows, hpmax, hmmax, hp0, hm0⟩ := rows_max hskew hup hconn hwild sd hgram hU hcox hroots hn
  -- the root and the oracles of the balanced grid
  obtain ⟨t, ht, htq, hOd⟩ := oracle_data_apxB sd hgram hU hcox hβ (ℓ0 := ellB n) (lam0 := lamX n β)
    (V0 := VX n β) (cq := CoAX n β) (apxPX_spec n β)
  have htU : tU U = t := tU_eq_of_root sd hgram hU hcox ht htq
  -- Theorem X′
  obtain ⟨sg, ε, j, hsg, hε, hj, w0, φt, hs, hfn, hd0, hcert⟩ :=
    hX hskew hup hconn hwild sd ⟨0, hn⟩ hgram hU hcox hroots hgen ht htq hβ hpmax hmmax hp0 hm0
  obtain ⟨hgramC, hdetL⟩ := frame_change hskew hup hgram hU
  have hW := wildRunFactsX_chamber hn hs hgramC hfn hdetL hd0
  have hvalid := runsDivX_of_frame hs hgramC hfn hdetL hd0
  have hψ : beaconX U (rp, rm, sg, ε, j) = psiX U rp rm sg ε j t := by
    simp only [beaconX, htU, psiX]
  obtain ⟨O', hO'⟩ := hOd rp rm sg ε j hsg
  -- the `λ₊` row `r₊`
  set lp : Fin n → ℝ := fun k => adjugate (scalar (Fin n) sd.ρ - toReal Φ) rp k with hlpdef
  have hlp : ∀ k, ((lamOX (LinAlg.berk n Φ) (LinAlg.adjC n Φ).val β
      (rootAS (LinAlg.berk n Φ) n (Sb n β) (ellB n) (lamX n β)) rp).lin (simple k)).val = SignType.sign (lp k) :=
    fun k => lamOX_exact sd hgram hU hcox hβ rp k
  have hne : ∀ k, lp k ≠ 0 := by
    obtain ⟨⟨ap, hap⟩, -⟩ := Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox rp
    obtain ⟨a1, ha1⟩ := hp0
    have hap0 : ap ≠ 0 := fun h0 => ha1 (by rw [hap, h0, zero_mul])
    intro k
    show adjugate (scalar (Fin n) sd.ρ - toReal Φ) rp k ≠ 0
    rw [hap]
    exact mul_ne_zero hap0 (Caps.ell_ne hskew hup hconn hwild sd hroots k).1
  obtain ⟨gs, hgs, hst⟩ := hpass rp hp0
  refine ⟨σ, hσmem, rp, rm, hrows, (rp, rm, sg, ε, j), mem_choicesR hsg hε hj, ?_, ?_, ?_⟩
  · intro T g hg0 hrun
    rw [hψ] at hg0 hrun ⊢
    obtain ⟨hcnt, hhalt⟩ := hW T g hg0 hrun
    refine ⟨le_NNX hcnt, fun hh => ?_⟩
    obtain ⟨π0, hπ0⟩ := hhalt hh
    obtain ⟨π', hG1, hG2, -⟩ := hcert (g T).st π0 hπ0
    have hS : ∀ i j, bil (U + Uᵀ) ((g T).st i) ((g T).st j) = cartan B0 (π0 i) (π0 j) := by
      intro i j
      rw [← hgramC, ← bil_mulVec_mulVec, hπ0, hπ0, IsW.bil_mulVec (isCartanLike_cartan hskew) hs.w,
        bil_simple_simple]
    exact certTwo_complete hskew hconn hnpsd hS hG1 hG2 hlp hne hgs hst
  · rw [hψ]; exact hvalid
  · rw [hψ]
    exact ⟨O', hO'⟩

/-- **The interface on YES inputs** (given Theorem X′). -/
theorem every_run_of_yes_X (hX : WildFrameXStmt) {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B')
    (hconn' : IsConnected B') (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) :
    ∃ σ ∈ candidates B', ∃ rp rm : Fin n,
      (rowsMaxC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val = some (rp, rm) ∧
      ∃ ch ∈ choicesR n rp rm,
        EveryRunOKX (companionAt B' σ) (betaW B') (NNX n (betaW B')) ch ∧
        RunsDivX (companionAt B' σ) (betaW B') (beaconX (companionAt B' σ) ch) ∧
        ∃ O : Oracle (beaconX (companionAt B' σ) ch),
          O.toRawO = rawOAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
            (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
            (rootAS (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n
              (Sb n (betaW B')) (ellB n) (lamX n (betaW B'))) ch := by
  have hn : n ≠ 0 := hn0.ne'
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB' h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn' heq
  by_cases hpsd : IsPSD (cartan Q0)
  · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
    exact absurd (decideUnitC_complete B' hB' C) (by simp [hu])
  · exact wild_every_run_X hX hB' hconn' hQs hQup hQconn (isWild_of_not_psd Q0 hQs hQup hQconn hpsd) hpsd hks

/-- **One run accepts** at a grid point with the every-run property, the run facts and an exact oracle whose raw part
is the run's oracle. -/
theorem runOneN6_complete {B' : Mat n} {σ : Equiv.Perm (Fin n)} {ch : Fin n × Fin n × ℤ × ℤ × ℕ}
    (hok : EveryRunOKX (companionAt B' σ) (betaW B') (NNX n (betaW B')) ch)
    (hD : RunsDivX (companionAt B' σ) (betaW B') (beaconX (companionAt B' σ) ch))
    (O : Oracle (beaconX (companionAt B' σ) ch))
    (hO : O.toRawO = rawOAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (rootAS (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n
        (Sb n (betaW B')) (ellB n) (lamX n (betaW B'))) ch) :
    (runOneN6 (companionAt B' σ) (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (rootAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      ch).val = true := by
  simp only [runOneN6, val_bind]
  rw [show rawOAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (rootAX (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val ch =
      O.toRawO from hO.symm]
  have hΓ0 : (tupC fun a => normPosC O.toRawO (simple a)).val = startU (beaconX (companionAt B' σ) ch) := by
    funext a; simp only [tupC]; exact val_normPosC O (simple a)
  rw [hΓ0, diag_startU]
  have hV := hD.toRunsValidX
  have hsw : (O.toRawO.lin (wU (beaconX (companionAt B' σ) ch))).val = SignType.pos := by
    rw [O.lin_spec, sign_eq_pos_iff']
    obtain ⟨hDW, hS⟩ := hminX_facts hV.jhyp.hm
    rw [ev_wU, hS]
    exact mul_pos hV.jhyp.hm (by exact_mod_cast hDW)
  rw [if_pos hsw]
  exact runWildC2_complete O hV.jhyp (fun T g hg0 hrun => hV.inv T g hg0 hrun)
    (fun T g hg0 hrun => hD.gdivok T g hg0 hrun T le_rfl)
    (fun T g hg0 hrun i a => hV.entry_cap hg0 hrun i a)
    (fun T g hg0 hrun => (hok T g hg0 hrun).1)
    (fun T g hg0 hrun hh => (hok T g hg0 hrun).2 hh)
    (fuelX_def _ _).ge

/-- **Completeness of the wild branch** (given Theorem X′). -/
theorem decidePWN6_complete (hX : WildFrameXStmt) {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B')
    (hconn' : IsConnected B') (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) :
    (decidePWN6 B').val = true := by
  obtain ⟨σ, hσ, rp, rm, hrows, ch, hch, hok, hD, O, hO⟩ := every_run_of_yes_X hX hn0 hB' hconn' h hu
  simp only [decidePWN6, val_bind, SelC.val_candidatesC]
  refine (val_anyL _ _).2 ⟨σ, hσ, ?_⟩
  simp only [runSeedN6, val_bind, LinAlg.val_berkC]
  rw [hrows]
  exact (val_anyL _ _).2 ⟨ch, hch, runOneN6_complete hok hD O hO⟩

/-! ### The connected case and the components -/

theorem decideConnN6_iff (hX : WildFrameXStmt) {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    (decideConnN6 B).val = true ↔ MutationAcyclic B := by
  unfold decideConnN6
  by_cases hn : n ≤ 2
  · rw [if_pos hn, val_pure]
    exact iff_of_true rfl (mutationAcyclic_of_le_two hB hn)
  rw [if_neg hn, val_bind]
  constructor
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · exact decideUnitC_sound B hB ha
    · rw [if_neg ha] at h; exact decidePWN6_sound hB h
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · rw [if_pos ha, val_pure]
    · rw [if_neg ha]
      exact decidePWN6_complete hX (by omega) hB hconn h (by simpa using ha)

/-- **Correctness of `decideCompN6`** (given Theorem X′). -/
theorem decideCompN6_iff (hX : WildFrameXStmt) (n : ℕ) (B : Mat n) (hB : IsSkew B) :
    (decideCompN6 n B).val = true ↔ MutationAcyclic B :=
  compRec_iff (fun _ B => decideConnN6 B) (fun _ hB hconn => decideConnN6_iff hX hB hconn) n B hB

end QuiverMutation.E2E.A
