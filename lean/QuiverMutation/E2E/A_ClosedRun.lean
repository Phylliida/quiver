import QuiverMutation.E2E.A_ClosedCost

/-!
# E2E (A6): `decidePolyN5`, the row-free procedure with the cheap cached oracle

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A6). `decidePolyN5` is `decidePolyN4` (`A_CacheFinal.lean`) with the runs'
oracle replaced by the cheap cached oracle of `A_ClosedOracle`: at each candidate order the point `a₁` (`rootAN`, one
bisection step finer than the cached root `a₀ = rootN`) is computed once; each run computes the `n` rounded basis values
at `a₁` (`cBasN`) and answers every query from them (`rawOAN … a₁ ch`); the certificate keeps the cached `λ₊` oracle
`lamOC … a₀` of (A5). Both searches of a macro-step (the Euclidean quotient and the affine-jump bisection) are unchanged:
only the price of each of their queries drops (`A_ClosedCost.PH.CoANC`).

* **Soundness** (`runOneN5_sound`, `decidePWN5_sound`): as `runOneN4_sound`, with the exact oracle of
  `oracle_data_apx` (raw part `rawOAN`) in `traceV_RR`.
* **Completeness** (`runOneN5_complete`, `decidePWN5_complete`): as `runOneN4_complete`; at the seed given by the
  accepting exact run, `rawOA_seed_val` makes `oracleOfVal O (rawOAN …)` exact.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The procedure -/

/-- **One run with the cheap oracle**: the basis values at `a₁` (`cBasN`), then `runOneN4` with `rawOAN … a₁ ch`
and the cached `λ₊` oracle at `a₀`. -/
def runOneN5 (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ) (a0 a1 : ℚ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  tick (cBasN n β)
  let O := rawOAN fch Bs β a1 ch
  let Γ0 ← tupC fun a => normPosC O (simple a)
  let sw ← O.lin (fun a => Γ0 a a)
  if sw = SignType.pos then
    runWildC2 (U + Uᵀ) O (DW n β) (fun a => Γ0 a a) (XW n β) (EW n β) (certTwoC U (lamOC fch Bs β a0 ch.1))
      (fuelN n s) (ginit Γ0)
  else pure false

/-- The runs at the computed rows (`false` if the row search failed). -/
def runRowsA (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ) (a0 a1 : ℚ) :
    Option (Fin n × Fin n) → Costed Bool
  | none => pure false
  | some rr => anyL (choicesR n rr.1 rr.2) (runOneN5 U fch Bs β s a0 a1)

/-- **At the candidate order `σ`**: `runSeedN4` with the point `a₁` computed once more (its parameters `apxP`, `X₀`
by repeated squaring, charged `CoAN`) and the cheap runs. -/
def runSeedN5 (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPre n + cParam n (betaW B') + cParamN n (betaW B') (Nat.size (maxAbs B')) + cParC n (betaW B') +
    CoAN n (betaW B'))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  let rows ← rowsC B' σ fch Bs
  let a0 ← rootN fch n (betaW B')
  let a1 ← rootAN fch n (betaW B')
  runRowsA U fch Bs (betaW B') (Nat.size (maxAbs B')) a0 a1 rows

/-- **The wild branch with the cheap oracle** (SELECT charged). -/
def decidePWN5 (B' : Mat n) : Costed Bool :=
  SelC.candidatesC B' >>= fun cs => anyL cs (runSeedN5 B')

/-- The connected case. -/
def decideConnN5 (B : Mat n) : Costed Bool :=
  if n ≤ 2 then pure true else
    decideUnitC B >>= fun a => if a then pure true else decidePWN5 B

/-- The components. -/
def decideCompN5 : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    decideConnN5 (Comp.subM B (Comp.closure B 0)) >>= fun a =>
    decideCompN5 _ (Comp.subM B (Comp.closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact Comp.length_compl_lt B

/-! ### Soundness -/

/-- **Soundness of one cheap run**, for every input and every grid point. -/
theorem runOneN5_sound {B' : Mat n} (hB' : IsSkew B') {σ : Equiv.Perm (Fin n)} {s : ℕ}
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n)
    (h : (runOneN5 (companionAt B' σ) (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B') s
      (rootN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      (rootAN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      ch).val = true) :
    MutationAcyclic B' := by
  set U := companionAt B' σ with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  have hβ := abs_companionAt_le B' σ
  set F := LinAlg.berk n (reflProd (U + Uᵀ) simple) with hF
  set Bs := (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val with hBs
  set a0 := (rootN F n (betaW B')).val with ha0
  set a1 := (rootAN F n (betaW B')).val with ha1
  set O := rawOAN F Bs (betaW B') a1 ch with hOdef
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  simp only [runOneN5, val_bind] at h
  rw [← hOdef, ← hΓ0] at h
  split_ifs at h with hsw
  obtain ⟨Γ, hT, hc⟩ := runWildC2_sound _ _ h
  obtain ⟨Q0, L0, ⟨sd0⟩, hQ0s, hQ0up, hgram0⟩ := cert_seed hU hc
  have hc' : (certTwoC U (lamO F Bs (betaW B') ch.1) Γ).val = true := by
    rw [← certTwoC_congr U (fun k => lamOC_seed sd0 hQ0s hQ0up hgram0 ch.1 (simple k)) Γ]
    exact hc
  refine certTwo_sound hB' hβ hc' fun Q L hsd hQs hQup hQconn hQwild hgram k => ?_
  obtain ⟨sd⟩ := hsd
  have hcox := cox_of_gram hQs hQup hU hgram
  obtain ⟨t, -, -, hOd⟩ := oracle_data_apx sd hgram hU hcox hβ (cq := CoAN n (betaW B')) (apxP_spec n (betaW B'))
  obtain ⟨hsg, -, -⟩ := mem_choices_inv hch
  obtain ⟨O', hO'⟩ := hOd ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 hsg
  have hO'' : O'.toRawO = O := by rw [hO']; rfl
  have hn : 0 < n := pos_of_spectralData sd
  have hw := pos_of_sign O' hO'' hsw
  have hD : 0 < DW n (betaW B') := DW_pos hn
  exact traceV_RR O' hO'' (jhyp_of_pos U hD hw) hT _ (start_RR hU O k)

lemma runRowsA_sound {U : Mat n} {fch : List ℤ} {Bs : List (Mat n)} {β s : ℕ} {a0 a1 : ℚ}
    {rows : Option (Fin n × Fin n)} (h : (runRowsA U fch Bs β s a0 a1 rows).val = true) :
    ∃ ch ∈ choices n, (runOneN5 U fch Bs β s a0 a1 ch).val = true := by
  cases rows with
  | none => simp [runRowsA] at h
  | some rr =>
    obtain ⟨ch, hch, hrun⟩ := (val_anyL _ _).1 h
    exact ⟨ch, choicesR_sub hch, hrun⟩

/-- **Soundness of the cheap wild branch** (every input). -/
theorem decidePWN5_sound {B' : Mat n} (hB' : IsSkew B') (h : (decidePWN5 B').val = true) : MutationAcyclic B' := by
  simp only [decidePWN5, val_bind, SelC.val_candidatesC] at h
  obtain ⟨σ, -, hσ⟩ := (val_anyL _ _).1 h
  simp only [runSeedN5, val_bind, LinAlg.val_berkC] at hσ
  obtain ⟨ch, hch, hrun⟩ := runRowsA_sound hσ
  exact runOneN5_sound hB' hch hrun

/-! ### Completeness -/

/-- **One cheap run accepts** under the hypotheses of `runOneN2_complete`. -/
theorem runOneN5_complete {B' : Mat n} {σ : Equiv.Perm (Fin n)} {ch : Fin n × Fin n × ℤ × ℤ × ℕ}
    (hok : EveryRunOK2 (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) ch)
    (hD : RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch))
    (O : Oracle (beaconN (companionAt B' σ) ch))
    (hO : O.toRawO = rawO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (Sb n (betaW B')) (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val
      ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2) :
    (runOneN5 (companionAt B' σ) (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B'))
      (rootN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      (rootAN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      ch).val = true := by
  have hU : IsUnitri (companionAt B' σ) := companion_isUnitri _
  have hβ := abs_companionAt_le B' σ
  set F := LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) with hF
  set Bs := (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val with hBs
  set a0 := (rootN F n (betaW B')).val with ha0
  set a1 := (rootAN F n (betaW B')).val with ha1
  -- a seed at this order, from the accepting exact run
  obtain ⟨Q, L, ⟨sd⟩, hQs, hQup, hgram⟩ := seed_of_runOneN2 hU (runOneN2_complete hok hD O hO)
  have hcox := cox_of_gram hQs hQup hU hgram
  have hvals := rawOA_seed_val sd hgram hU hcox hβ (cq := CoAN n (betaW B')) (apxP_spec n (betaW B'))
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  -- the exact cheap oracle
  have hl : ∀ v, ((rawOAN F Bs (betaW B') a1 ch).lin v).val = (O.lin v).val := fun v => by
    show _ = (O.toRawO.lin v).val
    rw [hO]; exact hvals.1 v
  have hq : ∀ x y a b, ((rawOAN F Bs (betaW B') a1 ch).quad x y a b).val = (O.quad x y a b).val :=
    fun x y a b => by
      show _ = (O.toRawO.quad x y a b).val
      rw [hO]; exact hvals.2 x y a b
  set Oc := oracleOfVal O (rawOAN F Bs (betaW B') a1 ch) hl hq with hOc
  have hlam : ∀ Γ, (certTwoC (companionAt B' σ) (lamOC F Bs (betaW B') a0 ch.1) Γ).val =
      (certTwoC (companionAt B' σ) (lamO F Bs (betaW B') ch.1) Γ).val :=
    certTwoC_congr (companionAt B' σ) fun k => lamOC_seed sd hQs hQup hgram ch.1 (simple k)
  simp only [runOneN5, val_bind]
  rw [show rawOAN F Bs (betaW B') a1 ch = Oc.toRawO from rfl]
  have hΓ0 : (tupC fun a => normPosC Oc.toRawO (simple a)).val = startU (beaconN (companionAt B' σ) ch) := by
    funext a; simp only [tupC]; exact val_normPosC Oc (simple a)
  rw [hΓ0, diag_startU]
  have hV := hD.toRunsValid
  have hsw : (Oc.toRawO.lin (wU (beaconN (companionAt B' σ) ch))).val = SignType.pos := by
    rw [Oc.lin_spec, sign_eq_pos_iff']
    obtain ⟨hDW, hS⟩ := hminU_facts hV.jhyp.hm
    rw [ev_wU, hS]
    exact mul_pos hV.jhyp.hm (by exact_mod_cast hDW)
  rw [if_pos hsw]
  exact runWildC2_complete Oc hV.jhyp (fun T g hg0 hrun => hV.inv T g hg0 hrun)
    (fun T g hg0 hrun => hD.gdivok T g hg0 hrun T le_rfl)
    (fun T g hg0 hrun i a => hV.entry_cap hg0 hrun i a)
    (fun T g hg0 hrun => (hok T g hg0 hrun).1)
    (fun T g hg0 hrun hh => by rw [hlam]; exact (hok T g hg0 hrun).2 hh)
    (fuelN_def _ _).ge

/-- **Completeness of the cheap wild branch**: on a connected mutation-acyclic input rejected by `decideUnitC`. -/
theorem decidePWN5_complete {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) : (decidePWN5 B').val = true := by
  obtain ⟨σ, hσ, rp, rm, hrows, ch, hch, hok, hD, O, hO⟩ := every_run_of_yes_rows hn0 hB' hconn' h hu
  simp only [decidePWN5, val_bind, SelC.val_candidatesC]
  refine (val_anyL _ _).2 ⟨σ, hσ, ?_⟩
  simp only [runSeedN5, val_bind, LinAlg.val_berkC]
  rw [hrows]
  exact (val_anyL _ _).2 ⟨ch, hch, runOneN5_complete hok hD O hO⟩

/-! ### The connected case and the components -/

theorem decideConnN5_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    (decideConnN5 B).val = true ↔ MutationAcyclic B := by
  unfold decideConnN5
  by_cases hn : n ≤ 2
  · rw [if_pos hn, val_pure]
    exact iff_of_true rfl (mutationAcyclic_of_le_two hB hn)
  rw [if_neg hn, val_bind]
  constructor
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · exact decideUnitC_sound B hB ha
    · rw [if_neg ha] at h; exact decidePWN5_sound hB h
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · rw [if_pos ha, val_pure]
    · rw [if_neg ha]
      exact decidePWN5_complete (by omega) hB hconn h (by simpa using ha)

/-- **Correctness of `decideCompN5`.** -/
theorem decideCompN5_iff : ∀ (n : ℕ) (B : Mat n), IsSkew B →
    ((decideCompN5 n B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [decideCompN5, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompN5]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [decideConnN5_iff (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _),
      Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

end QuiverMutation.E2E.A
