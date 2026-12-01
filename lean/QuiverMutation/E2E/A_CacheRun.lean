import QuiverMutation.E2E.A_CacheCost
import QuiverMutation.E2E.A_RowsDecide

/-!
# E2E (A5): `decidePolyN4`, the row-free procedure with the cached root

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A5) phase 2. `decidePolyN4` is `decidePolyN3` (`A_RowsFinal.lean`) with the
cached oracle: at each candidate order, after Berkowitz, the adjugate coefficients and the row search, the root
`t = ρ^{1/(2n+1)}` is approximated once (`rootN`, charged `CoSN`; its parameters `cParC`), and every run uses the
cached oracle `rawON … a₀ ch` and the cached `λ₊` oracle `lamOC … a₀ r₊` (`runOneN4`, `runSeedN4`).

* **Soundness** (`runOneN4_sound`, `decidePWN4_sound`): an accepting certificate gives a seed (`cert_seed`: the quiver
  `Q` of the reordered Gram matrix, `L = P⁻¹`, `SpectralData Q`); at it the cached oracles answer as the exact ones
  (`rawOC_seed_val`), so the certificate also accepts with the exact `λ₊` oracle (`certTwoC_congr`) and
  `certTwo_sound` applies; its run hypothesis is `traceV_RR` with the exact cached oracle of `oracle_data_cache`.
* **Completeness** (`runOneN4_complete`, `decidePWN4_complete`): `every_run_of_yes_rows` (A4) gives the order, the
  rows, the grid point and an exact oracle; the exact run accepts (`runOneN2_complete`), so its certificate gives a
  seed at this order (`seed_of_runOneN2`), the cached oracles answer as the exact ones, and `runWildC2_complete` runs
  with the exact oracle `oracleOfVal O (rawON …)`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The procedure -/

/-- **The cached `λ₊` oracle** at row `r` (`lamO` with the cached root `a₀`). -/
def lamOC (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ) (a0 : ℚ) (r : Fin n) : RawO n :=
  rawOC fch (Sb n β) Bs (ellW n) (lamV n β (VN n β)) a0 r r 1 0 0

/-- **One run with the cached root** `a₀`: `runOneN2` with `rawON … a₀ ch` and `lamOC … a₀ ch.1`. -/
def runOneN4 (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ) (a0 : ℚ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  let O := rawON fch Bs β a0 ch
  let Γ0 ← tupC fun a => normPosC O (simple a)
  let sw ← O.lin (fun a => Γ0 a a)
  if sw = SignType.pos then
    runWildC2 (U + Uᵀ) O (DW n β) (fun a => Γ0 a a) (XW n β) (EW n β) (certTwoC U (lamOC fch Bs β a0 ch.1))
      (fuelN n s) (ginit Γ0)
  else pure false

/-- The cached runs at the computed rows (`false` if the row search failed). -/
def runRowsC (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ) (a0 : ℚ) :
    Option (Fin n × Fin n) → Costed Bool
  | none => pure false
  | some rr => anyL (choicesR n rr.1 rr.2) (runOneN4 U fch Bs β s a0)

/-- The steps of the cache parameters `λ₀ = lamV n β (VN n β)` (and `ℓ₀ = ellW n`): a bounded number of products of
numbers of at most `size λ₀` bits. -/
def cParC (n β : ℕ) : ℕ := 64 * (Nat.size (lamV n β (VN n β)) + 1) ^ 2

/-- **At the candidate order `σ`**: `runSeedN3` with the cached root computed once (after the row search) and the
cached runs. -/
def runSeedN4 (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPre n + cParam n (betaW B') + cParamN n (betaW B') (Nat.size (maxAbs B')) + cParC n (betaW B'))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  let rows ← rowsC B' σ fch Bs
  let a0 ← rootN fch n (betaW B')
  runRowsC U fch Bs (betaW B') (Nat.size (maxAbs B')) a0 rows

/-- **The wild branch with the cached root** (SELECT charged). -/
def decidePWN4 (B' : Mat n) : Costed Bool :=
  SelC.candidatesC B' >>= fun cs => anyL cs (runSeedN4 B')

/-- The connected case. -/
def decideConnN4 (B : Mat n) : Costed Bool :=
  if n ≤ 2 then pure true else
    decideUnitC B >>= fun a => if a then pure true else decidePWN4 B

/-- The components. -/
def decideCompN4 : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    decideConnN4 (Comp.subM B (Comp.closure B 0)) >>= fun a =>
    decideCompN4 _ (Comp.subM B (Comp.closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact Comp.length_compl_lt B

/-! ### The certificate: its seed, and its dependence on the `λ₊` answers only -/

/-- **An accepting certificate gives a seed**: a connected wild upper labelled `Q` with spectral data and `L` with
`Lᵀ (companion Q) L = U` (the first half of `certTwo_sound`). -/
theorem cert_seed {U : Mat n} (hU : IsUnitri U) {Ol : RawO n} {Γ : Fin n → Vec n}
    (hc : (certTwoC U Ol Γ).val = true) :
    ∃ Q L : Mat n, Nonempty (SpectralData Q) ∧ IsSkew Q ∧ UpperLabelled Q ∧ Lᵀ * companion Q * L = U := by
  obtain ⟨π, hG1, hG2, hcl, hpsd, -⟩ := certTwoC_facts hc
  set P := colMat (Γ ∘ π) with hPdef
  set G := Pᵀ * U * P with hGdef
  set Q := quiverOfGram G with hQdef
  have hQs : IsSkew Q := quiverOfGram_isSkew G
  have hQup : UpperLabelled Q := fun i j hij => by
    simp only [hQdef, quiverOfGram, if_pos hij]; linarith [hG2 i j hij]
  have hCQ : companion Q = G := companion_quiverOfGram hG1
  have hQconn : IsConnected Q := isConnected_of_closure hcl
  have hQwild : IsWild Q := isWild_of_not_psd Q hQs hQup hQconn ((psdTest_false_iff hQs).1 hpsd)
  obtain ⟨sd⟩ := spectralData_nonempty hQs hQup hQconn hQwild
  have hdetP : IsUnit P.det := det_isUnit_of_gram hU hG1 rfl
  have hPL : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  refine ⟨Q, P⁻¹, ⟨sd⟩, hQs, hQup, ?_⟩
  rw [hCQ, hGdef]
  calc (P⁻¹)ᵀ * (Pᵀ * U * P) * P⁻¹ = (P * P⁻¹)ᵀ * U * (P * P⁻¹) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = U := by rw [hPL]; simp

/-- **The certificate depends on the `λ₊` oracle only through its answers on `e_k`.** -/
lemma certTwoC_congr (U : Mat n) {Ol Ol' : RawO n} (h : ∀ k, (Ol.lin (simple k)).val = (Ol'.lin (simple k)).val)
    (Γ : Fin n → Vec n) : (certTwoC U Ol Γ).val = (certTwoC U Ol' Γ).val := by
  have hf : (fun k => (Ol.lin (simple k)).val) = fun k => (Ol'.lin (simple k)).val := funext h
  unfold certTwoC
  simp only [val_bind]
  split
  · rfl
  · simp only [val_bind]
    split_ifs
    · simp only [val_bind, val_pure, tupC, hf]
    · rfl

/-- At a seed of `U(B', σ)`, the cached `λ₊` oracle answers as `lamO`. -/
lemma lamOC_seed {B' : Mat n} {σ : Equiv.Perm (Fin n)} {Q L : Mat n} (sd : SpectralData Q) (hQs : IsSkew Q)
    (hQup : UpperLabelled Q) (hgram : Lᵀ * companion Q * L = companionAt B' σ) (r : Fin n) (v : Vec n) :
    ((lamOC (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (rootN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val r).lin
        v).val =
    ((lamO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B') r).lin v).val := by
  have hU : IsUnitri (companionAt B' σ) := companion_isUnitri _
  have hcox := cox_of_gram hQs hQup hU hgram
  exact (rawOC_seed_val sd hgram hU hcox (abs_companionAt_le B' σ) (ellW n) (lamV n (betaW B') (VN n (betaW B')))
    r r 1 0 0).1 v

/-! ### Soundness -/

/-- **Soundness of one cached run**, for every input and every grid point. -/
theorem runOneN4_sound {B' : Mat n} (hB' : IsSkew B') {σ : Equiv.Perm (Fin n)} {s : ℕ}
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n)
    (h : (runOneN4 (companionAt B' σ) (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B') s
      (rootN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      ch).val = true) :
    MutationAcyclic B' := by
  set U := companionAt B' σ with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  have hβ := abs_companionAt_le B' σ
  set F := LinAlg.berk n (reflProd (U + Uᵀ) simple) with hF
  set Bs := (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val with hBs
  set a0 := (rootN F n (betaW B')).val with ha0
  set O := rawON F Bs (betaW B') a0 ch with hOdef
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  simp only [runOneN4, val_bind] at h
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
  obtain ⟨t, -, -, hOd⟩ := oracle_data_cache sd hgram hU hcox hβ (ellW n) (lamV n (betaW B') (VN n (betaW B')))
  obtain ⟨hsg, -, -⟩ := mem_choices_inv hch
  obtain ⟨O', hO'⟩ := hOd ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 hsg
  have hO'' : O'.toRawO = O := by rw [hO']; rfl
  have hn : 0 < n := pos_of_spectralData sd
  have hw := pos_of_sign O' hO'' hsw
  have hD : 0 < DW n (betaW B') := DW_pos hn
  exact traceV_RR O' hO'' (jhyp_of_pos U hD hw) hT _ (start_RR hU O k)

lemma runRowsC_sound {U : Mat n} {fch : List ℤ} {Bs : List (Mat n)} {β s : ℕ} {a0 : ℚ}
    {rows : Option (Fin n × Fin n)} (h : (runRowsC U fch Bs β s a0 rows).val = true) :
    ∃ ch ∈ choices n, (runOneN4 U fch Bs β s a0 ch).val = true := by
  cases rows with
  | none => simp [runRowsC] at h
  | some rr =>
    obtain ⟨ch, hch, hrun⟩ := (val_anyL _ _).1 h
    exact ⟨ch, choicesR_sub hch, hrun⟩

/-- **Soundness of the cached wild branch** (every input). -/
theorem decidePWN4_sound {B' : Mat n} (hB' : IsSkew B') (h : (decidePWN4 B').val = true) : MutationAcyclic B' := by
  simp only [decidePWN4, val_bind, SelC.val_candidatesC] at h
  obtain ⟨σ, -, hσ⟩ := (val_anyL _ _).1 h
  simp only [runSeedN4, val_bind, LinAlg.val_berkC] at hσ
  obtain ⟨ch, hch, hrun⟩ := runRowsC_sound hσ
  exact runOneN4_sound hB' hch hrun

/-! ### Completeness -/

/-- **An accepting exact run gives a seed** at its order. -/
theorem seed_of_runOneN2 {U : Mat n} (hU : IsUnitri U) {fch : List ℤ} {Bs : List (Mat n)} {β s : ℕ}
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (h : (runOneN2 U fch Bs β s ch).val = true) :
    ∃ Q L : Mat n, Nonempty (SpectralData Q) ∧ IsSkew Q ∧ UpperLabelled Q ∧ Lᵀ * companion Q * L = U := by
  simp only [runOneN2, val_bind] at h
  split_ifs at h
  obtain ⟨Γ, -, hc⟩ := runWildC2_sound _ _ h
  exact cert_seed hU hc

/-- **One cached run accepts** at a choice with the every-run property, the run facts and an exact oracle (the
hypotheses of `runOneN2_complete`). -/
theorem runOneN4_complete {B' : Mat n} {σ : Equiv.Perm (Fin n)} {ch : Fin n × Fin n × ℤ × ℤ × ℕ}
    (hok : EveryRunOK2 (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) ch)
    (hD : RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch))
    (O : Oracle (beaconN (companionAt B' σ) ch))
    (hO : O.toRawO = rawO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (Sb n (betaW B')) (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val
      ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2) :
    (runOneN4 (companionAt B' σ) (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B'))
      (rootN (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) n (betaW B')).val
      ch).val = true := by
  have hU : IsUnitri (companionAt B' σ) := companion_isUnitri _
  have hβ := abs_companionAt_le B' σ
  set F := LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) with hF
  set Bs := (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val with hBs
  set a0 := (rootN F n (betaW B')).val with ha0
  -- a seed at this order, from the accepting exact run
  obtain ⟨Q, L, ⟨sd⟩, hQs, hQup, hgram⟩ := seed_of_runOneN2 hU (runOneN2_complete hok hD O hO)
  have hcox := cox_of_gram hQs hQup hU hgram
  have hvals := rawOC_seed_val sd hgram hU hcox hβ (ellW n) (lamV n (betaW B') (VN n (betaW B')))
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  -- the exact cached oracle
  have hl : ∀ v, ((rawON F Bs (betaW B') a0 ch).lin v).val = (O.lin v).val := fun v => by
    show _ = (O.toRawO.lin v).val
    rw [hO]; exact hvals.1 v
  have hq : ∀ x y a b, ((rawON F Bs (betaW B') a0 ch).quad x y a b).val = (O.quad x y a b).val :=
    fun x y a b => by
      show _ = (O.toRawO.quad x y a b).val
      rw [hO]; exact hvals.2 x y a b
  set Oc := oracleOfVal O (rawON F Bs (betaW B') a0 ch) hl hq with hOc
  have hlam : ∀ Γ, (certTwoC (companionAt B' σ) (lamOC F Bs (betaW B') a0 ch.1) Γ).val =
      (certTwoC (companionAt B' σ) (lamO F Bs (betaW B') ch.1) Γ).val :=
    certTwoC_congr (companionAt B' σ) fun k => lamOC_seed sd hQs hQup hgram ch.1 (simple k)
  simp only [runOneN4, val_bind]
  rw [show rawON F Bs (betaW B') a0 ch = Oc.toRawO from rfl]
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

/-- **Completeness of the cached wild branch**: on a connected mutation-acyclic input rejected by `decideUnitC`. -/
theorem decidePWN4_complete {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) : (decidePWN4 B').val = true := by
  obtain ⟨σ, hσ, rp, rm, hrows, ch, hch, hok, hD, O, hO⟩ := every_run_of_yes_rows hn0 hB' hconn' h hu
  simp only [decidePWN4, val_bind, SelC.val_candidatesC]
  refine (val_anyL _ _).2 ⟨σ, hσ, ?_⟩
  simp only [runSeedN4, val_bind, LinAlg.val_berkC]
  rw [hrows]
  exact (val_anyL _ _).2 ⟨ch, hch, runOneN4_complete hok hD O hO⟩

/-! ### The connected case and the components -/

theorem decideConnN4_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    (decideConnN4 B).val = true ↔ MutationAcyclic B := by
  unfold decideConnN4
  by_cases hn : n ≤ 2
  · rw [if_pos hn, val_pure]
    exact iff_of_true rfl (mutationAcyclic_of_le_two hB hn)
  rw [if_neg hn, val_bind]
  constructor
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · exact decideUnitC_sound B hB ha
    · rw [if_neg ha] at h; exact decidePWN4_sound hB h
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · rw [if_pos ha, val_pure]
    · rw [if_neg ha]
      exact decidePWN4_complete (by omega) hB hconn h (by simpa using ha)

/-- **Correctness of `decideCompN4`.** -/
theorem decideCompN4_iff : ∀ (n : ℕ) (B : Mat n), IsSkew B →
    ((decideCompN4 n B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [decideCompN4, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompN4]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [decideConnN4_iff (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _),
      Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

end QuiverMutation.E2E.A
