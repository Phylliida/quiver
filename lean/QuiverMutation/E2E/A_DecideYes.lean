import QuiverMutation.E2E.A_Decide

/-!
# E2E (A): completeness of `decidePolyN`'s wild branch

The exact oracle on YES inputs (`wild_every_run_oracle`: a copy of `wild_every_run_div` with the oracle of
`decidePW_complete`, at the same SELECT order and grid point), completeness of the wild branch
(`decidePWN'_complete`: `runWildC_complete` with `RunsDiv` and `EveryRunOK`), and correctness of the connected
case and of the component recursion (`decideConnN_iff`, `decideCompN_iff`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The exact oracle on YES inputs -/

/-- **`wild_every_run_div` with the exact oracle**: at the same SELECT order and grid point, besides `EveryRunOK`
and `RunsDiv`, an exact oracle of the beacon whose raw part is the computable `rawO` of `runOne` (the oracle of
`decidePW_complete`). -/
theorem wild_every_run_oracle {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) ∧
      RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) ∧
      ∃ O : Oracle (beaconN (companionAt B' σ) ch),
        O.toRawO = rawO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          (Sb n (betaW B')) (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val
          ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  obtain ⟨σ, hσmem, L, ⟨hgram, hU, hcox, hroots, hgen⟩, -, -, hpass⟩ :=
    select_stage hB' hconn' hskew hup hconn hwild sd hks
  set U := companionAt B' σ with hUdef
  set β := betaW B' with hβdef
  have hβ : ∀ i k, |U i k| ≤ (β : ℤ) := abs_companionAt_le B' σ
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  set t : ℝ := sd.ρ ^ ((1 : ℝ) / (2 * n + 1 : ℕ)) with htdef
  have ht : 0 < t := Real.rpow_pos_of_pos hρ0 _
  have htq : t ^ (2 * n + 1) = sd.ρ := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have : (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  have htU : tU U = t := by rw [tU, rhoU_eq sd hgram hU hcox]
  obtain ⟨⟨m0, hm0le, hm0thr, hm0bd⟩, rp, rm, sg, ε, j, hsg, hε, hj, hp0, ⟨hfacts, hall⟩, hvalid⟩ :=
    wild_core_div hskew hup hconn hwild sd ⟨0, hn⟩ hgram hU hcox hroots hgen ht htq hβ
  have hψ : beaconN U (rp, rm, sg, ε, j) = psiAt U rp rm sg ε j t := by
    simp only [beaconN, htU, psiAt]
  -- the oracle (as in `decidePW_complete`)
  set Φ := reflProd (U + Uᵀ) simple with hΦ
  obtain ⟨hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, -, -, htS⟩ :=
    seed_oracle_inputs sd hgram hU hcox (q := 2 * n + 1) (by omega) htq
  have hSb1 : (1 : ℚ) ≤ (Sb n β : ℚ) := by
    have : 1 ≤ Sb n β := by unfold Sb; omega
    exact_mod_cast this
  have hrowS := rowS_Phi_le hβ
  have hc : ∀ k, ∑ l, (|Φ k l| : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := fun k => by
    have := rowsum_Phi_le hβ k
    push_cast at this ⊢
    unfold Sb; push_cast; linarith
  have hhi : t < (((Sb n β : ℕ) : ℚ) : ℝ) := by
    have : ((rowS Φ : ℚ) : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := by exact_mod_cast hrowS
    linarith
  set O0 := Exact.mkOracle (LinAlg.berk n Φ) n (qW n) ((Sb n β : ℕ) : ℚ) 0 ((Sb n β : ℕ) : ℚ)
    (LinAlg.adjC n Φ).val rp rm ε j (t := t) (by unfold qW; omega) hmon hdeg hroot hdom ht htq Φ hw0 hw hSb1 hc
    le_rfl (by simp [ht.le]) hhi le_rfl with hO0
  obtain ⟨O', hO'⟩ := exists_oracle O0 rfl hsg
  refine ⟨σ, hσmem, (rp, rm, sg, ε, j), mem_choices hsg hε hj, ?_⟩
  rw [hψ]
  refine ⟨⟨hfacts, fun T g hg0 hrun => ?_⟩, hvalid, O', hO'⟩
  obtain ⟨hc, hcert⟩ := hall T g hg0 hrun
  refine ⟨le_NN (size_betaW_le B') hc, fun hhalt => ?_⟩
  exact certStage_of_facts hU hn hρ1 (hpass rp hp0) hm0le hm0thr hm0bd (hcert hhalt)

/-- **The interface for the computable runner**: on a connected mutation-acyclic input rejected by the
finite/affine decider, at the SELECT order and some grid point: `EveryRunOK`, `RunsDiv` and an exact oracle with
raw part `rawO`. -/
theorem every_run_of_yes_oracle {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) ∧
      RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) ∧
      ∃ O : Oracle (beaconN (companionAt B' σ) ch),
        O.toRawO = rawO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          (Sb n (betaW B')) (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val
          ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 := by
  have hn : n ≠ 0 := hn0.ne'
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB' h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn' heq
  by_cases hpsd : IsPSD (cartan Q0)
  · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
    exact absurd (decideUnitC_complete B' hB' C) (by simp [hu])
  · exact wild_every_run_oracle hB' hconn' hQs hQup hQconn (isWild_of_not_psd Q0 hQs hQup hQconn hpsd) hks

lemma diag_startU (ψ : Fin n → ℝ) : (fun a => startU ψ a a) = wU ψ := by
  funext a
  rw [startU_apply]
  simp [simple]

/-- **Completeness of the wild branch**: on a connected mutation-acyclic input rejected by `decideUnitC`. -/
theorem decidePWN'_complete {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) : (decidePWN' B').val = true := by
  obtain ⟨σ, hσ, ch, hch, hok, hD, O, hO⟩ := every_run_of_yes_oracle hn0 hB' hconn' h hu
  simp only [decidePWN', val_bind, SelC.val_candidatesC]
  refine (val_anyL _ _).2 ⟨σ, hσ, ?_⟩
  simp only [runSeedN, val_bind, LinAlg.val_berkC]
  refine (val_anyL _ _).2 ⟨ch, hch, ?_⟩
  simp only [runOneN, val_bind]
  rw [← hO]
  have hΓ0 : (tupC fun a => normPosC O.toRawO (simple a)).val = startU (beaconN (companionAt B' σ) ch) := by
    funext a; simp only [tupC]; exact val_normPosC O (simple a)
  rw [hΓ0, diag_startU]
  have hV := hD.toRunsValid
  refine runWildC_complete O hV.jhyp (fun T g hg0 hrun => hV.inv T g hg0 hrun)
    (fun T g hg0 hrun => hD.gdivok T g hg0 hrun T le_rfl)
    (fun T g hg0 hrun i a => hV.entry_cap hg0 hrun i a)
    (fun T g hg0 hrun => (hok.2 T g hg0 hrun).1) (fun T g hg0 hrun hh => ?_) (fuelN_def _ _).ge
  rw [val_certStageC']
  exact (hok.2 T g hg0 hrun).2 hh

/-- **The connected case is decided.** -/
theorem decideConnN_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    (decideConnN B).val = true ↔ MutationAcyclic B := by
  unfold decideConnN
  by_cases hn : n ≤ 2
  · rw [if_pos hn, val_pure]
    exact iff_of_true rfl (mutationAcyclic_of_le_two hB hn)
  rw [if_neg hn, val_bind]
  constructor
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · exact decideUnitC_sound B hB ha
    · rw [if_neg ha] at h; exact decidePWN'_sound hB h
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · rw [if_pos ha, val_pure]
    · rw [if_neg ha]
      exact decidePWN'_complete (by omega) hB hconn h (by simpa using ha)

/-- **Correctness of the decision procedure.** -/
theorem decideCompN_iff : ∀ (n : ℕ) (B : Mat n), IsSkew B → ((decideCompN n B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [decideCompN, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompN]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [decideConnN_iff (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _), Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

end QuiverMutation.E2E.A
