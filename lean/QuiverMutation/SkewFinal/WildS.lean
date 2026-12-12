import QuiverMutation.SkewFinal.SelectCS

/-!
# The decision procedure on connected wild skew-symmetrizable inputs (M5, piece 3)

`decidePWS d B' : Costed Bool` (computable; `d` a symmetrizer of `B'`, `β = maxAbs B'`, `D = maxD d`):
1. SELECT (`candidatesCS`, at most one order `σ`);
2. at `σ`: `Φ = coxeterAtS B' σ`, its characteristic polynomial and adjugate data (`LinAlg.berkC`,
   `LinAlg.adjC`), the pairing `G = C + Cᵀ` of `C = companionAtS d B' σ`, the closed-form parameters
   (`Bn = BnCS n β D`, `XcS`, `fuelS`, …, charged `cParamS`);
3. for each of the `4n²(2n+1)` choices `(r₊, r₋, σs, ε, j)`: the exact raw oracle of `σs ψ_j` (`DecideW.rawO` with the
   bracket `[0, SbS n β]`), the start `normPos ψ e_a` (`Accel.normPosC`), the input-frame ACCEL-R `SkewUG.AccS.accelCS`
   with the parameters of `accel_cert_stageS`, and on its output the certificate stage `certStageCS`.

* `decidePWS_sound`: a `true` answer proves `MutationAcyclic B'` (no hypotheses: `certStageCS_sound`).
* `decidePWS_complete`: for `IsSymz d B'`, `B'` connected, `mutateSeq ks B⁰ = relabel π B'` with `B⁰` connected wild
  upper labelled with spectral data, the answer is `true` (`select_stageS`, `accel_cert_stageS`, `exists_oracleS`).
-/

namespace QuiverMutation.SkewFinal

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP QuiverMutation.SkewSel
  SkewUG.AccS Accel

variable {n : ℕ}

/-- The largest entry of a symmetrizer, as a natural number. -/
def maxD (d : Fin n → ℤ) : ℕ := Finset.univ.sup fun i => (d i).toNat

lemma le_maxD (d : Fin n → ℤ) (i : Fin n) : d i ≤ (maxD d : ℤ) := by
  have h : (d i).toNat ≤ maxD d := Finset.le_sup (f := fun i => (d i).toNat) (Finset.mem_univ i)
  have : d i ≤ ((d i).toNat : ℤ) := Int.self_le_toNat (d i)
  omega

/-- The steps of the closed-form parameters: `maxAbs B'` (`n²`), `maxD d` (`n`); a bounded number of factorials and
powers with exponents `≤ n` by repeated multiplication (`SbS`, `BnCS`, `XcS`, `mStar`, `eS`, `ubdS`, `budS`:
`400 (n + 1)`); `Nat.size` and `Nat.log 2` of `BnCS`, `2310 · BnCS` and `mStar` by halving. -/
def cParamS (n β D : ℕ) : ℕ :=
  n * n + n + 400 * (n + 1) + 4 * Nat.size (2310 * BnCS n β D) + 8 * Nat.size (BnCS n β D) + 4 * fuelS n β + 20

/-- The input-frame ACCEL-R at the certificate-stage parameters (`accel_cert_stageS`). -/
def accelRunS (d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) (β D : ℕ) (O : RawO n)
    (Γ : Fin n → Vec n) : Costed (Option {p : (Fin n → Vec n) × ℕ // p.2 ≤ budS n (BnCS n β D)}) :=
  accelCS (companionAtS d B' σ + (companionAtS d B' σ)ᵀ) O (Nat.size (BnCS n β D)) (capOK (eS n (BnCS n β D)))
    (BnCS n β D) (fuelR2 (BnCS n β D)) (ubdS n (BnCS n β D)) (budS n (BnCS n β D)) Finset.univ Γ

/-- **One run**: the oracle, the normalized start `normPos ψ e_a`, ACCEL-R, and the certificate stage. -/
def runOneS (d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) (fch : List ℤ) (Bs : List (Mat n)) (β D : ℕ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  let O := DecideW.rawO fch (SbS n β) Bs ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  let Γ0 ← DecideW.tupC fun a => Accel.normPosC O (simple a)
  let res ← accelRunS d B' σ β D O Γ0
  match res with
  | none => pure false
  | some p => certStageCS d B' σ (coxeterAtS B' σ) (XcS n β D) (fuelS n β) p.1.1

/-- **At the candidate order `σ`.** -/
def runSeedS (d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPreS n + 4 * n * n + cParamS n (maxAbs B') (maxD d))
  let fch ← LinAlg.berkC n (coxeterAtS B' σ)
  let Bs ← LinAlg.adjC n (coxeterAtS B' σ)
  DecideW.anyL (DecideW.choices n) (runOneS d B' σ fch Bs (maxAbs B') (maxD d))

/-- **The decision procedure for connected wild skew-symmetrizable inputs** (SELECT charged). -/
def decidePWS (d : Fin n → ℤ) (B' : Mat n) : Costed Bool :=
  candidatesCS B' >>= fun cs => DecideW.anyL cs (runSeedS d B')

/-! ### Soundness -/

lemma runOneS_sound {d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {fch : List ℤ} {Bs : List (Mat n)}
    {β D : ℕ} {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (h : (runOneS d B' σ fch Bs β D ch).val = true) :
    MutationAcyclic B' := by
  simp only [runOneS, val_bind] at h
  split at h
  · simp at h
  · exact certStageCS_sound h

lemma runSeedS_sound {d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} (h : (runSeedS d B' σ).val = true) :
    MutationAcyclic B' := by
  simp only [runSeedS, val_bind] at h
  obtain ⟨ch, -, hch⟩ := (DecideW.val_anyL _ _).1 h
  exact runOneS_sound hch

/-- **Soundness.** A `true` answer is correct, for every input (no hypotheses). -/
theorem decidePWS_sound {d : Fin n → ℤ} {B' : Mat n} (h : (decidePWS d B').val = true) : MutationAcyclic B' := by
  simp only [decidePWS, val_bind] at h
  obtain ⟨σ, -, hσ⟩ := (DecideW.val_anyL _ _).1 h
  exact runSeedS_sound hσ

/-! ### Completeness -/

/-- **Completeness of one run.** -/
theorem runOneS_complete {d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {β D : ℕ} {rp rm : Fin n}
    {sg ε : ℤ} {j : ℕ} {t : ℝ}
    (O' : Accel.Oracle ((sg : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t))
    (hO' : O'.toRawO = DecideW.rawO (LinAlg.berk n (coxeterAtS B' σ)) (SbS n β)
      (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm sg ε j)
    {Γ'' : Fin n → Vec n} {rest : ℕ}
    (hrun : accelVS (companionAtS d B' σ + (companionAtS d B' σ)ᵀ) O' (Nat.size (BnCS n β D))
      (capOK (eS n (BnCS n β D))) (BnCS n β D) (fuelR2 (BnCS n β D)) (ubdS n (BnCS n β D))
      (budS n (BnCS n β D)) Finset.univ
      (fun a => normPos ((sg : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t)
        (simple a)) = some (Γ'', rest))
    (hcert : (certStageCS d B' σ (coxeterAtS B' σ) (XcS n β D) (fuelS n β) Γ'').val = true) :
    (runOneS d B' σ (LinAlg.berk n (coxeterAtS B' σ)) (LinAlg.adjC n (coxeterAtS B' σ)).val β D
      (rp, rm, sg, ε, j)).val = true := by
  have hΓ0 : (DecideW.tupC fun a => Accel.normPosC (DecideW.rawO (LinAlg.berk n (coxeterAtS B' σ)) (SbS n β)
      (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm sg ε j) (simple a)).val =
      fun a => normPos ((sg : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t)
        (simple a) := by
    funext a; simp only [DecideW.tupC]; rw [← hO']; exact Accel.val_normPosC O' (simple a)
  unfold accelVS at hrun
  obtain ⟨p, hp, hp1⟩ := Option.map_eq_some_iff.1 hrun
  simp only [runOneS, val_bind]
  rw [hΓ0, ← hO']
  unfold accelRunS
  rw [hp]
  have : p.1.1 = Γ'' := by rw [hp1]
  simp only [this]; exact hcert

/-- **Completeness for connected wild type.** Let `IsSymz d B'` with `B'` connected, and
`mutateSeq ks B⁰ = relabel π B'` for a connected wild upper labelled `B⁰` with spectral data `sd`. Then
`decidePWS d B'` answers `true`. -/
theorem decidePWS_complete {d : Fin n → ℤ} {B' : Mat n} (hB' : IsSymz d B') (hconn' : IsConnected B')
    {B0 : Mat n} (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    (decidePWS d B').val = true := by
  obtain ⟨σ, hσmem, L, hS, -, hst, -⟩ := select_stageS hB' hconn' hup hconn hwild sd hks
  have h0 : IsSymz (d ∘ π) B0 := isSymz_of_mutateSeq hB' hks
  have hprod : ∏ i, d i = ∏ i, (d ∘ π) i := (Equiv.prod_comp π d).symm
  set β := maxAbs B' with hβdef
  set D := maxD d with hDdef
  have hβ : ∀ i j, |B' i j| ≤ β := fun i j => abs_le_maxAbs B' i j
  have hD : ∀ i, d i ≤ D := fun i => le_maxD d i
  have hD0 : ∀ i, (d ∘ π) i ≤ D := fun i => le_maxD d (π i)
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  -- `t = ρ^{1/(2n+1)}`
  set t : ℝ := sd.ρ ^ ((1 : ℝ) / (2 * n + 1 : ℕ)) with htdef
  have ht : 0 < t := Real.rpow_pos_of_pos hρ0 _
  have htq : t ^ (2 * n + 1) = sd.ρ := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have : (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  obtain ⟨rp, rm, σs, ε, j, hσs, hε, hj, hrun⟩ :=
    accel_cert_stageS h0 hup hconn hwild sd hB' hprod hS hβ hD hD0 ht htq
  obtain ⟨O', hO'⟩ := exists_oracleS sd hS.det hS.coxeter hβ ht htq rp rm hσs j (ε := ε)
  obtain ⟨Γ'', rest, hrunv, hcert⟩ := hrun O'
  have hone := runOneS_complete (d := d) (β := β) (D := D) O' hO' hrunv (hcert hst)
  simp only [decidePWS, val_bind, val_candidatesCS]
  refine (DecideW.val_anyL _ _).2 ⟨σ, hσmem, ?_⟩
  simp only [runSeedS, val_bind, LinAlg.val_berkC]
  exact (DecideW.val_anyL _ _).2 ⟨_, DecideW.mem_choices hσs hε hj, hone⟩

end QuiverMutation.SkewFinal
