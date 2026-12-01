import QuiverMutation.DecideFinal
import QuiverMutation.E2E.Wild

/-!
# E2E-LINN, part 4: mutation-acyclicity decided with the n⁵ descent (step level)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §1. The decision rule `YesN` is `decidePoly`'s with ACCEL-R replaced by the
batched witnessed descent of `LinN`, run in the input frame:

* components: the component of vertex `0` by `ConnYesN`, the rest recursively (as `Comp.decideCompC`);
* connected: `n = 0`, or the finite/affine decider `decideUnitC` accepts, or `WildYesN`;
* `WildYesN B'`: for the SELECT order `σ ∈ candidates B'` and some grid point `ch ∈ DecideW.choices n` (beacon
  `ψ = beaconN U ch`, `U = U(B', σ)`), some run of `GStep (U + Uᵀ) ψ (hminU n β ψ)` from `ginit (startU ψ)` halts
  within `NN n s = 4·10⁹ (n+1)¹⁰ (s+2)` counted steps and the certificate stage `DecideW.certStageC` accepts its
  final basis (`RunAcceptsN`). `β = betaW B'`, `s = size (maxAbs B')`.

Main results (standard axioms only, no hypotheses beyond skewness):
* **`yesN_iff`**: `YesN n B ↔ MutationAcyclic B` for every skew-symmetric `B`;
* **`wild_every_run`**: on a connected input mutation equivalent to a connected wild acyclic seed, at the SELECT
  order and some grid point, some run halts, and **every** run of the strategy makes at most `NN n s` counted steps
  and, once halted, passes the certificate stage (`EveryRunOK`). So any deterministic implementation of `GStep`
  (`E2E.gtrace`, `StepSpec`, `HaltSpec`) with the counted budget `NN n s` decides correctly.

Soundness uses only the certificate (`certStageC_sound`); completeness is `select_stage` + `wild_core` +
the doubling search of `decidePW_complete`.
-/

namespace QuiverMutation.E2E

open Matrix Kac DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The rule -/

/-- **The counted-step budget** `NN n s = 4·10⁹ (n+1)¹⁰ (s+2)`. -/
def NN (n s : ℕ) : ℕ := 4 * 10 ^ 9 * (n + 1) ^ 10 * (s + 2)

/-- The spectral radius read from `U`: the largest real root of the characteristic polynomial of
`Φ = reflProd (U + Uᵀ)`. -/
noncomputable def rhoU (U : Mat n) : ℝ :=
  sSup {x : ℝ | (Exact.realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))).IsRoot x}

/-- The grid step `t = ρ^{1/(2n+1)}`. -/
noncomputable def tU (U : Mat n) : ℝ := rhoU U ^ ((1 : ℝ) / (2 * n + 1 : ℕ))

/-- **The beacon at the grid point `ch = (r₊, r₋, sg, ε, j)`** (the functional of `DecideW.runOne`). -/
noncomputable def beaconN (U : Mat n) (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Fin n → ℝ :=
  (ch.2.2.1 : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ch.1 ch.2.1 ch.2.2.2.1 (2 * n + 1)
    ch.2.2.2.2 (tU U)

/-- **The run test**: some run of the strategy from the normalized standard basis halts within `N` counted steps,
and the certificate stage accepts the final basis. -/
def RunAcceptsN (U : Mat n) (β N : ℕ) (ψ : Fin n → ℝ) : Prop :=
  ∃ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) ∧ GRun (U + Uᵀ) ψ (hminU n β ψ) g T ∧
    GHalted (U + Uᵀ) ψ (hminU n β ψ) (g T) ∧ gcount (U + Uᵀ) ψ (hminU n β ψ) g T ≤ N ∧
    (certStageC U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) (g T).st).val = true

/-- **Every run is fine**: some run halts; every run makes at most `N` counted steps, and once halted the
certificate stage accepts its final basis. -/
def EveryRunOK (U : Mat n) (β N : ℕ) (ψ : Fin n → ℝ) : Prop :=
  (∃ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) ∧ GRun (U + Uᵀ) ψ (hminU n β ψ) g T ∧
      GHalted (U + Uᵀ) ψ (hminU n β ψ) (g T)) ∧
    ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminU n β ψ) g T →
      gcount (U + Uᵀ) ψ (hminU n β ψ) g T ≤ N ∧
        (GHalted (U + Uᵀ) ψ (hminU n β ψ) (g T) →
          (certStageC U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) (g T).st).val = true)

lemma EveryRunOK.runAccepts {U : Mat n} {β N : ℕ} {ψ : Fin n → ℝ} (h : EveryRunOK U β N ψ) :
    RunAcceptsN U β N ψ := by
  obtain ⟨⟨T, g, hg0, hrun, hhalt⟩, hall⟩ := h
  obtain ⟨hc, hcert⟩ := hall T g hg0 hrun
  exact ⟨T, g, hg0, hrun, hhalt, hc, hcert hhalt⟩

/-- **The wild branch**: at the SELECT order and some grid point, the run test passes. -/
def WildYesN (B' : Mat n) : Prop :=
  ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
    RunAcceptsN (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch)

/-- **The connected case**: empty, finite/affine (`decideUnitC`), or the wild branch. -/
def ConnYesN (B : Mat n) : Prop := n = 0 ∨ (decideUnitC B).val = true ∨ WildYesN B

/-- **The decision rule**: the component of vertex `0` by `ConnYesN`, the rest recursively. -/
def YesN : (n : ℕ) → Mat n → Prop
  | 0, _ => True
  | _ + 1, B => ConnYesN (Comp.subM B (Comp.closure B 0)) ∧ YesN _ (Comp.subM B (Comp.closure B 0)ᶜ)
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

/-! ### Soundness -/

/-- **Soundness of the wild branch** (only the certificate is used). -/
theorem wildYesN_sound {B' : Mat n} (hB' : IsSkew B') (h : WildYesN B') : MutationAcyclic B' := by
  obtain ⟨σ, -, ch, -, T, g, -, -, -, -, hc⟩ := h
  obtain ⟨c, hc'⟩ := certStageC_sound hc
  rw [transpose_sub_companionAt hB'] at hc'
  have h1 := Certificate.mutationAcyclic_of_check hc'
  have h2 := mutationAcyclic_relabel h1 σ.symm
  have e : relabel σ.symm (relabel σ B') = B' := by
    ext i j; simp [relabel_apply]
  rwa [e] at h2

/-! ### The budget -/

/-- The counted-step bound of `wild_core` is at most `NN n s` when `size β ≤ s + 1`. -/
lemma le_NN {β s c : ℕ} (hβs : Nat.size β ≤ s + 1)
    (hc : (c : ℝ) ≤ 3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 ((n : ℝ) * (Caps.BnC n β : ℝ)) + 1)) :
    c ≤ NN n s := by
  set N1 : ℝ := (n : ℝ) + 1 with hN1
  set S2 : ℝ := (s : ℝ) + 2 with hS2
  have hN1one : 1 ≤ N1 := by rw [hN1]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hS2one : 1 ≤ S2 := by rw [hS2]; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hP : N1 ≤ N1 ^ 5 := by
    calc N1 = N1 ^ 1 := (pow_one _).symm
      _ ≤ N1 ^ 5 := pow_le_pow_right₀ hN1one (by norm_num)
  have hP5 : 0 ≤ N1 ^ 5 := by positivity
  have hsizeB : (Nat.size (Caps.BnC n β) : ℝ) ≤ 103 * N1 ^ 5 * S2 := by
    have h1 := Caps.size_BnC n β
    have h2 : (Nat.size (Caps.BnC n β) : ℝ) ≤ 103 * ((n : ℝ) + 1) ^ 5 * ((Nat.size β : ℝ) + 1) := by
      exact_mod_cast h1
    have h3 : (Nat.size β : ℝ) + 1 ≤ S2 := by
      rw [hS2]; have : (Nat.size β : ℝ) ≤ s + 1 := by exact_mod_cast hβs
      linarith
    calc _ ≤ 103 * ((n : ℝ) + 1) ^ 5 * ((Nat.size β : ℝ) + 1) := h2
      _ ≤ 103 * N1 ^ 5 * S2 := by rw [← hN1]; gcongr
  have hlog : Real.logb 2 ((n : ℝ) * (Caps.BnC n β : ℝ)) ≤ n + 103 * N1 ^ 5 * S2 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · rw [hn0]; simp only [Nat.cast_zero, zero_mul, Real.logb_zero]; positivity
    rcases Nat.eq_zero_or_pos (Caps.BnC n β) with hb0 | hb0
    · rw [hb0]; simp only [Nat.cast_zero, mul_zero, Real.logb_zero]; positivity
    rw [Real.logb_mul (by exact_mod_cast hn0.ne') (by exact_mod_cast hb0.ne')]
    have h1 : Real.logb 2 (n : ℝ) ≤ n := by
      refine (logb_le_size n).trans ?_
      exact_mod_cast (Nat.size_le.2 Nat.lt_two_pow_self)
    have h2 := (logb_le_size (Caps.BnC n β)).trans hsizeB
    linarith
  have hX : Real.logb 2 ((n : ℝ) * (Caps.BnC n β : ℝ)) + 1 ≤ 104 * N1 ^ 5 * S2 := by
    have : N1 ≤ N1 ^ 5 * S2 := hP.trans (le_mul_of_one_le_right hP5 hS2one)
    have e : (n : ℝ) + 1 = N1 := rfl
    linarith
  have hn5 : (n : ℝ) ^ 5 ≤ N1 ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by rw [hN1]; linarith) 5
  have hY : 0 ≤ 104 * N1 ^ 5 * S2 := by positivity
  have hfin : (c : ℝ) ≤ (NN n s : ℝ) := by
    calc (c : ℝ) ≤ 3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 ((n : ℝ) * (Caps.BnC n β : ℝ)) + 1) := hc
      _ ≤ 3 * 10 ^ 7 * (n : ℝ) ^ 5 * (104 * N1 ^ 5 * S2) := by
          apply mul_le_mul_of_nonneg_left hX; positivity
      _ ≤ 3 * 10 ^ 7 * N1 ^ 5 * (104 * N1 ^ 5 * S2) := by
          apply mul_le_mul_of_nonneg_right _ hY
          exact mul_le_mul_of_nonneg_left hn5 (by norm_num)
      _ ≤ (NN n s : ℝ) := by
          rw [NN]; push_cast; rw [← hN1, ← hS2]
          have : 0 ≤ N1 ^ 10 * S2 := by positivity
          nlinarith [this]
  exact_mod_cast hfin

/-! ### The certificate stage on a chamber basis -/

/-- **The doubling search accepts a basis with the certificate facts** (the tail of `decidePW_complete`). -/
theorem certStage_of_facts {U : Mat n} (hU : IsUnitri U) (hn : 0 < n) {β : ℕ} {ρ : ℝ} (hρ1 : 1 < ρ)
    {lamP : Fin n → ℝ} (hpass : ∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ (lamP k)))
    {m0 : ℕ} (hm0le : m0 ≤ CertStage.mStar n β) (hm0thr : cC n β ^ n * ρ ^ 2 < ρ ^ (2 * m0))
    (hm0bd : ρ ^ m0 ≤ (Caps.LamN n β : ℝ) ^ 2 * (cCN n β : ℝ) ^ n) {Γ'' : Fin n → Vec n}
    (hf : CertFactsAlg U hU ρ (cC n β) (Caps.BnC n β) lamP Γ'') :
    (certStageC U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) Γ'').val = true := by
  obtain ⟨π', hG1', hG2', hRR', hEnt, hplus⟩ := hf
  obtain ⟨g, hg, hst⟩ := hpass
  have hC1 : (1 : ℝ) ≤ cC n β := by
    rw [cC_eq]
    have : 1 ≤ cCN n β := by
      unfold cCN cBN
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hm0pos : 1 ≤ m0 := by
    by_contra h0
    have h0' : m0 = 0 := by omega
    rw [h0', mul_zero, pow_zero] at hm0thr
    have h1 : (1 : ℝ) ≤ cC n β ^ n := one_le_pow₀ hC1
    have h2 : (1 : ℝ) < ρ ^ 2 := one_lt_pow₀ hρ1 (by norm_num)
    nlinarith
  have hex : ∃ i, m0 ≤ 2 ^ i := ⟨m0, (Nat.lt_two_pow_self).le⟩
  set i := Nat.find hex with hidef
  have hi1 : m0 ≤ 2 ^ i := Nat.find_spec hex
  have hile : i ≤ fuelW n β :=
    Nat.find_min' hex (hm0le.trans (Nat.lt_size_self _).le)
  have hi2 : 2 ^ i ≤ 2 * m0 := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; omega
    · have hmin : ¬ m0 ≤ 2 ^ (i - 1) := Nat.find_min hex (by omega)
      have e : 2 ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  have hthr : cC n β ^ n * ρ ^ 2 < ρ ^ (2 * 2 ^ i) :=
    lt_of_lt_of_le hm0thr (pow_le_pow_right₀ hρ1.le (by omega))
  obtain ⟨g', hg', hne, hsc, hst'⟩ := hplus ⟨g, hg, hst⟩ (2 ^ i) hthr
  have hρm0 : ρ ^ (2 * m0) ≤ ((Caps.LamN n β : ℝ) ^ 2 * (cCN n β : ℝ) ^ n) ^ 2 := by
    rw [pow_mul', sq]
    have h0 : 0 ≤ ρ ^ m0 := by positivity
    nlinarith [hm0bd]
  have hcaps : ∀ i' ≤ i, ∀ a b, |((colMat (Γ'' ∘ π'))⁻¹ * coxPow hU ((2 ^ i' : ℕ) : ℤ)) a b| ≤
      (capW n β : ℤ) := by
    intro i' hi' a b
    rw [mul_apply_eq_mulVec_simple]
    have h := hEnt ((2 ^ i' : ℕ) : ℤ) b a
    rw [Int.natAbs_natCast] at h
    have hpow : ρ ^ (2 ^ i') ≤ ρ ^ (2 * m0) :=
      pow_le_pow_right₀ hρ1.le ((Nat.pow_le_pow_right (by norm_num) hi').trans hi2)
    have hB0 : (0 : ℝ) ≤ Caps.BnC n β := Nat.cast_nonneg _
    have : |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU ((2 ^ i' : ℕ) : ℤ) *ᵥ simple b)) a : ℤ) : ℝ)| ≤
        (capW n β : ℝ) := by
      unfold capW bnW; push_cast
      calc _ ≤ ρ ^ 2 ^ i' * (Caps.BnC n β : ℝ) := h
        _ ≤ ((Caps.LamN n β : ℝ) ^ 2 * (cCN n β : ℝ) ^ n) ^ 2 * Caps.BnC n β := by
            gcongr; exact hpow.trans hρm0
    exact_mod_cast this
  exact certStageC_complete hU hG1' hG2' hRR' hile hcaps hg' hne hsc hst'

/-! ### The spectral radius read from `U` -/

lemma rhoU_eq {B0 L U : Mat n} (sd : SpectralData B0) (hgram : Lᵀ * companion B0 * L = U) (hU : IsUnitri U)
    (hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple) : rhoU U = sd.ρ := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨-, -, hroot, hdom, -⟩ := seed_oracle_inputs sd hgram hU hcox (q := 1) one_pos (pow_one _)
  apply IsGreatest.csSup_eq
  refine ⟨hroot, fun x hx => ?_⟩
  have h0 : Polynomial.aeval (x : ℂ) (Exact.realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))) = 0 := by
    have e := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x
      (Exact.realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple)))
    rw [show (algebraMap ℝ ℂ) x = (x : ℂ) from rfl] at e
    rw [e, hx.eq_zero, map_zero]
  simpa using hdom (x : ℂ) h0

/-! ### Completeness -/

/-- **Every run is fine on wild YES inputs.** If `B'` is skew, connected and mutation equivalent to a connected
wild acyclic seed, then at the SELECT order `σ ∈ candidates B'` and some grid point `ch ∈ choices n`: some run
of the strategy halts, and every run makes at most `NN n s` counted steps and, once halted, passes the certificate
stage. -/
theorem wild_every_run {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) := by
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
  obtain ⟨⟨m0, hm0le, hm0thr, hm0bd⟩, rp, rm, sg, ε, j, hsg, hε, hj, hp0, hfacts, hall⟩ :=
    wild_core hskew hup hconn hwild sd ⟨0, hn⟩ hgram hU hcox hroots hgen ht htq hβ
  have hψ : beaconN U (rp, rm, sg, ε, j) =
      (sg : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t := by
    simp only [beaconN, htU]
  refine ⟨σ, hσmem, (rp, rm, sg, ε, j), mem_choices hsg hε hj, ?_⟩
  rw [hψ]
  refine ⟨hfacts, fun T g hg0 hrun => ?_⟩
  obtain ⟨hc, hcert⟩ := hall T g hg0 hrun
  refine ⟨le_NN (size_betaW_le B') hc, fun hhalt => ?_⟩
  exact certStage_of_facts hU hn hρ1 (hpass rp hp0) hm0le hm0thr hm0bd (hcert hhalt)

/-- **Completeness of the wild branch.** -/
theorem wildYesN_complete {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') : WildYesN B' := by
  obtain ⟨σ, hσ, ch, hch, h⟩ := wild_every_run hB' hconn' hskew hup hconn hwild hks
  exact ⟨σ, hσ, ch, hch, h.runAccepts⟩

/-! ### The decision -/

/-- **The connected case.** -/
theorem connYesN_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) : ConnYesN B ↔ MutationAcyclic B := by
  constructor
  · rintro (hn | hu | hw)
    · subst hn; exact ⟨[], 1, fun i => i.elim0⟩
    · exact decideUnitC_sound B hB hu
    · exact wildYesN_sound hB hw
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB h
    obtain ⟨ks', π', heq⟩ := hmut
    have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn heq
    by_cases hpsd : IsPSD (cartan Q0)
    · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
      exact Or.inr (Or.inl (decideUnitC_complete B hB C))
    · have hwild := isWild_of_not_psd Q0 hQs hQup hQconn hpsd
      exact Or.inr (Or.inr (wildYesN_complete hB hconn hQs hQup hQconn hwild hks))

/-- **The interface for implementations**: on a connected mutation-acyclic input rejected by the finite/affine
decider, at the SELECT order and some grid point, every run of the strategy is within the budget `NN n s` and
certifies once halted (and some run halts). -/
theorem every_run_of_yes {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) := by
  have hn : n ≠ 0 := hn0.ne'
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB' h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn' heq
  by_cases hpsd : IsPSD (cartan Q0)
  · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
    exact absurd (decideUnitC_complete B' hB' C) (by simp [hu])
  · exact wild_every_run hB' hconn' hQs hQup hQconn (isWild_of_not_psd Q0 hQs hQup hQconn hpsd) hks

/-- **Mutation-acyclicity is decided by the n⁵ descent.** For every skew-symmetric integer matrix `B`, the rule
`YesN` (components; finite/affine decider; SELECT order, grid beacon, a halting run of the batched witnessed
descent `GStep` in the input frame within `NN n s` counted steps, certificate stage) holds iff `B` is
mutation-acyclic. -/
theorem yesN_iff : ∀ (n : ℕ) (B : Mat n), IsSkew B → (YesN n B ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [YesN]
    exact iff_of_true trivial ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [YesN, connYesN_iff (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _),
      Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

end QuiverMutation.E2E
