import QuiverMutation.E2E.A_Wild
import QuiverMutation.E2E.A_StepJ

/-!
# E2E (A): the Euclidean quotients along the input-frame runs (`GDivOK`)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A) status, item 3(a). `val_jumpC` (`A_StepJ.lean`) needs
`GDivOK (U + Uᵀ) ψ E c.st`: the Euclidean quotient `k = ⌊ψ(x)/ψ(y − x)⌋` of every positive pair `(x, y)` of the
Euclidean branch lies in `[0, 2E+1]`. This is the input-frame copy of ACCEL-R's `Accel.divOK_of_entries`:

* after the frame change `L`, the remainder `x − k(y − x)` is a positive root of height `≤ ψ(x)`
  (`Accel.euclid_root` in the target frame, `Transport.divK_tr`);
* so it lies in the chamber cone `P ℕⁿ` (`P = L⁻¹ w₀`) with height `≤ hminU · DW`, and its entries are at most
  `E = n! · DW^n` (`cone_coord_bound`; `frame_entry`), like those of `x`;
* `k · (y − x)_l = x_l − r_l` with `(y − x)_l ≠ 0` gives `k ≤ 2E` (`gdiv_of_caps`).

`GDivOK` is not a consequence of `RunsValid` alone (the remainder is not a run state), so the facts are exported
as the structure `RunsDiv` (`RunsValid` plus the field **`RunsDiv.gdivok`**), with the frame theorem
`gdivok_of_frame` and the copies `wild_core_div`, `wild_every_run_div`, **`every_run_of_yes''`**
(`every_run_of_yes'` with `RunsDiv` in place of `RunsValid`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- **The facts along the input-frame runs, with the Euclidean quotients in range**: `RunsValid` and, for every
state of every run from `ginit (startU ψ)`, `GDivOK` at `E = n! · DW^n` (the entry cap of `RunsValid.entry_cap`). -/
structure RunsDiv (U : Mat n) (β : ℕ) (ψ : Fin n → ℝ) : Prop extends RunsValid U β ψ where
  gdivok : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminU n β ψ) g T →
    ∀ t ≤ T, GDivOK (U + Uᵀ) ψ (n.factorial * DW n β ^ n) (g t).st

/-- **The quotient bound from entry caps** (the arithmetic of `Accel.divOK_of_entries`): if `x` and the remainder
`x − k(y − x)` have entries `≤ E` and `y ≠ x`, then `|k| ≤ 2E`. -/
lemma gdiv_of_caps {E : ℕ} {x y : Vec n} {k : ℤ} (hne : y - x ≠ 0) (hx : ∀ a, |x a| ≤ (E : ℤ))
    (hr : ∀ a, |(x - k • (y - x)) a| ≤ (E : ℤ)) : |k| ≤ 2 * E := by
  obtain ⟨l, hl⟩ : ∃ l, (y - x) l ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hkl : |k * (y - x) l| ≤ 2 * E := by
    have : k * (y - x) l = x l - (x - k • (y - x)) l := by simp
    rw [this]
    calc |x l - (x - k • (y - x)) l| ≤ |x l| + |(x - k • (y - x)) l| := abs_sub _ _
      _ ≤ E + E := add_le_add (hx l) (hr l)
      _ = 2 * E := by ring
  have hl1 : 1 ≤ |(y - x) l| := Int.one_le_abs hl
  rw [abs_mul] at hkl
  nlinarith [abs_nonneg k]

section Frame

variable {B L U w0 : Mat n} {φt ψ : Fin n → ℝ}

/-- **Entry caps for the positive roots of the target frame**: every `x` with `L x` a positive root and
`ψ(x) ≤ hminU · DW` lies in the chamber cone `(L⁻¹ w₀) ℕⁿ` and has entries `≤ n! · DW^n` (`cone_coord_bound`). -/
theorem frame_entry {β : ℕ} (hs : Lin28.Setting B φt w0 (hminU n β ψ)) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v))
    (hdetL : IsUnit L.det) (hd0 : DInv B φt (tr L (startU ψ))) {x : Vec n} (hx : L *ᵥ x ∈ PosSys B φt)
    (hxH : ev ψ x ≤ hminU n β ψ * (DW n β : ℝ)) (a : Fin n) :
    |x a| ≤ (n.factorial * DW n β ^ n : ℕ) := by
  obtain ⟨hD, hSeq⟩ := hminU_facts (β := β) hs.hm
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLL' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  have hstart : ∀ k, |ev ψ (simple k)| ≤ hminU n β ψ * (DW n β : ℝ) := fun k => by
    rw [← hSeq]
    exact Finset.single_le_sum (f := fun a => |ev ψ (simple a)|) (fun a _ => abs_nonneg _) (Finset.mem_univ k)
  -- the cone of the chamber, in run coordinates
  have hconeL : ∀ x : Vec n, L *ᵥ x ∈ PosSys B φt → ∃ c : Vec n, (∀ k, 0 ≤ c k) ∧ x = (L⁻¹ * w0) *ᵥ c := by
    intro x hx
    rw [hs.pos] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    refine ⟨u, hu.2, ?_⟩
    have := congrArg (L⁻¹ *ᵥ ·) hxu
    simpa only [mulVec_mulVec, hLL', one_mulVec] using this
  have hM : ∀ a, ∃ c : Vec n, (∀ k, 0 ≤ c k) ∧ wU ψ a • simple a = (L⁻¹ * w0) *ᵥ c := fun a => by
    refine hconeL _ ?_
    rw [← startU_apply]
    exact hd0.pos a
  choose M hM0 hMc using hM
  have hπ : ∀ k, hminU n β ψ ≤ ev ψ ((L⁻¹ * w0) *ᵥ simple k) := fun k => by
    rw [hfn, mulVec_mulVec, ← Matrix.mul_assoc, hLL, Matrix.one_mul]
    refine hs.hle _ ?_
    rw [hs.pos]
    exact ⟨simple k, posRoot_simple k, rfl⟩
  obtain ⟨c, hc0, hxc⟩ := hconeL x hx
  exact cone_coord_bound (M := fun a k => M a k) (wU_sign ψ) (fun a => (hMc a).symm) (fun a k => hM0 a k)
    hs.hm hπ (fun a => by rw [ev_wU_smul]; exact hstart a) hc0 hxc hxH le_rfl le_rfl a

/-- **`GDivOK` along the input-frame runs, from the frame data** (the input-frame copy of
`Accel.divOK_of_entries`): at `E = n! · DW^n`, every state of every run from `ginit (startU ψ)` has its Euclidean
quotients in `[0, 2E+1]`. -/
theorem gdivok_of_frame {β : ℕ} (hs : Lin28.Setting B φt w0 (hminU n β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ))) (T : ℕ) (g : ℕ → GCfg n) (hg0 : g 0 = ginit (startU ψ))
    (hrun : GRun (U + Uᵀ) ψ (hminU n β ψ) g T) :
    ∀ t ≤ T, GDivOK (U + Uᵀ) ψ (n.factorial * DW n β ^ n) (g t).st := by
  intro t ht i j hij hpos hlt hd
  obtain ⟨hD, hSeq⟩ := hminU_facts (β := β) hs.hm
  have hstart : ∀ k, |ev ψ (simple k)| ≤ hminU n β ψ * (DW n β : ℝ) := fun k => by
    rw [← hSeq]
    exact Finset.single_le_sum (f := fun a => |ev ψ (simple a)|) (fun a _ => abs_nonneg _) (Finset.mem_univ k)
  obtain ⟨hv, hht⟩ := frame_runs hs hgramC hfn hdetL hd0 hg0 hrun t ht
  have hbil : ∀ x z : Vec n, bil (cartan B) (L *ᵥ x) (L *ᵥ z) = bil (U + Uᵀ) x z := bil_tr hgramC
  set x := (g t).st i with hxdef
  set y := (g t).st j with hydef
  let Γ : Accel.St B φt := ⟨(trC L (g t)).st, hv⟩
  have hΓi : Γ.1 i = L *ᵥ x := rfl
  have hΓj : Γ.1 j = L *ᵥ y := rfl
  have hpp : PosPair B φt Γ.1 i j := by
    refine ⟨hij, ?_, ?_⟩
    · rw [hΓi, hΓj, hbil]; exact hpos
    · rw [hΓi, hΓj, ← hfn, ← hfn]; exact hlt
  have hd' : bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 ∧ ev φt (Γ.1 j) < 2 * ev φt (Γ.1 i) := by
    rw [hΓi, hΓj, hbil, ← hfn, ← hfn]; exact hd
  obtain ⟨hmem, hle, hk0⟩ := euclid_root hs.skew hs.gen Γ hpp hd'
  have hk : divK φt (Γ.1 i) (Γ.1 j) = divK ψ x y := by rw [hΓi, hΓj]; exact divK_tr hfn x y
  rw [hk] at hmem hle hk0
  set k := divK ψ x y with hkdef
  have hLr : Γ.1 i - k • (Γ.1 j - Γ.1 i) = L *ᵥ (x - k • (y - x)) := by
    rw [hΓi, hΓj, mulVec_sub, mulVec_smul, mulVec_sub]
  rw [hLr] at hmem hle
  rw [← hfn, hΓi, ← hfn] at hle
  have hxH : ev ψ x ≤ hminU n β ψ * (DW n β : ℝ) := (hht i).trans (hstart i)
  have hxpos : L *ᵥ x ∈ PosSys B φt := hv.pos i
  have hcx := frame_entry hs hfn hdetL hd0 hxpos hxH
  have hcr := frame_entry hs hfn hdetL hd0 hmem (hle.trans hxH)
  have hne : y - x ≠ 0 := by
    intro h0
    have hxy : Γ.1 i ≠ Γ.1 j := ne_of_unimod hv.unimod hij
    rw [hΓi, hΓj, (sub_eq_zero.1 h0)] at hxy
    exact hxy rfl
  have hkb := gdiv_of_caps hne hcx hcr
  rw [abs_of_nonneg hk0] at hkb
  refine ⟨hk0, ?_⟩
  push_cast at hkb ⊢
  omega

/-- **`RunsDiv` from the frame data** (`runsValid_of_frame` and `gdivok_of_frame`). -/
theorem runsDiv_of_frame {β : ℕ} (hs : Lin28.Setting B φt w0 (hminU n β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ))) : RunsDiv U β ψ :=
  { runsValid_of_frame hs hgramC hfn hdetL hd0 with
    gdivok := fun T g hg0 hrun => gdivok_of_frame hs hgramC hfn hdetL hd0 T g hg0 hrun }

end Frame

/-! ### `wild_core` with the run facts and the quotients -/

/-- **`E2E.wild_core` with the facts along the runs and the quotients in range** (`wild_core_valid` with
`RunsDiv`). -/
theorem wild_core_div {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    (∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 ≤ (Caps.LamN n βin : ℝ) ^ 2 * (cCN n βin : ℝ) ^ n) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0) ∧
      WildRunFacts U hU βin sd.ρ (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k)
        (psiAt U rp rm σ ε j t) ∧
      RunsDiv U βin (psiAt U rp rm σ ε j t) := by
  have hn : 1 ≤ n := pos_of_spectralData sd
  obtain ⟨hsmall, rp, rm, σ, ε, j, hσ, hε, hj, hp0, w0, φt, hs, hfn, hd0, hcert⟩ :=
    wild_frame hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  obtain ⟨hgramC, hdetL⟩ := frame_change hskew hup hgram hU
  exact ⟨hsmall, rp, rm, σ, ε, j, hσ, hε, hj, hp0,
    wildRunFacts_of_frame hU hn hs hgramC hfn hdetL hd0 hcert, runsDiv_of_frame hs hgramC hfn hdetL hd0⟩

/-! ### Every run on YES inputs -/

/-- **`E2E.wild_every_run` with the facts along the runs and the quotients in range.** -/
theorem wild_every_run_div {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) ∧
      RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) := by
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
  refine ⟨σ, hσmem, (rp, rm, sg, ε, j), mem_choices hsg hε hj, ?_⟩
  rw [hψ]
  refine ⟨⟨hfacts, fun T g hg0 hrun => ?_⟩, hvalid⟩
  obtain ⟨hc, hcert⟩ := hall T g hg0 hrun
  refine ⟨le_NN (size_betaW_le B') hc, fun hhalt => ?_⟩
  exact certStage_of_facts hU hn hρ1 (hpass rp hp0) hm0le hm0thr hm0bd (hcert hhalt)

/-- **The interface for implementations, with validity along the runs and the Euclidean quotients in range**:
the conclusion of `every_run_of_yes'` with `RunsDiv` (= `RunsValid` plus `RunsDiv.gdivok`: `GDivOK (U + Uᵀ) ψ
(n! · DW^n) (g t).st` for every state of every run from `ginit (startU ψ)`). -/
theorem every_run_of_yes'' {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) ∧
      RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) := by
  have hn : n ≠ 0 := hn0.ne'
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB' h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn' heq
  by_cases hpsd : IsPSD (cartan Q0)
  · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
    exact absurd (decideUnitC_complete B' hB' C) (by simp [hu])
  · exact wild_every_run_div hB' hconn' hQs hQup hQconn (isWild_of_not_psd Q0 hQs hQup hQconn hpsd) hks

end QuiverMutation.E2E.A
