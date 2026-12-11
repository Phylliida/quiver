import QuiverMutation.SkewUG.AccelUGS

/-!
# Termination of the symmetrizable ACCEL-R with honest reductions (SKEWAFF3)

Symmetrizable version of `AccelUG.accel_exists_ug`: from every valid state a call on any index set has a complete
run of `sysUGS` whose reductions modulo `r` vectors use at most `ubdS r B` PSD macros. Termination is by the measure
`measS Γ = Σ_i #{β ∈ P_φ : h(β) ≤ h(γ_i)}`, which every step lowers.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n} {φ : Fin n → ℝ}

/-- `#{β ∈ P_φ : h(β) ≤ t}`. -/
noncomputable def cntS (B : Mat n) (φ : Fin n → ℝ) (t : ℝ) : ℕ := {v | v ∈ PosSys B φ ∧ ev φ v ≤ t}.ncard

/-- The measure of a state. -/
noncomputable def measS (Γ : StS d B φ) : ℕ := ∑ i, cntS B φ (ev φ (Γ.1 i))

section Meas

variable {w0 : Mat n} (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)
include hw0 hP

lemma cntS_mono {t t' : ℝ} (hle : t ≤ t') : cntS B φ t ≤ cntS B φ t' :=
  Set.ncard_le_ncard (fun _ hv => ⟨hv.1, hv.2.trans hle⟩) (finite_belowS hw0 hP t')

lemma cntS_lt {x : Vec n} (hx : x ∈ PosSys B φ) {t : ℝ} (hlt : t < ev φ x) : cntS B φ t < cntS B φ (ev φ x) := by
  refine Set.ncard_lt_ncard ⟨fun v hv => ⟨hv.1, hv.2.trans hlt.le⟩, fun hsub => ?_⟩ (finite_belowS hw0 hP _)
  have := (hsub ⟨hx, le_rfl⟩).2; linarith

lemma measS_le {Γ Γ' : StS d B φ} (hle : ∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k)) : measS Γ' ≤ measS Γ :=
  Finset.sum_le_sum fun k _ => cntS_mono hw0 hP (hle k)

lemma measS_lt {Γ Γ' : StS d B φ} (hle : ∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k)) {k : Fin n}
    (hk : ev φ (Γ'.1 k) < ev φ (Γ.1 k)) : measS Γ' < measS Γ :=
  Finset.sum_lt_sum (fun k _ => cntS_mono hw0 hP (hle k)) ⟨k, Finset.mem_univ _, cntS_lt hw0 hP (Γ.2.pos k) hk⟩

end Meas

/-- A firing play changes only `y` and lowers its height. -/
lemma play_frameS {S : Finset (Fin n)} {y : Fin n} {L : ℕ} {g : ℕ → StS d B φ}
    (hplay : ∀ t < L, FireS d B φ S y (g t) (g (t + 1))) :
    ∀ t, t ≤ L → (∀ k, k ≠ y → (g t).1 k = (g 0).1 k) ∧ ev φ ((g t).1 y) ≤ ev φ ((g 0).1 y) ∧
      (0 < t → ev φ ((g t).1 y) < ev φ ((g 0).1 y)) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨fun _ _ => rfl, le_rfl, fun h => absurd h (lt_irrefl 0)⟩
  | succ t ih =>
    intro ht
    obtain ⟨f1, f2⟩ := fireS_frame (hplay t (by omega))
    obtain ⟨g1, g2, -⟩ := ih (by omega)
    exact ⟨fun k hk => (f1 k hk).trans (g1 k hk), f2.le.trans g2, fun _ => f2.trans_le g2⟩

section Term

variable (h : IsSymz d B) (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn)
include h hgen hw0 hP hm hmle hBn

/-- **The symmetrizable ACCEL-R terminates with honest reductions.** -/
theorem accel_exists_ugS :
    ∀ (I : Finset (Fin n)) (Γ : StS d B φ), (∀ i, ev φ (Γ.1 i) ≤ H0) →
      ∃ (Γ' : StS d B φ) (c t e : ℕ) (s : Bool),
        Accel.Call (sysUGS d B φ) (fun r => ubdS r Bn) I Γ Γ' c t e s ∧ (Γ' = Γ ∨ measS Γ' < measS Γ) := by
  intro I
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ m ihI =>
  intro Γ
  induction hN : measS Γ using Nat.strong_induction_on generalizing Γ with
  | _ N ihN =>
  intro hH
  by_cases hpos : (sysS d B φ).pos I Γ
  swap
  · exact ⟨Γ, 0, 0, 0, false, .done hpos, Or.inl rfl⟩
  by_cases hth : (sysS d B φ).hasThick I Γ
  · obtain ⟨i, hi, j, hj, Γ1, hTM⟩ := hth
    have hthick : (sysS d B φ).thick I Γ Γ1 := ⟨i, hi, j, hj, hTM⟩
    obtain ⟨hij, -, hR, -, hprod⟩ := hTM
    obtain ⟨-, -, hle1⟩ := R2.props h hgen hij hR Γ.2
    have hlt1 : measS Γ1 < measS Γ := by
      by_cases hs : ev φ (Γ1.1 j) < ev φ (Γ.1 j)
      · exact measS_lt hw0 hP hle1 hs
      · have hs' : ev φ (Γ1.1 i) < ev φ (Γ.1 i) := by
          by_contra hc
          have e1 : ev φ (Γ1.1 i) = ev φ (Γ.1 i) := le_antisymm (hle1 i) (not_lt.1 hc)
          have e2 : ev φ (Γ1.1 j) = ev φ (Γ.1 j) := le_antisymm (hle1 j) (not_lt.1 hs)
          rw [e1, e2] at hprod
          have := mul_pos (Γ.2.pos i).2 (Γ.2.pos j).2
          linarith
        exact measS_lt hw0 hP hle1 hs'
    obtain ⟨Γ', c, t, e, s, hrun, -⟩ := ihN _ (hN ▸ hlt1) Γ1 rfl (fun k => (hle1 k).trans (hH k))
    refine ⟨Γ', c + 1, t + 1, e, false, .thick hthick hrun, Or.inr ?_⟩
    exact lt_of_le_of_lt (measS_le hw0 hP (callS_frame h hgen (call_mapS hrun)).2) (hN ▸ hlt1)
  · -- an episode
    have hIne : I.Nonempty := by obtain ⟨i, hi, -⟩ := hpos; exact ⟨i, hi⟩
    obtain ⟨y, hy, htop⟩ := Finset.exists_max_image I (fun k => ev φ (Γ.1 k)) hIne
    have hcard : 2 ≤ I.card := by
      obtain ⟨i, hi, j, hj, hij, -⟩ := hpos
      exact Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
    have hlt : (I.erase y).card < m := by rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨Γ1, c1, t1, d1, s1, hsub, hprog⟩ := ihI _ hlt (I.erase y) rfl Γ hH
    obtain ⟨hfr1, hle1⟩ := callS_frame h hgen (call_mapS hsub)
    have hH1 : ∀ k, ev φ (Γ1.1 k) ≤ H0 := fun k => (hle1 k).trans (hH k)
    have hyS : y ∉ I.erase y := Finset.notMem_erase y I
    have hdone := (call_mapS hsub).end_done
    have hSnp : ∀ σ ∈ I.erase y, ∀ τ ∈ I.erase y, σ ≠ τ →
        bil (symz d B) (Γ1.1 σ) (Γ1.1 τ) ≤ 0 := by
      intro σ hσ τ hτ hστ
      by_contra hc; push Not at hc
      exact hdone ⟨σ, hσ, τ, hτ, hστ, hc⟩
    obtain ⟨Lp, g, hg0, hplay, hT, kr, hks, hkr⟩ :=
      red_ugS h hgen hm hmle Γ1 (I.erase y) y hyS hSnp ((hH1 y).trans hBn)
    have hgfr := play_frameS hplay
    set Γ2 := g Lp
    have hle2 : ∀ k, ev φ (Γ2.1 k) ≤ ev φ (Γ1.1 k) := fun k => by
      obtain ⟨f1, f2, -⟩ := hgfr Lp le_rfl
      rw [hg0] at f1 f2
      by_cases hk : k = y
      · subst hk; exact f2
      · rw [f1 k hk]
    have hH2 : ∀ k, ev φ (Γ2.1 k) ≤ H0 := fun k => (hle2 k).trans (hH1 k)
    have hred : (sysUGS d B φ).red (I.erase y) y Γ1 Γ2 kr := ⟨hks, hT⟩
    have hkk : kr ≤ ubdS (I.card - 1) Bn := by rwa [Finset.card_erase_of_mem hy] at hkr
    -- progress
    have hprog2 : measS Γ2 < measS Γ := by
      rcases hprog with he | hlt1
      · by_cases hL : Lp = 0
        · exfalso
          have hΓ2 : Γ2 = Γ := by simp only [Γ2, hL, hg0, he]
          have hT' : TPosS d B φ (I.erase y) y Γ := by rw [← hΓ2]; exact hT
          rw [he] at hdone
          obtain ⟨σ0, hσ0, hpσ0⟩ : ∃ σ ∈ I.erase y, 0 < bil (symz d B) (Γ.1 σ) (Γ.1 y) := by
            obtain ⟨i, hi, j, hj, hij, hp⟩ := hpos
            by_cases hiy : i = y
            · subst hiy
              exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, by rw [bil_symz_comm h]; exact hp⟩
            by_cases hjy : j = y
            · subst hjy; exact ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, hp⟩
            exact absurd ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, j, Finset.mem_erase.2 ⟨hjy, hj⟩, hij, hp⟩ hdone
          rcases hT' with hall | ⟨σ, hσ, hpσ, hge⟩
          · have := hall σ0 hσ0
            rw [cpS_nonpos_iff h (Γ.2.pos σ0).1] at this
            exact absurd hpσ0 (not_lt.2 this)
          have hσy : σ ≠ y := (Finset.mem_erase.1 hσ).1
          have hσI : σ ∈ I := (Finset.mem_erase.1 hσ).2
          have hpb : 0 < bil (symz d B) (Γ.1 σ) (Γ.1 y) := (cpS_pos_iff h (Γ.2.pos σ).1 _).1 hpσ
          have hnt' : ¬ ∃ Γ' : StS d B φ, ThickMove d B φ σ y Γ.1 Γ'.1 :=
            fun hc => hth ⟨σ, hσI, y, hy, hc⟩
          have := (no_thick_pair h hgen hw0 hP hσy hpb hnt' (htop σ hσI)).2
          linarith
        · have h1 := (hgfr Lp le_rfl).2.2 (by omega)
          rw [hg0, he] at h1
          rw [he] at hle2
          exact measS_lt hw0 hP hle2 h1
      · exact lt_of_le_of_lt (measS_le hw0 hP hle2) hlt1
    obtain ⟨Γ3, c2, t2, d2, s2, hrest, -⟩ := ihN _ (hN ▸ hprog2) Γ2 rfl hH2
    refine ⟨Γ3, c1 + kr + c2, t1 + t2, d1 + d2 + if s2 then 1 else 0, true,
      .episode hpos hth htop hy hcard hsub hred (by simpa using hkk) hrest, Or.inr ?_⟩
    exact lt_of_le_of_lt (measS_le hw0 hP (callS_frame h hgen (call_mapS hrest)).2) (hN ▸ hprog2)

end Term

end QuiverMutation.SkewUG.AccS
