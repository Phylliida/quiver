import QuiverMutation.E2E.A_N6Rows
import QuiverMutation.E2E.A_XBase

/-!
# E2E (A10): the facts along the runs at the budget of Theorem X′

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). The run facts of `A_Wild` (`RunsValid`), `A_Div` (`RunsDiv`) and
`A_TwoDecide` (`wildRunFacts_chamber`) with the height floor `hminX β ψ = (Σ_a |ψ(e_a)|) / DX n β`
(`DX n β = n · 2^{XN n β}`, `A_XBase.lean`) in place of `hminU n β ψ` (`DW n β = n · BnC n β`): the proofs are the old
ones (copied, they only use `0 < DX` and `Σ_a |ψ(e_a)| = hminX · DX`), with

* the bit budget `XX n β = size (DX n β) + 1` and the entry cap `EX n β = n! · DX^n`;
* `RunsValidX`, `RunsValidX.entry_cap`, `runsValidX_of_frame`, `RunsDivX`, `frame_entryX`, `gdivok_of_frameX`,
  `runsDivX_of_frame`, `wildRunFactsX_chamber` (counted steps `≤ 3·10⁷ n⁵ (log₂ DX + 1)`);
* `NNX n β = 3·10⁷ n⁵ (XN n β + n + 1)` bounds that count (`le_NNX`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The bit budget of Theorem X′: start heights are `≤ hminX · 2^XX`. -/
def XX (n β : ℕ) : ℕ := Nat.size (DX n β) + 1

/-- The entry cap of Theorem X′, `n! · DX^n`. -/
def EX (n β : ℕ) : ℕ := n.factorial * DX n β ^ n

lemma hminX_eq' (β : ℕ) (ψ : Fin n → ℝ) : hminX β ψ = ev ψ (wU ψ) / (DX n β : ℝ) := by
  rw [hminX_eq, ev_wU]

/-- If the height floor is positive, the denominator is positive and the start heights sum to `hminX · DX`. -/
lemma hminX_facts {β : ℕ} {ψ : Fin n → ℝ} (hm : 0 < hminX β ψ) :
    0 < DX n β ∧ ∑ a, |ev ψ (simple a)| = hminX β ψ * (DX n β : ℝ) := by
  have hD : (DX n β : ℝ) ≠ 0 := by
    intro h0
    rw [hminX_eq, h0, div_zero] at hm
    exact lt_irrefl _ hm
  refine ⟨Nat.pos_of_ne_zero (by exact_mod_cast hD), ?_⟩
  rw [hminX_eq, div_mul_cancel₀ _ hD]

/-- **The facts along the input-frame runs at the budget of Theorem X′.** -/
structure RunsValidX (U : Mat n) (β : ℕ) (ψ : Fin n → ℝ) : Prop where
  jhyp : JHyp (U + Uᵀ) ψ (hminX β ψ) (DX n β) (wU ψ)
  inv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminX β ψ) g T →
    Inv (U + Uᵀ) ψ (hminX β ψ) (XX n β) (g T)
  cone : ∃ P M : Mat n, (∀ a, P *ᵥ (fun k => M a k) = wU ψ a • simple a) ∧ (∀ a k, 0 ≤ M a k) ∧
    (∀ k, hminX β ψ ≤ ev ψ (P *ᵥ simple k)) ∧
    (∀ a, ev ψ (wU ψ a • simple a) ≤ hminX β ψ * (DX n β : ℝ)) ∧
    ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminX β ψ) g T →
      ∀ i, (∃ c : Vec n, (∀ k, 0 ≤ c k) ∧ (g T).st i = P *ᵥ c) ∧
        ev ψ ((g T).st i) ≤ hminX β ψ * (DX n β : ℝ)


/-- `Inv` at every state of a run (not only the end). -/
lemma RunsValidX.inv_all {U : Mat n} {β : ℕ} {ψ : Fin n → ℝ} (h : RunsValidX U β ψ) {T : ℕ} {g : ℕ → GCfg n}
    (hg0 : g 0 = ginit (startU ψ)) (hrun : GRun (U + Uᵀ) ψ (hminX β ψ) g T) {t : ℕ} (ht : t ≤ T) :
    Inv (U + Uᵀ) ψ (hminX β ψ) (XX n β) (g t) :=
  h.inv t g hg0 (grun_mono hrun ht)

/-- **Entry caps along the runs**: every coordinate of every vector of every run state is at most
`n! · DW^n` in absolute value (`tuple_coord_bound` with `B = DX n β`). -/
theorem RunsValidX.entry_cap {U : Mat n} {β : ℕ} {ψ : Fin n → ℝ} (h : RunsValidX U β ψ) {T : ℕ}
    {g : ℕ → GCfg n} (hg0 : g 0 = ginit (startU ψ)) (hrun : GRun (U + Uᵀ) ψ (hminX β ψ) g T) (i a : Fin n) :
    |(g T).st i a| ≤ (n.factorial * DX n β ^ n : ℕ) := by
  obtain ⟨P, M, hcol, hM0, hπ, hH0, hall⟩ := h.cone
  exact tuple_coord_bound (wU_sign ψ) hcol hM0 h.jhyp.hm hπ hH0 (fun i => (hall T g hg0 hrun i).1)
    (fun i => (hall T g hg0 hrun i).2) le_rfl i a


section Frame

variable {B L U w0 : Mat n} {φt ψ : Fin n → ℝ} {hm : ℝ}

/-- **`RunsValid` from the frame data**: a descent setting in the target frame with `h_min = hminU`, the frame
change `L` (`Lᵀ cartan(B) L = U + Uᵀ`, `ψ = φ_t ∘ L`, `L` unimodular) and a valid start. -/
theorem runsValidX_of_frame {β : ℕ} (hs : Lin28.Setting B φt w0 (hminX β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ))) : RunsValidX U β ψ := by
  have hS := isCartanLike_cartan hs.skew
  obtain ⟨hD, hSeq⟩ := hminX_facts (β := β) hs.hm
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLL' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  have hbil : ∀ x z : Vec n, bil (cartan B) (L *ᵥ x) (L *ᵥ z) = bil (U + Uᵀ) x z := bil_tr hgramC
  have hstart : ∀ k, |ev ψ (simple k)| ≤ hminX β ψ * (DX n β : ℝ) := fun k => by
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
  refine ⟨⟨fun x z => ?_, hs.hm, hD, hminX_eq' β ψ⟩, fun T g hg0 hrun => ?_, ?_⟩
  · rw [← hbil, ← hbil, bil_comm hS]
  · obtain ⟨hv, hht⟩ := frame_runs hs hgramC hfn hdetL hd0 hg0 hrun T le_rfl
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rw [← hbil]
      exact (hv.pos k).1.bil_self hS
    · rw [hfn]
      exact hs.hle _ (hv.pos k)
    · have h2 : (DX n β : ℝ) ≤ 2 ^ XX n β := by
        have : DX n β < 2 ^ XX n β :=
          (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
        exact_mod_cast this.le
      calc ev ψ ((g T).st k) ≤ |ev ψ (simple k)| := hht k
        _ ≤ hminX β ψ * (DX n β : ℝ) := hstart k
        _ ≤ hminX β ψ * 2 ^ XX n β := mul_le_mul_of_nonneg_left h2 hs.hm.le
  · have hM : ∀ a, ∃ c : Vec n, (∀ k, 0 ≤ c k) ∧ wU ψ a • simple a = (L⁻¹ * w0) *ᵥ c := fun a => by
      refine hconeL _ ?_
      rw [← startU_apply]
      exact hd0.pos a
    choose M hM0 hMc using hM
    refine ⟨L⁻¹ * w0, fun a k => M a k, fun a => (hMc a).symm, fun a k => hM0 a k, fun k => ?_,
      fun a => by rw [ev_wU_smul]; exact hstart a, fun T g hg0 hrun i => ?_⟩
    · rw [hfn, mulVec_mulVec, ← Matrix.mul_assoc, hLL, Matrix.one_mul]
      refine hs.hle _ ?_
      rw [hs.pos]
      exact ⟨simple k, posRoot_simple k, rfl⟩
    · obtain ⟨hv, hht⟩ := frame_runs hs hgramC hfn hdetL hd0 hg0 hrun T le_rfl
      exact ⟨hconeL ((g T).st i) (hv.pos i), (hht i).trans (hstart i)⟩

end Frame


/-- **The facts along the input-frame runs, with the Euclidean quotients in range**: `RunsValid` and, for every
state of every run from `ginit (startU ψ)`, `GDivOK` at `E = n! · DW^n` (the entry cap of `RunsValidX.entry_cap`). -/
structure RunsDivX (U : Mat n) (β : ℕ) (ψ : Fin n → ℝ) : Prop extends RunsValidX U β ψ where
  gdivok : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminX β ψ) g T →
    ∀ t ≤ T, GDivOK (U + Uᵀ) ψ (n.factorial * DX n β ^ n) (g t).st


section Frame2

variable {B L U w0 : Mat n} {φt ψ : Fin n → ℝ}

/-- **Entry caps for the positive roots of the target frame**: every `x` with `L x` a positive root and
`ψ(x) ≤ hminU · DW` lies in the chamber cone `(L⁻¹ w₀) ℕⁿ` and has entries `≤ n! · DW^n` (`cone_coord_bound`). -/
theorem frame_entryX {β : ℕ} (hs : Lin28.Setting B φt w0 (hminX β ψ)) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v))
    (hdetL : IsUnit L.det) (hd0 : DInv B φt (tr L (startU ψ))) {x : Vec n} (hx : L *ᵥ x ∈ PosSys B φt)
    (hxH : ev ψ x ≤ hminX β ψ * (DX n β : ℝ)) (a : Fin n) :
    |x a| ≤ (n.factorial * DX n β ^ n : ℕ) := by
  obtain ⟨hD, hSeq⟩ := hminX_facts (β := β) hs.hm
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLL' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  have hstart : ∀ k, |ev ψ (simple k)| ≤ hminX β ψ * (DX n β : ℝ) := fun k => by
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
  have hπ : ∀ k, hminX β ψ ≤ ev ψ ((L⁻¹ * w0) *ᵥ simple k) := fun k => by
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
theorem gdivok_of_frameX {β : ℕ} (hs : Lin28.Setting B φt w0 (hminX β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ))) (T : ℕ) (g : ℕ → GCfg n) (hg0 : g 0 = ginit (startU ψ))
    (hrun : GRun (U + Uᵀ) ψ (hminX β ψ) g T) :
    ∀ t ≤ T, GDivOK (U + Uᵀ) ψ (n.factorial * DX n β ^ n) (g t).st := by
  intro t ht i j hij hpos hlt hd
  obtain ⟨hD, hSeq⟩ := hminX_facts (β := β) hs.hm
  have hstart : ∀ k, |ev ψ (simple k)| ≤ hminX β ψ * (DX n β : ℝ) := fun k => by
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
  have hxH : ev ψ x ≤ hminX β ψ * (DX n β : ℝ) := (hht i).trans (hstart i)
  have hxpos : L *ᵥ x ∈ PosSys B φt := hv.pos i
  have hcx := frame_entryX hs hfn hdetL hd0 hxpos hxH
  have hcr := frame_entryX hs hfn hdetL hd0 hmem (hle.trans hxH)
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
theorem runsDivX_of_frame {β : ℕ} (hs : Lin28.Setting B φt w0 (hminX β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ))) : RunsDivX U β ψ :=
  { runsValidX_of_frame hs hgramC hfn hdetL hd0 with
    gdivok := fun T g hg0 hrun => gdivok_of_frameX hs hgramC hfn hdetL hd0 T g hg0 hrun }

end Frame2


section Frame3

variable {B L U w0 : Mat n} {φt ψ : Fin n → ℝ}

/-- **The descent facts with the chamber basis at halted states** (the counted-step bound of every run, and
`L Γ_i = w₀ e_{π i}` at the end of a halted run): `wildRunFacts_of_frame` with the conclusion of `halt_piN`. -/
theorem wildRunFactsX_chamber {β : ℕ} (hn1 : 1 ≤ n) (hs : Lin28.Setting B φt w0 (hminX β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ))) :
    ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminX β ψ) g T →
      (gcount (U + Uᵀ) ψ (hminX β ψ) g T : ℝ) ≤
          3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (DX n β : ℝ) + 1) ∧
        (GHalted (U + Uᵀ) ψ (hminX β ψ) (g T) →
          ∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ (g T).st i = w0 *ᵥ simple (π i)) := by
  set hm := hminX β ψ with hmdef
  obtain ⟨hD, hSeq⟩ := hminX_facts (β := β) hs.hm
  set S := ∑ a, |ev ψ (simple a)| with hSdef
  set Γ0 : Accel.St B φt := ⟨tr L (startU ψ), hd0⟩ with hΓ0
  have hH0' : ∀ k, ev φt (Γ0.1 k) ≤ S := by
    intro k
    show ev φt (L *ᵥ normPos ψ (simple k)) ≤ S
    rw [← hfn, ev_normPos]
    exact Finset.single_le_sum (f := fun a => |ev ψ (simple a)|) (fun a _ => abs_nonneg _) (Finset.mem_univ k)
  have hlog : Real.logb 2 (S / hm) = Real.logb 2 (DX n β : ℝ) := by
    congr 1
    rw [hSeq, mul_div_cancel_left₀ _ hs.hm.ne']
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hinj := inj_of_det hdetL
  have hT : ∀ c c' : GCfg n, GStep (U + Uᵀ) ψ hm c c' ↔ GStep (cartan B) φt hm (trC L c) (trC L c') :=
    fun c c' => (gstep_tr_iff hm hgramC hfn hinj c c').symm
  have hTc : ∀ c c' : GCfg n,
      GCounted (U + Uᵀ) ψ hm c c' ↔ GCounted (cartan B) φt hm (trC L c) (trC L c') :=
    fun c c' => (gcounted_tr_iff hm hgramC hfn hinj c c').symm
  have hback : ∀ c : GCfg n, trC L (trC L⁻¹ c) = c := fun c => by rw [trC_trC, hLL, trC_one]
  classical
  intro T gU hgU0 hrunU
  have hinv : ∀ t ≤ T, DInv B φt (trC L (gU t)).st := fun t ht =>
    (frame_runs hs hgramC hfn hdetL hd0 hgU0 hrunU t ht).1
  let g : ℕ → CfgN B φt := fun t =>
    if h : t ≤ T then mkCfg (trC L (gU t)) (hinv t h) else mkCfg (trC L (gU T)) (hinv T le_rfl)
  have hgraw : ∀ t ≤ T, raw (g t) = trC L (gU t) := fun t h => by
    simp only [g, dif_pos h, raw_mkCfg]
  have hrunN : RunN hm g T := fun t ht =>
    (gstep_raw_iff _ _).1 (by rw [hgraw t ht.le, hgraw (t + 1) ht]; exact (hT _ _).1 (hrunU t ht))
  have hg0' : g 0 = initN Γ0 := raw_inj (by rw [hgraw 0 (Nat.zero_le _), hgU0, raw_initN]; rfl)
  have hcnt := linN_every_run_init hs hn1 Γ0 hH0' hg0' hrunN
  have hceq : gcount (U + Uᵀ) ψ hm gU T =
      ({t ∈ Finset.range T | CountedN hm (g t) (g (t + 1))}).card := by
    unfold gcount
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun ht => ?_
    rw [← gcounted_raw_iff, hgraw t ht.le, hgraw (t + 1) ht, ← hTc]
  refine ⟨by rw [hceq, ← hlog]; exact hcnt, fun hhalt => ?_⟩
  have hstop' : ∀ c', ¬ LStepN hm (g T) c' := by
    intro c' h
    have h1 := (gstep_raw_iff _ _).2 h
    rw [hgraw T le_rfl, ← hback (raw c')] at h1
    exact hhalt _ ((hT _ _).2 h1)
  obtain ⟨π, hπ⟩ := halt_piN hs (g T) hstop'
  refine ⟨π, fun i => ?_⟩
  have e2 : (g T).st.1 i = L *ᵥ (gU T).st i := by
    have := congrArg (fun c => c.st i) (hgraw T le_rfl)
    simpa using this
  rw [← e2]; exact hπ i

end Frame3

/-! ### The counted budget -/

/-- **The counted budget of Theorem X′**: `3·10⁷ n⁵ (XN n β + n + 1) ≥ 3·10⁷ n⁵ (log₂ DX + 1)`. -/
def NNX (n β : ℕ) : ℕ := 30000000 * n ^ 5 * (XN n β + n + 1)

lemma le_NNX {β c : ℕ} (hc : (c : ℝ) ≤ 3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (DX n β : ℝ) + 1)) :
    c ≤ NNX n β := by
  have hlog : Real.logb 2 (DX n β : ℝ) ≤ XN n β + n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0; simp [DX]
    have h2 : (0 : ℝ) < 2 ^ XN n β := by positivity
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [DX]; push_cast
    rw [Real.logb_mul hn' h2.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    have h1 : Real.logb 2 (n : ℝ) ≤ n := by
      refine (logb_le_size n).trans ?_
      exact_mod_cast (Nat.size_le.2 Nat.lt_two_pow_self)
    linarith
  have hn5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
  have : (c : ℝ) ≤ (NNX n β : ℝ) := by
    unfold NNX; push_cast
    calc (c : ℝ) ≤ 3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (DX n β : ℝ) + 1) := hc
      _ ≤ 3 * 10 ^ 7 * (n : ℝ) ^ 5 * ((XN n β : ℝ) + n + 1) := by gcongr
      _ = 30000000 * (n : ℝ) ^ 5 * ((XN n β : ℝ) + n + 1) := by norm_num
  exact_mod_cast this

end QuiverMutation.E2E.A
