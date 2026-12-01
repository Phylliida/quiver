import QuiverMutation.E2E.Decide
import QuiverMutation.E2E.A_Jump
import QuiverMutation.E2E.A_Bits

/-!
# E2E (A): validity along the input-frame runs on YES inputs

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A) status, remaining item 1. `E2E.wild_core` proves that every state of
every run of the batched strategy `GStep (U + Uᵀ) ψ (hminU n β ψ)` from `ginit (startU ψ)` is valid after the frame
change `L`, but only inside its proof. Here the proof is re-done (copied) and the facts are exported as `RunsValid`:

* `JHyp` of the macro-step `jumpN` at `D = DW n β = n · BnC n β` and `w = wU ψ` (the sign vector of `ψ`);
* `Inv` at `X = XW n β = size (n · BnC n β) + 1` for the end state of every run (norm 2: real roots after `L`;
  `hminU ≤ ψ(γ_k)`: the descent setting; `ψ(γ_k) ≤ Σ_a |ψ(e_a)| = hminU · DW`: heights never increase);
* the cone data of `A.cone_coord_bound`: `P = L⁻¹ w₀` (the chamber simple roots in run coordinates, heights
  `≥ hminU`), `M ≥ 0` with `P M_a = s_a e_a` (`s = wU ψ`, start state in the cone), heights `ψ(s_a e_a) ≤ hminU · DW`,
  and every run state in the cone `P ℕⁿ` with heights `≤ hminU · DW` (hence the entry caps `RunsValid.entry_cap`).

Main results: `frame_runs`, `runsValid_of_frame`, `wildRunFacts_of_frame`, `wild_frame` (the first half of
`wild_core`), `wild_core_valid`, `wild_every_run_valid` and **`every_run_of_yes'`** (`E2E.every_run_of_yes`
strengthened by `RunsValid`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The data of the input frame -/

/-- The sign vector of `ψ`: `wU ψ a • e_a = normPos ψ e_a`. -/
noncomputable def wU (ψ : Fin n → ℝ) : Vec n := fun a => if ev ψ (simple a) < 0 then -1 else 1

/-- The denominator of the height floor: `hminU n β ψ = ψ(wU ψ) / DW n β`. -/
def DW (n β : ℕ) : ℕ := n * Caps.BnC n β

/-- The bit budget: start heights are `≤ hminU · 2^XW`. -/
def XW (n β : ℕ) : ℕ := Nat.size (DW n β) + 1

lemma wU_sign (ψ : Fin n → ℝ) (a : Fin n) : wU ψ a = 1 ∨ wU ψ a = -1 := by
  unfold wU; split_ifs <;> simp

lemma normPos_simple (ψ : Fin n → ℝ) (a : Fin n) : normPos ψ (simple a) = wU ψ a • simple a := by
  unfold normPos wU; split_ifs <;> simp

lemma startU_apply (ψ : Fin n → ℝ) (a : Fin n) : startU ψ a = wU ψ a • simple a := normPos_simple ψ a

lemma ev_wU_smul (ψ : Fin n → ℝ) (a : Fin n) : ev ψ (wU ψ a • simple a) = |ev ψ (simple a)| := by
  rw [← normPos_simple, ev_normPos]

lemma ev_wU (ψ : Fin n → ℝ) : ev ψ (wU ψ) = ∑ a, |ev ψ (simple a)| := by
  unfold wU
  simp only [ev_simple]
  unfold ev
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  split_ifs with h
  · rw [abs_of_neg h]; push_cast; ring
  · rw [abs_of_nonneg (not_lt.1 h)]; push_cast; ring

lemma hminU_eq (n β : ℕ) (ψ : Fin n → ℝ) : hminU n β ψ = ev ψ (wU ψ) / (DW n β : ℝ) := by
  rw [hminU, ev_wU, DW, Nat.cast_mul]

/-- If the height floor is positive, the denominator is positive and the start heights sum to `hminU · DW`. -/
lemma hminU_facts {β : ℕ} {ψ : Fin n → ℝ} (hm : 0 < hminU n β ψ) :
    0 < DW n β ∧ ∑ a, |ev ψ (simple a)| = hminU n β ψ * (DW n β : ℝ) := by
  have hD : (DW n β : ℝ) ≠ 0 := by
    intro h0
    rw [hminU_eq, h0, div_zero] at hm
    exact lt_irrefl _ hm
  refine ⟨Nat.pos_of_ne_zero (by exact_mod_cast hD), ?_⟩
  rw [hminU_eq, ev_wU, div_mul_cancel₀ _ hD]

/-! ### The facts along the runs -/

/-- **The facts along the input-frame runs** needed by the macro-step `jumpN` (`JHyp`, `Inv`) and by the
coordinate caps `cone_coord_bound` (the cone data `P`, `M`, with every run state in the cone). -/
structure RunsValid (U : Mat n) (β : ℕ) (ψ : Fin n → ℝ) : Prop where
  jhyp : JHyp (U + Uᵀ) ψ (hminU n β ψ) (DW n β) (wU ψ)
  inv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminU n β ψ) g T →
    Inv (U + Uᵀ) ψ (hminU n β ψ) (XW n β) (g T)
  cone : ∃ P M : Mat n, (∀ a, P *ᵥ (fun k => M a k) = wU ψ a • simple a) ∧ (∀ a k, 0 ≤ M a k) ∧
    (∀ k, hminU n β ψ ≤ ev ψ (P *ᵥ simple k)) ∧
    (∀ a, ev ψ (wU ψ a • simple a) ≤ hminU n β ψ * (DW n β : ℝ)) ∧
    ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminU n β ψ) g T →
      ∀ i, (∃ c : Vec n, (∀ k, 0 ≤ c k) ∧ (g T).st i = P *ᵥ c) ∧
        ev ψ ((g T).st i) ≤ hminU n β ψ * (DW n β : ℝ)

lemma grun_mono {A : Mat n} {φ : Fin n → ℝ} {hmin : ℝ} {g : ℕ → GCfg n} {T t : ℕ}
    (h : GRun A φ hmin g T) (ht : t ≤ T) : GRun A φ hmin g t := fun s hs => h s (by omega)

/-- `Inv` at every state of a run (not only the end). -/
lemma RunsValid.inv_all {U : Mat n} {β : ℕ} {ψ : Fin n → ℝ} (h : RunsValid U β ψ) {T : ℕ} {g : ℕ → GCfg n}
    (hg0 : g 0 = ginit (startU ψ)) (hrun : GRun (U + Uᵀ) ψ (hminU n β ψ) g T) {t : ℕ} (ht : t ≤ T) :
    Inv (U + Uᵀ) ψ (hminU n β ψ) (XW n β) (g t) :=
  h.inv t g hg0 (grun_mono hrun ht)

/-- **Entry caps along the runs**: every coordinate of every vector of every run state is at most
`n! · DW^n` in absolute value (`tuple_coord_bound` with `B = DW n β`). -/
theorem RunsValid.entry_cap {U : Mat n} {β : ℕ} {ψ : Fin n → ℝ} (h : RunsValid U β ψ) {T : ℕ}
    {g : ℕ → GCfg n} (hg0 : g 0 = ginit (startU ψ)) (hrun : GRun (U + Uᵀ) ψ (hminU n β ψ) g T) (i a : Fin n) :
    |(g T).st i a| ≤ (n.factorial * DW n β ^ n : ℕ) := by
  obtain ⟨P, M, hcol, hM0, hπ, hH0, hall⟩ := h.cone
  exact tuple_coord_bound (wU_sign ψ) hcol hM0 h.jhyp.hm hπ hH0 (fun i => (hall T g hg0 hrun i).1)
    (fun i => (hall T g hg0 hrun i).2) le_rfl i a

/-! ### From the target frame to the input frame -/

section Frame

variable {B L U w0 : Mat n} {φt ψ : Fin n → ℝ} {hm : ℝ}

lemma inj_of_det (hdetL : IsUnit L.det) : Function.Injective (L *ᵥ · : Vec n → Vec n) := fun x y h => by
  have := congrArg (L⁻¹ *ᵥ ·) h
  simpa only [mulVec_mulVec, nonsing_inv_mul L hdetL, one_mulVec] using this

/-- **Validity along the input-frame runs**: every state of a run from `ginit (startU ψ)` is valid after `L`
(`DInv` in the target frame), and its heights are at most the start heights `|ψ(e_k)|`. -/
theorem frame_runs (hs : Lin28.Setting B φt w0 hm) (hgramC : Lᵀ * cartan B * L = U + Uᵀ)
    (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det) (hd0 : DInv B φt (tr L (startU ψ)))
    {T : ℕ} {g : ℕ → GCfg n} (hg0 : g 0 = ginit (startU ψ)) (hrun : GRun (U + Uᵀ) ψ hm g T) :
    ∀ t ≤ T, DInv B φt (trC L (g t)).st ∧ ∀ k, ev ψ ((g t).st k) ≤ |ev ψ (simple k)| := by
  have hT : ∀ c c' : GCfg n, GStep (U + Uᵀ) ψ hm c c' ↔ GStep (cartan B) φt hm (trC L c) (trC L c') :=
    fun c c' => (gstep_tr_iff hm hgramC hfn (inj_of_det hdetL) c c').symm
  intro t
  induction t with
  | zero =>
    intro _
    rw [hg0]
    refine ⟨hd0, fun k => ?_⟩
    show ev ψ (normPos ψ (simple k)) ≤ _
    rw [ev_normPos]
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs1 := (hT _ _).1 (hrun t (by omega))
    have e : trC L (g t) = raw (mkCfg (trC L (g t)) h1) := rfl
    rw [e] at hs1
    have hv := gstep_valid hs _ hs1
    refine ⟨hv, fun k => ?_⟩
    have e' : trC L (g (t + 1)) = raw (mkCfg (trC L (g (t + 1))) hv) := rfl
    rw [e'] at hs1
    have hl := step_ht_leN hs ((gstep_raw_iff _ _).1 hs1) k
    calc ev ψ ((g (t + 1)).st k) = ev φt (L *ᵥ (g (t + 1)).st k) := hfn _
      _ ≤ ev φt (L *ᵥ (g t).st k) := hl
      _ = ev ψ ((g t).st k) := (hfn _).symm
      _ ≤ _ := h2 k

/-- **`RunsValid` from the frame data**: a descent setting in the target frame with `h_min = hminU`, the frame
change `L` (`Lᵀ cartan(B) L = U + Uᵀ`, `ψ = φ_t ∘ L`, `L` unimodular) and a valid start. -/
theorem runsValid_of_frame {β : ℕ} (hs : Lin28.Setting B φt w0 (hminU n β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ))) : RunsValid U β ψ := by
  have hS := isCartanLike_cartan hs.skew
  obtain ⟨hD, hSeq⟩ := hminU_facts (β := β) hs.hm
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLL' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  have hbil : ∀ x z : Vec n, bil (cartan B) (L *ᵥ x) (L *ᵥ z) = bil (U + Uᵀ) x z := bil_tr hgramC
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
  refine ⟨⟨fun x z => ?_, hs.hm, hD, hminU_eq n β ψ⟩, fun T g hg0 hrun => ?_, ?_⟩
  · rw [← hbil, ← hbil, bil_comm hS]
  · obtain ⟨hv, hht⟩ := frame_runs hs hgramC hfn hdetL hd0 hg0 hrun T le_rfl
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rw [← hbil]
      exact (hv.pos k).1.bil_self hS
    · rw [hfn]
      exact hs.hle _ (hv.pos k)
    · have h2 : (DW n β : ℝ) ≤ 2 ^ XW n β := by
        have : DW n β < 2 ^ XW n β :=
          (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
        exact_mod_cast this.le
      calc ev ψ ((g T).st k) ≤ |ev ψ (simple k)| := hht k
        _ ≤ hminU n β ψ * (DW n β : ℝ) := hstart k
        _ ≤ hminU n β ψ * 2 ^ XW n β := mul_le_mul_of_nonneg_left h2 hs.hm.le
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

/-- **`WildRunFacts` from the frame data** and the certificate facts on the chamber bases (the run part of
`E2E.wild_core`). -/
theorem wildRunFacts_of_frame {β : ℕ} {ρ : ℝ} {lamP : Fin n → ℝ} (hU : IsUnitri U) (hn1 : 1 ≤ n)
    (hs : Lin28.Setting B φt w0 (hminU n β ψ))
    (hgramC : Lᵀ * cartan B * L = U + Uᵀ) (hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v)) (hdetL : IsUnit L.det)
    (hd0 : DInv B φt (tr L (startU ψ)))
    (hcert : ∀ (Γ'' : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) →
      CertFactsAlg U hU ρ (cC n β) (Caps.BnC n β) lamP Γ'') :
    WildRunFacts U hU β ρ lamP ψ := by
  set hm := hminU n β ψ with hmdef
  obtain ⟨hD, hSeq⟩ := hminU_facts (β := β) hs.hm
  set S := ∑ a, |ev ψ (simple a)| with hSdef
  set Γ0 : Accel.St B φt := ⟨tr L (startU ψ), hd0⟩ with hΓ0
  have hH0' : ∀ k, ev φt (Γ0.1 k) ≤ S := by
    intro k
    show ev φt (L *ᵥ normPos ψ (simple k)) ≤ S
    rw [← hfn, ev_normPos]
    exact Finset.single_le_sum (f := fun a => |ev ψ (simple a)|) (fun a _ => abs_nonneg _) (Finset.mem_univ k)
  have hlog : Real.logb 2 (S / hm) = Real.logb 2 ((n : ℝ) * (Caps.BnC n β : ℝ)) := by
    congr 1
    rw [hSeq, mul_div_cancel_left₀ _ hs.hm.ne', DW, Nat.cast_mul]
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLL' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  have hinj := inj_of_det hdetL
  have hT : ∀ c c' : GCfg n, GStep (U + Uᵀ) ψ hm c c' ↔ GStep (cartan B) φt hm (trC L c) (trC L c') :=
    fun c c' => (gstep_tr_iff hm hgramC hfn hinj c c').symm
  have hTc : ∀ c c' : GCfg n,
      GCounted (U + Uᵀ) ψ hm c c' ↔ GCounted (cartan B) φt hm (trC L c) (trC L c') :=
    fun c c' => (gcounted_tr_iff hm hgramC hfn hinj c c').symm
  have hback : ∀ c : GCfg n, trC L (trC L⁻¹ c) = c := fun c => by rw [trC_trC, hLL, trC_one]
  refine ⟨?_, ?_⟩
  · -- some run halts (`linN_main`, transported)
    obtain ⟨T, g, hg0, hrun, hstop, -, -⟩ := linN_main hs hn1 Γ0 hH0'
    refine ⟨T, fun t => trC L⁻¹ (raw (g t)), ?_, fun t ht => ?_, fun c' h => ?_⟩
    · show trC L⁻¹ (raw (g 0)) = ginit (startU ψ)
      rw [hg0]
      show ginit (tr L⁻¹ (tr L (startU ψ))) = ginit (startU ψ)
      rw [tr_tr, hLL', tr_one]
    · rw [hT, hback, hback]
      exact (gstep_raw_iff _ _).2 (hrun t ht)
    · rw [hT, hback] at h
      obtain ⟨c'', -, hc''⟩ := gstep_lift hs (g T) h
      exact hstop c'' hc''
  · -- every run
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
    refine hcert (gU T).st π fun i => ?_
    have e2 : (g T).st.1 i = L *ᵥ (gU T).st i := by
      have := congrArg (fun c => c.st i) (hgraw T le_rfl)
      simpa using this
    rw [← e2]; exact hπ i

end Frame

/-! ### The first half of `wild_core` -/

/-- The beacon of `E2E.wild_core` at the rows `r₊, r₋`, the signs `σ, ε`, the grid index `j` and step `t`. -/
noncomputable def psiAt (U : Mat n) (rp rm : Fin n) (σ ε : ℤ) (j : ℕ) (t : ℝ) : Fin n → ℝ :=
  (σ : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t

set_option maxHeartbeats 1600000 in
/-- **The frame of the n⁵ descent on a connected wild seed** (a copy of the first half of `E2E.wild_core`). In the
setting of `cert_stage_alg`: the exponent facts, and rows `r±`, signs `σ, ε` and a grid index `j ≤ 2n` such that,
for the beacon `ψ = psiAt U r₊ r₋ σ ε j t`, there are a chamber `w₀` and a target functional `φ_t` with the descent
setting at `h_min = hminU n β ψ`, `ψ = φ_t ∘ L`, a valid start `L ∘ startU ψ`, and the certificate facts for every
basis carried by `L` onto the chamber basis `w₀ e_{π i}`. -/
theorem wild_frame {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    (∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 ≤ (Caps.LamN n βin : ℝ) ^ 2 * (cCN n βin : ℝ) ^ n) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0) ∧
      ∃ (w0 : Mat n) (φt : Fin n → ℝ), Lin28.Setting B φt w0 (hminU n βin (psiAt U rp rm σ ε j t)) ∧
        (∀ v, ev (psiAt U rp rm σ ε j t) v = ev φt (L *ᵥ v)) ∧
        DInv B φt (tr L (startU (psiAt U rp rm σ ε j t))) ∧
        ∀ (Γ'' : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) →
          CertFactsAlg U hU sd.ρ (cC n βin) (Caps.BnC n βin)
            (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k) Γ'' := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hBs := fun μ i k => adjugate_scalar_sub_eq (reflProd (U + Uᵀ) simple) μ i k
  obtain ⟨⟨rp, hp0⟩, ⟨rm, hm0⟩⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU hcox
  obtain ⟨hdet1, hdet2, hΛ, hρm1, hbdP, hbdM⟩ :=
    rows_facts hskew hup hconn hwild sd hgram hU hcox hroots hβin hp0 hm0
  have hC1 : 1 ≤ cC n βin := by
    unfold cC
    have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (1 : ℝ) ≤ cBound n βin ^ n := one_le_pow₀ (one_le_cBound n βin)
    nlinarith
  have hC0 : 0 < cC n βin := by linarith
  -- the exponent
  have hthr : cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * mStar n βin) := by
    have hΛ0 : (0 : ℝ) ≤ Caps.LamN n βin := Nat.cast_nonneg _
    have := thr_of_ge (M := cCN n βin ^ n * (Caps.LamN n βin + 1) ^ (n - 1)) hρ1 hC1 hΛ0 hρm1
      (by rw [cC_eq]; push_cast; exact le_rfl)
    unfold mStar; exact this
  have hsmall : ∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 ≤ (Caps.LamN n βin : ℝ) ^ 2 * (cCN n βin : ℝ) ^ n := by
    obtain ⟨m0, hm0le, hm0thr, hm0bd⟩ := exists_small_thr hρ1 hΛ hC1 hthr
    refine ⟨m0, hm0le, hm0thr, ?_⟩
    rw [← cC_eq]; exact hm0bd
  refine ⟨hsmall, ?_⟩
  -- the functional, as in `Caps.caps_closed_height`
  obtain ⟨σ, ε, κ, A, hσ, hε, hκ, hA, hψall⟩ :=
    psiF_phiU hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0
  obtain ⟨j, hj, hgood⟩ := exists_good_grid hskew hup sd hA ht htq
  obtain ⟨hwt, hne, Kmax, rlo, rhi, hrlo, hK, hr, hBn⟩ :=
    Caps.caps_closed hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0 hroots hβin hσ hε hκ hA hj
      (hψall j)
  have hη : 0 < t ^ j * κ := by positivity
  have hu : 0 < A / (t ^ j) ^ 2 := by positivity
  have hδ : 0 < Real.log sd.ρ / (2 * (2 * n + 1)) := by have := Real.log_pos hρ1; positivity
  obtain ⟨hH0, hH⟩ := Accel.caps_height hskew hup hconn hwild sd i0 hwt hgram hU hroots hgenL hη hu hδ
    hgood (hψall j) hne hrlo hK hr hBn
  obtain ⟨w0, hw0, hP0, hsimple0⟩ := gstar hskew hup hconn hwild sd i0 hwt hu hδ hgood
  have hugen : ∀ x, tu sd x ≠ A / (t ^ j) ^ 2 := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  -- the certificate facts for every chamber basis (the second half of `cert_stage_alg`)
  have hcert : ∀ (Γ'' : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) →
      CertFactsAlg U hU sd.ρ (cC n βin) (Caps.BnC n βin)
        (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k) Γ'' := by
    intro Γ'' π hπ
    -- the chamber basis in a triangular order
    have hugen : ∀ x, tu sd x ≠ A / (t ^ j) ^ 2 := fun x hx => by
      have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
    obtain ⟨π', hG1, hG2, hRR⟩ := chamber_order hskew hup hconn hwild sd hu hugen hw0 hP0 hgram hU hroots hπ
    -- the adjugate rows and the functional `ψ_g = θ λ₊' + λ₋'`
    obtain ⟨lamP, hlamP⟩ : ∃ f : Fin n → ℝ,
        f = fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k := ⟨_, rfl⟩
    obtain ⟨lamM, hlamM⟩ : ∃ f : Fin n → ℝ,
        f = fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k := ⟨_, rfl⟩
    rw [← hlamP]
    have hlamPk : ∀ k, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k = lamP k :=
      fun k => by rw [hlamP]
    have hlamMk : ∀ k, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k = lamM k :=
      fun k => by rw [hlamM]
    have hlamPe : ∀ x, lamP ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lamP ⬝ᵥ x) := by
      rw [hlamP]; exact adj_row_eig hdet1 rp
    have hlamMe : ∀ x, lamM ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lamM ⬝ᵥ x) := by
      rw [hlamM]; exact adj_row_eig hdet2 rm
    have hbdP' : ∀ k, 1 ≤ |lamP k| * cC n βin ^ (n - 1) ∧ |lamP k| ≤ cC n βin := fun k => by
      rw [← hlamPk]; exact hbdP k
    have hbdM' : ∀ k, 1 ≤ |lamM k| * cC n βin ^ (n - 1) ∧ |lamM k| ≤ cC n βin := fun k => by
      rw [← hlamMk]; exact hbdM k
    have hlamPpos : ∀ k, 0 < |lamP k| := fun k => by
      by_contra h; push Not at h
      have h0 : |lamP k| = 0 := le_antisymm h (abs_nonneg _)
      have := (hbdP' k).1; rw [h0, zero_mul] at this; linarith
    have hlamMpos : ∀ k, 0 < |lamM k| := fun k => by
      by_contra h; push Not at h
      have h0 : |lamM k| = 0 := le_antisymm h (abs_nonneg _)
      have := (hbdM' k).1; rw [h0, zero_mul] at this; linarith
    have hσabs : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
    have hσεpm : σ * ε = 1 ∨ σ * ε = -1 := by
      rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
    have hσεabs : |((σ * ε : ℤ) : ℝ)| = 1 := by rcases hσεpm with h | h <;> simp [h]
    obtain ⟨lp, hlp_def⟩ : ∃ f : Fin n → ℝ, f = (σ : ℝ) • lamP := ⟨_, rfl⟩
    obtain ⟨lm, hlm_def⟩ : ∃ f : Fin n → ℝ, f = ((σ * ε : ℤ) : ℝ) • lamM := ⟨_, rfl⟩
    have hlpk : ∀ k, lp k = σ * lamP k := fun k => by rw [hlp_def]; rfl
    have hlmk : ∀ k, lm k = ((σ * ε : ℤ) : ℝ) * lamM k := fun k => by rw [hlm_def]; rfl
    have habs1 : ∀ k, |lp k| = |lamP k| := fun k => by rw [hlpk, abs_mul, hσabs, one_mul]
    have habs2 : ∀ k, |lm k| = |lamM k| := fun k => by rw [hlmk, abs_mul, hσεabs, one_mul]
    have hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lp ⬝ᵥ x) := fun x => by
      rw [hlp_def, smul_dotProduct, smul_dotProduct, hlamPe, smul_eq_mul, smul_eq_mul]; ring
    have hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lm ⬝ᵥ x) := fun x => by
      rw [hlm_def, smul_dotProduct, smul_dotProduct, hlamMe, smul_eq_mul, smul_eq_mul]; ring
    -- the separation `σ λ₊ = κ ℓ⁺ ∘ L`, `σ ε λ₋ = -κ A ℓ⁻ ∘ L`
    have ht1 : 1 < t := by
      by_contra h; push Not at h
      have : t ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ht.le h
      linarith
    have hsep : ∀ k, (σ : ℝ) * lamP k = κ * ev (ellP sd) (L *ᵥ simple k) ∧
        ((σ * ε : ℤ) : ℝ) * lamM k = -(κ * A * ev (ellM sd) (L *ᵥ simple k)) := by
      intro k
      have h0 := hψall 0 (simple k)
      have h1 := hψall 1 (simple k)
      rw [ev_smul_fun, ev_simple, Caps.psiF_split hBs htq rp rm ε 0 k, ev_phiU_split] at h0
      rw [ev_smul_fun, ev_simple, Caps.psiF_split hBs htq rp rm ε 1 k, ev_phiU_split] at h1
      rw [hlamPk, hlamMk] at h0 h1
      simp only [pow_zero, pow_one, inv_one, one_mul, mul_one, one_pow, div_one] at h0 h1
      have e : t * κ * (ev (ellP sd) (L *ᵥ simple k) - A / t ^ 2 * ev (ellM sd) (L *ᵥ simple k)) =
          t * (κ * ev (ellP sd) (L *ᵥ simple k)) + t⁻¹ * (-(κ * A * ev (ellM sd) (L *ᵥ simple k))) := by
        field_simp; ring
      refine separate ht1 ?_ ?_
      · push_cast; linear_combination h0
      · push_cast; linear_combination h1 + e
    -- the grid value
    have hψj := hψall j
    set s := t ^ j with hsdef
    have hs1 : 1 ≤ s := one_le_pow₀ ht1.le
    have hsρ : s ≤ sd.ρ := by rw [← htq]; exact pow_le_pow_right₀ ht1.le (by omega)
    have hs0 : 0 < s := by linarith
    set u := A / s ^ 2 with hudef
    have hψdef : ∀ v, ev ((σ : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε
        (2 * n + 1) j t) v = s * ev lp v + s⁻¹ * ev lm v := by
      intro v
      rw [hlp_def, hlm_def]
      simp only [ev_smul_fun]
      unfold ev
      simp only [Caps.psiF_split hBs htq rp rm ε j, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hlamPk, hlamMk, ← hsdef]; push_cast; ring
    have hψg : ∀ v : Vec n, s ^ 2 * (lp ⬝ᵥ vR v) + lm ⬝ᵥ vR v =
        s * ((s * κ) * ev (phiU sd u) (L *ᵥ v)) := by
      intro v
      rw [← hψj v, hψdef, ev_eq_dotProduct, ev_eq_dotProduct]
      field_simp
    -- the height floor of the chamber basis
    set g0 := min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
      Real.sqrt (nuLow n (wT n (wT n βin)) * |ellP sd ⬝ᵥ sd.yp|) with hg0
    have hnu : 0 < nuLow n (wT n (wT n βin)) := nuLow_pos n _ hn
    have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
    have hg0pos : 0 < g0 := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
    set hmin := s * ((s * κ) * (Real.sqrt u * g0)) with hhmin
    have hmin0 : 0 < hmin := by positivity
    have hpos : ∀ a, hmin ≤ s ^ 2 * (lp ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a)) +
        lm ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a) := by
      intro a
      rw [hψg, colMat_mulVec_simple, Function.comp_apply, hπ]
      have h1 := hsimple0 (π (π' a))
      rw [le_div_iff₀ hsu] at h1
      rw [hhmin]
      apply mul_le_mul_of_nonneg_left _ hs0.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_comm g0 (Real.sqrt u)]
    have hpos' : ∀ a, 0 < s ^ 2 * (lp ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a)) +
        lm ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a) := fun a => lt_of_lt_of_le hmin0 (hpos a)
    have hgs := fun (m : ℤ) k => gset_core hU hG1 hρ0 hlp hlm hmin0.le hpos hpos' m k
      (hRR _ ((isW_coxPow hU m).isRealRoot (.simple k)))
    -- the entry bound
    have hEnt : ∀ (m : ℤ) (k i : Fin n),
        |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| ≤
          sd.ρ ^ m.natAbs * Caps.BnC n βin := by
      intro m k i
      have hx := (hgs m k).2.2.2.2 i
      have hρm : sd.ρ ^ m ≤ sd.ρ ^ m.natAbs := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
      have hρm' : sd.ρ ^ (-m) ≤ sd.ρ ^ m.natAbs := by
        rw [← zpow_natCast, ← Int.natAbs_neg]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
      have hzp : 0 < sd.ρ ^ m := zpow_pos hρ0 m
      have hzm : 0 < sd.ρ ^ (-m) := zpow_pos hρ0 (-m)
      have hs2 : 0 < s ^ 2 := by positivity
      have htri : |s ^ 2 * sd.ρ ^ m * lp k + sd.ρ ^ (-m) * lm k| ≤
          sd.ρ ^ m.natAbs * (s ^ 2 * |lamP k| + |lamM k|) := by
        calc |s ^ 2 * sd.ρ ^ m * lp k + sd.ρ ^ (-m) * lm k|
            ≤ |s ^ 2 * sd.ρ ^ m * lp k| + |sd.ρ ^ (-m) * lm k| := abs_add_le _ _
          _ = s ^ 2 * sd.ρ ^ m * |lamP k| + sd.ρ ^ (-m) * |lamM k| := by
              rw [abs_mul, abs_mul, abs_mul, habs1, habs2, abs_of_pos hs2, abs_of_pos hzp, abs_of_pos hzm]
          _ ≤ s ^ 2 * sd.ρ ^ m.natAbs * |lamP k| + sd.ρ ^ m.natAbs * |lamM k| := by gcongr
          _ = _ := by ring
      have hcap : s ^ 2 * |lamP k| + |lamM k| ≤ hmin * Caps.BnC n βin := by
        obtain ⟨h1, h2⟩ := hsep k
        have ha : |lamP k| = κ * |ev (ellP sd) (L *ᵥ simple k)| := by
          have := congrArg abs h1
          rwa [abs_mul, hσabs, one_mul, abs_mul, abs_of_pos hκ] at this
        have hb : |lamM k| = κ * A * |ev (ellM sd) (L *ᵥ simple k)| := by
          have := congrArg abs h2
          rwa [abs_mul, hσεabs, one_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hA] at this
        obtain ⟨hr1, hr2⟩ := hr k
        have hsum := sum_le_cap (hne k).1 (hne k).2 hu hly hrlo (hK k) hr1 hr2 hBn
        have hsqrt : Real.sqrt u * Real.sqrt |ellP sd ⬝ᵥ sd.yp| *
            (min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 * Real.sqrt (nuLow n (wT n (wT n βin))) *
              (Caps.BnC n βin : ℝ)) = Real.sqrt u * g0 * Caps.BnC n βin := by
          rw [hg0, Real.sqrt_mul hnu.le]; ring
        rw [hsqrt] at hsum
        have hid : s ^ 2 * |lamP k| + |lamM k| = s ^ 2 * κ *
            (|ev (ellP sd) (L *ᵥ simple k)| + u * |ev (ellM sd) (L *ᵥ simple k)|) := by
          rw [ha, hb, hudef]; field_simp
        rw [hid, hhmin]
        calc s ^ 2 * κ * (|ev (ellP sd) (L *ᵥ simple k)| + u * |ev (ellM sd) (L *ᵥ simple k)|)
            ≤ s ^ 2 * κ * (Real.sqrt u * g0 * Caps.BnC n βin) := by gcongr
          _ = s * (s * κ * (Real.sqrt u * g0)) * Caps.BnC n βin := by ring
      have hfin : |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| * hmin ≤
          sd.ρ ^ m.natAbs * Caps.BnC n βin * hmin := by
        calc _ ≤ _ := hx
          _ ≤ sd.ρ ^ m.natAbs * (s ^ 2 * |lamP k| + |lamM k|) := htri
          _ ≤ sd.ρ ^ m.natAbs * (hmin * Caps.BnC n βin) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right hfin hmin0
    refine ⟨π', hG1, hG2, hRR, hEnt, ?_⟩
    · -- the `λ₊` test
      rintro ⟨g, hg, hst⟩ m hthrm
      have hgσ : g * σ = 1 ∨ g * σ = -1 := by
        rcases hg with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
      have hbig : ∀ k, |lm k| < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * |lp k| := by
        intro k
        rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, habs1, habs2]
        obtain ⟨hl1, -⟩ := hbdP' k
        obtain ⟨-, hu2⟩ := hbdM' k
        have hCn : cC n βin ^ n = cC n βin * cC n βin ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hρ2 : 1 ≤ sd.ρ ^ 2 := one_le_pow₀ hρ1.le
        have hθ1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
        have hp := hlamPpos k
        calc |lamM k| ≤ cC n βin := hu2
          _ ≤ cC n βin * (|lamP k| * cC n βin ^ (n - 1)) := le_mul_of_one_le_right hC0.le hl1
          _ = cC n βin ^ n * |lamP k| := by rw [hCn]; ring
          _ ≤ cC n βin ^ n * sd.ρ ^ 2 * |lamP k| := by
              have h := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ cC n βin ^ n * |lamP k|)
              linarith
          _ < sd.ρ ^ (2 * m) * |lamP k| := mul_lt_mul_of_pos_right hthrm hp
          _ ≤ s ^ 2 * sd.ρ ^ (2 * m) * |lamP k| := by
              have : 0 ≤ sd.ρ ^ (2 * m) * |lamP k| := by positivity
              rw [mul_assoc]; exact le_mul_of_one_le_left this hθ1
      have hpat : (fun k => if Nonneg ((g * σ) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
          then (1 : ℤ) else -1) = fun k => g * sgnZ (lamP k) := by
        funext k
        obtain ⟨-, h2, h3, h4, -⟩ := hgs m k
        rw [pattern_smul h4 h3 hgσ h2]
        have hlam0 : lamP k ≠ 0 := abs_pos.1 (hlamPpos k)
        have e1 : (if 0 < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * lp k + lm k then (1 : ℤ) else -1) =
            if 0 < (σ : ℝ) * lamP k then 1 else -1 := by
          rw [← hlpk]
          by_cases h : 0 < lp k
          · rw [if_pos ((pos_iff_of_big (hbig k)).2 h), if_pos h]
          · rw [if_neg (fun h' => h ((pos_iff_of_big (hbig k)).1 h')), if_neg h]
        rw [e1, mul_assoc, sigma_sgn hσ hlam0]
      have hst' : StOk U (fun k => if Nonneg ((g * σ) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ
          (coxPow hU m *ᵥ simple k))) then (1 : ℤ) else -1) := by rw [hpat]; exact hst
      exact ⟨g * σ, hgσ, fun k => (hgs m k).2.2.2.1, fun k => (hgs m k).2.2.1, hst'⟩
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, hp0, ?_⟩
  unfold psiAt
  -- the beacon, the target functional `φ_t = η • φ_u` and the frame change with `η = 1`
  set ψ := (σ : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t
    with hψdef
  set φt : Fin n → ℝ := (t ^ j * κ) • phiU sd (A / (t ^ j) ^ 2) with hφt
  have hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v) := fun v => by rw [hψall j v, hφt, ev_smul_fun]
  have hgenφ := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hPt : PosSys B φt = PosSys B (phiU sd (A / (t ^ j) ^ 2)) := by
    ext v
    simp only [PosSys, Set.mem_setOf_eq, hφt, ev_smul_fun]
    exact and_congr Iff.rfl (mul_pos_iff_of_pos_left hη)
  have hP' : PosSys B φt = WPos B w0 := hPt.trans hP0
  -- the caps: `|ψ(e_a)| ≤ η √u g B`, and the simple roots of the chamber have height `≥ η √u g`
  set gg := min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
    Real.sqrt (nuLow n (wT n (wT n βin)) * |ellP sd ⬝ᵥ sd.yp|) with hgg
  have hnu : 0 < nuLow n (wT n (wT n βin)) := nuLow_pos n _ hn
  have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hggpos : 0 < gg := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
  have hsu : 0 < Real.sqrt (A / (t ^ j) ^ 2) := Real.sqrt_pos.2 hu
  have hX : 0 < t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) := by positivity
  have hBpos : (0 : ℝ) < Caps.BnC n βin := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hX.le hcon
    linarith
  set S := ∑ a, |ev ψ (simple a)| with hSdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hS_le : S ≤ n * (t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) * Caps.BnC n βin) := by
    calc S ≤ ∑ _a : Fin n, t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) * Caps.BnC n βin :=
          Finset.sum_le_sum fun a _ => hH a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hψ0 : ev ψ (simple i0) ≠ 0 := by
    rw [hfn, hφt, ev_smul_fun]
    exact mul_ne_zero hη.ne' (hgenφ _ (hroots i0))
  have hSpos : 0 < S :=
    lt_of_lt_of_le (abs_pos.2 hψ0) (Finset.single_le_sum (f := fun a => |ev ψ (simple a)|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ i0))
  set hm := hminU n βin ψ with hmdef
  have hm_eq : hm = S / (n * Caps.BnC n βin) := rfl
  have hmpos : 0 < hm := by rw [hm_eq]; positivity
  have hsimple' : ∀ i, hm ≤ ev φt (w0 *ᵥ simple i) := by
    intro i
    have h1 : hm ≤ t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) := by
      rw [hm_eq, div_le_iff₀ (by positivity)]
      exact hS_le.trans (le_of_eq (by ring))
    have h2 := hsimple0 i
    rw [le_div_iff₀ hsu] at h2
    rw [hφt, ev_smul_fun]
    calc hm ≤ t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) := h1
      _ ≤ t ^ j * κ * ev (phiU sd (A / (t ^ j) ^ 2)) (w0 *ᵥ simple i) := by
          apply mul_le_mul_of_nonneg_left _ hη.le; linarith [mul_comm gg (Real.sqrt (A / (t ^ j) ^ 2))]
  have hs : Lin28.Setting B φt w0 hm :=
    ⟨hskew, hw0, hP', hmpos, by rw [hP']; exact Accel.height_ge_of_simple hskew hmpos.le hsimple'⟩
  -- the start state
  have hd0 := TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgenL hη hu hugen (hψall j)
  have hd0' : DInv B φt (fun a => L *ᵥ normPos ψ (simple a)) :=
    ⟨fun a => by rw [hPt]; exact hd0.pos a, hd0.unimod, hd0.gen⟩
  exact ⟨w0, φt, hs, hfn, hd0', hcert⟩

/-! ### `wild_core` with the run facts -/

/-- The transport identities of the setting of `cert_stage_alg`: `Lᵀ cartan(B) L = U + Uᵀ` and `L` unimodular. -/
lemma frame_change {B L U : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) : Lᵀ * cartan B * L = U + Uᵀ ∧ IsUnit L.det := by
  refine ⟨?_, ?_⟩
  · have e : Lᵀ * (companion B)ᵀ * L = Uᵀ := by
      rw [← hgram]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram, e]
  · have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1

/-- **`E2E.wild_core` with the facts along the runs**: at the same beacon, `WildRunFacts` and `RunsValid`. -/
theorem wild_core_valid {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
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
      RunsValid U βin (psiAt U rp rm σ ε j t) := by
  have hn : 1 ≤ n := pos_of_spectralData sd
  obtain ⟨hsmall, rp, rm, σ, ε, j, hσ, hε, hj, hp0, w0, φt, hs, hfn, hd0, hcert⟩ :=
    wild_frame hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  obtain ⟨hgramC, hdetL⟩ := frame_change hskew hup hgram hU
  exact ⟨hsmall, rp, rm, σ, ε, j, hσ, hε, hj, hp0,
    wildRunFacts_of_frame hU hn hs hgramC hfn hdetL hd0 hcert, runsValid_of_frame hs hgramC hfn hdetL hd0⟩

/-! ### Every run on YES inputs -/

/-- **`E2E.wild_every_run` with the facts along the runs.** -/
theorem wild_every_run_valid {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) ∧
      RunsValid (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) := by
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
    wild_core_valid hskew hup hconn hwild sd ⟨0, hn⟩ hgram hU hcox hroots hgen ht htq hβ
  have hψ : beaconN U (rp, rm, sg, ε, j) = psiAt U rp rm sg ε j t := by
    simp only [beaconN, htU, psiAt]
  refine ⟨σ, hσmem, (rp, rm, sg, ε, j), mem_choices hsg hε hj, ?_⟩
  rw [hψ]
  refine ⟨⟨hfacts, fun T g hg0 hrun => ?_⟩, hvalid⟩
  obtain ⟨hc, hcert⟩ := hall T g hg0 hrun
  refine ⟨le_NN (size_betaW_le B') hc, fun hhalt => ?_⟩
  exact certStage_of_facts hU hn hρ1 (hpass rp hp0) hm0le hm0thr hm0bd (hcert hhalt)

/-- **The interface for implementations, with validity along the runs**: on a connected mutation-acyclic input
rejected by the finite/affine decider, at the SELECT order and some grid point, every run of the strategy is
within the budget `NN n s` and certifies once halted (and some run halts) — the conclusion of
`E2E.every_run_of_yes` — and moreover `RunsValid`: `JHyp` at `D = DW n β`, `w = wU ψ`; `Inv` at `X = XW n β` for
every state of every run from `ginit (startU ψ)`; the chamber-cone data of `cone_coord_bound` with every run state
in the cone. -/
theorem every_run_of_yes' {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) :
    ∃ σ ∈ candidates B', ∃ ch ∈ choices n,
      EveryRunOK (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) (beaconN (companionAt B' σ) ch) ∧
      RunsValid (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) := by
  have hn : n ≠ 0 := hn0.ne'
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB' h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn' heq
  by_cases hpsd : IsPSD (cartan Q0)
  · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
    exact absurd (decideUnitC_complete B' hB' C) (by simp [hu])
  · exact wild_every_run_valid hB' hconn' hQs hQup hQconn (isWild_of_not_psd Q0 hQs hQup hQconn hpsd) hks

end QuiverMutation.E2E.A
