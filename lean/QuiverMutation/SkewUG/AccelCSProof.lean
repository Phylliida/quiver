import QuiverMutation.SkewUG.AccelCS
import QuiverMutation.SkewUG.AccelPolyS

/-!
# The computable symmetrizable ACCEL-R follows a run of the relational system (SKEWAFF4)

Species version of `AccelLoopProof.lean`. `sysUGS2` is `sysUGS` with episodes charged `k + 1`.

* `findThickCS_some/none`: the thick search finds exactly the thick pairs (`thickR2C_iff`);
* **`accel_implS`**: from every valid state with heights `≤ H₀` there is a run of `sysUGS2` of cost `c` such that
  the loop with any budget `≥ c` returns its end with `budget − c` left.
* **`accel_implS_poly`**: from a valid start, the loop returns the simple system `w0·Π` (up to a permutation) with
  `c ≤ n·L + Σ_r (ubdS(r, Bn) + 1)·(n·L + 1)`, `L = log₂(H₀/h_min)`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n} {φ : Fin n → ℝ}

variable (d B φ) in
/-- ACCEL-R whose episodes are charged `k + 1` (one more than the number of PSD macros). -/
noncomputable def sysUGS2 : Accel.Sys (StS d B φ) (Fin n) where
  pos := (sysS d B φ).pos
  hasThick := (sysS d B φ).hasThick
  thick := (sysS d B φ).thick
  top := (sysS d B φ).top
  red S y Γ Γ' k := ∃ k0, k = k0 + 1 ∧ (sysUGS d B φ).red S y Γ Γ' k0

lemma call_map2S {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ' : StS d B φ} {c t e : ℕ} {s : Bool}
    (h : Accel.Call (sysUGS2 d B φ) U I Γ Γ' c t e s) : ∃ c', Accel.Call (sysUGS d B φ) U I Γ Γ' c' t e s := by
  induction h with
  | done hp => exact ⟨0, .done hp⟩
  | thick hth _ ih => obtain ⟨c', h'⟩ := ih; exact ⟨c' + 1, .thick hth h'⟩
  | episode hp hnt htop hy hcard _ hr hk _ ih1 ih2 =>
    obtain ⟨c1', h1⟩ := ih1
    obtain ⟨c2', h2⟩ := ih2
    obtain ⟨k0, rfl, hred⟩ := hr
    exact ⟨_, .episode hp hnt htop hy hcard h1 hred (by omega) h2⟩

lemma fireS_strict {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : StS d B φ} (hf : FireS d B φ S y Γ Γ') :
    ev φ (Γ'.1 y) < ev φ (Γ.1 y) := by
  obtain ⟨σ, -, hp, -, he⟩ := hf
  rw [he, Function.update_self, ev_sub_smul']
  have := (Γ.2.pos σ).2
  have hp' : (0 : ℝ) < cpS d B (Γ.1 σ) (Γ.1 y) := by exact_mod_cast hp
  nlinarith

lemma tgS_strict {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : StS d B φ}
    (h : Relation.TransGen (FireS d B φ S y) Γ Γ') : ev φ (Γ'.1 y) < ev φ (Γ.1 y) := by
  induction h with
  | single hf => exact fireS_strict hf
  | tail _ hf ih => exact (fireS_strict hf).trans ih

lemma msteps_strictS {S : Finset (Fin n)} {y : Fin n} {k : ℕ} {Γ Γ' : StS d B φ}
    (h : Accel.Steps (MacroUGS d B φ S y) k Γ Γ') (hk : 0 < k) : ev φ (Γ'.1 y) < ev φ (Γ.1 y) := by
  cases h with
  | zero => omega
  | succ hab hrest =>
    exact lt_of_le_of_lt (stepsS_frame (steps_mono (fun _ _ => macroUGS_tg) hrest)).2
      (tgS_strict (macroUGS_tg hab))

section Impl

variable (h : IsSymz d B) (hgen : Generic B φ) {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
  (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn) (O : Oracle φ) {X : ℕ} (hX : H0 ≤ hmin * 2 ^ X)
  (cap : (Fin n → Vec n) → Bool) (hcap : ∀ Γ : StS d B φ, (∀ i, ev φ (Γ.1 i) ≤ H0) → cap Γ.1 = true)
  {R F Ub : ℕ} (hR : Bn ≤ R) (hF : fuelR2 Bn ≤ F) (hUb : ∀ r < n, ubdS r Bn ≤ Ub)

omit hP in
lemma findThickCS_some {I : Finset (Fin n)} {Γ : Fin n → Vec n} {i j : Fin n}
    (hth : (findThickCS (symz d B) O cap R F I Γ).val = some (i, j)) :
    i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ 0 < bil (symz d B) (Γ i) (Γ j) ∧ (thickR2C (symz d B) O cap R F Γ i j).val = true := by
  obtain ⟨-, hv⟩ := findC_some _ _ hth
  unfold thickPairCS at hv
  split_ifs at hv with hc
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    simp only [Costed.val_bind] at hv
    exact ⟨h1, h2, h3, h4, hv⟩

lemma findThickCS_none {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hth : (findThickCS (symz d B) O cap R F I Γ).val = none) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 0 < bil (symz d B) (Γ i) (Γ j) →
      (thickR2C (symz d B) O cap R F Γ i j).val = false := by
  intro i hi j hj hij hp
  have := findC_none _ _ hth (i, j) (mem_allPairs _)
  unfold thickPairCS at this
  rw [if_pos ⟨hi, hj, hij, hp⟩] at this
  simpa only [Costed.val_bind] using this

include h hgen hw0 hP hm hmle hBn hX hcap hR hF hUb

/-- **The computable loop follows a run of the charged system.** -/
theorem accel_implS :
    ∀ (I : Finset (Fin n)) (Γ : StS d B φ), (∀ i, ev φ (Γ.1 i) ≤ H0) →
      ∃ (Γ' : StS d B φ) (c t e : ℕ) (s : Bool),
        Accel.Call (sysUGS2 d B φ) (fun r => ubdS r Bn + 1) I Γ Γ' c t e s ∧
        (Γ' = Γ ∨ measS Γ' < measS Γ) ∧
        ∀ budget, c ≤ budget → accelVS (symz d B) O X cap R F Ub budget I Γ.1 = some (Γ'.1, budget - c) := by
  intro I
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ m ihI =>
  intro Γ
  induction hN : measS Γ using Nat.strong_induction_on generalizing Γ with
  | _ N ihN =>
  intro hH
  have hcapΓ := hcap Γ hH
  have hHΓ : ∀ k, ev φ (Γ.1 k) ≤ hmin * Bn := fun k => (hH k).trans hBn
  have hcapR2 : ∀ Γ' : Fin n → Vec n, DInvS d B φ Γ' → (∀ k, ev φ (Γ' k) ≤ ev φ (Γ.1 k)) → cap Γ' = true :=
    fun Γ' hv hle => hcap ⟨Γ', hv⟩ fun k => (hle k).trans (hH k)
  by_cases hpos : (sysS d B φ).pos I Γ
  swap
  · exact ⟨Γ, 0, 0, 0, false, .done hpos, Or.inl rfl, fun budget _ => by
      rw [accelVS_done hpos]; simp⟩
  rcases hth : (findThickCS (symz d B) O.toRawO cap R F I Γ.1).val with _ | ⟨i, j⟩
  swap
  · -- a thick macro at the pair found by the search
    obtain ⟨hi, hj, hij, hp, hthk⟩ := findThickCS_some O cap hth
    obtain ⟨hR2, hob⟩ := r2C_correct h hgen hw0 hP O cap hij Γ.2 hm hmle hHΓ hR hF hcapR2
    have hex := (thickR2C_iff h hgen hw0 hP O cap hij Γ.2 hm hmle hHΓ hR hF hcapR2 hp).1 hthk
    have hprod := (thick_iff_end h hgen hij Γ.2 hp hR2 hob).1 hex
    set Γ1 : StS d B φ := ⟨(r2C (symz d B) O cap R F Γ.1 i j).val, (R2.props h hgen hij hR2 Γ.2).1⟩ with hΓ1
    have hTM : ThickMove d B φ i j Γ.1 Γ1.1 := ⟨hij, hp, hR2, hob, hprod⟩
    have hle1 := (R2.props h hgen hij hR2 Γ.2).2.2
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
    obtain ⟨Γ', c, t, e, s, hrun, -, himpl⟩ := ihN _ (hN ▸ hlt1) Γ1 rfl (fun k => (hle1 k).trans (hH k))
    obtain ⟨c', hrun'⟩ := call_map2S hrun
    refine ⟨Γ', c + 1, t + 1, e, false, .thick ⟨i, hi, j, hj, hTM⟩ hrun, Or.inr ?_, fun budget hb => ?_⟩
    · exact lt_of_le_of_lt (measS_le hw0 hP (callS_frame h hgen (call_mapS hrun')).2) (hN ▸ hlt1)
    · rw [accelVS_thick hpos (by omega) hcapΓ hth]
      rw [show (r2C (symz d B) O.toRawO cap R F Γ.1 i j).val = Γ1.1 from rfl, himpl (budget - 1) (by omega)]
      congr 2; omega
  · -- an episode at the top found by `topC`
    have hnth : ¬ (sysS d B φ).hasThick I Γ := by
      rintro ⟨i, hi, j, hj, Γ'', hTM⟩
      have hij := hTM.1
      have hp := hTM.2.1
      have hf := findThickCS_none O cap hth i hi j hj hij hp
      have ht := (thickR2C_iff h hgen hw0 hP O cap hij Γ.2 hm hmle hHΓ hR hF hcapR2 hp).2
        ⟨Γ'', hTM⟩
      rw [hf] at ht; exact absurd ht (by simp)
    have hIne : I.Nonempty := by obtain ⟨i, hi, -⟩ := hpos; exact ⟨i, hi⟩
    obtain ⟨y, hyv, hy, htop⟩ := topC_spec O hIne Γ.1
    have hcard : 2 ≤ I.card := by
      obtain ⟨i, hi, j, hj, hij, -⟩ := hpos
      exact Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
    have hlt : (I.erase y).card < m := by rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨Γ1, c1, t1, d1, s1, hsub, hprog, himpl1⟩ := ihI _ hlt (I.erase y) rfl Γ hH
    obtain ⟨c1', hsub'⟩ := call_map2S hsub
    obtain ⟨hfr1, hle1⟩ := callS_frame h hgen (call_mapS hsub')
    have hH1 : ∀ k, ev φ (Γ1.1 k) ≤ H0 := fun k => (hle1 k).trans (hH k)
    have hyS : y ∉ I.erase y := Finset.notMem_erase y I
    have hdone := hsub.end_done
    have hSnp : ∀ σ ∈ I.erase y, ∀ τ ∈ I.erase y, σ ≠ τ → bil (symz d B) (Γ1.1 σ) (Γ1.1 τ) ≤ 0 := by
      intro σ hσ τ hτ hστ
      by_contra hc; push Not at hc
      exact hdone ⟨σ, hσ, τ, hτ, hστ, hc⟩
    have hcardS : (I.erase y).card < n := by
      have := Finset.card_le_univ I
      rw [Finset.card_erase_of_mem hy]; simp at this; omega
    obtain ⟨Γ2, kr, hres, hks, hT, hkr⟩ := reduce_correctS h hgen O hyS hSnp hm hmle ((hH1 y).trans hX)
      (fun Γ' hΓ' => hcap Γ' fun k => (hΓ' k).trans (hH1 k)) ((hH1 y).trans hBn)
      (b := Ub + 1) (by have := hUb _ hcardS; omega)
    have hred : (sysUGS2 d B φ).red (I.erase y) y Γ1 Γ2 (kr + 1) := ⟨kr, rfl, hks, hT⟩
    have hkk : kr + 1 ≤ ubdS (I.card - 1) Bn + 1 := by
      rw [Finset.card_erase_of_mem hy] at hkr; omega
    obtain ⟨hgfr, hle2'⟩ := stepsS_frame (steps_mono (fun _ _ => macroUGS_tg) hks)
    have hle2 : ∀ k, ev φ (Γ2.1 k) ≤ ev φ (Γ1.1 k) := fun k => by
      by_cases hk : k = y
      · subst hk; exact hle2'
      · rw [hgfr k hk]
    have hH2 : ∀ k, ev φ (Γ2.1 k) ≤ H0 := fun k => (hle2 k).trans (hH1 k)
    -- progress
    have hprog2 : measS Γ2 < measS Γ := by
      rcases hprog with he | hlt1
      · rcases Nat.eq_zero_or_pos kr with hk0 | hkpos
        · exfalso
          subst hk0
          have hΓ2 : Γ2 = Γ := by cases hks; exact he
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
            fun hc => hnth ⟨σ, hσI, y, hy, hc⟩
          have := (no_thick_pair h hgen hw0 hP hσy hpb hnt' (htop σ hσI)).2
          linarith
        · have hstrict := msteps_strictS hks hkpos
          rw [he] at hstrict hle2
          exact measS_lt hw0 hP hle2 hstrict
      · exact lt_of_le_of_lt (measS_le hw0 hP hle2) hlt1
    obtain ⟨Γ3, c2, t2, d2, s2, hrest, -, himpl2⟩ := ihN _ (hN ▸ hprog2) Γ2 rfl hH2
    obtain ⟨c2', hrest'⟩ := call_map2S hrest
    refine ⟨Γ3, c1 + (kr + 1) + c2, t1 + t2, d1 + d2 + if s2 then 1 else 0, true,
      .episode hpos hnth htop hy hcard hsub hred hkk hrest, Or.inr ?_, fun budget hb => ?_⟩
    · exact lt_of_le_of_lt (measS_le hw0 hP (callS_frame h hgen (call_mapS hrest')).2) (hN ▸ hprog2)
    · have h1 := himpl1 budget (by omega)
      rw [accelVS_episode hpos (by omega) hcapΓ hth hyv hy h1 hres (by omega), himpl2 _ (by omega)]
      congr 2; omega

/-- **The computable symmetrizable ACCEL-R in polynomially many charged steps.** From a valid state with heights
`≤ H₀`, the loop with any budget `≥ c` returns the simple system `w0·Π` (up to a permutation), where
`c ≤ n·L + Σ_{r=1}^{n-1} (ubdS(r, Bn) + 1)·(n·L + 1)`, `L = log₂(H₀/h_min)`. -/
theorem accel_implS_poly (Γ : StS d B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : StS d B φ) (c : ℕ), (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * L hmin H0 + usum (fun r => ubdS r Bn + 1) n * (n * L hmin H0 + 1) ∧
      ∀ budget, c ≤ budget →
        accelVS (symz d B) O X cap R F Ub budget Finset.univ Γ.1 = some (Γ'.1, budget - c) := by
  obtain ⟨Γ', c, t, e, s, hcall, -, himpl⟩ :=
    accel_implS h hgen hw0 hP hm hmle H0 hBn O hX cap hcap hR hF hUb Finset.univ Γ hH
  obtain ⟨c', hsysUG⟩ := call_map2S hcall
  have hsys := call_mapS hsysUG
  refine ⟨Γ', c, accel_endS h hw0 hP hsys, ?_, himpl⟩
  have hpot := pot_le (PsiS d B φ hmin) (fun I Γ Γ1 hth => psiS_thick h hgen hm hth)
    (fun S y Γ Γ1 k hr => psiS_red hm hr)
    (fun I Γ y Γ1 Γ2 k c1 t1 d1 s1 htop hy hsub hr hp hnt =>
      consecutiveS h hgen hw0 hP hm htop hy hsub hr hp hnt) hsys
  have hΨ' : 0 ≤ PsiS d B φ hmin Γ' := Finset.sum_nonneg fun i _ => L_nonneg hm (hmle _ (Γ'.2.pos i))
  have hΨ : PsiS d B φ hmin Γ ≤ n * L hmin H0 := by
    unfold PsiS
    calc ∑ i, L hmin (ev φ (Γ.1 i)) ≤ ∑ _i : Fin n, L hmin H0 :=
          Finset.sum_le_sum fun i _ => L_mono hm (Γ.2.pos i).2 (hH i)
      _ = n * L hmin H0 := by simp
  have hc := cost_le hcall
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have htd : ((t + e : ℕ) : ℝ) ≤ n * L hmin H0 := by linarith
  have hb := bool_le_one s
  have hcR : (c : ℝ) ≤ t + usum (fun r => ubdS r Bn + 1) n * (t + e + (if s then 1 else 0 : ℕ)) := by
    exact_mod_cast hc
  have hU : (0 : ℝ) ≤ usum (fun r => ubdS r Bn + 1) n := Nat.cast_nonneg _
  have hs : ((if s then 1 else 0 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hb
  push_cast at htd
  have ht : (t : ℝ) ≤ n * L hmin H0 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  calc (c : ℝ) ≤ t + usum (fun r => ubdS r Bn + 1) n * (t + e + (if s then 1 else 0 : ℕ)) := hcR
    _ ≤ n * L hmin H0 + usum (fun r => ubdS r Bn + 1) n * (n * L hmin H0 + 1) := by
        have : (t : ℝ) + e + ((if s then 1 else 0 : ℕ) : ℝ) ≤ n * L hmin H0 + 1 := by linarith
        nlinarith

end Impl

end QuiverMutation.SkewUG.AccS
