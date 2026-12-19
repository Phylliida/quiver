import QuiverMutation.Paper.Time.CapRow

/-!
# Remark 8.4, capped variant: correctness

* `step6R row`, `runCB_eq_true_row`: step 6 and the meaning of a yes of a run, for every row procedure;
* `runCB_mono`, `algCB_mono`, `componentsCB_mono`: a row procedure whose yes implies the yes of another gives a
  run / algorithm whose yes implies the other's;
* `runCap_complete`: on a connected mutation-acyclic input with `S` indefinite, the run with capped rows says yes:
  the row of `rem_8_4_cost` (the run guaranteed by Theorem 6.3) is not abandoned and passes the check.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly Costed

variable {n m : ℕ}

/-- Step 6 (values) for a row procedure `row` (`step6V D = step6R D.row`). -/
def step6R (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) (U : Mat (m + 1)) (θ t Mq : ℚ) : Bool :=
  (List.range' 1 (m + 2)).any fun j =>
    (List.finRange (m + 1)).all (fun i => decide (trialQ U θ t Mq j i ≠ 0)) &&
      (row U (trialQ U θ t Mq j)).val

lemma step6C_val_row (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) (U : Mat (m + 1)) (θ t Mq : ℚ) :
    (step6C row U θ t Mq).val = step6R row U θ t Mq := by
  simp only [step6C, anyCo_val, step6R, val_bind, val_tick]
  congr 1; funext j
  cases hc : (List.finRange (m + 1)).all (fun i => decide (trialQ U θ t Mq j i ≠ 0)) <;> simp [hc]

/-- What a yes of a run means, for every row procedure (as `runCB_eq_true`). -/
theorem runCB_eq_true_row {mb : ℕ → ℕ → ℕ} {row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool} {B : Mat (m + 1)} :
    (runCB mb row B).val = true ↔
    fCheck B = true ∧ ∃ lo c o, rootLo (fList B) (PB B) = some lo ∧ colQ (thB B) (adjMQ B (tB B lo)) = some c ∧
      (∀ i, sgnQ (thB B) (adjMQ B (tB B lo) i c) ≠ 0) ∧ topoOrd (relZ B (sB B lo c)) = some o ∧
      detCheck (companionAt B o) (fList B) = true ∧ step5Q (companionAt B o) (thB B) (tB B lo) = true ∧
      step6R row (companionAt B o) (thB B) (tB B lo) (Mn (m + 1) (betaB B)) = true := by
  constructor
  · intro h
    unfold runCB at h
    simp only [val_bind, val_tick] at h
    split_ifs at h with h1
    refine ⟨by simpa using h1, ?_⟩
    simp only [val_bind, val_tick, rootLoC_val] at h
    split at h
    · simp at h
    · rename_i lo hlo
      simp only [val_bind, val_tick] at h
      split at h
      · simp at h
      · rename_i c hc
        split_ifs at h with h2
        simp only [val_bind, val_tick] at h
        split at h
        · simp at h
        · rename_i o ho
          simp only [val_bind, val_tick] at h
          split_ifs at h with h3 h4
          simp only [val_bind, val_tick, step6C_val_row] at h
          refine ⟨lo, c, o, hlo, hc, fun i => ?_, ho, by simpa using h3, by simpa using h4, h⟩
          intro h0
          apply h2
          rw [List.any_eq_true]
          exact ⟨i, List.mem_finRange i, by simpa using h0⟩
  · rintro ⟨h1, lo, c, o, hlo, hc, hz, ho, h3, h4, h5⟩
    unfold runCB
    simp only [val_bind, val_tick]
    rw [if_neg (by simpa using h1)]
    simp only [val_bind, val_tick, rootLoC_val, hlo, hc]
    rw [if_neg (by
      rw [List.any_eq_true]; rintro ⟨i, -, hi⟩; exact hz i (by simpa using hi))]
    simp only [val_bind, val_tick, ho]
    rw [if_neg (by simpa using h3)]
    simp only [val_bind, val_tick]
    rw [if_neg (by simpa using h4)]
    simp only [val_bind, val_tick, step6C_val_row]
    exact h5

/-- **Completeness of the capped run**: a connected mutation-acyclic `B` with `S` indefinite gets the answer yes
from the run with capped rows (Remark 8.4: the run guaranteed by Theorem 6.3 is not abandoned). -/
theorem runCap_complete (mb : ℕ → ℕ → ℕ) {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (hma : MutationAcyclic B) (hS : Indefinite (Smat B)) : (runCB mb rowCapC B).val = true := by
  obtain ⟨ρ, ⟨F0, hF0, hρ0, h1, hmult0⟩, ⟨z0, hz00, hz0⟩, hall⟩ := thm_4_8 hB hconn hma hS
  have hρne : ρ ≠ 0 := by linarith
  obtain ⟨-, -, ⟨o0, ho0⟩, hall0⟩ := hall z0 hz00 hz0
  obtain ⟨hcomp0, -, Q0, L0, hst0, hfr0⟩ := hall0 o0 ho0
  have hF0eq : F0 = fU (companionAt B o0) := poly_unique hF0 (fIsPoly_fU hB hconn hcomp0).2.2
  subst hF0eq
  have h60 : Setting6 (companionAt B o0) Q0 L0 := ⟨companionAt_isUnitri B o0, hst0, hfr0⟩
  have hn : 2 ≤ m + 1 := h60.stand.two_le
  have hm : 1 ≤ m := by omega
  set β := betaB B
  have hβ1 : 1 ≤ β := one_le_betaB B
  have hβB : ∀ a b, |B a b| ≤ β := fun a b => abs_le_betaB B a b
  have hU0 : IsUnitri (companionAt B o0) := companionAt_isUnitri B o0
  have hβU0 : ∀ a b, a ≠ b → |companionAt B o0 a b| ≤ β := companionAt_abs_le hβB o0
  obtain ⟨η0, ξ0, hP0⟩ := exists_perron_at h60 hρ0
  obtain ⟨-, hK0, -⟩ := lemma_6_1 h60 hP0
  -- step 3: `f` is monic of degree `n`
  have hchk : fCheck B = true := (fCheck_spec hB hconn).2 ⟨_, fIsPoly_fU hB hconn hcomp0⟩
  obtain ⟨hFm, hlen⟩ := fCheck_monic hchk
  have hFeq : LP.toPoly (fList B) = fU (companionAt B o0) :=
    FIsPoly.unique ((fCheck_spec hB hconn).1 hchk) (fIsPoly_fU hB hconn hcomp0)
  have hreal : rP (fList B) = realP (fU (companionAt B o0)) := by rw [← hFeq]; rfl
  -- the isolation succeeds
  have hsimple : (derivative (realP (fU (companionAt B o0)))).eval ρ ≠ 0 := by
    intro hd
    have hF' : realP (fU (companionAt B o0)) ≠ 0 := by rw [← hreal]; exact rP_ne_zero hFm.toPoly_ne
    have := (one_lt_rootMultiplicity_iff_isRoot hF').2 ⟨hρ0.1, hd⟩
    omega
  have hρD := rho_le_Dn hU0 hβU0 hρ0.1
  have hρ1 := rho_sub_one_ge_H h60 hβU0 hρ0
  have hδ := delta_le (m + 1) β
  have hg := margin_gap (β := β) hn
  have hH := two_le_Hn (β := β) hn
  have hHpos : (0 : ℝ) < (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 8) := by positivity
  have hsmallδ : (2 : ℝ) / 2 ^ (PB B) < (Hn (m + 1) β : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
    have h5 : ((Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 8))⁻¹ ≤ ((Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 5))⁻¹ :=
      inv_anti₀ (by positivity) (pow_mono' (by linarith) (by omega))
    have : (0 : ℝ) < (Hn (m + 1) β : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := zpow_pos (by linarith) _
    unfold PB; linarith
  have hx0 : gridX (PB B) 0 < ρ := by
    rw [gridX_eq]
    have : (2 * ((0 : ℕ) : ℝ) + 1) / 2 ^ (PB B) ≤ 2 / 2 ^ (PB B) := by
      apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hsep := sep_multiple hU0 hn hβ1 hβU0 hρ0 hρD hρ1 hsimple (δ := 2 / 2 ^ (PB B)) (by positivity) le_rfl
  have htop : IsTop (rP (fList B)) ρ := by rw [hreal]; exact ⟨hρ0.1, hρ0.2⟩
  obtain ⟨lo, hlo, hiso⟩ := rootLo_isSome hFm (one_le_PB B) htop hx0 (by rw [hreal]; exact hsep)
  -- step 3: the column
  have hsgM := adjM_signs_exact hB hconn hm o0 hρ0.1 hiso.lo_lt hiso.le_hi
  have hadj0 : adjM B ρ ≠ 0 := adjM_ne_zero hB hconn hcomp0 hρne hK0
  obtain ⟨i0, c0, hic⟩ : ∃ i c, adjM B ρ i c ≠ 0 := by
    by_contra hc; push Not at hc; exact hadj0 (by ext i c; exact hc i c)
  have hθ0 : thB B ≤ |adjMQ B (tB B lo) i0 c0| := by
    rw [← sgnQ_ne_zero_iff, hsgM]; simpa using hic
  obtain ⟨c, hc⟩ := colQ_isSome hθ0
  obtain ⟨ic, hic'⟩ := colQ_spec hc
  have hzc : adjM B ρ ic c ≠ 0 := by
    have := (sgnQ_ne_zero_iff _ _).2 hic'; rw [hsgM] at this; simpa using this
  set z := zCol B ρ c with hzdef
  have hz0' : z ≠ 0 := fun e => hzc (by have := congrFun e ic; simpa [hzdef, zCol] using this)
  have hker : pencilM B (Plane.Laurent.coeff B) ρ *ᵥ z = 0 := by
    have hdet : (pencilM B (Plane.Laurent.coeff B) ρ).det = 0 := by
      rw [← fPen, (fIsPoly_fU hB hconn hcomp0).2.2 ρ hρne]; exact hρ0.1
    ext i
    have := congrFun (congrFun (mul_adjugate (pencilM B (Plane.Laurent.coeff B) ρ)) i) c
    rw [hdet, zero_smul] at this
    simpa [mulVec, dotProduct, mul_apply, hzdef, zCol, adjM] using this
  obtain ⟨hznz, hacyc, -, hallo⟩ := hall z hz0' hker
  have hzsg : ∀ i, sgnQ (thB B) (adjMQ B (tB B lo) i c) ≠ 0 := fun i => by
    rw [hsgM]; simpa using hznz i
  have hs : sB B lo c = fun i => sgnZ (z i) := by
    funext i; simp only [sB]; rw [hsgM]; exact sZ_sign (hznz i)
  have hrel : relZ B (sB B lo c) = UstarRel B z := by
    funext i j; rw [hs]; rfl
  -- step 4
  obtain ⟨o, ho⟩ := topoOrd_isSome (E := relZ B (sB B lo c)) (by rw [hrel]; exact hacyc)
  have hext : ∀ i j, UstarRel B z i j → opos o i < opos o j := by
    rw [← hrel]; exact topoOrd_some ho
  obtain ⟨hcomp, hpass, Q, L, hst, hfr⟩ := hallo o hext
  set U := companionAt B o
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hβU : ∀ a b, a ≠ b → |U a b| ≤ β := companionAt_abs_le hβB o
  have hFU : FIsPoly B (fU U) := fIsPoly_fU hB hconn hcomp
  have hfUU : fU (companionAt B o0) = fU U := FIsPoly.unique (fIsPoly_fU hB hconn hcomp0) hFU
  rw [hfUU] at hρ0 hmult0 hreal hFeq
  have hdegF : (rP (fList B)).natDegree ≤ m + 1 := by have := hFm.natDegree; omega
  have hdc : detCheck U (fList B) = true := (detCheck_iff hU hβ1 hβU hdegF).2 hFeq.symm
  -- step 5
  have h6 : Setting6 U Q L := ⟨hU, hst, hfr⟩
  obtain ⟨η, ξ, hP⟩ := exists_perron_at h6 hρ0
  obtain ⟨-, hK, hx, hxne, heig⟩ := lemma_6_1 h6 hP
  have hPR : PerronRoot U ρ := ⟨hρ0, h1, hmult0⟩
  obtain ⟨-, ηs, hηs, hsts⟩ := def_4_5_any hU hpass hPR hxne heig
  have hsgK := K_signs_exact (B := B) hm o hρ0.1 hiso.lo_lt hiso.le_hi
  have h5 : step5Q U (thB B) (tB B lo) = true := (step5Q_iff hsgK).2 ⟨hK, hx, ηs, hηs, hsts⟩
  -- step 6: Theorem 6.3
  set w : ℕ → Vec (m + 1) := fun j => trialQ U (thB B) (tB B lo) (Mn (m + 1) β) j
  have hρh : ((tB B lo : ℚ) : ℝ) ≤ ρ := by rw [tB, rhoHat_cast]; exact hiso.lo_lt.le
  have hρh' : ρ - ((tB B lo : ℚ) : ℝ) ≤ (Hn (m + 1) β : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) / (2 * Dn (m + 1) β) := by
    apply eps_ok hn
    rw [tB, rhoHat_cast]
    have := gridX_succ (PB B) lo
    have := hiso.le_hi
    unfold PB at *; linarith
  have hw : ∀ j, 1 ≤ j → j ≤ m + 1 + 1 → ∀ i,
      |(w j i : ℝ) - Mn (m + 1) β * (xRow U ρ i - tj (m + 1) (tB B lo) j * yRow U ρ i)| ≤ 1 :=
    fun j hj1 hj2 i => trial_round hm o hρ0.1 hiso.lo_lt hiso.le_hi hK hj1 hj2 i
  obtain ⟨j, hj1, hj2, hw0, ⟨W, hW⟩, -, hcapeq⟩ := rem_8_4_cost h6 hβU hρ0 hρh hρh' w hw
  obtain ⟨-, hfrV⟩ := prop_5_4 hU hw0 hW
  have hgood := goodV_of_frames hB hconn o hfr hst hfrV
  have hK : capK U = 2 ^ (2 * Z63 (m + 1) β) := by rw [capK, betaB_companionAt hB o]
  have hrow : (rowCapC U (w j)).val = true := rowCapC_of_cap hU hw0 (by rw [hK]; exact hcapeq) hW hgood
  have h6V : step6R rowCapC U (thB B) (tB B lo) (Mn (m + 1) β) = true := by
    unfold step6R
    rw [List.any_eq_true]
    refine ⟨j, List.mem_range'.2 ⟨j - 1, by omega, by omega⟩, ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun i _ => by simpa using hw0 i, hrow⟩
  exact runCB_eq_true_row.2 ⟨hchk, lo, c, o, hlo, hc, hzsg, ho, hdc, h5, h6V⟩

/-! ### Monotonicity in the row procedure -/

section Mono

variable {row₁ row₂ : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool}
  (h : ∀ {k : ℕ} (U : Mat k) (w : Vec k), IsUnitri U → (∀ ℓ, w ℓ ≠ 0) → (row₁ U w).val = true →
    (row₂ U w).val = true)
include h

lemma step6R_mono {U : Mat (m + 1)} (hU : IsUnitri U) {θ t Mq : ℚ} (h1 : step6R row₁ U θ t Mq = true) :
    step6R row₂ U θ t Mq = true := by
  unfold step6R at h1 ⊢
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h1 ⊢
  obtain ⟨j, hj, hall, hr⟩ := h1
  exact ⟨j, hj, hall, h _ _ hU (fun i => by simpa using hall i (List.mem_finRange i)) hr⟩

lemma runCB_mono {mb mb' : ℕ → ℕ → ℕ} {B : Mat (m + 1)} (h1 : (runCB mb row₁ B).val = true) :
    (runCB mb' row₂ B).val = true := by
  rw [runCB_eq_true_row] at h1 ⊢
  obtain ⟨hf, lo, c, o, hlo, hc, hz, ho, h3, h4, h5⟩ := h1
  exact ⟨hf, lo, c, o, hlo, hc, hz, ho, h3, h4, step6R_mono h (companionAt_isUnitri B o) h5⟩

lemma algCB_mono {mb mb' : ℕ → ℕ → ℕ} {B : Mat (m + 1)} (h1 : (algCB mb row₁ B).val = true) :
    (algCB mb' row₂ B).val = true := by
  unfold algCB at h1 ⊢
  simp only [val_bind, val_tick] at h1 ⊢
  split_ifs at h1 ⊢
  · simp only [anyCo_val, List.any_eq_true] at h1 ⊢
    obtain ⟨v, hv, h'⟩ := h1
    exact ⟨v, hv, runCB_mono h h'⟩
  · exact runCB_mono h h1

lemma algConnCB_mono {mb mb' : ℕ → ℕ → ℕ} : ∀ {k : ℕ} (B : Mat k), (algConnCB mb row₁ B).val = true →
    (algConnCB mb' row₂ B).val = true
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, _, h1 => algCB_mono h h1

lemma componentsCB_mono {mb mb' : ℕ → ℕ → ℕ} : ∀ (n : ℕ) (B : Mat n), (componentsCB mb row₁ n B).val = true →
    (componentsCB mb' row₂ n B).val = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B h1
    cases n with
    | zero => rw [componentsCB]; rfl
    | succ n =>
      rw [componentsCB] at h1 ⊢
      simp only [val_bind, val_tick] at h1 ⊢
      cases hc : (algConnCB mb row₁ (Comp.subM B (Comp.closure B 0))).val with
      | false => rw [hc] at h1; simp at h1
      | true =>
        rw [hc] at h1
        rw [algConnCB_mono h _ hc]
        simp only [if_true] at h1 ⊢
        exact ih _ (Comp.length_compl_lt B) _ h1

end Mono

/-- The components, for every row procedure (as `componentsCB_val`). -/
theorem componentsCB_val_row (mb : ℕ → ℕ → ℕ) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) :
    ∀ (n : ℕ) (B : Mat n), (componentsCB mb row n B).val =
      Dyadic.decideCompD (fun B => (algConnCB mb row B).val) n B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B
    cases n with
    | zero => rw [componentsCB, Dyadic.decideCompD]; rfl
    | succ n =>
      rw [componentsCB, Dyadic.decideCompD]
      simp only [val_bind, val_tick]
      cases (algConnCB mb row (Comp.subM B (Comp.closure B 0))).val with
      | false => rfl
      | true => exact ih _ (Comp.length_compl_lt B) _

/-- A capped row's yes implies the uncapped row's yes. -/
lemma rowCapC_le {k : ℕ} (U : Mat k) (w : Vec k) (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0)
    (h : (rowCapC U w).val = true) : (runCheckCB mulBill U w).val = true :=
  (runCheckCB_val hU hw mulBill).2 (rowCapC_sound hU hw h)

/-- Correctness of the capped variant on a connected quiver. -/
theorem algConnCap_iff (mb : ℕ → ℕ → ℕ) {k : ℕ} (B : Mat k) (hB : IsSkew B) (hconn : IsConnected B) :
    (algConnCB mb rowCapC B).val = true ↔ MutationAcyclic B := by
  match k, B with
  | 0, B => exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | 1, B =>
    refine iff_of_true rfl ⟨[], 1, fun i j hij => ?_⟩
    exact absurd hij (by fin_cases i; fin_cases j; decide)
  | k + 2, B =>
    constructor
    · intro h1
      have h2 : (algCB mulBill (runCheckCB mulBill) B).val = true := algCB_mono rowCapC_le h1
      have e : (algCB mulBill (runCheckCB mulBill) B).val = algV (descOpsB mulBill) B :=
        algCB_val mulBill (descOpsB mulBill) B
      rw [e] at h2
      exact (algV_iff _ hB hconn).1 h2
    · intro hma
      show (algCB mb rowCapC B).val = true
      unfold algCB
      simp only [val_bind, val_tick]
      split_ifs with hpsd
      · rw [psd_iff hB] at hpsd
        rw [anyCo_val, List.any_eq_true]
        obtain ⟨v, hv⟩ := (cor_7_3 hB hconn hpsd).1.1 hma
        obtain ⟨hind, hc⟩ := lemma_7_1_c hB v
        exact ⟨v, List.mem_finRange v, runCap_complete mb (Leaf.isSkew_leafExt hB _) (hc hconn) hv hind⟩
      · have hpsd' : ¬ (toReal (Smat B)).PosSemidef := by rw [← psd_iff hB]; simpa using hpsd
        exact runCap_complete mb hB hconn hma (indefinite_of_not_psd hB hpsd')

/-- **Remark 8.4, capped variant**: Algorithm 8.1 on each connected component, step 6 running the abandoning descent
`descentCapC U w_j K` (`K = 2^{2·Z63 n β}`) instead of Algorithm 5.2. -/
def algCapC (B : Mat n) : Costed Bool := componentsCB mulBill rowCapC n B

/-- **Remark 8.4: the capped variant decides mutation-acyclicity.** Yes answers are correct (`descentCapC_sound`),
and on a mutation-acyclic input the run guaranteed by Theorem 6.3 is not abandoned (`rem_8_4_cost`). -/
theorem rem_8_4_capped {B : Mat n} (hB : IsSkew B) : (algCapC B).val = true ↔ MutationAcyclic B := by
  rw [algCapC, componentsCB_val_row]
  exact Dyadic.decideCompD_iff _ (fun B hs hc => algConnCap_iff mulBill B hs hc) n B hB

end QuiverMutation.Paper
