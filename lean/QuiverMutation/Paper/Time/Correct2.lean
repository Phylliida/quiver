import QuiverMutation.Paper.Time.Correct1

/-!
# Completeness of the computable run of Algorithm 8.1

* `adjM_signs_exact`: on mutation-acyclic inputs (where `f = f_{U₀}`) the sign decisions for `adj M(ρ)` are exact;
* `runV_complete`: a connected mutation-acyclic `B` with `S` indefinite gets the answer yes;
* `algV_iff`: Algorithm 8.1 (computable values, with step 2) decides mutation-acyclicity of connected quivers.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly

variable {n m : ℕ}

lemma rho_le_Dn {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβU : ∀ a b, a ≠ b → |U a b| ≤ β) {ρ : ℝ}
    (hρ : (realP (fU U)).IsRoot ρ) : ρ ≤ Dn n β := by
  have := roots_le_D hU hβU (z := (ρ : ℂ)) (by
    rw [isRoot_map_iff_aeval, aeval_ofReal, (realP_isRoot_iff _ _).1 hρ, Complex.ofReal_zero])
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  exact (le_abs_self ρ).trans this

/-- **Exact signs for `adj M(ρ)`** when `f = f_{U₀}` for some order. -/
theorem adjM_signs_exact {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) (hm : 1 ≤ m)
    (o0 : Equiv.Perm (Fin (m + 1))) {ρ : ℝ} (hρ : (realP (fU (companionAt B o0))).IsRoot ρ) {lo : ℕ}
    (hlo : gridX (PB B) lo < ρ) (hhi : ρ ≤ gridX (PB B) (lo + 1)) (i j : Fin (m + 1)) :
    sgnQ (thB B) (adjMQ B (tB B lo) i j) = SignType.sign (adjM B ρ i j) := by
  set β := betaB B
  have hn : 2 ≤ m + 1 := by omega
  have hU0 : IsUnitri (companionAt B o0) := companionAt_isUnitri B o0
  have hβ1 : 1 ≤ β := one_le_betaB B
  have hβB : ∀ a b, |B a b| ≤ β := fun a b => abs_le_betaB B a b
  have hβU : ∀ a b, a ≠ b → |companionAt B o0 a b| ≤ β := companionAt_abs_le hβB o0
  have hsmall := isSmall_adjM hB hconn o0 hβB hn hρ i j
  have hmarg : adjM B ρ i j ≠ 0 → (Hn (m + 1) β : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) ≤ |adjM B ρ i j| :=
    fun h0 => lemma_6_2_b hU0 hρ h0 hsmall
  have hρD := rho_le_Dn hU0 hβU hρ
  have hx1 : (1 : ℝ) < gridX (PB B) lo := one_lt_gridX _ _
  have hD1 : (1 : ℝ) ≤ Dn (m + 1) β := by have := Dn_ge (m + 1) β (by omega); linarith
  have hβR : ∀ a b, |(B a b : ℝ)| ≤ (β : ℝ) := fun a b => by exact_mod_cast hβB a b
  have hlip := adjM_lip hB hconn hm hβR (T := Dn (m + 1) β) (t := gridX (PB B) lo) (t' := ρ) hD1 hx1.le
    (by linarith) (by linarith) hρD i j
  have hd : |gridX (PB B) lo - ρ| ≤ 2 / 2 ^ (PB B) := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    have := gridX_succ (PB B) lo; linarith
  have hLM := LM_le (n := m + 1) (β := β) hn hβ1
  have hs := small_of_lip (β := β) hn hLM (abs_nonneg _) hd
  have hg := margin_gap (β := β) hn
  refine sgnQ_exact (n := m + 1) (β := β) (by omega) hmarg ?_
  rw [adjMQ_cast, tB, rhoHat_cast]
  exact lt_of_le_of_lt (hlip.trans hs) hg

/-- The check of step 6 passes on the output of a descent that is a frame, when `U` has a frame `(E, L)` with
`G_E` indefinite. -/
lemma goodV_of_frames {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) (o : Equiv.Perm (Fin (m + 1)))
    {Q L W E' : Mat (m + 1)} (hfr : Frames.IsFrame (companionAt B o) Q L) (hst : Standing Q)
    (hfrV : IsFrame (companionAt B o) (Wᵀ * companionAt B o * W) E') :
    GoodV (Wᵀ * companionAt B o * W) := by
  have hU : IsUnitri (companionAt B o) := companionAt_isUnitri B o
  have hUconn : IsConnected ((companionAt B o)ᵀ - companionAt B o) := by
    have e : (companion (relabel o B))ᵀ - companion (relabel o B) = relabel o B :=
      companion_transpose_sub' (fun i j => hB (o i) (o j))
    rw [companionAt, e]; exact isConnected_relabel hconn o
  have hGU : Indefinite (companionAt B o + (companionAt B o)ᵀ) := by
    have hdetL : L.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hfr.1
      rw [det_mul, det_mul, det_transpose, h0, det_unitri hU] at this
      simp at this
    have := indefinite_congr hdetL hst.indef
    convert this using 1
    rw [← hfr.1]; simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  have hGV : Indefinite ((Wᵀ * companionAt B o * W) + (Wᵀ * companionAt B o * W)ᵀ) := by
    have hdetW : W.det ≠ 0 := by
      intro h0
      have := det_unitri hfrV.1.1
      rw [det_mul, det_mul, det_transpose, h0] at this
      simp at this
    have := indefinite_congr hdetW hGU
    convert this using 1
    simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  exact ⟨isConnected_of_frame hfrV hU hUconn, hGV⟩

/-- **Completeness**: a connected mutation-acyclic `B` with `S` indefinite gets the answer yes. -/
theorem runV_complete (D : DescOps) {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (hma : MutationAcyclic B) (hS : Indefinite (Smat B)) : runV D B = true := by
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
  obtain ⟨⟨j, hj1, hj2, hH⟩, -⟩ := thm_6_3 h6 hβU hρ0 hρh hρh' w hw
  have hw0 := hH.ne_zero
  obtain ⟨-, W, hW, -⟩ := thm_5_11 hU hH
  obtain ⟨-, hfrV⟩ := prop_5_4 hU hw0 hW
  have hgood := goodV_of_frames hB hconn o hfr hst hfrV
  have hrow : (D.row U (w j)).val = true :=
    (D.row_val hU hw0).2 ⟨W, hW, hgood⟩
  have h6V : step6V D U (thB B) (tB B lo) (Mn (m + 1) β) = true := by
    unfold step6V
    rw [List.any_eq_true]
    refine ⟨j, List.mem_range'.2 ⟨j - 1, by omega, by omega⟩, ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun i _ => by simpa using hw0 i, hrow⟩
  exact runV_eq_true.2 ⟨hchk, lo, c, o, hlo, hc, hzsg, ho, hdc, h5, h6V⟩

/-! ### Algorithm 8.1 with step 2, and on every input -/

/-- **Algorithm 8.1 (computable values) decides mutation-acyclicity** of connected quivers. -/
theorem algV_iff (D : DescOps) {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    algV D B = true ↔ MutationAcyclic B := by
  unfold algV
  split_ifs with hpsd
  · rw [psd_iff hB] at hpsd
    rw [List.any_eq_true]
    constructor
    · rintro ⟨v, -, hv⟩
      exact lemma_7_1_a hB v (runV_sound D (Leaf.isSkew_leafExt hB _) hv)
    · intro hma
      obtain ⟨v, hv⟩ := (cor_7_3 hB hconn hpsd).1.1 hma
      obtain ⟨hind, hc⟩ := lemma_7_1_c hB v
      exact ⟨v, List.mem_finRange v, runV_complete D (Leaf.isSkew_leafExt hB _) (hc hconn) hv hind⟩
  · have hpsd' : ¬ (toReal (Smat B)).PosSemidef := by rw [← psd_iff hB]; simpa using hpsd
    exact ⟨runV_sound D hB, fun hma => runV_complete D hB hconn hma (indefinite_of_not_psd hB hpsd')⟩

/-- Algorithm 8.1 on a connected quiver (values); quivers with at most one vertex are acyclic. -/
def algConnV (D : DescOps) : ∀ {k : ℕ}, Mat k → Bool
  | 0, _ => true
  | 1, _ => true
  | _ + 2, B => algV D B

lemma algConnV_iff (D : DescOps) {k : ℕ} (B : Mat k) (hB : IsSkew B) (hconn : IsConnected B) :
    algConnV D B = true ↔ MutationAcyclic B := by
  match k, B with
  | 0, B => exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | 1, B =>
    refine iff_of_true rfl ⟨[], 1, fun i j hij => ?_⟩
    exact absurd hij (by fin_cases i; fin_cases j; decide)
  | k + 2, B => exact algV_iff D hB hconn

/-- **The algorithm of Theorem 1.1** (values): Algorithm 8.1 on each connected component. -/
def algMainV (D : DescOps) (B : Mat n) : Bool := Dyadic.decideCompD (algConnV D) n B

/-- **Correctness of the computable algorithm**: it decides mutation-acyclicity of every skew-symmetric `B`. -/
theorem algMainV_iff (D : DescOps) {B : Mat n} (hB : IsSkew B) : algMainV D B = true ↔ MutationAcyclic B :=
  Dyadic.decideCompD_iff (algConnV D) (fun B hB hc => algConnV_iff D B hB hc) n B hB

end QuiverMutation.Paper
