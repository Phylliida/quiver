import QuiverMutation.SimpleDesc.Kinds

/-!
# SDESC: affine marks, kinds II and III (§§7–8)

* `SF.shift_affine`: a shift with a PSD component `C` makes `C` affine with null vector `δ`;
* `SF.forced_shift` (**(L)**): if an affine block `J ∋ i` of small height has `L_* ≤ R_*/2` at a step with pivot `i`
  and PSD component, that step is a shift with `δ = d`, hence `L_* > 0`;
* `SF.affine_interval` (**Lemma 7.3**): `F/2 + 2P + 2cL_* ≤ 4N Q²` and `T_j ≤ c d_j + d_j √(2NF)`;
* `SF.c_lt_one` (**(G)**): if `4g ≥ H_*` then `c < 1`.
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equal bins: `4 (w − v) < v` (for `1 ≤ v ≤ w`). -/
lemma drop_lt_of_bin_eq' {v w : ℤ} (hv : 1 ≤ v) (hvw : v ≤ w) (h : bin v = bin w) : 4 * (w - v) < v := by
  have h1 := pow_lt_of_bin_eq hv hvw h
  by_contra hc; push_neg at hc
  have h4 : 5 * v ≤ 4 * w := by linarith
  have : (5 * v) ^ 4 ≤ (4 * w) ^ 4 := pow_le_pow_left₀ (by omega) h4 4
  nlinarith [pow_pos (show (0 : ℤ) < v by omega) 4]

namespace SF

variable {D : SD ι} {μ : ℤ} {ℓ : ℕ} (hF : SF D μ ℓ)
include hF

lemma piv_mem_V_of_C {ρ : ℕ} {c : ι} (hc : c ∈ D.C ρ) : D.piv ρ ∈ D.V ρ := by
  classical
  have := mem_filter.1 hc
  by_contra hni
  rcases Relation.ReflTransGen.cases_head this.2 with h | ⟨b, hb, -⟩
  · exact hni (h ▸ this.1)
  · exact hni hb.1

lemma C_sub_S (ρ : ℕ) : D.C ρ ⊆ D.S := (comp_subset _ _ _).trans (filter_subset _ _)

/-- A shift with PSD component: the component is affine with null vector `δ`. -/
lemma shift_affine {ρ : ℕ} (hρ : ρ < ℓ) (hk : 1 ≤ D.k ρ) (hpsd : PSDJ D.G (D.C ρ)) :
    AffB D.G (D.C ρ) (D.δ ρ) := by
  have hG := hF.gcm
  obtain ⟨-, -, -, hδ0, hsupp, hδi, hgv⟩ := hF.shift ρ hρ hk
  have hs : ∀ c, c ∉ D.C ρ → D.δ ρ c = 0 := fun c hc => by
    by_contra h; exact hc (hsupp c h)
  have hQ : Q D.G (D.δ ρ) (D.δ ρ) ≤ 0 := by
    rw [Q_eq_sum_gv hG]
    refine Finset.sum_nonpos fun c _ => ?_
    by_cases h : D.δ ρ c = 0
    · rw [h, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hδ0 c) (hgv c (hF.C_sub_S ρ (hsupp c h)))
  have hQ0 : Q D.G (D.δ ρ) (D.δ ρ) = 0 := le_antisymm hQ (hpsd _ hs)
  have hcon : CutConn D.G (D.C ρ) := comp_cutConn (fun a b => hG.symm a b) _ _
  have hne : D.δ ρ ≠ 0 := fun h => by have := congrFun h (D.piv ρ); simp at this; omega
  have hnpd : ¬ PDon D.G (D.C ρ) := fun h => by have := h _ hs hne; omega
  obtain ⟨d, hd⟩ := exists_affB hG hcon hpsd hnpd
  have hpV : D.piv ρ ∈ D.V ρ := hF.piv_mem_V_of_C (hsupp (D.piv ρ) (by omega))
  rw [(hF.srch ρ hρ d hpV hd).2 hk]
  exact hd

/-- **(L)** A forced shift. -/
lemma forced_shift {J : Finset ι} {d : ι → ℤ} (hA : AffB D.G J d) (hJne : J.Nonempty) (hJS : J ⊆ D.S)
    {s : ℕ} (hs : s < ℓ) (hi : D.piv s ∈ J) (hpsd : PSDJ D.G (D.C s))
    (hg : 4 * ∑ c, d c * D.w c < D.H s) (hL : 2 * (-∑ c, D.p s c * d c) ≤ D.R s) :
    1 ≤ D.k s ∧ 0 < -∑ c, D.p s c * d c := by
  have hG := hF.gcm
  obtain ⟨hDK, -⟩ := hF.affb J d hA hJS hJne
  have hdn : ∀ c, 0 ≤ d c := fun c => by
    by_cases hc : c ∈ J
    · exact (hA.pos c hc).le
    · rw [hA.supp c hc]
  have hRs := hF.Rpos s hs
  -- `J ⊆ V`
  have hJV : J ⊆ D.V s := by
    intro j hj
    refine mem_filter.2 ⟨hJS hj, ?_, ?_⟩
    · have hw : ∀ c, 0 ≤ d c * D.w c := fun c => by
        by_cases hc : c ∈ J
        · exact mul_nonneg (hdn c) (by have := hF.wpos c (hJS hc); omega)
        · rw [hA.supp c hc, zero_mul]
      have h1 : d j * D.w j ≤ ∑ c, d c * D.w c := Finset.single_le_sum (fun c _ => hw c) (mem_univ j)
      have h2 := hA.pos j hj; have h3 := hF.wpos j (hJS hj)
      nlinarith
    · have hsplit : ∑ c, D.p s c * d c = D.p s j * d j + ∑ c ∈ univ.erase j, D.p s c * d c := by
        exact (Finset.add_sum_erase univ (fun c => D.p s c * d c) (mem_univ j)).symm
      have hrest : ∑ c ∈ univ.erase j, D.p s c * d c ≤ D.R s * ∑ c ∈ univ.erase j, d c := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hc : c ∈ J
        · have := hF.Rmax s hs c (hJS hc)
          nlinarith [hdn c]
        · rw [hA.supp c hc]; simp
      have hDs : ∑ c ∈ univ.erase j, d c = ∑ c, d c - d j := by
        rw [← Finset.sum_erase_add _ _ (mem_univ j)]; ring
      have hdj := hA.pos j hj
      have hK : 1 ≤ D.K := by
        have := Finset.single_le_sum (fun c _ => hdn c) (mem_univ j); linarith
      by_cases hp : 0 ≤ D.p s j
      · have : 0 ≤ D.K * D.R s := mul_nonneg (by omega) hRs.le
        linarith
      · push_neg at hp
        have h1 : 2 * (D.p s j * d j) ≥ -D.R s - 2 * D.R s * (∑ c, d c - d j) := by
          rw [← hDs]; nlinarith
        have h2 : D.p s j * d j ≤ D.p s j := by nlinarith
        have : D.R s * ∑ c, d c ≤ D.K * D.R s := by nlinarith
        nlinarith
  have hJC : J ⊆ D.C s := subset_comp hA.conn hJV hi
  have hcon : CutConn D.G (D.C s) := comp_cutConn (fun a b => hG.symm a b) _ _
  have hJeq : J = D.C s := affB_eq_of_psd hG hA hJne hJC hcon hpsd
  have hA' : AffB D.G (D.C s) d := hJeq ▸ hA
  have hpV : D.piv s ∈ D.V s := hJV hi
  obtain ⟨-, h4w⟩ := hF.R_lt_H hs
  have hlim : 2 * (D.w (D.piv s) + ∑ c, d c * D.w c) ≤ D.H s := by linarith
  have hk := (hF.srch s hs d hpV hA').1 hlim (Or.inr hL)
  have hδ := (hF.srch s hs d hpV hA').2 hk
  obtain ⟨-, hLpos, -⟩ := hF.shift s hs hk
  refine ⟨hk, ?_⟩
  simp only [SD.L, hδ] at hLpos
  exact hLpos

/-- `(G T)ᵀ d = 0` for `T` supported on an affine block with null vector `d`. -/
lemma sum_gv_d {J : Finset ι} {d : ι → ℤ} (hA : AffB D.G J d) {T : ι → ℤ} (hT : ∀ c, c ∉ J → T c = 0) :
    ∑ c, gv D.G T c * d c = 0 := by
  have hG := hF.gcm
  calc ∑ c, gv D.G T c * d c = ∑ c', T c' * gv D.G d c' := by
        simp only [gv, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by rw [hG.symm c c']; ring
    _ = 0 := Finset.sum_eq_zero fun c' _ => by
        by_cases hc : c' ∈ J
        · rw [hA.null c' hc, mul_zero]
        · rw [hT c' hc, zero_mul]

omit hF in
lemma sum_eq_sum_J {J : Finset ι} (f : ι → ℝ) (hf : ∀ c, c ∉ J → f c = 0) : ∑ c, f c = ∑ c ∈ J, f c :=
  (Finset.sum_subset (subset_univ J) (fun c _ hc => hf c hc)).symm

/-- **Lemma 7.3** on an interval `[s₀, s₁)` (with `L_* = −dᵀp(s₁)`, `q = p(s₁) + G T`,
`Q = Σ_J d [q]_+ ≤ dᵀp(s₁) + Σ_J d [−p(s₀)]_+`). -/
lemma affine_interval {J : Finset ι} {d : ι → ℤ} (hA : AffB D.G J d) (hJne : J.Nonempty) (hJS : J ⊆ D.S)
    {s₀ s₁ : ℕ} (h01 : s₀ ≤ s₁) (hs₁ : s₁ ≤ ℓ) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ j ∈ J, c * d j ≤ D.Tv J s₀ s₁ j) ∧
      0 ≤ Q D.G (D.Tv J s₀ s₁) (D.Tv J s₀ s₁) ∧
      (∀ j ∈ J, (D.Tv J s₀ s₁ j : ℝ) ≤ c * d j + d j * Real.sqrt (2 * Fintype.card ι *
        (Q D.G (D.Tv J s₀ s₁) (D.Tv J s₀ s₁) : ℝ))) ∧
      ∃ Qp : ℝ, 0 ≤ Qp ∧ Qp ≤ ((∑ c', D.p s₁ c' * d c' : ℤ) : ℝ) + ∑ c' ∈ J, (d c' : ℝ) * max (-(D.p s₀ c' : ℝ)) 0 ∧
        (-∑ c', D.p s₁ c' * d c' : ℤ) ≤ (-∑ c', D.p s₀ c' * d c' : ℤ) ∧
        (Q D.G (D.Tv J s₀ s₁) (D.Tv J s₀ s₁) : ℝ) / 2 + 2 * (D.Pv J s₀ s₁ : ℝ) +
          2 * c * ((-∑ c', D.p s₁ c' * d c' : ℤ) : ℝ) ≤ 4 * Fintype.card ι * Qp ^ 2 := by
  have hG := hF.gcm
  set T := D.Tv J s₀ s₁ with hTdef
  have hT0 : ∀ c, 0 ≤ T c := hF.Tv_nonneg hs₁
  have hTs : ∀ c, c ∉ J → T c = 0 := fun c hc => SF.Tv_supp hc
  obtain ⟨c, hc0, -, hbd⟩ := affine_bound hG hA hJne hTs hT0
  have hF0 : 0 ≤ Q D.G T T := hA.psd T hTs
  have hdn : ∀ c', 0 ≤ d c' := fun c' => by
    by_cases h : c' ∈ J
    · exact (hA.pos c' h).le
    · rw [hA.supp c' h]
  obtain ⟨j₀, hj₀⟩ := hJne
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 1 ≤ N := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨j₀⟩
    simp only [N]; exact_mod_cast this
  set FR : ℝ := (Q D.G T T : ℝ)
  have hFR : 0 ≤ FR := by simp only [FR]; exact_mod_cast hF0
  set s := Real.sqrt (2 * N * FR)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * N * FR := Real.sq_sqrt (by positivity)
  have hJN : (J.card : ℝ) ≤ N := by simp only [N]; exact_mod_cast card_le_univ J
  have hsq : Real.sqrt (2 * J.card * FR) ≤ s :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hFR)
  have hb : ∀ j ∈ J, (T j : ℝ) - c * d j ≤ d j * s := fun j hj =>
    (hbd j hj).2.trans (mul_le_mul_of_nonneg_left hsq (by exact_mod_cast hdn j))
  set q : ι → ℤ := fun c' => D.p s₁ c' + gv D.G T c'
  set Ls : ℤ := -∑ c', D.p s₁ c' * d c'
  set L₀ : ℤ := -∑ c', D.p s₀ c' * d c'
  set Qp : ℝ := ∑ c' ∈ J, (d c' : ℝ) * max (q c' : ℝ) 0
  have hqd : ∑ c', q c' * d c' = -Ls := by
    simp only [q, Ls, add_mul, Finset.sum_add_distrib, hF.sum_gv_d hA hTs, neg_neg, add_zero]
  have hqp : ∀ c' ∈ J, D.p s₀ c' ≤ q c' := fun c' hc' => by
    have := hF.qmono hJS le_rfl h01 hs₁ c' hc'
    rw [Tv_self] at this
    have hz : gv D.G (0 : ι → ℤ) c' = 0 := by simp [gv]
    rw [hz, add_zero] at this; exact this
  have hQp0 : 0 ≤ Qp := Finset.sum_nonneg fun c' _ =>
    mul_nonneg (by exact_mod_cast hdn c') (le_max_right _ _)
  refine ⟨c, hc0, fun j hj => by have h := (hbd j hj).1; linarith, hF0,
    fun j hj => by linarith [hb j hj], Qp, hQp0, ?_, ?_, ?_⟩
  · -- `Q ≤ −L_* + Σ d [−p₀]_+`
    have : Qp ≤ ∑ c' ∈ J, ((d c' : ℝ) * (q c' : ℝ) + (d c' : ℝ) * max (-(D.p s₀ c' : ℝ)) 0) := by
      refine Finset.sum_le_sum fun c' hc' => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hdn c')
      have h1 : ((D.p s₀ c' : ℤ) : ℝ) ≤ q c' := by exact_mod_cast hqp c' hc'
      rcases le_or_gt 0 (q c' : ℝ) with h | h
      · rw [max_eq_left h]; linarith [le_max_right (-(D.p s₀ c' : ℝ)) 0]
      · rw [max_eq_right h.le]; linarith [le_max_left (-(D.p s₀ c' : ℝ)) 0]
    rw [Finset.sum_add_distrib] at this
    have e : ∑ c' ∈ J, (d c' : ℝ) * (q c' : ℝ) = ((-Ls : ℤ) : ℝ) := by
      rw [← hqd, ← sum_eq_sum_J _ (fun c' hc' => by simp [hA.supp c' hc'])]; push_cast
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at this
    have e2 : ((∑ c', D.p s₁ c' * d c' : ℤ) : ℝ) = -(Ls : ℝ) := by simp only [Ls]; push_cast; ring
    rw [e2]; push_cast at this; linarith
  · -- `L_* ≤ L₀`
    have : ∑ c', D.p s₀ c' * d c' ≤ ∑ c', q c' * d c' := Finset.sum_le_sum fun c' _ => by
      by_cases h : c' ∈ J
      · exact mul_le_mul_of_nonneg_right (hqp c' h) (hdn c')
      · rw [hA.supp c' h]; simp
    rw [hqd] at this
    simp only [Ls, L₀] at this ⊢; linarith
  · -- the quadratic inequality
    have h72 := hF.lemma72 hJS h01 hs₁
    have h72R : FR + 2 * (D.Pv J s₀ s₁ : ℝ) ≤ 2 * ∑ c', (q c' : ℝ) * T c' := by
      simp only [FR]; exact_mod_cast h72
    have hsplit : ∑ c', (q c' : ℝ) * T c' =
        c * ∑ c', (q c' : ℝ) * d c' + ∑ c' ∈ J, (q c' : ℝ) * ((T c' : ℝ) - c * d c') := by
      rw [← sum_eq_sum_J (fun c' => (q c' : ℝ) * ((T c' : ℝ) - c * d c'))
        (fun c' hc' => by simp [hTs c' hc', hA.supp c' hc']), Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hqdR : ∑ c', (q c' : ℝ) * d c' = ((-Ls : ℤ) : ℝ) := by rw [← hqd]; push_cast; rfl
    have hrest : ∑ c' ∈ J, (q c' : ℝ) * ((T c' : ℝ) - c * d c') ≤ Qp * s := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c' hc' => ?_
      have h1 : 0 ≤ (T c' : ℝ) - c * d c' := by linarith [(hbd c' hc').1]
      have h2 := hb c' hc'
      calc (q c' : ℝ) * ((T c' : ℝ) - c * d c') ≤ max (q c' : ℝ) 0 * ((T c' : ℝ) - c * d c') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) h1
        _ ≤ max (q c' : ℝ) 0 * (d c' * s) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ = (d c' : ℝ) * max (q c' : ℝ) 0 * s := by ring
    have hamgm : 2 * Qp * s ≤ FR / 2 + 4 * N * Qp ^ 2 := by
      have h1 : N * (2 * Qp * s) ≤ N * (FR / 2 + 4 * N * Qp ^ 2) := by
        nlinarith [sq_nonneg (s / 2 - 2 * N * Qp)]
      exact le_of_mul_le_mul_left h1 (by linarith)
    rw [hsplit, hqdR] at h72R
    push_cast at h72R ⊢
    nlinarith

/-- **(G)** If `4g ≥ H_*` then `c < 1`. -/
lemma c_lt_one {J : Finset ι} {d : ι → ℤ} (hA : AffB D.G J d) (hJne : J.Nonempty) (hJS : J ⊆ D.S)
    {s₀ s₁ : ℕ} (h01 : s₀ ≤ s₁) (hs₁ : s₁ ≤ ℓ) {c : ℝ} (hc : ∀ j ∈ J, c * d j ≤ D.Tv J s₀ s₁ j)
    (hg : D.H s₁ ≤ 4 * ∑ c', d c' * D.w c') : c < 1 := by
  have hloss := hF.loss_ge hJS h01 hs₁
  have hbin : bin (D.H s₁) = bin (D.H s₀) := by rw [hF.Hbin s₁ hs₁, hF.Hbin s₀ (by omega)]
  have hdrop := drop_lt_of_bin_eq' (hF.Hpos s₁ hs₁) (hF.H_anti h01 hs₁) hbin
  have hcg : c * ∑ c', (d c' : ℝ) * D.w c' ≤ ∑ c', (D.Tv J s₀ s₁ c' : ℝ) * D.w c' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    by_cases h : c' ∈ J
    · have hw : (0 : ℝ) ≤ D.w c' := by have := hF.wpos c' (hJS h); exact_mod_cast (by omega : (0 : ℤ) ≤ D.w c')
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hc c' h) hw
    · simp [hA.supp c' h, SF.Tv_supp h]
  obtain ⟨j, hj⟩ := hJne
  have hg0 : (1 : ℤ) ≤ ∑ c', d c' * D.w c' := by
    have hnn : ∀ c', 0 ≤ d c' * D.w c' := fun c' => by
      by_cases h : c' ∈ J
      · exact mul_nonneg (hA.pos c' h).le (by have := hF.wpos c' (hJS h); omega)
      · rw [hA.supp c' h, zero_mul]
    have := Finset.single_le_sum (fun c' _ => hnn c') (mem_univ j)
    have := hA.pos j hj; have := hF.wpos j (hJS hj)
    nlinarith
  have hlossR : ∑ c', (D.Tv J s₀ s₁ c' : ℝ) * D.w c' ≤ ((D.H s₀ - D.H s₁ : ℤ) : ℝ) := by exact_mod_cast hloss
  have hdropR : 4 * ((D.H s₀ - D.H s₁ : ℤ) : ℝ) < (D.H s₁ : ℝ) := by exact_mod_cast hdrop
  have hgR : (D.H s₁ : ℝ) ≤ 4 * ∑ c', (d c' : ℝ) * D.w c' := by exact_mod_cast hg
  have hg0R : (1 : ℝ) ≤ ∑ c', (d c' : ℝ) * D.w c' := by exact_mod_cast hg0
  by_contra hc1; push_neg at hc1
  nlinarith

/-- Sums against a null vector: `dᵀp ≤ R·Σd` when `p ≤ R` on `S`. -/
lemma dp_le {J : Finset ι} {d : ι → ℤ} (hA : AffB D.G J d) (hJS : J ⊆ D.S) {s : ℕ} (hs : s < ℓ) :
    ∑ c, D.p s c * d c ≤ D.R s * ∑ c, d c := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases h : c ∈ J
  · have := hF.Rmax s hs c (hJS h); nlinarith [hA.pos c h]
  · rw [hA.supp c h]; simp

omit hF in
lemma kII_arith {m N r Dd K S P : ℤ} (hm : (m - 1) * (3 * r ^ 2) ≤ 16 * S) (hS : S ≤ P)
    (hP : P ≤ 50 * N * r ^ 2 * Dd ^ 2 + 2 * r * Dd) (hr : 1 ≤ r) (hD : 1 ≤ Dd) (hN : 1 ≤ N) (hDK : Dd ≤ K) :
    m ≤ 1 + 278 * N * K ^ 2 := by
  have hrd : 1 ≤ r * Dd := one_le_mul_of_one_le_of_one_le hr hD
  have h0 : r * Dd ≤ r ^ 2 * Dd ^ 2 := by
    have := le_mul_of_one_le_right (by omega : 0 ≤ r * Dd) hrd
    calc r * Dd ≤ r * Dd * (r * Dd) := this
      _ = r ^ 2 * Dd ^ 2 := by ring
  have h0' : r ^ 2 * Dd ^ 2 ≤ N * (r ^ 2 * Dd ^ 2) := le_mul_of_one_le_left (by positivity) hN
  have e1 : (m - 1) * (3 * r ^ 2) = 3 * (m - 1) * r ^ 2 := by ring
  have key : 3 * (m - 1) * r ^ 2 ≤ 834 * N * Dd ^ 2 * r ^ 2 := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have key2 : 3 * (m - 1) ≤ 834 * N * Dd ^ 2 := by
    by_contra h; push_neg at h
    have := mul_lt_mul_of_pos_right h hr2
    linarith
  have hDK2 : Dd ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by omega) hDK 2
  have := mul_le_mul_of_nonneg_left hDK2 (by positivity : (0 : ℤ) ≤ 278 * N)
  linarith

/-- **§8, kind II.** -/
lemma kindII_bound {ch : ℕ} {σ : ℕ → ℕ} (hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch) {Qs : Finset ℕ}
    (hQℓ : ∀ q ∈ Qs, σ q < ℓ) (hII : ∀ q ∈ Qs, 1 ≤ D.k (σ q)) (hpsd : ∀ q ∈ Qs, PSDJ D.G (D.C (σ q)))
    {i : ι} (hpiv : ∀ q ∈ Qs, D.piv (σ q) = i) {r : ℤ} (hr : 1 ≤ r)
    (hR : ∀ q ∈ Qs, r ≤ D.R (σ q) ∧ D.R (σ q) < 2 * r) :
    (Qs.card : ℤ) ≤ 1 + 278 * Fintype.card ι * D.K ^ 2 := by
  classical
  rcases Nat.lt_or_ge Qs.card 2 with hc | hc
  · have : (Qs.card : ℤ) ≤ 1 := by exact_mod_cast (show Qs.card ≤ 1 by omega)
    have : (0 : ℤ) ≤ 278 * Fintype.card ι * D.K ^ 2 := by positivity
    linarith
  have hne : Qs.Nonempty := card_pos.1 (by omega)
  set q₁ := Qs.min' hne
  set qm := Qs.max' hne
  have hq₁ := Qs.min'_mem hne
  have hqm := Qs.max'_mem hne
  have hlt : q₁ < qm := Finset.min'_lt_max'_of_card Qs (by omega)
  set s₀ := σ q₁
  set s₁ := σ qm
  have hs01 : s₀ < s₁ := chunk_lt hσ hlt
  have hs₀ : s₀ < ℓ := hQℓ q₁ hq₁
  have hs₁ : s₁ < ℓ := hQℓ qm hqm
  set J := D.C s₀
  set d := D.δ s₀
  have hA : AffB D.G J d := hF.shift_affine hs₀ (hII q₁ hq₁) (hpsd q₁ hq₁)
  obtain ⟨ha₀, hL₀, -, -, hsupp, hδi, -⟩ := hF.shift s₀ hs₀ (hII q₁ hq₁)
  have hiJ : i ∈ J := hpiv q₁ hq₁ ▸ hsupp (D.piv s₀) (by omega)
  have hJne : J.Nonempty := ⟨i, hiJ⟩
  have hJS : J ⊆ D.S := hF.C_sub_S s₀
  obtain ⟨hDK, -⟩ := hF.affb J d hA hJS hJne
  have hdn : ∀ c, 0 ≤ d c := fun c => by
    by_cases h : c ∈ J
    · exact (hA.pos c h).le
    · rw [hA.supp c h]
  set Dd := ∑ c, d c
  have hD1 : 1 ≤ Dd := by
    have := Finset.single_le_sum (fun c _ => hdn c) (mem_univ i); have := hA.pos i hiJ; omega
  obtain ⟨c, hc0, hcT, hF0, -, Qp, hQp0, hQp, hLs, hquad⟩ :=
    hF.affine_interval hA hJne hJS hs01.le hs₁.le
  -- endpoint data
  have hR₀ := hR q₁ hq₁
  have hRm := hR qm hqm
  have hL₀def : D.L s₀ = -∑ c', D.p s₀ c' * d c' := rfl
  have haR := hF.aR s₀ hs₀
  have hk₀ := hII q₁ hq₁
  have hL₀r : -∑ c', D.p s₀ c' * d c' < r := by
    rw [← hL₀def]; nlinarith
  have hdp₁ := hF.dp_le hA hJS hs₁
  have hneg : ∑ c' ∈ J, (d c' : ℝ) * max (-(D.p s₀ c' : ℝ)) 0 ≤
      (D.R s₀ : ℝ) * Dd + ((-∑ c', D.p s₀ c' * d c' : ℤ) : ℝ) := by
    have h1 : ∑ c' ∈ J, (d c' : ℝ) * max (-(D.p s₀ c' : ℝ)) 0 ≤
        ∑ c' ∈ J, (d c' : ℝ) * ((D.R s₀ : ℝ) - D.p s₀ c') := by
      refine Finset.sum_le_sum fun c' hc' => mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hdn c')
      have hm := hF.Rmax s₀ hs₀ c' (hJS hc')
      have h2 : (D.p s₀ c' : ℝ) ≤ D.R s₀ := by exact_mod_cast hm
      have h3 : (0 : ℝ) < D.R s₀ := by exact_mod_cast hF.Rpos s₀ hs₀
      exact max_le (by linarith) (by linarith)
    have h2 : ∑ c' ∈ J, (d c' : ℝ) * ((D.R s₀ : ℝ) - D.p s₀ c') =
        (D.R s₀ : ℝ) * Dd + ((-∑ c', D.p s₀ c' * d c' : ℤ) : ℝ) := by
      rw [← sum_eq_sum_J (fun c' => (d c' : ℝ) * ((D.R s₀ : ℝ) - D.p s₀ c'))
        (fun c' hc' => by simp [hA.supp c' hc'])]
      simp only [Dd]; push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  -- `Q ≤ 5 r D`
  have hQp5 : Qp ≤ 5 * r * Dd := by
    have a1 : ((∑ c', D.p s₁ c' * d c' : ℤ) : ℝ) ≤ D.R s₁ * Dd := by exact_mod_cast hdp₁
    have a2 : (D.R s₁ : ℝ) < 2 * r := by exact_mod_cast hRm.2
    have a3 : (D.R s₀ : ℝ) < 2 * r := by exact_mod_cast hR₀.2
    have a4 : ((-∑ c', D.p s₀ c' * d c' : ℤ) : ℝ) < r := by exact_mod_cast hL₀r
    have a5 : (1 : ℝ) ≤ Dd := by exact_mod_cast hD1
    have a6 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  -- `2 c L_* ≥ −4 r D`
  set Ls : ℤ := -∑ c', D.p s₁ c' * d c'
  have hLslow : -(2 * r * Dd) < Ls := by
    have := hRm.2; simp only [Ls]; nlinarith
  have hcL : -(4 * r * Dd : ℝ) ≤ 2 * c * Ls := by
    have hLsR : -(2 * r * Dd : ℝ) < Ls := by exact_mod_cast hLslow
    by_cases hg : D.H s₁ ≤ 4 * ∑ c', d c' * D.w c'
    · have hc1 := hF.c_lt_one hA hJne hJS hs01.le hs₁.le hcT hg
      rcases le_or_gt 0 (Ls : ℝ) with h | h
      · have : 0 ≤ 2 * c * Ls := by positivity
        have : (0 : ℝ) ≤ 4 * r * Dd := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr
          have : (1 : ℝ) ≤ Dd := by exact_mod_cast hD1
          positivity
        linarith
      · nlinarith
    · push_neg at hg
      have hpos : 0 < Ls := by
        by_cases h2 : 2 * Ls ≤ D.R s₁
        · exact (hF.forced_shift hA hJne hJS hs₁ (hpiv qm hqm ▸ hiJ) (hpsd qm hqm) hg h2).2
        · push_neg at h2; have := hF.Rpos s₁ hs₁; omega
      have : (0 : ℝ) ≤ 2 * c * Ls := by
        have : (0 : ℝ) < Ls := by exact_mod_cast hpos
        positivity
      have : (0 : ℝ) ≤ 4 * r * Dd := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        have : (1 : ℝ) ≤ Dd := by exact_mod_cast hD1
        positivity
      linarith
  -- `P ≤ 50 N r² D² + 2 r D`
  have hFR : (0 : ℝ) ≤ Q D.G (D.Tv J s₀ s₁) (D.Tv J s₀ s₁) := by exact_mod_cast hF0
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hQp2 : Qp ^ 2 ≤ (5 * r * Dd) ^ 2 := pow_le_pow_left₀ hQp0 hQp5 2
  have hPR : (D.Pv J s₀ s₁ : ℝ) ≤ ((50 * (Fintype.card ι : ℤ) * r ^ 2 * Dd ^ 2 + 2 * r * Dd : ℤ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hQp2 (by positivity : (0 : ℝ) ≤ 4 * N)
    push_cast
    nlinarith
  have hP : D.Pv J s₀ s₁ ≤ 50 * (Fintype.card ι : ℤ) * r ^ 2 * Dd ^ 2 + 2 * r * Dd := by exact_mod_cast hPR
  -- `P ≥ (|Qs| − 1) · 3r²/16`
  set M := (Qs.erase qm).image σ
  have hMcard : M.card = Qs.card - 1 := by rw [marks_card hσ, card_erase_of_mem hqm]
  have hM : ∀ τ ∈ M, s₀ ≤ τ ∧ τ < s₁ ∧ D.piv τ ∈ J := by
    intro τ hτ
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
    obtain ⟨hqne, hqQ⟩ := mem_erase.1 hq
    have hqlt : q < qm := lt_of_le_of_ne (Qs.le_max' q hqQ) hqne
    refine ⟨?_, chunk_lt hσ hqlt, hpiv q hqQ ▸ hiJ⟩
    rcases eq_or_lt_of_le (Qs.min'_le q hqQ) with h | h
    · rw [← h]
    · exact (chunk_lt hσ h).le
  have hsumP := hF.mark_sumP hs₁.le M hM
  have hlowP : (M.card : ℤ) * (3 * r ^ 2) ≤ 16 * ∑ τ ∈ M, D.a τ * (D.R τ - D.a τ) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun τ hτ => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
    have hqQ := (mem_erase.1 hq).2
    have := hF.shift_quad (hQℓ q hqQ) (hII q hqQ)
    have := (hR q hqQ).1
    nlinarith
  have hMc : (M.card : ℤ) = Qs.card - 1 := by
    rw [hMcard, Nat.cast_sub (by omega : 1 ≤ Qs.card)]; simp
  rw [hMc] at hlowP
  have hN1 : (1 : ℤ) ≤ Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    exact_mod_cast this
  exact kII_arith hlowP hsumP hP hr hD1 hN1 hDK

omit hF in
/-- The real arithmetic of kind III (affine). -/
lemma kIII_arith {N r Dd μ di c FR P Qp Ls Ti : ℝ} (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hD : 1 ≤ Dd) (hdi : 1 ≤ di)
    (hdμ : di ≤ μ) (hc0 : 0 ≤ c) (hFR : 0 ≤ FR) (hP : 0 ≤ P) (hQ0 : 0 ≤ Qp) (hQ : Qp ≤ 4 * r * Dd)
    (hLs : -(2 * r * Dd) < Ls) (hquad : FR / 2 + 2 * P + 2 * c * Ls ≤ 4 * N * Qp ^ 2)
    (hcase : c < 1 ∨ r < 2 * Ls) (hTi : Ti ≤ c * di + di * Real.sqrt (2 * N * FR)) :
    Ti ≤ 81 * μ * N * r * Dd ^ 2 := by
  have hQ2 : Qp ^ 2 ≤ (4 * r * Dd) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have hN0 : (0 : ℝ) ≤ 4 * N := by linarith
  have h4N : 4 * N * Qp ^ 2 ≤ 64 * N * r ^ 2 * Dd ^ 2 := by
    have := mul_le_mul_of_nonneg_left hQ2 hN0
    have e : 4 * N * (4 * r * Dd) ^ 2 = 64 * N * r ^ 2 * Dd ^ 2 := by ring
    linarith
  have hrD : 1 ≤ r * Dd := one_le_mul_of_one_le_of_one_le hr1 hD
  have hDD : Dd ≤ Dd ^ 2 := by
    have := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ Dd)
    rw [mul_one] at this; rw [sq]; exact this
  have hbig : r * Dd ≤ N * r ^ 2 * Dd ^ 2 := by
    have h1 := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ r * Dd) hrD
    have h2 := le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith) : (0 : ℝ) ≤ r * Dd * (r * Dd)) hN
    have e : N * (r * Dd * (r * Dd)) = N * r ^ 2 * Dd ^ 2 := by ring
    linarith
  have hbig2 : 1 ≤ N * r * Dd ^ 2 := by
    have h1 : 1 ≤ Dd ^ 2 := by linarith
    have h2 : 1 ≤ r * Dd ^ 2 := one_le_mul_of_one_le_of_one_le hr1 h1
    have h3 : 1 ≤ N * (r * Dd ^ 2) := one_le_mul_of_one_le_of_one_le hN h2
    have e : N * (r * Dd ^ 2) = N * r * Dd ^ 2 := by ring
    linarith
  have hnn : 0 ≤ N * r ^ 2 * Dd ^ 2 := by linarith
  have hNrD : 1 ≤ N * (r * Dd) := one_le_mul_of_one_le_of_one_le hN hrD
  have hμ1 : 1 ≤ μ := le_trans hdi hdμ
  have hμNr : 1 ≤ μ * N * r :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hμ1 hN) hr1
  have hFc : FR ≤ 136 * N * r ^ 2 * Dd ^ 2 ∧ c ≤ 64 * N * r * Dd ^ 2 := by
    rcases hcase with h | h
    · have hcl : -(2 * c * Ls) ≤ 4 * r * Dd := by
        rcases le_or_gt 0 Ls with h' | h'
        · have : 0 ≤ c * Ls := mul_nonneg hc0 h'; linarith
        · have : 0 ≤ (1 - c) * (-Ls) := mul_nonneg (by linarith) (by linarith)
          linarith
      exact ⟨by linarith, by linarith⟩
    · have hLs0 : 0 < Ls := by linarith
      have hcL : 0 ≤ c * Ls := mul_nonneg hc0 hLs0.le
      refine ⟨by linarith, ?_⟩
      have h1 : 2 * c * Ls ≤ 64 * N * r ^ 2 * Dd ^ 2 := by linarith
      have h2 : c * r ≤ c * (2 * Ls) := mul_le_mul_of_nonneg_left h.le hc0
      by_contra hc; push_neg at hc
      have h3 : 64 * N * r * Dd ^ 2 * r < c * r := mul_lt_mul_of_pos_right hc (by linarith)
      have e : 64 * N * r * Dd ^ 2 * r = 64 * N * r ^ 2 * Dd ^ 2 := by ring
      linarith
  obtain ⟨hF1, hc1⟩ := hFc
  have hsq : Real.sqrt (2 * N * FR) ≤ 17 * N * r * Dd := by
    have h0 : 0 ≤ 17 * N * r * Dd := by
      have e : 17 * N * r * Dd = 17 * (N * (r * Dd)) := by ring
      rw [e]; linarith
    have hle : 2 * N * FR ≤ (17 * N * r * Dd) ^ 2 := by
      have h1 : 2 * N * FR ≤ 2 * N * (136 * N * r ^ 2 * Dd ^ 2) :=
        mul_le_mul_of_nonneg_left hF1 (by linarith)
      have e1 : 2 * N * (136 * N * r ^ 2 * Dd ^ 2) = 272 * (N ^ 2 * r ^ 2 * Dd ^ 2) := by ring
      have e2 : (17 * N * r * Dd) ^ 2 = 289 * (N ^ 2 * r ^ 2 * Dd ^ 2) := by ring
      have : 0 ≤ N ^ 2 * r ^ 2 * Dd ^ 2 := by positivity
      linarith
    calc Real.sqrt (2 * N * FR) ≤ Real.sqrt ((17 * N * r * Dd) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 17 * N * r * Dd := Real.sqrt_sq h0
  have h1 : c * di ≤ 64 * N * r * Dd ^ 2 * μ := mul_le_mul hc1 hdμ (by linarith) (by linarith)
  have h2 : di * Real.sqrt (2 * N * FR) ≤ μ * (17 * N * r * Dd) :=
    mul_le_mul hdμ hsq (Real.sqrt_nonneg _) (by linarith)
  have h3 : μ * (17 * N * r * Dd) ≤ 17 * μ * N * r * Dd ^ 2 := by
    have := mul_le_mul_of_nonneg_left hDD (by linarith : (0 : ℝ) ≤ 17 * (μ * N * r))
    have e1 : μ * (17 * N * r * Dd) = 17 * (μ * N * r) * Dd := by ring
    have e2 : 17 * μ * N * r * Dd ^ 2 = 17 * (μ * N * r) * Dd ^ 2 := by ring
    linarith
  have e : 64 * N * r * Dd ^ 2 * μ + 17 * μ * N * r * Dd ^ 2 = 81 * μ * N * r * Dd ^ 2 := by ring
  linarith

/-- **§8, kind III, affine.** -/
lemma kindIII_aff_bound {ch : ℕ} {σ : ℕ → ℕ} (hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch)
    {Jq : ℕ → Finset ι} {Qs : Finset ℕ} {i : ι} {r : ℤ} (hr : 1 ≤ r) (h3 : KIII D ℓ ch σ Jq Qs i r)
    (hpsdC : ∀ q ∈ Qs, PSDJ D.G (D.C (σ q))) (hμ : 1 ≤ μ)
    (haff : ∀ q₁ ∈ Qs, (∀ q ∈ Qs, q₁ ≤ q) → ∃ d, AffB D.G (Jq q₁) d) :
    (Qs.card : ℤ) ≤ 2 + 81 * μ * Fintype.card ι * D.K ^ 2 := by
  classical
  rcases Nat.lt_or_ge Qs.card 3 with hc | hc
  · have : (Qs.card : ℤ) ≤ 2 := by exact_mod_cast (show Qs.card ≤ 2 by omega)
    have : (0 : ℤ) ≤ 81 * μ * Fintype.card ι * D.K ^ 2 := by positivity
    linarith
  obtain ⟨q₁, hq₁, hmin, qm, hqm, hlt, he1, hs₁, hp1, hT⟩ := hF.kindIII_setup hσ h3 (by omega)
  set e₁ := (q₁ + 1) * ch
  set s₁ := σ qm
  set J := Jq q₁
  obtain ⟨d, hA⟩ := haff q₁ hq₁ hmin
  have hJS := h3.sub q₁ hq₁
  have hiJ : i ∈ J := h3.piv q₁ hq₁ ▸ h3.mem q₁ hq₁
  have hJne : J.Nonempty := ⟨i, hiJ⟩
  obtain ⟨hDK, hdμ⟩ := hF.affb J d hA hJS hJne
  have hdn : ∀ c, 0 ≤ d c := fun c => by
    by_cases h : c ∈ J
    · exact (hA.pos c h).le
    · rw [hA.supp c h]
  set Dd := ∑ c, d c
  have hD1 : 1 ≤ Dd := by
    have := Finset.single_le_sum (fun c _ => hdn c) (mem_univ i); have := hA.pos i hiJ; omega
  obtain ⟨c, hc0, hcT, hF0, hTi, Qp, hQp0, hQp, -, hquad⟩ := hF.affine_interval hA hJne hJS he1 hs₁.le
  have hRm := h3.R qm hqm
  have hk₁ : D.k s₁ = 0 := h3.ord qm hqm s₁ (hσ qm).1 (hσ qm).2
  have hdp₁ := hF.dp_le hA hJS hs₁
  -- `Q ≤ 4 r D`
  have hQ4 : Qp ≤ 4 * r * Dd := by
    have a1 : ((∑ c', D.p s₁ c' * d c' : ℤ) : ℝ) ≤ D.R s₁ * Dd := by exact_mod_cast hdp₁
    have a2 : (D.R s₁ : ℝ) < 2 * r := by exact_mod_cast hRm.2
    have a3 : ∑ c' ∈ J, (d c' : ℝ) * max (-(D.p e₁ c' : ℝ)) 0 ≤ 2 * r * Dd := by
      have : ∑ c' ∈ J, (d c' : ℝ) * max (-(D.p e₁ c' : ℝ)) 0 ≤ ∑ c' ∈ J, (d c' : ℝ) * (2 * r) :=
        Finset.sum_le_sum fun c' hc' => by
          refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) (by exact_mod_cast hdn c')
          have := hp1 c' hc'
          have : -(D.p e₁ c' : ℝ) < 2 * r := by exact_mod_cast (by omega : -D.p e₁ c' < 2 * r)
          linarith
      have e : ∑ c' ∈ J, (d c' : ℝ) * (2 * r) = 2 * r * Dd := by
        rw [← Finset.sum_mul, ← sum_eq_sum_J (fun c' => (d c' : ℝ)) (fun c' hc' => by simp [hA.supp c' hc'])]
        simp only [Dd]; push_cast; ring
      linarith
    have a5 : (1 : ℝ) ≤ Dd := by exact_mod_cast hD1
    have a6 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  set Ls : ℤ := -∑ c', D.p s₁ c' * d c'
  have hLslow : -(2 * r * Dd) < Ls := by
    have h5 : D.R s₁ * Dd < 2 * r * Dd := mul_lt_mul_of_pos_right hRm.2 (by omega)
    simp only [Ls]; linarith
  -- the case split (G)/(L)
  have hcase : c < 1 ∨ (r : ℝ) < 2 * Ls := by
    by_cases hg : D.H s₁ ≤ 4 * ∑ c', d c' * D.w c'
    · exact Or.inl (hF.c_lt_one hA hJne hJS he1 hs₁.le hcT hg)
    · push_neg at hg
      right
      by_cases h2 : 2 * Ls ≤ D.R s₁
      · have := (hF.forced_shift hA hJne hJS hs₁ (h3.piv qm hqm ▸ hiJ) (hpsdC qm hqm) hg h2).1
        omega
      · push_neg at h2
        have : r < 2 * Ls := by have := hRm.1; linarith
        exact_mod_cast this
  have hP0 : 0 ≤ D.Pv J e₁ s₁ := Finset.sum_nonneg fun τ hτ => by
    split_ifs
    · have hτ' : τ < ℓ := by have := (mem_Ico.1 hτ).2; omega
      exact mul_nonneg (by have := hF.a_pos hτ'; omega) (by have := hF.a_le_R hτ'; omega)
    · exact le_rfl
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    exact_mod_cast this
  have hTiR := kIII_arith hN1 (by exact_mod_cast hr) (by exact_mod_cast hD1)
    (by exact_mod_cast hA.pos i hiJ : (1 : ℝ) ≤ d i) (show (d i : ℝ) ≤ (μ : ℝ) by exact_mod_cast hdμ i) hc0
    (by exact_mod_cast hF0) (by exact_mod_cast hP0) hQp0 hQ4 (by exact_mod_cast hLslow) hquad hcase
    (hTi i hiJ)
  have hTiZ : D.Tv J e₁ s₁ i ≤ 81 * μ * Fintype.card ι * r * Dd ^ 2 := by exact_mod_cast hTiR
  have key : ((Qs.card : ℤ) - 2) * r ≤ 81 * μ * Fintype.card ι * Dd ^ 2 * r := by
    have := hT; linarith
  have key2 : (Qs.card : ℤ) - 2 ≤ 81 * μ * Fintype.card ι * Dd ^ 2 := by
    by_contra h; push_neg at h
    have := mul_lt_mul_of_pos_right h (by omega : (0 : ℤ) < r)
    linarith
  have hDK2 : Dd ^ 2 ≤ D.K ^ 2 := pow_le_pow_left₀ (by omega) hDK 2
  have := mul_le_mul_of_nonneg_left hDK2 (by positivity : (0 : ℤ) ≤ 81 * μ * Fintype.card ι)
  linarith

end SF

end QuiverMutation.SimpleDesc
