import QuiverMutation.Paper.Spectral.SimpleBasis

/-!
# Paper §3.2: heights and walls (Lemma 3.3, Theorem 3.4)

With `ρ, η, ξ` as in Proposition 3.1 (`PerronData Q ρ η ξ`), the rows `a = ηᵀE`, `b = ξᵀE` (Paper
(3.2), `rowA`, `rowB`), the height `h_u = a - u b` (Paper (3.4), `hgt`), walls (`IsWall`), and for a
simple basis with dual basis `D` the numbers `r_i = aD_i / bD_i` (`rr`).

* `Paper.eq_3_5`: `h_u(Φᵏv) = ρᵏ av - uρ⁻ᵏ bv` for `k ∈ ℤ`.
* `Paper.text_3_rstd`: for the standard basis `aD_i = -ρ⁻¹η_i`, `bD_i = -ρξ_i`, `r_i = ρ⁻²θ_i`.
* `Paper.lemma_3_3`: a reflection at a sink changes only `D_i`, into `Φ⁻¹D_i`; `r_i` is divided by
  `ρ²`; (3.6) holds for the new quiver; `bD_i < 0` in every simple basis.
* `Paper.thm_3_4_a`, `thm_3_4_b`, `thm_3_4_c`.

The proofs go through the library's sections of `ℤQ` (`GenSection.lean`), via the bridge
`simpleBasis_section` / `section_simpleBasis`.
-/

namespace QuiverMutation.Paper

open Matrix Filter Topology

variable {n : ℕ}

/-- The row `a = ηᵀE` (Paper (3.2)). -/
noncomputable def rowA (Q : Mat n) (η : Fin n → ℝ) : Fin n → ℝ := η ᵥ* toReal (companion Q)

/-- The row `b = ξᵀE` (Paper (3.2)). -/
noncomputable def rowB (Q : Mat n) (ξ : Fin n → ℝ) : Fin n → ℝ := ξ ᵥ* toReal (companion Q)

/-- The height `h_u = a - u b` (Paper (3.4)). -/
noncomputable def hgt (Q : Mat n) (η ξ : Fin n → ℝ) (u : ℝ) : Fin n → ℝ :=
  rowA Q η - u • rowB Q ξ

/-- `u` is a *wall* (Paper §3.2): `u > 0` and some real root of `E` has height `0` at `u`. -/
def IsWall (Q : Mat n) (η ξ : Fin n → ℝ) (u : ℝ) : Prop :=
  0 < u ∧ ∃ v : Vec n, IsRealRoot (cartan Q) v ∧ ev (hgt Q η ξ u) v = 0

/-- `r_i = aD_i / bD_i` for a dual basis `D`. -/
noncomputable def rr (Q : Mat n) (η ξ : Fin n → ℝ) (D : Fin n → Vec n) (i : Fin n) : ℝ :=
  ev (rowA Q η) (D i) / ev (rowB Q ξ) (D i)

/-- The inequalities (3.6) for a basis `f` with dual basis `D`: `r_i < r_j < ρ² r_i` for every
arrow `i → j` of the quiver of `f` (an arrow `i → j`, `i ≠ j`, is a negative entry
`χ_E(f_i, f_j) < 0` of its Euler matrix). -/
def Ineq36 (Q : Mat n) (ρ : ℝ) (η ξ : Fin n → ℝ) (f D : Fin n → Vec n) : Prop :=
  ∀ i j, i ≠ j → bil (companion Q) (f i) (f j) < 0 →
    rr Q η ξ D i < rr Q η ξ D j ∧ rr Q η ξ D j < ρ ^ 2 * rr Q η ξ D i

/-- `Φ⁻¹` (an integer matrix). -/
noncomputable def coxInv (Q : Mat n) : Mat n := coxPow (companion_isUnitri Q) (-1)

/-! ### Dictionary with the library's spectral data -/

section Dict

variable {Q : Mat n} {ρ : ℝ} {η ξ : Fin n → ℝ}

lemma ev_neg_fun (φ : Fin n → ℝ) (v : Vec n) : ev (-φ) v = -ev φ v := by
  simp [ev, Finset.sum_neg_distrib]

lemma ev_sub_fun (φ ψ : Fin n → ℝ) (v : Vec n) : ev (φ - ψ) v = ev φ v - ev ψ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

lemma ev_smul_fun (c : ℝ) (φ : Fin n → ℝ) (v : Vec n) : ev (c • φ) v = c * ev φ v := by
  simp [ev, Finset.mul_sum, mul_assoc]

variable (hS : Standing Q) (hP : PerronData Q ρ η ξ)

lemma ev_rowA : ∀ v, ev (rowA Q η) v = -ev (pF (hP.toSD hS)) v := fun v => by
  rw [pF, ev_neg_fun, neg_neg]; rfl

lemma ev_rowB : ∀ v, ev (rowB Q ξ) v = -ev (qF (hP.toSD hS)) v := fun v => by
  rw [qF, ev_neg_fun, neg_neg]; rfl

lemma ev_hgt (u : ℝ) (v : Vec n) : ev (hgt Q η ξ u) v = ev (phiU (hP.toSD hS) u) v := by
  rw [ev_phiU, hgt, ev_sub_fun, ev_smul_fun, ev_rowA hS hP, ev_rowB hS hP]; ring

lemma rr_tclass (k : Fin n → ℤ) (i : Fin n) :
    rr Q η ξ (fun a => tclass Q (k a) a) i = tu (hP.toSD hS) (k i, i) := by
  simp only [rr, tu, uval, ev_rowA hS hP, ev_rowB hS hP, neg_div_neg_eq]

lemma tu_formula (x : ℤ × Fin n) : tu (hP.toSD hS) x = ρ ^ (2 * x.1 - 2) * (η x.2 / ξ x.2) := by
  have hρ : ρ ≠ 0 := by linarith [hP.one_lt hS]
  rw [tu_eq hS.skew hS.up, tu_zero hS.skew hS.up]
  simp only [PerronData.toSD_ρ, PerronData.toSD_ym, PerronData.toSD_yp]
  rw [zpow_sub₀ hρ, show (ρ ^ 2)⁻¹ = (ρ ^ (2 : ℤ))⁻¹ by norm_cast]
  ring

lemma tu_lt_iff {m m' : ℤ} (i : Fin n) :
    tu (hP.toSD hS) (m, i) < tu (hP.toSD hS) (m', i) ↔ m < m' := by
  rw [tu_formula hS hP, tu_formula hS hP]
  have hθ : 0 < η i / ξ i := div_pos (hP.η_pos i) (hP.ξ_pos i)
  rw [mul_lt_mul_iff_left₀ hθ, zpow_lt_zpow_iff_right₀ (hP.one_lt hS)]
  omega

include hS hP in
lemma ev_rowB_tclass_neg (m : ℤ) (i : Fin n) : ev (rowB Q ξ) (tclass Q m i) < 0 := by
  rw [ev_rowB hS hP]; linarith [qF_tclass_pos hS.skew hS.up (hP.toSD hS) m i]

include hS hP in
lemma ev_rowA_tclass_neg (m : ℤ) (i : Fin n) : ev (rowA Q η) (tclass Q m i) < 0 := by
  rw [ev_rowA hS hP]; linarith [pF_tclass_pos hS.skew hS.up (hP.toSD hS) m i]

end Dict

/-! ### (3.5) and the standard dual basis -/

/-- **Paper (3.5)**: `h_u(Φᵏv) = ρᵏ av - uρ⁻ᵏ bv` for all `k ∈ ℤ` (`Φᵏ = coxPow _ k`). -/
theorem eq_3_5 {Q : Mat n} (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ} (hP : PerronData Q ρ η ξ)
    (u : ℝ) (k : ℤ) (v : Vec n) :
    ev (hgt Q η ξ u) (coxPow (companion_isUnitri Q) k *ᵥ v) =
      ρ ^ k * ev (rowA Q η) v - u * (ρ ^ (-k) * ev (rowB Q ξ) v) := by
  rw [hgt, ev_sub_fun, ev_smul_fun, ev_rowA hS hP, ev_rowA hS hP, ev_rowB hS hP, ev_rowB hS hP,
    ev_pF_coxPow hS.skew hS.up, ev_qF_coxPow hS.skew hS.up]
  simp only [PerronData.toSD_ρ]; ring

/-- **Paper §3.2** (before (3.6)): `a` and `b` are eigenrows of `Φ`: `aΦ = ρa`, `bΦ = ρ⁻¹b`. -/
theorem text_3_eigenrows {Q : Mat n} (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) :
    rowA Q η ᵥ* toReal (coxeter Q) = ρ • rowA Q η ∧ rowB Q ξ ᵥ* toReal (coxeter Q) = ρ⁻¹ • rowB Q ξ := by
  constructor
  · funext j
    have := ellP_coxeter hS.skew hS.up (hP.toSD hS) (Pi.single j 1)
    simpa [dotProduct, vecMul, mulVec, Pi.single_apply] using this
  · funext j
    have := ellM_coxeter hS.skew hS.up (hP.toSD hS) (Pi.single j 1)
    simpa [dotProduct, vecMul, mulVec, Pi.single_apply] using this

/-- **Paper §3.2** (before (3.6)): for the standard basis `D_i = E^{-ᵀ}e_i`, `aD_i = -ρ⁻¹η_i`,
`bD_i = -ρξ_i` and `r_i = ρ⁻²θ_i`. -/
theorem text_3_rstd {Q : Mat n} (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) :
    IsDual Q simple (fun i => (companion Q)⁻¹ᵀ *ᵥ simple i) ∧
    ∀ i, ev (rowA Q η) ((companion Q)⁻¹ᵀ *ᵥ simple i) = -(ρ⁻¹ * η i) ∧
      ev (rowB Q ξ) ((companion Q)⁻¹ᵀ *ᵥ simple i) = -(ρ * ξ i) ∧
      rr Q η ξ (fun i => (companion Q)⁻¹ᵀ *ᵥ simple i) i = (ρ ^ 2)⁻¹ * (η i / ξ i) := by
  have hP' : ∀ i, (companion Q)⁻¹ᵀ *ᵥ simple i = tclass Q 0 i := fun i => by
    rw [tclass_zero_eq, projClass]
    congr 2
    exact Matrix.inv_eq_left_inv (companionInv_mul Q)
  simp only [hP']
  refine ⟨fun i j => ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · dsimp only; rw [tclass_zero_eq, bil_projClass]; simp [simple, Pi.single_apply, eq_comm]
  · rw [ev_rowA hS hP, pF_tclass hS.skew hS.up]; simp
  · rw [ev_rowB hS hP, qF_tclass hS.skew hS.up]; simp
  · have := rr_tclass hS hP (fun _ => 0) i
    simp only at this
    rw [this, tu_zero hS.skew hS.up]; rfl

/-! ### Lemma 3.3 -/

section L33

variable {Q : Mat n} (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ} (hP : PerronData Q ρ η ξ)

lemma coxInv_tclass (m : ℤ) (i : Fin n) : coxInv Q *ᵥ tclass Q m i = tclass Q (m - 1) i := by
  rw [coxInv, coxPow_mulVec_tclass']; congr 1; ring

include hS hP in
/-- (3.6) for the frame basis of a section. -/
lemma ineq36_section {k : Fin n → ℤ} (hk : IsSection Q k) {w : Mat n} (hw : SecFrame Q k w) :
    Ineq36 Q ρ η ξ (fb w) (fun a => tclass Q (k a) a) := by
  intro i j hij hneg
  rw [simpleBasis_gram hw] at hneg
  simp only [secE, if_neg hij, neg_lt_zero, pos] at hneg
  have hsec : 0 < secQ Q k i j := by
    rcases lt_or_ge 0 (secQ Q k i j) with h | h
    · exact h
    · rw [max_eq_right h] at hneg; exact absurd hneg (lt_irrefl 0)
  rw [rr_tclass hS hP, rr_tclass hS hP, tu_formula hS hP, tu_formula hS hP]
  simp only
  have hρ := hP.one_lt hS
  have hρ0 : 0 < ρ := by linarith
  have hξi := hP.ξ_pos i
  have hξj := hP.ξ_pos j
  set θi := η i / ξ i
  set θj := η j / ξ j
  have hpow : ∀ m : ℤ, 0 < ρ ^ m := fun m => zpow_pos hρ0 m
  simp only [secQ] at hsec
  split_ifs at hsec with hkk
  · -- same level, arrow `i → j` of `Q`
    obtain ⟨h1, h2⟩ := lemma_3_2 hS hP hsec
    rw [hkk]
    constructor
    · exact mul_lt_mul_of_pos_left h1 (hpow _)
    · calc ρ ^ (2 * k j - 2) * θj < ρ ^ (2 * k j - 2) * (ρ ^ 2 * θi) :=
            mul_lt_mul_of_pos_left h2 (hpow _)
        _ = ρ ^ 2 * (ρ ^ (2 * k j - 2) * θi) := by ring
  · -- arrow `j → i` of `Q`, `k j = k i + 1`
    have hji : 0 < Q j i := by have := hS.skew i j; linarith
    have hl := hk j i hji
    have hkj : k j = k i + 1 := by omega
    obtain ⟨h1, h2⟩ := lemma_3_2 hS hP hji
    rw [hkj, show 2 * (k i + 1) - 2 = 2 * k i by ring]
    have e : ρ ^ (2 * k i - 2) = ρ ^ (2 * k i) * (ρ ^ 2)⁻¹ := by
      rw [zpow_sub₀ hρ0.ne', div_eq_mul_inv, zpow_two, pow_two]
    have hρ2 : 0 < ρ ^ 2 := by positivity
    rw [e]
    constructor
    · rw [mul_assoc]
      apply mul_lt_mul_of_pos_left _ (hpow _)
      rw [inv_mul_lt_iff₀ hρ2]; exact h2
    · rw [show ρ ^ 2 * (ρ ^ (2 * k i) * (ρ ^ 2)⁻¹ * θi) = ρ ^ (2 * k i) * θi by
        field_simp]
      exact mul_lt_mul_of_pos_left h1 (hpow _)

end L33

/-- **Lemma 3.3 (lem:sinkmove).** Let `f` be a simple basis with dual basis `D`.
1. A reflection at a sink `i` changes only the dual vector `D_i`, which becomes `Φ⁻¹D_i`;
2. so it divides `r_i` by `ρ²` (and keeps the other `r_j`);
3. the inequalities (3.6) continue to hold for the new quiver (they hold in every simple basis, the
   standard one by Lemma 3.2);
4. in every simple basis `bD_i < 0` for all `i`. -/
theorem lemma_3_3 {Q : Mat n} (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) {f D : Fin n → Vec n} (hf : IsSimpleBasis Q f) (hD : IsDual Q f D) :
    (∀ i, IsSinkB Q f i →
      IsDual Q (reflB Q f i) (Function.update D i (coxInv Q *ᵥ D i)) ∧
      rr Q η ξ (Function.update D i (coxInv Q *ᵥ D i)) i = rr Q η ξ D i / ρ ^ 2 ∧
      (∀ j, j ≠ i → rr Q η ξ (Function.update D i (coxInv Q *ᵥ D i)) j = rr Q η ξ D j) ∧
      (Ineq36 Q ρ η ξ f D →
        Ineq36 Q ρ η ξ (reflB Q f i) (Function.update D i (coxInv Q *ᵥ D i)))) ∧
    Ineq36 Q ρ η ξ f D ∧
    ∀ i, ev (rowB Q ξ) (D i) < 0 := by
  obtain ⟨k, w, hk, hw, rfl, rfl⟩ := simpleBasis_dual hS.skew hS.up hf hD
  have hρ := hP.one_lt hS
  refine ⟨fun i hsink => ?_, ineq36_section hS hP hk hw, fun i => ev_rowB_tclass_neg hS hP _ _⟩
  have hs : ∀ j, j ≠ i → secE Q k i j = 0 := fun j hj => by
    rw [← hw.2.2]; exact hsink j hj
  have hm := isMove_of_sink hS.skew hk hs
  have hw' := hw.move hS.skew hS.up hm
  have hD' : Function.update (fun a => tclass Q (k a) a) i (coxInv Q *ᵥ tclass Q (k i) i) =
      fun a => tclass Q (Function.update k i (k i - 1) a) a := by
    funext a
    by_cases ha : a = i
    · subst ha; simp [coxInv_tclass]
    · simp [Function.update_of_ne ha]
  rw [hD', reflB_fb hS.skew hw.1 i]
  refine ⟨isDual_secFrame hw', ?_, fun j hj => ?_, fun _ => ineq36_section hS hP hm.2.1 hw'⟩
  · rw [rr_tclass hS hP, rr_tclass hS hP, Function.update_self, tu_formula hS hP,
      tu_formula hS hP]
    simp only
    have hρ0 : ρ ≠ 0 := by linarith
    rw [show 2 * (k i - 1) - 2 = (2 * k i - 2) - 2 by ring, zpow_sub₀ hρ0,
      show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
    ring
  · rw [rr_tclass hS hP, rr_tclass hS hP, Function.update_of_ne hj]

/-- **Paper §3.2, after Lemma 3.3**: in a simple basis, a vertex where `r_i` is largest is a sink,
and one where `r_i` is smallest is a source. -/
theorem text_3_extreme {Q : Mat n} (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) {f D : Fin n → Vec n} (hf : IsSimpleBasis Q f) (hD : IsDual Q f D)
    (i : Fin n) :
    ((∀ j, rr Q η ξ D j ≤ rr Q η ξ D i) → IsSinkB Q f i) ∧
    ((∀ j, rr Q η ξ D i ≤ rr Q η ξ D j) → IsSourceB Q f i) := by
  have h36 := (lemma_3_3 hS hP hf hD).2.1
  obtain ⟨k, w, -, hw, rfl, rfl⟩ := simpleBasis_dual hS.skew hS.up hf hD
  have hle : ∀ a b, a ≠ b → bil (companion Q) (fb w a) (fb w b) ≤ 0 := fun a b hab => by
    rw [simpleBasis_gram hw]; simp only [secE, if_neg hab, pos]
    exact neg_nonpos.2 (le_max_right _ _)
  constructor
  · intro hmax j hj
    by_contra hne
    have hlt : bil (companion Q) (fb w i) (fb w j) < 0 := lt_of_le_of_ne (hle i j (Ne.symm hj)) hne
    have := (h36 i j (Ne.symm hj) hlt).1
    linarith [hmax j]
  · intro hmin j hj
    by_contra hne
    have hlt : bil (companion Q) (fb w j) (fb w i) < 0 := lt_of_le_of_ne (hle j i hj) hne
    have := (h36 j i hj hlt).1
    linarith [hmin j]

end QuiverMutation.Paper
