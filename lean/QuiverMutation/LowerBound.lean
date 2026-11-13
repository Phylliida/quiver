import QuiverMutation.ProperOrders

/-!
# Proposition `lowerbound`: the descent is not polynomial in `log β`

The cyclic triangle `0 → 1 → 2 → 0` with weights `k + 2`, `2`, `k` (`triK k`). It is
mutation-acyclic (one mutation lowers `k` by two, `mutate_triK`). With `δ = e₁ + e₂` and
`x_j = e₁ - jδ`, a descent at the order `(0, 1, 2)` passes through the bases `(e₀, x_t, x_{t+1})`:
while `2(t + 1) ≤ k` the only admissible move replaces `x_t` by `x_{t+2}` (`JInv`, `step_J`,
`nonterminal_J`). The functional only needs `ψ(e₀) > 0`, `ψ(δ) > 0` and `kψ(δ) < 2ψ(e₁)`
(`triK_descent_long`).

For the descent functional `ψ = sλ₊ + s⁻¹λ₋` of the algorithm these hold up to a global sign as
soon as `s² |λ₊(e₀)| > |λ₋(e₀)|` (`lowerbound`): the eigenfunctionals are explicit in `ℚ(√2)`.
-/

namespace QuiverMutation

open Matrix

/-- The cyclic triangle `0 → 1 → 2 → 0` with weights `k + 2`, `2`, `k`. -/
def triK (k : ℕ) : Mat 3 := !![0, (k : ℤ) + 2, -(k : ℤ); -((k : ℤ) + 2), 0, 2; (k : ℤ), -2, 0]

lemma triK_isSkew (k : ℕ) : IsSkew (triK k) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [triK]

/-- One mutation at vertex `2` lowers `k` by two. -/
lemma mutate_triK (k : ℕ) : mutate 2 (triK (k + 2)) = relabel (Equiv.swap 1 2) (triK k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mutate, triK, relabel_apply, pos, Equiv.swap_apply_def] <;> omega

lemma triK_zero_upper : UpperLabelled (triK 0) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [triK] at hij ⊢

/-- `triK (2j)` is mutation-acyclic. -/
theorem triK_mutationAcyclic (j : ℕ) : MutationAcyclic (triK (2 * j)) := by
  induction j with
  | zero => exact triK_zero_upper.isAcyclic.mutationAcyclic
  | succ j ih =>
    obtain ⟨ks, hks⟩ := mutationAcyclic_relabel ih (Equiv.swap 1 2)
    refine ⟨2 :: ks, ?_⟩
    rw [mutateSeq_cons, show 2 * (j + 1) = 2 * j + 2 by ring, mutate_triK]
    exact hks

/-- The symmetrized companion `U + Uᵀ` of `triK k` in the order `(0, 1, 2)`. -/
def triS (k : ℕ) : Mat 3 := companion (triK k) + (companion (triK k))ᵀ

/-- `x_j = e₁ - jδ`. -/
def xv (j : ℕ) : Vec 3 := ![0, 1 - (j : ℤ), -(j : ℤ)]

/-- `e₀`. -/
def e0v : Vec 3 := ![1, 0, 0]

lemma bil_xv_xv (k a b : ℕ) : bil (triS k) (xv a) (xv b) = 2 := by
  simp [bil, triS, companion, triK, xv, dotProduct, mulVec, Fin.sum_univ_three]; ring

lemma bil_e0_xv (k a : ℕ) : bil (triS k) e0v (xv a) = 2 * a - k - 2 := by
  simp [bil, triS, companion, triK, xv, e0v, dotProduct, mulVec, Fin.sum_univ_three]; ring

lemma bil_xv_e0 (k a : ℕ) : bil (triS k) (xv a) e0v = 2 * a - k - 2 := by
  simp [bil, triS, companion, triK, xv, e0v, dotProduct, mulVec, Fin.sum_univ_three]; ring

lemma ev_xv (ψ : Fin 3 → ℝ) (j : ℕ) : ev ψ (xv j) = ψ 1 - j * (ψ 1 + ψ 2) := by
  simp [ev, xv, Fin.sum_univ_three]; ring

lemma ev_e0v (ψ : Fin 3 → ℝ) : ev ψ e0v = ψ 0 := by
  simp [ev, e0v, Fin.sum_univ_three]

lemma xv_ne_e0v (j : ℕ) : xv j ≠ e0v := by
  intro h; have := congrFun h 0; simp [xv, e0v] at this

lemma xv_sub_two (t : ℕ) : xv t - (2 : ℤ) • xv (t + 1) = -xv (t + 2) := by
  ext i; fin_cases i <;> simp [xv] <;> ring

/-- The state after `t` steps: `e₀` at position `0`, and `x_t`, `x_{t+1}` at the other two. -/
def JInv (t : ℕ) (Γ : Fin 3 → Vec 3) : Prop :=
  Γ 0 = e0v ∧ ∃ p q : Fin 3, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ Γ p = xv t ∧ Γ q = xv (t + 1)

/-- The conditions on the functional. -/
structure PsiOK (k : ℕ) (ψ : Fin 3 → ℝ) : Prop where
  e0 : 0 < ψ 0
  delta : 0 < ψ 1 + ψ 2
  ratio : (k : ℝ) * (ψ 1 + ψ 2) < 2 * ψ 1

lemma PsiOK.ev_xv_pos {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOK k ψ) {j : ℕ} (hj : 2 * j ≤ k) :
    0 < ev ψ (xv j) := by
  rw [ev_xv]
  have : (2 * (j : ℝ)) * (ψ 1 + ψ 2) ≤ k * (ψ 1 + ψ 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.delta.le
  nlinarith [h.ratio]

lemma cover3 {p q : Fin 3} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (a : Fin 3) :
    a = 0 ∨ a = p ∨ a = q := by
  revert hp hq hpq; fin_cases a <;> fin_cases p <;> fin_cases q <;> decide

lemma start_J {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOK k ψ) (hk : 2 ≤ k) :
    JInv 0 (fun a => normPos ψ (simple a)) := by
  have h1 : 0 < ψ 1 := by
    have : (2 : ℝ) * (ψ 1 + ψ 2) ≤ k * (ψ 1 + ψ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h.delta.le
    nlinarith [h.ratio, h.delta]
  have h2 : ψ 2 < 0 := by
    have : (2 : ℝ) * (ψ 1 + ψ 2) ≤ k * (ψ 1 + ψ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h.delta.le
    nlinarith [h.ratio, h.delta]
  refine ⟨?_, 1, 2, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [normPos, ev_simple]
    rw [if_neg (not_lt.2 h.e0.le)]; ext i; fin_cases i <;> simp [simple, e0v]
  · simp only [normPos, ev_simple]
    rw [if_neg (not_lt.2 h1.le)]; ext i; fin_cases i <;> simp [simple, xv]
  · simp only [normPos, ev_simple]
    rw [if_pos h2]; ext i; fin_cases i <;> simp [simple, xv]

lemma nonterminal_J {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOK k ψ) {t : ℕ} (ht : 2 * (t + 1) ≤ k)
    {Γ : Fin 3 → Vec 3} (hJ : JInv t Γ) : ∃ Γ', DStep (triS k) ψ Γ Γ' := by
  obtain ⟨-, p, q, -, -, hpq, hp, hq⟩ := hJ
  have hD := h.delta
  have hα : 0 < bil (triS k) (Γ p) (Γ q) := by rw [hp, hq, bil_xv_xv]; norm_num
  have hdec : |ev ψ (Γ p) - bil (triS k) (Γ p) (Γ q) * ev ψ (Γ q)| < ev ψ (Γ p) := by
    rw [hp, hq, bil_xv_xv, ev_xv, ev_xv]
    have : (2 * (t : ℝ) + 2) * (ψ 1 + ψ 2) ≤ k * (ψ 1 + ψ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 * t + 2 ≤ k)) hD.le
    push_cast
    rw [abs_lt]; constructor <;> nlinarith [h.ratio]
  exact ⟨_, DStep.step Γ p q hpq hα hdec⟩

lemma step_J {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOK k ψ) {t : ℕ} (ht : 2 * (t + 2) ≤ k)
    {Γ Γ' : Fin 3 → Vec 3} (hJ : JInv t Γ) (hs : DStep (triS k) ψ Γ Γ') : JInv (t + 1) Γ' := by
  obtain ⟨h0, p, q, hp0, hq0, hpq, hp, hq⟩ := hJ
  have hD := h.delta
  have hxt : 0 < ev ψ (xv t) := h.ev_xv_pos (by omega)
  have hxt1 : 0 < ev ψ (xv (t + 1)) := h.ev_xv_pos (by omega)
  have hxt2 : 0 < ev ψ (xv (t + 2)) := h.ev_xv_pos (by omega)
  have he0 : 0 < ev ψ e0v := by rw [ev_e0v]; exact h.e0
  have hneg1 : bil (triS k) e0v (xv t) < 0 := by rw [bil_e0_xv]; omega
  have hneg2 : bil (triS k) e0v (xv (t + 1)) < 0 := by rw [bil_e0_xv]; push_cast; omega
  have hneg3 : bil (triS k) (xv t) e0v < 0 := by rw [bil_xv_e0]; omega
  have hneg4 : bil (triS k) (xv (t + 1)) e0v < 0 := by rw [bil_xv_e0]; push_cast; omega
  cases hs with
  | step i j hij hα hdec =>
    rcases cover3 hp0 hq0 hpq i with rfl | rfl | rfl <;>
      rcases cover3 hp0 hq0 hpq j with rfl | rfl | rfl
    · exact absurd rfl hij
    · rw [h0, hp] at hα; omega
    · rw [h0, hq] at hα; omega
    · rw [hp, h0] at hα; omega
    · exact absurd rfl hij
    · -- the move `x_t ↦ x_{t+2}`
      refine ⟨?_, j, i, hq0, hp0, hpq.symm, ?_, ?_⟩
      · rw [Function.update_of_ne (Ne.symm hp0), h0]
      · rw [Function.update_of_ne (Ne.symm hpq), hq]
      · rw [Function.update_self, hp, hq, bil_xv_xv, xv_sub_two]
        unfold normPos
        rw [ev_neg, if_pos (by linarith), neg_neg]
    · rw [hq, h0] at hα; omega
    · rw [hq, hp, bil_xv_xv, ev_xv, ev_xv] at hdec
      rw [ev_xv] at hxt hxt1
      push_cast at hdec hxt hxt1
      have := neg_abs_le (ψ 1 - ((t : ℝ) + 1) * (ψ 1 + ψ 2) - 2 * (ψ 1 - t * (ψ 1 + ψ 2)))
      linarith
    · exact absurd rfl hij

/-- **Proposition `lowerbound`**, combinatorial part: every descent from the standard basis that
has made `t` steps with `2(t + 1) ≤ k` can make another step. -/
theorem triK_descent_long {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOK k ψ)
    (chain : ℕ → (Fin 3 → Vec 3)) (hc0 : JInv 0 (chain 0)) {t : ℕ}
    (hchain : ∀ i < t, DStep (triS k) ψ (chain i) (chain (i + 1))) (ht : 2 * (t + 1) ≤ k) :
    ∃ Γ', DStep (triS k) ψ (chain t) Γ' := by
  have hJ : ∀ i ≤ t, JInv i (chain i) := by
    intro i hi
    induction i with
    | zero => exact hc0
    | succ i ih => exact step_J h (by omega) (ih (by omega)) (hchain i (by omega))
  exact nonterminal_J h ht (hJ t le_rfl)

/-- The order `(0, 1, 2)` lies in `Λ(triK k)` for `k ≥ 1`: the only chordless cycles are the
triangle and its rotations and reversals. -/
theorem triK_inLambda {k : ℕ} (hk : 1 ≤ k) : InLambda (triK k) 1 := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  intro ℓ w hw
  have hℓ : ℓ = 3 := le_antisymm (by simpa using Fintype.card_le_of_injective w hw.inj) hw.three
  subst hℓ
  have e : w = ![w 0, w 1, w 2] := by funext i; fin_cases i <;> rfl
  have hinj := hw.inj
  rw [e] at hinj ⊢
  generalize w 0 = a at hinj ⊢
  generalize w 1 = b at hinj ⊢
  generalize w 2 = c at hinj ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | (exfalso; revert hinj; decide)
    | (rw [wind, Fin.sum_univ_three]
       simp only [finRotate_apply]
       simp [IsFwd, IsBwd, triK, opos, Fin.forall_fin_succ]
       all_goals omega)


/-- `triK (2j)` is reached from the acyclic `triK 0` by `j` mutations, up to relabelling. -/
theorem triK_mutation (j : ℕ) :
    ∃ (ks : List (Fin 3)) (π : Equiv.Perm (Fin 3)), mutateSeq ks (triK 0) = relabel π (triK (2 * j)) := by
  induction j with
  | zero => exact ⟨[], 1, rfl⟩
  | succ j ih =>
    obtain ⟨ks, π, h⟩ := ih
    set τ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans π.symm
    have h1 : triK (2 * (j + 1)) = mutate 2 (relabel (Equiv.swap 1 2) (triK (2 * j))) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, ← mutate_triK, mutate_mutate]
    have h2 : relabel (Equiv.swap 1 2) (triK (2 * j)) = relabel τ (mutateSeq ks (triK 0)) := by
      rw [h, relabel_relabel]; congr 1; ext x; simp [τ]
    refine ⟨ks ++ [τ 2], τ.symm, ?_⟩
    rw [mutateSeq_append, h1, h2, ← relabel_mutate, relabel_symm]
    rfl

/-- **Proposition `lowerbound`**, the order: `(0, 1, 2)` lies in `Λ(triK (2j))` and, like a seed
order, has transport data to the acyclic `triK 0` (Proposition `anyclass`; axiom `neville_fn`). -/
theorem triK_transport {j : ℕ} (hj : 1 ≤ j) :
    ∃ L : Mat 3, IsTransport (triK 0) (companion (triK (2 * j))) L := by
  obtain ⟨ks, π, h⟩ := triK_mutation j
  exact isTransport_of_inLambda' (m := 2) (triK_isSkew 0) triK_zero_upper h
    (triK_inLambda (by omega))

/-! ### The eigenfunctionals -/

lemma reflProd_triS (k : ℕ) : reflProd (triS k) simple =
    !![3, (k : ℤ) + 6, -(k : ℤ) - 4; 2 - (k : ℤ), 3, -2; -(k : ℤ), 2, -1] := by
  have hl : List.finRange 3 = [0, 1, 2] := by decide
  simp only [reflProd, hl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflMat, vecMulVec, triS, companion, triK, simple, Matrix.mul_apply, Fin.sum_univ_three,
      vecMul, dotProduct, Pi.single_apply, Matrix.sub_apply, Matrix.one_apply] <;> ring

/-- The left eigenvector equations of the Coxeter matrix, coordinatewise. -/
lemma triK_eigen_eqs {k : ℕ} {l : Fin 3 → ℝ} {μ : ℝ}
    (h : ∀ x, l ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = μ * (l ⬝ᵥ x)) :
    3 * l 0 + (2 - k) * l 1 - k * l 2 = μ * l 0 ∧
      (k + 6) * l 0 + 3 * l 1 + 2 * l 2 = μ * l 1 ∧
      (-k - 4) * l 0 - 2 * l 1 - l 2 = μ * l 2 := by
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  have h2 := h (Pi.single 2 1)
  simp [reflProd_triS, toReal, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] at h0 h1 h2
  refine ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

/-- The left `ρ`-eigenvector, `ρ = 3 + 2√2`. -/
noncomputable def pP (k : ℕ) : Fin 3 → ℝ :=
  ![2 * (1 + √2) * k - 4, (k : ℝ) ^ 2 + 6 * k - 4 * √2, -(k : ℝ) ^ 2 - 4 * k + 4]

/-- The left `ρ⁻¹`-eigenvector (the Galois conjugate of `pP`). -/
noncomputable def pM (k : ℕ) : Fin 3 → ℝ :=
  ![2 * (1 - √2) * k - 4, (k : ℝ) ^ 2 + 6 * k + 4 * √2, -(k : ℝ) ^ 2 - 4 * k + 4]

lemma sqrt2_facts : √2 ^ 2 = 2 ∧ 1 < √2 ∧ √2 < 3 / 2 := by
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  exact ⟨hr, by nlinarith, by nlinarith⟩

lemma pP_zero_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pP k 0 := by
  obtain ⟨-, h1, -⟩ := sqrt2_facts
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [pP, Matrix.cons_val_zero]; nlinarith

lemma pM_zero_neg {k : ℕ} : pM k 0 < 0 := by
  obtain ⟨-, h1, -⟩ := sqrt2_facts
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [pM, Matrix.cons_val_zero]; nlinarith

/-- With the normalization of the algorithm, `λ₊ = a pP` and `λ₋ = b pM` with `ab > 0`. -/
theorem triK_eigen_form {k : ℕ} (hk : 1 ≤ k) {lp lm x0 : Fin 3 → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2) * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2)⁻¹ * (lm ⬝ᵥ x))
    (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR (companion (triK k)) x0 z)
    (hpos : 0 < chiR (companion (triK k)) x0 x0) :
    ∃ a b : ℝ, 0 < a * b ∧ lp = a • pP k ∧ lm = b • pM k := by
  obtain ⟨hr, -, -⟩ := sqrt2_facts
  set r := √2 with hr_def
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hinv : (3 + 2 * r)⁻¹ = 3 - 2 * r :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-4 : ℝ) * hr)
  rw [hinv] at hlm
  obtain ⟨p0, p1, -⟩ := triK_eigen_eqs hlp
  obtain ⟨m0, m1, -⟩ := triK_eigen_eqs hlm
  have hP0 := pP_zero_pos hk
  have hM0 := pM_zero_neg (k := k)
  set P0 : ℝ := 2 * (1 + r) * k - 4
  set P1 : ℝ := k ^ 2 + 6 * k - 4 * r
  set M0 : ℝ := 2 * (1 - r) * k - 4
  set M1 : ℝ := k ^ 2 + 6 * k + 4 * r
  set Q2 : ℝ := -k ^ 2 - 4 * k + 4
  have eP : pP k = ![P0, P1, Q2] := rfl
  have eM : pM k = ![M0, M1, Q2] := rfl
  rw [eP] at hP0 ⊢; rw [eM] at hM0 ⊢
  simp only [Matrix.cons_val_zero] at hP0 hM0
  have hP0ne : P0 ≠ 0 := hP0.ne'
  have hM0ne : M0 ≠ 0 := hM0.ne
  have hl1 : lp 1 * P0 = lp 0 * P1 := by
    simp only [P0, P1]; linear_combination (-2 : ℝ) * p0 + (-(k : ℝ)) * p1
  have hl2 : lp 2 * P0 = lp 0 * Q2 := by
    simp only [P0, Q2]; linear_combination (-2 * r) * p0 + ((k : ℝ) - 2) * p1 + (-4 * lp 0) * hr
  have hm1 : lm 1 * M0 = lm 0 * M1 := by
    simp only [M0, M1]; linear_combination (-2 : ℝ) * m0 + (-(k : ℝ)) * m1
  have hm2 : lm 2 * M0 = lm 0 * Q2 := by
    simp only [M0, Q2]; linear_combination (2 * r) * m0 + ((k : ℝ) - 2) * m1 + (-4 * lm 0) * hr
  set a := lp 0 / P0
  set b := lm 0 / M0
  have ea0 : lp 0 = a * P0 := by simp only [a]; field_simp
  have ea1 : lp 1 = a * P1 := by simp only [a]; field_simp; linarith
  have ea2 : lp 2 = a * Q2 := by simp only [a]; field_simp; linarith
  have eb0 : lm 0 = b * M0 := by simp only [b]; field_simp
  have eb1 : lm 1 = b * M1 := by simp only [b]; field_simp; linarith
  have eb2 : lm 2 = b * Q2 := by simp only [b]; field_simp; linarith
  refine ⟨a, b, ?_, ?_, ?_⟩
  · have hz0 := hx0 (Pi.single 0 1)
    have hz1 := hx0 (Pi.single 1 1)
    have hz2 := hx0 (Pi.single 2 1)
    have hzx := hx0 x0
    simp [chiR, companion, triK, toReal, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
      at hz0 hz1 hz2
    rw [← hzx] at hpos
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply] at hpos
    have key : (lp 0 + lm 0) * x0 0 + (lp 1 + lm 1) * x0 1 + (lp 2 + lm 2) * x0 2 =
        32 * ((k : ℝ) ^ 2 + 4 * k - 4) * (a * b) := by
      have ex0 : x0 0 = lp 0 + lm 0 := by linear_combination -hz0
      have ex1 : x0 1 = lp 1 + lm 1 + (k + 2) * (lp 0 + lm 0) := by
        linear_combination -hz1 - ((k : ℝ) + 2) * hz0
      have ex2 : x0 2 = lp 2 + lm 2 - k * (lp 0 + lm 0) + 2 * x0 1 := by
        linear_combination -hz2 + (k : ℝ) * hz0
      rw [ex2, ex1, ex0, ea0, ea1, ea2, eb0, eb1, eb2]
      simp only [P0, P1, M0, M1, Q2]
      linear_combination (-4 * (a - b) ^ 2 * ((k : ℝ) ^ 2 + 4 * k - 4)) * hr
    have hK : 0 < 32 * ((k : ℝ) ^ 2 + 4 * k - 4) := by nlinarith
    rw [key] at hpos
    exact pos_of_mul_pos_right hpos hK.le
  · funext i; fin_cases i <;> simp [ea0, ea1, ea2]
  · funext i; fin_cases i <;> simp [eb0, eb1, eb2]

/-- Positive multiples of the eigenvectors give an admissible functional once
`s² a pP(e₀) > b |pM(e₀)|`. -/
theorem psiOK_of_pos {k : ℕ} (hk : 1 ≤ k) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h0 : b * -pM k 0 < s ^ 2 * (a * pP k 0)) : PsiOK k (s • (a • pP k) + s⁻¹ • (b • pM k)) := by
  obtain ⟨-, hr1, hr2⟩ := sqrt2_facts
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hPd : 0 < pP k 1 + pP k 2 := by
    have e : pP k 1 + pP k 2 = 2 * k + 4 - 4 * √2 := by simp [pP]; ring
    rw [e]; linarith
  have hMd : 0 < pM k 1 + pM k 2 := by
    have e : pM k 1 + pM k 2 = 2 * k + 4 + 4 * √2 := by simp [pM]; ring
    rw [e]; linarith
  have hPR : 0 < 2 * pP k 1 - k * (pP k 1 + pP k 2) := by
    have e : 2 * pP k 1 - k * (pP k 1 + pP k 2) = 4 * ((2 + √2) * k - 2 * √2) := by
      simp [pP]; ring
    have : (2 + √2) * 1 ≤ (2 + √2) * k := mul_le_mul_of_nonneg_left hk1 (by linarith)
    rw [e]; linarith
  have hMR : 0 < 2 * pM k 1 - k * (pM k 1 + pM k 2) := by
    have e : 2 * pM k 1 - k * (pM k 1 + pM k 2) = 4 * ((2 - √2) * k + 2 * √2) := by
      simp [pM]; ring
    have : 0 < (2 - √2) * k := mul_pos (by linarith) (by linarith)
    rw [e]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : (s • (a • pP k) + s⁻¹ • (b • pM k)) 0 =
        s⁻¹ * (s ^ 2 * (a * pP k 0) - b * -pM k 0) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    rw [e]; exact mul_pos hsi (by linarith)
  · have e : (s • (a • pP k) + s⁻¹ • (b • pM k)) 1 + (s • (a • pP k) + s⁻¹ • (b • pM k)) 2 =
        s * a * (pP k 1 + pP k 2) + s⁻¹ * b * (pM k 1 + pM k 2) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact add_pos (mul_pos (mul_pos hs ha) hPd) (mul_pos (mul_pos hsi hb) hMd)
  · have e : 2 * (s • (a • pP k) + s⁻¹ • (b • pM k)) 1 - k * ((s • (a • pP k) + s⁻¹ • (b • pM k)) 1 +
        (s • (a • pP k) + s⁻¹ • (b • pM k)) 2) =
        s * a * (2 * pP k 1 - k * (pP k 1 + pP k 2)) +
          s⁻¹ * b * (2 * pM k 1 - k * (pM k 1 + pM k 2)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have := add_pos (mul_pos (mul_pos hs ha) hPR) (mul_pos (mul_pos hsi hb) hMR)
    linarith

lemma PsiOK.ne_zero {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOK k ψ) (hk : 2 ≤ k) (a : Fin 3) :
    ψ a ≠ 0 := by
  have : (2 : ℝ) * (ψ 1 + ψ 2) ≤ k * (ψ 1 + ψ 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h.delta.le
  have h1 : 0 < ψ 1 := by nlinarith [h.ratio, h.delta]
  have h2 : ψ 2 < 0 := by nlinarith [h.ratio, h.delta]
  fin_cases a
  · exact h.e0.ne'
  · exact h1.ne'
  · exact h2.ne

lemma normPos_neg_of_ne {n : ℕ} {ψ : Fin n → ℝ} {v : Vec n} (h : ev ψ v ≠ 0) :
    normPos (-ψ) v = -normPos ψ v := by
  unfold normPos
  rw [ev_neg_fun]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_neg (by linarith), if_pos h', neg_neg]
  · rw [if_pos (by linarith), if_neg (by linarith)]

/-- **Proposition `lowerbound`.** Let `λ₊`, `λ₋` be left eigenvectors of the Coxeter matrix of
`U(triK k, (0,1,2))` for `ρ^{±1}`, `ρ = 3 + 2√2`, with the relative sign of the algorithm
(`λ₊ + λ₋ = χ_U(x₀, -)` with `χ_U(x₀, x₀) > 0`), and let `s > 0` with `s² |λ₊(e₀)| > |λ₋(e₀)|`.
Then every run of the descent at `sλ₊ + s⁻¹λ₋` that stops after `t` steps has `k ≤ 2t + 1`; for
even `k` it takes at least `k/2 = (β - 2)/2` steps. -/
theorem lowerbound {k : ℕ} {lp lm x0 : Fin 3 → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2) * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2)⁻¹ * (lm ⬝ᵥ x))
    (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR (companion (triK k)) x0 z)
    (hpos : 0 < chiR (companion (triK k)) x0 x0)
    {s : ℝ} (hs : 0 < s) (hs0 : |lm 0| < s ^ 2 * |lp 0|)
    (chain : ℕ → (Fin 3 → Vec 3))
    (hc0 : chain 0 = fun a => normPos (s • lp + s⁻¹ • lm) (simple a)) {t : ℕ}
    (hchain : ∀ i < t, DStep (triS k) (s • lp + s⁻¹ • lm) (chain i) (chain (i + 1)))
    (hterm : ∀ Γ', ¬ DStep (triS k) (s • lp + s⁻¹ • lm) (chain t) Γ') :
    k ≤ 2 * t + 1 := by
  by_contra hk
  push Not at hk
  obtain ⟨a, b, hab, rfl, rfl⟩ := triK_eigen_form (by omega) hlp hlm hx0 hpos
  have hP0 := pP_zero_pos (k := k) (by omega)
  have hM0 := pM_zero_neg (k := k)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul] at hs0
  rcases lt_or_gt_of_ne (show a ≠ 0 by rintro h; rw [h, zero_mul] at hab; exact lt_irrefl _ hab)
    with ha | ha
  · -- `a, b < 0`: run the descent for `-ψ`
    have hb : b < 0 := by nlinarith
    rw [abs_of_neg ha, abs_of_neg hb, abs_of_pos hP0, abs_of_neg hM0] at hs0
    have hneg : -(s • (a • pP k) + s⁻¹ • (b • pM k)) =
        s • ((-a) • pP k) + s⁻¹ • ((-b) • pM k) := by
      funext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h := psiOK_of_pos (k := k) (by omega) (neg_pos.2 ha) (neg_pos.2 hb) hs (by linarith)
    rw [← hneg] at h
    have hJ0 : JInv 0 ((fun i l => -chain i l) 0) := by
      have e : (fun l => -chain 0 l) =
          fun l => normPos (-(s • (a • pP k) + s⁻¹ • (b • pM k))) (simple l) := by
        funext l; rw [hc0, normPos_neg_of_ne]
        rw [ev_simple]; intro h'
        exact h.ne_zero (by omega) l (by simp [h'])
      simp only; rw [e]; exact start_J h (by omega)
    obtain ⟨Γ', hΓ'⟩ := triK_descent_long (t := t) h (fun i l => -chain i l) hJ0
      (fun i hi => dstep_neg (hchain i hi)) (by omega)
    have := dstep_neg hΓ'
    simp only [neg_neg] at this
    exact hterm _ this
  · have hb : 0 < b := by nlinarith
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hP0, abs_of_neg hM0] at hs0
    have h := psiOK_of_pos (k := k) (by omega) ha hb hs (by linarith)
    obtain ⟨Γ', hΓ'⟩ := triK_descent_long (t := t) h chain (hc0 ▸ start_J h (by omega)) hchain
      (by omega)
    exact hterm _ hΓ'

/-! ### The normalization of the solver -/

/-- Row `0` of `adj(μI - c)` for the Coxeter matrix `c` of `U(triK k, (0,1,2))`. -/
noncomputable def adjRow (k : ℕ) (μ : ℝ) : Fin 3 → ℝ :=
  fun j => adjugate (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - toReal (reflProd (triS k) simple)) 0 j

lemma det_triK_char (k : ℕ) (μ : ℝ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - toReal (reflProd (triS k) simple)).det =
      (μ + 1) * (μ ^ 2 - 6 * μ + 1) := by
  rw [reflProd_triS, Matrix.det_fin_three]
  simp [toReal, Matrix.sub_apply]
  ring

lemma adjRow_zero (k : ℕ) (μ : ℝ) : adjRow k μ 0 = (μ - 1) ^ 2 := by
  simp only [adjRow, Matrix.adjugate_fin_three, reflProd_triS]
  simp [toReal, Matrix.sub_apply]
  ring

lemma adjRow_eigen {k : ℕ} {μ : ℝ} (hμ : μ ^ 2 - 6 * μ + 1 = 0) (x : Fin 3 → ℝ) :
    adjRow k μ ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = μ * (adjRow k μ ⬝ᵥ x) := by
  set C := toReal (reflProd (triS k) simple)
  set A := μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - C
  have hdet : A.det = 0 := by simp only [A, C]; rw [det_triK_char, hμ, mul_zero]
  have hadj : adjugate A * A = 0 := by rw [adjugate_mul, hdet, zero_smul]
  have hrow : adjRow k μ ᵥ* C = μ • adjRow k μ := by
    have hC : C = μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A := by simp [A]
    funext j
    have h1 := congrFun (congrFun hadj 0) j
    simp only [Matrix.zero_apply] at h1
    simp only [vecMul, dotProduct, adjRow, Pi.smul_apply, smul_eq_mul]
    rw [hC]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [Matrix.mul_apply] at h1
    rw [h1]; simp; fin_cases j <;> simp <;> ring
  rw [dotProduct_mulVec, hrow, smul_dotProduct, smul_eq_mul]

/-- **Proposition `lowerbound`** with the normalization of the solver (`mutation_acyclic.py`,
`ExactOrder`): `λ₊` is row `0` of `adj(ρI - c)` and `λ₋ = ±ρ²` times row `0` of `adj(ρ⁻¹I - c)`,
with the sign of the algorithm. Then `|λ₊(e₀)| = |λ₋(e₀)| = (ρ - 1)²`, so the condition of
`lowerbound` is `s > 1`, as in the writeup. -/
theorem lowerbound_solver {k : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {x0 : Fin 3 → ℝ}
    (hx0 : ∀ z, (adjRow k (3 + 2 * √2) +
      (ε * (3 + 2 * √2) ^ 2) • adjRow k (3 + 2 * √2)⁻¹) ⬝ᵥ z = chiR (companion (triK k)) x0 z)
    (hpos : 0 < chiR (companion (triK k)) x0 x0) {s : ℝ} (hs : 1 < s)
    (chain : ℕ → (Fin 3 → Vec 3))
    (hc0 : chain 0 = fun a => normPos (s • adjRow k (3 + 2 * √2) +
      s⁻¹ • ((ε * (3 + 2 * √2) ^ 2) • adjRow k (3 + 2 * √2)⁻¹)) (simple a)) {t : ℕ}
    (hchain : ∀ i < t, DStep (triS k) (s • adjRow k (3 + 2 * √2) +
      s⁻¹ • ((ε * (3 + 2 * √2) ^ 2) • adjRow k (3 + 2 * √2)⁻¹)) (chain i) (chain (i + 1)))
    (hterm : ∀ Γ', ¬ DStep (triS k) (s • adjRow k (3 + 2 * √2) +
      s⁻¹ • ((ε * (3 + 2 * √2) ^ 2) • adjRow k (3 + 2 * √2)⁻¹)) (chain t) Γ') :
    k ≤ 2 * t + 1 := by
  obtain ⟨hr, hr1, -⟩ := sqrt2_facts
  have hρ : (3 + 2 * √2) ^ 2 - 6 * (3 + 2 * √2) + 1 = 0 := by linear_combination 4 * hr
  have hinv : (3 + 2 * √2)⁻¹ = 3 - 2 * √2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-4 : ℝ) * hr)
  have hρ' : (3 + 2 * √2)⁻¹ ^ 2 - 6 * (3 + 2 * √2)⁻¹ + 1 = 0 := by
    rw [hinv]; linear_combination 4 * hr
  refine lowerbound (adjRow_eigen hρ) (fun x => ?_) hx0 hpos (by linarith) ?_ chain hc0 hchain
    hterm
  · rw [smul_dotProduct, smul_dotProduct, adjRow_eigen hρ', smul_eq_mul, smul_eq_mul]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, adjRow_zero]
    have e : (3 + 2 * √2) ^ 2 * ((3 + 2 * √2)⁻¹ - 1) ^ 2 = (2 + 2 * √2) ^ 2 := by
      rw [hinv]; linear_combination (16 * √2 ^ 2 + 16 * √2 - 16) * hr
    have e' : (3 + 2 * √2 - 1) ^ 2 = (2 + 2 * √2) ^ 2 := by ring
    have hX : 0 < (2 + 2 * √2) ^ 2 := by positivity
    have hs2 : 1 < s ^ 2 := by nlinarith
    rw [mul_assoc, e, e', abs_of_pos hX]
    rcases hε with rfl | rfl
    · rw [one_mul, abs_of_pos hX]; nlinarith
    · rw [neg_one_mul, abs_neg, abs_of_pos hX]; nlinarith

end QuiverMutation
