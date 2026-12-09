import QuiverMutation.Positivity.Scale

/-!
# Rank-2 `ψ`-check for products of two ray elements

For `B ∈ Mat 2` skew with `B i j > 0` (`i ≠ j`): the diagonal data of `Ψ_i Ψ_j`, `Ψ_i = exp{q₁ Li_{t₁ e_i}, ·}`,
`Ψ_j = exp{q₂ Li_{t₂ e_j}, ·}`, is `q₁ Li_{t₁ e_i} + q₂ Li_{t₂ e_j}` (`thetaD_prod2`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {B : Mat 2} (hB : IsSkew B)

include hB in
lemma om2_ij {i j : Fin 2} (hij : i ≠ j) (a b : Fin 2 →₀ ℕ) :
    om B a b = B i j * ((a i : ℤ) * b j - (a j : ℤ) * b i) := by
  have b00 : B 0 0 = 0 := by have := hB 0 0; linarith
  have b11 : B 1 1 = 0 := by have := hB 1 1; linarith
  have b10 : B 1 0 = -B 0 1 := hB 0 1
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [om, Fin.sum_univ_two, b00, b11, b10]; ring
  · simp [om, Fin.sum_univ_two, b00, b11, b10]; ring
  · exact absurd rfl hij

lemma univ_two {i j : Fin 2} (hij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

include hB in
theorem thetaD_prod2 {i j : Fin 2} (hij : i ≠ j) (hβ : 0 < B i j) {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    (ht₂ : 1 ≤ t₂) (q₁ q₂ : ℚ) :
    ThetaD B (Sall 2) AddClosed.sall (liU hB (t₁ • eb i) q₁ * liU hB (t₂ • eb j) q₂) =
      q₁ • liH (t₁ • eb i) + q₂ • liH (t₂ • eb j) := by
  classical
  set Xi := liU hB (t₁ • eb i) q₁
  set Xj := liU hB (t₂ • eb j) q₂
  have mi := liU_mem hB (t₁ • eb i) q₁
  have mj := liU_mem hB (t₂ • eb j) q₂
  have hx := (G B _ _).mul_mem mi mj
  have hom := om2_ij hB hij
  have ei : ∀ (k : ℕ), ((k • eb i : Fin 2 →₀ ℕ) i : ℤ) = k ∧ ((k • eb i : Fin 2 →₀ ℕ) j : ℤ) = 0 := by
    intro k; simp [eb, Finsupp.single_apply, hij, Ne.symm hij]
  have ej : ∀ (k : ℕ), ((k • eb j : Fin 2 →₀ ℕ) j : ℤ) = k ∧ ((k • eb j : Fin 2 →₀ ℕ) i : ℤ) = 0 := by
    intro k; simp [eb, Finsupp.single_apply, hij, Ne.symm hij]
  have hZ : ∀ w : Fin 2 →₀ ℕ, IsPrim w →
      psiR B (Sall 2) AddClosed.sall w (Xi * Xj) = zeroPart B (Sall 2) AddClosed.sall (zfun B w) (Xi * Xj) := by
    intro w hw
    rw [← zeroPart_ray_eq_psiR hB AddClosed.sall zero_not_mem_sall hw.1 hx (z := (0 : Fin 2 → ℤ))
      (by simp [zval]) (fun a ha _ => ?_)]
    · exact zeroPart_self (AddClosed.sall.zero _) (zero_not_mem_Szero zero_not_mem_sall _)
        (AddClosed.sall.zero _) (0 : Fin 2 → ℤ) (fun a ha => ⟨ha, by simp [zval]⟩)
        (zeroPart_mem AddClosed.sall zero_not_mem_sall hB _ hx)
    · have h := ha.2
      rw [zval_zfun, hom] at h
      have h' : (a i : ℤ) * w j = a j * w i := by
        rcases mul_eq_zero.1 h with h1 | h1
        · exact absurd h1 hβ.ne'
        · linarith
      intro k l
      rcases univ_two hij k with rfl | rfl <;> rcases univ_two hij l with rfl | rfl <;> linarith
  have hT : ∀ w : Fin 2 →₀ ℕ, IsPrim w → ∀ a, a ≠ 0 → Par w a →
      coeff a (ThetaD B (Sall 2) AddClosed.sall (Xi * Xj)) =
        coeff a (logG B (zeroPart B (Sall 2) AddClosed.sall (zfun B w) (Xi * Xj)).val) := by
    intro w hw a ha0 hpar
    rw [← hZ w hw, ← thetaR, thetaR_eq_projR hB AddClosed.sall zero_not_mem_sall hw hx, coeff_projR,
      if_pos ⟨ha0, hpar⟩]
  have ne : ∀ (v : Fin 2 →₀ ℕ), v ≠ 0 → ∀ t : ℕ, 1 ≤ t → t • v ∈ Sall 2 := fun v hv t ht h => by
    rw [smul_eq_zero] at h; exact h.elim (fun h' => by omega) hv
  have hti : t₁ • eb i ≠ (0 : Fin 2 →₀ ℕ) := fun h => by
    have := congrArg (fun x => x i) h; simp [eb] at this; omega
  have htj : t₂ • eb j ≠ (0 : Fin 2 →₀ ℕ) := fun h => by
    have := congrArg (fun x => x j) h; simp [eb] at this; omega
  have zf : ∀ (u : Fin 2 →₀ ℕ) (v : Fin 2 →₀ ℕ) (s : ℕ), zval (zfun B u) (s • v) = s * om B v u := by
    intro u v s; rw [zval_nsmul, zval_zfun, nsmul_eq_mul]
  have mZ : ∀ (z : Fin 2 → ℤ) (v : Fin 2 →₀ ℕ) (q : ℚ), v ≠ 0 → zval z v = 0 →
      liU hB v q ∈ G B (Szero z (Sall 2)) (AddClosed.sall.zero z) := fun z v q hv h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨ne v hv t ht, by rw [zval_nsmul, h, smul_zero]⟩
  have mP : ∀ (z : Fin 2 → ℤ) (v : Fin 2 →₀ ℕ) (q : ℚ), v ≠ 0 → 0 < zval z v →
      liU hB v q ∈ G B (Spos z (Sall 2)) (AddClosed.sall.pos z) := fun z v q hv h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨ne v hv t ht, by
      rw [zval_nsmul, nsmul_eq_mul]; exact mul_pos (by exact_mod_cast ht) h⟩
  have mN : ∀ (z : Fin 2 → ℤ) (v : Fin 2 →₀ ℕ) (q : ℚ), v ≠ 0 → zval z v < 0 →
      liU hB v q ∈ G B (Sneg z (Sall 2)) (AddClosed.sall.neg z) := fun z v q hv h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨ne v hv t ht, by
      rw [zval_nsmul, nsmul_eq_mul]; exact mul_neg_of_pos_of_neg (by exact_mod_cast ht) h⟩
  have zvi : ∀ u : Fin 2 →₀ ℕ, zval (zfun B u) (t₁ • eb i) = t₁ * (B i j * u j) := by
    intro u; rw [zval_zfun, hom, (ei t₁).1, (ei t₁).2]; ring
  have zvj : ∀ u : Fin 2 →₀ ℕ, zval (zfun B u) (t₂ • eb j) = -(t₂ * (B i j * u i)) := by
    intro u; rw [zval_zfun, hom, (ej t₂).1, (ej t₂).2]; ring
  ext a
  by_cases ha0 : a = 0
  · subst ha0; rw [coeff_ThetaD, if_pos rfl, map_add, coeff_smul, coeff_smul, liH_coeff_zero,
      liH_coeff_zero]; ring
  obtain ⟨w, hw, s, hs⟩ := exists_prim ha0
  have hpar : Par w a := hs ▸ par_smul w s
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact ha0 hs
  rw [hT w hw a ha0 hpar, map_add, coeff_smul, coeff_smul]
  -- coefficients of `Li_{t e_k}` at `a = s w`
  have cL : ∀ (k : Fin 2) (t : ℕ), (∃ l, l ≠ k ∧ w l ≠ 0) → coeff a (liH (t • eb k)) = 0 := by
    intro k t ⟨l, hlk, hl⟩
    refine coeff_liH_of_not fun r hr h => ?_
    have := congrArg (fun x => x l) (hs.symm.trans h)
    simp [eb, Finsupp.single_apply, Ne.symm hlk] at this
    omega
  by_cases hwi : w = eb i
  · subst hwi
    have hz := zeroPart_eq (B := B) AddClosed.sall zero_not_mem_sall (zfun B (eb i)) (x := Xi)
      (g := Xi * Xj) ⟨mZ _ _ _ hti (by rw [zvi]; simp [eb, Finsupp.single_apply, hij]), 1,
        (G B _ _).one_mem, Xj, mN _ _ _ htj (by
          rw [zvj]; simp [eb]; exact mul_pos (by exact_mod_cast ht₂) hβ), by simp⟩
    rw [hz, logG_liU, coeff_smul, cL j t₂ ⟨i, hij, by simp [eb]⟩, mul_zero, add_zero]
  by_cases hwj : w = eb j
  · subst hwj
    have hz := zeroPart_eq (B := B) AddClosed.sall zero_not_mem_sall (zfun B (eb j)) (x := Xj)
      (g := Xi * Xj) ⟨mZ _ _ _ htj (by rw [zvj]; simp [eb, Finsupp.single_apply, Ne.symm hij]), Xi,
        mP _ _ _ hti (by rw [zvi]; simp [eb]; exact mul_pos (by exact_mod_cast ht₁) hβ), 1,
        (G B _ _).one_mem, by simp⟩
    rw [hz, logG_liU, coeff_smul, cL i t₁ ⟨j, Ne.symm hij, by simp [eb]⟩, mul_zero, zero_add]
  · have hwi' : w i ≠ 0 := by
      intro h; apply hwj; apply hw.eq_eb
      intro k l
      rcases univ_two hij k with rfl | rfl <;> rcases univ_two hij l with rfl | rfl <;>
        simp [eb, Finsupp.single_apply, h, hij, Ne.symm hij]
    have hwj' : w j ≠ 0 := by
      intro h; apply hwi; apply hw.eq_eb
      intro k l
      rcases univ_two hij k with rfl | rfl <;> rcases univ_two hij l with rfl | rfl <;>
        simp [eb, Finsupp.single_apply, h, hij, Ne.symm hij]
    have pi : (0 : ℤ) < w i := by exact_mod_cast Nat.pos_of_ne_zero hwi'
    have pj : (0 : ℤ) < w j := by exact_mod_cast Nat.pos_of_ne_zero hwj'
    have hz := zeroPart_eq (B := B) AddClosed.sall zero_not_mem_sall (zfun B w) (x := 1) (g := Xi * Xj)
      ⟨(G B _ _).one_mem, Xi, mP _ _ _ hti (by
        rw [zvi]; exact mul_pos (by exact_mod_cast ht₁) (mul_pos hβ pj)), Xj, mN _ _ _ htj (by
        rw [zvj]; exact neg_neg_of_pos (mul_pos (by exact_mod_cast ht₂) (mul_pos hβ pi))), by simp⟩
    rw [hz, logG_one' hB, map_zero, cL i t₁ ⟨j, Ne.symm hij, hwj'⟩, cL j t₂ ⟨i, hij, hwi'⟩]
    ring

end QuiverMutation.Positivity
