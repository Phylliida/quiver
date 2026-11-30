import QuiverMutation.UserImpl.RulesR1

/-!
# Rule Tri (rank-one triple) and its soundness

`TERMINATION-PROOF.md` §10.1. Three vectors of a state with pairwise `A`-entries `±2` and
`A₁₂ A₁₃ A₂₃ = +8` (`A = U + Uᵀ`) fire the rule: `A` has rank one on their span.

Soundness (`not_psiFinite_of_tri`, Lemma 10.1): put `w₁ = z₁`, `w₂ = ℓ₂ z₂`, `w₃ = ℓ₃ z₃` with `ℓ_j = A₁ⱼ/2 = ±1`,
so that `A(w_p, w_q) = 2` for all `p, q`. For `v` with `A(w_p, v) = A(w_q, v) = 2`,
`s_{w_p} s_{w_q} v = v + 2(w_p − w_q)` (`refl_refl_translate`). Hence every
`f(m, m') = w₁ + 2m(w₂ − w₁) + 2m'(w₃ − w₁)`, `m, m' ∈ ℤ`, is a real root, with height
`ψ(w₁) + 2m d₁ + 2m' d₂`. If `d₁ = ψ(w₂ − w₁) = 0` the roots `f(m, 0)` all have height `ψ(w₁)`; otherwise rounding
`m` for each `m'` gives heights of absolute value `≤ |d₁|`. The roots are distinct because the state is a basis.
So some `R_H` is infinite (no density argument is needed).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **Rule Tri** at the family `C`: three vectors with pairwise `A`-entries `±2` and product `+8`. -/
def TriFires (U : Mat n) (C : Fin n → Vec n) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ |bil (U + Uᵀ) (C i) (C j)| = 2 ∧ |bil (U + Uᵀ) (C i) (C k)| = 2 ∧
    |bil (U + Uᵀ) (C j) (C k)| = 2 ∧
    bil (U + Uᵀ) (C i) (C j) * bil (U + Uᵀ) (C i) (C k) * bil (U + Uᵀ) (C j) (C k) = 8

instance (U : Mat n) (C : Fin n → Vec n) : Decidable (TriFires U C) := by
  unfold TriFires; infer_instance

section Tri

variable {S : Mat n} {ψ : Fin n → ℝ}

/-- `s_u s_v z = z + 2(u − v)` when `A(u,v) = A(u,z) = A(v,z) = 2`. -/
lemma refl_refl_translate {u v z : Vec n} (huv : bil S u v = 2) (huz : bil S u z = 2) (hvz : bil S v z = 2) :
    reflMat S u *ᵥ (reflMat S v *ᵥ z) = z + (2 : ℤ) • (u - v) := by
  rw [reflMat_mulVec S v z, hvz, reflMat_mulVec, bil_sub_smul_right, huz, huv]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma bil_affine (u w1 w2 w3 : Vec n) (c c' : ℤ) :
    bil S u (w1 + c • (w2 - w1) + c' • (w3 - w1)) =
      bil S u w1 + c * (bil S u w2 - bil S u w1) + c' * (bil S u w3 - bil S u w1) := by
  simp only [bil, mulVec_add, mulVec_smul, mulVec_sub, dotProduct_add, dotProduct_smul, dotProduct_sub,
    smul_eq_mul]

lemma ev_affine (w1 w2 w3 : Vec n) (c c' : ℤ) :
    ev ψ (w1 + c • (w2 - w1) + c' • (w3 - w1)) =
      ev ψ w1 + c * (ev ψ w2 - ev ψ w1) + c' * (ev ψ w3 - ev ψ w1) := by
  simp only [ev_add, ev_smul, sub_eq_add_neg, ev_neg]

variable (hS : IsCartanLike S)
include hS

/-- **Lemma 10.1**: a rank-one triple of real roots in general position makes `PsiFinite` fail. -/
theorem not_psiFinite_of_tri {z1 z2 z3 : Vec n} (h1 : IsRealRoot S z1) (h2 : IsRealRoot S z2)
    (h3 : IsRealRoot S z3)
    (hind : ∀ c1 c2 c3 : ℤ, c1 • z1 + c2 • z2 + c3 • z3 = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0)
    (h12 : |bil S z1 z2| = 2) (h13 : |bil S z1 z3| = 2) (_h23 : |bil S z2 z3| = 2)
    (hprod : bil S z1 z2 * bil S z1 z3 * bil S z2 z3 = 8) : ¬ PsiFinite S ψ := by
  intro hPF
  -- the signs
  obtain ⟨l2, hl2, he2⟩ : ∃ l : ℤ, (l = 1 ∨ l = -1) ∧ bil S z1 z2 = 2 * l := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.1 h12 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  obtain ⟨l3, hl3, he3⟩ : ∃ l : ℤ, (l = 1 ∨ l = -1) ∧ bil S z1 z3 = 2 * l := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.1 h13 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  have hsq2 : l2 * l2 = 1 := by rcases hl2 with rfl | rfl <;> norm_num
  have hsq3 : l3 * l3 = 1 := by rcases hl3 with rfl | rfl <;> norm_num
  have he23 : bil S z2 z3 = 2 * l2 * l3 := by
    rw [he2, he3] at hprod
    have h4 : 4 * (l2 * l3 * bil S z2 z3) = 8 := by linear_combination hprod
    have : l2 * l3 * bil S z2 z3 = 2 := by omega
    calc bil S z2 z3 = (l2 * l2) * (l3 * l3) * bil S z2 z3 := by rw [hsq2, hsq3]; ring
      _ = 2 * l2 * l3 := by linear_combination l2 * l3 * this
  -- the rescaled triple: all pairings are `2`
  set w1 := z1
  set w2 := l2 • z2
  set w3 := l3 • z3
  have hb11 : bil S w1 w1 = 2 := h1.bil_self hS
  have hb22 : bil S w2 w2 = 2 := by
    simp only [w2, bil_smul_left', bil_smul_right', h2.bil_self hS]; linear_combination 2 * hsq2
  have hb33 : bil S w3 w3 = 2 := by
    simp only [w3, bil_smul_left', bil_smul_right', h3.bil_self hS]; linear_combination 2 * hsq3
  have hb12 : bil S w1 w2 = 2 := by
    simp only [w1, w2, bil_smul_right', he2]; linear_combination 2 * hsq2
  have hb13 : bil S w1 w3 = 2 := by
    simp only [w1, w3, bil_smul_right', he3]; linear_combination 2 * hsq3
  have hb23 : bil S w2 w3 = 2 := by
    simp only [w2, w3, bil_smul_left', bil_smul_right', he23]
    linear_combination (2 * l3 * l3) * hsq2 + 2 * hsq3
  have hb21 : bil S w2 w1 = 2 := by rw [bil_comm hS]; exact hb12
  have hb31 : bil S w3 w1 = 2 := by rw [bil_comm hS]; exact hb13
  have hb32 : bil S w3 w2 = 2 := by rw [bil_comm hS]; exact hb23
  have hr1 : IsRealRoot S w1 := h1
  have hr2 : IsRealRoot S w2 := smul_pm_isRealRoot hS hl2 h2
  have hr3 : IsRealRoot S w3 := smul_pm_isRealRoot hS hl3 h3
  -- the affine lattice of roots
  set f : ℤ → ℤ → Vec n := fun m m' => w1 + (2 * m) • (w2 - w1) + (2 * m') • (w3 - w1) with hfdef
  have hpair : ∀ u, bil S u w1 = 2 → bil S u w2 = 2 → bil S u w3 = 2 → ∀ m m', bil S u (f m m') = 2 := by
    intro u hu1 hu2 hu3 m m'
    simp only [hfdef, bil_affine, hu1, hu2, hu3]; ring
  have hf1 := hpair w1 hb11 hb12 hb13
  have hf2 := hpair w2 hb21 hb22 hb23
  have hf3 := hpair w3 hb31 hb32 hb33
  have hW : ∀ u, IsRealRoot S u → ∀ v, IsRealRoot S v → ∀ z, IsRealRoot S z →
      IsRealRoot S (reflMat S u *ᵥ (reflMat S v *ᵥ z)) := fun u hu v hv z hz =>
    (hu.reflMat_isW hS).isRealRoot ((hv.reflMat_isW hS).isRealRoot hz)
  have hstep2 : ∀ m m', f (m + 1) m' = reflMat S w2 *ᵥ (reflMat S w1 *ᵥ f m m') := fun m m' => by
    rw [refl_refl_translate hb21 (hf2 m m') (hf1 m m')]
    ext i; simp only [hfdef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hstep2' : ∀ m m', f (m - 1) m' = reflMat S w1 *ᵥ (reflMat S w2 *ᵥ f m m') := fun m m' => by
    rw [refl_refl_translate hb12 (hf1 m m') (hf2 m m')]
    ext i; simp only [hfdef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hstep3 : ∀ m m', f m (m' + 1) = reflMat S w3 *ᵥ (reflMat S w1 *ᵥ f m m') := fun m m' => by
    rw [refl_refl_translate hb31 (hf3 m m') (hf1 m m')]
    ext i; simp only [hfdef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hstep3' : ∀ m m', f m (m' - 1) = reflMat S w1 *ᵥ (reflMat S w3 *ᵥ f m m') := fun m m' => by
    rw [refl_refl_translate hb13 (hf1 m m') (hf3 m m')]
    ext i; simp only [hfdef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hroot0 : ∀ m, IsRealRoot S (f m 0) := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa [hfdef] using hr1
    | succ m ih => rw [hstep2]; exact hW _ hr2 _ hr1 _ ih
    | pred m ih => rw [hstep2']; exact hW _ hr1 _ hr2 _ ih
  have hroot : ∀ m' m, IsRealRoot S (f m m') := by
    intro m'
    induction m' using Int.induction_on with
    | zero => exact hroot0
    | succ m' ih => intro m; rw [hstep3]; exact hW _ hr3 _ hr1 _ (ih m)
    | pred m' ih => intro m; rw [hstep3']; exact hW _ hr1 _ hr3 _ (ih m)
  -- distinct parameters give distinct roots
  have hfinj : ∀ m1 m1' m2 m2', f m1 m1' = f m2 m2' → m1 = m2 ∧ m1' = m2' := by
    intro m1 m1' m2 m2' he
    have h0 : (-(2 * (m1 - m2)) - 2 * (m1' - m2')) • z1 + (2 * (m1 - m2) * l2) • z2 +
        (2 * (m1' - m2') * l3) • z3 = 0 := by
      have := congrArg (fun v => v - f m2 m2') he
      simp only [sub_self, hfdef, w1, w2, w3] at this
      rw [← this]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    obtain ⟨-, c2, c3⟩ := hind _ _ _ h0
    have hl2' : l2 ≠ 0 := by rcases hl2 with rfl | rfl <;> norm_num
    have hl3' : l3 ≠ 0 := by rcases hl3 with rfl | rfl <;> norm_num
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.1 c2 with h | h
      · omega
      · exact absurd h hl2'
    · rcases mul_eq_zero.1 c3 with h | h
      · omega
      · exact absurd h hl3'
  -- heights
  set d1 := ev ψ w2 - ev ψ w1 with hd1
  set d2 := ev ψ w3 - ev ψ w1 with hd2
  have hevf : ∀ m m', ev ψ (f m m') = ev ψ w1 + 2 * m * d1 + 2 * m' * d2 := fun m m' => by
    simp only [hfdef, ev_affine]; push_cast; ring
  by_cases hd : d1 = 0
  · -- constant heights along `m`
    have hinj : Function.Injective fun m : ℕ => f m 0 := fun a b h =>
      by exact_mod_cast (hfinj _ _ _ _ h).1
    apply Set.infinite_range_of_injective hinj
    refine (hPF.2 |ev ψ w1|).subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨hroot 0 m, by rw [hevf, hd]; simp⟩
  · -- round `m` for each `m'`
    set mm : ℕ → ℤ := fun m' => round (-(ev ψ w1 + 2 * (m' : ℤ) * d2) / (2 * d1)) with hmm
    have hinj : Function.Injective fun m' : ℕ => f (mm m') m' := fun a b h =>
      by exact_mod_cast (hfinj _ _ _ _ h).2
    apply Set.infinite_range_of_injective hinj
    refine (hPF.2 |d1|).subset ?_
    rintro _ ⟨m', rfl⟩
    refine ⟨hroot _ _, ?_⟩
    rw [hevf]
    set t : ℝ := -(ev ψ w1 + 2 * (m' : ℤ) * d2) / (2 * d1) with ht
    have hr : |t - (mm m' : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have hval : ev ψ w1 + 2 * (mm m' : ℝ) * d1 + 2 * ((m' : ℤ) : ℝ) * d2 = 2 * d1 * ((mm m' : ℝ) - t) := by
      rw [ht]; field_simp; push_cast; ring
    rw [hval, abs_mul, abs_mul, abs_sub_comm (mm m' : ℝ) t, abs_two]
    calc 2 * |d1| * |t - (mm m' : ℝ)| ≤ 2 * |d1| * (1 / 2) := by gcongr
      _ = |d1| := by ring

end Tri

/-- Three distinct vectors of a basis are linearly independent over `ℤ`. -/
lemma comb3_eq_zero {C : Fin n → Vec n} (hdet : IsUnit (colMat C).det) {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {c1 c2 c3 : ℤ} (h : c1 • C i + c2 • C j + c3 • C k = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  set c : Vec n := c1 • simple i + c2 • simple j + c3 • simple k with hc
  have hPc : colMat C *ᵥ c = 0 := by
    rw [hc, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, colMat_mulVec_simple,
      colMat_mulVec_simple, colMat_mulVec_simple, h]
  have hc0 : c = 0 := by
    have := congrArg ((colMat C)⁻¹ *ᵥ ·) hPc
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at this
    exact this
  have ei := congrFun hc0 i
  have ej := congrFun hc0 j
  have ek := congrFun hc0 k
  simp [hc, simple, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk] at ei ej ek
  exact ⟨ei, ej, ek⟩

/-- **Tri at a state of the adjacent descent**: if Tri fires at a state reached by `AStep`s (whose Gram matrix
is upper unitriangular), `PsiFinite` fails. -/
theorem not_psiFinite_of_triFires {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (AStep U ψ) (initFamily ψ) C) (hgram : IsUnitri (gram U C))
    (h : TriFires U C) : ¬ PsiFinite (U + Uᵀ) ψ := by
  obtain ⟨i, j, k, hij, hik, hjk, h12, h13, h23, hprod⟩ := h
  have hn : 2 ≤ n := by
    by_contra hn
    push Not at hn
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  have hdet : IsUnit (colMat C).det :=
    isUnit_det_of_gram hU (π := 1) (by rw [comp_one_perm, colMat_gram]; exact hgram)
  exact not_psiFinite_of_tri (isCartanLike_symm_of_unitri hU) (isRealRoot_of_astep hU hn hreach i)
    (isRealRoot_of_astep hU hn hreach j) (isRealRoot_of_astep hU hn hreach k)
    (fun c1 c2 c3 hc => comb3_eq_zero hdet hij hik hjk hc) h12 h13 h23 hprod

end QuiverMutation.UserImpl
