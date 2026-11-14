import QuiverMutation.FlipMoves
import QuiverMutation.DominantLimit

/-!
# Wild quivers have a vertex of degree at least three

If every vertex has weighted degree `≤ 2`, the symmetrized Euler form `U + Uᵀ = 2 - |B|` is
positive semidefinite. An eigenvector `v = a + i b` of `Φ` for an eigenvalue `μ` with `|μ| ≠ 1`
satisfies `χ(a, a) + χ(b, b) = 0` (`Φ` preserves `χ`), so `a` and `b` lie in the kernel of
`U + Uᵀ`, hence are fixed by `Φ`, which forces `v = 0`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The symmetrized Euler matrix `U + Uᵀ`, as a real matrix. -/
noncomputable def symR (B : Mat n) : Matrix (Fin n) (Fin n) ℝ :=
  toReal (companion B + (companion B)ᵀ)

lemma ppR_add_neg (x : ℤ) : ppR x + ppR (-x) = |(x : ℝ)| := by
  rcases le_total 0 x with h | h
  · rw [ppR_of_nonneg h, ppR_of_nonpos (by linarith), abs_of_nonneg (by exact_mod_cast h)]; ring
  · rw [ppR_of_nonpos h, ppR_of_nonneg (by linarith), abs_of_nonpos (by exact_mod_cast h)]
    push_cast; ring

lemma symR_apply {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (i j : Fin n) :
    symR B i j = (if i = j then 2 else 0) - |(B i j : ℝ)| := by
  have h1 := companion_real hskew hup i j
  have h2 := companion_real hskew hup j i
  simp only [symR, toReal, map_apply, Int.coe_castRingHom, add_apply, transpose_apply,
    Int.cast_add]
  rw [h1, h2, hskew i j]
  have hpp := ppR_add_neg (B i j)
  by_cases hij : i = j
  · subst hij; simp only [if_true]; linarith
  · rw [if_neg hij, if_neg (Ne.symm hij), if_neg hij]; linarith

lemma symR_psd {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hdeg : ∀ z, ∑ x, |(B z x : ℝ)| ≤ 2) (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (symR B *ᵥ x) := by
  have hsym : ∀ i j, |(B i j : ℝ)| = |(B j i : ℝ)| := fun i j => by
    rw [hskew i j]; push_cast; rw [abs_neg]
  have hrow : ∀ i, x i * ∑ j, symR B i j * x j =
      2 * x i ^ 2 - ∑ j, |(B i j : ℝ)| * (x i * x j) := by
    intro i
    rw [Finset.mul_sum]
    have : ∀ j, x i * (symR B i j * x j) =
        (if i = j then 2 * x i ^ 2 else 0) - |(B i j : ℝ)| * (x i * x j) := by
      intro j; rw [symR_apply hskew hup]; split_ifs with h
      · subst h; ring
      · ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hexp : x ⬝ᵥ (symR B *ᵥ x) = ∑ i, 2 * x i ^ 2 - ∑ i, ∑ j, |(B i j : ℝ)| * (x i * x j) := by
    simp only [dotProduct, mulVec, hrow, Finset.sum_sub_distrib]
  have hab : ∀ i j, |(B i j : ℝ)| * (x i * x j) ≤
      |(B i j : ℝ)| * x i ^ 2 / 2 + |(B i j : ℝ)| * x j ^ 2 / 2 := fun i j => by
    have h0 := abs_nonneg (B i j : ℝ)
    nlinarith [sq_nonneg (x i - x j)]
  have h1 : ∑ i, ∑ j, |(B i j : ℝ)| * x i ^ 2 ≤ ∑ i, 2 * x i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hdeg i) (sq_nonneg _)
  have h2 : ∑ i, ∑ j, |(B i j : ℝ)| * x j ^ 2 ≤ ∑ i, 2 * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    simp only [hsym _ j]
    exact mul_le_mul_of_nonneg_right (hdeg j) (sq_nonneg _)
  have h3 : ∑ i, ∑ j, |(B i j : ℝ)| * (x i * x j) ≤
      (∑ i, ∑ j, |(B i j : ℝ)| * x i ^ 2) / 2 + (∑ i, ∑ j, |(B i j : ℝ)| * x j ^ 2) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hab i j
  rw [hexp]; linarith

/-- A positive semidefinite symmetric form vanishes at `a` only if `a` is in the kernel. -/
lemma mulVec_eq_zero_of_psd {S : Matrix (Fin n) (Fin n) ℝ} (hS : ∀ i j, S j i = S i j)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (S *ᵥ x)) {a : Fin n → ℝ} (ha : a ⬝ᵥ (S *ᵥ a) = 0) :
    S *ᵥ a = 0 := by
  have hsymm : ∀ u w : Fin n → ℝ, u ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ u) := fun u w => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hS]; ring
  have hexp : ∀ t : ℝ, (a + t • (S *ᵥ a)) ⬝ᵥ (S *ᵥ (a + t • (S *ᵥ a))) =
      2 * t * ((S *ᵥ a) ⬝ᵥ (S *ᵥ a)) + t ^ 2 * ((S *ᵥ a) ⬝ᵥ (S *ᵥ (S *ᵥ a))) := by
    intro t
    have e := hsymm a (S *ᵥ a)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ha, e]
    ring
  set c := (S *ᵥ a) ⬝ᵥ (S *ᵥ a) with hcdef
  set d := (S *ᵥ a) ⬝ᵥ (S *ᵥ (S *ᵥ a)) with hddef
  have hc : 0 ≤ c := by
    simp only [c, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hd : 0 ≤ d := hpsd _
  set s := c / (d + 1) with hs
  have hsc : s * (d + 1) = c := by rw [hs]; field_simp
  have h := hpsd (a + (-s) • (S *ᵥ a))
  rw [hexp] at h
  have hs2 : s ^ 2 * (d + 2) ≤ 0 := by nlinarith
  have hs0 : s = 0 := by
    have : s ^ 2 ≤ 0 := by
      by_contra hc'; push Not at hc'; nlinarith
    nlinarith [sq_nonneg s]
  have hc0 : c = 0 := by rw [← hsc, hs0, zero_mul]
  exact dotProduct_self_eq_zero.1 hc0

/-- **Wild quivers have a vertex of weighted degree at least three.** -/
theorem wild_deg3 {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hwild : IsWild B) :
    ∃ z, 3 ≤ ∑ x, |B z x| := by
  by_contra hcon
  push Not at hcon
  have hdeg : ∀ z, ∑ x, |(B z x : ℝ)| ≤ 2 := fun z => by
    have : ∑ x, |B z x| ≤ 2 := by have := hcon z; omega
    exact_mod_cast this
  obtain ⟨μ, hμ, hμ1⟩ := hwild
  set Cc := (coxeter B).map (Int.castRingHom ℂ)
  have hroot : Cc.charpoly.IsRoot μ := by rw [Matrix.charpoly_map]; exact hμ
  obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_isRoot hroot
  set Φr := toReal (coxeter B)
  set U := toReal (companion B)
  set a : Fin n → ℝ := fun k => (v k).re
  set b : Fin n → ℝ := fun k => (v k).im
  set α := μ.re
  set β := μ.im
  have hre : Φr *ᵥ a = α • a - β • b := by
    ext k
    have := congrArg Complex.re (congrFun hv k)
    simp only [Cc, mulVec, dotProduct, map_apply, Int.coe_castRingHom, Complex.re_sum,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, Pi.smul_apply,
      smul_eq_mul] at this
    simp only [Φr, a, b, α, β, toReal, mulVec, dotProduct, map_apply, Int.coe_castRingHom,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
  have him : Φr *ᵥ b = β • a + α • b := by
    ext k
    have := congrArg Complex.im (congrFun hv k)
    simp only [Cc, mulVec, dotProduct, map_apply, Int.coe_castRingHom, Complex.im_sum,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, Pi.smul_apply,
      smul_eq_mul] at this
    simp only [Φr, a, b, α, β, toReal, mulVec, dotProduct, map_apply, Int.coe_castRingHom,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    ring
  -- `χ(a, a) + χ(b, b) = 0`
  have hpres := chiR_coxeter_coxeter hskew hup
  have hpa := hpres a a
  have hpb := hpres b b
  rw [hre] at hpa; rw [him] at hpb
  simp only [chiR, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, add_dotProduct,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hpa hpb
  set χaa := a ⬝ᵥ (U *ᵥ a)
  set χbb := b ⬝ᵥ (U *ᵥ b)
  have hnorm : α ^ 2 + β ^ 2 = ‖μ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hμ2 : 1 < α ^ 2 + β ^ 2 := by rw [hnorm]; nlinarith [norm_nonneg μ]
  have hsum : (α ^ 2 + β ^ 2 - 1) * (χaa + χbb) = 0 := by linear_combination hpa + hpb
  have hzero : χaa + χbb = 0 := by
    rcases mul_eq_zero.1 hsum with h | h
    · linarith
    · exact h
  -- the symmetrized form
  have hsplit : symR B = U + Uᵀ := by rw [symR, toReal, Matrix.map_add _ (map_add _)]; rfl
  have hQ : ∀ x : Fin n → ℝ, x ⬝ᵥ (symR B *ᵥ x) = 2 * (x ⬝ᵥ (U *ᵥ x)) := fun x => by
    have : x ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ (U *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hsplit, Matrix.add_mulVec, dotProduct_add, this]; ring
  have hpsd := symR_psd hskew hup hdeg
  have hQa : a ⬝ᵥ (symR B *ᵥ a) = 0 := by
    have := hpsd a; have := hpsd b; rw [hQ] at *; linarith
  have hQb : b ⬝ᵥ (symR B *ᵥ b) = 0 := by
    have := hpsd a; have := hpsd b; rw [hQ] at *; linarith
  have hSsym : ∀ i j, symR B j i = symR B i j := fun i j => by
    rw [symR_apply hskew hup, symR_apply hskew hup]
    have : |(B j i : ℝ)| = |(B i j : ℝ)| := by rw [hskew i j]; push_cast; rw [abs_neg]
    rw [this]; by_cases h : i = j
    · subst h; rfl
    · rw [if_neg (Ne.symm h), if_neg h]
  have hka := mulVec_eq_zero_of_psd hSsym hpsd hQa
  have hkb := mulVec_eq_zero_of_psd hSsym hpsd hQb
  -- vectors in the kernel of `U + Uᵀ` are fixed by `Φ`
  have hUΦ : U * Φr = -Uᵀ := by
    rw [← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose]
  have hWU : toReal (companionInv B) * U = 1 := by rw [← toReal_mul, companionInv_mul, toReal_one]
  have hfix : ∀ x, symR B *ᵥ x = 0 → Φr *ᵥ x = x := fun x hx => by
    have h1 : U *ᵥ x + Uᵀ *ᵥ x = 0 := by
      rw [← Matrix.add_mulVec, ← hsplit]; exact hx
    have h2 : U *ᵥ (Φr *ᵥ x) = U *ᵥ x := by
      rw [mulVec_mulVec, hUΦ, neg_mulVec]; linear_combination (exp := 1) -h1
    have := congrArg (toReal (companionInv B) *ᵥ ·) h2
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hWU, Matrix.one_mul, one_mulVec] using this
  have ha1 := hfix a hka
  have hb1 := hfix b hkb
  rw [hre] at ha1; rw [him] at hb1
  have hdet : 0 < (α - 1) ^ 2 + β ^ 2 := by
    by_contra h; push Not at h
    have h1 : α = 1 := by nlinarith [sq_nonneg (α - 1), sq_nonneg β]
    have h2 : β = 0 := by nlinarith [sq_nonneg (α - 1), sq_nonneg β]
    rw [h1, h2] at hμ2; norm_num at hμ2
  apply hv0
  funext k
  have e1 := congrFun ha1 k
  have e2 := congrFun hb1 k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
  have hak : a k = 0 := by
    have : ((α - 1) ^ 2 + β ^ 2) * a k = 0 := by linear_combination (α - 1) * e1 + β * e2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hbk : b k = 0 := by
    have : ((α - 1) ^ 2 + β ^ 2) * b k = 0 := by linear_combination (α - 1) * e2 - β * e1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  apply Complex.ext
  · simpa [a] using hak
  · simpa [b] using hbk

end QuiverMutation
