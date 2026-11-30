import QuiverMutation.UserImpl.RulesTri
import QuiverMutation.AccelRoots

/-!
# Rule Pair (the pair discriminant) and its soundness

`PAIR-RULE.md`. Two vectors `x, y` of a state with
`D(x,y) = ψ(x)² + ψ(y)² − A(x,y) ψ(x) ψ(y) ≤ 0` fire the rule (`A = U + Uᵀ`).

Soundness (`pair_pos_of_obtuse`): if the run reaches an obtuse state with positive heights, then `D(x,y) > 0` for
any two distinct real roots `x, y` with positive heights. The proof replaces Dyer's canonical simple system of
`⟨s_x, s_y⟩` by the chain argument of `AccelRoots.lean`:
* in the coordinates of the obtuse state `Γ` the real roots are those of the generalized Cartan matrix `G + Gᵀ`
  (as in `psiFinite_of_obtuse`), and `ψ` becomes a functional `φ` positive on the simple roots, so its positive
  system is the standard one (`PosSys B₀ φ = WPos B₀ 1`, Kac);
* for `α = A(x,y) ≥ 2`, the two chains `f₀ = y, f₁ = x, f_{k+2} = α f_{k+1} − f_k` and the reverse chain consist of
  real roots whose heights satisfy the same recurrence, with invariant `p_k² + p_{k+1}² − α p_k p_{k+1} = D`; if
  `D ≤ 0` the heights stay positive (`rec_pos`), so both chains stay in the positive system, which
  `Accel.chain_not_allpos` forbids;
* for `α ≤ 1`, `D ≥ ψ(x)² + ψ(y)² − ψ(x)ψ(y) > 0`.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **Rule Pair** at the family `C`. -/
def PairFires (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ i j, i ≠ j ∧
    ev ψ (C i) ^ 2 + ev ψ (C j) ^ 2 - bil (U + Uᵀ) (C i) (C j) * ev ψ (C i) * ev ψ (C j) ≤ 0

/-- A two-term recurrence with a nonpositive invariant and positive start stays positive. -/
lemma rec_pos {α : ℝ} {p : ℕ → ℝ} (hrec : ∀ k, p (k + 2) = α * p (k + 1) - p k) (h0 : 0 < p 0)
    (h1 : 0 < p 1) (hD : p 0 ^ 2 + p 1 ^ 2 - α * p 0 * p 1 ≤ 0) : ∀ k, 0 < p k := by
  have hinv : ∀ k, p k ^ 2 + p (k + 1) ^ 2 - α * p k * p (k + 1) = p 0 ^ 2 + p 1 ^ 2 - α * p 0 * p 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, hrec k]; ring
  have key : ∀ k, 0 < p k ∧ 0 < p (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      by_contra hneg
      push Not at hneg
      have h2 := hinv k
      rw [hrec k] at hneg
      have : p k ^ 2 + p (k + 1) ^ 2 - α * p k * p (k + 1) ≥ p (k + 1) ^ 2 := by nlinarith [ih.1]
      nlinarith [ih.2]
  exact fun k => (key k).1

/-- **Soundness of Pair**: at an obtuse reachable state with positive heights, every two distinct real roots with
positive heights have `D > 0`. -/
theorem pair_pos_of_obtuse {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n}
    (hγ : Reachable (U + Uᵀ) γ) (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri (gram U (γ ∘ π))) (hG2 : ∀ a b, a < b → gram U (γ ∘ π) a b ≤ 0)
    {ψ : Fin n → ℝ} (hpos : ∀ a, 0 < ev ψ (γ a)) {x y : Vec n} (hx : IsRealRoot (U + Uᵀ) x)
    (hy : IsRealRoot (U + Uᵀ) y) (hne : x ≠ y) (hpx : 0 < ev ψ x) (hpy : 0 < ev ψ y) :
    0 < ev ψ x ^ 2 + ev ψ y ^ 2 - bil (U + Uᵀ) x y * ev ψ x * ev ψ y := by
  classical
  set S := U + Uᵀ with hSdef
  have hS : IsCartanLike S := isCartanLike_symm_of_unitri hU
  by_cases hα : bil S x y ≤ 1
  · have h1 : (bil S x y : ℝ) ≤ 1 := by exact_mod_cast hα
    nlinarith [mul_pos hpx hpy, sq_nonneg (ev ψ x - ev ψ y)]
  push Not at hα
  -- the coordinates of the obtuse state (as in `psiFinite_of_obtuse`)
  set P := colMat (γ ∘ π) with hPdef
  set G := Pᵀ * U * P with hGdef
  have hGg : G = gram U (γ ∘ π) := colMat_gram U (γ ∘ π)
  rw [← hGg] at hG1 hG2
  set B0 := quiverOfGram G
  have hB0skew : IsSkew B0 := quiverOfGram_isSkew G
  have hB0up : UpperLabelled B0 := quiverOfGram_upper hG2
  have hcompB0 : companion B0 = G := companion_quiverOfGram hG1
  have hS0 : cartan B0 = G + Gᵀ := by rw [cartan_eq_companion_add hB0skew hB0up, hcompB0]
  have hiso : Pᵀ * S * P = cartan B0 := by
    rw [hS0]; simp only [S, Matrix.mul_add, Matrix.add_mul, G, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    have h2 : U.det = 1 := det_eq_one_of_unitri hU
    simp only [G, det_mul, det_transpose, h2, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pinv := P⁻¹
  have hPP : P * Pinv = 1 := mul_nonsing_inv P hdetP
  have hPinvP : Pinv * P = 1 := nonsing_inv_mul P hdetP
  have hPe : ∀ a, P *ᵥ simple a = γ (π a) := fun a => colMat_mulVec_simple _ a
  have hinv := hγ.moveInv hS
  have htransW : ∀ N, IsWgen S γ N → IsW (cartan B0) (Pinv * N * P) := by
    intro N hN
    refine hN.induction_mem (P := fun N => IsW (cartan B0) (Pinv * N * P)) ?_ ?_ ?_
    · show IsW (cartan B0) (Pinv * 1 * P); rw [Matrix.mul_one, hPinvP]; exact .one
    · intro X Y hX hY
      simp only at hX hY ⊢
      have : Pinv * (X * Y) * P = (Pinv * X * P) * (Pinv * Y * P) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P Pinv, hPP, Matrix.one_mul]
      rw [this]; exact hX.comp hY
    · intro l
      show IsW (cartan B0) (Pinv * reflMat S (γ l) * P)
      have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
      rw [hl, reflMat_transport hiso hPP]
      exact isW_simple _
  have hroot_transport : ∀ v, IsRealRoot S v → IsRealRoot (cartan B0) (Pinv *ᵥ v) := by
    intro v hv
    obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
    obtain ⟨M', l, ε, hM', hε, hk⟩ := hinv.simple_eq i
    have hN : IsWgen S γ (M * M') := (hγ.isWgen_iff hS).2 (hM.comp (hinv.gen_isW M' hM'))
    have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
    have : Pinv *ᵥ (M *ᵥ simple i) =
        ε • ((Pinv * (M * M') * P) *ᵥ simple (π.symm l)) := by
      rw [hk, hl, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [this]
    exact smul_pm_isRealRoot (isCartanLike_cartan hB0skew) hε ((htransW _ hN).isRealRoot (.simple _))
  -- the functional in the coordinates of `Γ`
  set φ : Fin n → ℝ := fun a => ev ψ (γ (π a)) with hφdef
  have hφpos : ∀ a, 0 < φ a := fun a => hpos (π a)
  have hevφ : ∀ w : Vec n, ev φ w = ev ψ (P *ᵥ w) := fun w => by
    rw [colMat_mulVec_eq_sum, ev_sum_smul]
    simp only [ev, φ, Function.comp_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hback : ∀ v : Vec n, P *ᵥ (Pinv *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hPP, one_mulVec]
  have hbil : ∀ v w : Vec n, bil (cartan B0) (Pinv *ᵥ v) (Pinv *ᵥ w) = bil S v w := fun v w => by
    rw [← hiso, ← bil_mulVec_mulVec, hback, hback]
  -- the positive system is the standard one
  have hPos : PosSys B0 φ = WPos B0 1 := by
    ext v
    constructor
    · rintro ⟨hv, hφv⟩
      refine ⟨v, ⟨hv, ?_⟩, by rw [one_mulVec]⟩
      rcases realRoot_nonneg_or_nonpos B0 hB0skew hv with h | h
      · exact h
      · exfalso
        have : ev φ v ≤ 0 := by
          simp only [ev]
          exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hφpos i).le
            (by exact_mod_cast h i)
        linarith
    · rintro ⟨u, ⟨hu, hun⟩, rfl⟩
      rw [one_mulVec]
      exact ⟨hu, ev_pos_of_nonneg hφpos hun (realRoot_ne_zero hB0skew hu)⟩
  -- the transported pair
  set x' := Pinv *ᵥ x
  set y' := Pinv *ᵥ y
  have hx' : x' ∈ PosSys B0 φ := ⟨hroot_transport x hx, by rw [hevφ, hback]; exact hpx⟩
  have hy' : y' ∈ PosSys B0 φ := ⟨hroot_transport y hy, by rw [hevφ, hback]; exact hpy⟩
  have hne' : x' ≠ y' := fun h => hne (by rw [← hback x, ← hback y]; exact congrArg (P *ᵥ ·) h)
  have hS0' : IsCartanLike (cartan B0) := isCartanLike_cartan hB0skew
  have hαxy : bil (cartan B0) y' x' = bil S x y := by rw [hbil, bil_comm hS]
  have hα2 : 2 ≤ bil (cartan B0) y' x' := by rw [hαxy]; omega
  -- if `D ≤ 0`, both chains stay positive
  by_contra hD
  push Not at hD
  set α := bil (cartan B0) y' x' with hαdef
  have hαR : (α : ℝ) = bil S x y := by rw [hαxy]
  have hf : ∀ k, Accel.chain α y' x' k ∈ PosSys B0 φ := by
    have hroots := Accel.chain_props hB0skew hx'.1 hy'.1
    have hrec : ∀ k, ev φ (Accel.chain α y' x' (k + 2)) =
        (α : ℝ) * ev φ (Accel.chain α y' x' (k + 1)) - ev φ (Accel.chain α y' x' k) :=
      Accel.chain_ev φ α y' x'
    have hpos' := rec_pos (α := (α : ℝ)) (p := fun k => ev φ (Accel.chain α y' x' k)) hrec
      (by show 0 < ev φ y'; exact hy'.2) (by show 0 < ev φ x'; exact hx'.2)
      (by
        show ev φ y' ^ 2 + ev φ x' ^ 2 - (α : ℝ) * ev φ y' * ev φ x' ≤ 0
        rw [hevφ, hevφ, hback, hback, hαR]; nlinarith)
    exact fun k => ⟨(hroots k).1, hpos' k⟩
  have hg : ∀ k, Accel.chain α x' y' k ∈ PosSys B0 φ := by
    have hroots := Accel.chain_props hB0skew hy'.1 hx'.1
    have hαc : bil (cartan B0) x' y' = α := bil_comm hS0' x' y'
    rw [hαc] at hroots
    have hrec : ∀ k, ev φ (Accel.chain α x' y' (k + 2)) =
        (α : ℝ) * ev φ (Accel.chain α x' y' (k + 1)) - ev φ (Accel.chain α x' y' k) :=
      Accel.chain_ev φ α x' y'
    have hpos' := rec_pos (α := (α : ℝ)) (p := fun k => ev φ (Accel.chain α x' y' k)) hrec
      (by show 0 < ev φ x'; exact hx'.2) (by show 0 < ev φ y'; exact hy'.2)
      (by
        show ev φ x' ^ 2 + ev φ y' ^ 2 - (α : ℝ) * ev φ x' * ev φ y' ≤ 0
        rw [hevφ, hevφ, hback, hback, hαR]; nlinarith)
    exact fun k => ⟨(hroots k).1, hpos' k⟩
  exact Accel.chain_not_allpos hB0skew (IsW.one) hPos hx' hy' hne' hα2 hf hg

/-- Two vectors at distinct positions of a basis are distinct. -/
lemma ne_of_basis {C : Fin n → Vec n} (hdet : IsUnit (colMat C).det) {i j : Fin n} (hij : i ≠ j) :
    C i ≠ C j := by
  intro h
  have hPc : colMat C *ᵥ (simple i - simple j) = 0 := by
    rw [mulVec_sub, colMat_mulVec_simple, colMat_mulVec_simple, h, sub_self]
  have hc0 : simple i - simple j = (0 : Vec n) := by
    have := congrArg ((colMat C)⁻¹ *ᵥ ·) hPc
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at this
    exact this
  have := congrFun hc0 i
  simp [simple, hij] at this

/-- **Pair at a state of the adjacent descent**: Pair cannot fire at a visited family of a run that reaches an
obtuse visited family with positive heights. -/
theorem pairFires_contra {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C CT : Fin n → Vec n}
    (hv : Visited U ψ C) (h : PairFires U ψ C) (hvT : Visited U ψ CT) (hgT : IsUnitri (gram U CT))
    (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0) (hposT : ∀ a, 0 < ev ψ (CT a)) : False := by
  obtain ⟨i, j, hij, hD⟩ := h
  have hn : 2 ≤ n := by
    by_contra hn
    push Not at hn
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  obtain ⟨hreach, hgram⟩ := hv.reach hU
  have hPF := psiFinite_of_astep_obtuse hU hn (hvT.reach hU).1 hgT hobT hposT
  have hri := isRealRoot_of_astep hU hn hreach i
  have hrj := isRealRoot_of_astep hU hn hreach j
  have hh := hv.heightInv
  have hpi : 0 < ev ψ (C i) := lt_of_le_of_ne (hh i).1 (hPF.1 _ hri).symm
  have hpj : 0 < ev ψ (C j) := lt_of_le_of_ne (hh j).1 (hPF.1 _ hrj).symm
  have hdet : IsUnit (colMat C).det :=
    isUnit_det_of_gram hU (π := 1) (by rw [comp_one_perm, colMat_gram]; exact hgram)
  obtain ⟨Q, hQ⟩ := reachable_of_astep hU hn (hvT.reach hU).1
  have hCQ : (CT ∘ ⇑Q) ∘ ⇑Q.symm = CT := by funext a; simp
  have := pair_pos_of_obtuse hU hQ Q.symm (by rw [hCQ]; exact hgT)
    (by rw [hCQ]; intro a b hab; rw [gram_apply]; exact hobT a b hab) (fun a => hposT (Q a))
    hri hrj (ne_of_basis hdet hij) hpi hpj
  linarith

end QuiverMutation.UserImpl
