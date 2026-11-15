import QuiverMutation.SeedOrder
import QuiverMutation.FuKeller

/-!
# The dual basis of the `c`-vectors consists of real roots

Let `v_0, …, v_{n-1}` be vectors whose Gram matrix `(χ(v_a, v_b))` for a bilinear form `χ = bil U`
is upper unitriangular, and let `s_v(y) = y - (v, y) v` be the reflection for the symmetrized form
`(x, y) = χ(x, y) + χ(y, x)`. Then the vectors `r_a = s_{v_{n-1}} ⋯ s_{v_{a+1}} (v_a)` form the right
`χ`-dual basis: `χ(r_a, v_b) = δ_ab` (`bil_reflSeq`). (These are the classes of the dual exceptional
sequence.) For the `c`-vectors of a seed in a seed order (`seedOrder`, whose Gram matrix is the
unitriangular `companionAt`), the reflections are reflections in real roots, so the right
`χ₀`-dual basis `d_k` of the `c`-vectors (`dvec`) consists of real roots (`dvec_isRealRoot`).
By Lemma D these are minus the classes of the summands of cluster-tilting objects.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `s_{v_{m-1}} ⋯ s_{v_{a+1}} (v_a)` (the reflections at the indices `b` with `a < b < m`). -/
def reflSeq (S : Mat n) (V : Fin n → Vec n) (a : Fin n) : ℕ → Vec n
  | 0 => V a
  | m + 1 => if h : m < n ∧ (a : ℕ) < m then reflMat S (V ⟨m, h.1⟩) *ᵥ reflSeq S V a m
      else reflSeq S V a m

section Dual

variable (U : Mat n) (V : Fin n → Vec n)
  (hdiag : ∀ a, bil U (V a) (V a) = 1) (hlow : ∀ a b, b < a → bil U (V a) (V b) = 0)

include hdiag hlow in
lemma reflSeq_inv (a : Fin n) (m : ℕ) :
    (∃ c : Fin n → ℤ, (∀ b, ¬ (a < b ∧ (b : ℕ) < m) → c b = 0) ∧
      reflSeq (U + Uᵀ) V a m = V a + ∑ b, c b • V b) ∧
    ∀ b : Fin n, a < b → (b : ℕ) < m → bil U (reflSeq (U + Uᵀ) V a m) (V b) = 0 := by
  induction m with
  | zero =>
    refine ⟨⟨0, fun _ _ => rfl, by simp [reflSeq]⟩, fun b _ hb => absurd hb (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨⟨c, hc0, hc⟩, h2⟩ := ih
    by_cases h : m < n ∧ (a : ℕ) < m
    · set mm : Fin n := ⟨m, h.1⟩
      have hstep : reflSeq (U + Uᵀ) V a (m + 1) =
          reflSeq (U + Uᵀ) V a m - bil (U + Uᵀ) (V mm) (reflSeq (U + Uᵀ) V a m) • V mm := by
        simp only [reflSeq, dif_pos h, reflMat_mulVec]; rfl
      set w := reflSeq (U + Uᵀ) V a m
      set t := bil (U + Uᵀ) (V mm) w
      -- `χ(v_m, w) = 0`: `w` lies in the span of `v_b`, `b < m`
      have hmw : bil U (V mm) w = 0 := by
        rw [hc]
        simp only [bil, mulVec_add, dotProduct_add, mulVec_sum, mulVec_smul, dotProduct_sum,
          dotProduct_smul, smul_eq_mul]
        have h1 : V mm ⬝ᵥ (U *ᵥ V a) = 0 := hlow mm a (Fin.lt_def.2 h.2)
        rw [h1, zero_add]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : a < b ∧ (b : ℕ) < m
        · have : V mm ⬝ᵥ (U *ᵥ V b) = 0 := hlow mm b (Fin.lt_def.2 hb.2)
          rw [this, mul_zero]
        · rw [hc0 b hb, zero_mul]
      refine ⟨⟨c + Pi.single mm (-t), fun b hb => ?_, ?_⟩, fun b hab hb => ?_⟩
      · have hb' : ¬ (a < b ∧ (b : ℕ) < m) := fun h' => hb ⟨h'.1, by omega⟩
        have hbm : b ≠ mm := by
          intro e; apply hb; rw [e]; exact ⟨Fin.lt_def.2 h.2, by simp [mm]⟩
        simp [hc0 b hb', Pi.single_apply, hbm]
      · have hsing : ∑ b, (Pi.single mm (-t) : Fin n → ℤ) b • V b = (-t) • V mm := by
          rw [Finset.sum_eq_single mm (fun b _ hb => by simp [hb]) (by simp)]
          simp
        rw [hstep, hc]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsing, neg_smul]
        abel
      · rw [hstep]
        by_cases hbm : (b : ℕ) < m
        · have := h2 b hab hbm
          have h3 := hlow mm b (Fin.lt_def.2 hbm)
          simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul] at this h3 ⊢
          rw [this, h3, mul_zero, sub_zero]
        · have hbm' : b = mm := Fin.ext (by simp [mm]; omega)
          subst hbm'
          have ht : t = bil U (V mm) w + bil U w (V mm) := by
            simp only [t, bil]
            rw [add_mulVec, dotProduct_add, dotProduct_mulVec (V mm) Uᵀ w, vecMul_transpose,
              dotProduct_comm (U *ᵥ V mm) w]
          have hd := hdiag mm
          simp only [bil] at hmw hd ht ⊢
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hd, mul_one, ht, hmw]
          ring
    · have hstep : reflSeq (U + Uᵀ) V a (m + 1) = reflSeq (U + Uᵀ) V a m := by
        simp only [reflSeq, dif_neg h]
      rw [hstep]
      refine ⟨⟨c, fun b hb => hc0 b fun h' => hb ⟨h'.1, by omega⟩, hc⟩, fun b hab hb => ?_⟩
      by_cases hbm : (b : ℕ) < m
      · exact h2 b hab hbm
      · exfalso
        have : (b : ℕ) = m := by omega
        apply h
        refine ⟨by rw [← this]; exact b.isLt, by rw [← this]; exact Fin.lt_def.1 hab⟩

include hdiag hlow in
/-- **The dual basis**: `χ(r_a, v_b) = δ_ab`. -/
theorem bil_reflSeq (a b : Fin n) :
    bil U (reflSeq (U + Uᵀ) V a n) (V b) = if a = b then 1 else 0 := by
  obtain ⟨⟨c, hc0, hc⟩, h2⟩ := reflSeq_inv U V hdiag hlow a n
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg (ne_of_lt hab), h2 b hab b.isLt]
  · rw [if_pos rfl, hc]
    simp only [bil, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have := hdiag a; simp only [bil] at this; rw [this]
    rw [Finset.sum_eq_zero]; · ring
    intro b _
    by_cases hb : a < b
    · have := hlow b a hb; simp only [bil] at this; rw [this, mul_zero]
    · rw [hc0 b (fun h => hb h.1), zero_mul]
  · rw [if_neg (ne_of_gt hab), hc]
    simp only [bil, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have := hlow a b hab; simp only [bil] at this; rw [this, zero_add]
    refine Finset.sum_eq_zero fun c' _ => ?_
    by_cases hc' : a < c'
    · have := hlow c' b (lt_trans hab hc'); simp only [bil] at this; rw [this, mul_zero]
    · rw [hc0 c' (fun h => hc' h.1), zero_mul]

end Dual

/-- Iterated reflections in real roots are real roots. -/
lemma reflSeq_isRealRoot {S : Mat n} (hS : IsCartanLike S) {V : Fin n → Vec n}
    (hV : ∀ a, IsRealRoot S (V a)) (a : Fin n) (m : ℕ) : IsRealRoot S (reflSeq S V a m) := by
  induction m with
  | zero => exact hV a
  | succ m ih =>
    simp only [reflSeq]
    split_ifs with h
    · exact ((hV _).reflMat_isW hS).isRealRoot ih
    · exact ih

/-- **The right `χ₀`-dual basis of the `c`-vectors consists of real roots.** -/
theorem dvec_isRealRoot {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (k : Fin n) : IsRealRoot (cartan B0) (dvec B0 ks k) := by
  obtain ⟨σ, hgram, -, -, -, hroot⟩ := seedOrder hskew hup ks
  set t := seedOf B0 ks
  set U := companion B0
  set V : Fin n → Vec n := fun a => t.cvec (σ a)
  have hunit := companion_isUnitri (relabel σ t.B)
  have hdiag : ∀ a, bil U (V a) (V a) = 1 := fun a => by
    rw [hgram a a]; exact hunit.diag a
  have hlow : ∀ a b, b < a → bil U (V a) (V b) = 0 := fun a b hba => by
    rw [hgram a b]; exact hunit.lower a b hba
  have hS : cartan B0 = U + Uᵀ := cartan_eq_companion_add hskew hup
  set r := fun a => reflSeq (U + Uᵀ) V a n
  have hr : ∀ a, IsRealRoot (cartan B0) (r a) := fun a => by
    simp only [r]; rw [← hS]
    exact reflSeq_isRealRoot (isCartanLike_cartan hskew) hroot a n
  -- `d_k = r_{σ⁻¹ k}` by uniqueness of the dual basis
  suffices h : dvec B0 ks k = r (σ.symm k) by rw [h]; exact hr _
  set x := dvec B0 ks k - r (σ.symm k)
  have hx : ∀ j, bil U x (t.cvec j) = 0 := by
    intro j
    have h1 : bil U (dvec B0 ks k) (t.cvec j) = if k = j then 1 else 0 := by
      have := congrFun (congrFun (dualBasis_spec hskew hup ks) k) j
      simp only [mul_apply, transpose_apply, one_apply] at this
      rw [← this]
      simp only [bil, dvec, Seed.cvec, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have h2 : bil U (r (σ.symm k)) (t.cvec j) = if k = j then 1 else 0 := by
      have := bil_reflSeq U V hdiag hlow (σ.symm k) (σ.symm j)
      simp only [V, Equiv.apply_symm_apply] at this
      rw [this]
      simp only [EmbeddingLike.apply_eq_iff_eq]
    simp only [x, bil, sub_dotProduct] at h1 h2 ⊢
    rw [h1, h2, sub_self]
  -- `x ᵀ U C = 0` and `C` is invertible
  set y := Uᵀ *ᵥ x
  have hy : y ᵥ* t.C = 0 := by
    ext j
    have := hx j
    simp only [bil, Seed.cvec] at this
    rw [dotProduct_mulVec, ← mulVec_transpose] at this
    simpa [vecMul, dotProduct, y] using this
  have hCG : t.C * (gmat B0 ks)ᵀ = 1 := cmat_mul_gmat_transpose hskew hup ks
  have hy0 : y = 0 := by
    have := congrArg (fun v => v ᵥ* (gmat B0 ks)ᵀ) hy
    simp only [vecMul_vecMul, hCG, vecMul_one, zero_vecMul] at this
    exact this
  have hx0 : x = 0 := companion_transpose_mulVec_injective B0 (by rw [mulVec_zero]; exact hy0)
  simp only [x, sub_eq_zero] at hx0
  exact hx0

end QuiverMutation
