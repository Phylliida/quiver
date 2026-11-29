import QuiverMutation.LiouvillePoly
import QuiverMutation.LiouvilleEigen

/-!
# The exact sign oracle (prover round 13, R13.1)

The descent compares numbers `G(t)`, `G ∈ ℤ[X]`, at the real algebraic number `t = ρ^{1/q}` (`ρ` an
eigenvalue of an integer matrix `c`). The oracle evaluates `G` at a rational `a` close to `t` and
**returns zero** when `|G(a)|` is below half the Liouville bound. It never declares a run non-generic.

* `sign_decide`: if every nonzero `G(t)` has `|G(t)| ≥ L` and `|G(a) − G(t)| < L/4`, then
  `G(t) = 0 ↔ |G(a)| < L/2`, and otherwise `G(a)` and `G(t)` have the same sign.
* `eval_sub_le`: `|G(a) − G(t)| ≤ D·B·S^{D−1}·|a − t|` for `|a|, |t| ≤ S`, `deg G ≤ D`, `Σ|G_i| ≤ B`.
* `cyc`: the block-cyclic integer matrix of size `q·n` with `t` as an eigenvalue (`cyc_eigen`).
* `liouville_t`: a nonzero `G(t)` has `1 ≤ |G(t)|·(B·S^D)^{qn−1}`, if `S ≥ 1` bounds the absolute row
  sums of `c`.
-/

namespace QuiverMutation

namespace Exact

open Polynomial Matrix

/-- **The threshold rule.** -/
theorem sign_decide {x y L : ℝ} (hL : 0 < L) (hlow : x ≠ 0 → L ≤ |x|) (herr : |y - x| < L / 4) :
    (x = 0 ↔ |y| < L / 2) ∧ (x ≠ 0 → (0 < y ↔ 0 < x)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [h, sub_zero] at herr; linarith
  · by_contra hx
    have := hlow hx
    have := abs_sub_abs_le_abs_sub y x
    have := abs_sub_comm y x
    linarith [abs_sub_abs_le_abs_sub x y]
  · have h1 := hlow h
    rw [abs_lt] at herr
    constructor
    · intro hy
      by_contra hx; push Not at hx
      rw [abs_of_nonpos hx] at h1; linarith
    · intro hx
      rw [abs_of_pos hx] at h1; linarith

/-- The `ℓ¹` norm of the coefficients. -/
noncomputable def norm1 (G : ℤ[X]) : ℝ := ∑ i ∈ Finset.range (G.natDegree + 1), |(G.coeff i : ℝ)|

lemma pow_sub_pow_le {a t S : ℝ} (ha : |a| ≤ S) (ht : |t| ≤ S) (i : ℕ) :
    |a ^ i - t ^ i| ≤ i * S ^ (i - 1) * |a - t| := by
  have hS : 0 ≤ S := (abs_nonneg a).trans ha
  induction i with
  | zero => simp
  | succ i ih =>
    have e : a ^ (i + 1) - t ^ (i + 1) = a * (a ^ i - t ^ i) + t ^ i * (a - t) := by ring
    rw [e]
    calc |a * (a ^ i - t ^ i) + t ^ i * (a - t)|
        ≤ |a| * |a ^ i - t ^ i| + |t| ^ i * |a - t| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_pow]
      _ ≤ S * (i * S ^ (i - 1) * |a - t|) + S ^ i * |a - t| := by
          gcongr
      _ = ((i + 1 : ℕ) : ℝ) * S ^ (i + 1 - 1) * |a - t| := by
          rw [Nat.add_sub_cancel]
          push_cast
          rcases Nat.eq_zero_or_pos i with h | h
          · subst h; simp
          · have : S * S ^ (i - 1) = S ^ i := by rw [← pow_succ']; congr 1; omega
            calc S * (i * S ^ (i - 1) * |a - t|) + S ^ i * |a - t|
                = i * (S * S ^ (i - 1)) * |a - t| + S ^ i * |a - t| := by ring
              _ = _ := by rw [this]; ring

/-- **The evaluation error.** -/
theorem eval_sub_le (G : ℤ[X]) {a t S : ℝ} (hS : 1 ≤ S) (ha : |a| ≤ S) (ht : |t| ≤ S) :
    |aeval a G - aeval t G| ≤ G.natDegree * norm1 G * S ^ G.natDegree * |a - t| := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  unfold norm1
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  simp only [Finset.mem_range] at hi
  rw [← smul_sub, zsmul_eq_mul, abs_mul]
  have h1 := pow_sub_pow_le ha ht i
  have hS0 : 0 ≤ S := by linarith
  have h2 : (i : ℝ) * S ^ (i - 1) ≤ G.natDegree * S ^ G.natDegree := by
    have hi' : (i : ℝ) ≤ G.natDegree := by exact_mod_cast (show i ≤ G.natDegree by omega)
    have hp : S ^ (i - 1) ≤ S ^ G.natDegree := pow_le_pow_right₀ hS (by omega)
    exact mul_le_mul hi' hp (by positivity) (by positivity)
  calc |(G.coeff i : ℝ)| * |a ^ i - t ^ i| ≤ |(G.coeff i : ℝ)| * (i * S ^ (i - 1) * |a - t|) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |(G.coeff i : ℝ)| * (G.natDegree * S ^ G.natDegree * |a - t|) := by
        gcongr
    _ = _ := by ring

/-! ### `t = ρ^{1/q}` as an eigenvalue of an integer matrix -/

variable {n : ℕ}

/-- The block-cyclic matrix on `Fin q × Fin n`: `(Mx)_i = x_{i+1}` for `i + 1 < q`, `(Mx)_{q-1} = c x_0`. -/
def cyc (q : ℕ) (c : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin q × Fin n) (Fin q × Fin n) ℤ :=
  fun x y => if (x.1 : ℕ) + 1 < q then (if (y.1 : ℕ) = x.1 + 1 ∧ y.2 = x.2 then 1 else 0)
    else (if (y.1 : ℕ) = 0 then c x.2 y.2 else 0)

lemma cyc_eigen (q : ℕ) (c : Matrix (Fin n) (Fin n) ℤ) {ρ t : ℝ} (htq : t ^ q = ρ)
    {v : Fin n → ℝ} (hv : (c.map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v) :
    ((cyc q c).map (algebraMap ℤ ℝ)) *ᵥ (fun x => t ^ (x.1 : ℕ) * v x.2) =
      t • (fun x => t ^ (x.1 : ℕ) * v x.2) := by
  funext ⟨i, k⟩
  simp only [mulVec, dotProduct, Matrix.map_apply, cyc, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  by_cases hi : (i : ℕ) + 1 < q
  · simp only [hi, if_true]
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
    · rw [Finset.sum_eq_single k]
      · simp; ring
      · intro l _ hl; simp [hl]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ => ?_
      have : (j : ℕ) ≠ i + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · simp only [hi, if_false]
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) i.2
    rw [Finset.sum_eq_single ⟨0, hq⟩]
    · have hk := congrFun hv k
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
      simp only [Fin.val_mk, if_true, pow_zero, one_mul]
      have hiq : (i : ℕ) = q - 1 := by have := i.2; omega
      rw [hk, hiq, ← htq]
      have : t ^ q = t * t ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ => ?_
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [this]
    · simp

lemma cyc_rowsum (q : ℕ) (c : Matrix (Fin n) (Fin n) ℤ) {S : ℝ} (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (x : Fin q × Fin n) :
    ∑ y, (|cyc q c x y| : ℝ) ≤ S := by
  rw [Fintype.sum_prod_type]
  by_cases hi : (x.1 : ℕ) + 1 < q
  · simp only [cyc, hi, if_true]
    rw [Finset.sum_eq_single ⟨(x.1 : ℕ) + 1, hi⟩]
    · rw [Finset.sum_eq_single x.2]
      · simpa using hS
      · intro l _ hl; simp [hl]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ => ?_
      have : (j : ℕ) ≠ x.1 + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · simp only [cyc, hi, if_false]
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) x.1.2
    rw [Finset.sum_eq_single ⟨0, hq⟩]
    · simpa using hc x.2
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ => ?_
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [this]
    · simp

lemma norm1_ge_one {G : ℤ[X]} (hG : G ≠ 0) : 1 ≤ norm1 G := by
  unfold norm1
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG
  have h1 : (1 : ℝ) ≤ |(G.coeff G.natDegree : ℝ)| := by
    have : (1 : ℤ) ≤ |G.coeff G.natDegree| := Int.one_le_abs hlc
    exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun i => |(G.coeff i : ℝ)|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_self _)))

lemma norm_aeval_le (G : ℤ[X]) {l : ℂ} {S : ℝ} (hS : 1 ≤ S) (hl : ‖l‖ ≤ S) :
    ‖eval l (G.map (algebraMap ℤ ℂ))‖ ≤ norm1 G * S ^ G.natDegree := by
  rw [eval_map, eval₂_eq_sum_range]
  unfold norm1
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  simp only [Finset.mem_range] at hi
  rw [norm_mul, norm_pow]
  have h1 : ‖(algebraMap ℤ ℂ) (G.coeff i)‖ = |(G.coeff i : ℝ)| := by
    simp [Complex.norm_intCast]
  rw [h1]
  gcongr
  calc ‖l‖ ^ i ≤ S ^ i := pow_le_pow_left₀ (norm_nonneg _) hl i
    _ ≤ S ^ G.natDegree := pow_le_pow_right₀ hS (by omega)

/-- **Liouville at `t = ρ^{1/q}`.** If `c v = ρ v` (`v ≠ 0` real), `t^q = ρ`, and `S ≥ 1` bounds the
absolute row sums of `c`, then every nonzero `G(t)` satisfies `1 ≤ |G(t)|·(‖G‖₁·S^{deg G})^{qn−1}`. -/
theorem liouville_t (q : ℕ) (hq : 0 < q) (c : Matrix (Fin n) (Fin n) ℤ) {ρ t : ℝ} (htq : t ^ q = ρ)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) (hv : (c.map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v)
    {S : ℝ} (hS : 1 ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (G : ℤ[X]) (hG : aeval t G ≠ 0) :
    1 ≤ |aeval t G| * (norm1 G * S ^ G.natDegree) ^ (q * n - 1) := by
  set e := (finProdFinEquiv : Fin q × Fin n ≃ Fin (q * n))
  set M := reindex e e (cyc q c)
  have hGne : G ≠ 0 := by rintro rfl; simp at hG
  set w : Fin q × Fin n → ℝ := fun x => t ^ (x.1 : ℕ) * v x.2
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0; funext k
    have := congrFun h (⟨0, hq⟩, k)
    simpa [w] using this
  have hw := cyc_eigen q c htq hv
  -- `t` is a root of the characteristic polynomial
  have hrootR : aeval t (cyc q c).charpoly = 0 := by
    have h1 : aeval t (cyc q c).charpoly = eval t (((cyc q c).map (algebraMap ℤ ℝ)).charpoly) := by
      rw [Matrix.charpoly_map, eval_map_algebraMap]
    rw [h1, Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨w, hw0, ?_⟩
    rw [sub_mulVec, hw]
    ext i; simp [Matrix.scalar_apply, mulVec_diagonal, w]
  have hroot : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot (t : ℂ) := by
    rw [Matrix.charpoly_reindex, IsRoot, eval_map_algebraMap]
    have : aeval (t : ℂ) (cyc q c).charpoly = ((aeval t (cyc q c).charpoly : ℝ) : ℂ) :=
      aeval_algebraMap_apply ℂ t _
    rw [this, hrootR]; simp
  have hGt : eval (t : ℂ) (G.map (algebraMap ℤ ℂ)) = ((aeval t G : ℝ) : ℂ) := by
    rw [eval_map_algebraMap]; exact aeval_algebraMap_apply ℂ t G
  have hX1 : 1 ≤ norm1 G * S ^ G.natDegree :=
    one_le_mul_of_one_le_of_one_le (norm1_ge_one hGne) (one_le_pow₀ hS)
  have key := liouville_poly M G hroot (by rw [hGt]; exact_mod_cast hG) hX1 (fun l hl => by
    rw [Matrix.charpoly_reindex] at hl
    have hlr : l ∈ ((cyc q c).charpoly.map (algebraMap ℤ ℂ)).roots :=
      (mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 hl
    exact norm_aeval_le G hS (eigenvalue_norm_le (cyc q c) (cyc_rowsum q c hS hc) hlr))
  rwa [hGt, Complex.norm_real, Real.norm_eq_abs] at key

/-- **The sign oracle is exact.** Let `L = (‖G‖₁·S^{deg G})^{1−qn}`. If the rational (or real) `a` satisfies
`|a|, |t| ≤ S` and `deg G·‖G‖₁·S^{deg G}·|a − t| < L/4`, then `G(t) = 0` iff `|G(a)| < L/2`, and otherwise
`G(a)` has the sign of `G(t)`. (The zero polynomial is recognized from its coefficients.) -/
theorem sign_oracle (q : ℕ) (hq : 0 < q) (c : Matrix (Fin n) (Fin n) ℤ) {ρ t : ℝ} (htq : t ^ q = ρ)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) (hv : (c.map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v)
    {S : ℝ} (hS : 1 ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (G : ℤ[X]) (hG : G ≠ 0) {a : ℝ}
    (ha : |a| ≤ S) (ht : |t| ≤ S)
    (hprec : G.natDegree * norm1 G * S ^ G.natDegree * |a - t| <
      (1 / (norm1 G * S ^ G.natDegree) ^ (q * n - 1)) / 4) :
    (aeval t G = 0 ↔ |aeval a G| < (1 / (norm1 G * S ^ G.natDegree) ^ (q * n - 1)) / 2) ∧
      (aeval t G ≠ 0 → (0 < aeval a G ↔ 0 < aeval t G)) := by
  have hX1 : 1 ≤ norm1 G * S ^ G.natDegree :=
    one_le_mul_of_one_le_of_one_le (norm1_ge_one hG) (one_le_pow₀ hS)
  have hXm : 0 < (norm1 G * S ^ G.natDegree) ^ (q * n - 1) := by positivity
  refine sign_decide (by positivity) (fun h0 => ?_) ((eval_sub_le G hS ha ht).trans_lt hprec)
  have := liouville_t q hq c htq hv0 hv hS hc G h0
  rw [one_div, inv_le_iff_one_le_mul₀ hXm]
  linarith [this, mul_comm (|aeval t G|) ((norm1 G * S ^ G.natDegree) ^ (q * n - 1))]

end Exact

end QuiverMutation
