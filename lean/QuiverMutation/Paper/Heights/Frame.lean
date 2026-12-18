import QuiverMutation.Paper.Heights.Trial
import QuiverMutation.AdjDescent.Slice
import QuiverMutation.SkewUG.AccDescS
import QuiverMutation.DyadicDecide.RootPerm

/-!
# Paper §6.3, tools for Theorem 6.3

* `endpoint_ge`: a linear function `c - td` positive on `(t₀ - δ, t₀ + δ)` has `c - t₀d ≥ δ|d|`.
* `p_lower`: the numerical step `𝓗^{2-2n} ≤ |X_iY_i| ≤ p_i²(δ̂ + t_j)/δ̂² ⇒ p_i ≥ 𝓗^{-2n}`, in multiplicative form.
* `frame_of_secFrame`: a section frame `w` (a simple basis `w e_b`), put in the topological order `τ` of its
  quiver, gives a frame `(E', L') = (Pᵀ E P, P⁻¹ L)` of `U` (Paper Definition 2.5), `P = (w e_{τ a})_a`.
* `ev_mulVec_eq_sum`: `φ(Mv) = Σ_m v_m φ(M e_m)`; `col_eq_mulVec` is PAPA's (`Paper/Cert/Defs.lean`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-! ### Two numerical lemmas -/

/-- If `c - td > 0` for all `t ∈ (t₀ - δ, t₀ + δ)`, then `c - t₀d ≥ δ|d|`. -/
lemma endpoint_ge {c d t0 δ : ℝ} (hδ : 0 < δ) (h : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), 0 < c - t * d) :
    δ * |d| ≤ c - t0 * d := by
  by_contra hlt
  push Not at hlt
  have hp : 0 < c - t0 * d := h t0 ⟨by linarith, by linarith⟩
  set p := c - t0 * d
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [abs_of_neg hd] at hlt
    set ε := (p / (-d) + δ) / 2
    have h1 : p / (-d) < δ := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hε1 : p / (-d) < ε := by simp only [ε]; linarith
    have hε2 : ε < δ := by simp only [ε]; linarith
    have hε0 : 0 < ε := lt_of_le_of_lt (div_nonneg hp.le (by linarith)) hε1
    have := h (t0 - ε) ⟨by linarith, by linarith⟩
    have h2 : p < ε * (-d) := by rwa [div_lt_iff₀ (by linarith)] at hε1
    nlinarith
  · subst hd; simp at hlt; linarith
  · rw [abs_of_pos hd] at hlt
    set ε := (p / d + δ) / 2
    have h1 : p / d < δ := by rw [div_lt_iff₀ hd]; linarith
    have hε1 : p / d < ε := by simp only [ε]; linarith
    have hε2 : ε < δ := by simp only [ε]; linarith
    have hε0 : 0 < ε := lt_of_le_of_lt (div_nonneg hp.le hd.le) hε1
    have := h (t0 + ε) ⟨by linarith, by linarith⟩
    have h2 : p < ε * d := by rwa [div_lt_iff₀ hd] at hε1
    nlinarith

/-- The numerical core of the margin estimate in the proof of Theorem 6.3: with `A = 𝓗^{2n-2}`,
`1 ≤ |XY|·A`, `1 ≤ δ²·A·𝓗²` (i.e. `δ ≥ 𝓗^{-n}`), `δ, t ≤ 𝓗`, `p ≥ δ|Y|`, `|X| ≤ p + t|Y|`, we get
`p·A·𝓗² ≥ 1` (i.e. `p ≥ 𝓗^{-2n}`). -/
lemma p_lower {H A δ t p X Y : ℝ} (hH : 2 ≤ H) (hA : 0 < A) (hδ : 0 < δ) (hδH : δ ≤ H) (ht0 : 0 ≤ t)
    (htH : t ≤ H) (hXY : 1 ≤ |X * Y| * A) (hδA : 1 ≤ δ ^ 2 * A * H ^ 2) (hY : δ * |Y| ≤ p)
    (hX : |X| ≤ p + t * |Y|) : 1 ≤ p * A * H ^ 2 := by
  have hp : 0 ≤ p := le_trans (by positivity) hY
  have hY' : 0 ≤ |Y| := abs_nonneg Y
  -- `δ²|X||Y| ≤ p²(δ + t) ≤ 2Hp²`
  have h1 : δ ^ 2 * (|X| * |Y|) ≤ 2 * H * p ^ 2 := by
    have e1 : δ * |X| ≤ δ * p + t * (δ * |Y|) := by nlinarith
    have e2 : δ * |X| ≤ δ * p + t * p := by nlinarith
    have e3 : δ ^ 2 * (|X| * |Y|) = (δ * |X|) * (δ * |Y|) := by ring
    rw [e3]
    calc (δ * |X|) * (δ * |Y|) ≤ (δ * p + t * p) * p := by
          apply mul_le_mul e2 hY (by positivity) (by positivity)
      _ = p ^ 2 * (δ + t) := by ring
      _ ≤ p ^ 2 * (2 * H) := by gcongr; linarith
      _ = 2 * H * p ^ 2 := by ring
  rw [abs_mul] at hXY
  -- `1 ≤ |X||Y| A · δ² A H² ≤ 2H p² A² H²`
  have h2 : 1 ≤ (|X| * |Y| * A) * (δ ^ 2 * A * H ^ 2) := by nlinarith
  have h3 : (|X| * |Y| * A) * (δ ^ 2 * A * H ^ 2) ≤ 2 * H * p ^ 2 * A ^ 2 * H ^ 2 := by
    have : (|X| * |Y| * A) * (δ ^ 2 * A * H ^ 2) = δ ^ 2 * (|X| * |Y|) * (A ^ 2 * H ^ 2) := by ring
    rw [this]
    calc δ ^ 2 * (|X| * |Y|) * (A ^ 2 * H ^ 2) ≤ 2 * H * p ^ 2 * (A ^ 2 * H ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * H * p ^ 2 * A ^ 2 * H ^ 2 := by ring
  by_contra hlt
  push Not at hlt
  have hq : 0 ≤ p * A * H ^ 2 := by positivity
  have h4 : (p * A * H ^ 2) ^ 2 < 1 := by nlinarith
  have h5 : 2 * H * p ^ 2 * A ^ 2 * H ^ 2 = (2 / H) * (p * A * H ^ 2) ^ 2 := by
    field_simp
  have h6 : (2 / H) ≤ 1 := by rw [div_le_one (by linarith)]; exact hH
  nlinarith

/-! ### Linear algebra helpers -/

lemma ev_mulVec_eq_sum (φ : Fin n → ℝ) (M : Mat n) (v : Vec n) :
    ev φ (M *ᵥ v) = ∑ m, (v m : ℝ) * ev φ (M *ᵥ simple m) := by
  have : M *ᵥ v = ∑ m, v m • (M *ᵥ simple m) := by
    conv_lhs => rw [mulVec_eq_sum_simple M v]
  rw [this]
  simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

lemma mulVec_simple_apply (M : Mat n) (c i : Fin n) : (M *ᵥ simple c) i = M i c := by
  simp [mulVec, simple, dotProduct, Pi.single_apply]

lemma colMat_comp_mulVec (w : Mat n) (τ : Equiv.Perm (Fin n)) (v : Vec n) :
    (colMat fun a => w *ᵥ simple (τ a)) *ᵥ (v ∘ τ) = w *ᵥ v := by
  ext i
  simp only [colMat, mulVec, dotProduct, of_apply, Function.comp_apply]
  rw [← Equiv.sum_comp τ (fun b => w i b * v b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp [simple, Pi.single_apply]

/-! ### The frame of a section frame -/

/-- The matrix `P = (w e_{τ a})_a` of a section frame `w` in the topological order `τ = sort (secKey k)`. -/
def secP (k : Fin n → ℤ) (w : Mat n) : Mat n := colMat fun a => w *ᵥ simple (Tuple.sort (secKey k) a)

/-- **A section frame gives a frame of `U`.** If `w` is a frame of the section `k` of `E` (its vectors `w e_b` form a
simple basis), then with `P = (w e_{τ a})_a` in the topological order `τ` of the section quiver, `E' = PᵀEP` is an
Euler matrix and `(E', P⁻¹L)` is a frame of `U` (Paper Definition 2.5). -/
theorem frame_of_secFrame {U Q L : Mat n} (h6 : Setting6 U Q L) {k : Fin n → ℤ} (hk : IsSection Q k)
    {w : Mat n} (hw : SecFrame Q k w) :
    IsFrame U ((secP k w)ᵀ * companion Q * secP k w) ((secP k w)⁻¹ * L) ∧ IsUnit (secP k w).det := by
  have hS := h6.stand
  set τ := Tuple.sort (secKey k)
  set Pw := secP k w with hPw
  obtain ⟨⟨hW, hunit, hobt, -⟩, hQeq⟩ := SecFrame.sliceChamber hS.skew hS.up hk hw
  set G := Pwᵀ * companion Q * Pw with hG
  set Q0 := quiverOfGram G
  have hQs : IsSkew Q0 := quiverOfGram_isSkew _
  have hQup : UpperLabelled Q0 := quiverOfGram_upper hobt
  have hCQ : companion Q0 = G := companion_quiverOfGram hunit
  have hdetP : IsUnit Pw.det := det_isUnit_of_gram (companion_isUnitri Q) hunit rfl
  have hPP : Pw * Pw⁻¹ = 1 := mul_nonsing_inv _ hdetP
  refine ⟨⟨⟨hunit, fun i j hij => hobt i j hij⟩, ?_, fun i => ?_⟩, hdetP⟩
  · rw [← h6.frame.1, hG, transpose_mul]
    calc Lᵀ * companion Q * L = Lᵀ * (Pw * Pw⁻¹)ᵀ * companion Q * (Pw * Pw⁻¹) * L := by
          rw [hPP]; simp
      _ = Lᵀ * Pw⁻¹ᵀ * (Pwᵀ * companion Q * Pw) * (Pw⁻¹ * L) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
  · -- the columns of `P⁻¹L` are `(N L e_i) ∘ τ`, real roots of `(cartan Q).submatrix τ τ = G + Gᵀ`
    obtain ⟨N, hN, -, hwN⟩ := SkewUG.AccS.isW_inv (B := Q) hW
    have hroot0 : IsRealRoot (cartan Q) (N *ᵥ (L *ᵥ simple i)) := hN.isRealRoot (h6.frame.2 i)
    have hPy : Pw *ᵥ ((N *ᵥ (L *ᵥ simple i)) ∘ τ) = L *ᵥ simple i := by
      rw [hPw, secP, colMat_comp_mulVec, mulVec_mulVec, hwN, one_mulVec]
    set y := (N *ᵥ (L *ᵥ simple i)) ∘ τ with hy
    have hcol : col (Pw⁻¹ * L) i = y := by
      rw [col_eq_mulVec, ← mulVec_mulVec]
      calc Pw⁻¹ *ᵥ (L *ᵥ simple i) = Pw⁻¹ *ᵥ (Pw *ᵥ y) := by rw [hPy]
        _ = y := by rw [mulVec_mulVec, nonsing_inv_mul _ hdetP, one_mulVec]
    have hGG : G + Gᵀ = (cartan Q).submatrix τ τ := by
      rw [← hCQ, ← cartan_eq_companion_add hQs hQup]
      have : Q0 = relabel τ (secQ Q k) := hQeq
      rw [this, AdjDescent.cartan_relabel_secQ]
    rw [hcol, hGG]
    exact Dyadic.isRealRoot_submatrix τ hroot0

end QuiverMutation.Paper
