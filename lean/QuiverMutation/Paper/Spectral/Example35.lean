import QuiverMutation.Paper.Spectral.Thm34

/-!
# Paper Example 3.5 (ex:walls)

The chain `E` of (1.2): the Euler matrix of `1 →(2) 2 →(2) 3`. Then `ρ = 3 + 2√2`, one can take
`ξ = (1, 2-√2, 3-2√2)ᵀ`, `η = (1, 2+√2, 3+2√2)ᵀ`, so `a = (1, √2, -1)`, `b = (1, -√2, -1)` and
`θ = (1, ρ, ρ²)`; the walls are the integer powers of `ρ`; for `ρ < u < ρ²` the window (3.7) is
reached by reflecting at the sources `1` and then `2`, giving the simple basis
`(3,2,0)ᵀ, (-2,-1,0)ᵀ, (4,2,1)ᵀ` with quiver `1 →(2) 2 ←(2) 3`, on which the heights are
`(3+2√2) - u(3-2√2)`, `u(2-√2) - (2+√2)`, `(3+2√2) - u(3-2√2)`, all positive for `ρ < u < ρ²`.
(Vertices `1, 2, 3` are `0, 1, 2 : Fin 3`.)
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

/-- The exchange matrix of the chain `1 →(2) 2 →(2) 3`. -/
def chainQ : Mat 3 := !![0, 2, 0; -2, 0, 2; 0, -2, 0]

/-- `ρ = 3 + 2√2`. -/
noncomputable def ex35ρ : ℝ := 3 + 2 * √2
/-- `ξ = (1, 2-√2, 3-2√2)ᵀ`. -/
noncomputable def ex35ξ : Fin 3 → ℝ := ![1, 2 - √2, 3 - 2 * √2]
/-- `η = (1, 2+√2, 3+2√2)ᵀ`. -/
noncomputable def ex35η : Fin 3 → ℝ := ![1, 2 + √2, 3 + 2 * √2]
/-- The simple basis `(3,2,0)ᵀ, (-2,-1,0)ᵀ, (4,2,1)ᵀ`. -/
def ex35f : Fin 3 → Vec 3 := ![![3, 2, 0], ![-2, -1, 0], ![4, 2, 1]]
/-- Its dual basis. -/
def ex35D : Fin 3 → Vec 3 := ![![-1, 0, 0], ![-2, -1, 0], ![0, 0, 1]]

lemma chainQ_companion : companion chainQ = !![1, -2, 0; 0, 1, -2; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma sqrt2_sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

lemma sqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)

lemma sqrt2_lt : √2 < (3 / 2 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt2_gt : (1 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma ex35ρ_sq : ex35ρ ^ 2 = 17 + 12 * √2 := by
  unfold ex35ρ; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

lemma ex35ρ_pos : 0 < ex35ρ := by unfold ex35ρ; linarith [sqrt2_pos]

lemma chainQ_connected : IsConnected chainQ := by
  have h01 : Adj chainQ 0 1 := by simp [Adj, chainQ]
  have h12 : Adj chainQ 1 2 := by simp [Adj, chainQ]
  have h10 : Adj chainQ 1 0 := by simp [Adj, chainQ]
  have h21 : Adj chainQ 2 1 := by simp [Adj, chainQ]
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact .single h10
  · exact .refl
  · exact .single h12
  · exact (Relation.ReflTransGen.single h21).tail h10
  · exact .single h21
  · exact .refl

lemma chainQ_standing : Standing chainQ where
  skew := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  up := by unfold UpperLabelled; decide
  conn := chainQ_connected
  indef := by
    have hG : companion chainQ + (companion chainQ)ᵀ = !![2, -2, 0; -2, 2, -2; 0, -2, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hG]
    refine ⟨⟨![1, 1, 1], ?_⟩, ⟨![1, 0, 0], ?_⟩⟩ <;>
      simp [toReal, dotProduct, mulVec, Fin.sum_univ_three]

/-- `f_E(t) = (1 + t)(t² - 6t + 1)`. -/
lemma chain_fU : fU (companion chainQ) = (1 + X) * (X ^ 2 - 6 * X + 1) := by
  rw [chainQ_companion, fU, det_fin_three]
  simp [RingHom.mapMatrix_apply]
  ring

lemma chain_realP_eval (t : ℝ) :
    (realP (fU (companion chainQ))).eval t = (1 + t) * (t ^ 2 - 6 * t + 1) := by
  rw [realP, chain_fU]; simp

lemma ex35_largest : IsLargestRealRoot (fU (companion chainQ)) ex35ρ := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [IsRoot, chain_realP_eval, ex35ρ_sq]; unfold ex35ρ; ring
  · rw [IsRoot, chain_realP_eval] at ht
    by_contra h
    push Not at h
    unfold ex35ρ at h
    have h1 : 0 < 1 + t := by linarith [sqrt2_pos]
    have h2 : 0 < t ^ 2 - 6 * t + 1 := by nlinarith [sqrt2_sq, sqrt2_pos]
    have := mul_pos h1 h2
    linarith

lemma ex35_perron : PerronData chainQ ex35ρ ex35η ex35ξ where
  largest := ex35_largest
  η_pos := by
    intro i; fin_cases i <;> simp [ex35η] <;> linarith [sqrt2_pos]
  η_null := by
    rw [chainQ_companion]
    ext i; fin_cases i <;>
      simp [pen, toReal, mulVec, dotProduct, Fin.sum_univ_three, ex35η, ex35ρ] <;>
      nlinarith [sqrt2_sq]
  ξ_pos := by
    intro i; fin_cases i <;> simp [ex35ξ] <;> nlinarith [sqrt2_lt, sqrt2_sq]
  ξ_null := by
    rw [chainQ_companion]
    ext i; fin_cases i <;>
      simp [pen, toReal, vecMul, dotProduct, Fin.sum_univ_three, ex35ξ, ex35ρ] <;>
      nlinarith [sqrt2_sq]

lemma ex35_rowA : rowA chainQ ex35η = ![1, √2, -1] := by
  rw [rowA, chainQ_companion]
  ext i; fin_cases i <;> simp [toReal, vecMul, dotProduct, Fin.sum_univ_three, ex35η] <;> ring

lemma ex35_rowB : rowB chainQ ex35ξ = ![1, -√2, -1] := by
  rw [rowB, chainQ_companion]
  ext i; fin_cases i <;> simp [toReal, vecMul, dotProduct, Fin.sum_univ_three, ex35ξ] <;> ring

lemma ex35_theta : (fun i => ex35η i / ex35ξ i) = ![1, ex35ρ, ex35ρ ^ 2] := by
  have h1 : 2 - √2 ≠ 0 := by linarith [sqrt2_lt]
  have h2 : 3 - 2 * √2 ≠ 0 := by linarith [sqrt2_lt]
  ext i; fin_cases i
  · simp [ex35η, ex35ξ]
  · simp only [ex35η, ex35ξ, ex35ρ]
    simp
    rw [div_eq_iff h1]; nlinarith [sqrt2_sq]
  · simp only [ex35η, ex35ξ, ex35ρ_sq]
    simp
    rw [div_eq_iff h2]; nlinarith [sqrt2_sq]

lemma ex35_walls : {u | IsWall chainQ ex35η ex35ξ u} = {u | ∃ j : ℤ, u = ex35ρ ^ j} := by
  rw [(thm_3_4_a chainQ_standing ex35_perron).1]
  have hθ := congrFun ex35_theta
  have hρ0 : ex35ρ ≠ 0 := ex35ρ_pos.ne'
  ext u
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, k, rfl⟩
    rw [hθ i]
    fin_cases i
    · exact ⟨2 * k - 2, by simp⟩
    · refine ⟨2 * k - 1, ?_⟩
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show 2 * k - 1 = (2 * k - 2) + 1 by ring, zpow_add_one₀ hρ0]
    · refine ⟨2 * k, ?_⟩
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [show (ex35ρ : ℝ) ^ 2 = ex35ρ ^ (2 : ℤ) by norm_cast, ← zpow_add₀ hρ0]
      congr 1; ring
  · rintro ⟨j, rfl⟩
    rcases Int.emod_two_eq_zero_or_one j with h | h
    · refine ⟨0, j / 2 + 1, ?_⟩
      rw [hθ 0]; simp only [Matrix.cons_val_zero, mul_one]
      congr 1; omega
    · refine ⟨1, j / 2 + 1, ?_⟩
      rw [hθ 1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← zpow_add_one₀ hρ0]; congr 1; omega

lemma ex35_moves : IsSourceB chainQ simple 0 ∧ IsSourceB chainQ (reflB chainQ simple 0) 1 ∧
    reflB chainQ (reflB chainQ simple 0) 1 = ex35f := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj; fin_cases j <;> first | exact absurd rfl hj | decide
  · intro j hj; fin_cases j <;> first | exact absurd rfl hj | decide
  · funext i; fin_cases i <;> decide

lemma ex35_gram (i j : Fin 3) :
    bil (companion chainQ) (ex35f i) (ex35f j) = !![1, -2, 0; 0, 1, 0; 0, -2, 1] i j := by
  fin_cases i <;> fin_cases j <;> decide

lemma ex35_dual : IsDual chainQ ex35f ex35D := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

lemma ex35_simple : IsSimpleBasis chainQ ex35f := by
  obtain ⟨h0, h1, h⟩ := ex35_moves
  rw [← h]; exact .source 1 (.source 0 .std h0) h1

lemma ex35_rr : rr chainQ ex35η ex35ξ ex35D = ![1, ex35ρ, 1] := by
  have h1 : -2 + √2 ≠ 0 := by linarith [sqrt2_lt]
  ext i; fin_cases i
  · simp [rr, ex35_rowA, ex35_rowB, ev, ex35D, Fin.sum_univ_three]
  · simp [rr, ex35_rowA, ex35_rowB, ev, ex35D, Fin.sum_univ_three, ex35ρ]
    rw [div_eq_iff (by intro h; apply h1; linarith)]; nlinarith [sqrt2_sq]
  · simp [rr, ex35_rowA, ex35_rowB, ev, ex35D, Fin.sum_univ_three]

/-- **Example 3.5 (ex:walls).** For the chain `E` of (1.2) (`companion chainQ`):
* `E` satisfies the standing hypotheses of §3, `f_E(t) = (1+t)(t² - 6t + 1)`, and
  `ρ = 3 + 2√2` with `ξ = (1, 2-√2, 3-2√2)ᵀ`, `η = (1, 2+√2, 3+2√2)ᵀ` is a choice of the data of
  Proposition 3.1;
* `a = (1, √2, -1)`, `b = (1, -√2, -1)`, `θ = (1, ρ, ρ²)`, so (3.3) holds with a factor `ρ` to spare
  on each arrow (`θ_2 = ρθ_1`, `θ_3 = ρθ_2`);
* the walls are the integer powers of `ρ`;
* `1` is a source of `E`, then `2` is a source of the reflected basis; the result is the simple
  basis `(3,2,0)ᵀ, (-2,-1,0)ᵀ, (4,2,1)ᵀ`, whose quiver is `1 →(2) 2 ←(2) 3`; its dual basis `D` has
  `r = (1, ρ, 1)`, so for `ρ < u < ρ²` the window (3.7) `r_i ≤ u < ρ²r_i` holds;
* the heights of the three vectors are `(3+2√2) - u(3-2√2)`, `u(2-√2) - (2+√2)`,
  `(3+2√2) - u(3-2√2)`, all positive for `ρ < u < ρ²`. -/
theorem ex_3_5 :
    Standing chainQ ∧ companion chainQ = !![1, -2, 0; 0, 1, -2; 0, 0, 1] ∧
    fU (companion chainQ) = (1 + X) * (X ^ 2 - 6 * X + 1) ∧
    PerronData chainQ ex35ρ ex35η ex35ξ ∧
    rowA chainQ ex35η = ![1, √2, -1] ∧ rowB chainQ ex35ξ = ![1, -√2, -1] ∧
    (fun i => ex35η i / ex35ξ i) = ![1, ex35ρ, ex35ρ ^ 2] ∧
    {u | IsWall chainQ ex35η ex35ξ u} = {u | ∃ j : ℤ, u = ex35ρ ^ j} ∧
    IsSourceB chainQ simple 0 ∧ IsSourceB chainQ (reflB chainQ simple 0) 1 ∧
    reflB chainQ (reflB chainQ simple 0) 1 = ex35f ∧ IsSimpleBasis chainQ ex35f ∧
    (∀ i j, bil (companion chainQ) (ex35f i) (ex35f j) = !![1, -2, 0; 0, 1, 0; 0, -2, 1] i j) ∧
    (∀ D, IsDual chainQ ex35f D → D = ex35D) ∧ IsDual chainQ ex35f ex35D ∧
    rr chainQ ex35η ex35ξ ex35D = ![1, ex35ρ, 1] ∧
    (∀ u, ex35ρ < u → u < ex35ρ ^ 2 → ∀ i,
      rr chainQ ex35η ex35ξ ex35D i ≤ u ∧ u < ex35ρ ^ 2 * rr chainQ ex35η ex35ξ ex35D i) ∧
    (∀ u, ev (hgt chainQ ex35η ex35ξ u) (ex35f 0) = (3 + 2 * √2) - u * (3 - 2 * √2) ∧
      ev (hgt chainQ ex35η ex35ξ u) (ex35f 1) = u * (2 - √2) - (2 + √2) ∧
      ev (hgt chainQ ex35η ex35ξ u) (ex35f 2) = (3 + 2 * √2) - u * (3 - 2 * √2)) ∧
    (∀ u, ex35ρ < u → u < ex35ρ ^ 2 → ∀ i, 0 < ev (hgt chainQ ex35η ex35ξ u) (ex35f i)) := by
  have hhgt : ∀ u, ev (hgt chainQ ex35η ex35ξ u) (ex35f 0) = (3 + 2 * √2) - u * (3 - 2 * √2) ∧
      ev (hgt chainQ ex35η ex35ξ u) (ex35f 1) = u * (2 - √2) - (2 + √2) ∧
      ev (hgt chainQ ex35η ex35ξ u) (ex35f 2) = (3 + 2 * √2) - u * (3 - 2 * √2) := by
    intro u
    simp only [hgt, ev_sub_fun, ev_smul_fun, ex35_rowA, ex35_rowB]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ev, ex35f, Fin.sum_univ_three] <;> ring
  refine ⟨chainQ_standing, chainQ_companion, chain_fU, ex35_perron, ex35_rowA, ex35_rowB,
    ex35_theta, ex35_walls, ex35_moves.1, ex35_moves.2.1, ex35_moves.2.2, ex35_simple, ex35_gram,
    fun D hD => ?_, ex35_dual, ex35_rr, fun u h1 h2 i => ?_, hhgt, fun u h1 h2 i => ?_⟩
  · obtain ⟨k, w, -, hw, hfw⟩ := simpleBasis_section chainQ_standing.skew chainQ_standing.up
      ex35_simple
    rw [hfw] at hD
    have hD0 := ex35_dual
    rw [hfw] at hD0
    exact isDual_unique chainQ_standing.skew hw.1 hD hD0
  · have hρ1 : 1 < ex35ρ := by unfold ex35ρ; linarith [sqrt2_pos]
    have hsq : ex35ρ < ex35ρ ^ 2 := by nlinarith
    rw [ex35_rr]
    fin_cases i <;> simp <;> constructor <;> nlinarith
  · obtain ⟨e0, e1, e2⟩ := hhgt u
    have hρs := ex35ρ_sq
    unfold ex35ρ at h1
    rw [hρs] at h2
    fin_cases i
    · simp only [Fin.zero_eta]; rw [e0]; nlinarith [sqrt2_sq, sqrt2_pos]
    · simp only [Fin.mk_one]; rw [e1]; nlinarith [sqrt2_sq, sqrt2_pos]
    · simp only [Fin.reduceFinMk]; rw [e2]; nlinarith [sqrt2_sq, sqrt2_pos]

end QuiverMutation.Paper
