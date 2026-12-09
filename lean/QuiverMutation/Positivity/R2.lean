import QuiverMutation.Positivity.SF

/-!
# The rank-2 base `R2(d)`

Split the data `Σ_s (c_{i,s}/s) Li_{s e_i}` of a rank-2 generalized CSD into one generator per `(i, s)`, `s ≤ N`,
with single-factor data; the 2-faces are abelian or `SF`, the other walls use `QPos (d-1)` (`walls_split`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable (N : ℕ)

/-- Generator `(i, s) ↦ e_i`. -/
noncomputable def r2Gen : Fin (2 * (N + 1)) → (Fin 2 →₀ ℕ) := fun a => eb (finProdFinEquiv.symm a).1

def r2T (a : Fin (2 * (N + 1))) : ℕ :=
  if ((finProdFinEquiv.symm a).2 : ℕ) = 0 then 1 else (finProdFinEquiv.symm a).2

def r2M (c : Fin 2 → ℕ → ℕ) (a : Fin (2 * (N + 1))) : ℕ :=
  if ((finProdFinEquiv.symm a).2 : ℕ) = 0 then 0 else c (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

def r2Data (c : Fin 2 → ℕ → ℕ) (a : Fin (2 * (N + 1))) : ℕ → ℕ := fun u => if u = r2T N a then r2M N c a else 0

lemma r2Gen_ne : ∀ a, r2Gen N a ≠ 0 := fun a => eb_ne_zero _

lemma r2T_pos (a : Fin (2 * (N + 1))) : 1 ≤ r2T N a := by
  unfold r2T; split_ifs with h
  · exact le_rfl
  · exact Nat.pos_of_ne_zero h

lemma r2T_le (a : Fin (2 * (N + 1))) : r2T N a ≤ N + 1 := by
  unfold r2T; split_ifs with h
  · omega
  · have := ((finProdFinEquiv.symm a).2).isLt; omega

lemma r2_theta (c : Fin 2 → ℕ → ℕ) :
    pushPS (r2Gen_ne N) (posTheta (r2Data N c) (N + 1)) = posTheta c N := by
  classical
  rw [posTheta, map_sum]
  have e1 : ∀ a, pushPS (r2Gen_ne N) (posRay (eb a) (r2Data N c a) (N + 1)) =
      ((r2M N c a : ℚ) / r2T N a) • liH (r2T N a • r2Gen N a) := fun a => by
    rw [pushPS_posRay (r2Gen_ne N) (eb_ne_zero a), pushE_eb]
    exact posRay_sf _ _ _ (r2T_pos N a) (r2T_le N a)
  simp only [e1]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, posTheta]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [r2T, r2M, r2Gen, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun s => (((if s = 0 then 0 else c i s : ℕ) : ℚ) /
      ((if s = 0 then 1 else s : ℕ) : ℚ)) • liH ((if s = 0 then 1 else s) • eb i)) (N + 1), posRay]
  symm
  refine Finset.sum_subset (fun s (hs : s ∈ Icc 1 N) => by
    rw [Finset.mem_range]; have := (Finset.mem_Icc.1 hs).2; omega)
    (fun s (hs : s ∈ range (N + 1)) (hs' : s ∉ Icc 1 N) => ?_) |>.trans ?_
  · have : s = 0 := by
      by_contra h
      exact hs' (Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero h, by have := Finset.mem_range.1 hs; omega⟩)
    subst this; simp
  · refine Finset.sum_congr rfl fun s hs => ?_
    by_cases h : s = 0
    · subst h; simp
    · simp [h]

/-- **`R2(d)`** from `QPos (d-1)`. -/
theorem r2two_of {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) : R2two d := by
  classical
  intro B hB c N w hw y hy hyw
  refine walls_split hd hQ hB c N (r2Gen_ne N) (r2Data N c) (N + 1) (r2_theta N c) ?_ w hw y hy hyw
  intro a b hab
  have hB'' := isSkew_pullB (v := ι2 a b) (isSkew_pullB (v := r2Gen N) hB)
  have hent : pullB (pullB B (r2Gen N)) (ι2 a b) 0 1 = om B (r2Gen N a) (r2Gen N b) := by
    simp only [pullB, ι2, Matrix.cons_val_zero, Matrix.cons_val_one, om_eb]
  have hdata : (fun i => r2Data N c (sel2 a b i)) = sfData ![r2T N a, r2T N b] ![r2M N c a, r2M N c b] := by
    funext i u
    fin_cases i <;> rfl
  rw [hdata]
  by_cases h0 : pullB (pullB B (r2Gen N)) (ι2 a b) 0 1 = 0
  · have := abel_walls hB'' h0 (sfData ![r2T N a, r2T N b] ![r2M N c a, r2M N c b]) (N + 1) d
    exact this
  · refine sf_walls hB'' hd hQ h0 (fun i => ?_) (fun i => ?_)
    · fin_cases i
      · exact r2T_pos N a
      · exact r2T_pos N b
    · fin_cases i
      · exact r2T_le N a
      · exact r2T_le N b

end QuiverMutation.Positivity
