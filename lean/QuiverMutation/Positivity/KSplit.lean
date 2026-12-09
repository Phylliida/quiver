import QuiverMutation.Positivity.Split

/-!
# Unimodular rank 2 with integer multiplicities (`K_{P,Q}`)

`k_walls`: for `B ∈ Mat 2` skew with `B 0 1 = ±1` and data `P·Li_{e₀}`, `Q·Li_{e₁}`, all walls are positive modulo
degree `> d`, given `QPos (d-1)`. Proof: split into `P + Q` generators with standard data (complete bipartite quiver);
2-faces are abelian or pentagons; the other walls use `QPos (d-1)`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

/-- Multiplicities `P, Q` at `t = 1`. -/
def kData (P Q : ℕ) : Fin 2 → ℕ → ℕ := fun i s => if s = 1 then (if i = 0 then P else Q) else 0

/-- The `K_{P,Q}` generators. -/
noncomputable def kGen (P Q : ℕ) : Fin (P + Q) → (Fin 2 →₀ ℕ) := Fin.addCases (fun _ => eb 0) (fun _ => eb 1)

lemma kGen_ne (P Q : ℕ) : ∀ a, kGen P Q a ≠ 0 := by
  intro a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [kGen, eb]

lemma kGen_eb (P Q : ℕ) (a : Fin (P + Q)) : kGen P Q a = eb 0 ∨ kGen P Q a = eb 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [kGen]

lemma posRay_mult (v : Fin 2 →₀ ℕ) (P : ℕ) : posRay v (fun s => if s = 1 then P else 0) 1 = (P : ℚ) • liH v := by
  simp [posRay]

theorem k_walls {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) {B : Mat 2} (hB : IsSkew B)
    (h01 : B 0 1 = 1 ∨ B 0 1 = -1) (P Q : ℕ) : Rank2Walls d B hB (kData P Q) 1 := by
  classical
  refine walls_split hd hQ hB (kData P Q) 1 (kGen_ne P Q) (fun _ => delta1) 1 ?_ ?_
  · rw [posTheta, posTheta, map_sum, Fin.sum_univ_two]
    have e : ∀ a, pushPS (kGen_ne P Q) (posRay (eb a) delta1 1) = liH (kGen P Q a) := fun a => by
      rw [pushPS_posRay (kGen_ne P Q) (eb_ne_zero a), pushE_eb, posRay_delta1]
    simp only [e]
    rw [Fin.sum_univ_add]
    simp only [kGen, Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    have e0 : kData P Q 0 = fun s => if s = 1 then P else 0 := by funext s; simp [kData]
    have e1 : kData P Q 1 = fun s => if s = 1 then Q else 0 := by funext s; simp [kData]
    rw [e0, e1, posRay_mult, posRay_mult, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  · intro a b hab
    have hB'' := isSkew_pullB (v := ι2 a b) (isSkew_pullB (v := kGen P Q) hB)
    have b00 : B 0 0 = 0 := by have := hB 0 0; linarith
    have b11 : B 1 1 = 0 := by have := hB 1 1; linarith
    have hent : pullB (pullB B (kGen P Q)) (ι2 a b) 0 1 = om B (kGen P Q a) (kGen P Q b) := by
      simp only [pullB, ι2, Matrix.cons_val_zero, Matrix.cons_val_one, om_eb]
    have hcases : pullB (pullB B (kGen P Q)) (ι2 a b) 0 1 = 0 ∨
        pullB (pullB B (kGen P Q)) (ι2 a b) 0 1 = 1 ∨ pullB (pullB B (kGen P Q)) (ι2 a b) 0 1 = -1 := by
      rw [hent]
      have h10 : B 1 0 = -B 0 1 := hB 0 1
      rcases kGen_eb P Q a with ha | ha <;> rcases kGen_eb P Q b with hb | hb <;>
        rw [ha, hb, om_eb] <;> rcases h01 with h | h <;> simp [b00, b11, h10, h]
    rcases hcases with h | h | h
    · exact abel_walls hB'' h _ _ d
    · intro w hw y hy hyw; exact pent_walls hB'' h d hw hy hyw
    · exact pent_walls_neg hB'' h d

end QuiverMutation.Positivity
