import QuiverMutation.Plane.Static
/-! Bounds uniform in the acyclic section. -/
namespace QuiverMutation.Plane
open Matrix Polynomial
variable {n : ℕ} {Q U B : Mat n} {σ : Equiv.Perm (Fin n)} {φ : Fin n → ℝ} {sd : SpectralData Q}

lemma basic_bound {β : ℕ} (hn : 0 < n) : 2*n*(1+β)^n ≤ D0 n β := by
  have h : 1 ≤ 2*n := by omega
  calc 2*n*(1+β)^n ≤ (2*n)^n*(1+β)^n := by gcongr; exact Nat.le_self_pow (by omega) _
       _ = (2*n*(1+β))^n := (mul_pow ..).symm
       _ ≤ D0 n β := Nat.pow_le_pow_right (by positivity) (by omega)

lemma d_large {β : ℕ} (hn : 0 < n) : 2*n ≤ D0 n β ∧ 1+β ≤ D0 n β := by
  have h : 1 ≤ (1+β)^n := Nat.one_le_pow _ _ (by omega)
  have b := basic_bound (β := β) hn
  constructor
  · exact (Nat.le_mul_of_pos_right _ h).trans b
  · have h' : 1+β ≤ (1+β)^n := Nat.le_self_pow (by omega) _
    exact h'.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans b)

structure Control (M : Mat n) (ρ D : ℝ) : Prop where
  large : 2*n ≤ D
  one : 1 ≤ D
  root : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ:ℂ)
  spectrum : ∀ z : ℂ, (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot z → ‖z‖ ≤ D

lemma base_bounds (hq : Base Q) (A : Axis (companionAt B σ) φ Q sd) :
    Control (Dyadic.phiU (companionAt B σ)) sd.ρ (D0 n (maxAbs B)) ∧
    (∀ i j, |Q i j| ≤ (D0 n (maxAbs B):ℤ)) := by
  have hn := pos_of_spectralData sd
  let c := Dyadic.phiU (companionAt B σ)
  let β := maxAbs B
  have de := basic_bound (β := β) hn
  obtain ⟨dl,db⟩ := d_large (β := β) hn
  have hchar : (coxeter Q).charpoly = c.charpoly := charpoly_eq_of_conj A.unit
    (Dyadic.coxP hq.sk hq.up A.gram (companion_isUnitri _))
  have hb (i j) : |relabel σ B i j| ≤ (β:ℤ) := abs_le_maxAbs B _ _
  constructor
  · constructor
    · exact_mod_cast dl
    · exact_mod_cast (show 1 ≤ D0 n β by omega)
    · change (c.charpoly.map _).IsRoot _;rw [←hchar,algebraMap_int_eq];exact isRoot_complex_of_real sd.isRoot
    · intro z hz
      have e : z ∈ (c.charpoly.map (algebraMap ℤ ℂ)).roots :=
        (mem_roots ((charpoly_monic c).map _).ne_zero).mpr hz
      apply (cox_eigenvalue_le hb e).trans
      exact_mod_cast (show n*(1+β)^n ≤ D0 n β from (Nat.mul_le_mul_right _ (by omega : n ≤ 2*n)).trans de)
  · have htr : trace c ≤ n * (1 + (β:ℤ)) ^ n := by
      calc ∑ i, c i i ≤ ∑ _i : Fin n, (1+(β:ℤ))^n := Finset.sum_le_sum fun i _ =>
              (le_abs_self _).trans (cox_abs_le hb i i)
           _ = n * (1 + (β:ℤ)) ^ n := by simp
    have hsum := sum_sq_le_trace hq.sk hq.up
    rw [trace_eq_of_charpoly_eq hchar] at hsum
    have de' : (2:ℤ)*n*(1+β)^n ≤ D0 n β := by exact_mod_cast de
    have hh := one_le_pow₀ (by omega : 1 ≤ 1+(β:ℤ)) (n := n)
    exact weights_le hq.sk (by nlinarith [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg n)])

end QuiverMutation.Plane
