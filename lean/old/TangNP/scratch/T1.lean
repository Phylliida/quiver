import QuiverMutation.TangNP.Instance
open TangNP QuiverMutation Matrix Tang
example {m : ℕ} {D : Type*} [DecidableEq D] {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h T : ℤ}
    {K : ℕ} (ρ : D → RD m) (hh : 0 ≤ h) (h1 : 2 * h ≤ T) (h2 : 2 * h ^ 2 * K ≤ T)
    (hU : ∀ r i, |(ρ r).U i| ≤ T) (hc : ∀ r, |(ρ r).c| ≤ T) (hd : ∀ r, |(ρ r).d| ≤ T)
    (x y : Old m D) : |(ε • MA h K ∅ ρ 0) x y| ≤ T := by
  have hab : ∀ z : ℤ, |ε * z| = |z| := by intro z; rcases hε with rfl | rfl <;> simp
  have hT : 0 ≤ T := le_trans (by linarith) h1
  have hK : (0 : ℤ) ≤ 2 * h ^ 2 * K := by positivity
  simp only [Matrix.smul_apply, smul_eq_mul, hab]
  rcases x with (i | _ | j) | r <;> rcases y with (k | _ | l) | r'
  all_goals trace_state
  all_goals sorry
