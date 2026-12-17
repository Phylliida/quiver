import QuiverMutation.ExactOracle

/-!
# Sweeps between restarts, including exact zeros (draft 6.1, §8)

We do not assume that the quiver has a frame. The argument uses only the
height checks, including the requirement that the label charged by a reset
had a *positive* reference height. `Window` uses an arbitrary lower scale;
`algebraic_window` supplies it for algebraic-integer heights.
-/
namespace QuiverMutation.Plane
open Matrix Polynomial Exact
variable {n : ℕ}

/-- Zero or in `[δ, 2^k δ]`. -/
def Window (δ : ℝ) (k : ℕ) (h : ℝ) := h = 0 ∨ (δ ≤ h ∧ h ≤ 2^k * δ)

noncomputable def thresholds (δ : ℝ) (k : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (k+1)).filter (fun i => 2^i * δ ≤ x)

noncomputable def energy (δ : ℝ) (k : ℕ) (h : Fin n → ℝ) : ℕ :=
  ∑ i, (thresholds δ k (h i)).card

lemma energy_le (δ : ℝ) (k : ℕ) (h : Fin n → ℝ) : energy δ k h ≤ n*(k+1) := by
  refine (Finset.sum_le_card_nsmul _ _ (k+1) (fun i _ => ?_)).trans (by simp)
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- There is always a lost level, even when the new height is exactly zero. -/
lemma thresholds_lt {δ x y : ℝ} {k : ℕ} (hx : 0 < x) (wx : Window δ k x) (hy : 2*y ≤ x) :
    thresholds δ k y ⊂ thresholds δ k x := by
  obtain ⟨lo,hi⟩ := wx.resolve_left hx.ne'
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, hs.trans (by linarith)⟩
  intro sub
  let t := thresholds δ k x
  have mem : 0 ∈ t := by simpa [t, thresholds] using lo
  have ne : t.Nonempty := ⟨0,mem⟩
  let j := t.max' ne
  have hj : j ∈ t := Finset.max'_mem _ _
  have le : 2^j * δ ≤ y := (Finset.mem_filter.mp (sub hj)).2
  have jk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  rcases jk.eq_or_lt with h|h
  · rw [h] at le; linarith
  · have bigger : j + 1 ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      rw [pow_succ']; linarith⟩
    exact (Nat.not_succ_le_self j) (Finset.le_max' t _ bigger)

/-- A restart compares successive *reference* lists, not successive crossings. -/
structure Restart (h h' : Fin n → ℝ) : Prop where
  le : ∀ i, h' i ≤ h i
  drop : ∃ i, 0 < h i ∧ 2*h' i ≤ h i

theorem Restart.lt {δ : ℝ} {k : ℕ} {h h' : Fin n → ℝ}
    (r : Restart h h') (w : ∀ i, Window δ k (h i)) : energy δ k h' < energy δ k h := by
  obtain ⟨i,hi,h2⟩ := r.drop
  refine Finset.sum_lt_sum (fun j _ => Finset.card_le_card ?_) ⟨i,Finset.mem_univ _,
    Finset.card_lt_card (thresholds_lt hi (w i) h2)⟩
  intro i hi
  obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, hs.trans (r.le j)⟩

/-- The last (possibly failing) sweep in an epoch is counted separately from
those completed without a restart. This relation includes finite prefixes. -/
inductive SweepCount (δ : ℝ) (k : ℕ) : (Fin n → ℝ) → ℕ → Prop where
  | last {h t} (cap : t ≤ n*(n-1)/2+1) : SweepCount δ k h t
  | more {h h' t u} (w : ∀ i, Window δ k (h i)) (r : Restart h h')
      (cap : t ≤ n*(n-1)/2+1) (rest : SweepCount δ k h' u) : SweepCount δ k h (t+u)

theorem SweepCount.bound {δ : ℝ} {k t : ℕ} {h : Fin n → ℝ} (run : SweepCount δ k h t) :
    t ≤ (1+n*(k+1)) * (n*(n-1)/2+1) := by
  suffices t ≤ (1+energy δ k h) * (n*(n-1)/2+1) from
    this.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (energy_le δ k h) _))
  induction run with
  | last cap => exact cap.trans (Nat.le_mul_of_pos_left _ (by omega))
  | @more h h' t u w r cap rest ih =>
    have hl : 1+energy δ k h' ≤ energy δ k h := by have := r.lt w; omega
    rw [add_mul,one_mul]
    exact Nat.add_le_add cap (ih.trans (Nat.mul_le_mul_right _ hl))

/-- Height separation from an integer polynomial evaluated at *any* real
Coxeter eigenvalue. No Perron hypothesis, no success assumption. -/
theorem algebraic_window (C : Mat n) {v : Fin n → ℝ} {ρ S : ℝ}
    (v0 : v ≠ 0) (eig : (C.map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v)
    (hS : 1 ≤ S) (hc : ∀ i, ∑ j, |(C i j : ℝ)| ≤ S)
    {G : ℤ[X]} {b : ℕ} (size : norm1 G * S^G.natDegree ≤ (2:ℝ)^b)
    (hρ : |ρ| ≤ S) :
    Window (((2:ℝ)^b)^(n-1))⁻¹ (n*b) |aeval ρ G| := by
  by_cases hz : aeval ρ G = 0
  · exact Or.inl (by rw [hz,abs_zero])
  have h := liouville_t 1 one_pos C (pow_one ρ) v0 eig hS hc G hz
  rw [one_mul] at h
  have hn : 1 ≤ n := by
    by_contra! hn
    exact v0 (funext (fun i => by have := i.isLt; omega))
  right
  constructor
  · rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < ((2:ℝ)^b)^(n-1))]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold norm1; positivity) size _)
      (abs_nonneg _))
  · have bound : |aeval ρ G| ≤ norm1 G * S^G.natDegree := by
      rw [aeval_def, eval₂_eq_sum_range]
      unfold norm1
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      simp only [abs_mul, abs_pow, algebraMap_int_eq, eq_intCast]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hρ i).trans
        (pow_le_pow_right₀ hS (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (abs_nonneg _)
    refine bound.trans (size.trans ?_)
    rw [mul_comm n b, pow_mul, show n = (n-1)+1 from by omega] -- simplify exponent
    simp only [Nat.add_sub_cancel, pow_succ', mul_assoc, mul_inv_cancel₀ (by positivity :
      ((2:ℝ)^b)^(n-1) ≠ 0), mul_one, le_refl]

end QuiverMutation.Plane
