import QuiverMutation.BBH.RealOrbit

/-!
# Beineke–Brüstle–Hille over `ℝ`: real cluster-cyclic triples

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), §4, §5.

**`real_clusterCyclic_iff`**: a real triple is cluster-cyclic (every triple of its `Γ̄`-orbit has
positive entries) iff `x, y, z ≥ 2` and `C(x, y, z) ≤ 4` — the real analogue of Thm 1.2 (1) ⇔ (2),
used for Thm 5.1.

* `not_clusterCyclic_of_small` — if `0 < z < 2` the slice `V(C)_z` is an ellipse on which
  `R = μ₂μ₁` acts; the partial sums `Σ_{k<n} Rᵏv` stay bounded (`det(I − R) = 4 − z² > 0`) while
  `x_k + y_k ≥ √(x² + y² − zxy)` as long as the entries stay positive (Lemma 4.1 a) territory).
* `exists_small_of_gt_four` — if `x, y, z ≥ 2` and `C ≥ 4 + ε`, descending the largest entry lowers
  the entry sum by at least `ε / X` per step, so some triple of the orbit has an entry `< 2`.
-/

namespace QuiverMutation.BBH

open Finset

lemma RClusterCyclic.orbit {t t' : R3} (h : RClusterCyclic t) (ho : ROrbit t t') :
    RClusterCyclic t' := fun t'' ho' => h t'' (ho.trans ho')

lemma RClusterCyclic.pos {t : R3} (h : RClusterCyclic t) : 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 :=
  h t (ROrbit.refl t)

/-! ### The ellipse argument -/

/-- The map `R = μ₂μ₁` on the slice `z = const`. -/
def Rz (z : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (z * w.2 - w.1, z ^ 2 * w.2 - z * w.1 - w.2)

lemma not_clusterCyclic_of_small_z {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz0 : 0 < z)
    (hz2 : z < 2) : ¬ RClusterCyclic (x, y, z) := by
  intro hcc
  let v : ℕ → ℝ × ℝ := fun n => (Rz z)^[n] (x, y)
  have hv0 : v 0 = (x, y) := rfl
  have hvs : ∀ n, v (n + 1) = Rz z (v n) := fun n => Function.iterate_succ_apply' _ _ _
  -- the orbit points
  have horb : ∀ n, ROrbit (x, y, z) ((v n).1, (v n).2, z) := by
    intro n
    induction n with
    | zero => exact ROrbit.refl _
    | succ n ih =>
      have e : ((v (n + 1)).1, (v (n + 1)).2, z) = rmu 1 (rmu 0 ((v n).1, (v n).2, z)) := by
        rw [hvs]; simp only [Rz, rmu_zero, rmu_one, Prod.mk.injEq, and_true]; constructor <;> ring
      rw [e]; exact (ih.step (RGen.muStep 0 _)).step (RGen.muStep 1 _)
  have hpos : ∀ n, 0 < (v n).1 ∧ 0 < (v n).2 := fun n => by
    have := hcc _ (horb n); exact ⟨this.1, this.2.1⟩
  -- the invariant quadratic form
  set K := x ^ 2 + y ^ 2 - z * x * y with hK
  have hinv : ∀ n, (v n).1 ^ 2 + (v n).2 ^ 2 - z * (v n).1 * (v n).2 = K := by
    intro n
    induction n with
    | zero => simp [hv0, hK]
    | succ n ih => rw [hvs]; simp only [Rz]; rw [← ih]; ring
  have hKpos : 0 < K := by nlinarith [sq_nonneg (x - y), mul_pos hx hy]
  -- lower bound on each term
  have hlow : ∀ n, Real.sqrt K ≤ (v n).1 + (v n).2 := by
    intro n
    obtain ⟨ha, hb⟩ := hpos n
    rw [Real.sqrt_le_left (by linarith)]
    have := hinv n
    nlinarith [mul_pos ha hb]
  -- upper bound on each term
  set M := K / (1 - z / 2) + 1 with hM
  have hbd : ∀ n, (v n).1 ≤ M ∧ (v n).2 ≤ M := by
    intro n
    obtain ⟨ha, hb⟩ := hpos n
    have h1 := hinv n
    have hq : (1 - z / 2) * ((v n).1 ^ 2 + (v n).2 ^ 2) ≤ K := by
      nlinarith [sq_nonneg ((v n).1 - (v n).2)]
    have hc : 0 < 1 - z / 2 := by linarith
    have hs : (v n).1 ^ 2 + (v n).2 ^ 2 ≤ K / (1 - z / 2) := by rw [le_div_iff₀ hc]; linarith
    constructor <;> nlinarith [sq_nonneg ((v n).1 - 1), sq_nonneg ((v n).2 - 1)]
  -- telescoping identities
  let s : ℕ → ℝ := fun n => ∑ k ∈ range n, (v k).1
  let t : ℕ → ℝ := fun n => ∑ k ∈ range n, (v k).2
  have htel : ∀ n, 2 * s n - z * t n = x - (v n).1 ∧ z * s n + (2 - z ^ 2) * t n = y - (v n).2 := by
    intro n
    induction n with
    | zero => simp [s, t, hv0]
    | succ n ih =>
      simp only [s, t, sum_range_succ] at ih ⊢
      rw [hvs]; simp only [Rz]
      constructor <;> linarith [ih.1, ih.2]
  have hcomb : ∀ n, (4 - z ^ 2) * (s n + t n) =
      (2 - z - z ^ 2) * (x - (v n).1) + (2 + z) * (y - (v n).2) := by
    intro n; obtain ⟨h1, h2⟩ := htel n
    linear_combination (2 - z - z ^ 2) * h1 + (2 + z) * h2
  have hsum : ∀ n : ℕ, (n : ℝ) * Real.sqrt K ≤ s n + t n := by
    intro n
    have : ∑ k ∈ range n, Real.sqrt K ≤ ∑ k ∈ range n, ((v k).1 + (v k).2) :=
      sum_le_sum fun k _ => hlow k
    simpa [s, t, sum_add_distrib] using this
  set B := |2 - z - z ^ 2| * (x + M) + (2 + z) * (y + M) with hB
  have hupper : ∀ n, (4 - z ^ 2) * (s n + t n) ≤ B := by
    intro n
    rw [hcomb n]
    obtain ⟨ha, hb⟩ := hpos n
    obtain ⟨ha', hb'⟩ := hbd n
    have e1 : (2 - z - z ^ 2) * (x - (v n).1) ≤ |2 - z - z ^ 2| * (x + M) := by
      calc (2 - z - z ^ 2) * (x - (v n).1) ≤ |(2 - z - z ^ 2) * (x - (v n).1)| := le_abs_self _
        _ = |2 - z - z ^ 2| * |x - (v n).1| := abs_mul _ _
        _ ≤ |2 - z - z ^ 2| * (x + M) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith
    have e2 : (2 + z) * (y - (v n).2) ≤ (2 + z) * (y + M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h4z : 0 < 4 - z ^ 2 := by nlinarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKpos
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ((4 - z ^ 2) * Real.sqrt K))
  have h1 := hupper n
  have h2 := hsum n
  have h3 : (4 - z ^ 2) * ((n : ℝ) * Real.sqrt K) ≤ B :=
    le_trans (mul_le_mul_of_nonneg_left h2 h4z.le) h1
  rw [div_lt_iff₀ (mul_pos h4z hsK)] at hn
  nlinarith

/-- **An entry in `(0, 2)` forces a non-positive entry in the orbit.** -/
lemma not_clusterCyclic_of_small {t : R3} (hpos : 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2)
    (hsmall : t.1 < 2 ∨ t.2.1 < 2 ∨ t.2.2 < 2) : ¬ RClusterCyclic t := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ := hpos
  simp only at hx hy hz hsmall
  intro hcc
  rcases hsmall with h | h | h
  · exact not_clusterCyclic_of_small_z hy hz hx h
      (hcc.orbit (RIsPerm.orbit (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact not_clusterCyclic_of_small_z hz hx hy h
      (hcc.orbit (RIsPerm.orbit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact not_clusterCyclic_of_small_z hx hy hz h hcc

/-! ### Descent for `C > 4` -/

/-- If `x` is the largest entry, `y, z ≥ 2` and `yz ≥ 2x`, then `C ≤ 4`. -/
lemma fM_le_four_of_max {x y z : ℝ} (hyx : y ≤ x) (hzx : z ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (h : 2 * x ≤ y * z) : fM (x, y, z) ≤ 4 := by
  simp only [fM_mk]
  have e : (x - 2) * (y * z - x - 2) = (y - z) ^ 2 + 4 - (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z) := by
    ring
  have e2 : (x - 2) ^ 2 ≤ (x - 2) * (y * z - x - 2) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : (y - z) ^ 2 ≤ (x - 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-- Entries `≥ 2` and bounded by `X`. -/
def Box2 (X : ℝ) (t : R3) : Prop :=
  2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ t.1 ≤ X ∧ t.2.1 ≤ X ∧ t.2.2 ≤ X

/-- One descent step at the largest entry when `C ≥ 4 + ε`. -/
lemma gt_four_step {x y z X ε : ℝ} (hε : 0 < ε) (hb : Box2 X (x, y, z)) (hyx : y ≤ x) (hzx : z ≤ x)
    (hC : 4 + ε ≤ fM (x, y, z)) :
    y * z - x < 2 ∨ (Box2 X (y * z - x, y, z) ∧ ε / X ≤ x - (y * z - x)) := by
  obtain ⟨hx, hy, hz, hxX, hyX, hzX⟩ := hb
  simp only at hx hy hz hxX hyX hzX
  by_cases h2 : y * z - x < 2
  · exact Or.inl h2
  · push Not at h2
    right
    have hlt : y * z < 2 * x := by
      by_contra hc; push Not at hc
      have := fM_le_four_of_max hyx hzx hy hz hc; linarith
    refine ⟨⟨h2, hy, hz, by linarith, hyX, hzX⟩, ?_⟩
    simp only [fM_mk] at hC
    have e : (x - 2) * (y * z - x - 2) = (y - z) ^ 2 + 4 - (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z) := by
      ring
    have e3 : (y - z) ^ 2 ≤ (x - 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have key : ε ≤ (x - 2) * (x - (y * z - x)) := by nlinarith
    have hX : 0 < X := by linarith
    rw [div_le_iff₀ hX]
    have hd : 0 ≤ x - (y * z - x) := by linarith
    nlinarith

/-- Sorting the largest entry to the front, inside the orbit. -/
lemma exists_perm_max_first (t : R3) :
    ∃ t', RIsPerm t t' ∧ t'.2.1 ≤ t'.1 ∧ t'.2.2 ≤ t'.1 := by
  obtain ⟨x, y, z⟩ := t
  rcases le_total y x with h1 | h1 <;> rcases le_total z x with h2 | h2 <;>
    rcases le_total z y with h3 | h3
  · exact ⟨(x, y, z), Or.inl rfl, h1, h2⟩
  · exact ⟨(x, y, z), Or.inl rfl, h1, h2⟩
  · exact ⟨(z, x, y), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h2, by simp; linarith⟩
  · exact ⟨(z, x, y), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h2, by simp; linarith⟩
  · exact ⟨(y, x, z), Or.inr (Or.inl rfl), h1, h3⟩
  · exact ⟨(y, x, z), Or.inr (Or.inl rfl), h1, by simp; linarith⟩
  · exact ⟨(y, x, z), Or.inr (Or.inl rfl), h1, h3⟩
  · exact ⟨(z, y, x), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h3, h2⟩

lemma RIsPerm.box2 {X : ℝ} {t t' : R3} (h : RIsPerm t t') (hb : Box2 X t) : Box2 X t' := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Box2] at * <;> tauto

lemma RIsPerm.fM_eq {t t' : R3} (h : RIsPerm t t') : fM t' = fM t := (h.orbit).fM_eq

lemma RIsPerm.rsum_eq {t t' : R3} (h : RIsPerm t t') : rsum t' = rsum t := by
  obtain ⟨x, y, z⟩ := t
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rsum] <;> ring

/-- **Descent for `C > 4`.** A triple with entries in `[2, X]` and `C ≥ 4 + ε` has a triple with an
entry `< 2` in its orbit. -/
lemma exists_small_of_gt_four {X ε : ℝ} (hε : 0 < ε) (hX : 0 < X) :
    ∀ N : ℕ, ∀ t : R3, Box2 X t → 4 + ε ≤ fM t → rsum t ≤ N * (ε / X) →
      ∃ t', ROrbit t t' ∧ (t'.1 < 2 ∨ t'.2.1 < 2 ∨ t'.2.2 < 2) := by
  have hc : 0 < ε / X := div_pos hε hX
  intro N
  induction N with
  | zero =>
    intro t hb _ hs
    obtain ⟨h1, h2, h3, -⟩ := hb
    simp [rsum] at hs; linarith
  | succ N ih =>
    intro t hb hC hs
    obtain ⟨t', hp, hm1, hm2⟩ := exists_perm_max_first t
    obtain ⟨x, y, z⟩ := t'
    simp only at hm1 hm2
    have hb' := hp.box2 hb
    have hC' : 4 + ε ≤ fM (x, y, z) := by rw [hp.fM_eq]; exact hC
    have hs' : rsum (x, y, z) ≤ (N + 1 : ℕ) * (ε / X) := by rw [hp.rsum_eq]; exact hs
    have hpo : ROrbit t (x, y, z) := hp.orbit
    have hmo : ROrbit t (y * z - x, y, z) := hpo.step (RGen.muStep 0 _)
    rcases gt_four_step hε hb' hm1 hm2 hC' with h | ⟨hb'', hd⟩
    · exact ⟨_, hmo, Or.inl h⟩
    · have hC'' : 4 + ε ≤ fM (y * z - x, y, z) := by
        have := fM_rmu 0 (x, y, z); simp only [rmu_zero] at this; rw [this]; exact hC'
      have hs'' : rsum (y * z - x, y, z) ≤ N * (ε / X) := by
        simp only [rsum] at hs' ⊢; push_cast at hs'; linarith
      obtain ⟨t'', ho, h''⟩ := ih _ hb'' hC'' hs''
      exact ⟨t'', hmo.trans ho, h''⟩

/-- **Real Theorem 1.2.** A real triple is cluster-cyclic iff `x, y, z ≥ 2` and `C(x, y, z) ≤ 4`. -/
theorem real_clusterCyclic_iff (t : R3) : RClusterCyclic t ↔ InSR t := by
  refine ⟨fun hcc => ?_, InSR.clusterCyclic⟩
  have hpos := hcc.pos
  have h2 : 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 := by
    by_contra h
    have : t.1 < 2 ∨ t.2.1 < 2 ∨ t.2.2 < 2 := by
      by_contra h'; push Not at h'; exact h ⟨h'.1, h'.2.1, h'.2.2⟩
    exact not_clusterCyclic_of_small hpos this hcc
  refine ⟨h2.1, h2.2.1, h2.2.2, ?_⟩
  by_contra hC
  push Not at hC
  set ε := fM t - 4 with hε
  set X := t.1 + t.2.1 + t.2.2 with hXd
  have hεp : 0 < ε := by linarith
  have hX : 0 < X := by linarith [h2.1, h2.2.1, h2.2.2]
  have hb : Box2 X t := ⟨h2.1, h2.2.1, h2.2.2, by linarith, by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (rsum t / (ε / X))
  have hs : rsum t ≤ N * (ε / X) := by
    rw [div_lt_iff₀ (div_pos hεp hX)] at hN; linarith
  obtain ⟨t', ho, hsm⟩ := exists_small_of_gt_four hεp hX N t hb (by linarith) hs
  exact not_clusterCyclic_of_small (hcc.orbit ho).pos hsm (hcc.orbit ho)

end QuiverMutation.BBH
