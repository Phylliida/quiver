import QuiverMutation.BBH.RealOrbit

/-!
# Beineke–Brüstle–Hille, Theorem 5.1 a) fails for real triples with `C = 4`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Thm 5.1 a):
"Let `(x, y, z)` be a real cluster-cyclic triple. Then there exists a unique triple `f(x, y, z)` in `F`
that is in the closure of the orbit `Γ̄(x, y, z)`."

The uniqueness is false. On `V(4) ∩ [2, ∞)³` write `(2cosh u, 2cosh v, 2cosh(u + v))` (`PP u v`);
`μ₃` acts by `u + v ↦ u − v` (`2cosh u · 2cosh v = 2cosh(u + v) + 2cosh(u − v)`), so `Γ̄` performs
Euclid's algorithm on the lattice `ℤu + ℤv`. For `t₀ = PP 1 (√2 − 1) = (2cosh 1, 2cosh(√2 − 1),
2cosh √2)` the orbit contains `PP ρⁿ ρⁿ⁺¹` (`ρ = √2 − 1`), which tends to `(2, 2, 2)`, and
`PP (ρⁿ + kₙρⁿ⁺¹) ρⁿ⁺¹` with `ρⁿ + kₙρⁿ⁺¹ → 1`, whose permutations tend to `(2cosh 1, 2cosh 1, 2)`.
Both limits lie in `F`.

* **`bbh_thm_5_1a_false`** — the statement of Thm 5.1 a) (uniqueness part) is false.
-/

namespace QuiverMutation.BBH

open Filter Topology

/-- `2 cosh a`. -/
noncomputable def ch (a : ℝ) : ℝ := 2 * Real.cosh a

lemma ch_mul (a b : ℝ) : ch a * ch b = ch (a + b) + ch (a - b) := by
  simp only [ch, Real.cosh_add, Real.cosh_sub]; ring

lemma two_le_ch (a : ℝ) : 2 ≤ ch a := by
  have := Real.one_le_cosh a; unfold ch; linarith

lemma continuous_ch : Continuous ch := by unfold ch; fun_prop

@[simp] lemma ch_zero : ch 0 = 2 := by simp [ch]

/-- The point `(2cosh u, 2cosh v, 2cosh(u + v))` of `V(4)`. -/
noncomputable def PP (u v : ℝ) : R3 := (ch u, ch v, ch (u + v))

lemma fM_PP (u v : ℝ) : fM (PP u v) = 4 := by
  simp only [PP, fM_mk, ch, Real.cosh_add]
  have hu := Real.cosh_sq u
  have hv := Real.cosh_sq v
  linear_combination (4 * (-(Real.sinh v) ^ 2 - (Real.cosh v ^ 2 - Real.sinh v ^ 2 - 1))) * hu +
    (4 * (-(Real.sinh u) ^ 2)) * hv

lemma continuous_PP : Continuous (fun p : ℝ × ℝ => PP p.1 p.2) := by
  unfold PP; have := continuous_ch; fun_prop

lemma PP_step (u v : ℝ) : ROrbit (PP u v) (PP (u - v) v) := by
  have h1 : ROrbit (PP u v) (ch u, ch v, ch (u - v)) := by
    have e : rmu 2 (PP u v) = (ch u, ch v, ch (u - v)) := by
      simp only [PP, rmu_two, Prod.mk.injEq, true_and]; rw [ch_mul]; ring
    rw [← e]; exact (RGen.muStep 2 _).orbit
  have h2 : ROrbit (ch u, ch v, ch (u - v)) (ch (u - v), ch v, ch u) :=
    RIsPerm.orbit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have e2 : PP (u - v) v = (ch (u - v), ch v, ch u) := by simp [PP]
  rw [e2]; exact h1.trans h2

lemma PP_swap (u v : ℝ) : ROrbit (PP u v) (PP v u) := by
  have e : PP v u = rsw12 (PP u v) := by simp [PP, add_comm]
  rw [e]; exact (RGen.s12 _).orbit

lemma PP_add (u v : ℝ) : ROrbit (PP u v) (PP (u + v) v) := by
  have := PP_step (u + v) v
  rw [add_sub_cancel_right] at this
  exact this.symm

lemma PP_addk (u v : ℝ) (k : ℕ) : ROrbit (PP u v) (PP (u + k * v) v) := by
  induction k with
  | zero => simpa using ROrbit.refl (PP u v)
  | succ k ih =>
    have := PP_add (u + k * v) v
    have e : u + (k + 1 : ℕ) * v = u + k * v + v := by push_cast; ring
    rw [e]; exact ih.trans this

/-- `ρ = √2 − 1`. -/
noncomputable def rho : ℝ := Real.sqrt 2 - 1

lemma rho_sq : rho ^ 2 = 1 - 2 * rho := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [rho]; nlinarith

lemma rho_pos : 0 < rho := by
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [rho]; linarith

lemma rho_lt_one : rho < 1 := by
  have : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [rho]; linarith

lemma euclid_step (n : ℕ) : ROrbit (PP (rho ^ n) (rho ^ (n + 1))) (PP (rho ^ (n + 1)) (rho ^ (n + 2))) := by
  have h1 := PP_step (rho ^ n) (rho ^ (n + 1))
  have h2 := PP_step (rho ^ n - rho ^ (n + 1)) (rho ^ (n + 1))
  have e : rho ^ n - rho ^ (n + 1) - rho ^ (n + 1) = rho ^ (n + 2) := by
    have := rho_sq
    rw [pow_succ, pow_succ, pow_succ]
    linear_combination (-(rho ^ n)) * this
  rw [e] at h2
  exact (h1.trans h2).trans (PP_swap _ _)

/-- The starting triple `t₀ = (2cosh 1, 2cosh(√2 − 1), 2cosh √2)`. -/
noncomputable def t0C4 : R3 := PP 1 rho

lemma t0C4_eq : t0C4 = (2 * Real.cosh 1, 2 * Real.cosh (Real.sqrt 2 - 1), 2 * Real.cosh (Real.sqrt 2)) := by
  simp [t0C4, PP, ch, rho]

lemma orbit_seq (n : ℕ) : ROrbit t0C4 (PP (rho ^ n) (rho ^ (n + 1))) := by
  induction n with
  | zero => simpa [t0C4] using ROrbit.refl (PP 1 rho)
  | succ n ih => exact ih.trans (euclid_step n)

lemma tendsto_rho_pow : Tendsto (fun n : ℕ => rho ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt_one

lemma tendsto_rho_pow_succ : Tendsto (fun n : ℕ => rho ^ (n + 1)) atTop (𝓝 0) :=
  tendsto_rho_pow.comp (tendsto_add_atTop_nat 1)

/-- `(2, 2, 2)` lies in the closure of the orbit of `t₀`. -/
lemma two_two_two_mem_closure : ((2, 2, 2) : R3) ∈ closure {q | ROrbit t0C4 q} := by
  have hT := (continuous_PP.tendsto ((0 : ℝ), (0 : ℝ))).comp
    (tendsto_rho_pow.prodMk_nhds tendsto_rho_pow_succ)
  have e : PP ((0 : ℝ), (0 : ℝ)).1 ((0 : ℝ), (0 : ℝ)).2 = ((2, 2, 2) : R3) := by simp [PP]
  rw [e] at hT
  refine mem_closure_of_tendsto hT (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Set.mem_setOf_eq]
  exact orbit_seq n

/-- The coefficients `kₙ = ⌊(1 − ρⁿ)/ρⁿ⁺¹⌋`. -/
noncomputable def kk (n : ℕ) : ℕ := ⌊(1 - rho ^ n) / rho ^ (n + 1)⌋₊

/-- `uₙ = ρⁿ + kₙ ρⁿ⁺¹ ∈ (1 − ρⁿ⁺¹, 1]`. -/
noncomputable def uu (n : ℕ) : ℝ := rho ^ n + kk n * rho ^ (n + 1)

lemma uu_bounds (n : ℕ) : 1 - rho ^ (n + 1) < uu n ∧ uu n ≤ 1 := by
  have hp : 0 < rho ^ (n + 1) := pow_pos rho_pos _
  have hn : rho ^ n ≤ 1 := pow_le_one₀ rho_pos.le rho_lt_one.le
  have hnn : 0 ≤ (1 - rho ^ n) / rho ^ (n + 1) := div_nonneg (by linarith) hp.le
  have h1 := Nat.floor_le hnn
  have h2 := Nat.lt_floor_add_one ((1 - rho ^ n) / rho ^ (n + 1))
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  simp only [uu, kk]
  constructor <;> nlinarith

lemma tendsto_uu : Tendsto uu atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ => 1 - rho ^ (n + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_rho_pow_succ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (uu_bounds n).1.le) (fun n => (uu_bounds n).2)

/-- `(2cosh 1, 2cosh 1, 2)` lies in the closure of the orbit of `t₀`. -/
lemma ch1_mem_closure : ((ch 1, ch 1, 2) : R3) ∈ closure {q | ROrbit t0C4 q} := by
  have hT := (continuous_rsw23.tendsto _).comp
      ((continuous_PP.tendsto ((1 : ℝ), (0 : ℝ))).comp (tendsto_uu.prodMk_nhds tendsto_rho_pow_succ))
  have e : rsw23 (PP ((1 : ℝ), (0 : ℝ)).1 ((1 : ℝ), (0 : ℝ)).2) = ((ch 1, ch 1, 2) : R3) := by
    simp [PP]
  rw [e] at hT
  refine mem_closure_of_tendsto hT (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Set.mem_setOf_eq]
  have h1 := orbit_seq n
  have h2 := PP_addk (rho ^ n) (rho ^ (n + 1)) (kk n)
  exact (h1.trans h2).step (RGen.s23 _)

lemma inFR_two : InFR ((2, 2, 2) : R3) := by unfold InFR; norm_num

lemma inFR_ch1 : InFR ((ch 1, ch 1, 2) : R3) := by
  have := two_le_ch 1
  unfold InFR; simp only; refine ⟨le_rfl, this, le_rfl, by linarith⟩

lemma ch1_ne_two : ((ch 1, ch 1, 2) : R3) ≠ (2, 2, 2) := by
  have : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  intro h
  simp only [Prod.mk.injEq] at h
  unfold ch at h; linarith [h.1]

lemma t0C4_clusterCyclic : RClusterCyclic t0C4 := by
  apply InSR.clusterCyclic
  simp only [t0C4, InSR, PP]
  exact ⟨two_le_ch _, two_le_ch _, two_le_ch _, by
    have := fM_PP 1 rho; simp only [PP] at this; linarith⟩

/-- The real cluster-cyclic triple `t₀ = (2cosh 1, 2cosh(√2 − 1), 2cosh √2)` (Markov constant `4`)
has two different points of `F`, `(2, 2, 2)` and `(2cosh 1, 2cosh 1, 2)`, in the closure of its
`Γ̄`-orbit. -/
theorem two_F_points_in_closure :
    RClusterCyclic t0C4 ∧ fM t0C4 = 4 ∧
      InFR ((2, 2, 2) : R3) ∧ InFR ((ch 1, ch 1, 2) : R3) ∧ ((ch 1, ch 1, 2) : R3) ≠ (2, 2, 2) ∧
      ((2, 2, 2) : R3) ∈ closure {q | ROrbit t0C4 q} ∧
      ((ch 1, ch 1, 2) : R3) ∈ closure {q | ROrbit t0C4 q} :=
  ⟨t0C4_clusterCyclic, fM_PP 1 rho, inFR_two, inFR_ch1, ch1_ne_two, two_two_two_mem_closure,
    ch1_mem_closure⟩

/-- **BBH Theorem 5.1 a) is false (uniqueness).** It is not true that every real cluster-cyclic
triple has a unique point of `F` in the closure of its `Γ̄`-orbit. -/
theorem bbh_thm_5_1a_false :
    ¬ ∀ t : R3, RClusterCyclic t → ∃! f : R3, InFR f ∧ f ∈ closure {q | ROrbit t q} := by
  intro h
  obtain ⟨f, -, hu⟩ := h t0C4 t0C4_clusterCyclic
  have e1 := hu _ ⟨inFR_two, two_two_two_mem_closure⟩
  have e2 := hu _ ⟨inFR_ch1, ch1_mem_closure⟩
  exact ch1_ne_two (e2.trans e1.symm)

end QuiverMutation.BBH
