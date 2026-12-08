import QuiverMutation.BBH.SlicesC

/-!
# Beineke–Brüstle–Hille, Lemma 4.1 a): dense orbits on the ellipses

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Lemma 4.1 a):
"If `|z| < 2` then `V(C)_z` is an ellipsoid (hence bounded) and for generic `x, y` and `z` the orbit is
dense in `V(C)_z`. In particular, there is no fundamental domain for the restricted action."

Write `z = 2cos θ`, `θ = arccos(z/2) ∈ (0, π)`. In the coordinates `Φ(x, y) = (x − y cos θ, y sin θ)`
the form `x² − zxy + y²` is `U² + V²`, and `R = m₂m₁` is the rotation by `−2θ` (`Phi_Rf`). "Generic"
is made precise as `θ/π ∉ ℚ` (all but countably many `z`).

* **`slice_orbit_dense`** — for `|z| < 2`, `θ/π` irrational and `C > z²`, every orbit is dense in
  `V(C)_z`.
* **`slice_no_fundamental_domain`** — in that case no non-empty open subset of `V(C)_z` meets every
  orbit in at most one point.
-/

namespace QuiverMutation.BBH

open Set Real Filter

variable {z : ℝ}

/-- `θ = arccos(z/2)`. -/
noncomputable def th (z : ℝ) : ℝ := Real.arccos (z / 2)

lemma cos_th (hz : |z| < 2) : Real.cos (th z) = z / 2 := by
  rw [abs_lt] at hz
  exact Real.cos_arccos (by linarith) (by linarith)

lemma sin_th_pos (hz : |z| < 2) : 0 < Real.sin (th z) := by
  rw [th, Real.sin_arccos]
  apply Real.sqrt_pos.2
  rw [abs_lt] at hz
  nlinarith

/-- `Φ(x, y) = (x − y cos θ, y sin θ)`. -/
noncomputable def Phi (z : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - Real.cos (th z) * p.2, Real.sin (th z) * p.2)

/-- `Φ⁻¹(U, V) = (U + V cos θ / sin θ, V / sin θ)`. -/
noncomputable def PhiInv (z : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 + Real.cos (th z) * w.2 / Real.sin (th z), w.2 / Real.sin (th z))

lemma PhiInv_Phi (hz : |z| < 2) (p : ℝ × ℝ) : PhiInv z (Phi z p) = p := by
  have hs := (sin_th_pos hz).ne'
  ext <;> simp [PhiInv, Phi] <;> field_simp <;> ring

/-- The rotation by `α`. -/
noncomputable def rotA (α : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 * Real.cos α - w.2 * Real.sin α, w.1 * Real.sin α + w.2 * Real.cos α)

lemma rotA_add (α β : ℝ) (w : ℝ × ℝ) : rotA α (rotA β w) = rotA (α + β) w := by
  simp only [rotA, Real.cos_add, Real.sin_add, Prod.mk.injEq]; constructor <;> ring

lemma rotA_zero (w : ℝ × ℝ) : rotA 0 w = w := by simp [rotA]

lemma rotA_int_two_pi (α : ℝ) (n : ℤ) (w : ℝ × ℝ) : rotA (α + n * (2 * π)) w = rotA α w := by
  simp only [rotA, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma normsq_Phi (hz : |z| < 2) (p : ℝ × ℝ) :
    (Phi z p).1 ^ 2 + (Phi z p).2 ^ 2 = fz z p - z ^ 2 := by
  have hc := cos_th hz
  have h1 := Real.sin_sq_add_cos_sq (th z)
  simp only [Phi, fz]
  generalize Real.cos (th z) = c at hc h1 ⊢
  generalize Real.sin (th z) = s at h1 ⊢
  have hz2 : z = 2 * c := by linarith
  subst hz2
  linear_combination (p.2 ^ 2) * h1

lemma Phi_Rf (hz : |z| < 2) (p : ℝ × ℝ) : Phi z (Rf z p) = rotA (-(2 * th z)) (Phi z p) := by
  have hc := cos_th hz
  have h1 := Real.sin_sq_add_cos_sq (th z)
  simp only [Phi, rotA, Rf, m1, m2, Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul,
    Prod.mk.injEq]
  generalize Real.cos (th z) = c at hc h1 ⊢
  generalize Real.sin (th z) = s at h1 ⊢
  have hz2 : z = 2 * c := by linarith
  subst hz2
  constructor
  · linear_combination (-2 * c * p.2) * h1
  · ring

lemma Rf_Ri (z : ℝ) (p : ℝ × ℝ) : Rf z (Ri z p) = p := by simp [Rf, Ri]

lemma Phi_Ri (hz : |z| < 2) (p : ℝ × ℝ) : Phi z (Ri z p) = rotA (2 * th z) (Phi z p) := by
  have := Phi_Rf hz (Ri z p)
  rw [Rf_Ri] at this
  rw [this, rotA_add]; simp [rotA_zero]

lemma Phi_Rf_iter (hz : |z| < 2) (p : ℝ × ℝ) (n : ℕ) :
    Phi z ((Rf z)^[n] p) = rotA (-(2 * th z) * n) (Phi z p) := by
  induction n with
  | zero => simp [rotA_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Phi_Rf hz, ih, rotA_add]; congr 1; push_cast; ring

lemma Phi_Ri_iter (hz : |z| < 2) (p : ℝ × ℝ) (n : ℕ) :
    Phi z ((Ri z)^[n] p) = rotA (2 * th z * n) (Phi z p) := by
  induction n with
  | zero => simp [rotA_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Phi_Ri hz, ih, rotA_add]; congr 1; push_cast; ring

/-- Orbit points realizing every integer power of the rotation. -/
lemma exists_orbit_rot (hz : |z| < 2) (p : ℝ × ℝ) (m : ℤ) :
    ∃ b, SOrbit z p b ∧ Phi z b = rotA (m * (-(2 * th z))) (Phi z p) := by
  rcases le_or_gt 0 m with hm | hm
  · refine ⟨(Rf z)^[m.toNat] p, sorbit_Rf_iter z p _, ?_⟩
    rw [Phi_Rf_iter hz]; congr 1
    have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm
    rw [this]; ring
  · refine ⟨(Ri z)^[(-m).toNat] p, sorbit_Ri_iter z p _, ?_⟩
    rw [Phi_Ri_iter hz]; congr 1
    have : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
      have := Int.toNat_of_nonneg (show 0 ≤ -m by omega)
      exact_mod_cast (by rw [this]; push_cast; ring : (((-m).toNat : ℤ) : ℝ) = -(m : ℝ))
    rw [this]; ring

/-- Two vectors of the same positive length differ by a rotation. -/
lemma exists_rot_eq {w v : ℝ × ℝ} (h : w.1 ^ 2 + w.2 ^ 2 = v.1 ^ 2 + v.2 ^ 2) :
    ∃ ψ, rotA ψ w = v := by
  set W : ℂ := ⟨w.1, w.2⟩
  set V : ℂ := ⟨v.1, v.2⟩
  have hn : ‖W‖ = ‖V‖ := by
    have e1 : ‖W‖ ^ 2 = ‖V‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk,
        Complex.normSq_mk]; nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e1
  refine ⟨Complex.arg V - Complex.arg W, ?_⟩
  have hw1 : ‖W‖ * Real.cos (Complex.arg W) = w.1 := Complex.norm_mul_cos_arg W
  have hw2 : ‖W‖ * Real.sin (Complex.arg W) = w.2 := Complex.norm_mul_sin_arg W
  have hv1 : ‖V‖ * Real.cos (Complex.arg V) = v.1 := Complex.norm_mul_cos_arg V
  have hv2 : ‖V‖ * Real.sin (Complex.arg V) = v.2 := Complex.norm_mul_sin_arg V
  rw [← hn] at hv1 hv2
  generalize ‖W‖ = ρ at hw1 hw2 hv1 hv2
  generalize Complex.arg W = a at hw1 hw2 ⊢
  generalize Complex.arg V = b at hv1 hv2 ⊢
  have hsc := Real.sin_sq_add_cos_sq a
  ext <;> simp only [rotA, Real.cos_sub, Real.sin_sub]
  · linear_combination (-(Real.cos b * Real.cos a + Real.sin b * Real.sin a)) * hw1 +
      (Real.sin b * Real.cos a - Real.cos b * Real.sin a) * hw2 + hv1 + (ρ * Real.cos b) * hsc
  · linear_combination (-(Real.sin b * Real.cos a - Real.cos b * Real.sin a)) * hw1 +
      (-(Real.cos b * Real.cos a + Real.sin b * Real.sin a)) * hw2 + hv2 + (ρ * Real.sin b) * hsc

/-- Rotations by nearby angles move a vector little. -/
lemma rotA_close (α β : ℝ) (w : ℝ × ℝ) :
    |(rotA α w).1 - (rotA β w).1| ≤ |α - β| * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ∧
    |(rotA α w).2 - (rotA β w).2| ≤ |α - β| * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
  have key : ((rotA α w).1 - (rotA β w).1) ^ 2 + ((rotA α w).2 - (rotA β w).2) ^ 2 =
      2 * (1 - Real.cos (α - β)) * (w.1 ^ 2 + w.2 ^ 2) := by
    simp only [rotA, Real.cos_sub]
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq β
    linear_combination (w.1 ^ 2 + w.2 ^ 2) * h1 + (w.1 ^ 2 + w.2 ^ 2) * h2
  have hc : 2 * (1 - Real.cos (α - β)) ≤ (α - β) ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := α - β); linarith
  have hb : ∀ d : ℝ, d ^ 2 ≤ ((rotA α w).1 - (rotA β w).1) ^ 2 + ((rotA α w).2 - (rotA β w).2) ^ 2 →
      |d| ≤ |α - β| * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
    intro d hd
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs (α - β), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [key] at hd
    nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  exact ⟨hb _ (by nlinarith [sq_nonneg ((rotA α w).2 - (rotA β w).2)]),
    hb _ (by nlinarith [sq_nonneg ((rotA α w).1 - (rotA β w).1)])⟩

lemma PhiInv_close (hz : |z| < 2) (a b : ℝ × ℝ) {δ : ℝ} (h1 : |a.1 - b.1| ≤ δ) (h2 : |a.2 - b.2| ≤ δ) :
    dist (PhiInv z a) (PhiInv z b) ≤ (1 + (1 + 1) / Real.sin (th z)) * δ := by
  have hs := sin_th_pos hz
  have hcos : |Real.cos (th z)| ≤ 1 := Real.abs_cos_le_one _
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h1
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_le
  · simp only [PhiInv]
    have e : a.1 + Real.cos (th z) * a.2 / Real.sin (th z) -
        (b.1 + Real.cos (th z) * b.2 / Real.sin (th z)) =
        (a.1 - b.1) + Real.cos (th z) / Real.sin (th z) * (a.2 - b.2) := by field_simp; ring
    rw [e]
    calc |(a.1 - b.1) + Real.cos (th z) / Real.sin (th z) * (a.2 - b.2)|
        ≤ |a.1 - b.1| + |Real.cos (th z) / Real.sin (th z)| * |a.2 - b.2| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ δ + 1 / Real.sin (th z) * δ := by
          gcongr
          rw [abs_div, abs_of_pos hs]; gcongr
      _ ≤ (1 + (1 + 1) / Real.sin (th z)) * δ := by
          have : 0 ≤ 1 / Real.sin (th z) * δ := by positivity
          rw [add_mul, one_mul, add_div, add_mul]; linarith
  · simp only [PhiInv]
    rw [← sub_div, abs_div, abs_of_pos hs]
    calc |a.2 - b.2| / Real.sin (th z) ≤ δ / Real.sin (th z) := by gcongr
      _ ≤ (1 + (1 + 1) / Real.sin (th z)) * δ := by
          rw [add_mul, one_mul, add_div, add_mul, div_mul_eq_mul_div, one_mul]
          have : 0 ≤ δ := hδ
          have : 0 ≤ δ / Real.sin (th z) := by positivity
          linarith

lemma dense_angles (hirr : Irrational (th z / π)) :
    Dense (AddSubgroup.closure {-(2 * th z), 2 * π} : Set ℝ) := by
  rw [dense_addSubgroupClosure_pair_iff]
  have : -(2 * th z) / (2 * π) = -(th z / π) := by
    field_simp
  rw [this]; exact hirr.neg

/-- **BBH Lemma 4.1 a), density.** For `|z| < 2` with `arccos(z/2)/π` irrational and `C > z²`, the
orbit of every point of `V(C)_z` under the restricted action is dense in `V(C)_z`. -/
theorem slice_orbit_dense (hz : |z| < 2) (hirr : Irrational (th z / π)) {C : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ VS C z) : VS C z ⊆ closure {q | SOrbit z p q} := by
  intro q hq
  rw [Metric.mem_closure_iff]
  intro ε hε
  set w := Phi z p
  set v := Phi z q
  have hw : w.1 ^ 2 + w.2 ^ 2 = C - z ^ 2 := by rw [normsq_Phi hz]; simp only [VS, mem_setOf_eq] at hp; rw [hp]
  have hv : v.1 ^ 2 + v.2 ^ 2 = C - z ^ 2 := by rw [normsq_Phi hz]; simp only [VS, mem_setOf_eq] at hq; rw [hq]
  obtain ⟨ψ, hψ⟩ := exists_rot_eq (hw.trans hv.symm)
  set r := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
  set K := 1 + (1 + 1) / Real.sin (th z)
  have hK : 0 < K := by have := sin_th_pos hz; positivity
  set δ := ε / (2 * K * (r + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hgB, hgD⟩ := Metric.dense_iff.1 (dense_angles hirr) ψ δ hδ
  have hg : dist g ψ < δ := Metric.mem_ball.1 hgB
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hgD
  obtain ⟨m, n, hmn⟩ := hgD
  obtain ⟨b, hbo, hbΦ⟩ := exists_orbit_rot hz p m
  refine ⟨b, hbo, ?_⟩
  have hrot : Phi z b = rotA g w := by
    rw [hbΦ, ← hmn, zsmul_eq_mul, zsmul_eq_mul, rotA_int_two_pi]
  have hgψ : |g - ψ| < δ := by rw [← Real.dist_eq]; exact hg
  obtain ⟨c1, c2⟩ := rotA_close g ψ w
  rw [hψ] at c1 c2
  rw [dist_comm, ← PhiInv_Phi hz b, ← PhiInv_Phi hz q]
  have hb1 : |(Phi z b).1 - v.1| ≤ δ * r := by
    rw [hrot]; calc _ ≤ |g - ψ| * r := c1
      _ ≤ δ * r := by gcongr
  have hb2 : |(Phi z b).2 - v.2| ≤ δ * r := by
    rw [hrot]; calc _ ≤ |g - ψ| * r := c2
      _ ≤ δ * r := by gcongr
  calc dist (PhiInv z (Phi z b)) (PhiInv z v) ≤ K * (δ * r) := PhiInv_close hz _ _ hb1 hb2
    _ < ε := by
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have : K * (δ * r) = ε * r / (2 * (r + 1)) := by
        simp only [δ]; field_simp
      rw [this, div_lt_iff₀ (by positivity)]
      nlinarith

/-- **BBH Lemma 4.1 a), no fundamental domain.** For `|z| < 2` with `arccos(z/2)/π` irrational and
`C > z²`, no non-empty open subset of `V(C)_z` meets each orbit of the restricted action in at most
one point. -/
theorem slice_no_fundamental_domain (hz : |z| < 2) (hirr : Irrational (th z / π)) {C : ℝ}
    (hC : z ^ 2 < C) :
    ¬ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (U ∩ VS C z).Nonempty ∧
      ∀ p q₁ q₂, q₁ ∈ U ∩ VS C z → q₂ ∈ U ∩ VS C z → SOrbit z p q₁ → SOrbit z p q₂ → q₁ = q₂ := by
  rintro ⟨U, hU, ⟨p, hpU, hpV⟩, huniq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  set w := Phi z p
  have hw : w.1 ^ 2 + w.2 ^ 2 = C - z ^ 2 := by
    rw [normsq_Phi hz]; simp only [VS, mem_setOf_eq] at hpV; rw [hpV]
  have hwpos : 0 < w.1 ^ 2 + w.2 ^ 2 := by rw [hw]; linarith
  set r := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
  set K := 1 + (1 + 1) / Real.sin (th z)
  have hK : 0 < K := by have := sin_th_pos hz; positivity
  set δ := min (ε / (2 * K * (r + 1))) π
  have hδ : 0 < δ := lt_min (by positivity) Real.pi_pos
  -- a small positive angle in the dense subgroup
  obtain ⟨g, hgI, hgD⟩ := (dense_angles hirr).inter_open_nonempty (Ioo 0 δ) isOpen_Ioo
    (nonempty_Ioo.2 hδ)
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hgD
  obtain ⟨m, n, hmn⟩ := hgD
  obtain ⟨b, hbo, hbΦ⟩ := exists_orbit_rot hz p m
  have hrot : Phi z b = rotA g w := by
    rw [hbΦ, ← hmn, zsmul_eq_mul, zsmul_eq_mul, rotA_int_two_pi]
  have hgpi : g ≤ π := le_trans hgI.2.le (min_le_right _ _)
  -- `b ≠ p`: a rotation by `g ∈ (0, π]` fixes no non-zero vector
  have hne : b ≠ p := by
    intro hbp
    rw [hbp] at hrot
    have hrot' : w = rotA g w := hrot
    have hcg : Real.cos g < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hgpi hgI.1
      rwa [Real.cos_zero] at this
    have e := congrArg Prod.fst hrot'
    have e' := congrArg Prod.snd hrot'
    simp only [rotA] at e e'
    have h0 : (1 - Real.cos g) * (w.1 ^ 2 + w.2 ^ 2) = 0 := by
      linear_combination w.1 * e + w.2 * e'
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  -- `b` is close to `p`
  have hbV : b ∈ VS C z := by
    simp only [VS, mem_setOf_eq] at hpV ⊢; rw [hbo.fz_eq, hpV]
  obtain ⟨c1, c2⟩ := rotA_close g 0 w
  rw [rotA_zero, sub_zero] at c1 c2
  have hg0 : |g| ≤ δ := by rw [abs_of_pos hgI.1]; exact hgI.2.le
  have hb1 : |(Phi z b).1 - w.1| ≤ δ * r := by
    rw [hrot]; calc _ ≤ |g| * r := c1
      _ ≤ δ * r := by gcongr
  have hb2 : |(Phi z b).2 - w.2| ≤ δ * r := by
    rw [hrot]; calc _ ≤ |g| * r := c2
      _ ≤ δ * r := by gcongr
  have hdist : dist b p < ε := by
    rw [← PhiInv_Phi hz b, ← PhiInv_Phi hz p]
    calc dist (PhiInv z (Phi z b)) (PhiInv z w) ≤ K * (δ * r) := PhiInv_close hz _ _ hb1 hb2
      _ ≤ K * (ε / (2 * K * (r + 1)) * r) := by
          have hr : 0 ≤ r := Real.sqrt_nonneg _
          gcongr; exact min_le_left _ _
      _ < ε := by
          have hr : 0 ≤ r := Real.sqrt_nonneg _
          have : K * (ε / (2 * K * (r + 1)) * r) = ε * r / (2 * (r + 1)) := by field_simp
          rw [this, div_lt_iff₀ (by positivity)]
          nlinarith
  exact hne (huniq p b p ⟨hball (Metric.mem_ball.2 hdist), hbV⟩ ⟨hpU, hpV⟩ hbo
    Relation.ReflTransGen.refl)

end QuiverMutation.BBH
