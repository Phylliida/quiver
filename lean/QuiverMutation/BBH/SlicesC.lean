import QuiverMutation.BBH.Slices

/-!
# Beineke–Brüstle–Hille, Lemma 4.1 c): `|z| > 2`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Lemma 4.1 c):
"If `|z| > 2` then `V(C)_z` is a hyperbola for `C ≠ z²` ... For `C < z²` one component of `V(C)_z` is
contained in `ℝ²_{>0}`, the other one in `ℝ²_{<0}`. It turns out that each orbit is unbounded in this
case. For the restricted action we have a fundamental domain."

* `slice_orbit_unbounded` — for `|z| > 2` the orbit of every point `≠ 0` is unbounded (`a = λy − x`,
  `b = x − y/λ` are eigen-coordinates of `R = m₂m₁` with eigenvalues `λ², λ⁻²`, `λ² ≠ 1`).
* **`bbh_lemma_4_1c_components`** — for `z > 2`, `C < z²`: `V(C)_z = A₊ ∪ A₋` with
  `A₊ = V(C)_z ∩ ℝ²_{>0}`, `A₋ = V(C)_z ∩ ℝ²_{<0}` the two connected components (both non-empty).
* **`bbh_lemma_4_1c_fd`** — for `z > 2`, `C < z²`: the "chamber"
  `D = {x > 0, 2x ≤ zy, 2y ≤ zx} ∪ {x < 0, zy ≤ 2x, zx ≤ 2y}` meets every orbit in `V(C)_z` in exactly
  one point (a strict fundamental domain).
-/

namespace QuiverMutation.BBH

open Set Filter Topology

/-! ### Eigen-coordinates and unbounded orbits -/

/-- `R = m₂ ∘ m₁`. -/
def Rf (z : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := m2 z (m1 z p)
/-- `R⁻¹ = m₁ ∘ m₂`. -/
def Ri (z : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := m1 z (m2 z p)

lemma sorbit_Rf_iter (z : ℝ) (p : ℝ × ℝ) (n : ℕ) : SOrbit z p ((Rf z)^[n] p) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.tail (Or.inl rfl)).tail (Or.inr rfl)

lemma sorbit_Ri_iter (z : ℝ) (p : ℝ × ℝ) (n : ℕ) : SOrbit z p ((Ri z)^[n] p) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)

/-- Eigen-coordinate `a = λy − x`. -/
def ea (L : ℝ) (p : ℝ × ℝ) : ℝ := L * p.2 - p.1
/-- Eigen-coordinate `b = x − y/λ`. -/
noncomputable def eb (L : ℝ) (p : ℝ × ℝ) : ℝ := p.1 - p.2 / L

lemma ea_Rf {z L : ℝ} (hL : L ≠ 0) (hz : L + L⁻¹ = z) (p : ℝ × ℝ) :
    ea L (Rf z p) = L ^ 2 * ea L p := by
  subst hz; simp only [ea, Rf, m1, m2]; field_simp; ring

lemma eb_Ri {z L : ℝ} (hL : L ≠ 0) (hz : L + L⁻¹ = z) (p : ℝ × ℝ) :
    eb L (Ri z p) = L ^ 2 * eb L p := by
  subst hz; simp only [eb, Ri, m1, m2]; field_simp; ring

lemma ea_Ri {z L : ℝ} (hL : L ≠ 0) (hz : L + L⁻¹ = z) (p : ℝ × ℝ) :
    ea L (Ri z p) = (L⁻¹) ^ 2 * ea L p := by
  subst hz; simp only [ea, Ri, m1, m2]; field_simp; ring

lemma eb_Rf {z L : ℝ} (hL : L ≠ 0) (hz : L + L⁻¹ = z) (p : ℝ × ℝ) :
    eb L (Rf z p) = (L⁻¹) ^ 2 * eb L p := by
  subst hz; simp only [eb, Rf, m1, m2]; field_simp; ring

lemma abs_ea_le (L : ℝ) (p : ℝ × ℝ) : |ea L p| ≤ (|L| + 1) * ‖p‖ := by
  have h1 : |p.1| ≤ ‖p‖ := by have := norm_fst_le p; rwa [Real.norm_eq_abs] at this
  have h2 : |p.2| ≤ ‖p‖ := by have := norm_snd_le p; rwa [Real.norm_eq_abs] at this
  unfold ea
  calc |L * p.2 - p.1| ≤ |L * p.2| + |p.1| := abs_sub _ _
    _ = |L| * |p.2| + |p.1| := by rw [abs_mul]
    _ ≤ |L| * ‖p‖ + ‖p‖ := by gcongr
    _ = (|L| + 1) * ‖p‖ := by ring

lemma abs_eb_le {L : ℝ} (p : ℝ × ℝ) : |eb L p| ≤ (|L⁻¹| + 1) * ‖p‖ := by
  have h1 : |p.1| ≤ ‖p‖ := by have := norm_fst_le p; rwa [Real.norm_eq_abs] at this
  have h2 : |p.2| ≤ ‖p‖ := by have := norm_snd_le p; rwa [Real.norm_eq_abs] at this
  unfold eb
  calc |p.1 - p.2 / L| ≤ |p.1| + |p.2 / L| := abs_sub _ _
    _ = |p.1| + |L⁻¹| * |p.2| := by rw [div_eq_inv_mul, abs_mul]
    _ ≤ ‖p‖ + |L⁻¹| * ‖p‖ := by gcongr
    _ = (|L⁻¹| + 1) * ‖p‖ := by ring

/-- A coordinate functional growing geometrically along an orbit forces unboundedness. -/
lemma unbounded_of_growth {S : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {K μ c : ℝ} (hK : 0 ≤ K)
    (hg : ∀ q, |g q| ≤ K * ‖q‖) (hμ : 1 < μ) (hc : c ≠ 0) (seq : ℕ → ℝ × ℝ) (hseq : ∀ n, seq n ∈ S)
    (hgrow : ∀ n, |g (seq n)| = μ ^ n * |c|) : ¬ Bornology.IsBounded S := by
  intro hb
  obtain ⟨B, hB⟩ := hb.subset_closedBall 0
  have hcpos : 0 < |c| := abs_pos.2 hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((K * B + 1) / |c|) hμ
  have h1 := hB (hseq n)
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 := hg (seq n)
  rw [hgrow n] at h2
  rw [div_lt_iff₀ hcpos] at hn
  have : K * ‖seq n‖ ≤ K * B := mul_le_mul_of_nonneg_left h1 hK
  linarith

lemma lam_sq_ne_one {z : ℝ} (hz : 2 < |z|) : lam z ^ 2 ≠ 1 := by
  obtain ⟨hne, hsum⟩ := lam_spec hz
  have hz2 : 4 < z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  generalize lam z = L at hne hsum ⊢
  intro h
  have h' : L⁻¹ = L := inv_eq_of_mul_eq_one_right (show L * L = 1 by rw [← sq]; exact h)
  rw [h'] at hsum
  have : z ^ 2 = 4 * L ^ 2 := by rw [← hsum]; ring
  rw [h] at this; linarith

/-- **Lemma 4.1 c), unbounded orbits.** For `|z| > 2`, the orbit of every point `p ≠ 0` under the
restricted action is unbounded. (In particular every orbit in `V(C)_z`, `C ≠ z²`, is unbounded.) -/
theorem slice_orbit_unbounded {z : ℝ} (hz : 2 < |z|) {p : ℝ × ℝ} (hp : p ≠ 0) :
    ¬ Bornology.IsBounded {q | SOrbit z p q} := by
  obtain ⟨hL, hsum⟩ := lam_spec hz
  set L := lam z with hLdef
  have hL2 := lam_sq_ne_one hz
  rw [← hLdef] at hL2
  -- `a` and `b` do not both vanish
  have hab : ea L p ≠ 0 ∨ eb L p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    simp only [ea, eb] at ha hb
    apply hp
    have hy : p.2 * (L - L⁻¹) = 0 := by
      have : p.2 / L = p.2 * L⁻¹ := div_eq_mul_inv _ _
      rw [this] at hb; linarith
    have hLL : L - L⁻¹ ≠ 0 := by
      intro h0
      have : L * L = 1 := by
        have := congrArg (· * L) h0; simp only [sub_mul, zero_mul, inv_mul_cancel₀ hL] at this
        linarith
      exact hL2 (by rw [sq]; exact this)
    have hy0 : p.2 = 0 := (mul_eq_zero.1 hy).resolve_right hLL
    have hx0 : p.1 = 0 := by rw [hy0] at ha; linarith
    ext <;> simp [hx0, hy0]
  have hK1 : 0 ≤ |L| + 1 := by positivity
  have hK2 : 0 ≤ |L⁻¹| + 1 := by positivity
  rcases lt_or_gt_of_ne hL2 with hlt | hgt
  · -- `L² < 1`: `(L⁻¹)² > 1`
    have hμ : 1 < (L⁻¹) ^ 2 := by
      rw [inv_pow]; exact one_lt_inv_iff₀.2 ⟨by positivity, hlt⟩
    rcases hab with ha | hb
    · refine unbounded_of_growth hK1 (abs_ea_le L) hμ ha (fun n => (Ri z)^[n] p)
        (fun n => sorbit_Ri_iter z p n) (fun n => ?_)
      induction n with
      | zero => simp
      | succ n ih =>
        dsimp only at ih ⊢
        rw [Function.iterate_succ_apply', ea_Ri hL hsum, abs_mul, ih]
        rw [abs_of_pos (by positivity : (0 : ℝ) < (L⁻¹) ^ 2)]; ring
    · refine unbounded_of_growth hK2 abs_eb_le hμ hb (fun n => (Rf z)^[n] p)
        (fun n => sorbit_Rf_iter z p n) (fun n => ?_)
      induction n with
      | zero => simp
      | succ n ih =>
        dsimp only at ih ⊢
        rw [Function.iterate_succ_apply', eb_Rf hL hsum, abs_mul, ih]
        rw [abs_of_pos (by positivity : (0 : ℝ) < (L⁻¹) ^ 2)]; ring
  · rcases hab with ha | hb
    · refine unbounded_of_growth hK1 (abs_ea_le L) hgt ha (fun n => (Rf z)^[n] p)
        (fun n => sorbit_Rf_iter z p n) (fun n => ?_)
      induction n with
      | zero => simp
      | succ n ih =>
        dsimp only at ih ⊢
        rw [Function.iterate_succ_apply', ea_Rf hL hsum, abs_mul, ih]
        rw [abs_of_pos (by positivity : (0 : ℝ) < L ^ 2)]; ring
    · refine unbounded_of_growth hK2 abs_eb_le hgt hb (fun n => (Ri z)^[n] p)
        (fun n => sorbit_Ri_iter z p n) (fun n => ?_)
      induction n with
      | zero => simp
      | succ n ih =>
        dsimp only at ih ⊢
        rw [Function.iterate_succ_apply', eb_Ri hL hsum, abs_mul, ih]
        rw [abs_of_pos (by positivity : (0 : ℝ) < L ^ 2)]; ring

/-! ### `z > 2`, `C < z²`: the two components -/

lemma lam_gt_one {z : ℝ} (hz : 2 < z) : 1 < lam z := by
  have h4 : 0 ≤ z ^ 2 - 4 := by nlinarith
  have := Real.sqrt_nonneg (z ^ 2 - 4)
  unfold lam; linarith

/-- The positive part `A₊`. -/
def Apos (C z : ℝ) : Set (ℝ × ℝ) := VS C z ∩ {p | 0 < p.1 ∧ 0 < p.2}
/-- The negative part `A₋`. -/
def Aneg (C z : ℝ) : Set (ℝ × ℝ) := VS C z ∩ {p | p.1 < 0 ∧ p.2 < 0}

lemma slice_signs {z C : ℝ} (hz : 2 < z) (hC : C < z ^ 2) {p : ℝ × ℝ} (hp : p ∈ VS C z) :
    (0 < p.1 ∧ 0 < p.2) ∨ (p.1 < 0 ∧ p.2 < 0) := by
  simp only [VS, mem_setOf_eq, fz] at hp
  have hxy : 0 < p.1 * p.2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hxy with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma fz_neg (z : ℝ) (p : ℝ × ℝ) : fz z (-p) = fz z p := by
  simp [fz]

/-- The parametrization of `A₊`: `(a, b) = (√K eˢ, √K e⁻ˢ)`, `K = z² − C`. -/
noncomputable def gpos (C z : ℝ) (s : ℝ) : ℝ × ℝ :=
  let L := lam z
  let a := Real.sqrt (z ^ 2 - C) * Real.exp s
  let b := Real.sqrt (z ^ 2 - C) * Real.exp (-s)
  let y := (a + b) / (L - L⁻¹)
  (b + y / L, y)

lemma Apos_eq_range {z C : ℝ} (hz : 2 < z) (hC : C < z ^ 2) : Apos C z = range (gpos C z) := by
  obtain ⟨hL, hsum⟩ := lam_spec (show 2 < |z| by rw [abs_of_pos (by linarith)]; exact hz)
  have hL1 := lam_gt_one hz
  set L := lam z with hLd
  have hLL : 0 < L - L⁻¹ := by
    have : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
    linarith
  set K := z ^ 2 - C with hK
  have hKp : 0 < K := by linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKp
  have hsK2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hKp.le
  have hLpos : 0 < L := by linarith
  -- the key identity `(x − λy)(x − y/λ) = x² + y² − zxy`
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - C = -(L * y - x) * (x - y / L) + K := by
    intro x y; rw [hK, ← hsum]; field_simp; ring
  ext ⟨x, y⟩
  simp only [Apos, VS, mem_inter_iff, mem_setOf_eq, mem_range, fz]
  constructor
  · rintro ⟨hp, hx, hy⟩
    have hab : (L * y - x) * (x - y / L) = K := by have := key x y; linarith
    have hsum' : (L * y - x) + (x - y / L) = y * (L - L⁻¹) := by field_simp; ring
    have ha : 0 < L * y - x := by
      by_contra h; push Not at h
      have hb : 0 < x - y / L := by
        have : 0 < y * (L - L⁻¹) := mul_pos hy hLL
        nlinarith
      nlinarith
    have hb : 0 < x - y / L := by
      by_contra h; push Not at h; nlinarith
    refine ⟨Real.log ((L * y - x) / Real.sqrt K), ?_⟩
    have e1 : Real.sqrt K * Real.exp (Real.log ((L * y - x) / Real.sqrt K)) = L * y - x := by
      rw [Real.exp_log (div_pos ha hsK)]; field_simp
    have e2 : Real.sqrt K * Real.exp (-Real.log ((L * y - x) / Real.sqrt K)) = x - y / L := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hsK), inv_div]
      rw [show Real.sqrt K * (Real.sqrt K / (L * y - x)) = Real.sqrt K ^ 2 / (L * y - x) by ring,
        hsK2, ← hab]
      field_simp
    simp only [gpos, ← hLd, ← hK, e1, e2]
    have ey : (L * y - x + (x - y / L)) / (L - L⁻¹) = y := by
      rw [hsum', mul_div_assoc, div_self hLL.ne', mul_one]
    rw [ey]; simp only [Prod.mk.injEq, and_true]; field_simp; ring
  · rintro ⟨s, hs⟩
    simp only [gpos, ← hLd, ← hK] at hs
    have hea : 0 < Real.exp s := Real.exp_pos s
    have heb : 0 < Real.exp (-s) := Real.exp_pos (-s)
    set a := Real.sqrt K * Real.exp s with ha
    set b := Real.sqrt K * Real.exp (-s) with hb
    have hab : a * b = K := by
      rw [ha, hb]
      have : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [hsK2]
    have hapos : 0 < a := mul_pos hsK hea
    have hbpos : 0 < b := mul_pos hsK heb
    rw [Prod.mk.injEq] at hs
    obtain ⟨hx, hy⟩ := hs
    have hyv : y = (a + b) / (L - L⁻¹) := hy.symm
    have hxv : x = b + y / L := by rw [← hx, hyv]
    have hypos : 0 < y := by rw [hyv]; positivity
    refine ⟨?_, by rw [hxv]; positivity, hypos⟩
    have hy' : y * (L - L⁻¹) = a + b := by rw [hyv, div_mul_cancel₀ _ hLL.ne']
    have e1 : L * y - x = a := by
      rw [hxv, div_eq_mul_inv]; linear_combination hy'
    have e2 : x - y / L = b := by rw [hxv]; ring
    have := key x y; rw [e1, e2] at this; linarith [hab]

/-- **Lemma 4.1 c), components.** For `z > 2` and `C < z²`, `V(C)_z` is the disjoint union of
`A₊ = V(C)_z ∩ ℝ²_{>0}` and `A₋ = V(C)_z ∩ ℝ²_{<0}`, both non-empty, and these are the connected
components of `V(C)_z`. -/
theorem bbh_lemma_4_1c_components {z C : ℝ} (hz : 2 < z) (hC : C < z ^ 2) :
    VS C z = Apos C z ∪ Aneg C z ∧ (Apos C z).Nonempty ∧ (Aneg C z).Nonempty ∧
    (∀ p ∈ Apos C z, connectedComponentIn (VS C z) p = Apos C z) ∧
    (∀ p ∈ Aneg C z, connectedComponentIn (VS C z) p = Aneg C z) := by
  have hrange := Apos_eq_range hz hC
  have hcont : Continuous (gpos C z) := by
    unfold gpos
    have hLL : lam z - (lam z)⁻¹ ≠ 0 := by
      have hL1 := lam_gt_one hz
      have : (lam z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
      linarith
    have hL0 : lam z ≠ 0 := by have := lam_gt_one hz; linarith
    fun_prop (disch := assumption)
  have hpc : IsPreconnected (Apos C z) := by rw [hrange]; exact isPreconnected_range hcont
  have hneg_eq : Aneg C z = (fun p : ℝ × ℝ => -p) '' Apos C z := by
    ext p
    simp only [Aneg, Apos, VS, mem_inter_iff, mem_setOf_eq, mem_image]
    constructor
    · rintro ⟨hp, h1, h2⟩
      exact ⟨-p, ⟨by rw [fz_neg]; exact hp, by simp; linarith, by simp; linarith⟩, by simp⟩
    · rintro ⟨q, ⟨hq, h1, h2⟩, rfl⟩
      exact ⟨by rw [fz_neg]; exact hq, by simp; linarith, by simp; linarith⟩
  have hnc : IsPreconnected (Aneg C z) := by
    rw [hneg_eq]; exact hpc.image _ continuous_neg.continuousOn
  have hne : (Apos C z).Nonempty := by rw [hrange]; exact range_nonempty _
  have hnne : (Aneg C z).Nonempty := by rw [hneg_eq]; exact hne.image _
  have hunion : VS C z = Apos C z ∪ Aneg C z := by
    ext p
    simp only [Apos, Aneg, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hp; rcases slice_signs hz hC hp with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
  -- components via the open half-planes `x > 0`, `x < 0`
  have hU : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hW : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
  have hcomp : ∀ p ∈ VS C z, ∀ q ∈ connectedComponentIn (VS C z) p, (0 < p.1 ↔ 0 < q.1) := by
    intro p hp q hq
    have hK := isPreconnected_connectedComponentIn (F := VS C z) (x := p)
    have hKV : connectedComponentIn (VS C z) p ⊆ VS C z := connectedComponentIn_subset _ _
    have hcov : connectedComponentIn (VS C z) p ⊆ {q | 0 < q.1} ∪ {q | q.1 < 0} := by
      intro r hr
      rcases slice_signs hz hC (hKV hr) with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hpK : p ∈ connectedComponentIn (VS C z) p := mem_connectedComponentIn hp
    have hdisj : ∀ r : ℝ × ℝ, ¬ (0 < r.1 ∧ r.1 < 0) := fun r h => by linarith [h.1, h.2]
    constructor
    · intro hp1
      by_contra hq1
      have hq1' : q.1 < 0 := by
        rcases slice_signs hz hC (hKV hq) with h | h
        · exact absurd h.1 hq1
        · exact h.1
      obtain ⟨r, -, hr⟩ := hK _ _ hU hW hcov ⟨p, hpK, hp1⟩ ⟨q, hq, hq1'⟩
      exact hdisj r hr
    · intro hq1
      by_contra hp1
      have hp1' : p.1 < 0 := by
        rcases slice_signs hz hC hp with h | h
        · exact absurd h.1 hp1
        · exact h.1
      obtain ⟨r, -, hr⟩ := hK _ _ hU hW hcov ⟨q, hq, hq1⟩ ⟨p, hpK, hp1'⟩
      exact hdisj r hr
  refine ⟨hunion, hne, hnne, fun p hp => ?_, fun p hp => ?_⟩
  · apply subset_antisymm _ (hpc.subset_connectedComponentIn hp inter_subset_left)
    intro q hq
    have hqV : q ∈ VS C z := connectedComponentIn_subset _ _ hq
    have hq1 := (hcomp p hp.1 q hq).1 hp.2.1
    rcases slice_signs hz hC hqV with h | h
    · exact ⟨hqV, h⟩
    · linarith [h.1]
  · apply subset_antisymm _ (hnc.subset_connectedComponentIn hp inter_subset_left)
    intro q hq
    have hqV : q ∈ VS C z := connectedComponentIn_subset _ _ hq
    have hq1 : ¬ 0 < q.1 := fun h => by
      have := (hcomp p hp.1 q hq).2 h; linarith [hp.2.1]
    rcases slice_signs hz hC hqV with h | h
    · exact absurd h.1 hq1
    · exact ⟨hqV, h⟩

end QuiverMutation.BBH
