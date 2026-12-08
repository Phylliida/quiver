import QuiverMutation.PolyArea.Basic

/-!
# The area form is negative semidefinite on a hyperplane of the kernel

Source: `prover-logs/improved-gadget-3.txt` §3, Theorem 2 (lines 9126–9192): `Q_P` is positive definite
on a subspace of codimension at most one of `ker P`. The source proves `A_P ≤ 0` on a hyperplane via the
planar Brunn–Minkowski inequality. We give a self-contained elementary proof instead ("corner cutting"):

`negSD z S`: for every finite set `S` of indices there is a linear functional `φ` such that `A(u) ≤ 0`
for every kernel vector `u` supported in `S` with `φ u = 0`.

Induction on `|S|`; in each step a vector `e` is split off with `A(e) ≤ 0` and `e` `A`-orthogonal to the
kernel vectors with `u_m = 0` (`negSD_of_split`):
* a zero vector `z_m = 0` (`e = δ_m`);
* two vectors in the same direction (`e` their relation);
* a *corner*: three angularly consecutive vectors `z_a, z_m, z_c` with `arg z_c − arg z_a < π`
  (`e` = the three-term relation, `A(e) = −det(z_a,z_m) det(z_m,z_c) det(z_a,z_c) < 0`).
At least five pairwise non-parallel directions always contain a corner; four or fewer are handled directly.
-/

namespace QuiverMutation.PolyArea

open Complex Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bilinearity -/

omit [DecidableEq ι] in
lemma polyAbil_add_left (z : ι → ℂ) (x x' y : ι → ℝ) :
    polyAbil z (x + x') y = polyAbil z x y + polyAbil z x' y := by
  unfold polyAbil; rw [← Finset.sum_add_distrib]; congr 1; ext i
  rw [← Finset.sum_add_distrib]; congr 1; ext j; simp only [Pi.add_apply]; ring

omit [DecidableEq ι] in
lemma polyAbil_add_right (z : ι → ℂ) (x y y' : ι → ℝ) :
    polyAbil z x (y + y') = polyAbil z x y + polyAbil z x y' := by
  unfold polyAbil; rw [← Finset.sum_add_distrib]; congr 1; ext i
  rw [← Finset.sum_add_distrib]; congr 1; ext j; simp only [Pi.add_apply]; ring

omit [DecidableEq ι] in
lemma polyAbil_smul_left (z : ι → ℂ) (c : ℝ) (x y : ι → ℝ) :
    polyAbil z (c • x) y = c * polyAbil z x y := by
  unfold polyAbil; rw [Finset.mul_sum]; congr 1; ext i
  rw [Finset.mul_sum]; congr 1; ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq ι] in
lemma polyAbil_smul_right (z : ι → ℂ) (c : ℝ) (x y : ι → ℝ) :
    polyAbil z x (c • y) = c * polyAbil z x y := by
  unfold polyAbil; rw [Finset.mul_sum]; congr 1; ext i
  rw [Finset.mul_sum]; congr 1; ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq ι] in
lemma polyAbil_sub_left (z : ι → ℂ) (x x' y : ι → ℝ) :
    polyAbil z (x - x') y = polyAbil z x y - polyAbil z x' y := by
  rw [sub_eq_add_neg, polyAbil_add_left, show -x' = (-1 : ℝ) • x' by simp, polyAbil_smul_left]; ring

omit [DecidableEq ι] in
lemma polyAbil_sub_right (z : ι → ℂ) (x y y' : ι → ℝ) :
    polyAbil z x (y - y') = polyAbil z x y - polyAbil z x y' := by
  rw [sub_eq_add_neg, polyAbil_add_right, show -y' = (-1 : ℝ) • y' by simp, polyAbil_smul_right]; ring

omit [DecidableEq ι] in
lemma polyA_add_smul (z : ι → ℂ) (x e : ι → ℝ) (t : ℝ) :
    polyA z (x + t • e) = polyA z x + t * (polyAbil z x e + polyAbil z e x) + t ^ 2 * polyA z e := by
  unfold polyA
  rw [polyAbil_add_left, polyAbil_add_right, polyAbil_add_right, polyAbil_smul_left,
    polyAbil_smul_left, polyAbil_smul_right, polyAbil_smul_right]
  ring

lemma polyAbil_single_left (z : ι → ℂ) (x : ι) (y : ι → ℝ) :
    polyAbil z (Pi.single x 1) y = ∑ j, ang z x j * pdet (z x) (z j) * y j := by
  unfold polyAbil
  rw [Finset.sum_eq_single x]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma polyAbil_single_right (z : ι → ℂ) (x : ι → ℝ) (y : ι) :
    polyAbil z x (Pi.single y 1) = ∑ i, ang z i y * pdet (z i) (z y) * x i := by
  unfold polyAbil
  congr 1; ext i
  rw [Finset.sum_eq_single y]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma polyAbil_single_single (z : ι → ℂ) (x y : ι) :
    polyAbil z (Pi.single x 1) (Pi.single y 1) = ang z x y * pdet (z x) (z y) := by
  rw [polyAbil_single_left, Finset.sum_eq_single y]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-! ### Kernel vectors supported on a set; the statement -/

/-- Kernel vectors (of the determinant matrix) supported in `S`. -/
def KS (z : ι → ℂ) (S : Finset ι) (u : ι → ℝ) : Prop := (∀ i, i ∉ S → u i = 0) ∧ IsKerZ z u

/-- `A ≤ 0` on a hyperplane of the kernel vectors supported in `S`. -/
def NegSD (z : ι → ℂ) (S : Finset ι) : Prop :=
  ∃ φ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ u, KS z S u → φ u = 0 → polyA z u ≤ 0

/-- **Splitting step.** If `e` is a kernel vector supported in `S` with `e_m ≠ 0`, `A(e) ≤ 0`, and
`e` is `A`-orthogonal to all kernel vectors supported in `S \ {m}`, then the statement for `S \ {m}`
implies the statement for `S`. -/
theorem negSD_of_split (z : ι → ℂ) (S : Finset ι) (m : ι) (e : ι → ℝ) (he : KS z S e)
    (hem : e m ≠ 0) (hAe : polyA z e ≤ 0)
    (horth : ∀ u, KS z (S.erase m) u → polyAbil z u e + polyAbil z e u = 0)
    (h : NegSD z (S.erase m)) : NegSD z S := by
  obtain ⟨φ', hφ'⟩ := h
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.id - (e m)⁻¹ • (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) m).smulRight e
  have hL : ∀ u, L u = u - (u m / e m) • e := by
    intro u; ext i
    simp [L, div_eq_inv_mul]; ring
  refine ⟨φ'.comp L, ?_⟩
  intro u hu hφ
  set t := u m / e m with ht
  set u' := u - t • e with hu'
  have hKu' : KS z (S.erase m) u' := by
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [hu']; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases him : i = m
      · subst him; rw [ht]; field_simp; ring
      · have hiS : i ∉ S := fun h' => hi (Finset.mem_erase.mpr ⟨him, h'⟩)
        rw [hu.1 i hiS, he.1 i hiS]; ring
    · intro i
      have h1 := hu.2 i
      have h2 := he.2 i
      rw [hu']
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have : ∑ j, pdet (z i) (z j) * (u j - t * e j) =
          ∑ j, pdet (z i) (z j) * u j - t * ∑ j, pdet (z i) (z j) * e j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext j; ring
      rw [this, h1, h2]; ring
  have hφu' : φ' u' = 0 := by
    have := hφ; simp only [LinearMap.comp_apply, hL] at this; exact this
  have hA' := hφ' u' hKu' hφu'
  have hdecomp : u = u' + t • e := by rw [hu']; abel
  rw [hdecomp, polyA_add_smul, horth u' hKu']
  nlinarith [sq_nonneg t]

/-! ### Kernel rows -/

/-- For a kernel vector, `A(u, δ_x) + A(δ_x, u) = −2 h_x(u)` where
`h_x(u) = ∑_j [arg z_j < arg z_x] det(z_x, z_j) u_j` (= `det(z_x, p_x)`, `p_x` the polygon vertex before
the edge `x`). -/
lemma sym_single (z : ι → ℂ) (u : ι → ℝ) (x : ι) (hu : ∑ j, pdet (z x) (z j) * u j = 0) :
    polyAbil z u (Pi.single x 1) + polyAbil z (Pi.single x 1) u =
      -2 * ∑ j, ang z j x * pdet (z x) (z j) * u j := by
  rw [polyAbil_single_right, polyAbil_single_left, ← Finset.sum_add_distrib]
  have e : ∀ j, ang z j x * pdet (z j) (z x) * u j + ang z x j * pdet (z x) (z j) * u j =
      pdet (z x) (z j) * u j - 2 * (ang z j x * pdet (z x) (z j) * u j) := by
    intro j
    by_cases hb : pdet (z x) (z j) = 0
    · rw [pdet_swap (z x) (z j), hb]; ring
    · have := ang_add_ang_of_pdet_ne z hb
      rw [pdet_swap (z x) (z j)]
      have e' : ang z x j = 1 - ang z j x := by linarith
      rw [e']; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, hu, ← Finset.mul_sum]; ring

omit [Fintype ι] in
lemma mul_ite_eq (f : ι → ℝ) (a : ι) (c : ℝ) (j : ι) :
    f j * (if j = a then c else 0) = c * (if j = a then f a else 0) := by
  split_ifs with h
  · rw [h]; ring
  · ring

/-! ### Step 1: zero vectors -/

theorem negSD_zero (z : ι → ℂ) (S : Finset ι) (m : ι) (hm : m ∈ S) (hz : z m = 0)
    (h : NegSD z (S.erase m)) : NegSD z S := by
  apply negSD_of_split z S m (Pi.single m 1) _ (by simp) _ _ h
  · refine ⟨fun i hi => ?_, fun i => ?_⟩
    · have : i ≠ m := fun h' => hi (h' ▸ hm)
      simp [this]
    · rw [Finset.sum_eq_single m]
      · simp [hz]
      · intro j _ hj; simp [hj]
      · simp
  · unfold polyA; rw [polyAbil_single_single]; simp
  · intro u _
    rw [polyAbil_single_right, polyAbil_single_left]
    simp [hz]

/-! ### Step 2: two vectors in the same direction -/

theorem negSD_dup (z : ι → ℂ) (S : Finset ι) (m m' : ι) (hm : m ∈ S) (hm' : m' ∈ S)
    (hne : m ≠ m') (hz : z m ≠ 0) (hz' : z m' ≠ 0) (harg : arg (z m) = arg (z m'))
    (h : NegSD z (S.erase m)) : NegSD z S := by
  set t : ℝ := ‖z m'‖ / ‖z m‖ with ht
  have htz : z m' = (t : ℂ) * z m := by
    have := (arg_eq_arg_iff hz hz').mp harg
    rw [← this, ht]; push_cast; ring
  have htpos : 0 < t := div_pos (norm_pos_iff.mpr hz') (norm_pos_iff.mpr hz)
  -- pdet and ang transfer from `m` to `m'`
  have hdl : ∀ j, pdet (z m') (z j) = t * pdet (z m) (z j) := fun j => by
    rw [htz, pdet_ofReal_mul_left]
  have hdr : ∀ i, pdet (z i) (z m') = t * pdet (z i) (z m) := fun i => by
    rw [htz, pdet_ofReal_mul_right]
  have hal : ∀ j, ang z m' j = ang z m j := fun j => by simp only [ang, harg]
  have har : ∀ i, ang z i m' = ang z i m := fun i => by simp only [ang, harg]
  set e : ι → ℝ := (Pi.single m' (1 : ℝ) : ι → ℝ) - t • (Pi.single m (1 : ℝ) : ι → ℝ) with he
  have hem : e m = -t := by simp [he, hne]
  apply negSD_of_split z S m e _ (by rw [hem]; linarith) _ _ h
  · refine ⟨fun i hi => ?_, fun i => ?_⟩
    · have h1 : i ≠ m := fun h' => hi (h' ▸ hm)
      have h2 : i ≠ m' := fun h' => hi (h' ▸ hm')
      simp [he, h1, h2]
    · have : ∀ j, pdet (z i) (z j) * e j =
          (if j = m' then pdet (z i) (z m') else 0) - t * (if j = m then pdet (z i) (z m) else 0) := by
        intro j
        simp only [he, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases h1 : j = m' <;> by_cases h2 : j = m
        · exact absurd (h2.symm.trans h1) hne
        · subst h1; simp [h2]
        · subst h2; simp [h1]; ring
        · simp [h1, h2]
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hdr]
  · unfold polyA
    rw [he, polyAbil_sub_left, polyAbil_sub_right, polyAbil_sub_right, polyAbil_smul_left,
      polyAbil_smul_left, polyAbil_smul_right, polyAbil_smul_right, polyAbil_single_single,
      polyAbil_single_single, polyAbil_single_single, polyAbil_single_single,
      pdet_eq_zero_of_arg_eq harg, pdet_eq_zero_of_arg_eq harg.symm]
    simp
  · intro u _
    rw [he, polyAbil_sub_right, polyAbil_sub_left, polyAbil_smul_right, polyAbil_smul_left,
      polyAbil_single_right, polyAbil_single_right, polyAbil_single_left, polyAbil_single_left]
    simp_rw [hdl, hdr, hal, har]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _; ring

/-! ### Step 3: corners -/

/-- **Corner step.** `z_a, z_m, z_c` nonzero, angularly consecutive within `S`, with
`arg z_a < arg z_m < arg z_c` and `arg z_c − arg z_a < π`. -/
theorem negSD_corner (z : ι → ℂ) (S : Finset ι) (a m c : ι) (ha : a ∈ S) (hm : m ∈ S) (hc : c ∈ S)
    (hza : z a ≠ 0) (hzm : z m ≠ 0) (hzc : z c ≠ 0)
    (ham : arg (z a) < arg (z m)) (hmc : arg (z m) < arg (z c))
    (hac : arg (z c) - arg (z a) < Real.pi)
    (hcons : ∀ j ∈ S, arg (z a) < arg (z j) → arg (z j) < arg (z c) → j = m)
    (h : NegSD z (S.erase m)) : NegSD z S := by
  have bam : 0 < pdet (z a) (z m) := pdet_pos_of_arg_lt hza hzm ham (by linarith)
  have bmc : 0 < pdet (z m) (z c) := pdet_pos_of_arg_lt hzm hzc hmc (by linarith)
  have bac : 0 < pdet (z a) (z c) := pdet_pos_of_arg_lt hza hzc (by linarith) hac
  have hna : a ≠ m := fun h' => by rw [h'] at ham; exact lt_irrefl _ ham
  have hnc : c ≠ m := fun h' => by rw [h'] at hmc; exact lt_irrefl _ hmc
  have hnac : a ≠ c := fun h' => by rw [h'] at ham; linarith
  set α := -pdet (z m) (z c)
  set β := pdet (z a) (z c)
  set γ := -pdet (z a) (z m)
  set e : ι → ℝ := α • (Pi.single a (1 : ℝ) : ι → ℝ) + β • (Pi.single m (1 : ℝ) : ι → ℝ) +
    γ • (Pi.single c (1 : ℝ) : ι → ℝ) with he
  have hem : e m = β := by simp [he, hna.symm, hnc.symm]
  -- the three-term relation, pointwise in the second slot
  have hrel : ∀ j, α * pdet (z a) (z j) + β * pdet (z m) (z j) + γ * pdet (z c) (z j) = 0 := by
    intro j; simp only [α, β, γ, pdet]; ring
  have hang : ang z a m = 1 ∧ ang z m a = 0 ∧ ang z a c = 1 ∧ ang z c a = 0 ∧ ang z m c = 1 ∧
      ang z c m = 0 := by
    simp only [ang]
    refine ⟨if_pos ham, if_neg (not_lt.mpr ham.le), if_pos (by linarith),
      if_neg (not_lt.mpr (by linarith)), if_pos hmc, if_neg (not_lt.mpr hmc.le)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hang
  apply negSD_of_split z S m e _ (by rw [hem]; exact bac.ne') _ _ h
  · refine ⟨fun i hi => ?_, fun i => ?_⟩
    · have : i ≠ a ∧ i ≠ m ∧ i ≠ c :=
        ⟨fun h' => hi (h' ▸ ha), fun h' => hi (h' ▸ hm), fun h' => hi (h' ▸ hc)⟩
      simp [he, this.1, this.2.1, this.2.2]
    · have : ∀ j, pdet (z i) (z j) * e j = α * (if j = a then pdet (z i) (z a) else 0) +
          β * (if j = m then pdet (z i) (z m) else 0) + γ * (if j = c then pdet (z i) (z c) else 0) := by
        intro j
        simp only [he, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_one, mul_zero]
        have t : ∀ (x : ι) (r : ℝ), pdet (z i) (z j) * (r * if j = x then 1 else 0) =
            r * (if j = x then pdet (z i) (z x) else 0) := by
          intro x r; split_ifs with h
          · rw [h]; ring
          · ring
        rw [mul_add, mul_add, t a α, t m β, t c γ]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true, α, β, γ, pdet]; ring
  · -- `A(e) = −det(z_a,z_m) det(z_m,z_c) det(z_a,z_c)`
    have key : polyA z e = -(pdet (z a) (z m) * pdet (z m) (z c) * pdet (z a) (z c)) := by
      unfold polyA; rw [he]
      simp only [polyAbil_add_left, polyAbil_add_right, polyAbil_smul_left, polyAbil_smul_right,
        polyAbil_single_single, h1, h2, h3, h4, h5, h6, pdet_self, mul_zero, zero_mul]
      simp only [α, β, γ]; ring
    rw [key]; have := mul_pos (mul_pos bam bmc) bac; linarith
  · intro u hu
    have hum : u m = 0 := hu.1 m (by simp)
    have hsupp : ∀ j, j ∉ S → u j = 0 := fun j hj => hu.1 j (fun h' => hj (Finset.mem_of_mem_erase h'))
    -- the vertex `p_m`: angular predecessors of `a` and of `c` agree with those of `m`
    have hpc : ∀ j, ang z j c * u j = ang z j m * u j := by
      intro j
      by_cases hj : u j = 0
      · rw [hj]; ring
      have hjS : j ∈ S := by by_contra h'; exact hj (hsupp j h')
      have hjm : j ≠ m := fun h' => hj (h' ▸ hum)
      simp only [ang]
      by_cases h7 : arg (z j) < arg (z m)
      · rw [if_pos h7, if_pos (by linarith)]
      · rw [if_neg h7]
        have : ¬ arg (z j) < arg (z c) := fun h8 => hjm (hcons j hjS (by linarith) h8)
        rw [if_neg this]
    have hpa : ∀ j, ang z j a * pdet (z a) (z j) * u j = ang z j m * pdet (z a) (z j) * u j := by
      intro j
      by_cases hj : u j = 0
      · rw [hj]; ring
      have hjS : j ∈ S := by by_contra h'; exact hj (hsupp j h')
      have hjm : j ≠ m := fun h' => hj (h' ▸ hum)
      simp only [ang]
      by_cases h7 : arg (z j) < arg (z a)
      · rw [if_pos h7, if_pos (by linarith)]
      · rw [if_neg h7]
        rcases (not_lt.mp h7).lt_or_eq with h8 | h8
        · have : ¬ arg (z j) < arg (z m) := fun h9 => hjm (hcons j hjS h8 (by linarith))
          rw [if_neg this]
        · rw [pdet_eq_zero_of_arg_eq h8]; ring
    have hrow : ∀ x, ∑ j, pdet (z x) (z j) * u j = 0 := hu.2
    rw [he]
    simp only [polyAbil_add_left, polyAbil_add_right, polyAbil_smul_left, polyAbil_smul_right]
    have ha' := sym_single z u a (hrow a)
    have hm' := sym_single z u m (hrow m)
    have hc' := sym_single z u c (hrow c)
    have hsa : ∑ j, ang z j a * pdet (z a) (z j) * u j = ∑ j, ang z j m * pdet (z a) (z j) * u j :=
      Finset.sum_congr rfl (fun j _ => hpa j)
    have hsc : ∑ j, ang z j c * pdet (z c) (z j) * u j = ∑ j, ang z j m * pdet (z c) (z j) * u j := by
      apply Finset.sum_congr rfl; intro j _
      calc ang z j c * pdet (z c) (z j) * u j = pdet (z c) (z j) * (ang z j c * u j) := by ring
        _ = pdet (z c) (z j) * (ang z j m * u j) := by rw [hpc j]
        _ = ang z j m * pdet (z c) (z j) * u j := by ring
    have htot : α * ∑ j, ang z j m * pdet (z a) (z j) * u j +
        β * ∑ j, ang z j m * pdet (z m) (z j) * u j +
        γ * ∑ j, ang z j m * pdet (z c) (z j) * u j = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro j _
      have := hrel j
      linear_combination (ang z j m * u j) * this
    linear_combination α * ha' + β * hm' + γ * hc' - 2 * htot - 2 * α * hsa - 2 * γ * hsc

/-! ### Base cases -/

omit [DecidableEq ι] in
/-- A kernel vector supported on two indices has `A(u) = 0` (termwise). -/
lemma polyA_two_support (z : ι → ℂ) (u : ι → ℝ) (i j : ι)
    (hsupp : ∀ l, l ≠ i → l ≠ j → u l = 0) (hker : IsKerZ z u) : polyA z u = 0 := by
  classical
  unfold polyA polyAbil
  apply Finset.sum_eq_zero; intro x _
  apply Finset.sum_eq_zero; intro y _
  by_cases hx : u x = 0
  · rw [hx]; ring
  by_cases hy : u y = 0
  · rw [hy]; ring
  by_cases hxy : x = y
  · rw [hxy, pdet_self]; ring
  have hxij : x = i ∨ x = j := by
    by_contra h; push Not at h; exact hx (hsupp x h.1 h.2)
  have hyij : y = i ∨ y = j := by
    by_contra h; push Not at h; exact hy (hsupp y h.1 h.2)
  -- row `x` of the kernel equation has a single term
  have hrow : ∑ l, pdet (z x) (z l) * u l = pdet (z x) (z y) * u y := by
    rw [Finset.sum_eq_single y]
    · intro l _ hly
      by_cases hlx : l = x
      · rw [hlx, pdet_self]; ring
      · have : u l = 0 := by
          apply hsupp l
          · intro h; rcases hxij with h' | h' <;> rcases hyij with h'' | h''
            · exact hxy (h'.trans h''.symm)
            · exact hlx (h.trans h'.symm)
            · exact hly (h.trans h''.symm)
            · exact hxy (h'.trans h''.symm)
          · intro h; rcases hxij with h' | h' <;> rcases hyij with h'' | h''
            · exact hxy (h'.trans h''.symm)
            · exact hly (h.trans h''.symm)
            · exact hlx (h.trans h'.symm)
            · exact hxy (h'.trans h''.symm)
        rw [this]; ring
    · simp
  have := hker x
  rw [hrow] at this
  calc ang z x y * pdet (z x) (z y) * u x * u y = ang z x y * u x * (pdet (z x) (z y) * u y) := by
        ring
    _ = 0 := by rw [this]; ring

omit [DecidableEq ι] in
lemma sum_supp3 (F : ι → ℝ) (x y w : ι) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hF : ∀ l, l ≠ x → l ≠ y → l ≠ w → F l = 0) : ∑ l, F l = F x + F y + F w := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {x, y, w})]
  · rw [Finset.sum_insert (by simp [hxy, hxw]), Finset.sum_pair hyw]; ring
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hF l hl.1 hl.2.1 hl.2.2

/-- Four directions without an interior corner: a kernel vector with `u_y = 0`... (here supported on
`x, y, w` with `arg z_x < arg z_y < arg z_w`, `det(z_x,z_y) ≤ 0`, `det(z_x,z_w) < 0`, `det(z_y,z_w) > 0`)
has `A(u) ≤ 0`. -/
lemma polyA_three_support_nonpos (z : ι → ℂ) (u : ι → ℝ) (x y w : ι) (hxy : x ≠ y) (hxw : x ≠ w)
    (hyw : y ≠ w) (hsupp : ∀ l, l ≠ x → l ≠ y → l ≠ w → u l = 0) (hker : IsKerZ z u)
    (axy : arg (z x) < arg (z y)) (ayw : arg (z y) < arg (z w))
    (bxy : pdet (z x) (z y) ≤ 0) (bxw : pdet (z x) (z w) < 0) (byw : 0 < pdet (z y) (z w)) :
    polyA z u ≤ 0 := by
  have hA : polyA z u = pdet (z x) (z y) * u x * u y + pdet (z x) (z w) * u x * u w +
      pdet (z y) (z w) * u y * u w := by
    unfold polyA polyAbil
    have inner : ∀ p, ∑ q, ang z p q * pdet (z p) (z q) * u p * u q =
        ang z p x * pdet (z p) (z x) * u p * u x + ang z p y * pdet (z p) (z y) * u p * u y +
          ang z p w * pdet (z p) (z w) * u p * u w := by
      intro p
      apply sum_supp3 _ x y w hxy hxw hyw
      intro l h1 h2 h3; rw [hsupp l h1 h2 h3]; ring
    simp_rw [inner]
    rw [sum_supp3 _ x y w hxy hxw hyw]
    · have a1 : ang z x y = 1 := if_pos axy
      have a2 : ang z y x = 0 := if_neg (not_lt.mpr axy.le)
      have a3 : ang z x w = 1 := if_pos (axy.trans ayw)
      have a4 : ang z w x = 0 := if_neg (not_lt.mpr (axy.trans ayw).le)
      have a5 : ang z y w = 1 := if_pos ayw
      have a6 : ang z w y = 0 := if_neg (not_lt.mpr ayw.le)
      simp only [a1, a2, a3, a4, a5, a6, pdet_self]; ring
    · intro l h1 h2 h3; rw [hsupp l h1 h2 h3]; ring
  -- row `w` of the kernel equation
  have hrow : pdet (z w) (z x) * u x + pdet (z w) (z y) * u y = 0 := by
    have := hker w
    rw [sum_supp3 _ x y w hxy hxw hyw (fun l h1 h2 h3 => by rw [hsupp l h1 h2 h3]; ring),
      pdet_self] at this
    linarith
  rw [pdet_swap (z x) (z w), pdet_swap (z y) (z w)] at hrow
  -- `A(u) · det(z_x, z_w) = −det(z_x,z_y) det(z_y,z_w) u_y² ≥ 0`
  have key : polyA z u * pdet (z x) (z w) = -(pdet (z x) (z y) * pdet (z y) (z w) * u y ^ 2) := by
    rw [hA]
    have e : pdet (z x) (z w) * u x = -(pdet (z y) (z w) * u y) := by linarith
    linear_combination (pdet (z x) (z y) * u y + pdet (z x) (z w) * u w) * e
  have hnn : 0 ≤ -(pdet (z x) (z y) * pdet (z y) (z w) * u y ^ 2) := by
    have := mul_nonneg (mul_nonneg (neg_nonneg.mpr bxy) byw.le) (sq_nonneg (u y))
    linarith
  by_contra hpos; push Not at hpos
  have : polyA z u * pdet (z x) (z w) < 0 := mul_neg_of_pos_of_neg hpos bxw
  linarith

omit [Fintype ι] in
lemma exists_sub_pair (T : Finset ι) (hT : T.card ≤ 2) (s0 : ι) : ∃ i j : ι, T ⊆ {i, j} := by
  classical
  rcases Nat.lt_or_ge T.card 2 with h | h
  · rcases Nat.lt_or_ge T.card 1 with h' | h'
    · have : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨s0, s0, by simp [this]⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
      exact ⟨a, a, by simp [ha]⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
    exact ⟨a, b, by simp [hab]⟩

/-! ### Angular enumeration -/

omit [Fintype ι] [DecidableEq ι] in
lemma exists_enum (z : ι → ℂ) (S : Finset ι) (hinj : Set.InjOn (fun j => arg (z j)) S) :
    ∃ s : Fin S.card → ι, (∀ r, s r ∈ S) ∧ StrictMono (fun r => arg (z (s r))) ∧
      ∀ j ∈ S, ∃ r, s r = j := by
  classical
  set T := S.image (fun j => arg (z j)) with hT
  have hcard : T.card = S.card := Finset.card_image_of_injOn hinj
  set g := T.orderEmbOfFin hcard
  have hmem : ∀ r, ∃ j ∈ S, arg (z j) = g r := by
    intro r
    have := T.orderEmbOfFin_mem hcard r
    exact Finset.mem_image.mp this
  choose s hsS hs using hmem
  refine ⟨s, hsS, ?_, ?_⟩
  · intro r r' h
    simp only [hs]
    exact g.strictMono h
  · intro j hj
    have hjT : arg (z j) ∈ (T : Set ℝ) := by
      rw [hT, Finset.coe_image]; exact ⟨j, hj, rfl⟩
    rw [← Finset.range_orderEmbOfFin T hcard] at hjT
    obtain ⟨r, hr⟩ := hjT
    exact ⟨r, hinj (hsS r) hj (by simp only [hs]; exact hr)⟩

/-! ### The induction -/

/-- **`A ≤ 0` on a hyperplane** of the kernel vectors supported in any finite index set `S`
(replaces the Brunn–Minkowski argument of the source, Theorem 2). -/
theorem negSD_all (z : ι → ℂ) (S : Finset ι) : NegSD z S := by
  induction S using Finset.strongInduction with
  | H S ih =>
  by_cases h0 : ∃ m ∈ S, z m = 0
  · obtain ⟨m, hm, hz⟩ := h0
    exact negSD_zero z S m hm hz (ih _ (Finset.erase_ssubset hm))
  push Not at h0
  by_cases h1 : ∃ m ∈ S, ∃ m' ∈ S, m ≠ m' ∧ arg (z m) = arg (z m')
  · obtain ⟨m, hm, m', hm', hne, harg⟩ := h1
    exact negSD_dup z S m m' hm hm' hne (h0 m hm) (h0 m' hm') harg (ih _ (Finset.erase_ssubset hm))
  push Not at h1
  have hinj : Set.InjOn (fun j => arg (z j)) S := by
    intro m hm m' hm' h
    by_contra hne; exact h1 m hm m' hm' hne h
  obtain ⟨s, hsS, hmono, hsurj⟩ := exists_enum z S hinj
  have hcons : ∀ (r1 r2 : Fin S.card), ∀ j ∈ S, arg (z (s r1)) < arg (z j) →
      arg (z j) < arg (z (s r2)) → ∃ r, r1 < r ∧ r < r2 ∧ s r = j := by
    intro r1 r2 j hj h1' h2'
    obtain ⟨r, rfl⟩ := hsurj j hj
    exact ⟨r, hmono.lt_iff_lt.mp h1', hmono.lt_iff_lt.mp h2', rfl⟩
  have hpi := Real.pi_pos
  have hrange : ∀ j, -Real.pi < arg (z j) ∧ arg (z j) ≤ Real.pi :=
    fun j => ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  -- a corner at three consecutive enumeration positions
  have corner : ∀ (r : ℕ) (h2 : r + 2 < S.card),
      arg (z (s ⟨r + 2, h2⟩)) - arg (z (s ⟨r, by omega⟩)) < Real.pi → NegSD z S := by
    intro r h2 hgap
    have hlt1 : arg (z (s ⟨r, by omega⟩)) < arg (z (s ⟨r + 1, by omega⟩)) :=
      hmono (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : arg (z (s ⟨r + 1, by omega⟩)) < arg (z (s ⟨r + 2, h2⟩)) :=
      hmono (Fin.mk_lt_mk.mpr (by omega))
    apply negSD_corner z S _ _ _ (hsS _) (hsS _) (hsS _) (h0 _ (hsS _)) (h0 _ (hsS _))
      (h0 _ (hsS _)) hlt1 hlt2 hgap _ (ih _ (Finset.erase_ssubset (hsS _)))
    intro j hj ha hc
    obtain ⟨r', hr1, hr2, rfl⟩ := hcons _ _ j hj ha hc
    congr 1; apply Fin.ext; simp only [Fin.lt_def] at hr1 hr2 ⊢; omega
  rcases Nat.lt_or_ge S.card 4 with hc | hc
  · -- at most three vectors
    rcases S.eq_empty_or_nonempty with hS | ⟨s0, hs0⟩
    · refine ⟨0, fun u hu _ => ?_⟩
      have : u = 0 := by funext i; exact hu.1 i (by simp [hS])
      rw [this]; simp [polyA, polyAbil]
    · refine ⟨LinearMap.proj s0, fun u hu hφ => ?_⟩
      have hcard : (S.erase s0).card ≤ 2 := by rw [Finset.card_erase_of_mem hs0]; omega
      obtain ⟨i, j, hij⟩ := exists_sub_pair (S.erase s0) hcard s0
      apply le_of_eq
      apply polyA_two_support z u i j _ hu.2
      intro l hli hlj
      by_cases hl : l = s0
      · rw [hl]; exact hφ
      by_cases hlS : l ∈ S
      · have := hij (Finset.mem_erase.mpr ⟨hl, hlS⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact absurd h hli
        · exact absurd h hlj
      · exact hu.1 l hlS
  rcases Nat.lt_or_ge S.card 5 with hc5 | hc5
  · -- exactly four vectors
    have h4 : S.card = 4 := by omega
    by_cases g1 : arg (z (s ⟨2, by omega⟩)) - arg (z (s ⟨0, by omega⟩)) < Real.pi
    · exact corner 0 (by omega) g1
    by_cases g2 : arg (z (s ⟨3, by omega⟩)) - arg (z (s ⟨1, by omega⟩)) < Real.pi
    · exact corner 1 (by omega) g2
    push Not at g1 g2
    set x := s ⟨0, by omega⟩
    set y := s ⟨2, by omega⟩
    set w := s ⟨3, by omega⟩
    set m := s ⟨1, by omega⟩
    have a01 : arg (z x) < arg (z m) := hmono (Fin.mk_lt_mk.mpr (by omega))
    have a12 : arg (z m) < arg (z y) := hmono (Fin.mk_lt_mk.mpr (by omega))
    have a23 : arg (z y) < arg (z w) := hmono (Fin.mk_lt_mk.mpr (by omega))
    have hxy : x ≠ y := fun h => by rw [h] at a01; linarith
    have hxw : x ≠ w := fun h => by rw [h] at a01; linarith
    have hyw : y ≠ w := fun h => by rw [h] at a23; linarith
    refine ⟨LinearMap.proj m, fun u hu hφ => ?_⟩
    apply polyA_three_support_nonpos z u x y w hxy hxw hyw _ hu.2 (a01.trans a12) a23
    · exact pdet_nonpos_of_arg_lt g1
    · apply pdet_neg_of_arg_lt (h0 _ (hsS _)) (h0 _ (hsS _)); linarith
    · apply pdet_pos_of_arg_lt (h0 _ (hsS _)) (h0 _ (hsS _)) a23
      linarith [(hrange w).2, (hrange x).1]
    · intro l hlx hly hlw
      by_cases hlS : l ∈ S
      · obtain ⟨r, rfl⟩ := hsurj l hlS
        have hr : r.val < 4 := by have := r.isLt; omega
        have : r = ⟨1, by omega⟩ := by
          ext
          rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3) with h | h | h | h
          · exact absurd (congrArg s (Fin.ext h)) hlx
          · exact h
          · exact absurd (congrArg s (Fin.ext h)) hly
          · exact absurd (congrArg s (Fin.ext h)) hlw
        rw [this]; exact hφ
      · exact hu.1 l hlS
  · -- at least five vectors: a corner exists
    by_cases g1 : arg (z (s ⟨2, by omega⟩)) - arg (z (s ⟨0, by omega⟩)) < Real.pi
    · exact corner 0 (by omega) g1
    by_cases g2 : arg (z (s ⟨4, by omega⟩)) - arg (z (s ⟨2, by omega⟩)) < Real.pi
    · exact corner 2 (by omega) g2
    push Not at g1 g2
    exfalso
    linarith [(hrange (s ⟨4, by omega⟩)).2, (hrange (s ⟨0, by omega⟩)).1]

/-- **Source Theorem 2 (configuration form).** There is a linear functional `φ` such that the
polygon-area form `Q` is positive definite on `{u ∈ ker : φ u = 0}`, a subspace of codimension at most
one in the kernel. -/
theorem polyQ_posDef_hyperplane (z : ι → ℂ) :
    ∃ φ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ u, IsKerZ z u → φ u = 0 → u ≠ 0 → 0 < polyQ z u := by
  obtain ⟨φ, hφ⟩ := negSD_all z Finset.univ
  refine ⟨φ, fun u hu hφu hu0 => ?_⟩
  have hA := hφ u ⟨fun i hi => absurd (Finset.mem_univ i) hi, hu⟩ hφu
  have hsq : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
    have := Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg (u i))
      (Finset.mem_univ i)
    have hi' : u i ≠ 0 := hi
    have : 0 < u i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi'))
    linarith
  unfold polyQ; linarith

end QuiverMutation.PolyArea
