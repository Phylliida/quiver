import QuiverMutation.Affine.Sort

/-!
# Root classes modulo `δ`, shears, and affine data from connectivity (core lemmas (a) and (b))

* `ker_rat`: a vector of norm `0` is a rational multiple of `δ`.
* **(a) `card_classes_le`**: integer vectors of norm `2`, pairwise incongruent modulo `ℚδ`, number at most
  `2 (s+1)³` (`s` the number of nodes). The cubic argument of `UGFinitePlay.card_le`: representatives that
  are also incongruent up to sign pair in `{-1, 0, 1}` (`pair_aff`), so the cubics `L³ - L`, `L = (u, ·)`,
  are linearly independent (`card_le_pair`, at most `(s+1)³` of them); and a set of classes is at most twice
  a set of classes without opposite pairs.
* `cong_int`: with a primitive `δ` (a Bézout vector), congruent vectors differ by an integer multiple of `δ`.
* **(b) `shear`**: `s_u s_{u+kδ} x = x - k (u, x) δ` for `(u, u) = 2`.
* `AffData.of_connected`: a connected positive semidefinite symmetric GCM with a positive null vector has
  affine data.
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℤ} {δ : ι → ℤ}

/-- Congruence modulo `ℚδ`. -/
def Cong (δ : ι → ℤ) (u w : ι → ℤ) : Prop := ∃ a k : ℤ, a ≠ 0 ∧ a • (u - w) = k • δ

lemma Q_sub_right (x y z : ι → ℤ) : Q A x (y - z) = Q A x y - Q A x z := by
  rw [sub_eq_add_neg, Q_add_right, Q_neg_right]; ring

lemma Q_sub_left (x y z : ι → ℤ) : Q A (x - y) z = Q A x z - Q A y z := by
  rw [sub_eq_add_neg, Q_add_left, Q_neg_left]; ring

/-- A vector of norm `0` is a rational multiple of `δ`. -/
lemma ker_rat (hA : AffData A δ) {x : ι → ℤ} (hx : Q A x x = 0) :
    ∃ a k : ℤ, a ≠ 0 ∧ a • x = k • δ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · exact ⟨1, 0, one_ne_zero, funext fun i => hι.elim i⟩
  refine ⟨δ i0, x i0, (hA.pos i0).ne', ?_⟩
  set y := δ i0 • x - x i0 • δ with hy
  have hQ : Q A y y = 0 := by
    rw [hy, Q_sub_left, Q_sub_right, Q_sub_right, Q_smul_left, Q_smul_left, Q_smul_left, Q_smul_left,
      Q_smul_right, Q_smul_right, Q_smul_right, Q_smul_right, hx]
    simp only [Q_delta_left hA, Q_delta_right hA]
    ring
  by_contra hne
  have hy0 : y ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have := hA.proper y hy0 ⟨i0, by simp [hy]; ring⟩
  omega

lemma Q_pos_of_not_cong (hA : AffData A δ) {u w : ι → ℤ} (h : ¬ Cong δ u w) :
    2 ≤ Q A (u - w) (u - w) := by
  have h0 := hA.psd (u - w)
  have hne : Q A (u - w) (u - w) ≠ 0 := fun h' => h (ker_rat hA h')
  obtain ⟨k, hk⟩ := Q_self_even hA.gcm (u - w)
  omega

/-- Norm-2 vectors incongruent up to sign pair in `{-1, 0, 1}`. -/
lemma pair_aff (hA : AffData A δ) {u w : ι → ℤ} (hu : Q A u u = 2) (hw : Q A w w = 2)
    (h1 : ¬ Cong δ u w) (h2 : ¬ Cong δ u (-w)) : -1 ≤ Q A u w ∧ Q A u w ≤ 1 := by
  have e1 := Q_pos_of_not_cong hA h1
  have e2 := Q_pos_of_not_cong hA h2
  rw [Q_sub_self hA.gcm, hu, hw] at e1
  rw [sub_neg_eq_add, Q_add_self hA.gcm, hu, hw] at e2
  constructor <;> linarith

/-- **The cubic argument.** A finite set of integer vectors of norm `2` pairing in `{-1, 0, 1}` has at most
`(s+1)³` elements. -/
theorem card_le_pair (hG : GCM A) (T : Finset (ι → ℤ)) (hT : ∀ v ∈ T, Q A v v = 2)
    (hpair : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → -1 ≤ Q A v w ∧ Q A v w ≤ 1) :
    T.card ≤ (Fintype.card ι + 1) ^ 3 := by
  classical
  let κ := Option ι × Option ι × Option ι
  let Co : Matrix T κ ℚ := fun v μ =>
    (coefL A v.1 μ.1 * coefL A v.1 μ.2.1 * coefL A v.1 μ.2.2 -
      (if μ.2.1 = none ∧ μ.2.2 = none then coefL A v.1 μ.1 else 0)) / 6
  let Mo : Matrix κ T ℚ := fun μ w => val μ.1 w.1 * val μ.2.1 w.1 * val μ.2.2 w.1
  have hprod : Co * Mo = 1 := by
    ext v w
    simp only [Matrix.mul_apply, Co, Mo, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [cubic_expand]
    by_cases hvw : v = w
    · subst hvw
      rw [hT v.1 v.2, Matrix.one_apply_eq]; norm_num
    · rw [Matrix.one_apply_ne hvw]
      have hne : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
      obtain ⟨h1, h2⟩ := hpair v.1 v.2 w.1 w.2 hne
      have : Q A v.1 w.1 = -1 ∨ Q A v.1 w.1 = 0 ∨ Q A v.1 w.1 = 1 := by omega
      rcases this with h | h | h <;> rw [h] <;> norm_num
  have _hG := hG
  have hrank : (1 : Matrix T T ℚ).rank ≤ Fintype.card κ := by
    rw [← hprod]
    exact (Matrix.rank_mul_le_left Co Mo).trans (Matrix.rank_le_card_width Co)
  rw [Matrix.rank_one, Fintype.card_coe] at hrank
  simpa [κ, Fintype.card_prod, Fintype.card_option, pow_three, mul_assoc] using hrank

/-- Norm-2 vectors pairwise incongruent up to sign number at most `(s+1)³`. -/
theorem card_classes_pm_le (hA : AffData A δ) (T : Finset (ι → ℤ)) (hT : ∀ v ∈ T, Q A v v = 2)
    (hinc : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → ¬ Cong δ u w ∧ ¬ Cong δ u (-w)) :
    T.card ≤ (Fintype.card ι + 1) ^ 3 :=
  card_le_pair hA.gcm T hT fun v hv w hw hvw =>
    pair_aff hA (hT v hv) (hT w hw) (hinc v hv w hw hvw).1 (hinc v hv w hw hvw).2

lemma cong_symm {u w : ι → ℤ} (h : Cong δ u w) : Cong δ w u := by
  obtain ⟨a, k, ha, h⟩ := h
  exact ⟨a, -k, ha, by rw [show w - u = -(u - w) by abel, smul_neg, h, neg_smul]⟩

lemma cong_opp_symm {u w : ι → ℤ} (h : Cong δ u (-w)) : Cong δ w (-u) := by
  obtain ⟨a, k, ha, h⟩ := h
  exact ⟨a, k, ha, by rw [show w - -u = u - -w by abel, h]⟩

lemma not_cong_opp_self (hA : AffData A δ) {u : ι → ℤ} (hu : Q A u u = 2) : ¬ Cong δ u (-u) := by
  rintro ⟨a, k, ha, h⟩
  have h1 : Q A (a • (u - -u)) (a • (u - -u)) = 8 * a * a := by
    rw [sub_neg_eq_add, Q_smul_left, Q_smul_right, Q_add_self hA.gcm, hu]; ring
  rw [h, Q_smul_left, Q_smul_right, Q_delta_left hA] at h1
  have : a * a = 0 := by linarith
  exact ha (mul_self_eq_zero.1 this)

lemma cong_of_opp_opp {u w w' : ι → ℤ} (h : Cong δ u (-w)) (h' : Cong δ u (-w')) : Cong δ w w' := by
  obtain ⟨a, k, ha, h⟩ := h
  obtain ⟨a', k', ha', h'⟩ := h'
  refine ⟨a * a', a' * k - a * k', mul_ne_zero ha ha', ?_⟩
  have e : (a * a') • (w - w') = a' • (a • (u - -w)) - a • (a' • (u - -w')) := by
    funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring
  rw [e, h, h']
  funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- **(a) Finitely many root images modulo `δ`.** Integer vectors of norm `2` that are pairwise incongruent
modulo `ℚδ` number at most `2 (s+1)³`. -/
theorem card_classes_le (hA : AffData A δ) (T : Finset (ι → ℤ)) (hT : ∀ v ∈ T, Q A v v = 2)
    (hinc : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → ¬ Cong δ u w) :
    T.card ≤ 2 * (Fintype.card ι + 1) ^ 3 := by
  classical
  let r : (ι → ℤ) → (ι → ℤ) → Prop := WellOrderingRel
  have huniq : ∀ u w w', w ∈ T → w' ∈ T → Cong δ u (-w) → Cong δ u (-w') → w = w' := by
    intro u w w' hw hw' h h'
    by_contra hne
    exact hinc w hw w' hw' hne (cong_of_opp_opp h h')
  set T' := T.filter (fun u => ∀ w ∈ T, Cong δ u (-w) → r u w) with hT'
  have h1 : T'.card ≤ (Fintype.card ι + 1) ^ 3 := by
    refine card_classes_pm_le hA T' (fun v hv => hT v (Finset.mem_filter.1 hv).1) ?_
    intro u hu w hw huw
    obtain ⟨huT, hu'⟩ := Finset.mem_filter.1 hu
    obtain ⟨hwT, hw'⟩ := Finset.mem_filter.1 hw
    refine ⟨hinc u huT w hwT huw, fun h => ?_⟩
    have a1 := hu' w hwT h
    have a2 := hw' u huT (cong_opp_symm h)
    exact asymm a1 a2
  have h2 : (T \ T').card ≤ T'.card := by
    let f : (ι → ℤ) → (ι → ℤ) := fun u =>
      if h : ∃ w ∈ T, Cong δ u (-w) ∧ ¬ r u w then Classical.choose h else u
    have hf : ∀ u ∈ T \ T', ∃ w ∈ T, Cong δ u (-w) ∧ ¬ r u w := by
      intro u hu
      obtain ⟨huT, hu'⟩ := Finset.mem_sdiff.1 hu
      simp only [hT', Finset.mem_filter, huT, true_and, not_forall] at hu'
      obtain ⟨w, hw, h, hlt⟩ := hu'
      exact ⟨w, hw, h, hlt⟩
    have hfspec : ∀ u ∈ T \ T', f u ∈ T ∧ Cong δ u (-(f u)) ∧ ¬ r u (f u) := by
      intro u hu
      have := hf u hu
      simp only [f, dif_pos this]
      exact Classical.choose_spec this
    refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u hu u' hu' he => ?_)
    · obtain ⟨hwT, hopp, hle⟩ := hfspec u hu
      have huT := (Finset.mem_sdiff.1 hu).1
      have hne : f u ≠ u := by
        intro h; rw [h] at hopp; exact not_cong_opp_self hA (hT u huT) hopp
      refine Finset.mem_filter.2 ⟨hwT, fun w' hw' h' => ?_⟩
      have : w' = u := huniq _ _ _ hw' huT h' (cong_opp_symm hopp)
      rw [this]
      rcases trichotomous_of r (f u) u with h | h | h
      · exact h
      · exact absurd h hne
      · exact absurd h hle
    · obtain ⟨-, hopp, -⟩ := hfspec u hu
      obtain ⟨-, hopp', -⟩ := hfspec u' hu'
      simp only at he
      rw [he] at hopp
      exact huniq _ _ _ (Finset.mem_sdiff.1 hu).1 (Finset.mem_sdiff.1 hu').1 (cong_opp_symm hopp)
        (cong_opp_symm hopp')
  have h3 : T.card = T'.card + (T \ T').card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
  omega

/-- With a primitive `δ` (a Bézout vector), congruent integer vectors differ by an integer multiple of `δ`:
lifts of one root image differ by integer multiples of `δ`. -/
lemma cong_int {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) {u w : ι → ℤ} (h : Cong δ u w) :
    ∃ k : ℤ, u - w = k • δ := by
  obtain ⟨a, k, ha, h⟩ := h
  have hk : k = a * ∑ i, c i * (u - w) i := by
    have : ∑ i, c i * (a • (u - w)) i = ∑ i, c i * (k • δ) i := by rw [h]
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Finset.mul_sum]
    calc k = k * ∑ i, c i * δ i := by rw [hc, mul_one]
      _ = ∑ i, c i * (k * δ i) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, c i * (a * (u - w) i) := this.symm
      _ = ∑ i, a * (c i * (u - w) i) := Finset.sum_congr rfl fun i _ => by ring
  refine ⟨∑ i, c i * (u - w) i, ?_⟩
  funext j
  have := congr_fun h j
  simp only [Pi.smul_apply, smul_eq_mul, hk] at this ⊢
  have h' : a * (u - w) j = a * ((∑ i, c i * (u - w) i) * δ j) := by rw [this]; ring
  exact mul_left_cancel₀ ha h'

/-! ### Shears -/

/-- The reflection in a vector `u` of norm `2`: `x ↦ x - (u, x) u`. -/
def reflV (A : Matrix ι ι ℤ) (u x : ι → ℤ) : ι → ℤ := x - Q A u x • u

/-- **(b) The shear identity.** `s_u s_{u + kδ} x = x - k (u, x) δ`. -/
theorem shear (hA : AffData A δ) {u : ι → ℤ} (hu : Q A u u = 2) (k : ℤ) (x : ι → ℤ) :
    reflV A u (reflV A (u + k • δ) x) = x - (k * Q A u x) • δ := by
  have h1 : Q A (u + k • δ) x = Q A u x := by
    rw [Q_add_left, Q_smul_left, Q_delta_left hA]; ring
  have h2 : Q A u (x - Q A u x • (u + k • δ)) = -Q A u x := by
    rw [Q_sub_right, Q_smul_right, Q_add_right, Q_smul_right, hu, Q_delta_right hA]; ring
  unfold reflV
  rw [h1, h2]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, neg_mul]
  ring

/-- The shear on functionals: `q(s_u s_{u+kδ} x) = q(x) - k (u, x) q(δ)`. -/
lemma shear_evG {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (hA : AffData A δ) {u : ι → ℤ} (hu : Q A u u = 2) (k : ℤ) (q : ι → G) (x : ι → ℤ) :
    evG q (reflV A u (reflV A (u + k • δ) x)) = evG q x - (k * Q A u x) • evG q δ := by
  rw [shear hA hu, evG_sub, evG_smul]

/-! ### Affine data from connectivity -/

/-- Connectivity of the graph of nonzero entries. -/
def Conn (A : Matrix ι ι ℤ) : Prop := ∀ i j, Relation.ReflTransGen (fun a b => A a b ≠ 0) i j

lemma Q_abs_le (hG : GCM A) (x : ι → ℤ) : Q A (fun i => |x i|) (fun i => |x i|) ≤ Q A x x := by
  unfold Q
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have : |x i| * |x i| = x i * x i := by rw [← abs_mul, abs_mul_self]
    have e : |x i| * A i i * |x i| = x i * A i i * x i := by
      rw [mul_comm (|x i|) (A i i), mul_assoc, this]; ring
    exact le_of_eq e
  · have h1 := hG.off i j hij
    have h2 : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith

/-- For a positive semidefinite form, a vector of norm `0` is orthogonal to everything. -/
lemma Q_eq_zero_of_psd (hG : GCM A) (hpsd : ∀ x : ι → ℤ, 0 ≤ Q A x x) {z : ι → ℤ}
    (hz : Q A z z = 0) (y : ι → ℤ) : Q A z y = 0 := by
  by_contra hne
  set t : ℤ := -(Q A y y + 1) * Q A z y
  have h := hpsd (t • z + y)
  rw [Q_add_self hG, Q_smul_left, Q_smul_right, Q_smul_left, hz] at h
  have hy := hpsd y
  have hsq : 0 < Q A z y * Q A z y := mul_self_pos.2 hne
  have : t * Q A z y = -(Q A y y + 1) * (Q A z y * Q A z y) := by simp only [t]; ring
  nlinarith

/-- **Affine data from connectivity.** -/
theorem AffData.of_connected (hG : GCM A) (hpsd : ∀ x : ι → ℤ, 0 ≤ Q A x x) (hconn : Conn A)
    (hpos : ∀ i, 0 < δ i) (hnull : ∀ i, ∑ j, A i j * δ j = 0) : AffData A δ := by
  refine ⟨hG, hpsd, hpos, hnull, fun x hx ⟨i0, hi0⟩ => ?_⟩
  rcases (hpsd x).lt_or_eq with h | h
  · exact h
  exfalso
  set z : ι → ℤ := fun i => |x i| with hz
  have hz0 : Q A z z = 0 := le_antisymm (h ▸ Q_abs_le hG x) (hpsd z)
  -- every row of `A z` vanishes
  have hrow : ∀ i, ∑ j, A i j * z j = 0 := by
    intro i
    have := Q_eq_zero_of_psd hG hpsd hz0 (e i)
    rw [Q_symm hG, Q_e_left] at this
    exact this
  -- the zero set of `x` is closed under adjacency
  have hstep : ∀ a b, x a = 0 → A a b ≠ 0 → x b = 0 := by
    intro a b ha hab
    have hr := hrow a
    have hterm : ∀ j, A a j * z j ≤ 0 := by
      intro j
      by_cases hj : j = a
      · subst hj; simp [hz, ha]
      · exact mul_nonpos_of_nonpos_of_nonneg (hG.off a j (Ne.symm hj)) (abs_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hterm j).1 hr b (Finset.mem_univ _)
    rcases mul_eq_zero.1 hall with h1 | h1
    · exact absurd h1 hab
    · exact abs_eq_zero.1 h1
  apply hx
  funext j
  have hp := hconn i0 j
  induction hp with
  | refl => exact hi0
  | tail _ hbc ih => exact hstep _ _ ih hbc

end Affine

end QuiverMutation
