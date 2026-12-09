import QuiverMutation.SkewUG.FinitePlayS
import QuiverMutation.SkewUG.AffineS
import QuiverMutation.SkewUG.Pattern

/-!
# The mathematics of the real-root test, symmetrizable form (SKEWUG, M4)

`C` a symmetrizable GCM with symmetrizer `e` (`SGCM C e`), real roots `IsRR C`, `(Cx)_i = ⟨α_i^∨, x⟩`.

* **`psdOn_of_smallS`** (gap lemma): `D_e C` is positive semidefinite on every set of coordinates where `x > 0`
  and `-10000 (Cx)_i ≤ x_i` (pattern lemma `pattern_lemmaS`, witnesses `≤ 2310 < 10000`).
* **The corrected terminal criterion.** In the symmetrizable case a nonnegative vector of norm `2 d_i` on a
  connected positive semidefinite support need not be a real root, even with coroot integrality and in finite
  type (`C_4`: `x = (1,2,3,2)`). The classification-free replacement is **descent**:
  - `Desc C x`: `x` is simple, or some `i` has `(Cx)_i > 0` and `Desc C (r_i x)`;
  - **`isRR_iff_desc`**: for `x ≥ 0`, `x` is a real root iff `Desc C x`;
  - `desc_step`: on a positive real root that is not simple, *every* `i` with `(Cx)_i > 0` gives a positive real
    root `r_i x` of smaller height (so the greedy descent is complete with any choice rule);
  - **`descent_lengthS`** (finite type, `D_e C` positive definite): a greedy descent from a positive real root
    has at most `(s+1)^8` steps.
  The affine bounds are in `AffineDescS.lean`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-! ### The gap lemma -/

/-- **Gap lemma.** `D_e C` is positive semidefinite on every set `T` of coordinates where `x > 0` and
`-10000 (C x)_i ≤ x_i`. -/
theorem psdOn_of_smallS (h : SGCM C e) {x : ι → ℤ} (hx : ∀ i, 0 ≤ x i) {T : Finset ι}
    (hT : ∀ i ∈ T, 0 < x i ∧ -10000 * ∑ j, C i j * x j ≤ x i) : UGStrategy.PSDon (DA C e) T := by
  by_contra hP
  obtain ⟨K, hKT, hKne, -, v, hv⟩ := pattern_lemmaS h T hP
  -- `Σ_{i ∈ K} v_i (C x)_i = Σ_j x_j Σ_{i ∈ K} v_i c_ij ≤ -Σ_{j ∈ K} x_j`
  have e1 : ∑ i ∈ K, v i * ∑ j, C i j * x j = ∑ j, x j * ∑ i ∈ K, v i * C i j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hup : ∑ j, x j * ∑ i ∈ K, v i * C i j ≤ -∑ j ∈ K, x j := by
    rw [← Finset.sum_add_sum_compl K, ← Finset.sum_neg_distrib]
    have h1 : ∑ j ∈ K, x j * ∑ i ∈ K, v i * C i j ≤ ∑ j ∈ K, -x j :=
      Finset.sum_le_sum fun j hj => by nlinarith [hv.col j hj, hx j]
    have h2 : ∑ j ∈ Kᶜ, x j * ∑ i ∈ K, v i * C i j ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hx j)
        (UGCharge.col_nonpos h.offNonpos hv j)
    linarith
  -- `10000 Σ_{i ∈ K} v_i (C x)_i ≥ -Σ v_i x_i ≥ -2310 Σ_{i ∈ K} x_i`
  have hlow : -(2310 * ∑ i ∈ K, x i) ≤ 10000 * ∑ i ∈ K, v i * ∑ j, C i j * x j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hxi, hsm⟩ := hT i (hKT hi)
    have hv1 := hv.pos i hi
    have hv2 := hv.le i hi
    nlinarith
  have hpos : 0 < ∑ i ∈ K, x i := Finset.sum_pos (fun i hi => (hT i (hKT hi)).1) hKne
  linarith

/-! ### Descent -/

/-- A nonnegative vector of positive norm pairs positively with some node of its support. -/
lemma exists_pos_pair (h : SGCM C e) {x : ι → ℤ} (hx0 : ∀ i, 0 ≤ x i) (hQ : 0 < Q (DA C e) x x) :
    ∃ i, 0 < x i ∧ 0 < ∑ j, C i j * x j := by
  rw [Q_e_mul] at hQ
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (by simpa using hQ :
    ∑ i : ι, (0 : ℤ) < ∑ i, x i * (e i * ∑ j, C i j * x j))
  have hei := h.pos i
  refine ⟨i, ?_, ?_⟩
  · rcases (hx0 i).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hi; simp at hi
  · by_contra hc; push Not at hc
    have : x i * (e i * ∑ j, C i j * x j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hx0 i) (mul_nonpos_of_nonneg_of_nonpos hei.le hc)
    linarith

lemma ht_rr (i : ι) (x : ι → ℤ) : ht (rr C i x) = ht x - ∑ j, C i j * x j := by
  simp only [ht, rr_apply, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **Descent step.** On a positive real root `x ≠ e_i` with `(C x)_i > 0`, the reflection `r_i x` is a
positive real root of smaller height. -/
lemma desc_step (h : SGCM C e) {x : ι → ℤ} (hx : IsRR C x) (hx0 : ∀ k, 0 ≤ x k) {i : ι}
    (hxi : x ≠ UGFinite.e i) (hpos : 0 < ∑ j, C i j * x j) :
    IsRR C (rr C i x) ∧ (∀ k, 0 ≤ rr C i x k) ∧ ht (rr C i x) < ht x := by
  obtain ⟨⟨h1, h2⟩, -⟩ := rr_mem_Spos h ⟨hx, hx0⟩ hxi
  exact ⟨h1, h2, by rw [ht_rr]; linarith⟩

/-- A simple root pairs positively only with its own node. -/
lemma pair_simple (h : SGCM C e) {i j : ι} (hp : 0 < ∑ k, C j k * UGFinite.e i k) : j = i := by
  rw [sum_C_e] at hp
  by_contra hji
  have := h.off j i hji
  omega

/-- Descent to a simple root. -/
inductive Desc (C : Matrix ι ι ℤ) : (ι → ℤ) → Prop
  | simple (i : ι) : Desc C (UGFinite.e i)
  | step (i : ι) {x : ι → ℤ} : 0 < ∑ j, C i j * x j → Desc C (rr C i x) → Desc C x

lemma Desc.isRR (h : SGCM C e) {x : ι → ℤ} (hd : Desc C x) : IsRR C x := by
  induction hd with
  | simple i => exact IsRR.simple i
  | step i _ _ ih =>
    have := IsRR.refl i ih
    rwa [rr_rr h] at this

lemma desc_of_isRR (h : SGCM C e) {x : ι → ℤ} (hx : IsRR C x) (hx0 : ∀ k, 0 ≤ x k) : Desc C x := by
  -- strong induction on the height
  suffices H : ∀ n : ℕ, ∀ x : ι → ℤ, ht x ≤ n → IsRR C x → (∀ k, 0 ≤ x k) → Desc C x from
    H (ht x).toNat x (Int.self_le_toNat _) hx hx0
  intro n
  induction n with
  | zero =>
    intro x hn hx hx0
    exfalso
    have hz : x = 0 := funext fun k => by
      have hsum : ∑ i, x i = 0 := le_antisymm (by simpa [ht] using hn)
        (Finset.sum_nonneg fun i _ => hx0 i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx0 i).1 hsum k (Finset.mem_univ _)
    exact hx.ne_zero h hz
  | succ n ih =>
    intro x hn hx hx0
    by_cases hs : ∃ i, x = UGFinite.e i
    · obtain ⟨i, rfl⟩ := hs; exact Desc.simple i
    push Not at hs
    obtain ⟨k, hk, -⟩ := hx.len h
    obtain ⟨i, -, hpos⟩ := exists_pos_pair h hx0 (by rw [hk]; linarith [h.pos k])
    obtain ⟨h1, h2, h3⟩ := desc_step h hx hx0 (hs i) hpos
    have hpos' : 1 ≤ ∑ j, C i j * x j := hpos
    exact Desc.step i hpos (ih _ (by rw [ht_rr]; push_cast at hn ⊢; linarith) h1 h2)

/-- **The corrected terminal criterion (descent form).** A nonnegative integer vector is a real root iff it
descends to a simple root through reflections at nodes with positive pairing. -/
theorem isRR_iff_desc (h : SGCM C e) {x : ι → ℤ} (hx0 : ∀ k, 0 ≤ x k) : IsRR C x ↔ Desc C x :=
  ⟨fun hx => desc_of_isRR h hx hx0, fun hd => hd.isRR h⟩

/-- A greedy descent: `x (t+1) = r_{j t} (x t)` with `(C x_t)_{j t} > 0`, no `x_t` simple before `T`. -/
structure GreedyDesc (C : Matrix ι ι ℤ) (x : ℕ → ι → ℤ) (j : ℕ → ι) (T : ℕ) : Prop where
  step : ∀ t < T, x (t + 1) = rr C (j t) (x t)
  pos : ∀ t < T, 0 < ∑ k, C (j t) k * x t k
  nsimple : ∀ t < T, ∀ i, x t ≠ UGFinite.e i

/-- Along a greedy descent from a positive real root, every state is a positive real root and the heights
strictly decrease. -/
lemma GreedyDesc.roots (h : SGCM C e) {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hg : GreedyDesc C x j T)
    (h0 : IsRR C (x 0)) (h00 : ∀ k, 0 ≤ x 0 k) :
    ∀ t ≤ T, IsRR C (x t) ∧ (∀ k, 0 ≤ x t k) ∧ ht (x t) + t ≤ ht (x 0) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨h0, h00, by simp⟩
  | succ t ih =>
    intro ht'
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨g1, g2, g3⟩ := desc_step h h1 h2 (hg.nsimple t (by omega) _) (hg.pos t (by omega))
    rw [hg.step t (by omega)]
    refine ⟨g1, g2, ?_⟩
    push_cast; linarith

lemma GreedyDesc.inj (h : SGCM C e) {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hg : GreedyDesc C x j T)
    (h0 : IsRR C (x 0)) (h00 : ∀ k, 0 ≤ x 0 k) : Set.InjOn x ↑(Finset.range (T + 1)) := by
  -- heights strictly decrease
  have hdec : ∀ s t, s < t → t ≤ T → ht (x t) < ht (x s) := by
    intro s t hst htT
    induction t with
    | zero => omega
    | succ t ih =>
      have hr := hg.roots h h0 h00 t (by omega)
      obtain ⟨-, -, g3⟩ := desc_step h hr.1 hr.2.1 (hg.nsimple t (by omega) _) (hg.pos t (by omega))
      rw [hg.step t (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hst with h' | h'
      · linarith [ih h' (by omega)]
      · subst h'; exact g3
  intro s hs t ht' hst
  simp only [Finset.coe_range, Set.mem_Iio] at hs ht'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := hdec s t h' (by omega); rw [hst] at this; exact lt_irrefl _ this
  · have := hdec t s h' (by omega); rw [hst] at this; exact lt_irrefl _ this

/-- **Finite type: greedy descents are short.** If `D_e C` is positive definite, a greedy descent from a
positive real root has at most `(s+1)^8` steps (it visits distinct positive real roots). -/
theorem descent_lengthS (h : SGCM C e) (hpd : PosDefZ (DA C e)) {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ}
    (hg : GreedyDesc C x j T) (h0 : IsRR C (x 0)) (h00 : ∀ k, 0 ≤ x 0 k) :
    T + 1 ≤ (Fintype.card ι + 1) ^ 8 := by
  have hc := card_leS h hpd ((Finset.range (T + 1)).image x) (by
    intro v hv
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 hv
    have := hg.roots h h0 h00 t (by simpa [Nat.lt_succ_iff] using ht')
    exact ⟨this.1, this.2.1⟩)
  rw [Finset.card_image_of_injOn (hg.inj h h0 h00), Finset.card_range] at hc
  exact hc

end SkewUG

end QuiverMutation
