import QuiverMutation.PolyArea.Indep
import QuiverMutation.Tang.GMat

/-!
# The polygon-area invariant is preserved by mutation with kernel transport

Source: `prover-logs/improved-gadget-3.txt` §2 (Theorem 1 and its proof, lines 9039–9122);
wiki `INVARIANTS.md` row B4; numerical check `docs/kernel-descent/polygon_check.py`.

* `zmut k z` — mutation of a realization: `z'_k = -z_k`, `z'_i = z_i + [det(z_i, z_k)]₊ z_k`;
* `rtransZ z k v` — kernel transport `v'_k = ∑_j [det(z_k, z_j)]₊ v_j − v_k` (other coordinates fixed);
* `zmut_arg_lt_iff_ne`, `zmut_arg_self`: how the angular order changes (in the frame where `z_k` is a
  negative real number: the order of the `z_i`, `i ≠ k`, is unchanged, and `z_k` moves from the last
  position `arg = π` to `arg = 0`, between the lower and the upper half-plane);
* `polyQ_zmut` — **invariance** `Q_{z'}(v') = Q_z(v)` for every real kernel vector `v`;
* integer-matrix versions: `realizes_gmutate`, `isKerR_rtransport`, `polyQ_gmutate`, and along words
  `polyQ_gmutateSeq`.
-/

namespace QuiverMutation.PolyArea

open Complex Finset Tang

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mutation of a planar realization at `k` (source §2): `z'_k = -z_k`,
`z'_i = z_i + [det(z_i, z_k)]₊ z_k` for `i ≠ k`. -/
noncomputable def zmut (k : ι) (z : ι → ℂ) : ι → ℂ := fun i =>
  if i = k then -z k else z i + ((max (pdet (z i) (z k)) 0 : ℝ) : ℂ) * z k

/-- Real kernel transport at `k` (Tang's transport with real entries), written with the realization:
`v'_k = ∑_j [det(z_k, z_j)]₊ v_j − v_k`, `v'_i = v_i` for `i ≠ k`. -/
noncomputable def rtransZ (z : ι → ℂ) (k : ι) (v : ι → ℝ) : ι → ℝ :=
  Function.update v k (∑ j, max (pdet (z k) (z j)) 0 * v j - v k)

omit [Fintype ι] in
@[simp] lemma zmut_self (k : ι) (z : ι → ℂ) : zmut k z k = -z k := by simp [zmut]

omit [Fintype ι] in
lemma zmut_ne {k i : ι} (z : ι → ℂ) (h : i ≠ k) :
    zmut k z i = z i + ((max (pdet (z i) (z k)) 0 : ℝ) : ℂ) * z k := by simp [zmut, h]

@[simp] lemma rtransZ_self (z : ι → ℂ) (k : ι) (v : ι → ℝ) :
    rtransZ z k v k = ∑ j, max (pdet (z k) (z j)) 0 * v j - v k := by simp [rtransZ]

lemma rtransZ_ne (z : ι → ℂ) {k i : ι} (v : ι → ℝ) (h : i ≠ k) : rtransZ z k v i = v i := by
  simp [rtransZ, h]

omit [Fintype ι] in
lemma pdet_zmut_ne_ne (z : ι → ℂ) {k i j : ι} (hi : i ≠ k) (hj : j ≠ k) :
    pdet (zmut k z i) (zmut k z j) = pdet (z i) (z j) +
      max (pdet (z j) (z k)) 0 * pdet (z i) (z k) - max (pdet (z i) (z k)) 0 * pdet (z j) (z k) := by
  rw [zmut_ne z hi, zmut_ne z hj, pdet_add_left, pdet_add_right, pdet_add_right,
    pdet_ofReal_mul_left, pdet_ofReal_mul_left, pdet_ofReal_mul_right, pdet_ofReal_mul_right,
    pdet_self, pdet_swap (z k) (z j)]
  ring

omit [Fintype ι] in
lemma pdet_zmut_self_left (z : ι → ℂ) (k j : ι) :
    pdet (zmut k z k) (zmut k z j) = -pdet (z k) (z j) := by
  by_cases hj : j = k
  · subst hj; simp
  · rw [zmut_self, zmut_ne z hj, pdet_neg_left, pdet_add_right, pdet_ofReal_mul_right, pdet_self]
    ring

omit [Fintype ι] in
lemma pdet_zmut_self_right (z : ι → ℂ) (k i : ι) :
    pdet (zmut k z i) (zmut k z k) = -pdet (z i) (z k) := by
  rw [pdet_swap, pdet_zmut_self_left, pdet_swap (z k)]

lemma max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Transport maps kernel vectors to kernel vectors of the mutated configuration. -/
theorem isKerZ_zmut (z : ι → ℂ) (k : ι) (v : ι → ℝ) (hv : IsKerZ z v) :
    IsKerZ (zmut k z) (rtransZ z k v) := by
  set a : ι → ℝ := fun i => pdet (z i) (z k) with ha
  have hak : a k = 0 := pdet_self _
  have hrowk : ∑ j, a j * v j = 0 := by
    have := hv k
    have e : ∑ j, a j * v j = -∑ j, pdet (z k) (z j) * v j := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext j; simp only [ha]; rw [pdet_swap]; ring
    rw [e, this, neg_zero]
  set S := ∑ j, max (pdet (z k) (z j)) 0 * v j with hS
  have hS' : ∑ j, max (a j) 0 * v j - S = 0 := by
    have e : ∑ j, max (a j) 0 * v j - S = ∑ j, a j * v j := by
      rw [hS, ← Finset.sum_sub_distrib]
      congr 1; ext j
      simp only [ha]; rw [pdet_swap (z j) (z k), ← sub_mul, max_sub_max_neg]
    rw [e, hrowk]
  intro i
  by_cases hi : i = k
  · subst hi
    have e : ∀ j, pdet (zmut i z i) (zmut i z j) * rtransZ z i v j =
        -(pdet (z i) (z j) * v j) := by
      intro j
      rw [pdet_zmut_self_left]
      by_cases hj : j = i
      · subst hj; simp
      · rw [rtransZ_ne z v hj]; ring
    simp_rw [e, Finset.sum_neg_distrib, hv i, neg_zero]
  · have e : ∀ j, pdet (zmut k z i) (zmut k z j) * rtransZ z k v j =
        pdet (z i) (z j) * v j + a i * (max (a j) 0 * v j) - max (a i) 0 * (a j * v j) +
          (if j = k then -(a i * S) else 0) := by
      intro j
      by_cases hj : j = k
      · subst hj
        rw [pdet_zmut_self_right, rtransZ_self, ← hS]
        simp only [ha, pdet_self, max_self, if_true]
        ring
      · rw [pdet_zmut_ne_ne z hi hj, rtransZ_ne z v hj]
        simp only [ha, hj, if_false]
        ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hv i,
      ← Finset.mul_sum, ← Finset.mul_sum, hrowk, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    have : a i * ∑ j, max (a j) 0 * v j - a i * S = a i * (∑ j, max (a j) 0 * v j - S) := by ring
    linear_combination this + a i * hS'

/-! ### Sector facts in the frame where `z_k` is a negative real number -/

lemma sec_eq_zero_iff (z : ℂ) : sec z = 0 ↔ z.im < 0 := by
  rcases sec_cases z with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    simp [h1, h2] <;> linarith

lemma sec_eq_two_iff (z : ℂ) : sec z = 2 ↔ 0 < z.im := by
  rcases sec_cases z with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    simp [h1, h2] <;> linarith

lemma arg_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < arg z := by
  rcases sec_cases z with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, h2, -⟩
  · linarith
  · linarith
  · exact h3
  · linarith

section NegReal

variable (z : ι → ℂ) (k : ι) (hkre : (z k).re < 0) (hkim : (z k).im = 0)
include hkre hkim

omit [Fintype ι] in
lemma pdet_negReal (i : ι) : pdet (z i) (z k) = -(z k).re * (z i).im := by
  simp [pdet, hkim]; ring

omit [Fintype ι] in
lemma im_zmut_ne {i : ι} (hi : i ≠ k) : (zmut k z i).im = (z i).im := by
  rw [zmut_ne z hi]; simp [hkim]

omit [Fintype ι] in
lemma zmut_eq_of_im_nonpos {i : ι} (hi : i ≠ k) (h : (z i).im ≤ 0) : zmut k z i = z i := by
  rw [zmut_ne z hi, pdet_negReal z k hkre hkim, max_eq_right]
  · simp
  · nlinarith

omit [Fintype ι] in
lemma sec_zmut_ne {i : ι} (hi : i ≠ k) : sec (zmut k z i) = sec (z i) := by
  by_cases h : (z i).im ≤ 0
  · rw [zmut_eq_of_im_nonpos z k hkre hkim hi h]
  · push Not at h
    rw [(sec_eq_two_iff _).mpr h, sec_eq_two_iff, im_zmut_ne z k hkre hkim hi]; exact h

omit [Fintype ι] in
/-- **Angular order after mutation, `i, j ≠ k`** (frame: `z_k` a negative real number): the order of
the vectors other than `z_k` is unchanged. -/
theorem zmut_arg_lt_iff_ne {i j : ι} (hi : i ≠ k) (hj : j ≠ k) :
    arg (zmut k z i) < arg (zmut k z j) ↔ arg (z i) < arg (z j) := by
  have hp : sec (z i) = sec (z j) → (sec (z i) = 0 ∨ sec (z i) = 2) →
      pdet (zmut k z i) (zmut k z j) = pdet (z i) (z j) := by
    intro h1 h2
    rcases h2 with h2 | h2
    · have hi' := (sec_eq_zero_iff _).mp h2
      have hj' := (sec_eq_zero_iff _).mp (h1 ▸ h2)
      rw [zmut_eq_of_im_nonpos z k hkre hkim hi hi'.le, zmut_eq_of_im_nonpos z k hkre hkim hj hj'.le]
    · have hi' := (sec_eq_two_iff _).mp h2
      have hj' := (sec_eq_two_iff _).mp (h1 ▸ h2)
      rw [pdet_zmut_ne_ne z hi hj, pdet_negReal z k hkre hkim i, pdet_negReal z k hkre hkim j,
        max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
      ring
  rw [arg_lt_iff_sec, arg_lt_iff_sec, sec_zmut_ne z k hkre hkim hi, sec_zmut_ne z k hkre hkim hj]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, by rwa [hp h1 h2] at h3⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, by rwa [hp h1 h2]⟩

omit [Fintype ι] in
/-- **Angular position of `z_k` before and after mutation** (frame: `z_k` a negative real number):
`arg z_k = π` (last position) and `arg z'_k = 0` (between the lower and upper half-planes). -/
theorem zmut_arg_self : arg (z k) = Real.pi ∧ arg (zmut k z k) = 0 := by
  refine ⟨arg_eq_pi_iff.mpr ⟨hkre, hkim⟩, ?_⟩
  rw [zmut_self]
  exact arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [hkim]⟩

/-- The core computation: invariance when `z_k` is a negative real number. -/
theorem polyQ_zmut_of_negReal (v : ι → ℝ) (hv : IsKerZ z v) :
    polyQ (zmut k z) (rtransZ z k v) = polyQ z v := by
  set a : ι → ℝ := fun i => pdet (z i) (z k) with ha
  have hak : a k = 0 := pdet_self _
  have haeq : ∀ i, a i = -(z k).re * (z i).im := fun i => pdet_negReal z k hkre hkim i
  have hneg : ∀ i, a i < 0 ↔ (z i).im < 0 := by
    intro i; rw [haeq]; constructor <;> intro h <;> nlinarith
  have hpos : ∀ i, 0 < a i ↔ 0 < (z i).im := by
    intro i; rw [haeq]; constructor <;> intro h <;> nlinarith
  have hzero : ∀ i, a i = 0 ↔ (z i).im = 0 := by
    intro i; rw [haeq]; constructor <;> intro h
    · rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · exact h'
    · rw [h, mul_zero]
  set v' := rtransZ z k v with hv'
  set p : ℝ := ∑ i, if a i < 0 then a i * v i else 0 with hp
  set q : ℝ := ∑ j, if 0 < a j then a j * v j else 0 with hq
  have hrowk : ∑ j, a j * v j = 0 := by
    have := hv k
    have e : ∑ j, a j * v j = -∑ j, pdet (z k) (z j) * v j := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext j; simp only [ha]; rw [pdet_swap]; ring
    rw [e, this, neg_zero]
  have hpq : p + q = 0 := by
    have e : p + q = ∑ j, a j * v j := by
      rw [hp, hq, ← Finset.sum_add_distrib]
      congr 1; ext j
      rcases lt_trichotomy (a j) 0 with h | h | h
      · simp [h, not_lt.mpr h.le]
      · simp [h]
      · simp [h, not_lt.mpr h.le]
    rw [e, hrowk]
  have hvk : v' k = -p - v k := by
    rw [hv', rtransZ_self, hp, ← Finset.sum_neg_distrib]
    congr 1; congr 1; ext j
    rw [pdet_swap (z j) (z k)]
    change max (-a j) 0 * v j = -(if a j < 0 then a j * v j else 0)
    rcases lt_or_ge (a j) 0 with h | h
    · rw [max_eq_left (by linarith), if_pos h]; ring
    · rw [max_eq_right (by linarith), if_neg (not_lt.mpr h)]; ring
  -- the pointwise identity
  have hpt : ∀ i j, ang (zmut k z) i j * pdet (zmut k z i) (zmut k z j) * v' i * v' j =
      ang z i j * pdet (z i) (z j) * v i * v j +
      ((if a i < 0 then a i * v i else 0) * (if 0 < a j then a j * v j else 0) +
        (if i = k then (if 0 < a j then a j * v j else 0) * v' k else 0) +
        (if j = k then ((if a i < 0 then -(a i * v i) else 0) * v' k - a i * v i * v k) else 0)) := by
    intro i j
    rw [hv']
    have hpik : arg (z k) = Real.pi := (zmut_arg_self z k hkre hkim).1
    have hpik' : arg (zmut k z k) = 0 := (zmut_arg_self z k hkre hkim).2
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; simp [hak]
    · -- i = k, j ≠ k
      subst hi
      rw [pdet_zmut_self_left, rtransZ_ne z v hj]
      have hang0 : ang z i j = 0 := by
        unfold ang; rw [if_neg]; rw [hpik]; exact not_lt.mpr (arg_le_pi _)
      have hdet : -pdet (z i) (z j) = a j := by simp only [ha]; rw [pdet_swap]; ring
      rw [hang0, hdet]
      simp only [hak, lt_irrefl, if_false, if_true, hj, zero_mul, zero_add, add_zero, mul_zero]
      simp only [ang, hpik']
      have himj := im_zmut_ne z i hkre hkim hj
      rcases lt_trichotomy (a j) 0 with h | h | h
      · have h1 : ¬ (0 < arg (zmut i z j)) := by
          rw [not_lt]; exact (arg_neg_iff.mpr (by rw [himj]; exact (hneg j).mp h)).le
        simp [h1, not_lt.mpr h.le]
      · simp [h]
      · have h1 : 0 < arg (zmut i z j) := arg_pos_of_im_pos (by rw [himj]; exact (hpos j).mp h)
        simp [h1, h]; ring
    · -- i ≠ k, j = k
      subst hj
      rw [pdet_zmut_self_right, rtransZ_ne z v hi]
      have hangik : ang z i j * pdet (z i) (z j) = a i := by
        change ang z i j * a i = a i
        by_cases h0 : a i = 0
        · rw [h0, mul_zero]
        · have : arg (z i) < arg (z j) := by
            rw [hpik]
            exact arg_lt_pi_iff.mpr (Or.inr (fun h => h0 ((hzero i).mpr h)))
          unfold ang; rw [if_pos this, one_mul]
      have hdet : -pdet (z i) (z j) = -a i := rfl
      rw [hdet, hangik]
      simp only [hak, lt_irrefl, if_false, if_true, hi, mul_zero, zero_add]
      simp only [ang, hpik']
      have himi := im_zmut_ne z j hkre hkim hi
      by_cases h : a i < 0
      · have h1 : arg (zmut j z i) < 0 := arg_neg_iff.mpr (by rw [himi]; exact (hneg i).mp h)
        simp [h1, h]
      · have h1 : ¬ arg (zmut j z i) < 0 := by
          rw [arg_neg_iff, himi]; exact fun h' => h ((hneg i).mpr h')
        simp [h1, h]
    · -- i, j ≠ k
      have hang : ang (zmut k z) i j = ang z i j := by
        simp only [ang, zmut_arg_lt_iff_ne z k hkre hkim hi hj]
      rw [hang, pdet_zmut_ne_ne z hi hj, rtransZ_ne z v hi, rtransZ_ne z v hj]
      simp only [hi, hj, if_false, add_zero]
      change ang z i j * (pdet (z i) (z j) + max (a j) 0 * a i - max (a i) 0 * a j) * v i * v j = _
      rcases lt_trichotomy (a i) 0 with h1 | h1 | h1 <;>
        rcases lt_trichotomy (a j) 0 with h2 | h2 | h2
      · rw [max_eq_right h1.le, max_eq_right h2.le, if_neg (not_lt.mpr h2.le)]; ring
      · rw [h2, max_eq_right h1.le]; simp only [lt_irrefl, if_false, mul_zero, max_self]; ring
      · -- the only contributing case: `z_i` below, `z_j` above the axis
        have hlt : arg (z i) < arg (z j) := by
          have := arg_neg_iff.mpr ((hneg i).mp h1)
          have := arg_pos_of_im_pos ((hpos j).mp h2)
          linarith
        have hang1 : ang z i j = 1 := by unfold ang; rw [if_pos hlt]
        rw [hang1, max_eq_right h1.le, max_eq_left h2.le, if_pos h1, if_pos h2]; ring
      · rw [h1, max_eq_right h2.le]; simp only [lt_irrefl, if_false, zero_mul, max_self]; ring
      · rw [h1, h2]; simp only [lt_irrefl, if_false, zero_mul, mul_zero, max_self]; ring
      · rw [h1, max_eq_left h2.le]; simp only [lt_irrefl, if_false, zero_mul, mul_zero, max_self]; ring
      · have hgt : ¬ arg (z i) < arg (z j) := by
          have := arg_neg_iff.mpr ((hneg j).mp h2)
          have := arg_pos_of_im_pos ((hpos i).mp h1)
          linarith
        have hang0 : ang z i j = 0 := by unfold ang; rw [if_neg hgt]
        rw [hang0, if_neg (not_lt.mpr h1.le)]; ring
      · rw [h2, max_eq_left h1.le, if_neg (not_lt.mpr h1.le), max_self]; ring
      · rw [max_eq_left h1.le, max_eq_left h2.le, if_neg (not_lt.mpr h1.le)]; ring
  -- summing the pointwise identity
  have hA : polyA (zmut k z) v' = polyA z v + (p * q + q * v' k - p * v' k) := by
    unfold polyA polyAbil
    simp_rw [hpt]
    rw [show (∑ i, ∑ j, (ang z i j * pdet (z i) (z j) * v i * v j +
        ((if a i < 0 then a i * v i else 0) * (if 0 < a j then a j * v j else 0) +
          (if i = k then (if 0 < a j then a j * v j else 0) * v' k else 0) +
          (if j = k then ((if a i < 0 then -(a i * v i) else 0) * v' k - a i * v i * v k) else 0))))
        = (∑ i, ∑ j, ang z i j * pdet (z i) (z j) * v i * v j) +
          ((∑ i, (if a i < 0 then a i * v i else 0)) * (∑ j, (if 0 < a j then a j * v j else 0)) +
            (∑ j, (if 0 < a j then a j * v j else 0)) * v' k +
            (∑ i, ((if a i < 0 then -(a i * v i) else 0) * v' k - a i * v i * v k))) by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
      simp only [Finset.mul_sum]]
    rw [← hp, ← hq]
    have e3 : ∑ i, ((if a i < 0 then -(a i * v i) else 0) * v' k - a i * v i * v k) = -p * v' k := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hrowk, hp]
      have e4 : (∑ i, if a i < 0 then -(a i * v i) else 0) =
          -∑ i, (if a i < 0 then a i * v i else 0) := by
        rw [← Finset.sum_neg_distrib]; congr 1; ext i; split_ifs <;> simp
      rw [e4]; ring
    rw [e3]; ring
  have hsq : ∑ i, v' i ^ 2 = ∑ i, v i ^ 2 + (v' k ^ 2 - v k ^ 2) := by
    have e : ∀ i, v' i ^ 2 = v i ^ 2 + (if i = k then v' k ^ 2 - v k ^ 2 else 0) := by
      intro i
      by_cases hi : i = k
      · subst hi; simp
      · rw [hv', rtransZ_ne z v hi]; simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  unfold polyQ
  rw [hA, hsq, hvk]
  have hq' : q = -p := by linarith
  rw [hq']; ring

end NegReal

/-- **Polygon-area invariant (source Theorem 1, configuration form).** For every real kernel vector `v`
of the determinant matrix of `z`, mutation of the realization and kernel transport at any `k` preserve
`Q`: `Q_{z'}(v') = Q_z(v)`. -/
theorem polyQ_zmut (z : ι → ℂ) (k : ι) (v : ι → ℝ) (hv : IsKerZ z v) :
    polyQ (zmut k z) (rtransZ z k v) = polyQ z v := by
  by_cases hk0 : z k = 0
  · -- degenerate case: zero row; `z' = z` and `v'_k = -v_k`
    have hz' : zmut k z = z := by
      funext i
      by_cases hi : i = k
      · subst hi; simp [hk0]
      · rw [zmut_ne z hi, hk0]; simp
    have hv'k : rtransZ z k v k = -v k := by simp [hk0]
    rw [hz']
    unfold polyQ polyA polyAbil
    have e1 : ∀ i, rtransZ z k v i ^ 2 = v i ^ 2 := by
      intro i
      by_cases hi : i = k
      · subst hi; rw [hv'k]; ring
      · rw [rtransZ_ne z v hi]
    have e2 : ∀ i j, ang z i j * pdet (z i) (z j) * rtransZ z k v i * rtransZ z k v j =
        ang z i j * pdet (z i) (z j) * v i * v j := by
      intro i j
      by_cases hi : i = k
      · subst hi; simp [hk0]
      by_cases hj : j = k
      · subst hj; simp [hk0]
      rw [rtransZ_ne z v hi, rtransZ_ne z v hj]
    simp_rw [e1, e2]
  · -- rotate `z_k` onto the negative real axis
    set c : ℂ := -toPosReal (z k)
    have hc : ‖c‖ = 1 := by simp [c, norm_toPosReal hk0]
    set w : ι → ℂ := fun l => c * z l
    have hwk : w k = -((‖z k‖ : ℝ) : ℂ) := by
      simp only [w, c, neg_mul, toPosReal_mul hk0]
    have hdet : ∀ i j, pdet (w i) (w j) = pdet (z i) (z j) := fun i j =>
      pdet_mul_mul_of_norm c _ _ hc
    have hzm : zmut k w = fun l => c * zmut k z l := by
      funext i
      by_cases hi : i = k
      · subst hi; simp [w]
      · rw [zmut_ne w hi, zmut_ne z hi, hdet]; simp only [w]; ring
    have htr : rtransZ w k v = rtransZ z k v := by simp only [rtransZ, hdet]
    have hvw : IsKerZ w v := (isKerZ_rot z c hc v).mpr hv
    have hre : (w k).re < 0 := by
      rw [hwk]; simp [norm_pos_iff.mpr hk0]
    have him : (w k).im = 0 := by rw [hwk]; simp
    have key := polyQ_zmut_of_negReal w k hre him v hvw
    rw [hzm, htr, polyQ_rot _ c hc _ (isKerZ_zmut z k v hv)] at key
    rw [key, polyQ_rot z c hc v hv]

/-! ### Integer exchange matrices -/

/-- `z` realizes the integer skew matrix `B`: `b_ij = det(z_i, z_j)`. -/
def Realizes (B : Matrix ι ι ℤ) (z : ι → ℂ) : Prop := ∀ i j, pdet (z i) (z j) = B i j

/-- Real kernel vectors of `B`. -/
def IsKerR (B : Matrix ι ι ℤ) (v : ι → ℝ) : Prop := ∀ i, ∑ j, (B i j : ℝ) * v j = 0

/-- Real kernel transport at `k` (Tang's `transport`, `Tang/GMat.lean`, with real entries):
`v'_k = ∑_j [b_kj]₊ v_j − v_k`, other coordinates unchanged. -/
noncomputable def rtransport (B : Matrix ι ι ℤ) (k : ι) (v : ι → ℝ) : ι → ℝ :=
  Function.update v k (∑ j, ((QuiverMutation.pos (B k j) : ℤ) : ℝ) * v j - v k)

/-- On integer vectors `rtransport` is Tang's `transport`. -/
lemma rtransport_intCast (B : Matrix ι ι ℤ) (k : ι) (v : ι → ℤ) :
    rtransport B k (fun i => (v i : ℝ)) = fun i => ((transport B v k i : ℤ) : ℝ) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [rtransport, budget]
  · simp [rtransport, hi, transport_apply_of_ne _ _ hi]

lemma isKerR_iff (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) (v : ι → ℝ) :
    IsKerR B v ↔ IsKerZ z v := by
  unfold IsKerR IsKerZ; simp only [show ∀ i j, pdet (z i) (z j) = (B i j : ℝ) from hz]

lemma rtransport_eq (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) (k : ι) :
    rtransport B k = rtransZ z k := by
  funext v
  unfold rtransport rtransZ
  have e : ∀ j, ((QuiverMutation.pos (B k j) : ℤ) : ℝ) * v j = max (pdet (z k) (z j)) 0 * v j := by
    intro j; rw [hz]; simp [QuiverMutation.pos]
  simp_rw [e]

lemma pos_identity (x y : ℤ) :
    max y 0 * x - max x 0 * y =
      QuiverMutation.pos x * QuiverMutation.pos (-y) - QuiverMutation.pos (-x) * QuiverMutation.pos y := by
  unfold QuiverMutation.pos
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy, max_eq_right hx, max_eq_left (neg_nonneg.mpr hy),
      max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hy, max_eq_right hx, max_eq_right (neg_nonpos.mpr hy),
      max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_right hy, max_eq_left hx, max_eq_left (neg_nonneg.mpr hy),
      max_eq_right (neg_nonpos.mpr hx)]; ring
  · rw [max_eq_left hy, max_eq_left hx, max_eq_right (neg_nonpos.mpr hy),
      max_eq_right (neg_nonpos.mpr hx)]; ring

/-- Mutation of the realization realizes the mutated matrix (source §2, "direct substitution"). -/
theorem realizes_gmutate (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) (k : ι) :
    Realizes (gmutate k B) (zmut k z) := by
  intro i j
  by_cases hi : i = k
  · subst hi; rw [pdet_zmut_self_left, hz]; simp [gmutate]
  by_cases hj : j = k
  · subst hj; rw [pdet_zmut_self_right, hz]; simp [gmutate]
  rw [pdet_zmut_ne_ne z hi hj, hz, hz, hz]
  have hg : gmutate k B i j = B i j + QuiverMutation.pos (B i k) * QuiverMutation.pos (B k j) -
      QuiverMutation.pos (-B i k) * QuiverMutation.pos (-B k j) := by
    simp [gmutate, hi, hj]
  have hkj : B k j = -B j k := by
    have h1 := hz k j
    have h2 := hz j k
    rw [pdet_swap] at h1
    have : ((B k j : ℤ) : ℝ) = ((-B j k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  rw [hg, hkj, neg_neg]
  have h := pos_identity (B i k) (B j k)
  have h' : ((max (B j k) 0 * B i k - max (B i k) 0 * B j k : ℤ) : ℝ) =
      ((QuiverMutation.pos (B i k) * QuiverMutation.pos (-B j k) -
        QuiverMutation.pos (-B i k) * QuiverMutation.pos (B j k) : ℤ) : ℝ) := by rw [h]
  push_cast [QuiverMutation.pos] at h' ⊢
  linarith

/-- Kernel transport maps real kernel vectors to real kernel vectors (real form of Tang's (T3)). -/
theorem isKerR_rtransport (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) (k : ι) (v : ι → ℝ)
    (hv : IsKerR B v) : IsKerR (gmutate k B) (rtransport B k v) := by
  rw [isKerR_iff _ _ (realizes_gmutate B z hz k), rtransport_eq B z hz]
  exact isKerZ_zmut z k v ((isKerR_iff B z hz v).mp hv)

/-- **Polygon-area invariant, one mutation (source Theorem 1).** If `z` realizes `B`
(`b_ij = det(z_i, z_j)`) and `v` is any real kernel vector of `B`, then the mutated realization
`zmut k z` realizes `μ_k B` and `Q_{zmut k z}(transport v) = Q_z(v)`. -/
theorem polyQ_gmutate (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) (k : ι) (v : ι → ℝ)
    (hv : IsKerR B v) : polyQ (zmut k z) (rtransport B k v) = polyQ z v := by
  rw [rtransport_eq B z hz]
  exact polyQ_zmut z k v ((isKerR_iff B z hz v).mp hv)

/-! ### Mutation sequences -/

/-- Realization along a word (letters applied left to right). -/
noncomputable def zmutSeq : List ι → (ι → ℂ) → (ι → ℂ)
  | [], z => z
  | k :: ks, z => zmutSeq ks (zmut k z)

/-- Kernel transport along a word, starting from the matrix `B`. -/
noncomputable def rtransportSeq : List ι → Matrix ι ι ℤ → (ι → ℝ) → (ι → ℝ)
  | [], _, v => v
  | k :: ks, B, v => rtransportSeq ks (gmutate k B) (rtransport B k v)

theorem realizes_gmutateSeq (ks : List ι) (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) :
    Realizes (gmutateSeq ks B) (zmutSeq ks z) := by
  induction ks generalizing B z with
  | nil => exact hz
  | cons k ks ih => exact ih _ _ (realizes_gmutate B z hz k)

theorem isKerR_rtransportSeq (ks : List ι) (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z)
    (v : ι → ℝ) (hv : IsKerR B v) : IsKerR (gmutateSeq ks B) (rtransportSeq ks B v) := by
  induction ks generalizing B z v with
  | nil => exact hv
  | cons k ks ih =>
    exact ih _ _ (realizes_gmutate B z hz k) _ (isKerR_rtransport B z hz k v hv)

/-- **Polygon-area invariant along mutation sequences (source Theorem 1).** -/
theorem polyQ_gmutateSeq (ks : List ι) (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z)
    (v : ι → ℝ) (hv : IsKerR B v) :
    polyQ (zmutSeq ks z) (rtransportSeq ks B v) = polyQ z v := by
  induction ks generalizing B z v with
  | nil => rfl
  | cons k ks ih =>
    change polyQ (zmutSeq ks (zmut k z)) (rtransportSeq ks (gmutate k B) (rtransport B k v)) = _
    rw [ih _ _ (realizes_gmutate B z hz k) _ (isKerR_rtransport B z hz k v hv),
      polyQ_gmutate B z hz k v hv]

end QuiverMutation.PolyArea
