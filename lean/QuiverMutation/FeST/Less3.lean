import QuiverMutation.FeST.Mutation
import QuiverMutation.BBH.Basic
import QuiverMutation.ConnMut

/-!
# Mutation-finite quivers have edge weights at most 2 (SURF3, FeST part (3a))

**[FeST, Thm 2.6]** (= [DO, Cor 8 / Cor 3 "coratmost2"], for connected quivers): a connected quiver with at
least 3 vertices is mutation-finite iff every quiver in its mutation class has all `|b_ij| ≤ 2`.

Proof of "⇒" ([DO, Thm 4] argument, made effective): a connected 3-vertex quiver `(x, y, z)` (`BBH.cycQ`)
with some `|entry| ≥ 3` has a mutation sequence of length `≤ 2` that strictly increases `|x| + |y| + |z|` and
keeps both properties (`grow3`); hence its mutation class is infinite (`three_not_mutFinite`).  In general, a
quiver in the class with `|b_ij| ≥ 3` has a third vertex joined to `i` or `j`, and full subquivers of
mutation-finite quivers are mutation-finite.
-/

namespace QuiverMutation.FeST

open QuiverMutation.BBH

/-- Sum of the absolute values of the entries of a 3-vertex quiver. -/
def tot3 (x y z : ℤ) : ℤ := |x| + |y| + |z|

/-- Connected, with an entry of absolute value at least 3. -/
def Big3 (x y z : ℤ) : Prop :=
  (3 ≤ |x| ∨ 3 ≤ |y| ∨ 3 ≤ |z|) ∧ ((x ≠ 0 ∧ y ≠ 0) ∨ (y ≠ 0 ∧ z ≠ 0) ∨ (x ≠ 0 ∧ z ≠ 0))

lemma pos_pos' {a : ℤ} (h : 0 < a) : pos a = a := pos_of_nonneg h.le
lemma pos_neg' {a : ℤ} (h : a < 0) : pos a = 0 := pos_of_nonpos h.le

lemma abs_sub_ge (a b : ℤ) : |a| - |b| ≤ |b - a| := by
  have := abs_sub_abs_le_abs_sub a b; rw [abs_sub_comm] at this; linarith

/-- Mutation at vertex `1` when both edges at `1` point the same way (`0 < x y`). -/
lemma mut_one {x y z : ℤ} (hxy : 0 < x * y) :
    ∃ z', mutate 1 (cycQ x y z) = cycQ (-x) (-y) z' ∧ |x * y| - |z| ≤ |z'| ∧
      (x * z ≤ 0 → |z| + |x * y| ≤ |z'|) := by
  rw [mutate_one_cycQ]
  refine ⟨_, rfl, ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hxy) with hx | hx
  · have hy : y < 0 := by nlinarith
    rw [pos_pos' (neg_pos.2 hx), pos_pos' (neg_pos.2 hy), pos_neg' hx]
    rw [show z + -x * -y - 0 * pos y = z + x * y by ring]
    refine ⟨by have := abs_sub_ge (x * y) (-z); rw [abs_neg, show -z - x * y = -(z + x * y) by ring,
      abs_neg] at this; linarith, fun hz => ?_⟩
    have hz' : 0 ≤ z := by nlinarith
    rw [abs_of_nonneg hz', abs_of_pos hxy, abs_of_nonneg (by nlinarith)]
  · have hy : 0 < y := by nlinarith
    rw [pos_neg' (neg_neg_of_pos hx), pos_pos' hx, pos_pos' hy]
    rw [show z + 0 * pos (-y) - x * y = z - x * y by ring]
    refine ⟨by have := abs_sub_ge (x * y) z; rw [show z - x * y = z - x * y by ring] at this; linarith,
      fun hz => ?_⟩
    have hz' : z ≤ 0 := by nlinarith
    rw [abs_of_nonpos hz', abs_of_pos hxy, abs_of_nonpos (by nlinarith)]; ring_nf; linarith

/-- Mutation at vertex `0` when both edges at `0` point the same way (`0 < x z`). -/
lemma mut_zero {x y z : ℤ} (hxz : 0 < x * z) :
    ∃ y', mutate 0 (cycQ x y z) = cycQ (-x) y' (-z) ∧ |x * z| - |y| ≤ |y'| ∧
      (x * y ≤ 0 → |y| + |x * z| ≤ |y'|) := by
  rw [mutate_zero_cycQ]
  refine ⟨_, rfl, ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hxz) with hx | hx
  · have hz : z < 0 := by nlinarith
    rw [pos_pos' (neg_pos.2 hx), pos_pos' (neg_pos.2 hz), pos_neg' hx]
    rw [show y + -x * -z - 0 * pos z = y + x * z by ring]
    refine ⟨by have := abs_sub_ge (x * z) (-y); rw [abs_neg, show -y - x * z = -(y + x * z) by ring,
      abs_neg] at this; linarith, fun hy => ?_⟩
    have hy' : 0 ≤ y := by nlinarith
    rw [abs_of_nonneg hy', abs_of_pos hxz, abs_of_nonneg (by nlinarith)]
  · have hz : 0 < z := by nlinarith
    rw [pos_neg' (neg_neg_of_pos hx), pos_pos' hx, pos_pos' hz]
    rw [show y + 0 * pos (-z) - x * z = y - x * z by ring]
    refine ⟨by have := abs_sub_ge (x * z) y; linarith, fun hy => ?_⟩
    have hy' : y ≤ 0 := by nlinarith
    rw [abs_of_nonpos hy', abs_of_pos hxz, abs_of_nonpos (by nlinarith)]; ring_nf; linarith

/-- Mutation at vertex `2` when both edges at `2` point the same way (`0 < y z`). -/
lemma mut_two {x y z : ℤ} (hyz : 0 < y * z) :
    ∃ x', mutate 2 (cycQ x y z) = cycQ x' (-y) (-z) ∧ |y * z| - |x| ≤ |x'| ∧
      (x * y ≤ 0 → |x| + |y * z| ≤ |x'|) := by
  rw [mutate_two_cycQ]
  refine ⟨_, rfl, ?_⟩
  rcases lt_or_gt_of_ne (show y ≠ 0 by rintro rfl; simp at hyz) with hy | hy
  · have hz : z < 0 := by nlinarith
    rw [pos_pos' (neg_pos.2 hy), pos_pos' (neg_pos.2 hz), pos_neg' hy]
    rw [show x + -y * -z - 0 * pos z = x + y * z by ring]
    refine ⟨by have := abs_sub_ge (y * z) (-x); rw [abs_neg, show -x - y * z = -(x + y * z) by ring,
      abs_neg] at this; linarith, fun hx => ?_⟩
    have hx' : 0 ≤ x := by nlinarith
    rw [abs_of_nonneg hx', abs_of_pos hyz, abs_of_nonneg (by nlinarith)]
  · have hz : 0 < z := by nlinarith
    rw [pos_neg' (neg_neg_of_pos hy), pos_pos' hy, pos_pos' hz]
    rw [show x + 0 * pos (-z) - y * z = x - y * z by ring]
    refine ⟨by have := abs_sub_ge (y * z) x; linarith, fun hx => ?_⟩
    have hx' : x ≤ 0 := by nlinarith
    rw [abs_of_nonpos hx', abs_of_pos hyz, abs_of_nonpos (by nlinarith)]; ring_nf; linarith

lemma big_of_grow_z {x y z z' : ℤ} (h : Big3 x y z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : |z| < |z'|) :
    tot3 x y z < tot3 (-x) (-y) z' ∧ Big3 (-x) (-y) z' := by
  refine ⟨by unfold tot3; rw [abs_neg, abs_neg]; linarith, ?_, Or.inl ⟨neg_ne_zero.2 hx, neg_ne_zero.2 hy⟩⟩
  rw [abs_neg, abs_neg]
  rcases h.1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (by linarith))

lemma big_of_grow_y {x y z y' : ℤ} (h : Big3 x y z) (hx : x ≠ 0) (hz : z ≠ 0) (hy : |y| < |y'|) :
    tot3 x y z < tot3 (-x) y' (-z) ∧ Big3 (-x) y' (-z) := by
  refine ⟨by unfold tot3; rw [abs_neg, abs_neg]; linarith, ?_,
    Or.inr (Or.inr ⟨neg_ne_zero.2 hx, neg_ne_zero.2 hz⟩)⟩
  rw [abs_neg, abs_neg]
  rcases h.1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr h1)

lemma big_of_grow_x {x y z x' : ℤ} (h : Big3 x y z) (hy : y ≠ 0) (hz : z ≠ 0) (hx : |x| < |x'|) :
    tot3 x y z < tot3 x' (-y) (-z) ∧ Big3 x' (-y) (-z) := by
  refine ⟨by unfold tot3; rw [abs_neg, abs_neg]; linarith, ?_,
    Or.inr (Or.inl ⟨neg_ne_zero.2 hy, neg_ne_zero.2 hz⟩)⟩
  rw [abs_neg, abs_neg]
  rcases h.1 with h1 | h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

lemma ne_of_mul_pos_left {a b : ℤ} (h : 0 < a * b) : a ≠ 0 := by rintro rfl; simp at h
lemma ne_of_mul_pos_right {a b : ℤ} (h : 0 < a * b) : b ≠ 0 := by rintro rfl; simp at h

/-- Growth in one step (all cases except a path whose middle vertex is a source or a sink). -/
lemma grow3_one {x y z : ℤ} (h : Big3 x y z)
    (hc : (0 < x * y ∧ x * z ≤ 0) ∨ (0 < x * z ∧ x * y ≤ 0) ∨ (0 < y * z ∧ x * y ≤ 0) ∨
      (0 < x * y ∧ 0 < x * z)) : ∃ (ks : List (Fin 3)) (x' y' z' : ℤ),
    mutateSeq ks (cycQ x y z) = cycQ x' y' z' ∧ tot3 x y z < tot3 x' y' z' ∧ Big3 x' y' z' := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨z', hm, -, hg⟩ := mut_one h1
    exact ⟨[1], _, _, _, by simpa [mutateSeq] using hm,
      big_of_grow_z h (ne_of_mul_pos_left h1) (ne_of_mul_pos_right h1) (by have hp := abs_pos.2 (ne_of_gt h1); linarith [hg h2])⟩
  · obtain ⟨y', hm, -, hg⟩ := mut_zero h1
    exact ⟨[0], _, _, _, by simpa [mutateSeq] using hm,
      big_of_grow_y h (ne_of_mul_pos_left h1) (ne_of_mul_pos_right h1) (by have hp := abs_pos.2 (ne_of_gt h1); linarith [hg h2])⟩
  · obtain ⟨x', hm, -, hg⟩ := mut_two h1
    exact ⟨[2], _, _, _, by simpa [mutateSeq] using hm,
      big_of_grow_x h (ne_of_mul_pos_left h1) (ne_of_mul_pos_right h1) (by have hp := abs_pos.2 (ne_of_gt h1); linarith [hg h2])⟩
  · -- oriented 3-cycle: mutate at the vertex opposite the smallest edge
    have h3 : 0 < y * z := by nlinarith [mul_pos h1 h2, sq_nonneg x]
    have hx := ne_of_mul_pos_left h1; have hy := ne_of_mul_pos_right h1
    have hz := ne_of_mul_pos_right h2
    have ax := abs_pos.2 hx; have ay := abs_pos.2 hy; have az := abs_pos.2 hz
    have hmax := h.1
    rcases le_total |z| |x| with e1 | e1 <;> rcases le_total |z| |y| with e2 | e2
    · obtain ⟨z', hm, hg, -⟩ := mut_one (z := z) h1
      have : |z| + |z| < |x * y| := by
        rw [abs_mul]; rcases hmax with m | m | m <;> nlinarith
      exact ⟨[1], _, _, _, by simpa [mutateSeq] using hm, big_of_grow_z h hx hy (by linarith)⟩
    · -- `|y| ≤ |z| ≤ |x|`: `y` smallest
      obtain ⟨y', hm, hg, -⟩ := mut_zero (y := y) h2
      have : |y| + |y| < |x * z| := by
        rw [abs_mul]; rcases hmax with m | m | m <;> nlinarith
      exact ⟨[0], _, _, _, by simpa [mutateSeq] using hm, big_of_grow_y h hx hz (by linarith)⟩
    · -- `|x| ≤ |z| ≤ |y|`: `x` smallest
      obtain ⟨x', hm, hg, -⟩ := mut_two (x := x) h3
      have : |x| + |x| < |y * z| := by
        rw [abs_mul]; rcases hmax with m | m | m <;> nlinarith
      exact ⟨[2], _, _, _, by simpa [mutateSeq] using hm, big_of_grow_x h hy hz (by linarith)⟩
    · rcases le_total |x| |y| with e3 | e3
      · obtain ⟨x', hm, hg, -⟩ := mut_two (x := x) h3
        have : |x| + |x| < |y * z| := by
          rw [abs_mul]; rcases hmax with m | m | m <;> nlinarith
        exact ⟨[2], _, _, _, by simpa [mutateSeq] using hm, big_of_grow_x h hy hz (by linarith)⟩
      · obtain ⟨y', hm, hg, -⟩ := mut_zero (y := y) h2
        have : |y| + |y| < |x * z| := by
          rw [abs_mul]; rcases hmax with m | m | m <;> nlinarith
        exact ⟨[0], _, _, _, by simpa [mutateSeq] using hm, big_of_grow_y h hx hz (by linarith)⟩

lemma pos_zero' : pos (0 : ℤ) = 0 := by simp [pos]

/-- **Growth**: every connected 3-vertex quiver with an entry `≥ 3` in absolute value has a mutation
sequence strictly increasing `|x| + |y| + |z|` and preserving these properties. -/
lemma grow3 {x y z : ℤ} (h : Big3 x y z) : ∃ (ks : List (Fin 3)) (x' y' z' : ℤ),
    mutateSeq ks (cycQ x y z) = cycQ x' y' z' ∧ tot3 x y z < tot3 x' y' z' ∧ Big3 x' y' z' := by
  by_cases hc : (0 < x * y ∧ x * z ≤ 0) ∨ (0 < x * z ∧ x * y ≤ 0) ∨ (0 < y * z ∧ x * y ≤ 0) ∨
      (0 < x * y ∧ 0 < x * z)
  · exact grow3_one h hc
  push_neg at hc
  obtain ⟨c1, c0, c2, cyc⟩ := hc
  have hxy : x * y ≤ 0 := by
    by_contra hp; push_neg at hp
    exact absurd (cyc hp) (not_le.2 (by by_contra hq; push_neg at hq; exact absurd (c1 hp) (not_lt.2 hq)))
  have hxz : x * z ≤ 0 := by by_contra hp; push_neg at hp; exact absurd (c0 hp) (not_lt.2 hxy)
  have hyz : y * z ≤ 0 := by by_contra hp; push_neg at hp; exact absurd (c2 hp) (not_lt.2 hxy)
  have reduce : ∀ (k : Fin 3) (a b c : ℤ), mutate k (cycQ x y z) = cycQ a b c → tot3 a b c = tot3 x y z →
      Big3 a b c → ((0 < a * b ∧ a * c ≤ 0) ∨ (0 < a * c ∧ a * b ≤ 0) ∨ (0 < b * c ∧ a * b ≤ 0) ∨
        (0 < a * b ∧ 0 < a * c)) → ∃ (ks : List (Fin 3)) (x' y' z' : ℤ),
        mutateSeq ks (cycQ x y z) = cycQ x' y' z' ∧ tot3 x y z < tot3 x' y' z' ∧ Big3 x' y' z' := by
    intro k a b c hm ht hb hc'
    obtain ⟨ks, x', y', z', hm', ht', hb'⟩ := grow3_one hb hc'
    refine ⟨k :: ks, x', y', z', ?_, by rw [← ht]; exact ht', hb'⟩
    simp only [mutateSeq, List.foldl_cons] at hm' ⊢
    rw [hm]; exact hm'
  rcases h.2 with ⟨hx, hy⟩ | ⟨hy, hz⟩ | ⟨hx, hz⟩
  · -- `z = 0`, `x y < 0`
    have hlt : x * y < 0 := lt_of_le_of_ne hxy (mul_ne_zero hx hy)
    have hz : z = 0 := by
      by_contra hz
      have h1 : 0 ≤ (x * z) * (y * z) := mul_nonneg_of_nonpos_of_nonpos hxz hyz
      have h2 : (x * z) * (y * z) = (x * y) * (z * z) := by ring
      have h3 : (x * y) * (z * z) < 0 := mul_neg_of_neg_of_pos hlt (mul_self_pos.2 hz)
      linarith
    subst hz
    have hc : 0 < -x * y := by linarith [neg_mul x y]
    refine reduce 0 (-x) y 0 ?_ ?_ ?_ (Or.inl ⟨hc, by simp⟩)
    · rw [mutate_zero_cycQ]; simp [pos_zero']
    · unfold tot3; rw [abs_neg]
    · refine ⟨?_, Or.inl ⟨neg_ne_zero.2 hx, hy⟩⟩
      rw [abs_neg]; rcases h.1 with m | m | m
      · exact Or.inl m
      · exact Or.inr (Or.inl m)
      · simp at m
  · -- `x = 0`, `y z < 0`
    have hlt : y * z < 0 := lt_of_le_of_ne hyz (mul_ne_zero hy hz)
    have hx : x = 0 := by
      by_contra hx
      have h1 : 0 ≤ (x * y) * (x * z) := mul_nonneg_of_nonpos_of_nonpos hxy hxz
      have h2 : (x * y) * (x * z) = (y * z) * (x * x) := by ring
      have h3 : (y * z) * (x * x) < 0 := mul_neg_of_neg_of_pos hlt (mul_self_pos.2 hx)
      linarith
    subst hx
    have hc : 0 < -y * z := by linarith [neg_mul y z]
    refine reduce 1 0 (-y) z ?_ ?_ ?_ (Or.inr (Or.inr (Or.inl ⟨hc, by simp⟩)))
    · rw [mutate_one_cycQ]; simp [pos_zero']
    · unfold tot3; rw [abs_neg]
    · refine ⟨?_, Or.inr (Or.inl ⟨neg_ne_zero.2 hy, hz⟩)⟩
      rw [abs_neg]; rcases h.1 with m | m | m
      · simp at m
      · exact Or.inr (Or.inl m)
      · exact Or.inr (Or.inr m)
  · -- `y = 0`, `x z < 0`
    have hlt : x * z < 0 := lt_of_le_of_ne hxz (mul_ne_zero hx hz)
    have hy : y = 0 := by
      by_contra hy
      have h1 : 0 ≤ (x * y) * (y * z) := mul_nonneg_of_nonpos_of_nonpos hxy hyz
      have h2 : (x * y) * (y * z) = (x * z) * (y * y) := by ring
      have h3 : (x * z) * (y * y) < 0 := mul_neg_of_neg_of_pos hlt (mul_self_pos.2 hy)
      linarith
    subst hy
    have hc : 0 < x * -z := by linarith [mul_neg x z]
    refine reduce 2 x 0 (-z) ?_ ?_ ?_ (Or.inr (Or.inl ⟨hc, by simp⟩))
    · rw [mutate_two_cycQ]; simp [pos_zero']
    · unfold tot3; rw [abs_neg]
    · refine ⟨?_, Or.inr (Or.inr ⟨hx, neg_ne_zero.2 hz⟩)⟩
      rw [abs_neg]; rcases h.1 with m | m | m
      · exact Or.inl m
      · simp at m
      · exact Or.inr (Or.inr m)

lemma unbounded3 {x y z : ℤ} (h : Big3 x y z) (N : ℕ) : ∃ (ks : List (Fin 3)) (x' y' z' : ℤ),
    mutateSeq ks (cycQ x y z) = cycQ x' y' z' ∧ tot3 x y z + N ≤ tot3 x' y' z' ∧ Big3 x' y' z' := by
  induction N with
  | zero => exact ⟨[], x, y, z, rfl, by simp, h⟩
  | succ N ih =>
    obtain ⟨ks, x', y', z', hm, ht, hb⟩ := ih
    obtain ⟨ks', x'', y'', z'', hm', ht', hb'⟩ := grow3 hb
    refine ⟨ks ++ ks', x'', y'', z'', by rw [mutateSeq_append, hm, hm'], by push_cast; linarith, hb'⟩

/-- A connected 3-vertex quiver with an entry `≥ 3` in absolute value is mutation-infinite. -/
theorem three_not_mutFinite {x y z : ℤ} (h : Big3 x y z) : ¬ MutFinite (cycQ x y z) := by
  intro hfin
  have hb := (hfin.image (fun M : Mat 3 => |M 0 1| + |M 1 2| + |M 2 0|)).bddAbove
  obtain ⟨K, hK⟩ := hb
  obtain ⟨ks, x', y', z', hm, ht, -⟩ := unbounded3 h (K - tot3 x y z + 1).toNat
  have hmem : |cycQ x' y' z' 0 1| + |cycQ x' y' z' 1 2| + |cycQ x' y' z' 2 0| ≤ K :=
    hK ⟨_, ⟨ks, hm.symm⟩, rfl⟩
  have e : |cycQ x' y' z' 0 1| + |cycQ x' y' z' 1 2| + |cycQ x' y' z' 2 0| = tot3 x' y' z' := by
    simp [cycQ, tot3]
  rw [e] at hmem
  have := Int.self_le_toNat (K - tot3 x y z + 1)
  omega

/-- In a connected quiver, a set containing `a` but not `b` has an edge leaving it. -/
lemma exists_edge_out {n : ℕ} {B : Mat n} (hB : QConn B) (S : Fin n → Prop) {a b : Fin n} (ha : S a)
    (hb : ¬ S b) : ∃ c d, S c ∧ ¬ S d ∧ B c d ≠ 0 := by
  have := hB a b
  induction this with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : S c
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

/-- **[FeST, Thm 2.6]** ([DO, Cor 3]): a connected quiver with at least 3 vertices is mutation-finite iff
every quiver in its mutation class has all entries of absolute value at most 2. -/
theorem fest_thm_2_6 {n : ℕ} (B : Mat n) (hB : IsSkew B) (hconn : QConn B) (hn : 3 ≤ n) :
    MutFinite B ↔ ∀ (ks : List (Fin n)) (i j : Fin n), |mutateSeq ks B i j| ≤ 2 := by
  constructor
  · intro hfin ks i j
    by_contra hbig
    push_neg at hbig
    set B' := mutateSeq ks B with hB'
    have hskew : IsSkew B' := mutateSeq_isSkew ks hB
    have hcon : QConn B' := isConnected_mutateSeq hconn ks
    have hfin' : MutFinite B' := by
      refine hfin.subset ?_
      rintro M ⟨ls, rfl⟩
      exact ⟨ks ++ ls, by rw [hB']; exact (mutateSeq_append ks ls B).symm⟩
    have hij : i ≠ j := by
      rintro rfl; have := hskew i i; have h0 : B' i i = 0 := by linarith
      rw [h0] at hbig; simp at hbig
    -- a third vertex
    obtain ⟨w0, hw0⟩ : ∃ w0 : Fin n, w0 ≠ i ∧ w0 ≠ j := by
      by_contra hno; push_neg at hno
      have : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun w _ => by
        by_cases h : w = i
        · simp [h]
        · simp [hno w h]
      have := Finset.card_le_card this
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := i) (b := j)
      omega
    obtain ⟨c, w, hc, hw, hcw⟩ := exists_edge_out hcon (fun v => v = i ∨ v = j) (Or.inl rfl)
      (show ¬ (w0 = i ∨ w0 = j) by tauto)
    push_neg at hw
    have e : Function.Injective ![i, j, w] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    have hS := hfin'.submatrix ⟨_, e⟩
    set S := B'.submatrix (⟨_, e⟩ : Fin 3 ↪ Fin n) (⟨_, e⟩ : Fin 3 ↪ Fin n) with hSdef
    have hSskew : IsSkew S := fun a b => hskew _ _
    rw [eq_cycQ_of_isSkew hSskew] at hS
    refine three_not_mutFinite ?_ hS
    have h01 : S 0 1 = B' i j := rfl
    have h12 : S 1 2 = B' j w := rfl
    have h20 : S 2 0 = B' w i := rfl
    have hx0 : S 0 1 ≠ 0 := by rw [h01]; intro h0; rw [h0] at hbig; simp at hbig
    refine ⟨Or.inl (by rw [h01]; exact hbig), ?_⟩
    rcases hc with rfl | rfl
    · right; right
      refine ⟨hx0, ?_⟩
      rw [h20, hskew]; exact neg_ne_zero.2 hcw
    · left
      exact ⟨hx0, by rw [h12]; exact hcw⟩
  · intro h
    exact mutFinite_of_bounded (fun ks i j => h ks i j)

end QuiverMutation.FeST
