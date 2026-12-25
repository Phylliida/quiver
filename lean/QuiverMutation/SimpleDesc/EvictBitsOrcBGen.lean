import QuiverMutation.SimpleDesc.EvictBitsOrcBVal
import QuiverMutation.SimpleDesc.EvictBitsOrcMain

/-!
# LEVICT bit costs: operand bounds of the sorts and of the model totals

* The merges and sorts record only the bounds they are given or `lq` of their input (`mx_msortB`, `mx_bucketB`,
  `mx_dtBucketB`, `mx_stepDB`, `mx_sortSelB`).
* Sizes from denominator bounds (`hq_le_of_denB`, `lq_map_ofFn_le`) and the keys of the bucket merges
  (`DenB.dkey`, `DenB.negAbs`).
* **The model totals record at most their a-priori bound**: `mx_totAtB2`, `mx_totDtB2` (from `totAt_bits`,
  `totDt_bits`), `mx_totAB`, `mx_totDB` (from the coordinate bounds `lamOf_denB`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### Merges and sorts -/

lemma mx_mergeXB (X : ℕ) (l₁ l₂ : List ℚ) : (mergeXB X l₁ l₂).mx ≤ X := by simp [mergeXB]

lemma mx_mergeAllXB (X : ℕ) : ∀ rs : List (List ℚ), (mergeAllXB X rs).mx ≤ X
  | [] => by simp [mergeAllXB]
  | r :: rs => by
    simp only [mergeAllXB, BC.mx_bind]
    exact max_le (mx_mergeAllXB X rs) (mx_mergeXB _ _ _)

lemma lq_append (l₁ l₂ : List ℚ) : lq (l₁ ++ l₂) = lq l₁ + lq l₂ := by
  simp [lq, List.map_append, List.sum_append]

lemma lq_take_le (l : List ℚ) (k : ℕ) : lq (l.take k) ≤ lq l := by
  have := lq_append (l.take k) (l.drop k); rw [List.take_append_drop] at this; omega

lemma lq_drop_le (l : List ℚ) (k : ℕ) : lq (l.drop k) ≤ lq l := by
  have := lq_append (l.take k) (l.drop k); rw [List.take_append_drop] at this; omega

lemma mx_runsB (l : List ℚ) : (runsB l).mx ≤ lq l := by simp [runsB]

lemma mx_sortRunsB (l : List ℚ) : (sortRunsB l).mx ≤ lq l := by
  simp only [sortRunsB, BC.mx_bind]
  exact max_le (mx_runsB l) (mx_mergeAllXB _ _)

lemma mx_msortB : ∀ (N : ℕ) (l : List ℚ), l.length ≤ N → (msortB l).mx ≤ lq l
  | 0, l, hl => by rw [msortB, dif_pos (by omega)]; simp
  | N + 1, l, hl => by
    rw [msortB]
    by_cases h : l.length < 2
    · rw [dif_pos h]; simp
    · rw [dif_neg h]
      have h1 : (l.take (l.length / 2)).length ≤ N := by simp only [List.length_take]; omega
      have h2 : (l.drop (l.length / 2)).length ≤ N := by simp only [List.length_drop]; omega
      simp only [BC.mx_bind, mx_btick]
      refine max_le le_rfl (max_le ?_ (max_le ?_ (mx_mergeXB _ _ _)))
      · exact le_trans (mx_msortB N _ h1) (lq_take_le _ _)
      · exact le_trans (mx_msortB N _ h2) (lq_drop_le _ _)

lemma mx_msortB' (l : List ℚ) : (msortB l).mx ≤ lq l := mx_msortB _ l le_rfl

lemma mx_bucketAuxB (X : ℕ) (rs : List (List ℚ)) : ∀ bs : List ℕ, (bucketAuxB X rs bs).mx ≤ X
  | [] => by simp [bucketAuxB]
  | b :: bs => by
    simp only [bucketAuxB, BC.mx_bind]
    exact max_le (mx_mergeAllXB _ _) (max_le (mx_bucketAuxB X rs bs) (mx_mergeXB _ _ _))

lemma mx_bucketB (Xl : List ℚ) (B : ℕ) : (bucketB Xl B).mx ≤ lq Xl + lq (Xl.map frac) + B + 1 := by
  simp only [bucketB, BC.mx_bind, mx_btick]
  refine max_le (le_trans (mx_runsB Xl) (by omega)) (max_le le_rfl (le_trans (mx_bucketAuxB _ _ _) (by omega)))

lemma mx_dtBucketB (Xl : List ℚ) : (dtBucketB Xl).mx ≤ lq Xl + lq (Xl.map rres) + lq (Xl.map dkey) +
    lq (Xl.map fun x => frac (dkey x)) + (Xl.map fun x => lv (dkey x)).sum + 1 := by
  simp only [dtBucketB, BC.mx_bind, mx_btick]
  refine max_le (le_trans (mx_runsB Xl) (by omega)) (max_le le_rfl (le_trans (mx_bucketAuxB _ _ _) (by omega)))

lemma mx_stepDB (Xl : List ℚ) : (stepDB Xl).mx ≤ lq Xl + lq (Xl.map negAbs) := by
  simp only [stepDB, BC.mx_bind, mx_btick]
  refine max_le (le_trans (mx_runsB Xl) (by omega)) (max_le le_rfl (le_trans (mx_mergeAllXB _ _) (by omega)))

lemma mx_sortSelB (l : List ℚ) : (sortSelB l).mx ≤ lq l := by
  simp only [sortSelB, BC.mx_bind, mx_btick]
  refine max_le le_rfl ?_
  split_ifs
  · exact mx_sortRunsB l
  · exact mx_msortB' l

/-! ### Sizes from denominator bounds -/

lemma hq_le_of_denB {x : ℚ} {D M : ℤ} (h : DenB x D M) : (hq x : ℤ) ≤ D + M := by
  obtain ⟨h1, h2, -⟩ := h.bits
  have : ((x.num.natAbs : ℕ) : ℤ) = |x.num| := Int.natCast_natAbs _
  simp only [hq, Nat.cast_add, this]; linarith

lemma rb_denB {y : ℚ} {V : ℤ} (h : RB y V) : DenB y y.den |y.num| ∧ (y.den : ℤ) ≤ V ∧ |y.num| ≤ V :=
  ⟨⟨by exact_mod_cast y.pos, y.num, by push_cast; rw [mul_comm, Rat.mul_den_eq_num], le_of_eq rfl⟩, h.1, h.2.1⟩

lemma hq_le_of_rb {y : ℚ} {V : ℤ} (h : RB y V) : (hq y : ℤ) ≤ 2 * V := by
  have := hq_le_of_denB (rb_denB h).1; linarith [h.1, h.2.1]

lemma lq_le_of_mem {l : List ℚ} {V : ℤ} (h : ∀ y ∈ l, (hq y : ℤ) ≤ V) : (lq l : ℤ) ≤ l.length * V := by
  induction l with
  | nil => simp [lq]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem a hy)
    simp only [lq, List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_succ] at h2 ⊢
    linarith

lemma lq_map_ofFn_le {r : ℕ} (f : Fin r → ℚ) (g : ℚ → ℚ) {V : ℤ} (h : ∀ t, (hq (g (f t)) : ℤ) ≤ V) :
    (lq ((List.ofFn f).map g) : ℤ) ≤ r * V := by
  have := lq_le_of_mem (l := (List.ofFn f).map g) (V := V) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
    exact h t
  simpa using this

lemma lq_ofFn_le {r : ℕ} (f : Fin r → ℚ) {V : ℤ} (h : ∀ t, (hq (f t) : ℤ) ≤ V) :
    (lq (List.ofFn f) : ℤ) ≤ r * V := by
  simpa using lq_map_ofFn_le f id h

lemma sum_map_ofFn_le {r : ℕ} (f : Fin r → ℚ) (g : ℚ → ℕ) {V : ℤ} (h : ∀ t, (g (f t) : ℤ) ≤ V) :
    ((((List.ofFn f).map g).sum : ℕ) : ℤ) ≤ r * V := by
  rw [List.map_ofFn, List.sum_ofFn]
  push_cast
  calc ∑ t, (g (f t) : ℤ) ≤ ∑ _t : Fin r, V := sum_le_sum fun t _ => h t
    _ = r * V := by simp

lemma DenB.dkey' {x : ℚ} {D M : ℤ} (h : DenB x D M) : DenB (dkey x) (2 * D) (2 * M + D) := by
  have hx := h.scale (E := 2) two_pos
  have hh : DenB (1 / 2 : ℚ) (2 * D) D := ⟨by linarith [h.1], D, by push_cast; field_simp, le_of_eq (abs_of_pos h.1)⟩
  unfold dkey
  split_ifs
  · exact ((hx.congrD (mul_comm D 2)).add hh).mono (by linarith [h.nonneg, h.1])
  · exact ((hh.sub (hx.congrD (mul_comm D 2)))).mono (by linarith [h.nonneg, h.1])

lemma DenB.negAbs' {x : ℚ} {D M : ℤ} (h : DenB x D M) : DenB (negAbs x) D M := h.abs.neg

lemma lv_le_of_denB {x : ℚ} {D M : ℤ} (h : DenB x D M) : (lv x : ℤ) ≤ M + 1 := by
  have := h.floor_le
  simp only [lv]; rw [Int.natCast_natAbs]; exact this

lemma abs_le_nrmO {J : Type} [Fintype J] (p : J → ℤ) (j : J) : |p j| ≤ (nrmO p : ℤ) := by
  have h : (p j).natAbs ≤ nrmO p := Finset.single_le_sum (f := fun j => (p j).natAbs) (fun _ _ => Nat.zero_le _)
    (mem_univ j)
  rw [← Int.natCast_natAbs]; exact_mod_cast h

/-! ### Arithmetic -/

lemma arith_at {B r : ℤ} (hB : 4 ≤ B) (hr0 : 0 ≤ r) (hr : r ≤ B) :
    r * (2 * B) + r * (2 * B ^ 3) + r * B + 1 + r * (2 * B) ≤ 2 * B ^ 16 := by
  have h1 : B ≤ B ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h2 : r * (2 * B) + r * (2 * B ^ 3) + r * B + r * (2 * B) ≤ B * (7 * B ^ 3) := by nlinarith
  have h3 : B * (7 * B ^ 3) + 1 ≤ 8 * B ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 4]
  have h4 : (8 : ℤ) * B ^ 4 ≤ 2 * B ^ 16 := by
    have : (4 : ℤ) ≤ B ^ 12 := le_trans hB (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 4]
  nlinarith

lemma arith_dt {B r : ℤ} (hB : 8 ≤ B) (hr0 : 0 ≤ r) (hr : r ≤ B) (V : ℤ) (hV : V ≤ 3 * B ^ 3) :
    r * V + 1 ≤ 2 * B ^ 12 := by
  have h1 : r * V ≤ B * (3 * B ^ 3) := by
    rcases le_or_gt 0 V with hV0 | hV0
    · exact mul_le_mul hr hV hV0 (by linarith)
    · nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 3]
  have h3 : B * (3 * B ^ 3) + 1 ≤ 4 * B ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 4]
  have h4 : (4 : ℤ) * B ^ 4 ≤ 2 * B ^ 12 := by
    have : (2 : ℤ) ≤ B ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℤ) ≤ B) (by norm_num))
    nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 4]
  nlinarith

lemma arith_pow4 {B r V : ℤ} (hB : 1 ≤ B) (hr0 : 0 ≤ r) (hr : r ≤ B) (hV0 : 0 ≤ V) (hV : V ≤ B ^ 3) :
    r * V ≤ 2 * B ^ 4 := by
  have : r * V ≤ B * B ^ 3 := mul_le_mul hr hV hV0 (by linarith)
  nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 4]

end QuiverMutation.SimpleDesc.EvictSort5
