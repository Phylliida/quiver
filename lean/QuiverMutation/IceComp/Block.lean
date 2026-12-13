import QuiverMutation.IceComp.Defs

/-!
# The block lemma

`docs/mutation-equivalence/orbit/ICEC-PROOF.md`, Lemma 3.1 (= `ICE.md` §1): firing a whole block `i`
of a base matrix toggles the orientations incident to `i` and reflects the data,
`x_j ↦ x_j − A_ij x_i` (`block_move`).
-/

namespace IceComp

open Tang Matrix QuiverMutation

section Indep

variable {ι : Type*} [DecidableEq ι]

/-- **Mutating pairwise non-adjacent vertices** (arbitrary index type): incident entries are negated,
the others receive the sum of the corrections computed from the original entries. -/
theorem gmutateSeq_indep : ∀ (ks : List ι) (B : Matrix ι ι ℤ), ks.Nodup → (∀ a ∈ ks, ∀ b ∈ ks, B a b = 0) →
    ∀ x y, gmutateSeq ks B x y =
      if x ∈ ks ∨ y ∈ ks then -B x y else B x y + (ks.map fun k => corr (B x k) (B k y)).sum
  | [], B, _, _, x, y => by simp [gmutateSeq]
  | k :: ks, B, hnd, hz, x, y => by
    have hkks : k ∉ ks := (List.nodup_cons.1 hnd).1
    have hnd' : ks.Nodup := (List.nodup_cons.1 hnd).2
    have hzk : ∀ b ∈ ks, B k b = 0 ∧ B b k = 0 := fun b hb =>
      ⟨hz k (by simp) b (by simp [hb]), hz b (by simp [hb]) k (by simp)⟩
    have hz' : ∀ a ∈ ks, ∀ b ∈ ks, gmutate k B a b = 0 := by
      intro a ha b hb
      have hak : a ≠ k := fun h => hkks (h ▸ ha)
      have hbk : b ≠ k := fun h => hkks (h ▸ hb)
      rw [gmutate_apply_of_ne hak hbk, hz a (by simp [ha]) b (by simp [hb]), (hzk a ha).2,
        corr_zero_left, add_zero]
    have hstep : gmutateSeq (k :: ks) B = gmutateSeq ks (gmutate k B) := rfl
    rw [hstep, gmutateSeq_indep ks (gmutate k B) hnd' hz' x y]
    by_cases hxy : x ∈ ks ∨ y ∈ ks
    · rw [if_pos hxy, if_pos (by simp; tauto)]
      congr 1
      rw [gmutate_apply]
      by_cases hk : x = k ∨ y = k
      · rw [if_pos hk]
        have : B x y = 0 := by
          rcases hk with rfl | rfl
          · rcases hxy with h | h
            · exact absurd h hkks
            · exact (hzk y h).1
          · rcases hxy with h | h
            · exact (hzk x h).2
            · exact absurd h hkks
        rw [this, neg_zero]
      · rw [if_neg hk]
        rcases hxy with h | h
        · rw [(hzk x h).2, corr_zero_left, add_zero]
        · rw [(hzk y h).1, corr_zero_right, add_zero]
    · rw [if_neg hxy]
      by_cases hk : x = k ∨ y = k
      · rw [if_pos (by simp; tauto), gmutate_apply, if_pos hk]
        have h0 : (ks.map fun k' => corr (gmutate k B x k') (gmutate k B k' y)).sum = 0 := by
          apply List.sum_eq_zero
          intro t ht
          obtain ⟨k', hk', rfl⟩ := List.mem_map.1 ht
          have hk'k : k' ≠ k := fun h => hkks (h ▸ hk')
          rcases hk with rfl | rfl
          · rw [gmutate_apply_left, (hzk k' hk').1, neg_zero, corr_zero_left]
          · rw [gmutate_apply_right, (hzk k' hk').2, neg_zero, corr_zero_right]
        rw [h0, add_zero]
      · rw [if_neg (by simp; tauto)]
        have hxk : x ≠ k := fun h => hk (Or.inl h)
        have hyk : y ≠ k := fun h => hk (Or.inr h)
        rw [gmutate_apply_of_ne hxk hyk, List.map_cons, List.sum_cons]
        have hmap : (ks.map fun k' => corr (gmutate k B x k') (gmutate k B k' y)) =
            ks.map fun k' => corr (B x k') (B k' y) := by
          apply List.map_congr_left
          intro k' hk'
          have hk'k : k' ≠ k := fun h => hkks (h ▸ hk')
          rw [gmutate_col_of_zero (Ne.symm hk'k) (hzk k' hk').1,
            gmutate_row_of_zero (Ne.symm hk'k) (hzk k' hk').2]
        rw [hmap]; ring

end Indep

/-! ### Corrections as `(p|q| + |p|q)/2` -/

lemma two_corr (p q : ℤ) : 2 * corr p q = p * |q| + |p| * q := by
  unfold corr pos
  rcases le_total p 0 with hp | hp <;> rcases le_total q 0 with hq | hq <;>
    simp [max_eq_left, max_eq_right, abs_of_nonneg, abs_of_nonpos, hp, hq, neg_nonneg.2] <;> ring

/-! ### Block sums -/

section Sums

variable {L c : ℤ}

lemma sum_eps_Mv (hc : c % 4 = 2) (b : Fin 8) : ∑ a, eps a * Mv L c a b = 0 := by
  have h : 4 * ∑ a, eps a * Mv L c a b = ∑ a, eps a * M4 L c a b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← four_mul_Mv L c hc]; ring
  have h2 : ∑ a, eps a * M4 L c a b = 0 := by simp [Fin.sum_univ_eight, M4, eps, hh, uu]; ring
  omega

lemma sum_uu_Mv (hc : c % 4 = 2) (b : Fin 8) : ∑ a, uu a * Mv L c a b = -2 * c * uu b := by
  have h : 4 * ∑ a, uu a * Mv L c a b = ∑ a, uu a * M4 L c a b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← four_mul_Mv L c hc]; ring
  have h2 : ∑ a, uu a * M4 L c a b = -8 * c * uu b := by
    simp [Fin.sum_univ_eight, M4, hh, uu]; fin_cases b <;> simp <;> ring
  linarith

lemma sum_eps_Mv_Mv {c' : ℤ} (hc : c % 4 = 2) (hc' : c' % 4 = 2) (b d : Fin 8) :
    ∑ a, eps a * Mv L c b a * Mv L c' a d = 0 := by
  have h : 16 * ∑ a, eps a * Mv L c b a * Mv L c' a d = ∑ a, eps a * M4 L c b a * M4 L c' a d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← four_mul_Mv L c hc, ← four_mul_Mv L c' hc']; ring
  have h2 : ∑ a, eps a * M4 L c b a * M4 L c' a d = 0 := by
    simp [Fin.sum_univ_eight, M4, eps, hh, uu]; ring
  omega

lemma Mv_pos (hc : c % 4 = 2) {a b : Fin 8} (h : 0 < M4 L c a b) : 0 < Mv L c a b := by
  have := four_mul_Mv L c hc a b; omega

lemma abs_sign_mul {s : ℤ} (hs : s = 1 ∨ s = -1) (t : ℤ) : |s * t| = |t| := by
  rcases hs with rfl | rfl <;> simp

end Sums

/-! ### The block lemma -/

variable {m : ℕ}

lemma mem_blk {i : Fin m} {y : Idx m} : y ∈ blk i ↔ ∃ a, y = some (i, a) := by
  unfold blk; rw [List.mem_ofFn]
  constructor <;> rintro ⟨a, h⟩ <;> exact ⟨a, h.symm⟩

@[simp] lemma some_mem_blk {i l : Fin m} {c : Fin 8} : some (l, c) ∈ blk i ↔ l = i := by
  rw [mem_blk]; constructor
  · rintro ⟨a, h⟩; cases h; rfl
  · rintro rfl; exact ⟨c, rfl⟩

@[simp] lemma none_not_mem_blk {i : Fin m} : (none : Idx m) ∉ blk i := by
  rw [mem_blk]; rintro ⟨a, h⟩; cases h

lemma blk_nodup (i : Fin m) : (blk i).Nodup :=
  List.nodup_ofFn.2 fun a b h => by cases h; rfl

lemma sum_blk (i : Fin m) (g : Idx m → ℤ) : ((blk i).map g).sum = ∑ a, g (some (i, a)) := by
  rw [blk, List.map_ofFn, List.sum_ofFn]; rfl

variable {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o : Fin m → Fin m → ℤ}

lemma IsOrient.sign (ho : IsOrient o) {i j : Fin m} (h : i ≠ j) : o i j = 1 ∨ o i j = -1 := (ho i j h).2

/-- Data-row corrections (`ICEC-PROOF.md` §3, data row). -/
lemma data_sum (hA : PairHyp A L) (ho : IsOrient o) (x : Fin m → ℤ) {i l : Fin m} (hl : l ≠ i) (c : Fin 8) :
    ∑ a, corr (x i * uu a) (o i l * eps a * eps c * Mv L (A i l) a c) = -(A i l * x i * uu c) := by
  have hmod := hA.mod4 i l (Ne.symm hl)
  have key : ∀ a, 2 * corr (x i * uu a) (o i l * eps a * eps c * Mv L (A i l) a c) =
      x i * (uu a * Mv L (A i l) a c) + |x i| * (o i l * eps c) * (eps a * Mv L (A i l) a c) := by
    intro a
    have hM := Mv_pos hmod (hA.pos i l (Ne.symm hl) a c)
    rw [two_corr, abs_mul (x i), abs_uu, mul_one]
    have : |o i l * eps a * eps c * Mv L (A i l) a c| = Mv L (A i l) a c := by
      rw [show o i l * eps a * eps c * Mv L (A i l) a c = o i l * (eps a * (eps c * Mv L (A i l) a c)) by ring,
        abs_sign_mul (ho.sign (Ne.symm hl)), abs_mul, abs_eps, one_mul, abs_mul, abs_eps, one_mul,
        abs_of_pos hM]
    rw [this]; ring
  have h2 : 2 * ∑ a, corr (x i * uu a) (o i l * eps a * eps c * Mv L (A i l) a c) =
      x i * ∑ a, uu a * Mv L (A i l) a c + |x i| * (o i l * eps c) * ∑ a, eps a * Mv L (A i l) a c := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => key a
  rw [sum_uu_Mv hmod, sum_eps_Mv hmod, mul_zero, add_zero] at h2
  linarith

/-- Data-column corrections. -/
lemma data_sum' (hA : PairHyp A L) (ho : IsOrient o) (x : Fin m → ℤ) {i j : Fin m} (hj : j ≠ i) (b : Fin 8) :
    ∑ a, corr (o j i * eps b * eps a * Mv L (A j i) b a) (-(x i * uu a)) = A j i * x i * uu b := by
  have hmod := hA.mod4 j i hj
  have key : ∀ a, 2 * corr (o j i * eps b * eps a * Mv L (A j i) b a) (-(x i * uu a)) =
      |x i| * (o j i * eps b) * (eps a * Mv L (A j i) a b) - x i * (uu a * Mv L (A j i) a b) := by
    intro a
    have hM := Mv_pos hmod (hA.pos j i hj a b)
    rw [two_corr, abs_neg, abs_mul (x i), abs_uu, mul_one, Mv_symm L _ b a]
    have : |o j i * eps b * eps a * Mv L (A j i) a b| = Mv L (A j i) a b := by
      rw [show o j i * eps b * eps a * Mv L (A j i) a b = o j i * (eps b * (eps a * Mv L (A j i) a b)) by ring,
        abs_sign_mul (ho.sign hj), abs_mul, abs_eps, one_mul, abs_mul, abs_eps, one_mul, abs_of_pos hM]
    rw [this]; ring
  have h2 : 2 * ∑ a, corr (o j i * eps b * eps a * Mv L (A j i) b a) (-(x i * uu a)) =
      |x i| * (o j i * eps b) * ∑ a, eps a * Mv L (A j i) a b - x i * ∑ a, uu a * Mv L (A j i) a b := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => key a
  rw [sum_uu_Mv hmod, sum_eps_Mv hmod, mul_zero, zero_sub] at h2
  linarith

/-- Principal corrections cancel (`M_ji D M_il = 0`). -/
lemma princ_sum (hA : PairHyp A L) (ho : IsOrient o) {i j l : Fin m} (hj : j ≠ i) (hl : l ≠ i) (b c : Fin 8) :
    ∑ a, corr (o j i * eps b * eps a * Mv L (A j i) b a) (o i l * eps a * eps c * Mv L (A i l) a c) = 0 := by
  have hm1 := hA.mod4 j i hj
  have hm2 := hA.mod4 i l (Ne.symm hl)
  have key : ∀ a, 2 * corr (o j i * eps b * eps a * Mv L (A j i) b a) (o i l * eps a * eps c * Mv L (A i l) a c) =
      (o j i * eps b + o i l * eps c) * (eps a * Mv L (A j i) b a * Mv L (A i l) a c) := by
    intro a
    have hM1 := Mv_pos hm1 (hA.pos j i hj b a)
    have hM2 := Mv_pos hm2 (hA.pos i l (Ne.symm hl) a c)
    have e1 : |o j i * eps b * eps a * Mv L (A j i) b a| = Mv L (A j i) b a := by
      rw [show o j i * eps b * eps a * Mv L (A j i) b a = o j i * (eps b * (eps a * Mv L (A j i) b a)) by ring,
        abs_sign_mul (ho.sign hj), abs_mul, abs_eps, one_mul, abs_mul, abs_eps, one_mul, abs_of_pos hM1]
    have e2 : |o i l * eps a * eps c * Mv L (A i l) a c| = Mv L (A i l) a c := by
      rw [show o i l * eps a * eps c * Mv L (A i l) a c = o i l * (eps a * (eps c * Mv L (A i l) a c)) by ring,
        abs_sign_mul (ho.sign (Ne.symm hl)), abs_mul, abs_eps, one_mul, abs_mul, abs_eps, one_mul,
        abs_of_pos hM2]
    rw [two_corr, e1, e2]; ring
  have h2 : 2 * ∑ a, corr (o j i * eps b * eps a * Mv L (A j i) b a) (o i l * eps a * eps c * Mv L (A i l) a c) =
      (o j i * eps b + o i l * eps c) * ∑ a, eps a * Mv L (A j i) b a * Mv L (A i l) a c := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => key a
  rw [sum_eps_Mv_Mv hm1 hm2, mul_zero] at h2
  linarith

/-- **Lemma 3.1 (block lemma).** -/
theorem block_move (hA : PairHyp A L) (ho : IsOrient o) (x : Fin m → ℤ) (i : Fin m) :
    gmutateSeq (blk i) (baseM A L o x) = baseM A L (togg o i) (rx A x i) := by
  have hz : ∀ a ∈ blk i, ∀ b ∈ blk i, baseM A L o x a b = 0 := by
    intro a ha b hb
    obtain ⟨a', rfl⟩ := mem_blk.1 ha
    obtain ⟨b', rfl⟩ := mem_blk.1 hb
    simp [baseM]
  ext y z
  rw [gmutateSeq_indep _ _ (blk_nodup i) hz, sum_blk]
  rcases y with _ | ⟨j, b⟩ <;> rcases z with _ | ⟨l, c⟩
  · rw [if_neg (by simp)]
    simp only [baseM, zero_add]
    exact Finset.sum_eq_zero fun a _ => corr_neg_self _
  · by_cases hl : l = i
    · subst hl
      rw [if_pos (by simp)]
      simp only [baseM, rx, hA.diag]; ring
    · rw [if_neg (by simp [hl])]
      have hil : ¬ i = l := Ne.symm hl
      simp only [baseM, hil, if_false]
      rw [data_sum hA ho x hl c]; simp only [rx]; ring
  · by_cases hj : j = i
    · subst hj
      rw [if_pos (by simp)]
      simp only [baseM, rx, hA.diag]; ring
    · rw [if_neg (by simp [hj])]
      simp only [baseM, hj, if_false]
      rw [data_sum' hA ho x hj b, hA.symm]; simp only [rx]; ring
  · by_cases hji : j = i ∨ l = i
    · rw [if_pos (by simpa using hji)]
      simp only [baseM, togg, if_pos hji]
      split_ifs <;> ring
    · rw [if_neg (by simpa using hji)]
      have hj : j ≠ i := fun h => hji (Or.inl h)
      have hl : l ≠ i := fun h => hji (Or.inr h)
      have hil : ¬ i = l := Ne.symm hl
      simp only [baseM, togg, hj, hl, hil, false_or, if_false]
      rw [princ_sum hA ho hj hl b c, add_zero]

end IceComp
