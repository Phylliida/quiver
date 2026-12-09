import QuiverMutation.SkewUG.AffineDescS
import QuiverMutation.SkewUG.RestrictS

/-!
# Supports of real roots, jumps by null vectors, pairing bounds (SKEWAFF)

* `conn_of_rootS`: the support of a nonnegative real root of a symmetrizable GCM is connected (`ConnOn`).
  Proof by descent (`isRR_iff_desc`): if `s_i x` has a zero `i`-th coordinate, `i` is adjacent to the support
  of `s_i x`.
* `jump_null`: if a word maps `y` to `y - v` with `A v = 0`, then `y - j v` is a real root iff `y` is (no affine
  data needed: `v` is fixed by every reflection).
* `abs_pair_le4`: on affine data, real roots pair with simple coroots in `[-4, 4]`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-- Adjacency inside `D`. -/
def AdjOn (C : Matrix ι ι ℤ) (D : Finset ι) (a b : ι) : Prop := a ∈ D ∧ b ∈ D ∧ C a b ≠ 0

/-- Connectivity of `D` in the graph of nonzero entries. -/
def ConnOn (C : Matrix ι ι ℤ) (D : Finset ι) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, Relation.ReflTransGen (AdjOn C D) i j

/-- The support of an integer vector. -/
def suppZ (x : ι → ℤ) : Finset ι := Finset.univ.filter fun i => x i ≠ 0

lemma mem_suppZ {x : ι → ℤ} {i : ι} : i ∈ suppZ x ↔ x i ≠ 0 := by simp [suppZ]

lemma AdjOn.symm' (h : SGCM C e) {D : Finset ι} {a b : ι} (hab : AdjOn C D a b) : AdjOn C D b a :=
  ⟨hab.2.1, hab.1, fun h0 => hab.2.2 ((h.zero_iff a b).2 h0)⟩

lemma rtg_symm (h : SGCM C e) {D : Finset ι} {a b : ι} (hab : Relation.ReflTransGen (AdjOn C D) a b) :
    Relation.ReflTransGen (AdjOn C D) b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hbc.symm' h) ih

lemma rtg_mono {D D' : Finset ι} (hDD : D ⊆ D') {a b : ι} (hab : Relation.ReflTransGen (AdjOn C D) a b) :
    Relation.ReflTransGen (AdjOn C D') a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨hDD h.1, hDD h.2.1, h.2.2⟩) hab

lemma connOn_insert (h : SGCM C e) {D : Finset ι} (hD : ConnOn C D) {i j0 : ι} (hj0 : j0 ∈ D)
    (hij : C i j0 ≠ 0) : ConnOn C (insert i D) := by
  have hsub : D ⊆ insert i D := Finset.subset_insert i D
  have hedge : AdjOn C (insert i D) i j0 := ⟨Finset.mem_insert_self i D, hsub hj0, hij⟩
  have hi : ∀ k ∈ D, Relation.ReflTransGen (AdjOn C (insert i D)) i k := fun k hk =>
    Relation.ReflTransGen.head hedge (rtg_mono hsub (hD j0 hj0 k hk))
  intro a ha b hb
  rcases Finset.mem_insert.1 ha with rfl | ha'
  · rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact Relation.ReflTransGen.refl
    · exact hi b hb'
  · rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact rtg_symm h (hi a ha')
    · exact rtg_mono hsub (hD a ha' b hb')

/-- One descent step keeps the support connected. -/
lemma connOn_of_step (h : SGCM C e) {x : ι → ℤ} (hx0 : ∀ k, 0 ≤ x k) {i : ι}
    (hpos : 0 < ∑ j, C i j * x j) (IH : ConnOn C (suppZ (rr C i x))) : ConnOn C (suppZ x) := by
  set x' := rr C i x with hx'
  have hxi : 0 < x i := by
    have hle : ∑ j, C i j * x j ≤ 2 * x i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h.diag]
      have : ∑ j ∈ Finset.univ.erase i, C i j * x j ≤ 0 :=
        Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
          (h.off i j (Finset.mem_erase.1 hj).1.symm) (hx0 j)
      linarith
    linarith
  by_cases hi' : x' i = 0
  · have hsupp : suppZ x = insert i (suppZ x') := by
      ext k
      simp only [mem_suppZ, Finset.mem_insert]
      by_cases hk : k = i
      · subst hk; simp [hxi.ne']
      · rw [hx', rr_apply_ne i x hk]; simp [hk]
    have hxi' : x i = ∑ j, C i j * x j := by
      have := hi'; rw [hx', rr_apply, if_pos rfl] at this; linarith
    obtain ⟨j0, hj0, hj0x⟩ : ∃ j0, j0 ≠ i ∧ C i j0 * x j0 ≠ 0 := by
      by_contra hc; push Not at hc
      have : ∑ j, C i j * x j = 2 * x i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h.diag,
          Finset.sum_eq_zero fun j hj => hc j (Finset.mem_erase.1 hj).1]
        ring
      linarith
    have hj0' : j0 ∈ suppZ x' := by
      rw [mem_suppZ, hx', rr_apply_ne i x hj0]
      exact fun h0 => hj0x (by rw [h0, mul_zero])
    rw [hsupp]
    exact connOn_insert h IH hj0' (fun h0 => hj0x (by rw [h0, zero_mul]))
  · have hsupp : suppZ x = suppZ x' := by
      ext k
      simp only [mem_suppZ]
      by_cases hk : k = i
      · subst hk; simp [hxi.ne', hi']
      · rw [hx', rr_apply_ne i x hk]
    rw [hsupp]; exact IH

/-- **The support of a nonnegative real root is connected.** -/
theorem conn_of_rootS (h : SGCM C e) {x : ι → ℤ} (hx : IsRR C x) (hx0 : ∀ k, 0 ≤ x k) :
    ConnOn C (suppZ x) := by
  suffices H : ∀ N : ℕ, ∀ x : ι → ℤ, ht x ≤ N → IsRR C x → (∀ k, 0 ≤ x k) → ConnOn C (suppZ x) from
    H (ht x).toNat x (Int.self_le_toNat _) hx hx0
  intro N
  induction N with
  | zero =>
    intro x hN hx hx0
    exfalso
    have hz : x = 0 := funext fun k => le_antisymm (show x k ≤ (0 : ℤ) by
      have : x k ≤ ht x := Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ k)
      push_cast at hN; linarith) (hx0 k)
    exact hx.ne_zero h hz
  | succ N ih =>
    intro x hN hx hx0
    by_cases hs : ∃ i, x = UGFinite.e i
    · obtain ⟨i, rfl⟩ := hs
      have hsupp : suppZ (UGFinite.e i : ι → ℤ) = {i} := by
        ext k; simp [suppZ, e_apply]
      rw [hsupp]
      intro a ha b hb
      rw [Finset.mem_singleton] at ha hb
      subst ha hb; exact Relation.ReflTransGen.refl
    push Not at hs
    obtain ⟨k, hQ, -⟩ := hx.len h
    have hQpos : 0 < Q (DA C e) x x := by rw [hQ]; have := h.pos k; omega
    obtain ⟨i, -, hpos⟩ := exists_pos_pair h hx0 hQpos
    obtain ⟨hr, hr0, hht⟩ := desc_step h hx hx0 (hs i) hpos
    exact connOn_of_step h hx0 hpos (ih _ (by push_cast at hN ⊢; linarith) hr hr0)

/-- **Jumps by null vectors.** -/
theorem jump_null {v : ι → ℤ} (hv : ∀ i, ∑ j, C i j * v j = 0) (h : SGCM C e) {l : List ι} {y : ι → ℤ}
    (hw : rrW C l y = y - v) (j : ℕ) : IsRR C (y - (j : ℤ) • v) ↔ IsRR C y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : rrW C l (y - (j : ℤ) • v) = y - ((j + 1 : ℕ) : ℤ) • v := by
      rw [rrW_sub, rrW_smul, hw, rrW_null hv]
      push_cast; module
    rw [← e1]
    exact ⟨fun h' => ih.1 (IsRR.of_rrW h l h'), fun h' => (ih.2 h').app l⟩

/-- On affine data, real roots pair with simple coroots in `[-4, 4]`. -/
lemma abs_pair_le4 {δ : ι → ℤ} (hA : AffDataS C e δ) {x : ι → ℤ} (hx : IsRR C x) (i : ι) :
    |∑ k, C i k * x k| ≤ 4 := by
  have h1 := pair_le4 hA hx i
  have h2 := pair_le4 hA (hx.neg hA.sgcm) i
  have e : ∑ k, C i k * (-x) k = -∑ k, C i k * x k := by
    simp [Finset.sum_neg_distrib]
  rw [e] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

end SkewUG

end QuiverMutation
