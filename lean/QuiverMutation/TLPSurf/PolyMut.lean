import QuiverMutation.TLPSurf.PolyMat

/-!
# Flips are mutations; the reference degrees under flips (TLPSURF, type A model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A", "Diagonals and reference
degrees": for a quadrilateral `a < b < c < d` with old diagonal `x = ac` and replacement `y = bd`,
the faces `ab → x → bc → ab`, `x → ad → cd → x` change to `ab → ad → y → ab`, `bc → y → cd → bc` by
mutation at `x`; formal plus takes the reference degrees to the new reference degrees, formal minus
restores them.

* `polyB_update_ac`, `polyB_update_bd`, `polyB_flip`: **the flip at `k` is the mutation at `k`**.
* `dstep_gref_ac`, `dstep_gref_bd`: after a proper mutation with sign `s` from an order with degrees
  `gref T + δq`, the degrees are `gref T' + δq'` with `q' = q` off `k` and `q' k = q k + s` (flip
  `ac ↦ bd`) resp. `q' k = q k + s - 1` (flip `bd ↦ ac`).
-/

namespace QuiverMutation.TLP.Polygon

open QuiverMutation
open scoped Classical

variable {n N : ℕ}

/-- The indicator identity behind `polyB_update_ac` off the flipped index. -/
private lemma ind_identity {Axy Ayx A'xy A'yx PA PB PC PD QA QB QC QD : Prop}
    (h1 : A'xy ↔ (Axy ∧ ¬(PB ∧ QA) ∧ ¬(PD ∧ QC)) ∨ (PA ∧ QD) ∨ (PC ∧ QB))
    (h2 : A'yx ↔ (Ayx ∧ ¬(QB ∧ PA) ∧ ¬(QD ∧ PC)) ∨ (QA ∧ PD) ∨ (QC ∧ PB))
    (f1 : PB → QA → Axy) (f2 : PD → QC → Axy) (f3 : PA → QD → ¬Axy) (f4 : PC → QB → ¬Axy)
    (g1 : QB → PA → Ayx) (g2 : QD → PC → Ayx) (g3 : QA → PD → ¬Ayx) (g4 : QC → PB → ¬Ayx)
    (hs : Axy → ¬ Ayx)
    (hP : (PA ∧ ¬PB ∧ ¬PC ∧ ¬PD) ∨ (¬PA ∧ PB ∧ ¬PC ∧ ¬PD) ∨ (¬PA ∧ ¬PB ∧ PC ∧ ¬PD) ∨
      (¬PA ∧ ¬PB ∧ ¬PC ∧ PD) ∨ (¬PA ∧ ¬PB ∧ ¬PC ∧ ¬PD))
    (hQ : (QA ∧ ¬QB ∧ ¬QC ∧ ¬QD) ∨ (¬QA ∧ QB ∧ ¬QC ∧ ¬QD) ∨ (¬QA ∧ ¬QB ∧ QC ∧ ¬QD) ∨
      (¬QA ∧ ¬QB ∧ ¬QC ∧ QD) ∨ (¬QA ∧ ¬QB ∧ ¬QC ∧ ¬QD)) :
    ind A'xy - ind A'yx =
      ind Axy - ind Ayx + pos (ind (PA ∨ PC) - ind (PB ∨ PD)) * pos (ind (QB ∨ QD) - ind (QA ∨ QC)) -
        pos (-(ind (PA ∨ PC) - ind (PB ∨ PD))) * pos (-(ind (QB ∨ QD) - ind (QA ∨ QC))) := by
  simp only [ind]
  rcases hP with ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ |
      ⟨pa, pb, pc, pd⟩ <;>
    rcases hQ with ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ |
      ⟨qa, qb, qc, qd⟩ <;>
    by_cases ax : Axy <;> by_cases ay : Ayx <;>
    simp only [pa, pb, pc, pd, qa, qb, qc, qd, ax, ay, true_and, and_true, false_and, and_false,
      not_true_eq_false, not_false_eq_true, or_false, false_or, true_or, or_true, iff_true,
      iff_false, true_implies, false_implies, imp_false, not_true, if_true, if_false,
      IsEmpty.forall_iff, forall_const] at h1 h2 f1 f2 f3 f4 g1 g2 g3 g4 hs ⊢ <;>
    simp only [h1, h2, if_true, if_false, pos] <;> norm_num

/-- Five cases for a chord relative to the sides of a quadrilateral. -/
private lemma five_cases {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (x : ℕ × ℕ) :
    (x = (a, b) ∧ ¬x = (b, c) ∧ ¬x = (c, d) ∧ ¬x = (a, d)) ∨
    (¬x = (a, b) ∧ x = (b, c) ∧ ¬x = (c, d) ∧ ¬x = (a, d)) ∨
    (¬x = (a, b) ∧ ¬x = (b, c) ∧ x = (c, d) ∧ ¬x = (a, d)) ∨
    (¬x = (a, b) ∧ ¬x = (b, c) ∧ ¬x = (c, d) ∧ x = (a, d)) ∨
    (¬x = (a, b) ∧ ¬x = (b, c) ∧ ¬x = (c, d) ∧ ¬x = (a, d)) := by
  obtain ⟨p, q⟩ := x
  simp only [Prod.mk.injEq]
  omega

section Flip

variable {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d : ℕ} (hq : Quad N T a b c d)
include hT hq

lemma not_edge_bd_of_ac {k : Fin n} (hk : T k = (a, c)) : ¬ Edge N T (b, d) := by
  intro h
  have := edge_noncross hT h (edge_of_diag k)
  rw [hk] at this
  obtain ⟨h1, h2, h3, -⟩ := hq
  unfold Cross at this; simp only at this; omega

/-- **The flip `ac ↦ bd` is the mutation at the flipped label.** -/
theorem polyB_update_ac {k : Fin n} (hk : T k = (a, c)) :
    polyB N (Function.update T k (b, d)) = mutate k (polyB N T) := by
  have hT' := isTri_update_quad hT hq (Or.inl ⟨hk, rfl⟩)
  have hq' := hq.update (Or.inl hk) (b, d)
  have hbd := not_edge_bd_of_ac hT hq hk
  have hac : Edge N T (a, c) := Or.inr ⟨k, hk⟩
  have hTk' : Function.update T k (b, d) k = (b, d) := Function.update_self _ _ _
  have hTi' : ∀ i, i ≠ k → Function.update T k (b, d) i = T i :=
    fun i hi => Function.update_of_ne hi _ _
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi; subst hj
    rw [polyB_self hT', mutate_apply_k_left, polyB_self hT]; simp
  · subst hi
    rw [mutate_apply_k_left, polyB_apply hT', polyB_apply hT, hTk', hk]
    have e1 := arr_from_bd hT' hq' j
    have e2 := arr_to_bd hT' hq' j
    rw [hTi' j hj] at e1 e2
    rw [hTi' j hj, e1, e2, arr_from_ac hT hq j, arr_to_ac hT hq j]
    ring
  · subst hj
    rw [mutate_apply_k_right, polyB_apply hT', polyB_apply hT, hTk', hk]
    have e1 := arr_from_bd hT' hq' i
    have e2 := arr_to_bd hT' hq' i
    rw [hTi' i hi] at e1 e2
    rw [hTi' i hi, e1, e2, arr_from_ac hT hq i, arr_to_ac hT hq i]
    ring
  · have hxl := hT.lt i; have hyl := hT.lt j
    simp only [mutate, hi, hj, or_self, if_false]
    rw [polyB_apply hT', polyB_apply hT i j, polyB_apply hT i k, polyB_apply hT k j, hTi' i hi,
      hTi' j hj, hk, arr_from_ac hT hq j, arr_to_ac hT hq i, arr_from_ac hT hq i,
      arr_to_ac hT hq j]
    obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
    refine ind_identity (arr_update_ac hT ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ hk hi hj)
      (arr_update_ac hT ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ hk hj hi) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inr ⟨rfl, hac⟩)
    · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inl ⟨rfl, by omega, hac⟩)
    · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
      rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact hbd h
      · omega
      · omega
    · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · omega
      · exact hbd h
    · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inr ⟨rfl, hac⟩)
    · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inl ⟨rfl, by omega, hac⟩)
    · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
      rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact hbd h
      · omega
      · omega
    · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · omega
      · exact hbd h
    · exact arrE_asymm (by omega) (by omega)
    · exact five_cases h1 h2 h3 _
    · exact five_cases h1 h2 h3 _

/-- **The flip `bd ↦ ac` is the mutation at the flipped label.** -/
theorem polyB_update_bd {k : Fin n} (hk : T k = (b, d)) :
    polyB N (Function.update T k (a, c)) = mutate k (polyB N T) := by
  have hT' := isTri_update_quad hT hq (Or.inr ⟨hk, rfl⟩)
  have hq' := hq.update (Or.inr hk) (a, c)
  have e := polyB_update_ac hT' hq' (k := k) (Function.update_self _ _ _)
  rw [Function.update_idem, ← hk, Function.update_eq_self] at e
  rw [e, mutate_mutate]

end Flip

/-- **The flip at `k` is the mutation at `k`.** -/
theorem polyB_flip {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) :
    polyB N (flip N T k) = mutate k (polyB N T) := by
  obtain ⟨a, b, c, d, hq, hk | hk⟩ := exists_quad hT k
  · unfold flip; rw [flipD_ac hT hq hk]; exact polyB_update_ac hT hq hk
  · unfold flip; rw [flipD_bd hT hq hk]; exact polyB_update_bd hT hq hk

/-! ### Reference degrees under flips -/

section Gauge

variable {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d : ℕ} (hq : Quad N T a b c d)
include hT hq

/-- **Formal plus takes the reference degrees to the reference degrees** (flip `ac ↦ bd`): after
a proper mutation with sign `s`, the heights change only at `k`, by `s`. -/
theorem dstep_gref_ac {k : Fin n} (hk : T k = (a, c)) (q : Fin n → ℤ) (s : ℤ) (i j : Fin n)
    (hij : 0 < polyB N (Function.update T k (b, d)) i j) :
    dstep (polyB N T) k (fun i j => gref T i j + q j - q i) s i j =
      gref (Function.update T k (b, d)) i j + Function.update q k (q k + s) j -
        Function.update q k (q k + s) i := by
  have hT' := isTri_update_quad hT hq (Or.inl ⟨hk, rfl⟩)
  have hq' := hq.update (Or.inl hk) (b, d)
  have hB' := polyB_update_ac hT hq hk
  have hTk' : Function.update T k (b, d) k = (b, d) := Function.update_self _ _ _
  have hTi' : ∀ i, i ≠ k → Function.update T k (b, d) i = T i :=
    fun i hi => Function.update_of_ne hi _ _
  have h1 := hq.1; have h2 := hq.2.1; have h3 := hq.2.2.1
  by_cases hi : i = k
  · subst hi
    have hj : j ≠ i := by rintro rfl; rw [polyB_self hT'] at hij; exact lt_irrefl _ hij
    rw [polyB_pos_iff hT', hTk'] at hij
    have := (arr_from_bd hT' hq' j).1 hij
    rw [hTi' j hj] at this
    simp only [dstep, if_true, gref, hTk', hTi' j hj, hk, Function.update_self,
      Function.update_of_ne hj]
    rcases this with e | e <;> rw [e] <;> simp only [lt_irrefl, if_false, if_true, h1, h2] <;>
      (try simp only [show a < c from by omega, show ¬ c < b from by omega, if_true, if_false]) <;>
      ring
  · by_cases hj : j = k
    · subst hj
      rw [polyB_pos_iff hT', hTk'] at hij
      have := (arr_to_bd hT' hq' i).1 hij
      rw [hTi' i hi] at this
      simp only [dstep, if_neg hi, if_true, gref, hTk', hTi' i hi, hk, Function.update_self,
        Function.update_of_ne hi]
      rcases this with e | e <;> rw [e] <;>
        simp only [lt_irrefl, if_false, show ¬ b < a from by omega, show ¬ a < a from lt_irrefl a] <;>
        ring
    · simp only [dstep, if_neg hi, if_neg hj, Function.update_of_ne hi, Function.update_of_ne hj]
      by_cases h0 : 0 < polyB N T i j
      · rw [if_pos h0]; simp only [gref, hTi' i hi, hTi' j hj]
      · rw [if_neg h0]
        rw [hB'] at hij
        obtain ⟨p1, p2⟩ := path_of_mutate_pos hi hj (not_lt.1 h0) hij
        rw [polyB_pos_iff hT, hk] at p1 p2
        rcases (arr_to_ac hT hq i).1 p1 with e1 | e1 <;>
          rcases (arr_from_ac hT hq j).1 p2 with e2 | e2 <;>
          simp only [gref, hTi' i hi, hTi' j hj, hk, e1, e2] <;> split_ifs <;> omega

/-- **Formal plus in the other direction** (flip `bd ↦ ac`): the height of `k` changes by
`s - 1`. -/
theorem dstep_gref_bd {k : Fin n} (hk : T k = (b, d)) (q : Fin n → ℤ) (s : ℤ) (i j : Fin n)
    (hij : 0 < polyB N (Function.update T k (a, c)) i j) :
    dstep (polyB N T) k (fun i j => gref T i j + q j - q i) s i j =
      gref (Function.update T k (a, c)) i j + Function.update q k (q k + s - 1) j -
        Function.update q k (q k + s - 1) i := by
  have hT' := isTri_update_quad hT hq (Or.inr ⟨hk, rfl⟩)
  have hq' := hq.update (Or.inr hk) (a, c)
  have hB' := polyB_update_bd hT hq hk
  have hTk' : Function.update T k (a, c) k = (a, c) := Function.update_self _ _ _
  have hTi' : ∀ i, i ≠ k → Function.update T k (a, c) i = T i :=
    fun i hi => Function.update_of_ne hi _ _
  have h1 := hq.1; have h2 := hq.2.1; have h3 := hq.2.2.1
  by_cases hi : i = k
  · subst hi
    have hj : j ≠ i := by rintro rfl; rw [polyB_self hT'] at hij; exact lt_irrefl _ hij
    rw [polyB_pos_iff hT', hTk'] at hij
    have := (arr_from_ac hT' hq' j).1 hij
    rw [hTi' j hj] at this
    simp only [dstep, if_true, gref, hTk', hTi' j hj, hk, Function.update_self,
      Function.update_of_ne hj]
    rcases this with e | e <;> rw [e] <;> simp only [] <;> split_ifs <;> omega
  · by_cases hj : j = k
    · subst hj
      rw [polyB_pos_iff hT', hTk'] at hij
      have := (arr_to_ac hT' hq' i).1 hij
      rw [hTi' i hi] at this
      simp only [dstep, if_neg hi, if_true, gref, hTk', hTi' i hi, hk, Function.update_self,
        Function.update_of_ne hi]
      rcases this with e | e <;> rw [e] <;> simp only [] <;> split_ifs <;> omega
    · simp only [dstep, if_neg hi, if_neg hj, Function.update_of_ne hi, Function.update_of_ne hj]
      by_cases h0 : 0 < polyB N T i j
      · rw [if_pos h0]; simp only [gref, hTi' i hi, hTi' j hj]
      · rw [if_neg h0]
        have hshape : ¬ (T i = (a, d) ∧ T j = (a, b)) := by
          rintro ⟨e1, e2⟩
          rw [polyB_pos_iff hT', hTi' i hi, hTi' j hj, e1, e2] at hij
          unfold ArrE at hij; simp only at hij
          rcases hij with ⟨e, e', -⟩ | ⟨e, e', -⟩ | ⟨e, -⟩ <;> omega
        rw [hB'] at hij
        obtain ⟨p1, p2⟩ := path_of_mutate_pos hi hj (not_lt.1 h0) hij
        rw [polyB_pos_iff hT, hk] at p1 p2
        rcases (arr_to_bd hT hq i).1 p1 with e1 | e1 <;>
          rcases (arr_from_bd hT hq j).1 p2 with e2 | e2 <;>
          first
          | (simp only [gref, hTi' i hi, hTi' j hj, hk, e1, e2]; split_ifs <;> omega)
          | exact absurd ⟨e1, e2⟩ hshape

end Gauge

/-- **Flips in coordinates**: the flip at `k` exchanges the diagonals of a quadrilateral, and the
reference degrees change by formal plus (`ac ↦ bd`, height shift `s`) or by formal minus
(`bd ↦ ac`, height shift `s - 1`). -/
theorem flip_cases {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) :
    ∃ a b c d, Quad N T a b c d ∧
      ((T k = (a, c) ∧ flip N T k k = (b, d) ∧ ∀ (q : Fin n → ℤ) (s : ℤ) (i j : Fin n),
        0 < polyB N (flip N T k) i j →
        dstep (polyB N T) k (fun i j => gref T i j + q j - q i) s i j =
          gref (flip N T k) i j + Function.update q k (q k + s) j -
            Function.update q k (q k + s) i) ∨
      (T k = (b, d) ∧ flip N T k k = (a, c) ∧ ∀ (q : Fin n → ℤ) (s : ℤ) (i j : Fin n),
        0 < polyB N (flip N T k) i j →
        dstep (polyB N T) k (fun i j => gref T i j + q j - q i) s i j =
          gref (flip N T k) i j + Function.update q k (q k + s - 1) j -
            Function.update q k (q k + s - 1) i)) := by
  obtain ⟨a, b, c, d, hq, hk | hk⟩ := exists_quad hT k
  · have e : flip N T k = Function.update T k (b, d) := by unfold flip; rw [flipD_ac hT hq hk]
    refine ⟨a, b, c, d, hq, Or.inl ⟨hk, by rw [e, Function.update_self], fun q s i j h => ?_⟩⟩
    rw [e] at h ⊢
    exact dstep_gref_ac hT hq hk q s i j h
  · have e : flip N T k = Function.update T k (a, c) := by unfold flip; rw [flipD_bd hT hq hk]
    refine ⟨a, b, c, d, hq, Or.inr ⟨hk, by rw [e, Function.update_self], fun q s i j h => ?_⟩⟩
    rw [e] at h ⊢
    exact dstep_gref_bd hT hq hk q s i j h

end QuiverMutation.TLP.Polygon
