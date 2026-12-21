import QuiverMutation.TLPSurf.TypeDSuff

/-!
# Type D necessity, part 1: arrows inside faces (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity": "Any two
specified sides of a triangle obey the type A comparisons by (D1)."

* `nbr_bd`: for a peripheral label `k` on the diagonal `bd` of a quadrilateral `a < b < c < d`,
  `polyD T i k = [i on ad] + [i on bc] - [i on ab] - [i on cd]`.
* `arrow_S1`, `arrow_S2`, `arrow_S3`: a peripheral label on a side of a face is joined by arrows (in
  the face's cyclic order `uv → uw → vw → uv`) to the labels on the two other sides.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

section BD

variable {T : Fin m → DArc} (hT : IsDTri n T) {a b c w : ℕ}
  (hq : QuadD n T a b c (some w)) (ha : n ≤ a) (ha3 : a < 3 * n) (hd : w ≤ a + n)
  {k : Fin m} (hk : ¬ IsRad n (T k)) {sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n)
  (hxb : (T k).a + sx = b) (hxd : (T k).b + sx = w)
include hT hq ha ha3 hd hk hsx hxb hxd

set_option maxHeartbeats 1000000 in
/-- **Neighbours of the diagonal `bd`**. -/
theorem nbr_bd (i : Fin m) :
    polyD n T i k = ind (Sits n T i (a, some w)) + ind (Sits n T i (b, some c)) -
      (ind (Sits n T i (a, some b)) + ind (Sits n T i (c, some w))) := by
  have hq0 := hq
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have h3' := h3 w rfl
  have ck := valid_coord hT k
  have hks : ¬ SpokeLab n T (T k) := fun h => hk h.1
  have hX : Sits n T k (b, some w) := by
    have := sits_of_fin hks (s := sx) (by unfold Sh; omega); rwa [hxb, hxd] at this
  have nab : ¬ Sits n T k (a, some b) := fun hs => sits_two hT hs hX h1 (by omega)
  have nbc : ¬ Sits n T k (b, some c) := fun hs => by
    have := sits_same hT hX hs; simp at this; omega
  have ncd : ¬ Sits n T k (c, some w) := fun hs => sits_two hT hX hs h2 (by omega)
  have nad : ¬ Sits n T k (a, some w) := fun hs => sits_two hT hs hX h1 (by omega)
  have fG1 : IsFace n T (a, b, some w) := ⟨h1, fun w' hw' => by
    dsimp only at hw' ⊢; cases hw'; omega, eab, ead, Or.inr ⟨k, hX⟩⟩
  have fG2 : IsFace n T (b, c, some w) := ⟨h2, fun w' hw' => by
    dsimp only at hw' ⊢; cases hw'; omega, ebc, Or.inr ⟨k, hX⟩, ecd⟩
  obtain ⟨ta1, ta2, ta3⟩ := normT_cases (n := n) (u := a) (by omega)
  obtain ⟨tb1, tb2, tb3⟩ := normT_cases (n := n) (u := b) (by omega)
  have hL := sum_two_faces hT fG1 fG2 (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by simp only; omega) (fun w' hw' => by simp at hw'; omega)
    (fun w' hw' => by simp at hw'; omega)
    (by unfold normF; simp only [ne_eq, Prod.mk.injEq]; omega)
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inr (sits_sub hT hX (t := normT n a) ta1 (by omega))))
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inl (sits_sub hT hX (t := normT n b) tb1 tb2)))
    (fun F hF hK => by
      obtain ⟨t, ht, hpos⟩ := kside_shift hT hF hK hX (by simp only; omega) (by simp only; omega)
      have hfF := hF
      unfold faceSet faceBox at hfF; rw [Finset.mem_filter] at hfF
      simp only [Finset.mem_product, Finset.mem_range] at hfF
      obtain ⟨hG, -⟩ := isFace_fadd_of_mem hT hF ht
      rcases face_bd hT hq0 hG (by simpa using hpos) with hG' | hG'
      · exact Or.inl (eq_normF hfF.1.1 (by omega) hG')
      · exact Or.inr (eq_normF hfF.1.1 (by omega) hG')) i k
  rw [polyD_ik, hL]
  unfold fw
  simp only [hX, nab, nbc, ncd, nad, and_true, and_false, true_and, false_and]
  have z : ind False = 0 := ind_neg id
  rw [z]
  ring

end BD

/-- The quadrilateral of a peripheral label (at its lift by `2n`) with the normalization facts. -/
lemma quad_of_per {T : Fin m → DArc} (hT : IsDTri n T) {l : Fin m} (hl : ¬ IsRad n (T l)) :
    ∃ a b c d, QuadD n T a b c d ∧ n ≤ a ∧ a < 3 * n ∧ c < a + n ∧ (∀ w, d = some w → w ≤ a + n) ∧
      (((T l).a + 2 * n = a ∧ (T l).b + 2 * n = c) ∨
        ((T l).a + 2 * n = b ∧ ∃ w, d = some w ∧ (T l).b + 2 * n = w)) := by
  have cl := valid_coord hT l
  have hlb := cl.2.2.2.2 hl
  have hln : (T l).b < (T l).a + n := by
    have := cl.2.2.1; by_contra h; exact hl ((cl.2.2.2.1).1 (by omega))
  obtain ⟨a, b, c, d, hq, ha, hd4, hx⟩ := exists_quad_per hT hl
  have h1 := hq.1; have h2 := hq.2.1
  rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, hxd⟩
  · refine ⟨a, b, c, d, hq, ha, by omega, by omega, fun w hw => ?_, Or.inl ⟨hxa, hxc⟩⟩
    subst hw
    have := (hq.2.2.2.2.2.2.fin_lt hT); omega
  · rcases d with _ | w
    · simp at hxd
    simp only [Option.some.injEq] at hxd
    have := (hq.2.2.2.2.2.2.fin_lt hT)
    have := hq.2.2.1 w rfl
    refine ⟨a, b, c, some w, hq, ha, by omega, by omega, fun w' hw' => ?_, Or.inr ⟨hxb, w, rfl, hxd⟩⟩
    simp only [Option.some.injEq] at hw'; omega

/-- Sitting on two sides of a quadrilateral is impossible (except at the same chord). -/
lemma quad_excl {T : Fin m → DArc} (hT : IsDTri n T) {a b c : ℕ} {d : Option ℕ}
    (h1 : a < b) (h2 : b < c) (h3 : ∀ w, d = some w → c < w) (hc : c < a + n) {l : Fin m} :
    (Sits n T l (a, some b) → ¬ Sits n T l (b, some c) ∧ ¬ Sits n T l (c, d) ∧ ¬ Sits n T l (a, d)) ∧
    (Sits n T l (b, some c) → ¬ Sits n T l (c, d) ∧ ¬ Sits n T l (a, d)) ∧
    (Sits n T l (c, d) → ¬ Sits n T l (a, d)) := by
  refine ⟨fun h => ⟨fun h' => sits_two hT h h' h1 (by omega), fun h' => sits_two hT h h' (by omega)
    (by omega), fun h' => ?_⟩, fun h => ⟨fun h' => sits_two hT h h' h2 (by omega),
    fun h' => sits_two hT h' h h1 (by omega)⟩, fun h h' => sits_two hT h' h (by omega) (by omega)⟩
  have := sits_same hT h h'
  rcases d with _ | w
  · simp at this
  · simp only [Option.some.injEq] at this; have := h3 w rfl; omega

/-- **Arrows at the first side of a face**: for a peripheral label `l` on `(P, Q)` (its lift by
`2n`) and a face `(P, Q, d)`, the label on `(Q, d)` points to `l` and `l` points to the label on
`(P, d)`. -/
theorem arrow_S1 {T : Fin m → DArc} (hT : IsDTri n T) {l : Fin m} (hl : ¬ IsRad n (T l))
    {d : Option ℕ} (hF : IsFace n T ((T l).a + 2 * n, (T l).b + 2 * n, d)) :
    (∀ i, Sits n T i ((T l).b + 2 * n, d) → 0 < polyD n T i l) ∧
      (∀ i, Sits n T i ((T l).a + 2 * n, d) → 0 < polyD n T l i) := by
  obtain ⟨a, b, c, d', hq, ha, ha3, hc, hd, hx⟩ := quad_of_per hT hl
  have hq0 := hq
  obtain ⟨h1, h2, h3, -, -, -, -⟩ := hq
  rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, w, rfl, hxd⟩
  · rcases face_ac hT hq0 hF (Or.inl ⟨hxa, hxc⟩) with e | e
    · exfalso
      simp only [Prod.mk.injEq] at e
      have := hF.2.1 c (by rw [e.2.2]); omega
    · simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      have nbr := nbr_ac hT hq0 ha ha3 hc hd hl (sx := 2 * n) (by omega) hxa hxc
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨x1, x2, x3⟩ := quad_excl hT h1 h2 h3 hc (l := i)
        rw [hxc] at hi
        have e1 := ind_neg (x3 hi)
        have e2 := ind_neg (fun h => (x2 h).1 hi)
        have e3 := ind_neg (fun h => (x1 h).2.1 hi)
        rw [nbr i, ind_pos hi, e1, e2, e3]
        norm_num
      · obtain ⟨x1, x2, x3⟩ := quad_excl hT h1 h2 h3 hc (l := i)
        rw [hxa] at hi
        have e1 := ind_neg (fun h => x3 h hi)
        have e2 := ind_neg (fun h => (x2 h).2 hi)
        have e3 := ind_neg (fun h => (x1 h).2.2 hi)
        rw [polyD_isSkew n T i l, nbr i, ind_pos hi, e1, e2, e3]
        norm_num
  · exfalso
    have := h3 w rfl
    rcases face_bd hT hq0 hF (Or.inl ⟨hxb, by rw [hxd]⟩) with e | e
    · simp only [Prod.mk.injEq] at e; omega
    · simp only [Prod.mk.injEq] at e; omega

/-- **Arrows at the second (long) side of a face** `(P, v, Q)`: the label on `(P, v)` points to `l`
and `l` points to the label on `(v, Q)`. -/
theorem arrow_S2 {T : Fin m → DArc} (hT : IsDTri n T) {l : Fin m} (hl : ¬ IsRad n (T l))
    {v : ℕ} (hF : IsFace n T ((T l).a + 2 * n, v, some ((T l).b + 2 * n))) :
    (∀ i, Sits n T i ((T l).a + 2 * n, some v) → 0 < polyD n T i l) ∧
      (∀ i, Sits n T i (v, some ((T l).b + 2 * n)) → 0 < polyD n T l i) := by
  obtain ⟨a, b, c, d', hq, ha, ha3, hc, hd, hx⟩ := quad_of_per hT hl
  have hq0 := hq
  obtain ⟨h1, h2, h3, -, -, -, -⟩ := hq
  rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, w, rfl, hxd⟩
  · rcases face_ac hT hq0 hF (Or.inr (Or.inl ⟨hxa, by rw [hxc]⟩)) with e | e
    · simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      have nbr := nbr_ac hT hq0 ha ha3 hc hd hl (sx := 2 * n) (by omega) hxa hxc
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨x1, x2, x3⟩ := quad_excl hT h1 h2 h3 hc (l := i)
        rw [hxa] at hi
        have e1 := ind_neg (x1 hi).1
        have e2 := ind_neg (x1 hi).2.1
        have e3 := ind_neg (x1 hi).2.2
        rw [nbr i, ind_pos hi, e1, e2, e3]
        norm_num
      · obtain ⟨x1, x2, x3⟩ := quad_excl hT h1 h2 h3 hc (l := i)
        rw [hxc] at hi
        have e1 := ind_neg (fun h => (x1 h).1 hi)
        have e2 := ind_neg (x2 hi).1
        have e3 := ind_neg (x2 hi).2
        rw [polyD_isSkew n T i l, nbr i, ind_pos hi, e1, e2, e3]
        norm_num
    · simp only [Prod.mk.injEq] at e
      obtain ⟨-, e2, e3⟩ := e
      exfalso; have := h3 _ e3.symm; omega
  · have hw := hd w rfl
    have h3w := h3 w rfl
    rcases face_bd hT hq0 hF (Or.inr (Or.inl ⟨hxb, by rw [hxd]⟩)) with e | e
    · simp only [Prod.mk.injEq] at e; omega
    · simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      have nbr := nbr_bd hT hq0 ha ha3 hw hl (sx := 2 * n) (by omega) hxb hxd
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hxb] at hi
        have e1 : ind (Sits n T i (a, some w)) = 0 :=
          ind_neg (fun h => sits_two hT h hi h1 (by omega))
        have e2 : ind (Sits n T i (a, some b)) = 0 :=
          ind_neg (fun h => sits_two hT h hi h1 (by omega))
        have e3 : ind (Sits n T i (v, some w)) = 0 :=
          ind_neg (fun h => sits_two hT hi h h2 (by omega))
        rw [nbr i, ind_pos hi, e1, e2, e3]
        norm_num
      · rw [hxd] at hi
        have e1 : ind (Sits n T i (a, some w)) = 0 :=
          ind_neg (fun h => sits_two hT h hi (by omega) (by omega))
        have e2 : ind (Sits n T i (b, some v)) = 0 :=
          ind_neg (fun h => sits_two hT h hi h2 (by omega))
        have e3 : ind (Sits n T i (a, some b)) = 0 :=
          ind_neg (fun h => sits_two hT h hi (by omega) (by omega))
        rw [polyD_isSkew n T i l, nbr i, ind_pos hi, e1, e2, e3]
        norm_num

/-- **Arrows at the third side of a face** `(u, P, Q)`: the label on `(u, Q)` points to `l` and `l`
points to the label on `(u, P)`. -/
theorem arrow_S3 {T : Fin m → DArc} (hT : IsDTri n T) {l : Fin m} (hl : ¬ IsRad n (T l))
    {u : ℕ} (hF : IsFace n T (u, (T l).a + 2 * n, some ((T l).b + 2 * n))) :
    (∀ i, Sits n T i (u, some ((T l).b + 2 * n)) → 0 < polyD n T i l) ∧
      (∀ i, Sits n T i (u, some ((T l).a + 2 * n)) → 0 < polyD n T l i) := by
  obtain ⟨a, b, c, d', hq, ha, ha3, hc, hd, hx⟩ := quad_of_per hT hl
  have hq0 := hq
  obtain ⟨h1, h2, h3, -, -, -, -⟩ := hq
  rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, w, rfl, hxd⟩
  · exfalso
    rcases face_ac hT hq0 hF (Or.inr (Or.inr ⟨hxa, by rw [hxc]⟩)) with e | e
    · simp only [Prod.mk.injEq] at e; omega
    · simp only [Prod.mk.injEq] at e; omega
  · have hw := hd w rfl
    have h3w := h3 w rfl
    rcases face_bd hT hq0 hF (Or.inr (Or.inr ⟨hxb, by rw [hxd]⟩)) with e | e
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -, -⟩ := e
      have nbr := nbr_bd hT hq0 ha ha3 hw hl (sx := 2 * n) (by omega) hxb hxd
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hxd] at hi
        have e1 : ind (Sits n T i (b, some c)) = 0 :=
          ind_neg (fun h => sits_two hT hi h h1 (by omega))
        have e2 : ind (Sits n T i (u, some b)) = 0 :=
          ind_neg (fun h => by have := sits_same hT hi h; simp at this; omega)
        have e3 : ind (Sits n T i (c, some w)) = 0 :=
          ind_neg (fun h => sits_two hT hi h (by omega) (by omega))
        rw [nbr i, ind_pos hi, e1, e2, e3]
        norm_num
      · rw [hxb] at hi
        have e1 : ind (Sits n T i (u, some w)) = 0 :=
          ind_neg (fun h => by have := sits_same hT hi h; simp at this; omega)
        have e2 : ind (Sits n T i (b, some c)) = 0 :=
          ind_neg (fun h => sits_two hT hi h h1 (by omega))
        have e3 : ind (Sits n T i (c, some w)) = 0 :=
          ind_neg (fun h => sits_two hT hi h (by omega) (by omega))
        rw [polyD_isSkew n T i l, nbr i, ind_pos hi, e1, e2, e3]
        norm_num
    · simp only [Prod.mk.injEq] at e; omega

end QuiverMutation.TLP.Punctured
