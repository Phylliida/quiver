import QuiverMutation.COQ.CycleReduce

/-!
# Totally proper COQs: winding numbers and uniqueness ([FN, §14])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

* `TotallyProper.of_pmClass`: total properness passes to every COQ of the proper mutation class.
* `TotallyProper.exists_mutateSeq` ([FN, §14]): in a totally proper COQ every mutation is proper, so
  every sequence of mutations is realized inside the proper mutation class.
* `wind_triangle`: in a proper COQ every chordless triangle has winding number `±1` (oriented) or `0`.
* **`fn_prop_14_9`** ([FN, Prop 14.9]), **`fn_cor_14_10`** ([FN, Cor 14.10]): in a totally proper COQ,
  every chordless cycle has winding number `1` (forward oriented), `-1` (backward oriented) or `0`;
  i.e. a totally proper ordering lies in `Λ(B)` (`InLambda`). Proof: induction on the length, removing
  an interior vertex by a proper mutation ([FN, Lemma 14.8], `reduce_wind`) or first mutating at a
  source of the cycle (`source_wind`).
* **`fn_thm_14_3`** ([FN, Thm 14.3]): a quiver has at most one totally proper cyclic ordering up to
  wiggles.
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

lemma TotallyProper.of_pmClass {B : Mat n} {o : Equiv.Perm (Fin n)} (h : TotallyProper B o)
    {q : Mat n × Equiv.Perm (Fin n)} (hq : PMClass (B, o) q) : TotallyProper q.1 q.2 :=
  fun q' hq' => h q' (hq.trans hq')

lemma TotallyProper.isProperCOQ {B : Mat n} {o : Equiv.Perm (Fin n)} (h : TotallyProper B o) :
    IsProperCOQ B o := h (B, o) Relation.ReflTransGen.refl

/-- One mutation of a totally proper COQ is a proper mutation: it is realized in the class. -/
lemma TotallyProper.exists_mutate {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (h : TotallyProper B o) (k : Fin n) :
    ∃ o', PMClass (B, o) (mutate k B, o') := by
  obtain ⟨o1, h1, hk⟩ := exists_linProper_of_properInClass hB (h.isProperCOQ k)
  exact ⟨moveLast o1 k, (PMClass.of_wEquiv h1).tail (PMStep.mutation B o1 k hk)⟩

/-- **[FN, §14]** In a totally proper COQ, every sequence of mutations consists of proper mutations:
the mutated quiver, with a suitable cyclic ordering, lies in the proper mutation class (and is again
totally proper). -/
theorem TotallyProper.exists_mutateSeq {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (h : TotallyProper B o) (ks : List (Fin n)) :
    ∃ o', PMClass (B, o) (mutateSeq ks B, o') ∧ TotallyProper (mutateSeq ks B) o' := by
  induction ks generalizing B o with
  | nil => exact ⟨o, Relation.ReflTransGen.refl, h⟩
  | cons k ks ih =>
    obtain ⟨o1, h1⟩ := h.exists_mutate hB k
    obtain ⟨o2, h2, h2'⟩ := ih (mutate_isSkew hB) (h.of_pmClass h1)
    exact ⟨o2, h1.trans h2, h2'⟩

/-! ### Triangles -/

lemma eta_of_pos {B : Mat n} {o : Equiv.Perm (Fin n)} {x y : Fin n} (h : 0 < B x y) :
    eta B o x y = if opos o y < opos o x then 1 else 0 := by
  unfold eta; simp [h, not_lt.2 h.le]

lemma eta_of_neg {B : Mat n} {o : Equiv.Perm (Fin n)} {x y : Fin n} (h : B x y < 0) :
    eta B o x y = -(if opos o x < opos o y then 1 else 0) := by
  unfold eta; simp [h, not_lt.2 h.le]

lemma wind_three (B : Mat n) (o : Equiv.Perm (Fin n)) (w : Fin 3 → Fin n) :
    wind B o w = eta B o (w 0) (w 1) + eta B o (w 1) (w 2) + eta B o (w 2) (w 0) := by
  rw [wind_eq_sum_eta, Fin.sum_univ_three]
  rfl

lemma isFwd_three {B : Mat n} {w : Fin 3 → Fin n} :
    IsFwd B w ↔ 0 < B (w 0) (w 1) ∧ 0 < B (w 1) (w 2) ∧ 0 < B (w 2) (w 0) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨a, b, c⟩ i; fin_cases i
    · exact a
    · exact b
    · exact c

lemma isBwd_three {B : Mat n} {w : Fin 3 → Fin n} :
    IsBwd B w ↔ B (w 0) (w 1) < 0 ∧ B (w 1) (w 2) < 0 ∧ B (w 2) (w 0) < 0 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨a, b, c⟩ i; fin_cases i
    · exact a
    · exact b
    · exact c

/-- In a proper COQ every chordless triangle has winding number `1`, `-1` or `0` according as it is
forward oriented, backward oriented or not oriented. -/
theorem wind_triangle {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hprop : IsProperCOQ B o)
    {w : Fin 3 → Fin n} (hw : IsChordlessCycle B w) : wind B o w = expV B w := by
  have e0 : B (w 0) (w 1) ≠ 0 := hw.adj 0
  have e1 : B (w 1) (w 2) ≠ 0 := hw.adj 1
  have e2 : B (w 2) (w 0) ≠ 0 := hw.adj 2
  have hwc := hw.isCycle
  -- a proper representative at each vertex
  obtain ⟨o0, h0, p0⟩ := hprop (w 0)
  obtain ⟨o1, h1, p1⟩ := hprop (w 1)
  obtain ⟨o2, h2, p2⟩ := hprop (w 2)
  have r0 := wind_eq_of_wEquiv hB h0 w hwc
  have r1 := wind_eq_of_wEquiv hB h1 w hwc
  have r2 := wind_eq_of_wEquiv hB h2 w hwc
  have n10 : ∀ {x y}, 0 < B x y → 0 < B y x → False := fun {x y} h h' => by
    rw [hB] at h'; linarith
  unfold expV
  simp only [isFwd_three, isBwd_three]
  rcases lt_or_gt_of_ne e0 with s0 | s0 <;> rcases lt_or_gt_of_ne e1 with s1 | s1 <;>
    rcases lt_or_gt_of_ne e2 with s2 | s2
  · -- backward oriented: vertex `w 1` on `w 2 → w 1 → w 0`
    have c := p1 (w 2) (w 0) (by rw [hB]; linarith) (by rw [hB]; linarith)
    rw [r1, wind_three, eta_of_neg s0, eta_of_neg s1, eta_of_neg s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega
  · -- `w 1` on `w 2 → w 1 → w 0`, not oriented
    have c := p1 (w 2) (w 0) (by rw [hB]; linarith) (by rw [hB]; linarith)
    rw [r1, wind_three, eta_of_neg s0, eta_of_neg s1, eta_of_pos s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega
  · -- `w 0` on `w 2 → w 0 → w 1`? signs: s0 < 0, s1 > 0, s2 < 0: `w 1 → w 0 → w 2`
    have c := p0 (w 1) (w 2) (by rw [hB]; linarith) (by rw [hB]; linarith)
    rw [r0, wind_three, eta_of_neg s0, eta_of_pos s1, eta_of_neg s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega
  · -- s0 < 0, s1 > 0, s2 > 0: `w 1 → w 2 → w 0`, vertex `w 2`
    have c := p2 (w 1) (w 0) s1 s2
    rw [r2, wind_three, eta_of_neg s0, eta_of_pos s1, eta_of_pos s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega
  · -- s0 > 0, s1 < 0, s2 < 0: `w 0 → w 2 → w 1`, vertex `w 2`
    have c := p2 (w 0) (w 1) (by rw [hB]; linarith) (by rw [hB]; linarith)
    rw [r2, wind_three, eta_of_pos s0, eta_of_neg s1, eta_of_neg s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega
  · -- s0 > 0, s1 < 0, s2 > 0: `w 2 → w 0 → w 1`, vertex `w 0`
    have c := p0 (w 2) (w 1) s2 s0
    rw [r0, wind_three, eta_of_pos s0, eta_of_neg s1, eta_of_pos s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega
  · -- s0 > 0, s1 > 0, s2 < 0: `w 0 → w 1 → w 2`, vertex `w 1`
    have c := p1 (w 0) (w 2) s0 s1
    rw [r1, wind_three, eta_of_pos s0, eta_of_pos s1, eta_of_neg s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega
  · -- forward oriented
    have c := p1 (w 0) (w 2) s0 s1
    rw [r1, wind_three, eta_of_pos s0, eta_of_pos s1, eta_of_pos s2]
    simp only [CycOrd] at c
    simp only [s0, s1, s2, not_lt.2 s0.le, not_lt.2 s1.le, not_lt.2 s2.le, and_true, true_and,
      and_false, false_and, if_true, if_false]
    split_ifs <;> omega

/-! ### Chordless cycles of arbitrary length -/

/-- **[FN, Prop 14.9]** (for every chordless cycle of a totally proper COQ, not only for COQs whose
underlying graph is a cycle): a chordless cycle in a totally proper COQ has winding number `1` if it
is forward oriented, `-1` if it is backward oriented, and `0` otherwise. -/
theorem fn_prop_14_9 : ∀ (ℓ : ℕ) (B : Mat n) (o : Equiv.Perm (Fin n)), IsSkew B →
    TotallyProper B o → ∀ w : Fin ℓ → Fin n, IsChordlessCycle B w → wind B o w = expV B w := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  intro B o hB htp w hw
  have h3 := hw.three
  rcases Nat.lt_or_ge ℓ 4 with hl | hl
  · obtain rfl : ℓ = 3 := by omega
    exact wind_triangle hB htp.isProperCOQ hw
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 + 1 := ⟨ℓ - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  -- removing an interior vertex `v last`
  have hred : ∀ (B : Mat n) (o : Equiv.Perm (Fin n)), IsSkew B → TotallyProper B o →
      ∀ v : Fin (m + 1 + 1) → Fin n, IsChordlessCycle B v →
        interiorAt B v (Fin.last (m + 1)) → wind B o v = expV B v := by
    intro B o hB htp v hv hint
    obtain ⟨o1, h1, hk1⟩ := exists_linProper_of_properInClass hB (htp.isProperCOQ (v (Fin.last (m + 1))))
    obtain ⟨hc, he, hwd⟩ := reduce_wind hm hB hv hint
    have htp' : TotallyProper (mutate (v (Fin.last (m + 1))) B) (moveLast o1 (v (Fin.last (m + 1)))) :=
      htp.of_pmClass ((PMClass.of_wEquiv h1).tail (PMStep.mutation B o1 _ hk1))
    have := ih (m + 1) (by omega) _ _ (mutate_isSkew hB) htp' _ hc
    rw [wind_eq_of_wEquiv hB h1 v hv.isCycle, ← hwd o1 hk1, this, he]
  by_cases hint : ∃ i, interiorAt B w i
  · obtain ⟨i, hi⟩ := hint
    have hs : interiorAt B (shiftW (i - Fin.last (m + 1)) w) (Fin.last (m + 1)) := by
      rw [interiorAt_shift, add_sub_cancel]; exact hi
    rw [← shiftW_wind (i - Fin.last (m + 1)), ← shiftW_expV (i - Fin.last (m + 1))]
    exact hred B o hB htp _ (shiftW_chordless _ hw) hs
  push Not at hint
  -- no interior vertex: there is a source of the cycle
  have hsrc : ∃ i, sourceAt B w i := by
    have hL := hint (Fin.last (m + 1))
    unfold interiorAt at hL
    rw [last_sub_one, Fin.last_add_one] at hL
    have e1 : B (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) ≠ 0 := by
      have := hw.adj (Fin.castSucc (Fin.last m)); rwa [rot_castSucc_last] at this
    have e2 : B (w (Fin.last (m + 1))) (w 0) ≠ 0 := by
      have := hw.adj (Fin.last (m + 1)); rwa [finRotate_last] at this
    rcases lt_or_gt_of_ne e1 with h1 | h1
    · have h2 : 0 < B (w (Fin.last (m + 1))) (w 0) := by
        rcases lt_or_gt_of_ne e2 with h | h
        · exact absurd (Or.inr ⟨h1, h⟩) hL
        · exact h
      refine ⟨Fin.last (m + 1), ?_⟩
      unfold sourceAt; rw [last_sub_one, Fin.last_add_one]
      exact ⟨by rw [hB]; linarith, h2⟩
    · have h2 : B (w (Fin.last (m + 1))) (w 0) < 0 := by
        rcases lt_or_gt_of_ne e2 with h | h
        · exact h
        · exact absurd (Or.inl ⟨h1, h⟩) hL
      have h0 := hint 0
      unfold interiorAt at h0
      rw [zero_sub_one', zero_add] at h0
      have e3 : B (w 0) (w 1) ≠ 0 := by
        have := hw.adj 0; rwa [finRotate_succ_apply, zero_add] at this
      have h3 : 0 < B (w 0) (w 1) := by
        rcases lt_or_gt_of_ne e3 with h | h
        · exact absurd (Or.inr ⟨h2, h⟩) h0
        · exact h
      refine ⟨0, ?_⟩
      unfold sourceAt; rw [zero_sub_one', zero_add]
      exact ⟨by rw [hB]; linarith, h3⟩
  obtain ⟨i, hi⟩ := hsrc
  set s := i - Fin.last (m + 1)
  have hv := shiftW_chordless s hw
  have hvs : sourceAt B (shiftW s w) (Fin.last (m + 1)) := by
    rw [sourceAt_shift, add_sub_cancel]; exact hi
  have hv0 : ¬ interiorAt B (shiftW s w) 0 := by
    rw [interiorAt_shift]; exact hint _
  set v := shiftW s w
  obtain ⟨o1, h1, hk1⟩ := exists_linProper_of_properInClass hB (htp.isProperCOQ (v (Fin.last (m + 1))))
  obtain ⟨hc, he, hint', hwd⟩ := source_wind hm hB hv hvs hv0
  have htp' : TotallyProper (mutate (v (Fin.last (m + 1))) B) (moveLast o1 (v (Fin.last (m + 1)))) :=
    htp.of_pmClass ((PMClass.of_wEquiv h1).tail (PMStep.mutation B o1 _ hk1))
  have hu : interiorAt (mutate (v (Fin.last (m + 1))) B) (shiftW 1 v) (Fin.last (m + 1)) := by
    rw [interiorAt_shift, Fin.last_add_one]; exact hint'
  have := hred _ _ (mutate_isSkew hB) htp' _ (shiftW_chordless 1 hc) hu
  rw [shiftW_wind, shiftW_expV] at this
  rw [← shiftW_wind s, ← shiftW_expV s, wind_eq_of_wEquiv hB h1 v hv.isCycle, ← hwd o1 hk1, this, he]

/-- **[FN, Cor 14.10]** In a totally proper COQ, every full subquiver supported on a chordless cycle
has winding number `±1` if the cycle is oriented (the sign given by the direction of traversal) and
`0` otherwise. In other words, a totally proper ordering lies in `Λ(B)`. -/
theorem fn_cor_14_10 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : TotallyProper B o) :
    InLambda B o := fun ℓ w hw => fn_prop_14_9 ℓ B o hB h w hw

/-- **[FN, Thm 14.3]** A quiver possesses at most one totally proper cyclic ordering, up to wiggles. -/
theorem fn_thm_14_3 {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : TotallyProper B o)
    (h' : TotallyProper B o') : WEquiv B o o' :=
  wEquiv_of_inLambda hB (fn_cor_14_10 hB h) (fn_cor_14_10 hB h')

/-! Old names (numbers counted with hidden environments of the source). -/

@[deprecated fn_prop_14_9 (since := "2026-12-08")] alias fn_prop_14_11 := fn_prop_14_9
@[deprecated fn_cor_14_10 (since := "2026-12-08")] alias fn_cor_14_12 := fn_cor_14_10

end QuiverMutation.COQ
