import QuiverMutation.TLPSurf.DFaces

/-!
# Flips are mutations (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips": "We check
exchange matrices and degrees together."

The face sets of `T` and of the flip `T' = update T k y` agree away from the faces with a side carrying
`k` (`transfer`); these are the two triangles of the quadrilateral on the old resp. new diagonal, and
the change of the face sum is the mutation (`quad_ind_identity`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

/-- The indicator identity of the quadrilateral flip (labels `i`, `j` sitting on at most one side). -/
lemma quad_ind_identity {PA PB PC PD QA QB QC QD : Prop}
    (hP : (PA ∧ ¬PB ∧ ¬PC ∧ ¬PD) ∨ (¬PA ∧ PB ∧ ¬PC ∧ ¬PD) ∨ (¬PA ∧ ¬PB ∧ PC ∧ ¬PD) ∨
      (¬PA ∧ ¬PB ∧ ¬PC ∧ PD) ∨ (¬PA ∧ ¬PB ∧ ¬PC ∧ ¬PD))
    (hQ : (QA ∧ ¬QB ∧ ¬QC ∧ ¬QD) ∨ (¬QA ∧ QB ∧ ¬QC ∧ ¬QD) ∨ (¬QA ∧ ¬QB ∧ QC ∧ ¬QD) ∨
      (¬QA ∧ ¬QB ∧ ¬QC ∧ QD) ∨ (¬QA ∧ ¬QB ∧ ¬QC ∧ ¬QD)) :
    (ind (PA ∧ QD) + ind (PC ∧ QB)) - (ind (QA ∧ PD) + ind (QC ∧ PB)) =
      (ind (PB ∧ QA) + ind (PD ∧ QC)) - (ind (QB ∧ PA) + ind (QD ∧ PC)) +
      pos (ind PA + ind PC - (ind PB + ind PD)) * pos (ind QB + ind QD - (ind QA + ind QC)) -
      pos (-(ind PA + ind PC - (ind PB + ind PD))) * pos (-(ind QB + ind QD - (ind QA + ind QC))) := by
  rcases hP with ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ |
      ⟨pa, pb, pc, pd⟩ <;>
    rcases hQ with ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ |
      ⟨qa, qb, qc, qd⟩ <;>
    simp only [ind, pa, pb, pc, pd, qa, qb, qc, qd, and_true, true_and, and_false, false_and,
      if_true, if_false, pos] <;> norm_num

/-- Exchanging the subsets `E ⊆ S`, `E' ⊆ S'` with `S \ E = S' \ E'` in a sum. -/
lemma sum_surgery {α : Type*} [DecidableEq α] {S S' E E' : Finset α} (hE : E ⊆ S) (hE' : E' ⊆ S')
    (h : S \ E = S' \ E') (f f' : α → ℤ) (hf : ∀ x ∈ S \ E, f x = f' x) :
    ∑ x ∈ S', f' x = ∑ x ∈ S, f x - ∑ x ∈ E, f x + ∑ x ∈ E', f' x := by
  rw [← Finset.sum_sdiff hE, ← Finset.sum_sdiff hE', ← h, Finset.sum_congr rfl hf]
  ring

variable (n) in
/-- The label `k` sits on a side of the face `F`. -/
def KSide (T : Fin m → DArc) (k : Fin m) (F : ℕ × ℕ × Option ℕ) : Prop :=
  Sits n T k (F.1, some F.2.1) ∨ Sits n T k (F.1, F.2.2) ∨ Sits n T k (F.2.1, F.2.2)

/-- Two labels sitting on the same lifted chord (not a base chord) are equal. -/
lemma sits_inj {T : Fin m → DArc} (hT : IsDTri n T) {i j : Fin m} {c : LChord}
    (hi : Sits n T i c) (hj : Sits n T j c) (hc : ∀ v, c.2 = some v → v < c.1 + n) : i = j := by
  obtain ⟨u, w⟩ := c
  have ci := valid_coord hT i
  have cj := valid_coord hT j
  rcases w with _ | v
  · obtain ⟨hi1, si, hsi, hai⟩ := sits_spoke hi
    obtain ⟨hj1, sj, hsj, haj⟩ := sits_spoke hj
    have htt := spoke_tag hT hi1.2 hi1.1 hj1.1
    have hbi : (T i).b = (T i).a + n := hi1.1
    have hbj : (T j).b = (T j).a + n := hj1.1
    unfold Sh at hsi hsj
    exact hT.inj (darc_eq (by omega) (by omega) htt)
  · have hv := hc v rfl
    simp only at hv
    obtain ⟨hi1, si, hsi, hai, hbi⟩ := sits_fin hi
    obtain ⟨hj1, sj, hsj, haj, hbj⟩ := sits_fin hj
    unfold Sh at hsi hsj
    have ri : ¬ IsRad n (T i) := fun r => by have := ci.2.2.2.1.2 r; omega
    have rj : ¬ IsRad n (T j) := fun r => by have := cj.2.2.2.1.2 r; omega
    exact hT.inj (eq_of_lift_per (hT.valid i) (hT.valid j) ri rj (s := si) (t := sj)
      (by unfold Sh; omega) (by unfold Sh; omega) (by omega) (by omega))

/-- Labels other than `k` sit on the same chords in `T₁` and in `T₂` (same form). -/
lemma sits_congr {T₁ T₂ : Fin m → DArc} {k : Fin m} (hupd : ∀ i, i ≠ k → T₂ i = T₁ i)
    (hfold : IsFolded n T₂ ↔ IsFolded n T₁) {i : Fin m} (hi : i ≠ k) (c : LChord) :
    Sits n T₂ i c ↔ Sits n T₁ i c := by
  unfold Sits lift
  rw [hupd i hi, hfold]

/-- **Faces without the flipped label are unchanged.** -/
lemma transfer {T₁ T₂ : Fin m → DArc} (hT₂ : IsDTri n T₂) {k : Fin m}
    (hupd : ∀ i, i ≠ k → T₂ i = T₁ i) (hfold : IsFolded n T₂ ↔ IsFolded n T₁)
    (hk2 : ∀ c, Sits n T₂ k c → (∀ v, c.2 = some v → v < c.1 + n) ∧ ¬ c.2 = some (c.1 + 1))
    {F : ℕ × ℕ × Option ℕ} (hF : F ∈ faceSet n T₁) (hK : ¬ KSide n T₁ k F) :
    F ∈ faceSet n T₂ ∧ ¬ KSide n T₂ k F ∧ ∀ i j, fw n T₂ F i j = fw n T₁ F i j := by
  unfold faceSet at hF ⊢
  rw [Finset.mem_filter] at hF ⊢
  obtain ⟨hb, f1, f2, e1, e2, e3⟩ := hF
  unfold KSide at hK
  push Not at hK
  obtain ⟨k1, k2, k3⟩ := hK
  have edge : ∀ c, EdgeL n T₁ c → ¬ Sits n T₁ k c → EdgeL n T₂ c ∧ ¬ Sits n T₂ k c := by
    intro c he hk
    rcases he with h | ⟨i, hi⟩
    · refine ⟨Or.inl h, fun h2 => (hk2 c h2).2 h⟩
    · have hik : i ≠ k := by rintro rfl; exact hk hi
      have hi2 := (sits_congr hupd hfold hik c).2 hi
      refine ⟨Or.inr ⟨i, hi2⟩, fun h2 => hik (sits_inj hT₂ hi2 h2 (hk2 c h2).1)⟩
  obtain ⟨g1, h1⟩ := edge _ e1 k1
  obtain ⟨g2, h2⟩ := edge _ e2 k2
  obtain ⟨g3, h3⟩ := edge _ e3 k3
  refine ⟨⟨hb, f1, f2, g1, g2, g3⟩, ?_, fun i j => ?_⟩
  · unfold KSide; rintro (h | h | h)
    exacts [h1 h, h2 h, h3 h]
  · have s : ∀ (l : Fin m) c, (c = (F.1, some F.2.1) ∨ c = (F.1, F.2.2) ∨ c = (F.2.1, F.2.2)) →
        (Sits n T₂ l c ↔ Sits n T₁ l c) := by
      intro l c hc
      by_cases hl : l = k
      · subst hl
        rcases hc with rfl | rfl | rfl
        · exact ⟨fun h => absurd h h1, fun h => absurd h k1⟩
        · exact ⟨fun h => absurd h h2, fun h => absurd h k2⟩
        · exact ⟨fun h => absurd h h3, fun h => absurd h k3⟩
      · exact sits_congr hupd hfold hl c
    unfold fw
    rw [s i _ (Or.inl rfl), s i _ (Or.inr (Or.inl rfl)), s i _ (Or.inr (Or.inr rfl)),
      s j _ (Or.inl rfl), s j _ (Or.inr (Or.inl rfl)), s j _ (Or.inr (Or.inr rfl))]

/-- Arrows of a face without a `k`-side do not involve `k`. -/
lemma fw_k_eq_zero {T : Fin m → DArc} {k : Fin m} {F : ℕ × ℕ × Option ℕ} (hK : ¬ KSide n T k F)
    (i : Fin m) : fw n T F i k = 0 ∧ fw n T F k i = 0 := by
  unfold KSide at hK; push Not at hK
  obtain ⟨k1, k2, k3⟩ := hK
  unfold fw
  simp only [k1, k2, k3, and_false, false_and]
  simp [ind]

/-- `polyD` as a sum over the faces with a `k`-side plus a remainder; the remainder carries no arrow at
`k`. -/
lemma polyD_split {T : Fin m → DArc} (k : Fin m) (i j : Fin m) :
    polyD n T i j = ∑ F ∈ (faceSet n T).filter (fun F => ¬ KSide n T k F),
        (fw n T F i j - fw n T F j i) +
      ∑ F ∈ (faceSet n T).filter (KSide n T k), (fw n T F i j - fw n T F j i) := by
  unfold polyD
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]

lemma rem_k {T : Fin m → DArc} (k : Fin m) (i : Fin m) :
    ∑ F ∈ (faceSet n T).filter (fun F => ¬ KSide n T k F), (fw n T F i k - fw n T F k i) = 0 ∧
    ∑ F ∈ (faceSet n T).filter (fun F => ¬ KSide n T k F), (fw n T F k i - fw n T F i k) = 0 := by
  constructor <;> refine Finset.sum_eq_zero (fun F hF => ?_) <;>
  · rw [Finset.mem_filter] at hF
    obtain ⟨h1, h2⟩ := fw_k_eq_zero hF.2 i
    rw [h1, h2]; simp

/-- **Flip = mutation from the local contributions**: if `T, T'` differ only at `k` (same form, the
lifts of `T k`, `T' k` are neither base chords nor boundary sides), and the contributions `L`, `L'` of
the faces with a `k`-side change by the mutation rule, then `polyD T' = mutate k (polyD T)`. -/
theorem polyD_flip_of_local {T T' : Fin m → DArc} (hT : IsDTri n T) (hT' : IsDTri n T') {k : Fin m}
    (hupd : ∀ i, i ≠ k → T' i = T i) (hfold : IsFolded n T' ↔ IsFolded n T)
    (hk1 : ∀ c, Sits n T k c → (∀ v, c.2 = some v → v < c.1 + n) ∧ ¬ c.2 = some (c.1 + 1))
    (hk2 : ∀ c, Sits n T' k c → (∀ v, c.2 = some v → v < c.1 + n) ∧ ¬ c.2 = some (c.1 + 1))
    (L L' : Fin m → Fin m → ℤ)
    (hL : ∀ i j, ∑ F ∈ (faceSet n T).filter (KSide n T k), (fw n T F i j - fw n T F j i) = L i j)
    (hL' : ∀ i j, ∑ F ∈ (faceSet n T').filter (KSide n T' k), (fw n T' F i j - fw n T' F j i) = L' i j)
    (hk : ∀ i j, i = k ∨ j = k → L' i j = - L i j)
    (hne : ∀ i j, i ≠ k → j ≠ k →
      L' i j = L i j + pos (L i k) * pos (L k j) - pos (-L i k) * pos (-L k j)) :
    polyD n T' = mutate k (polyD n T) := by
  have hupd' : ∀ i, i ≠ k → T i = T' i := fun i hi => (hupd i hi).symm
  have hset : (faceSet n T).filter (fun F => ¬ KSide n T k F) =
      (faceSet n T').filter (fun F => ¬ KSide n T' k F) := by
    ext F
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨g1, g2, -⟩ := transfer hT' hupd hfold hk2 h1 h2
      exact ⟨g1, g2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨g1, g2, -⟩ := transfer hT hupd' hfold.symm hk1 h1 h2
      exact ⟨g1, g2⟩
  have hrem : ∀ i j, ∑ F ∈ (faceSet n T').filter (fun F => ¬ KSide n T' k F),
      (fw n T' F i j - fw n T' F j i) =
      ∑ F ∈ (faceSet n T).filter (fun F => ¬ KSide n T k F), (fw n T F i j - fw n T F j i) := by
    intro i j
    rw [← hset]
    refine Finset.sum_congr rfl (fun F hF => ?_)
    rw [Finset.mem_filter] at hF
    obtain ⟨-, -, e⟩ := transfer hT' hupd hfold hk2 hF.1 hF.2
    rw [e, e]
  have hBk : ∀ i, polyD n T i k = L i k ∧ polyD n T k i = L k i := by
    intro i
    rw [polyD_split k i k, polyD_split k k i, (rem_k k i).1, (rem_k k i).2, hL, hL]
    simp
  ext i j
  unfold mutate
  have eT : polyD n T i j = ∑ F ∈ (faceSet n T).filter (fun F => ¬ KSide n T k F),
      (fw n T F i j - fw n T F j i) + L i j := by rw [polyD_split k i j, hL]
  rw [polyD_split (T := T') k i j, hrem, hL']
  by_cases hij : i = k ∨ j = k
  · rw [if_pos hij, hk i j hij, eT]
    rcases hij with rfl | rfl
    · rw [(rem_k i j).2]; ring
    · rw [(rem_k j i).1]; ring
  · rw [if_neg hij, eT]
    push Not at hij
    rw [hne i j hij.1 hij.2, (hBk i).1, (hBk j).2]
    ring

lemma lift_add (T : Fin m → DArc) (x : DArc) (s t : ℕ) :
    lift n T x (s + t) = ((lift n T x s).1 + t, (lift n T x s).2.map (· + t)) := by
  unfold lift; split_ifs <;> simp <;> omega

/-- A face with a side carrying `k` is a translate (by `0, …, 3n`) of a face with `k` on the given
lift `e`, in the same position. -/
lemma kside_shift {T : Fin m → DArc} (hT : IsDTri n T) {k : Fin m} {F : ℕ × ℕ × Option ℕ}
    (hF : F ∈ faceSet n T) (hK : KSide n T k F) {e : LChord} (he : Sits n T k e) (he1 : n ≤ e.1)
    (he2 : e.1 < 4 * n) :
    ∃ t, (t = 0 ∨ t = n ∨ t = 2 * n ∨ t = 3 * n) ∧
      (((fadd F t).1 = e.1 ∧ some (fadd F t).2.1 = e.2) ∨ ((fadd F t).1 = e.1 ∧ (fadd F t).2.2 = e.2) ∨
        ((fadd F t).2.1 = e.1 ∧ (fadd F t).2.2 = e.2)) := by
  have ck := valid_coord hT k
  unfold faceSet faceBox at hF
  rw [Finset.mem_filter] at hF
  simp only [Finset.mem_product, Finset.mem_range] at hF
  obtain ⟨⟨hu, hv, -⟩, -⟩ := hF
  obtain ⟨s2, hs2, hle⟩ := he
  have he1' := congrArg Prod.fst hle
  have hl1 : ∀ s, (lift n T (T k) s).1 = (T k).a + s := by
    intro s; unfold lift; split_ifs <;> rfl
  rw [hl1] at he1'
  unfold Sh at hs2
  have key : ∀ (s1 : ℕ) (c : LChord), Sh n s1 → lift n T (T k) s1 = c → c.1 < 2 * n →
      ∃ t, (t = 0 ∨ t = n ∨ t = 2 * n ∨ t = 3 * n) ∧ e = (c.1 + t, c.2.map (· + t)) := by
    intro s1 c hs1 hc hc2
    have hc1 := congrArg Prod.fst hc
    rw [hl1] at hc1
    unfold Sh at hs1
    refine ⟨s2 - s1, by omega, ?_⟩
    have e2 := lift_add (n := n) T (T k) s1 (s2 - s1)
    rw [show s1 + (s2 - s1) = s2 by omega] at e2
    rw [← hle, ← hc, e2]
  unfold KSide at hK
  rcases hK with ⟨s1, hs1, hc⟩ | ⟨s1, hs1, hc⟩ | ⟨s1, hs1, hc⟩
  · obtain ⟨t, ht, rfl⟩ := key s1 _ hs1 hc (by simp only; omega)
    exact ⟨t, ht, Or.inl ⟨rfl, by unfold fadd; simp⟩⟩
  · obtain ⟨t, ht, rfl⟩ := key s1 _ hs1 hc (by simp only; omega)
    exact ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · obtain ⟨t, ht, rfl⟩ := key s1 _ hs1 hc (by simp only; omega)
    exact ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Lifts translate down by multiples of `n`. -/
lemma sits_sub {T : Fin m → DArc} (hT : IsDTri n T) {k : Fin m} {u : ℕ} {w : Option ℕ}
    (h : Sits n T k (u, w)) {t : ℕ} (ht : t = 0 ∨ t = n ∨ t = 2 * n ∨ t = 3 * n ∨ t = 4 * n)
    (htu : t ≤ u) : Sits n T k (u - t, w.map (· - t)) := by
  obtain ⟨s, hs, hl⟩ := h
  have ck := valid_coord hT k
  have hl1 : ∀ s, (lift n T (T k) s).1 = (T k).a + s := by
    intro s; unfold lift; split_ifs <;> rfl
  have e1 := congrArg Prod.fst hl
  rw [hl1] at e1
  simp only at e1
  unfold Sh at hs
  refine ⟨s - t, by unfold Sh; omega, ?_⟩
  have e2 := lift_add (n := n) T (T k) (s - t) t
  rw [show s - t + t = s by omega, hl] at e2
  rw [Prod.ext_iff] at e2
  simp only at e2
  obtain ⟨e3, e4⟩ := e2
  apply Prod.ext
  · simp only; omega
  · simp only
    rw [e4, Option.map_map]
    rcases (lift n T (T k) (s - t)).2 with _ | v
    · rfl
    · simp

/-- **The faces with a side carrying `k` are two normalized faces**: the sum over them. -/
lemma sum_two_faces {T : Fin m → DArc} (hT : IsDTri n T) {k : Fin m} {F1 F2 : ℕ × ℕ × Option ℕ}
    (hF1 : IsFace n T F1) (hF2 : IsFace n T F2) (h1u : F1.1 < 4 * n) (h2u : F2.1 < 4 * n)
    (h1s : F1.2.1 ≤ F1.1 + n) (h2s : F2.2.1 ≤ F2.1 + n)
    (h1w : ∀ w, F1.2.2 = some w → w ≤ F1.1 + n) (h2w : ∀ w, F2.2.2 = some w → w ≤ F2.1 + n)
    (hne : normF n F1 ≠ normF n F2) (hK1 : KSide n T k (normF n F1)) (hK2 : KSide n T k (normF n F2))
    (hall : ∀ F ∈ faceSet n T, KSide n T k F → F = normF n F1 ∨ F = normF n F2) (i j : Fin m) :
    ∑ F ∈ (faceSet n T).filter (KSide n T k), (fw n T F i j - fw n T F j i) =
      (fw n T F1 i j - fw n T F1 j i) + (fw n T F2 i j - fw n T F2 j i) := by
  obtain ⟨m1, w1⟩ := normF_mem hT hF1 h1u h1s h1w
  obtain ⟨m2, w2⟩ := normF_mem hT hF2 h2u h2s h2w
  have hset : (faceSet n T).filter (KSide n T k) = {normF n F1, normF n F2} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact hall F h1 h2
    · rintro (rfl | rfl)
      · exact ⟨m1, hK1⟩
      · exact ⟨m2, hK2⟩
  rw [hset, Finset.sum_pair hne, w1, w1, w2, w2]

/-- Two lifts of one label start at points that differ by a multiple of `n`. -/
lemma sits_two {T : Fin m → DArc} (hT : IsDTri n T) {l : Fin m} {u u' : ℕ} {w w' : Option ℕ}
    (h : Sits n T l (u, w)) (h' : Sits n T l (u', w')) (h1 : u < u') (h2 : u' < u + n) : False := by
  obtain ⟨s, hs, hl⟩ := h
  obtain ⟨s', hs', hl'⟩ := h'
  have hl1 : ∀ s, (lift n T (T l) s).1 = (T l).a + s := by
    intro s; unfold lift; split_ifs <;> rfl
  have e1 := congrArg Prod.fst hl; have e2 := congrArg Prod.fst hl'
  rw [hl1] at e1 e2; simp only at e1 e2
  unfold Sh at hs hs'
  omega

/-- Two lifts of one label with the same start coincide. -/
lemma sits_same {T : Fin m → DArc} (hT : IsDTri n T) {l : Fin m} {u : ℕ} {w w' : Option ℕ}
    (h : Sits n T l (u, w)) (h' : Sits n T l (u, w')) : w = w' := by
  obtain ⟨s, hs, hl⟩ := h
  obtain ⟨s', hs', hl'⟩ := h'
  have hl1 : ∀ s, (lift n T (T l) s).1 = (T l).a + s := by
    intro s; unfold lift; split_ifs <;> rfl
  have e1 := congrArg Prod.fst hl; have e2 := congrArg Prod.fst hl'
  rw [hl1] at e1 e2; simp only at e1 e2
  have : s = s' := by omega
  subst this
  exact (Prod.mk.inj (hl.symm.trans hl')).2



lemma one_of_five {A B C D : Prop} (p1 : A → B → False) (p2 : A → C → False) (p3 : A → D → False)
    (p4 : B → C → False) (p5 : B → D → False) (p6 : C → D → False) :
    (A ∧ ¬B ∧ ¬C ∧ ¬D) ∨ (¬A ∧ B ∧ ¬C ∧ ¬D) ∨ (¬A ∧ ¬B ∧ C ∧ ¬D) ∨ (¬A ∧ ¬B ∧ ¬C ∧ D) ∨
      (¬A ∧ ¬B ∧ ¬C ∧ ¬D) := by
  by_cases a : A
  · exact Or.inl ⟨a, fun b => p1 a b, fun c => p2 a c, fun d => p3 a d⟩
  by_cases b : B
  · exact Or.inr (Or.inl ⟨a, b, fun c => p4 b c, fun d => p5 b d⟩)
  by_cases c : C
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, fun d => p6 c d⟩))
  by_cases d : D
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, d⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c, d⟩)))

/-- Arrows of the face `abc` (diagonal `ac` carried by `k`). -/
noncomputable def qF1 (k : Fin m) (PA PB : Fin m → Prop) (i j : Fin m) : ℤ :=
  ind (PA i ∧ j = k) + ind (i = k ∧ PB j) + ind (PB i ∧ PA j)
/-- Arrows of the face `acd`. -/
noncomputable def qF2 (k : Fin m) (PC PD : Fin m → Prop) (i j : Fin m) : ℤ :=
  ind (i = k ∧ PD j) + ind (PD i ∧ PC j) + ind (PC i ∧ j = k)
/-- Arrows of the face `abd` (diagonal `bd` carried by `k`). -/
noncomputable def qG1 (k : Fin m) (PA PD : Fin m → Prop) (i j : Fin m) : ℤ :=
  ind (PA i ∧ PD j) + ind (PD i ∧ j = k) + ind (i = k ∧ PA j)
/-- Arrows of the face `bcd`. -/
noncomputable def qG2 (k : Fin m) (PB PC : Fin m → Prop) (i j : Fin m) : ℤ :=
  ind (PB i ∧ j = k) + ind (i = k ∧ PC j) + ind (PC i ∧ PB j)

/-- **The local identity of a quadrilateral flip** (labels sit on at most one side; `k` on none). -/
lemma local_quad {k : Fin m} {PA PB PC PD : Fin m → Prop}
    (hk : ¬ PA k ∧ ¬ PB k ∧ ¬ PC k ∧ ¬ PD k)
    (excl : ∀ l, (PA l ∧ ¬PB l ∧ ¬PC l ∧ ¬PD l) ∨ (¬PA l ∧ PB l ∧ ¬PC l ∧ ¬PD l) ∨
      (¬PA l ∧ ¬PB l ∧ PC l ∧ ¬PD l) ∨ (¬PA l ∧ ¬PB l ∧ ¬PC l ∧ PD l) ∨
      (¬PA l ∧ ¬PB l ∧ ¬PC l ∧ ¬PD l)) :
    (∀ i j, i = k ∨ j = k →
      (qG1 k PA PD i j - qG1 k PA PD j i) + (qG2 k PB PC i j - qG2 k PB PC j i) =
        -((qF1 k PA PB i j - qF1 k PA PB j i) + (qF2 k PC PD i j - qF2 k PC PD j i))) ∧
    (∀ i j, i ≠ k → j ≠ k →
      (qG1 k PA PD i j - qG1 k PA PD j i) + (qG2 k PB PC i j - qG2 k PB PC j i) =
        (qF1 k PA PB i j - qF1 k PA PB j i) + (qF2 k PC PD i j - qF2 k PC PD j i) +
        pos ((qF1 k PA PB i k - qF1 k PA PB k i) + (qF2 k PC PD i k - qF2 k PC PD k i)) *
          pos ((qF1 k PA PB k j - qF1 k PA PB j k) + (qF2 k PC PD k j - qF2 k PC PD j k)) -
        pos (-((qF1 k PA PB i k - qF1 k PA PB k i) + (qF2 k PC PD i k - qF2 k PC PD k i))) *
          pos (-((qF1 k PA PB k j - qF1 k PA PB j k) + (qF2 k PC PD k j - qF2 k PC PD j k)))) := by
  obtain ⟨ka, kb, kc, kd⟩ := hk
  constructor
  · intro i j hij
    unfold qF1 qF2 qG1 qG2
    rcases hij with rfl | rfl
    · by_cases hj : j = i
      · subst hj; simp [ind, ka, kb, kc, kd]
      · simp only [hj, ka, kb, kc, kd, true_and, and_true, false_and, and_false, ind, if_false]
        split_ifs <;> ring
    · by_cases hi : i = j
      · subst hi; simp [ind, ka, kb, kc, kd]
      · simp only [hi, ka, kb, kc, kd, true_and, and_true, false_and, and_false, ind, if_false]
        split_ifs <;> ring
  · intro i j hi hj
    have hik : k ≠ i := fun e => hi e.symm
    have hjk : k ≠ j := fun e => hj e.symm
    have hBik : (qF1 k PA PB i k - qF1 k PA PB k i) + (qF2 k PC PD i k - qF2 k PC PD k i) =
        ind (PA i) + ind (PC i) - (ind (PB i) + ind (PD i)) := by
      unfold qF1 qF2
      simp only [hi, hik, ka, kb, kc, kd, and_false, false_and, and_true, true_and]
      simp [ind]; ring
    have hBkj : (qF1 k PA PB k j - qF1 k PA PB j k) + (qF2 k PC PD k j - qF2 k PC PD j k) =
        ind (PB j) + ind (PD j) - (ind (PA j) + ind (PC j)) := by
      unfold qF1 qF2
      simp only [hj, hjk, ka, kb, kc, kd, and_false, false_and, and_true, true_and]
      simp [ind]; ring
    rw [hBik, hBkj]
    have := quad_ind_identity (excl i) (excl j)
    unfold qF1 qF2 qG1 qG2
    simp only [hi, hj, ka, kb, kc, kd, and_false, false_and, and_true, true_and]
    have z : ind False = 0 := ind_neg id
    simp only [z, add_zero, zero_add]
    linarith [this]

/-! ### The flip of a diagonal `ac` -/

section AC

variable {T : Fin m → DArc} (hT : IsDTri n T) {a b c : ℕ} {d : Option ℕ}
  (hq : QuadD n T a b c d) (ha : n ≤ a) (ha3 : a < 3 * n) (hc : c < a + n)
  (hd : ∀ w, d = some w → w ≤ a + n)
  {k : Fin m} (hk : ¬ IsRad n (T k)) {sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n)
  (hxa : (T k).a + sx = a) (hxc : (T k).b + sx = c)
  {y : DArc} (hy : FlipData n T k y) (hyl : Sits n (Function.update T k y) k (b, d))
  (hfold : IsFolded n (Function.update T k y) ↔ IsFolded n T)
include hT hq ha ha3 hc hd hk hsx hxa hxc hy hyl hfold

set_option maxHeartbeats 1000000 in
/-- **Flip of the diagonal `ac` of a quadrilateral `a < b < c < d` (`d = ∞` allowed) is the
mutation.** -/
theorem polyD_update_ac : polyD n (Function.update T k y) = mutate k (polyD n T) := by
  set T' := Function.update T k y with hT'def
  have hT' : IsDTri n T' := hy.isDTri hT
  have hupd : ∀ i, i ≠ k → T' i = T i := fun i hi => Function.update_of_ne hi _ _
  have hq0 := hq
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have ck := valid_coord hT k
  have hks : ¬ SpokeLab n T (T k) := fun h => hk h.1
  have hkn : (T k).b < (T k).a + n := by
    have := ck.2.2.1; by_contra h; exact hk ((ck.2.2.2.1).1 (by omega))
  have hk2' := ck.2.2.2.2 hk
  have hX : Sits n T k (a, some c) := by
    have := sits_of_fin hks (s := sx) (by unfold Sh; omega); rwa [hxa, hxc] at this
  -- lifts of the old and new arcs
  have hk1 : ∀ e, Sits n T k e → (∀ v, e.2 = some v → v < e.1 + n) ∧ ¬ e.2 = some (e.1 + 1) := by
    intro e he
    obtain ⟨u, w⟩ := e
    rcases w with _ | v
    · exact absurd (sits_spoke he).1 hks
    · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin he
      simp only [Option.some.injEq]
      exact ⟨fun v' hv' => by omega, by omega⟩
  have hyT' : T' k = y := Function.update_self _ _ _
  have hk2 : ∀ e, Sits n T' k e → (∀ v, e.2 = some v → v < e.1 + n) ∧ ¬ e.2 = some (e.1 + 1) := by
    intro e he
    obtain ⟨u, w⟩ := e
    rcases w with _ | v
    · simp
    · obtain ⟨hns, s, hs, e1, e2⟩ := sits_fin he
      rcases d with _ | w'
      · exact absurd (sits_spoke hyl).1 hns
      · obtain ⟨-, s', hs', e3, e4⟩ := sits_fin hyl
        have := hd w' rfl; have := h3 w' rfl
        simp only [Option.some.injEq]
        exact ⟨fun v' hv' => by omega, by omega⟩
  -- the sides do not carry `k`
  have nX : ∀ e, (e = (a, some b) ∨ e = (b, some c) ∨ e = (c, d) ∨ e = (a, d)) → ¬ Sits n T k e := by
    rintro e he hs
    rcases he with rfl | rfl | rfl | rfl
    · have := sits_same hT hX hs; simp at this; omega
    · exact sits_two hT hX hs h1 (by omega)
    · rcases d with _ | w
      · exact hks (sits_spoke hs).1
      · exact sits_two hT hX hs (by omega) (by omega)
    · have := sits_same hT hX hs; subst this; have := h3 c rfl; omega
  have nY : ∀ e, (e = (a, some b) ∨ e = (b, some c) ∨ e = (c, d) ∨ e = (a, d)) → ¬ Sits n T' k e := by
    rintro e he hs
    rcases he with rfl | rfl | rfl | rfl
    · exact sits_two hT' hs hyl h1 (by omega)
    · have := sits_same hT' hyl hs; subst this; have := h3 c rfl; omega
    · exact sits_two hT' hyl hs h2 (by omega)
    · exact sits_two hT' hs hyl h1 (by omega)
  have sc : ∀ l e, (e = (a, some b) ∨ e = (b, some c) ∨ e = (c, d) ∨ e = (a, d)) →
      (Sits n T' l e ↔ Sits n T l e) := by
    intro l e he
    by_cases hl : l = k
    · subst hl; exact ⟨fun h => absurd h (nY e he), fun h => absurd h (nX e he)⟩
    · exact sits_congr hupd hfold hl e
  have eT' : ∀ e, (e = (a, some b) ∨ e = (b, some c) ∨ e = (c, d) ∨ e = (a, d)) →
      EdgeL n T e → EdgeL n T' e := by
    intro e he h
    rcases h with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, (sc i e he).2 hi⟩
  have hq' : QuadD n T' a b c d := ⟨h1, h2, h3, eT' _ (Or.inl rfl) eab, eT' _ (Or.inr (Or.inl rfl)) ebc,
    eT' _ (Or.inr (Or.inr (Or.inl rfl))) ecd, eT' _ (Or.inr (Or.inr (Or.inr rfl))) ead⟩
  -- identification of the diagonals
  have iX : ∀ l, Sits n T l (a, some c) ↔ l = k := fun l =>
    ⟨fun h => sits_inj hT h hX (fun v hv => by simp at hv; omega), fun h => h ▸ hX⟩
  have iY : ∀ l, Sits n T' l (b, d) ↔ l = k := fun l =>
    ⟨fun h => sits_inj hT' h hyl (hk2 _ hyl).1, fun h => h ▸ hyl⟩
  -- faces
  have fF1 : IsFace n T (a, b, some c) :=
    ⟨h1, fun w hw => (Option.some.inj hw) ▸ h2, eab, Or.inr ⟨k, hX⟩, ebc⟩
  have fF2 : IsFace n T (a, c, d) := ⟨lt_trans h1 h2, h3, Or.inr ⟨k, hX⟩, ead, ecd⟩
  have fG1 : IsFace n T' (a, b, d) := ⟨h1, fun w hw => lt_trans h2 (h3 w hw), hq'.2.2.2.1,
    hq'.2.2.2.2.2.2, Or.inr ⟨k, hyl⟩⟩
  have fG2 : IsFace n T' (b, c, d) := ⟨h2, h3, hq'.2.2.2.2.1, Or.inr ⟨k, hyl⟩, hq'.2.2.2.2.2.1⟩
  obtain ⟨ta1, ta2, ta3⟩ := normT_cases (n := n) (u := a) (by omega)
  obtain ⟨tb1, tb2, tb3⟩ := normT_cases (n := n) (u := b) (by omega)
  have hL := sum_two_faces hT fF1 fF2 (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (fun w hw => by simp at hw; omega) (fun w hw => hd w hw)
    (by unfold normF; simp only [ne_eq, Prod.mk.injEq]; omega)
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inl (sits_sub hT hX (t := normT n a) ta1 ta2)))
    (by unfold normF KSide; simp only
        exact Or.inl (sits_sub hT hX (t := normT n a) ta1 ta2))
    (fun F hF hK => by
      obtain ⟨t, ht, hpos⟩ := kside_shift hT hF hK hX (by simp only; omega) (by simp only; omega)
      have hfF := hF
      unfold faceSet faceBox at hfF; rw [Finset.mem_filter] at hfF
      simp only [Finset.mem_product, Finset.mem_range] at hfF
      obtain ⟨hG, -⟩ := isFace_fadd_of_mem hT hF ht
      rcases face_ac hT hq0 hG (by simpa using hpos) with hG' | hG'
      · exact Or.inl (eq_normF hfF.1.1 (by omega) hG')
      · exact Or.inr (eq_normF hfF.1.1 (by omega) hG'))
  have hL' := sum_two_faces hT' fG1 fG2 (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by simp only; omega) (fun w hw => hd w hw)
    (fun w hw => by simp only at hw ⊢; have := hd w hw; omega)
    (by unfold normF; simp only [ne_eq, Prod.mk.injEq]; omega)
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inr (sits_sub hT' hyl (t := normT n a) ta1 (by omega))))
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inl (sits_sub hT' hyl (t := normT n b) tb1 tb2)))
    (fun F hF hK => by
      obtain ⟨t, ht, hpos⟩ := kside_shift hT' hF hK hyl (by simp only; omega) (by simp only; omega)
      have hfF := hF
      unfold faceSet faceBox at hfF; rw [Finset.mem_filter] at hfF
      simp only [Finset.mem_product, Finset.mem_range] at hfF
      obtain ⟨hG, -⟩ := isFace_fadd_of_mem hT' hF ht
      rcases face_bd hT' hq' hG (by simpa using hpos) with hG' | hG'
      · exact Or.inl (eq_normF hfF.1.1 (by omega) hG')
      · exact Or.inr (eq_normF hfF.1.1 (by omega) hG'))
  -- the local identity
  have excl : ∀ l, (Sits n T l (a, some b) ∧ ¬ Sits n T l (b, some c) ∧ ¬ Sits n T l (c, d) ∧
      ¬ Sits n T l (a, d)) ∨ (¬ Sits n T l (a, some b) ∧ Sits n T l (b, some c) ∧
      ¬ Sits n T l (c, d) ∧ ¬ Sits n T l (a, d)) ∨ (¬ Sits n T l (a, some b) ∧
      ¬ Sits n T l (b, some c) ∧ Sits n T l (c, d) ∧ ¬ Sits n T l (a, d)) ∨
      (¬ Sits n T l (a, some b) ∧ ¬ Sits n T l (b, some c) ∧ ¬ Sits n T l (c, d) ∧
      Sits n T l (a, d)) ∨ (¬ Sits n T l (a, some b) ∧ ¬ Sits n T l (b, some c) ∧
      ¬ Sits n T l (c, d) ∧ ¬ Sits n T l (a, d)) := by
    intro l
    have p1 : Sits n T l (a, some b) → Sits n T l (b, some c) → False :=
      fun h h' => sits_two hT h h' h1 (by omega)
    have p2 : Sits n T l (a, some b) → Sits n T l (c, d) → False :=
      fun h h' => sits_two hT h h' (by omega) (by omega)
    have p3 : Sits n T l (a, some b) → Sits n T l (a, d) → False := fun h h' => by
      have := sits_same hT h h'
      rcases d with _ | w
      · simp at this
      · simp only [Option.some.injEq] at this; have := h3 w rfl; omega
    have p4 : Sits n T l (b, some c) → Sits n T l (c, d) → False :=
      fun h h' => sits_two hT h h' h2 (by omega)
    have p5 : Sits n T l (b, some c) → Sits n T l (a, d) → False :=
      fun h h' => sits_two hT h' h h1 (by omega)
    have p6 : Sits n T l (c, d) → Sits n T l (a, d) → False :=
      fun h h' => sits_two hT h' h (by omega) (by omega)
    exact one_of_five p1 p2 p3 p4 p5 p6
  have nk : ¬ Sits n T k (a, some b) ∧ ¬ Sits n T k (b, some c) ∧ ¬ Sits n T k (c, d) ∧
      ¬ Sits n T k (a, d) :=
    ⟨nX _ (Or.inl rfl), nX _ (Or.inr (Or.inl rfl)), nX _ (Or.inr (Or.inr (Or.inl rfl))),
      nX _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  have eF1 : ∀ i j, fw n T (a, b, some c) i j =
      qF1 k (fun l => Sits n T l (a, some b)) (fun l => Sits n T l (b, some c)) i j := by
    intro i j; unfold fw qF1; simp only [iX]
  have eF2 : ∀ i j, fw n T (a, c, d) i j =
      qF2 k (fun l => Sits n T l (c, d)) (fun l => Sits n T l (a, d)) i j := by
    intro i j; unfold fw qF2; simp only [iX]
  have eG1 : ∀ i j, fw n T' (a, b, d) i j =
      qG1 k (fun l => Sits n T l (a, some b)) (fun l => Sits n T l (a, d)) i j := by
    intro i j; unfold fw qG1
    simp only [iY, sc _ _ (Or.inl rfl), sc _ _ (Or.inr (Or.inr (Or.inr rfl)))]
  have eG2 : ∀ i j, fw n T' (b, c, d) i j =
      qG2 k (fun l => Sits n T l (b, some c)) (fun l => Sits n T l (c, d)) i j := by
    intro i j; unfold fw qG2
    simp only [iY, sc _ _ (Or.inr (Or.inl rfl)), sc _ _ (Or.inr (Or.inr (Or.inl rfl)))]
  obtain ⟨hk', hne'⟩ := local_quad (k := k) (PA := fun l => Sits n T l (a, some b))
    (PB := fun l => Sits n T l (b, some c)) (PC := fun l => Sits n T l (c, d))
    (PD := fun l => Sits n T l (a, d)) nk excl
  refine polyD_flip_of_local hT hT' hupd hfold hk1 hk2 _ _ hL hL' (fun i j hij => ?_)
    (fun i j hi hj => ?_)
  · rw [eF1, eF1, eF2, eF2, eG1, eG1, eG2, eG2]; exact hk' i j hij
  · rw [eF1, eF1, eF2, eF2, eG1, eG1, eG2, eG2, eF1 i k, eF1 k i, eF2 i k, eF2 k i, eF1 k j, eF1 j k,
      eF2 k j, eF2 j k]
    exact hne' i j hi hj

end AC

end QuiverMutation.TLP.Punctured
