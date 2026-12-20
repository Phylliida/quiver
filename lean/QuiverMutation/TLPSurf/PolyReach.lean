import QuiverMutation.TLPSurf.PolyMut

/-!
# Inserting diagonals by flips; the fan (TLPSURF, type A model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A", "Diagonals and reference
degrees": "any prescribed diagonal can be inserted by repeatedly flipping the first diagonal it
crosses starting from one of its ends. The replacement is incident to that end, so the crossing count
decreases by one. This preserves every specified diagonal already present which the desired one
avoids." A fan based at vertex `0` gives a directed path.

* `flipSeq N T ks`: flips along a word; `polyB_flipSeq` (it is `mutateSeq`), `flipSeq_apply_of_not_mem`.
* `exists_cross_apex`: a chord `(u, v)` that is not an edge crosses a diagonal of a face at `u`.
* `exists_insert`: a chord can be made an edge by flips of labels whose diagonals cross it.
* `exists_insert_list`: the same for a list of pairwise noncrossing chords.
* `exists_fan`: every triangulation reaches by flips one whose diagonals all end at `0`;
  `fan_topological`: such a triangulation has a topological order with reference degrees `0`.
-/

namespace QuiverMutation.TLP.Polygon

open QuiverMutation QuiverMutation.COQ
open scoped Classical

variable {n N : ℕ}

variable (N) in
/-- Flips along a word (first letter first). -/
noncomputable def flipSeq (T : Fin n → ℕ × ℕ) (ks : List (Fin n)) : Fin n → ℕ × ℕ :=
  ks.foldl (flip N) T

@[simp] lemma flipSeq_nil (T : Fin n → ℕ × ℕ) : flipSeq N T [] = T := rfl

@[simp] lemma flipSeq_cons (T : Fin n → ℕ × ℕ) (k : Fin n) (ks : List (Fin n)) :
    flipSeq N T (k :: ks) = flipSeq N (flip N T k) ks := rfl

lemma flipSeq_append (T : Fin n → ℕ × ℕ) (ks ls : List (Fin n)) :
    flipSeq N T (ks ++ ls) = flipSeq N (flipSeq N T ks) ls := by
  unfold flipSeq; rw [List.foldl_append]

lemma isTri_flipSeq : ∀ (ks : List (Fin n)) {T : Fin n → ℕ × ℕ}, IsTri N T →
    IsTri N (flipSeq N T ks)
  | [], _, hT => hT
  | k :: ks, _, hT => isTri_flipSeq ks (isTri_flip hT k)

lemma polyB_flipSeq : ∀ (ks : List (Fin n)) {T : Fin n → ℕ × ℕ}, IsTri N T →
    polyB N (flipSeq N T ks) = mutateSeq ks (polyB N T)
  | [], _, _ => rfl
  | k :: ks, T, hT => by
    rw [flipSeq_cons, polyB_flipSeq ks (isTri_flip hT k), polyB_flip hT k, mutateSeq_cons]

lemma flipSeq_apply_of_not_mem : ∀ (ks : List (Fin n)) (T : Fin n → ℕ × ℕ) {i : Fin n},
    i ∉ ks → flipSeq N T ks i = T i
  | [], _, _, _ => rfl
  | k :: ks, T, i, h => by
    rw [flipSeq_cons, flipSeq_apply_of_not_mem ks _ (fun h' => h (List.mem_cons_of_mem _ h'))]
    exact flip_apply_ne T (fun e => h (e ▸ List.mem_cons_self))

/-! ### A face at an end of a chord -/

/-- The flip of a diagonal one of whose faces has apex `u` ends at `u`. -/
theorem flipD_of_apex {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) {u : ℕ}
    (hu : InnerApex N T (T k).1 (T k).2 u ∨ OuterApex N T (T k).1 (T k).2 u) :
    (flipD N T k).1 = u ∨ (flipD N T k).2 = u := by
  obtain ⟨a, b, c, d, hq, hk | hk⟩ := exists_quad hT k
  · rw [flipD_ac hT hq hk]
    rw [hk] at hu
    rcases hu with hu | hu
    · left; exact (innerApex_unique hT hu hq.innerApex_ac).symm
    · right; exact (outerApex_unique hT (by have := hq.1; have := hq.2.1; omega) hu
        hq.outerApex_ac).symm
  · rw [flipD_bd hT hq hk]
    rw [hk] at hu
    rcases hu with hu | hu
    · right; exact (innerApex_unique hT hu hq.innerApex_bd).symm
    · left; exact (outerApex_unique hT (by have := hq.2.1; have := hq.2.2.1; omega) hu
        hq.outerApex_bd).symm

/-- **The face at `u` crossed by a chord `(u, v)`** that is not an edge. -/
theorem exists_cross_apex {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {u v : ℕ} (huv : u < v)
    (hv : v < N) (hne : ¬ Edge N T (u, v)) :
    ∃ k, Cross (u, v) (T k) ∧ (InnerApex N T (T k).1 (T k).2 u ∨ OuterApex N T (T k).1 (T k).2 u) := by
  have hu1 : u + 1 < v := by
    by_contra h; exact hne (Or.inl ⟨by simp; omega, by simp; omega, Or.inl (by simp; omega)⟩)
  set S := (Finset.Ioo u v).filter (fun w => Edge N T (u, w)) with hS
  have hSne : S.Nonempty := ⟨u + 1, by
    simp only [hS, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, hu1⟩, Or.inl ⟨by simp, by simp; omega, Or.inl rfl⟩⟩⟩
  have hs := S.max'_mem hSne
  have hsmax : ∀ w ∈ S, w ≤ S.max' hSne := fun w hw => S.le_max' w hw
  set s := S.max' hSne
  simp only [hS, Finset.mem_filter, Finset.mem_Ioo] at hs hsmax
  set R := (Finset.Ioo v N).filter (fun w => Edge N T (u, w)) with hR
  by_cases hRne : R.Nonempty
  · -- the face `u s t` with `v < t`
    have ht := R.min'_mem hRne
    have htmin : ∀ w ∈ R, R.min' hRne ≤ w := fun w hw => R.min'_le w hw
    set t := R.min' hRne
    simp only [hR, Finset.mem_filter, Finset.mem_Ioo] at ht htmin
    have hst : Edge N T (s, t) := by
      by_contra hst
      obtain ⟨i, hi⟩ := exists_cross_of_not_edge hT (z := (s, t)) (by simp; omega) (by simp; omega) hst
      have h1 := edge_noncross hT hs.2 (edge_of_diag i)
      have h2 := edge_noncross hT ht.2 (edge_of_diag i)
      have hl := hT.lt i
      have h3 : (T i).1 = u → (T i).2 < v → (T i).2 ≤ s := by
        intro e e2; apply hsmax; refine ⟨⟨by omega, e2⟩, Or.inr ⟨i, ?_⟩⟩; ext <;> simp [e]
      have h4 : (T i).1 = u → v < (T i).2 → t ≤ (T i).2 := by
        intro e e2; apply htmin; refine ⟨⟨e2, hl.2⟩, Or.inr ⟨i, ?_⟩⟩; ext <;> simp [e]
      have h5 : ¬ ((T i).1 = u ∧ (T i).2 = v) := by
        rintro ⟨e1, e2⟩; apply hne; refine Or.inr ⟨i, ?_⟩; ext <;> simp [e1, e2]
      have := hs.1.1; have := hs.1.2; have := ht.1.1; have := ht.1.2
      unfold Cross at hi h1 h2; simp only at hi h1 h2
      omega
    rcases hst with hside | ⟨k, hk⟩
    · unfold IsSide at hside; simp only at hside; omega
    · refine ⟨k, ?_, Or.inr (Or.inr ?_)⟩
      · rw [hk]; unfold Cross; simp only; omega
      · rw [hk]; exact ⟨hs.1.1, hs.2, ht.2⟩
  · have hRe : ∀ w, v < w → w < N → ¬ Edge N T (u, w) := by
      intro w hw hw' he; exact hRne ⟨w, by simp [hR, hw, hw', he]⟩
    have hu0 : 0 < u := by
      by_contra h
      apply hRe (N - 1) (by
        by_contra h'
        exact hne (Or.inl ⟨by simp; omega, by simp; omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩))
        (by omega)
      exact Or.inl ⟨by simp; omega, by simp; omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    set L := (Finset.range u).filter (fun w => Edge N T (w, u)) with hL
    have hLne : L.Nonempty := ⟨u - 1, by
      simp only [hL, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Or.inl ⟨by simp; omega, by simp; omega, Or.inl (by simp; omega)⟩⟩⟩
    have ht := L.min'_mem hLne
    have htmin : ∀ w ∈ L, L.min' hLne ≤ w := fun w hw => L.min'_le w hw
    set t := L.min' hLne
    simp only [hL, Finset.mem_filter, Finset.mem_range] at ht htmin
    have hts : Edge N T (t, s) := by
      by_contra hts
      obtain ⟨i, hi⟩ := exists_cross_of_not_edge hT (z := (t, s)) (by simp; omega) (by simp; omega) hts
      have h1 := edge_noncross hT ht.2 (edge_of_diag i)
      have h2 := edge_noncross hT hs.2 (edge_of_diag i)
      have hl := hT.lt i
      have h3 : (T i).1 = u → (T i).2 < v → (T i).2 ≤ s := by
        intro e e2; apply hsmax; refine ⟨⟨by omega, e2⟩, Or.inr ⟨i, ?_⟩⟩; ext <;> simp [e]
      have h4 : (T i).1 = u → v < (T i).2 → False := by
        intro e e2; apply hRe _ e2 hl.2; refine Or.inr ⟨i, ?_⟩; ext <;> simp [e]
      have h5 : ¬ ((T i).1 = u ∧ (T i).2 = v) := by
        rintro ⟨e1, e2⟩; apply hne; refine Or.inr ⟨i, ?_⟩; ext <;> simp [e1, e2]
      have h6 : (T i).2 = u → t ≤ (T i).1 := by
        intro e; apply htmin; refine ⟨by omega, Or.inr ⟨i, ?_⟩⟩; ext <;> simp [e]
      have := hs.1.1; have := hs.1.2; have := ht.1
      unfold Cross at hi h1 h2; simp only at hi h1 h2
      rcases lt_trichotomy (T i).1 u with hp | hp | hp
      · omega
      · have h3' := h3 hp
        have h5' : (T i).2 ≠ v := fun e => h5 ⟨hp, e⟩
        exact h4 hp (by omega)
      · omega
    rcases hts with hside | ⟨k, hk⟩
    · unfold IsSide at hside; simp only at hside; omega
    · refine ⟨k, ?_, Or.inl ?_⟩
      · rw [hk]; unfold Cross; simp only; omega
      · rw [hk]; exact ⟨ht.1, hs.1.1, ht.2, hs.2⟩

/-! ### Insertion -/

/-- **Insertion of a chord by flips** [P10-PROOF]: every chord `(u, v)` becomes an edge after flips
of labels whose diagonals cross it at the time; in particular labels in `K` (whose diagonals do not
cross it) are never flipped. -/
theorem exists_insert {u v : ℕ} (huv : u < v) (hv : v < N) (K : Fin n → Prop) :
    ∀ (m : ℕ) (T : Fin n → ℕ × ℕ), IsTri N T →
      (Finset.univ.filter (fun i => Cross (u, v) (T i))).card ≤ m →
      (∀ i, K i → ¬ Cross (u, v) (T i)) →
      ∃ ks : List (Fin n), (∀ i ∈ ks, ¬ K i) ∧ Edge N (flipSeq N T ks) (u, v)
  | m, T, hT, hm, hK => by
    by_cases he : Edge N T (u, v)
    · exact ⟨[], by simp, he⟩
    obtain ⟨k, hk, hapex⟩ := exists_cross_apex hT huv hv he
    have hnK : ¬ K k := fun h => hK k h hk
    have hT' := isTri_flip hT k
    have hflip := flipD_of_apex hT k hapex
    have hnew : ¬ Cross (u, v) (flip N T k k) := by
      rw [flip_apply_self]
      have hl := hT'.lt k
      rw [flip_apply_self] at hl
      unfold Cross; simp only; omega
    have hsub : (Finset.univ.filter (fun i => Cross (u, v) (flip N T k i))) ⊆
        (Finset.univ.filter (fun i => Cross (u, v) (T i))).erase k := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hik : i = k
      · subst hik; exact absurd hi hnew
      · rw [flip_apply_ne T hik] at hi
        simp [hik, hi]
    have hcard := Finset.card_le_card hsub
    have hlt : (Finset.univ.filter (fun i => Cross (u, v) (T i))).card ≠ 0 := by
      rw [Finset.card_ne_zero]; exact ⟨k, by simp [hk]⟩
    rw [Finset.card_erase_of_mem (by simp [hk])] at hcard
    match m with
    | 0 => omega
    | m + 1 =>
      obtain ⟨ks, h1, h2⟩ := exists_insert huv hv K m (flip N T k) hT' (by omega)
        (fun i hi => by
          have hik : i ≠ k := fun e => hnK (e ▸ hi)
          rw [flip_apply_ne T hik]; exact hK i hi)
      refine ⟨k :: ks, ?_, by rw [flipSeq_cons]; exact h2⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hnK
      · exact h1 i hi

/-- **Insertion of a list of pairwise noncrossing chords**, never flipping labels in `K`. -/
theorem exists_insert_list : ∀ (L : List (ℕ × ℕ)) (T : Fin n → ℕ × ℕ), IsTri N T →
    (∀ z ∈ L, z.1 < z.2 ∧ z.2 < N) → (∀ z ∈ L, ∀ w ∈ L, ¬ Cross z w) → ∀ (K : Fin n → Prop),
    (∀ i, K i → ∀ z ∈ L, ¬ Cross z (T i)) →
    ∃ ks : List (Fin n), (∀ i ∈ ks, ¬ K i) ∧ ∀ z ∈ L, Edge N (flipSeq N T ks) z
  | [], _, _, _, _, _, _ => ⟨[], by simp, by simp⟩
  | z :: L, T, hT, hL, hLL, K, hK => by
    have hz := hL z List.mem_cons_self
    obtain ⟨ks1, h1, h2⟩ := exists_insert hz.1 hz.2 K _ T hT le_rfl
      (fun i hi => hK i hi z List.mem_cons_self)
    have hT1 : IsTri N (flipSeq N T ks1) := isTri_flipSeq ks1 hT
    obtain ⟨ks2, h3, h4⟩ := exists_insert_list L (flipSeq N T ks1) hT1 (fun w hw => hL w (List.mem_cons_of_mem _ hw))
      (fun w hw w' hw' => hLL w (List.mem_cons_of_mem _ hw) w' (List.mem_cons_of_mem _ hw'))
      (fun i => K i ∨ flipSeq N T ks1 i = z)
      (fun i hi w hw => by
        rcases hi with hi | hi
        · have : i ∉ ks1 := fun h => h1 i h hi
          rw [flipSeq_apply_of_not_mem ks1 T this]
          exact hK i hi w (List.mem_cons_of_mem _ hw)
        · rw [hi]; exact hLL w (List.mem_cons_of_mem _ hw) z List.mem_cons_self)
    refine ⟨ks1 ++ ks2, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact h1 i hi
      · exact fun h => h3 i hi (Or.inl h)
    · intro w hw
      rw [flipSeq_append]
      rcases List.mem_cons.1 hw with rfl | hw
      · rcases h2 with h2 | ⟨i, hi⟩
        · exact Or.inl h2
        · refine Or.inr ⟨i, ?_⟩
          rw [flipSeq_apply_of_not_mem ks2 _ (fun h => h3 i h (Or.inr hi))]
          exact hi
      · exact h4 w hw

/-! ### The fan at `0` -/

/-- **Every triangulation reaches a fan at `0` by flips.** -/
theorem exists_fan {T : Fin n → ℕ × ℕ} (hT : IsTri N T) :
    ∃ ks : List (Fin n), ∀ i, (flipSeq N T ks i).1 = 0 := by
  have hN : ∀ i, (T i).2 < N := fun i => (hT.lt i).2
  set L := (List.range N).filter (fun j => 2 ≤ j ∧ j + 2 ≤ N) |>.map (fun j => ((0 : ℕ), j))
  have hmem : ∀ z ∈ L, z.1 = 0 ∧ 2 ≤ z.2 ∧ z.2 + 2 ≤ N := by
    intro z hz
    simp only [L, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hz
    obtain ⟨j, ⟨-, h1, h2⟩, rfl⟩ := hz
    exact ⟨rfl, h1, h2⟩
  obtain ⟨ks, -, hks⟩ := exists_insert_list L T hT
    (fun z hz => by have := hmem z hz; omega)
    (fun z hz w hw => by
      have := hmem z hz; have := hmem w hw
      unfold Cross; omega)
    (fun _ => False) (fun _ h => h.elim)
  refine ⟨ks, fun i => ?_⟩
  have hT' := isTri_flipSeq ks hT
  have hl := hT'.lt i
  by_contra h0
  have hz : ((0 : ℕ), (flipSeq N T ks i).1 + 1) ∈ L := by
    simp only [L, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨_, ⟨by omega, by omega, by omega⟩, rfl⟩
  have := edge_noncross hT' (hks _ hz) (edge_of_diag i)
  unfold Cross at this; simp only at this
  omega

/-- **A fan has a topological order with reference degrees `0`**: its arrows go from smaller to
larger second coordinates, and it is totally proper ([Ne, Rem 1.2]). -/
theorem fan_topological {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (h0 : ∀ i, (T i).1 = 0) :
    ∃ o : Equiv.Perm (Fin n), TotallyProper (polyB N T) o ∧
      ∀ i j, 0 < polyB N T i j → cutDeg o i j = 0 ∧ gref T i j = 0 := by
  have hinj : Function.Injective (fun i => (T i).2) := by
    intro i j e
    apply hT.inj
    ext
    · rw [h0 i, h0 j]
    · exact e
  have harr : ∀ i j, 0 < polyB N T i j → (T i).2 < (T j).2 := by
    intro i j h
    rw [polyB_pos_iff hT] at h
    have hi := h0 i; have hj := h0 j; have hli := hT.lt i; have hlj := hT.lt j
    unfold ArrE at h
    rcases h with ⟨-, h, -⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩
    · exact h
    · omega
    · omega
  refine ⟨ofKey _ hinj, neville_rem_1_2 (polyB_isSkew hT) (fun v w h => ?_), fun i j h => ?_⟩
  · rw [opos_ofKey_lt_iff]; exact harr v w h
  · refine ⟨?_, ?_⟩
    · unfold cutDeg
      rw [if_neg]
      rw [not_lt, le_iff_lt_or_eq]
      left; rw [opos_ofKey_lt_iff]; exact harr i j h
    · unfold gref; rw [h0 i, h0 j]; simp

end QuiverMutation.TLP.Polygon
