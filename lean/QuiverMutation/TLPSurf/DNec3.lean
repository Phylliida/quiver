import QuiverMutation.TLPSurf.DNec2

/-!
# Type D necessity, part 3: folding at a chosen point (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity": "For the
remaining pairs we explain how to fold at a chosen `t`. Every retained peripheral arc must avoid `t`
in the open interval it cuts off, and a retained radius must be at `t`."

* `clear_t`: flipping, repeatedly, a shortest peripheral label containing `t` (its inner apex is `t`,
  so its flip ends or starts at `t`) removes all peripheral labels containing `t`; labels not
  containing `t` are never flipped.
* `exists_fold_at`: then (unfolding a fold elsewhere, which creates the spoke at `t`, and removing
  the other spokes) the triangulation is folded at `t`, never flipping the kept labels.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

/-- `x` is a peripheral arc containing `t` strictly. -/
def Cont (n t : ℕ) (x : DArc) : Prop := ¬ IsRad n x ∧ Inside n t x

/-- A label not starting at `t`'s lifts: an edge of length `≥ 2` containing a lift of `t` strictly is
a label containing `t`. -/
lemma cont_of_edge {T : Fin m → DArc} (hT : IsDTri n T) {t u v t' : ℕ} (ht : t < n)
    (hu : n ≤ u) (hv : v < u + n) (h1 : u < t') (h2 : t' < v)
    (ht' : t' = t ∨ t' = t + n ∨ t' = t + 2 * n ∨ t' = t + 3 * n)
    (he : EdgeL n T (u, some v)) : ∃ l, Cont n t (T l) ∧ (T l).b - (T l).a = v - u := by
  rcases he with h | ⟨l, hl⟩
  · simp only [Option.some.injEq] at h; omega
  obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hl
  have cl := valid_coord hT l
  have hlr : ¬ IsRad n (T l) := fun h => by have := cl.2.2.2.1.2 h; omega
  refine ⟨l, ⟨hlr, ?_⟩, by omega⟩
  unfold Inside; unfold Sh at hs; omega

/-- **Clearing `t`**: no peripheral label contains `t` after flipping, never flipping kept labels
(which do not contain `t`). -/
theorem clear_t (hn : 2 ≤ n) {t : ℕ} (ht : t < n) (keep : Fin m → Prop) :
    ∀ (N : ℕ) (T : Fin m → DArc), IsDTri n T →
      (Finset.univ.filter (fun i => Cont n t (T i))).card ≤ N →
      (∀ i, keep i → ¬ Cont n t (T i)) →
      ∃ ks : List (Fin m), (∀ k ∈ ks, ¬ keep k) ∧ ∀ i, ¬ Cont n t (dflipSeq n T ks i) := by
  intro N
  induction N with
  | zero =>
    intro T hT hN hK
    refine ⟨[], by simp, fun i hi => ?_⟩
    have : i ∈ Finset.univ.filter (fun i => Cont n t (T i)) := by simpa using hi
    have := Finset.card_pos.2 ⟨i, this⟩
    omega
  | succ N ih =>
    intro T hT hN hK
    set S := Finset.univ.filter (fun i => Cont n t (T i)) with hS
    by_cases hSe : S.Nonempty
    swap
    · refine ⟨[], by simp, fun i hi => hSe ⟨i, by simpa [hS] using hi⟩⟩
    obtain ⟨k, hkS, hmin⟩ := S.exists_min_image (fun i => (T i).b - (T i).a) hSe
    have hkc : Cont n t (T k) := by simpa [hS] using hkS
    have hmin' : ∀ l, Cont n t (T l) → (T k).b - (T k).a ≤ (T l).b - (T l).a :=
      fun l hl => hmin l (by simp [hS, hl])
    obtain ⟨hk, hin⟩ := hkc
    have ck := valid_coord hT k
    have hkb := ck.2.2.2.2 hk
    have hkn : (T k).b < (T k).a + n := by
      have := ck.2.2.1; by_contra h; exact hk (ck.2.2.2.1.1 (by omega))
    obtain ⟨t', ht', h1', h2'⟩ : ∃ t', (t' = t + 2 * n ∨ t' = t + 3 * n) ∧
        (T k).a + 2 * n < t' ∧ t' < (T k).b + 2 * n := by
      unfold Inside at hin
      rcases hin with h | h
      · exact ⟨t + 2 * n, Or.inl rfl, by omega, by omega⟩
      · exact ⟨t + 3 * n, Or.inr rfl, by omega, by omega⟩
    have hkK : ¬ keep k := fun h => hK k h ⟨hk, hin⟩
    -- the flip of `k`
    obtain ⟨y, hfd, hy⟩ : ∃ y, FlipData n T k y ∧ ¬ Cont n t y := by
      obtain ⟨a, b, c, d, hq, ha, ha3, hc, hd, hx⟩ := quad_of_per hT hk
      have hq0 := hq
      obtain ⟨q1, q2, q3, eab, ebc, ecd, ead⟩ := hq
      rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, w, rfl, hxd⟩
      · -- inner apex `b = t'`
        have hb : b = t' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · obtain ⟨l, hl, hll⟩ := cont_of_edge hT ht (t' := t') (by omega) (by omega) (by omega) (by omega) (by omega) ebc
            have := hmin' l hl; omega
          · obtain ⟨l, hl, hll⟩ := cont_of_edge hT ht (t' := t') (by omega) (by omega) (by omega) (by omega) (by omega) eab
            have := hmin' l hl; omega
        rcases d with _ | w
        · obtain ⟨y, s, ra, hfd, hyr, hs, hya, -, -⟩ := flipData_inf_ac hT hq0 ha ha3 hc
            hk (sx := 2 * n) (by omega) hxa hxc
          exact ⟨y, hfd, fun h => h.1 hyr⟩
        · obtain ⟨y, s, hfd, hyr, hs, hya, hyd⟩ := flipData_fin_ac hT hq0 ha ha3 (hd w rfl) hk
            (sx := 2 * n) (by omega) hxa hxc
          refine ⟨y, hfd, fun h => ?_⟩
          have hyv := hfd.valid
          unfold DValid at hyv
          have := h.2; unfold Inside at this
          omega
      · have hw := hd w rfl
        have hw' := q3 w rfl
        have hc' : c = t' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · obtain ⟨l, hl, hll⟩ := cont_of_edge hT ht (t' := t') (by omega) (by omega) (by omega) (by omega) (by omega) ecd
            have := hmin' l hl; omega
          · obtain ⟨l, hl, hll⟩ := cont_of_edge hT ht (t' := t') (by omega) (by omega) (by omega) (by omega) (by omega) ebc
            have := hmin' l hl; omega
        obtain ⟨y, s, hfd, hyr, hs, hya, hyc⟩ := flipData_fin_bd hT hq0 ha ha3 hw hk
          (sx := 2 * n) (by omega) hxb hxd
        refine ⟨y, hfd, fun h => ?_⟩
        have hyv := hfd.valid
        unfold DValid at hyv
        have := h.2; unfold Inside at this
        omega
    have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
    have hupd : ∀ i, i ≠ k → dflip n T k i = T i := fun i hi => dflip_apply_ne T hi
    have hsub : Finset.univ.filter (fun i => Cont n t (dflip n T k i)) ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k, hkS, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hdf, Function.update_self]; exact hy
      · intro i hi
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_cases hik : i = k
        · subst hik; rw [hdf, Function.update_self] at hi; exact absurd hi hy
        · rwa [hupd i hik] at hi
    have := Finset.card_lt_card hsub
    obtain ⟨ks, hks1, hks2⟩ := ih (dflip n T k) (isDTri_dflip hT hn k) (by omega)
      (fun i hi => by
        have hik : i ≠ k := fun e => hkK (e ▸ hi)
        rw [hupd i hik]; exact hK i hi)
    refine ⟨k :: ks, ?_, hks2⟩
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hkK
    · exact hks1 i hi

/-- In the spoke form with no peripheral label containing `t`, the spoke at `t` is a label. -/
lemma spoke_at {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {t : ℕ} (ht : t < n)
    (hF : ¬ IsFolded n T) (hc : ∀ i, ¬ Cont n t (T i)) : ∃ r, IsRad n (T r) ∧ (T r).a = t := by
  obtain ⟨k, hk⟩ := exists_rad hT (by omega)
  have hcomp : ∀ i, ¬ DIncomp n ⟨t, t + n, (T k).t⟩ (T i) := by
    intro i hd
    unfold DIncomp at hd
    rcases hd with ⟨-, hi, -, htag⟩ | ⟨-, hi, hin⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact htag (spoke_tag hT hF hk hi)
    · exact hc i ⟨hi, hin⟩
    · exact h rfl
    · exact h rfl
  obtain ⟨r, hr⟩ := hT.maximal ⟨t, t + n, (T k).t⟩ ⟨ht, Or.inr rfl⟩ hcomp
  exact ⟨r, by rw [hr]; rfl, by rw [hr]⟩

/-- **Removing the other spokes** folds at the point of a kept radius `r`. -/
theorem fold_spokes (hn : 2 ≤ n) {t : ℕ} (keep : Fin m → Prop) : ∀ (N : ℕ) (T : Fin m → DArc),
    IsDTri n T → (Finset.univ.filter (fun i => IsRad n (T i))).card ≤ N →
    ∀ r, IsRad n (T r) → (T r).a = t → (∀ i, keep i → IsRad n (T i) → i = r) →
    ∃ ks : List (Fin m), (∀ k ∈ ks, ¬ keep k) ∧ Folded n (dflipSeq n T ks) t := by
  intro N
  induction N with
  | zero =>
    intro T hT hN r hr
    have : r ∈ Finset.univ.filter (fun i => IsRad n (T i)) := by simpa using hr
    have := Finset.card_pos.2 ⟨r, this⟩
    omega
  | succ N ih =>
    intro T hT hN r hr hrt hK
    by_cases hFt : Folded n T t
    · exact ⟨[], by simp, hFt⟩
    have hF : ¬ IsFolded n T := by
      rintro ⟨a, ha⟩
      have := folded_rad hT ha hr
      rw [hrt] at this; subst this; exact hFt ha
    obtain ⟨k, hk, hka⟩ : ∃ k, IsRad n (T k) ∧ (T k).a ≠ (T r).a := by
      rcases rad_pair hT hr with ⟨j, hj⟩ | h
      · exfalso; apply hF
        refine ⟨(T r).a, ?_⟩
        have hrb : (T r).b = (T r).a + n := hr
        rcases Bool.eq_false_or_eq_true (T r).t with h | h
        · exact ⟨⟨j, by rw [hj, h, hrb]; rfl⟩, ⟨r, darc_eq rfl hrb h⟩⟩
        · exact ⟨⟨r, darc_eq rfl hrb h⟩, ⟨j, by rw [hj, h, hrb]; rfl⟩⟩
      · exact h
    have hkr' : k ≠ r := fun e => hka (by rw [e])
    have hkr : r ≠ k := fun e => hkr' e.symm
    have hkK : ¬ keep k := fun h => hkr' (hK k h hk)
    have hupd : ∀ i, i ≠ k → dflip n T k i = T i := fun i hi => dflip_apply_ne T hi
    have hT' := isDTri_dflip hT hn k
    by_cases hy : IsRad n (dflip n T k k)
    · obtain ⟨a, ha⟩ := folded_of_spoke_flip hT hn hk hF hy
      have := folded_rad hT' ha (show IsRad n (dflip n T k r) by rw [hupd r hkr]; exact hr)
      rw [hupd r hkr, hrt] at this
      subst this
      exact ⟨[k], by simpa using hkK, ha⟩
    · have hsub : Finset.univ.filter (fun i => IsRad n (dflip n T k i)) ⊂
          Finset.univ.filter (fun i => IsRad n (T i)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨k, by simp [hk], by simp [hy]⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hik : i = k
          · subst hik; exact absurd hi hy
          · rwa [hupd i hik] at hi
      have := Finset.card_lt_card hsub
      obtain ⟨ks, hks1, hks2⟩ := ih (dflip n T k) hT' (by omega) r (by rw [hupd r hkr]; exact hr)
        (by rw [hupd r hkr]; exact hrt) (fun i hi hir => by
          by_cases hik : i = k
          · exact absurd (hik ▸ hi) hkK
          · rw [hupd i hik] at hir; exact hK i hi hir)
      refine ⟨k :: ks, ?_, hks2⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hkK
      · exact hks1 i hi

/-- **Folding at a chosen point `t`** [P10-PROOF, type D, Necessity], never flipping kept labels (kept
peripheral labels do not contain `t`, kept radii are at `t`). -/
theorem exists_fold_at (hn : 2 ≤ n) {t : ℕ} (ht : t < n) {T : Fin m → DArc} (hT : IsDTri n T)
    (keep : Fin m → Prop) (hK : ∀ i, keep i → ¬ Cont n t (T i) ∧ (IsRad n (T i) → (T i).a = t)) :
    ∃ ks : List (Fin m), (∀ k ∈ ks, ¬ keep k) ∧ Folded n (dflipSeq n T ks) t := by
  obtain ⟨ks1, hks1, hc1⟩ := clear_t hn ht keep _ T hT le_rfl (fun i hi => (hK i hi).1)
  set T1 := dflipSeq n T ks1 with hT1d
  have hT1 : IsDTri n T1 := isDTri_dflipSeq hn ks1 T hT
  have hkeep1 : ∀ i, keep i → T1 i = T i := fun i hi =>
    dflipSeq_apply_of_not_mem ks1 T (fun h => hks1 i h hi)
  -- stage C from a spoke form with a radius `r` at `t`
  have stageC : ∀ (T2 : Fin m → DArc), IsDTri n T2 → ∀ r, IsRad n (T2 r) → (T2 r).a = t →
      (∀ i, keep i → IsRad n (T2 i) → i = r) → ∀ ks0 : List (Fin m), (∀ k ∈ ks0, ¬ keep k) →
      T2 = dflipSeq n T ks0 → ∃ ks : List (Fin m), (∀ k ∈ ks, ¬ keep k) ∧
        Folded n (dflipSeq n T ks) t := by
    intro T2 hT2 r hr hrt hK2 ks0 hks0 e2
    obtain ⟨ks2, h2, h3⟩ := fold_spokes hn keep _ T2 hT2 le_rfl r hr hrt hK2
    refine ⟨ks0 ++ ks2, fun k hk => ?_, by rw [dflipSeq_append, ← e2]; exact h3⟩
    rcases List.mem_append.1 hk with h | h
    · exact hks0 k h
    · exact h2 k h
  by_cases hFt : Folded n T1 t
  · exact ⟨ks1, hks1, hFt⟩
  by_cases hF : IsFolded n T1
  · -- folded at `a ≠ t`: flip a radius at `a` into the spoke at `t`
    obtain ⟨a, ha⟩ := hF
    have hat : a ≠ t := fun e => hFt (e ▸ ha)
    have ha0 := ha
    obtain ⟨⟨k, hk0⟩, -⟩ := ha0
    have hk : IsRad n (T1 k) := by rw [hk0]; rfl
    have hka : (T1 k).a = a := by rw [hk0]
    have hkK : ¬ keep k := fun h => by
      have := (hK k h).2 (by rw [← hkeep1 k h]; exact hk)
      rw [← hkeep1 k h, hka] at this; exact hat this
    obtain ⟨b, t1, hb1, hb2, eAb, ebA, ht1, ht11, ht12, hfd⟩ := flipData_S1 hT1 hk ⟨a, ha⟩ hn
    have hbt : b - t1 = t := by
      have ha' : a < n := by have := (hT1.valid k).1; rw [hka] at this; exact this
      obtain ⟨t', ht', h1', h2'⟩ : ∃ t', (t' = t + n ∨ t' = t + 2 * n) ∧ a + n < t' ∧ t' < a + 2 * n := by
        rcases lt_or_gt_of_ne hat with h | h
        · exact ⟨t + n, Or.inl rfl, by omega, by omega⟩
        · exact ⟨t + 2 * n, Or.inr rfl, by omega, by omega⟩
      rw [hka] at hb1 hb2 eAb ebA
      by_contra hne
      have hbt' : b ≠ t' := by omega
      rcases lt_or_gt_of_ne hbt' with h | h
      · obtain ⟨l, hl, -⟩ := cont_of_edge hT1 ht (by omega) (by omega) h h2' (by omega) ebA
        exact hc1 l hl
      · obtain ⟨l, hl, -⟩ := cont_of_edge hT1 ht (by omega) (by omega) h1' h (by omega) eAb
        exact hc1 l hl
    rw [hbt] at hfd
    have hdf : dflip n T1 k = Function.update T1 k ⟨t, t + n, !(T1 k).t⟩ := by
      unfold dflip; rw [dflipArc_eq hT1 hfd]
    have hT2 := isDTri_dflip hT1 hn k
    have hupd : ∀ i, i ≠ k → dflip n T1 k i = T1 i := fun i hi => dflip_apply_ne T1 hi
    refine stageC (dflip n T1 k) hT2 k (by rw [hdf, Function.update_self]; rfl)
      (by rw [hdf, Function.update_self]) (fun i hi hir => ?_) (ks1 ++ [k]) (fun j hj => ?_)
      (by rw [dflipSeq_append]; rfl)
    · by_contra hik
      rw [hupd i hik] at hir
      have := folded_rad hT1 ⟨⟨k, hk0⟩, ha.2⟩ hir
      have h2 := (hK i hi).2 (by rw [← hkeep1 i hi]; exact hir)
      rw [← hkeep1 i hi, this] at h2
      exact hat h2
    · rcases List.mem_append.1 hj with h | h
      · exact hks1 j h
      · simp only [List.mem_singleton] at h; subst h; exact hkK
  · obtain ⟨r, hr, hrt⟩ := spoke_at hT1 hn ht hF hc1
    refine stageC T1 hT1 r hr hrt (fun i hi hir => ?_) ks1 hks1 rfl
    by_contra hne
    have h1 := (hK i hi).2 (by rw [← hkeep1 i hi]; exact hir)
    rw [← hkeep1 i hi] at h1
    have hb1 : (T1 i).b = (T1 i).a + n := hir
    have hb2 : (T1 r).b = (T1 r).a + n := hr
    have htag : (T1 i).t ≠ (T1 r).t := fun e => hne (hT1.inj (darc_eq (by rw [h1, hrt])
      (by rw [hb1, hb2, h1, hrt]) e))
    apply hF
    refine ⟨t, ?_⟩
    rcases Bool.eq_false_or_eq_true (T1 r).t with h | h
    · have hi' : (T1 i).t = false := by simpa [h] using htag
      exact ⟨⟨i, darc_eq h1 (by rw [hb1, h1]) hi'⟩, ⟨r, darc_eq hrt (by rw [hb2, hrt]) h⟩⟩
    · have hi' : (T1 i).t = true := by simpa [h] using htag
      exact ⟨⟨r, darc_eq hrt (by rw [hb2, hrt]) h⟩, ⟨i, darc_eq h1 (by rw [hb1, h1]) hi'⟩⟩

end QuiverMutation.TLP.Punctured
