import QuiverMutation.TLPSurf.DNec3

/-!
# Type D necessity, part 4: fans in the folded interval keeping one arc (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity": "In the
folded interval `[t, t+n]` ... All required interval flips exist by the insertion argument of type A."

In the form folded at `t` every peripheral arc has a lift in the window `[t + n, t + 2n]`
(`wL`, `wR`). For a kept peripheral label `g`:

* `left_fan`: flipping, repeatedly, a longest label that does not start at `t`, is not `g`, not a
  radius and not inside `g` (`GoodL`) makes every label good; good labels are never flipped.
* `right_fan`: the same with "ends at `t`" (`GoodR`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

/-- Window coordinates (window `[t + n, t + 2n]`). -/
def wL (n t : ℕ) (x : DArc) : ℕ := if t ≤ x.a then x.a + n else x.a + 2 * n

def wR (n t : ℕ) (x : DArc) : ℕ := if t ≤ x.a then x.b + n else x.b + 2 * n

/-- `x` lies inside `g` in the window. -/
def InsideW (n t : ℕ) (x g : DArc) : Prop :=
  wL n t g ≤ wL n t x ∧ wR n t x ≤ wR n t g ∧ ¬ (x.a = g.a ∧ x.b = g.b)

/-- A peripheral label of a triangulation folded at `t` does not contain `t`. -/
lemma noin_of_folded {T : Fin m → DArc} (hT : IsDTri n T) {t : ℕ} (hF : Folded n T t) {i : Fin m}
    (hi : ¬ IsRad n (T i)) : ¬ Inside n t (T i) := by
  obtain ⟨⟨r, hr⟩, -⟩ := hF
  intro hin
  have hc := hT.comp i r
  apply hc
  exact Or.inr (Or.inr (Or.inl ⟨hi, by rw [hr]; rfl, by rw [hr]; exact hin⟩))

/-- Peripheral numbered arc facts. -/
lemma per_facts {T : Fin m → DArc} (hT : IsDTri n T) {i : Fin m} (hi : ¬ IsRad n (T i)) :
    (T i).a < n ∧ (T i).a + 2 ≤ (T i).b ∧ (T i).b < (T i).a + n := by
  have ci := valid_coord hT i
  refine ⟨ci.1, ci.2.2.2.2 hi, ?_⟩
  have := ci.2.2.1; by_contra h; exact hi (ci.2.2.2.1.1 (by omega))

/-- Nested lifts give `InsideW`. -/
lemma insideW_of_lift {t : ℕ} (ht : t < n) {x y : DArc} (hx : x.a < n ∧ x.a + 2 ≤ x.b ∧ x.b < x.a + n)
    (hy : y.a < n ∧ y.a + 2 ≤ y.b ∧ y.b < y.a + n) (hxt : ¬ Inside n t x) (hyt : ¬ Inside n t y)
    {s s' : ℕ} (hs : Sh n s) (hs' : Sh n s') (h1 : y.a + s' ≤ x.a + s) (h2 : x.b + s ≤ y.b + s')
    (h3 : ¬ (y.a + s' = x.a + s ∧ x.b + s = y.b + s')) : InsideW n t x y := by
  unfold InsideW wL wR; unfold Inside at hxt hyt; unfold Sh at hs hs'
  split_ifs <;> omega

lemma insideW_trans {t : ℕ} {x y z : DArc} (hx : x.a < n ∧ x.a + 2 ≤ x.b ∧ x.b < x.a + n)
    (hy : y.a < n ∧ y.a + 2 ≤ y.b ∧ y.b < y.a + n) (h1 : InsideW n t x y) (h2 : InsideW n t y z) :
    InsideW n t x z := by
  unfold InsideW wL wR at *
  split_ifs at * <;> omega

variable (n) in
/-- Good labels for the left fan at `t` keeping `g`. -/
def GoodL (t : ℕ) (T : Fin m → DArc) (g i : Fin m) : Prop :=
  (T i).a = t ∨ i = g ∨ IsRad n (T i) ∨ InsideW n t (T i) (T g)

variable (n) in
/-- Good labels for the right fan at `t` keeping `g`. -/
def GoodR (t : ℕ) (T : Fin m → DArc) (g i : Fin m) : Prop :=
  wR n t (T i) = t + 2 * n ∨ i = g ∨ IsRad n (T i) ∨ InsideW n t (T i) (T g)

set_option maxHeartbeats 2000000 in
/-- **Left fan at `t` keeping `g`**. -/
theorem left_fan (hn : 2 ≤ n) {t : ℕ} (g : Fin m) : ∀ (N : ℕ) (T : Fin m → DArc), IsDTri n T →
    Folded n T t → ¬ IsRad n (T g) → (Finset.univ.filter (fun i => ¬ GoodL n t T g i)).card ≤ N →
    ∀ keep : Fin m → Prop, (∀ i, keep i → GoodL n t T g i) →
    ∃ ks : List (Fin m), (∀ k ∈ ks, ¬ keep k) ∧ Folded n (dflipSeq n T ks) t ∧
      dflipSeq n T ks g = T g ∧ ∀ i, GoodL n t (dflipSeq n T ks) g i := by
  intro N
  induction N with
  | zero =>
    intro T hT hF hg hN keep hK
    refine ⟨[], by simp, hF, rfl, fun i => ?_⟩
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i => ¬ GoodL n t T g i) := by simpa using hi
    have := Finset.card_pos.2 ⟨i, this⟩
    omega
  | succ N ih =>
    intro T hT hF hg hN keep hK
    set S := Finset.univ.filter (fun i => ¬ GoodL n t T g i) with hS
    by_cases hSe : S.Nonempty
    swap
    · refine ⟨[], by simp, hF, rfl, fun i => ?_⟩
      by_contra hi; exact hSe ⟨i, by simpa [hS] using hi⟩
    obtain ⟨k, hkS, hmax⟩ := S.exists_max_image (fun i => (T i).b - (T i).a) hSe
    have hkb : ¬ GoodL n t T g k := by simpa [hS] using hkS
    have hmax' : ∀ l, ¬ GoodL n t T g l → (T l).b - (T l).a ≤ (T k).b - (T k).a :=
      fun l hl => hmax l (by simp [hS, hl])
    unfold GoodL at hkb
    push Not at hkb
    obtain ⟨hkt, hkg, hk, hkin⟩ := hkb
    have ht : t < n := by
      obtain ⟨⟨r, hr⟩, -⟩ := hF; have := (hT.valid r).1; rw [hr] at this; exact this
    have pk := per_facts hT hk
    have pg := per_facts hT hg
    have nk := noin_of_folded hT hF hk
    have ng := noin_of_folded hT hF hg
    have hFT : IsFolded n T := ⟨t, hF⟩
    obtain ⟨a, b, c, d, hq, ha, ha3, hc, hd, hx⟩ := quad_of_per hT hk
    have hq0 := hq
    obtain ⟨q1, q2, q3, eab, ebc, ecd, ead⟩ := hq
    rcases d with _ | w
    · exact absurd hFT (spoke_not_folded ecd)
    have hw := hd w rfl
    have hw' := q3 w rfl
    -- the label on `(a, w)`
    rcases ead with h | ⟨l, hl⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hl
    have cl := valid_coord hT l
    have hlr : IsRad n (T l) → (T l).a = t := fun h => folded_rad hT hF h
    rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, w', hw'', hxd⟩
    · -- config ac is impossible
      exfalso
      have hla : (T l).a = (T k).a := by unfold Sh at hs; omega
      have hlr' : ¬ IsRad n (T l) := fun h => hkt (by rw [← hla]; exact hlr h)
      have pl := per_facts hT hlr'
      have nl := noin_of_folded hT hF hlr'
      have hkl : InsideW n t (T k) (T l) :=
        insideW_of_lift (by omega) pk pl nk nl (s := 2 * n) (s' := s) (by unfold Sh; omega) hs
          (by omega) (by omega) (by omega)
      by_cases hlg : l = g
      · subst hlg; exact hkin hkl
      by_cases hlin : InsideW n t (T l) (T g)
      · exact hkin (insideW_trans pk pl hkl hlin)
      have := hmax' l (by
        unfold GoodL; push Not
        exact ⟨by rw [hla]; exact hkt, hlg, hlr', hlin⟩)
      omega
    · simp only [Option.some.injEq] at hw''
      subst hw''
      have hlt : (T l).a = t := by
        by_contra hlt
        have hlr' : ¬ IsRad n (T l) := fun h => hlt (hlr h)
        have pl := per_facts hT hlr'
        have nl := noin_of_folded hT hF hlr'
        have hkl : InsideW n t (T k) (T l) :=
          insideW_of_lift (by omega) pk pl nk nl (s := 2 * n) (s' := s) (by unfold Sh; omega) hs
            (by omega) (by omega) (by omega)
        by_cases hlg : l = g
        · subst hlg; exact hkin hkl
        by_cases hlin : InsideW n t (T l) (T g)
        · exact hkin (insideW_trans pk pl hkl hlin)
        have := hmax' l (by
          unfold GoodL; push Not
          exact ⟨hlt, hlg, hlr', hlin⟩)
        omega
      obtain ⟨y, s', hfd, hyr, hs', hya, hyc⟩ := flipData_fin_bd hT hq0 ha ha3 hw hk
        (sx := 2 * n) (by omega) hxb hxd
      have hyv := hfd.valid
      have hy_a : y.a = t := by unfold DValid at hyv; unfold Sh at hs; omega
      have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
      have hupd : ∀ i, i ≠ k → dflip n T k i = T i := fun i hi => dflip_apply_ne T hi
      have hF' : Folded n (dflip n T k) t := by
        obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hF
        have hi0k : i0 ≠ k := by rintro rfl; exact hk (by rw [hi0]; rfl)
        have hj0k : j0 ≠ k := by rintro rfl; exact hk (by rw [hj0]; rfl)
        exact ⟨⟨i0, by rw [hupd i0 hi0k, hi0]⟩, ⟨j0, by rw [hupd j0 hj0k, hj0]⟩⟩
      have hgk : g ≠ k := fun e => hkg e.symm
      have hgood : ∀ i, i ≠ k → (GoodL n t (dflip n T k) g i ↔ GoodL n t T g i) := by
        intro i hi
        unfold GoodL; rw [hupd i hi, hupd g hgk]
      have hsub : Finset.univ.filter (fun i => ¬ GoodL n t (dflip n T k) g i) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨k, hkS, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          left; rw [hdf, Function.update_self, hy_a]
        · intro i hi
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hik : i = k
          · subst hik
            exfalso; apply hi; left; rw [hdf, Function.update_self, hy_a]
          · rwa [hgood i hik] at hi
      have := Finset.card_lt_card hsub
      have hkK : ¬ keep k := fun h => by
        have := hK k h; unfold GoodL at this
        rcases this with h | h | h | h
        · exact hkt h
        · exact hkg h
        · exact hk h
        · exact hkin h
      obtain ⟨ks, hks1, hks2, hks3, hks4⟩ := ih (dflip n T k) (isDTri_dflip hT hn k) hF'
        (by rw [hupd g hgk]; exact hg) (by omega) keep (fun i hi => by
          have hik : i ≠ k := fun e => hkK (e ▸ hi)
          rw [hgood i hik]; exact hK i hi)
      refine ⟨k :: ks, ?_, hks2, by rw [dflipSeq_cons, hks3, hupd g hgk], hks4⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hkK
      · exact hks1 i hi

set_option maxHeartbeats 2000000 in
/-- **Right fan at `t` keeping `g`**. -/
theorem right_fan (hn : 2 ≤ n) {t : ℕ} (g : Fin m) : ∀ (N : ℕ) (T : Fin m → DArc), IsDTri n T →
    Folded n T t → ¬ IsRad n (T g) → (Finset.univ.filter (fun i => ¬ GoodR n t T g i)).card ≤ N →
    ∀ keep : Fin m → Prop, (∀ i, keep i → GoodR n t T g i) →
    ∃ ks : List (Fin m), (∀ k ∈ ks, ¬ keep k) ∧ Folded n (dflipSeq n T ks) t ∧
      dflipSeq n T ks g = T g ∧ ∀ i, GoodR n t (dflipSeq n T ks) g i := by
  intro N
  induction N with
  | zero =>
    intro T hT hF hg hN keep hK
    refine ⟨[], by simp, hF, rfl, fun i => ?_⟩
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i => ¬ GoodR n t T g i) := by simpa using hi
    have := Finset.card_pos.2 ⟨i, this⟩
    omega
  | succ N ih =>
    intro T hT hF hg hN keep hK
    set S := Finset.univ.filter (fun i => ¬ GoodR n t T g i) with hS
    by_cases hSe : S.Nonempty
    swap
    · refine ⟨[], by simp, hF, rfl, fun i => ?_⟩
      by_contra hi; exact hSe ⟨i, by simpa [hS] using hi⟩
    obtain ⟨k, hkS, hmax⟩ := S.exists_max_image (fun i => (T i).b - (T i).a) hSe
    have hkb : ¬ GoodR n t T g k := by simpa [hS] using hkS
    have hmax' : ∀ l, ¬ GoodR n t T g l → (T l).b - (T l).a ≤ (T k).b - (T k).a :=
      fun l hl => hmax l (by simp [hS, hl])
    unfold GoodR at hkb
    push Not at hkb
    obtain ⟨hkt, hkg, hk, hkin⟩ := hkb
    have ht : t < n := by
      obtain ⟨⟨r, hr⟩, -⟩ := hF; have := (hT.valid r).1; rw [hr] at this; exact this
    have pk := per_facts hT hk
    have pg := per_facts hT hg
    have nk := noin_of_folded hT hF hk
    have ng := noin_of_folded hT hF hg
    have hFT : IsFolded n T := ⟨t, hF⟩
    obtain ⟨a, b, c, d, hq, ha, ha3, hc, hd, hx⟩ := quad_of_per hT hk
    have hq0 := hq
    obtain ⟨q1, q2, q3, eab, ebc, ecd, ead⟩ := hq
    rcases d with _ | w
    · exact absurd hFT (spoke_not_folded ecd)
    have hw := hd w rfl
    have hw' := q3 w rfl
    rcases ead with h | ⟨l, hl⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hl
    have cl := valid_coord hT l
    have hlr : IsRad n (T l) → (T l).a = t := fun h => folded_rad hT hF h
    rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, w', hw'', hxd⟩
    · have hla : (T l).a = (T k).a := by unfold Sh at hs; omega
      have hs2 : s = 2 * n := by unfold Sh at hs; omega
      subst hs2
      have hlt : wR n t (T l) = t + 2 * n ∨ IsRad n (T l) := by
        by_contra hlt
        push Not at hlt
        obtain ⟨hlt, hlr'⟩ := hlt
        have pl := per_facts hT hlr'
        have nl := noin_of_folded hT hF hlr'
        have hkl : InsideW n t (T k) (T l) :=
          insideW_of_lift (by omega) pk pl nk nl (s := 2 * n) (s' := 2 * n) (by unfold Sh; omega)
            (by unfold Sh; omega) (by omega) (by omega) (by omega)
        by_cases hlg : l = g
        · subst hlg; exact hkin hkl
        by_cases hlin : InsideW n t (T l) (T g)
        · exact hkin (insideW_trans pk pl hkl hlin)
        have := hmax' l (by
          unfold GoodR; push Not
          exact ⟨hlt, hlg, hlr', hlin⟩)
        omega
      have hwt : w = t + 2 * n ∨ w = t + 3 * n := by
        rcases hlt with h | h
        · unfold wR at h; unfold Inside at nk; split_ifs at h <;> omega
        · have := hlr h; have hb : (T l).b = (T l).a + n := h; omega
      obtain ⟨y, s', hfd, hyr, hs', hya, hyd⟩ := flipData_fin_ac hT hq0 ha ha3 hw hk
        (sx := 2 * n) (by omega) hxa hxc
      have hyv := hfd.valid
      have hy_R : wR n t y = t + 2 * n := by
        unfold DValid at hyv; unfold wR; split_ifs <;> omega
      have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
      have hupd : ∀ i, i ≠ k → dflip n T k i = T i := fun i hi => dflip_apply_ne T hi
      have hF' : Folded n (dflip n T k) t := by
        obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hF
        have hi0k : i0 ≠ k := by rintro rfl; exact hk (by rw [hi0]; rfl)
        have hj0k : j0 ≠ k := by rintro rfl; exact hk (by rw [hj0]; rfl)
        exact ⟨⟨i0, by rw [hupd i0 hi0k, hi0]⟩, ⟨j0, by rw [hupd j0 hj0k, hj0]⟩⟩
      have hgk : g ≠ k := fun e => hkg e.symm
      have hgood : ∀ i, i ≠ k → (GoodR n t (dflip n T k) g i ↔ GoodR n t T g i) := by
        intro i hi
        unfold GoodR; rw [hupd i hi, hupd g hgk]
      have hsub : Finset.univ.filter (fun i => ¬ GoodR n t (dflip n T k) g i) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨k, hkS, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          left; rw [hdf, Function.update_self, hy_R]
        · intro i hi
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hik : i = k
          · subst hik
            exfalso; apply hi; left; rw [hdf, Function.update_self, hy_R]
          · rwa [hgood i hik] at hi
      have := Finset.card_lt_card hsub
      have hkK : ¬ keep k := fun h => by
        have := hK k h; unfold GoodR at this
        rcases this with h | h | h | h
        · exact hkt h
        · exact hkg h
        · exact hk h
        · exact hkin h
      obtain ⟨ks, hks1, hks2, hks3, hks4⟩ := ih (dflip n T k) (isDTri_dflip hT hn k) hF'
        (by rw [hupd g hgk]; exact hg) (by omega) keep (fun i hi => by
          have hik : i ≠ k := fun e => hkK (e ▸ hi)
          rw [hgood i hik]; exact hK i hi)
      refine ⟨k :: ks, ?_, hks2, by rw [dflipSeq_cons, hks3, hupd g hgk], hks4⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hkK
      · exact hks1 i hi
    · -- config bd is impossible
      exfalso
      simp only [Option.some.injEq] at hw''
      subst hw''
      by_cases hlr' : IsRad n (T l)
      · have := hlr hlr'
        have hb : (T l).b = (T l).a + n := hlr'
        apply hkt; unfold wR; unfold Inside at nk; unfold Sh at hs; split_ifs <;> omega
      have pl := per_facts hT hlr'
      have nl := noin_of_folded hT hF hlr'
      have hkl : InsideW n t (T k) (T l) :=
        insideW_of_lift (by omega) pk pl nk nl (s := 2 * n) (s' := s) (by unfold Sh; omega) hs
          (by omega) (by omega) (by omega)
      by_cases hlg : l = g
      · subst hlg; exact hkin hkl
      by_cases hlin : InsideW n t (T l) (T g)
      · exact hkin (insideW_trans pk pl hkl hlin)
      by_cases hlt : wR n t (T l) = t + 2 * n
      · apply hkt
        unfold wR at hlt ⊢; unfold Inside at nk nl; unfold Sh at hs; split_ifs at hlt ⊢ <;> omega
      have := hmax' l (by
        unfold GoodR; push Not
        exact ⟨hlt, hlg, hlr', hlin⟩)
      omega

end QuiverMutation.TLP.Punctured
