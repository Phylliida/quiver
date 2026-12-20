import QuiverMutation.TLPSurf.DMutS

/-!
# Every flip of a tagged triangulation is the mutation (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips": "These cases
cover every label."

**`polyD_dflip`**: `polyD n (dflip n T k) = mutate k (polyD n T)` for every label `k` (`n ≥ 2`). The
diagonal `ac` of a quadrilateral and the folded radii are treated directly (`polyD_update_ac`,
`polyD_dflip_S1`); the other cases are their inverses (`dflip_dflip`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

/-- Updating a peripheral label by a peripheral arc keeps the form. -/
lemma folded_iff_per {T : Fin m → DArc} {k : Fin m} {y : DArc} (hk : ¬ IsRad n (T k))
    (hy : ¬ IsRad n y) : IsFolded n (Function.update T k y) ↔ IsFolded n T := by
  have key : ∀ (T₁ T₂ : Fin m → DArc), (∀ i, i ≠ k → T₂ i = T₁ i) → ¬ IsRad n (T₂ k) →
      IsFolded n T₂ → IsFolded n T₁ := by
    rintro T₁ T₂ hupd hk2 ⟨a, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have hik : i ≠ k := by rintro rfl; exact hk2 (by rw [hi]; rfl)
    have hjk : j ≠ k := by rintro rfl; exact hk2 (by rw [hj]; rfl)
    exact ⟨a, ⟨i, by rw [← hupd i hik]; exact hi⟩, ⟨j, by rw [← hupd j hjk]; exact hj⟩⟩
  constructor
  · exact key T _ (fun i hi => Function.update_of_ne hi _ _) (by rw [Function.update_self]; exact hy)
  · exact key _ T (fun i hi => (Function.update_of_ne hi _ _).symm) hk

/-- If all radii of `T` carry one tag, `T` is not folded. -/
lemma not_folded_of_tag {T : Fin m → DArc} {τ : Bool} (h : ∀ i, IsRad n (T i) → (T i).t = τ) :
    ¬ IsFolded n T := by
  rintro ⟨a, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have t1 := h i (by rw [hi]; rfl)
  have t2 := h j (by rw [hj]; rfl)
  rw [hi] at t1; rw [hj] at t2
  simp only at t1 t2
  rw [← t1] at t2; exact Bool.false_ne_true t2.symm

/-- The quadrilateral survives an update of a label not sitting on its sides. -/
lemma quadD_update {T T' : Fin m → DArc} {k : Fin m} (hupd : ∀ i, i ≠ k → T' i = T i)
    (hfold : IsFolded n T' ↔ IsFolded n T) {a b c : ℕ} {d : Option ℕ} (hq : QuadD n T a b c d)
    (hside : ∀ e, (e = (a, some b) ∨ e = (b, some c) ∨ e = (c, d) ∨ e = (a, d)) → ¬ Sits n T k e) :
    QuadD n T' a b c d := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have tr : ∀ e, (e = (a, some b) ∨ e = (b, some c) ∨ e = (c, d) ∨ e = (a, d)) →
      EdgeL n T e → EdgeL n T' e := by
    intro e he h
    rcases h with h | ⟨i, hi⟩
    · exact Or.inl h
    · have hik : i ≠ k := by rintro rfl; exact hside e he hi
      exact Or.inr ⟨i, (sits_congr hupd hfold hik e).2 hi⟩
  exact ⟨h1, h2, h3, tr _ (Or.inl rfl) eab, tr _ (Or.inr (Or.inl rfl)) ebc,
    tr _ (Or.inr (Or.inr (Or.inl rfl))) ecd, tr _ (Or.inr (Or.inr (Or.inr rfl))) ead⟩

/-- The flip back: the old arc is the flip data of the flipped triangulation. -/
lemma flipData_back {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {k : Fin m} {y : DArc}
    (hfd : FlipData n T k y) : FlipData n (Function.update T k y) k (T k) := by
  have hT' := hfd.isDTri hT
  obtain ⟨y', h'⟩ := exists_flipData hT' hn k
  have hne : T k ≠ Function.update T k y k := by
    rw [Function.update_self]
    intro e; exact dIncomp_irrefl (hT.valid k) (by have := hfd.incomp; rw [← e] at this; exact this)
  have := h'.eq hT' hne (by rw [Function.update_idem, Function.update_eq_self]; exact hT)
  rw [this]; exact h'

lemma update_back (T : Fin m → DArc) (k : Fin m) (y : DArc) :
    Function.update (Function.update T k y) k (T k) = T := by
  rw [Function.update_idem, Function.update_eq_self]

/-- **Every flip is the mutation at the flipped label** [P10-PROOF, type D, "Flips"]. -/
theorem polyD_dflip {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) (k : Fin m) :
    polyD n (dflip n T k) = mutate k (polyD n T) := by
  have ck := valid_coord hT k
  -- the inverse principle
  have inv : ∀ y, FlipData n T k y →
      polyD n T = mutate k (polyD n (Function.update T k y)) →
      polyD n (dflip n T k) = mutate k (polyD n T) := by
    intro y hfd h
    unfold dflip; rw [dflipArc_eq hT hfd, h, mutate_mutate]
  have dir : ∀ y, FlipData n T k y →
      polyD n (Function.update T k y) = mutate k (polyD n T) →
      polyD n (dflip n T k) = mutate k (polyD n T) := by
    intro y hfd h
    unfold dflip; rw [dflipArc_eq hT hfd, h]
  by_cases hk : IsRad n (T k)
  · by_cases hF : IsFolded n T
    · exact polyD_dflip_S1 hT hn hk hF
    have hks : SpokeLab n T (T k) := ⟨hk, hF⟩
    obtain ⟨a', c', h1, h2, h3, h4, h5, hsa, hsc, e1, e2, hno1, hno2⟩ := exists_sector hT hks
    by_cases hc : c' < a' + n
    · -- a spoke between two spokes: inverse of the sector-base flip
      have hq : QuadD n T a' ((T k).a + 2 * n) c' none :=
        ⟨by omega, by omega, fun w hw => by simp at hw, e1, e2, hsc, hsa⟩
      obtain ⟨y, t, hfd, hyr, ht, hya, hyc⟩ := flipData_inf_bd hT hq (by omega) (by omega) hc hks
        (sx := 2 * n) (by omega) rfl
      refine inv y hfd ?_
      have hT' := hfd.isDTri hT
      have hupd : ∀ i, i ≠ k → Function.update T k y i = T i := fun i hi => Function.update_of_ne hi _ _
      have hF' : ¬ IsFolded n (Function.update T k y) := not_folded_of_tag (τ := (T k).t) (fun i hi => by
        by_cases hik : i = k
        · subst hik; rw [Function.update_self] at hi; exact absurd hi hyr
        · rw [hupd i hik] at hi ⊢; exact spoke_tag hT hF hi hk)
      have hfold : IsFolded n (Function.update T k y) ↔ IsFolded n T :=
        ⟨fun h => absurd h hF', fun h => absurd h hF⟩
      have hside : ∀ e, (e = (a', some ((T k).a + 2 * n)) ∨ e = ((T k).a + 2 * n, some c') ∨
          e = (c', none) ∨ e = (a', none)) → ¬ Sits n T k e := by
        rintro e he hs
        rcases he with rfl | rfl | rfl | rfl
        · exact (sits_fin hs).1 hks
        · exact (sits_fin hs).1 hks
        · obtain ⟨-, s0, hs0, e0⟩ := sits_spoke hs; unfold Sh at hs0; omega
        · obtain ⟨-, s0, hs0, e0⟩ := sits_spoke hs; unfold Sh at hs0; omega
      have hq' := quadD_update hupd hfold hq hside
      have hb := flipData_back hT hn hfd
      have := polyD_update_ac hT' hq' (by omega) (by omega) hc (fun w hw => by simp at hw)
        (k := k) (by rw [Function.update_self]; exact hyr) (sx := t) ht
        (by rw [Function.update_self]; exact hya) (by rw [Function.update_self]; exact hyc) hb
        (by rw [update_back]; exact sits_of_spoke hks (by unfold Sh; omega))
        (by rw [update_back, hfold])
      rwa [update_back] at this
    · -- two spoke classes: inverse of the folded flip
      have hc' : c' = a' + n := by omega
      subst hc'
      obtain ⟨r, hr, hfd⟩ := flipData_S2 hT hks (sx := 2 * n) (by omega) rfl (by omega) (by omega)
        (by omega) hsa e1 e2 hno1 hno2
      refine inv _ hfd ?_
      have hT' := hfd.isDTri hT
      obtain ⟨hr1, sr, hsr, har⟩ := sits_spoke hr
      have hrk : r ≠ k := by
        rintro rfl; unfold Sh at hsr; omega
      have hrt : (T r).t = (T k).t := spoke_tag hT hF hr1.1 hk
      have hF' : IsFolded n (Function.update T k ⟨(T r).a, (T r).a + n, !(T k).t⟩) := by
        refine ⟨(T r).a, ?_⟩
        have er : Function.update T k ⟨(T r).a, (T r).a + n, !(T k).t⟩ r =
            ⟨(T r).a, (T r).a + n, (T k).t⟩ := by
          rw [Function.update_of_ne hrk]
          have hb : (T r).b = (T r).a + n := hr1.1
          rw [← hrt, ← hb]
        have ek : Function.update T k ⟨(T r).a, (T r).a + n, !(T k).t⟩ k =
            ⟨(T r).a, (T r).a + n, !(T k).t⟩ := Function.update_self _ _ _
        rcases Bool.eq_false_or_eq_true (T k).t with h | h
        · exact ⟨⟨k, by rw [ek, h]; rfl⟩, ⟨r, by rw [er, h]⟩⟩
        · exact ⟨⟨r, by rw [er, h]⟩, ⟨k, by rw [ek, h]; rfl⟩⟩
      have hkr : IsRad n (Function.update T k ⟨(T r).a, (T r).a + n, !(T k).t⟩ k) := by
        rw [Function.update_self]; rfl
      have := polyD_dflip_S1 hT' hn hkr hF'
      unfold dflip at this
      rw [dflipArc_eq hT' (flipData_back hT hn hfd), update_back] at this
      exact this
  · obtain ⟨a, b, c, d, hq, ha, hd4, hx⟩ := exists_quad_per hT hk
    have hks : ¬ SpokeLab n T (T k) := fun h => hk h.1
    have hkb := ck.2.2.2.2 hk
    have hkn : (T k).b < (T k).a + n := by
      have := ck.2.2.1; by_contra h; exact hk ((ck.2.2.2.1).1 (by omega))
    rcases d with _ | w
    · rcases hx with ⟨hxa, hxc⟩ | ⟨-, h⟩
      · obtain ⟨y, t, ra, hfd, hyr, ht, hya, hra, hyt⟩ := flipData_inf_ac hT hq ha (by omega) (by omega)
          hk (sx := 2 * n) (by omega) hxa hxc
        refine dir y hfd ?_
        obtain ⟨hra1, -⟩ := sits_spoke hra
        have hFT : ¬ IsFolded n T := hra1.2
        have hF' : ¬ IsFolded n (Function.update T k y) := not_folded_of_tag (τ := (T ra).t)
          (fun i hi => by
            by_cases hik : i = k
            · subst hik; rw [Function.update_self]; exact hyt
            · rw [Function.update_of_ne hik] at hi ⊢; exact spoke_tag hT hFT hi hra1.1)
        have hys : SpokeLab n (Function.update T k y) (Function.update T k y k) :=
          ⟨by rw [Function.update_self]; exact hyr, hF'⟩
        refine polyD_update_ac hT hq ha (by omega) (by omega) (fun w hw => by simp at hw) hk
          (sx := 2 * n) (by omega) hxa hxc hfd ?_ ⟨fun h => absurd h hF', fun h => absurd h hFT⟩
        have := sits_of_spoke hys (s := t) (by unfold Sh; omega)
        rwa [Function.update_self, hya] at this
      · simp at h
    · have hw := (hq.2.2.2.2.2.2.fin_lt hT)
      have hlt := hq.2.2.1 w rfl
      have h1 := hq.1
      have h2 := hq.2.1
      rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, hxd⟩
      · obtain ⟨y, t, hfd, hyr, ht, hya, hyd⟩ := flipData_fin_ac hT hq ha (by omega) (by omega) hk
          (sx := 2 * n) (by omega) hxa hxc
        refine dir y hfd ?_
        have hys : ¬ SpokeLab n (Function.update T k y) (Function.update T k y k) := by
          rw [Function.update_self]; exact fun h => hyr h.1
        refine polyD_update_ac hT hq ha (by omega) (by omega) (fun w' hw' => by
          simp only [Option.some.injEq] at hw'; omega) hk (sx := 2 * n) (by omega) hxa hxc hfd ?_
          (folded_iff_per hk hyr)
        have := sits_of_fin hys (s := t) (by unfold Sh; omega)
        rwa [Function.update_self, hya, hyd] at this
      · simp only [Option.some.injEq] at hxd
        obtain ⟨y, t, hfd, hyr, ht, hya, hyc⟩ := flipData_fin_bd hT hq ha (by omega) (by omega) hk
          (sx := 2 * n) (by omega) hxb hxd
        refine inv y hfd ?_
        have hT' := hfd.isDTri hT
        have hupd : ∀ i, i ≠ k → Function.update T k y i = T i :=
          fun i hi => Function.update_of_ne hi _ _
        have hfold := folded_iff_per (T := T) hk hyr
        have hX : Sits n T k (b, some w) := by
          have := sits_of_fin hks (s := 2 * n) (by unfold Sh; omega); rwa [hxb, hxd] at this
        have hside : ∀ e, (e = (a, some b) ∨ e = (b, some c) ∨ e = (c, some w) ∨ e = (a, some w)) →
            ¬ Sits n T k e := by
          rintro e he hs
          rcases he with rfl | rfl | rfl | rfl
          · exact sits_two hT hs hX h1 (by omega)
          · have := sits_same hT hX hs; simp at this; omega
          · exact sits_two hT hX hs h2 (by omega)
          · exact sits_two hT hs hX h1 (by omega)
        have hq' := quadD_update hupd hfold hq hside
        have hb := flipData_back hT hn hfd
        have := polyD_update_ac hT' hq' (by omega) (by omega) (by omega) (fun w' hw' => by
          simp only [Option.some.injEq] at hw'; omega) (k := k)
          (by rw [Function.update_self]; exact hyr) (sx := t) ht
          (by rw [Function.update_self]; exact hya) (by rw [Function.update_self]; exact hyc) hb
          (by rw [update_back]; exact hX) (by rw [update_back, hfold])
        rwa [update_back] at this

end QuiverMutation.TLP.Punctured
