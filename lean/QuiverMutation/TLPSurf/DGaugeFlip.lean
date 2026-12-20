import QuiverMutation.TLPSurf.DNbr

/-!
# The gauge of every flip (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips": "These cases
cover every label. They also show that both orientations of each flip preserve the heights of the
other labels under every actual proper lift."

`gauge_dflip`: for every label `k` of a tagged triangulation, the flip at `k` has a gauge certificate
(`GCert`) for the reference degrees `mD`, with a constant `c` determined by lifts of the old and the
new arc forming a lifted chain (`GData`). The six configurations reduce to `gcert_ac` and `gcert_S1`
and their inverses (`GData.inv`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

variable (n) in
/-- Gauge data of a move at `k` from `T` to `T'`: a certificate with constant `c`, given by lifts of
the old and new arcs forming a lifted chain (old below new: `c = cnt s1 - cnt s2`; new below old:
`c = cnt s1 - cnt s2 - 1`). -/
def GData (T : Fin m → DArc) (k : Fin m) (T' : Fin m → DArc) : Prop :=
  ∃ c s1 s2, Sh n s1 ∧ Sh n s2 ∧ GCert (polyD n T) k (mDg n T) (mDg n T') c ∧
    ((c = cnt n s1 - cnt n s2 ∧ LCh n (T k) s1 (T' k) s2) ∨
      (c = cnt n s1 - cnt n s2 - 1 ∧ LCh n (T' k) s2 (T k) s1))

/-- Gauge data of the reverse move. -/
lemma GData.inv {T T' : Fin m → DArc} {k : Fin m} (hB : polyD n T' = mutate k (polyD n T))
    (h : GData n T' k T) : GData n T k T' := by
  obtain ⟨c, s1, s2, h1, h2, hc, hl⟩ := h
  have hc' := hc.inv (polyD_isSkew n T')
  rw [hB, mutate_mutate] at hc'
  rcases hl with ⟨e, hl⟩ | ⟨e, hl⟩
  · exact ⟨-1 - c, s2, s1, h2, h1, hc', Or.inr ⟨by rw [e]; ring, hl⟩⟩
  · exact ⟨-1 - c, s2, s1, h2, h1, hc', Or.inl ⟨by rw [e]; ring, hl⟩⟩

set_option maxHeartbeats 1000000 in
/-- **Every flip has gauge data** [P10-PROOF, type D, Flips]. -/
theorem gauge_dflip {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) (k : Fin m) :
    GData n T k (dflip n T k) := by
  have ck := valid_coord hT k
  have hBd := polyD_dflip hT hn k
  by_cases hk : IsRad n (T k)
  · by_cases hF : IsFolded n T
    · obtain ⟨b, t, hb1, hb2, eAb, ebA, ht, ht1, ht2, hfd⟩ := flipData_S1 hT hk hF hn
      have hdf : dflip n T k = Function.update T k ⟨b - t, b - t + n, !(T k).t⟩ := by
        unfold dflip; rw [dflipArc_eq hT hfd]
      obtain ⟨hc, hl⟩ := gcert_S1 hT hk hF (A := (T k).a + n) rfl (by omega) (by omega) eAb
        (by rwa [show (T k).a + n + n = (T k).a + 2 * n by omega]) ht ht1 ht2
      refine ⟨_, n, t, by unfold Sh; omega, by unfold Sh; omega, by rw [hdf]; exact hc, Or.inl ⟨rfl, ?_⟩⟩
      rw [hdf, Function.update_self]; exact hl
    have hks : SpokeLab n T (T k) := ⟨hk, hF⟩
    obtain ⟨a', c', h1, h2, h3, h4, h5, hsa, hsc, e1, e2, hno1, hno2⟩ := exists_sector hT hks
    by_cases hc : c' < a' + n
    · have hq : QuadD n T a' ((T k).a + 2 * n) c' none :=
        ⟨by omega, by omega, fun w hw => by simp at hw, e1, e2, hsc, hsa⟩
      obtain ⟨y, t, hfd, hyr, ht, hya, hyc⟩ := flipData_inf_bd hT hq (by omega) (by omega) hc hks
        (sx := 2 * n) (by omega) rfl
      have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
      rw [hdf] at hBd ⊢
      refine GData.inv hBd ?_
      have hT' := hfd.isDTri hT
      have hupd : ∀ i, i ≠ k → Function.update T k y i = T i :=
        fun i hi => Function.update_of_ne hi _ _
      have hF' : ¬ IsFolded n (Function.update T k y) := not_folded_of_tag (τ := (T k).t)
        (fun i hi => by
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
      obtain ⟨hc1, hl⟩ := gcert_ac hT' hq' (by omega) (by omega) hc (fun w hw => by simp at hw)
        (k := k) (by rw [Function.update_self]; exact hyr) (sx := t) ht
        (by rw [Function.update_self]; exact hya) (by rw [Function.update_self]; exact hyc)
        (hT.valid k) (sy := 2 * n) (by unfold Sh; omega) rfl
        (by unfold wst; simp only [Option.getD_none]; have : (T k).b = (T k).a + n := hk; omega)
      rw [update_back] at hc1
      refine ⟨_, t, 2 * n, by unfold Sh; omega, by unfold Sh; omega, hc1, Or.inl ⟨rfl, ?_⟩⟩
      simpa only [Function.update_self] using hl
    · -- two spokes: inverse of the folded flip
      have hc' : c' = a' + n := by omega
      subst hc'
      obtain ⟨r, hr, hfd⟩ := flipData_S2 hT hks (sx := 2 * n) (by omega) rfl (by omega) (by omega)
        (by omega) hsa e1 e2 hno1 hno2
      set z : DArc := ⟨(T r).a, (T r).a + n, !(T k).t⟩ with hz
      have hdf : dflip n T k = Function.update T k z := by unfold dflip; rw [dflipArc_eq hT hfd]
      rw [hdf] at hBd ⊢
      refine GData.inv hBd ?_
      have hT' := hfd.isDTri hT
      obtain ⟨hr1, sr, hsr, har⟩ := sits_spoke hr
      have hrk : r ≠ k := by
        rintro rfl; unfold Sh at hsr; omega
      have hrt : (T r).t = (T k).t := spoke_tag hT hF hr1.1 hk
      have hF' : IsFolded n (Function.update T k z) := by
        refine ⟨(T r).a, ?_⟩
        have er : Function.update T k z r = ⟨(T r).a, (T r).a + n, (T k).t⟩ := by
          rw [Function.update_of_ne hrk]
          have hb : (T r).b = (T r).a + n := hr1.1
          rw [← hrt, ← hb]
        have ek : Function.update T k z k = z := Function.update_self _ _ _
        rcases Bool.eq_false_or_eq_true (T k).t with h | h
        · exact ⟨⟨k, by rw [ek, hz, h]; rfl⟩, ⟨r, by rw [er, h]⟩⟩
        · exact ⟨⟨r, by rw [er, h]⟩, ⟨k, by rw [ek, hz, h]; rfl⟩⟩
      have hkr : IsRad n (Function.update T k z k) := by rw [Function.update_self]; rfl
      obtain ⟨b, t, hb1, hb2, eAb, ebA, ht, ht1, ht2, hfd'⟩ := flipData_S1 hT' hkr hF' hn
      have hback := flipData_back hT hn hfd
      have e0 := (dflipArc_eq hT' hfd').symm.trans (dflipArc_eq hT' hback)
      obtain ⟨hc1, hl⟩ := gcert_S1 hT' hkr hF' (A := (Function.update T k z k).a + n) rfl
        (by omega) (by omega) eAb
        (by rwa [show (Function.update T k z k).a + n + n = (Function.update T k z k).a + 2 * n by
          omega]) ht ht1 ht2
      rw [e0, update_back] at hc1
      rw [e0] at hl
      refine ⟨_, n, t, by unfold Sh; omega, by unfold Sh; omega, hc1, Or.inl ⟨rfl, ?_⟩⟩
      simpa only [Function.update_self] using hl
  · obtain ⟨a, b, c, d, hq, ha, hd4, hx⟩ := exists_quad_per hT hk
    have hks : ¬ SpokeLab n T (T k) := fun h => hk h.1
    have hkb := ck.2.2.2.2 hk
    have hkn : (T k).b < (T k).a + n := by
      have := ck.2.2.1; by_contra h; exact hk ((ck.2.2.2.1).1 (by omega))
    rcases d with _ | w
    · rcases hx with ⟨hxa, hxc⟩ | ⟨-, h⟩
      · obtain ⟨y, t, ra, hfd, hyr, ht, hya, hra, hyt⟩ := flipData_inf_ac hT hq ha (by omega)
          (by omega) hk (sx := 2 * n) (by omega) hxa hxc
        have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
        obtain ⟨hc1, hl⟩ := gcert_ac hT hq ha (by omega) (by omega) (fun w hw => by simp at hw) hk
          (sx := 2 * n) (by omega) hxa hxc hfd.valid (sy := t) (by unfold Sh; omega) hya
          (by unfold wst; simp only [Option.getD_none]; have : y.b = y.a + n := hyr; omega)
        rw [hdf]
        refine ⟨_, 2 * n, t, by unfold Sh; omega, by unfold Sh; omega, hc1, Or.inl ⟨rfl, ?_⟩⟩
        simpa only [Function.update_self] using hl
      · simp at h
    · have hw := (hq.2.2.2.2.2.2.fin_lt hT)
      have hlt := hq.2.2.1 w rfl
      have h1 := hq.1
      have h2 := hq.2.1
      rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, hxd⟩
      · obtain ⟨y, t, hfd, hyr, ht, hya, hyd⟩ := flipData_fin_ac hT hq ha (by omega) (by omega) hk
          (sx := 2 * n) (by omega) hxa hxc
        have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
        obtain ⟨hc1, hl⟩ := gcert_ac hT hq ha (by omega) (by omega)
          (fun w' hw' => by simp only [Option.some.injEq] at hw'; omega) hk
          (sx := 2 * n) (by omega) hxa hxc hfd.valid (sy := t) (by unfold Sh; omega) hya
          (by unfold wst; simp only [Option.getD_some]; omega)
        rw [hdf]
        refine ⟨_, 2 * n, t, by unfold Sh; omega, by unfold Sh; omega, hc1, Or.inl ⟨rfl, ?_⟩⟩
        simpa only [Function.update_self] using hl
      · simp only [Option.some.injEq] at hxd
        obtain ⟨y, t, hfd, hyr, ht, hya, hyc⟩ := flipData_fin_bd hT hq ha (by omega) (by omega) hk
          (sx := 2 * n) (by omega) hxb hxd
        have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
        rw [hdf] at hBd ⊢
        refine GData.inv hBd ?_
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
        obtain ⟨hc1, hl⟩ := gcert_ac hT' hq' (by omega) (by omega) (by omega)
          (fun w' hw' => by simp only [Option.some.injEq] at hw'; omega) (k := k)
          (by rw [Function.update_self]; exact hyr) (sx := t) ht
          (by rw [Function.update_self]; exact hya) (by rw [Function.update_self]; exact hyc)
          (hT.valid k) (sy := 2 * n) (by unfold Sh; omega) hxb
          (by unfold wst; simp only [Option.getD_some]; omega)
        rw [update_back] at hc1
        refine ⟨_, t, 2 * n, by unfold Sh; omega, by unfold Sh; omega, hc1, Or.inl ⟨rfl, ?_⟩⟩
        simpa only [Function.update_self] using hl

end QuiverMutation.TLP.Punctured
