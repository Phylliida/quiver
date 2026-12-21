import QuiverMutation.TLPSurf.DNec9

/-!
# Type D necessity, part 10: two spokes (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity": "For two
spokes at distinct vertices, remove all other spokes, keeping the two at `a < b < a+n`. At least one of
the sector bases is a diagonal. The directed two-path `r_b → ab → r_a` has degree sum
`1 + p(r_a) - p(r_b)` when present, and `r_a → b(a+n) → r_b` has sum `p(r_b) - p(r_a)` when present.
Either path at a linearly proper endpoint forces `0 ≤ p(r_b) - p(r_a) ≤ 1`."

* `test_by_word2`: `test_by_word` with the linear properness of the endpoint (no 2-path with both
  degrees `1`).
* `two_radii`: flipping the other radii keeps two radii at distinct points and leaves only them.
* `nec_spokes`: `p r_u ≤ p r_w ≤ p r_u + 1` for radii at `u < w`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

/-- **Inequalities through a word, with linear properness of the endpoint.** -/
lemma test_by_word2 (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {o : Equiv.Perm (Fin m)}
    (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
    (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) (ks : List (Fin m))
    {e f : Fin m} (he : e ∉ ks) (hf : f ∉ ks) {c : ℤ}
    (H : ∀ p' : Fin m → ℤ, (∀ i j, 0 < polyD n (dflipSeq n T ks) i j →
      0 ≤ mDg n (dflipSeq n T ks) i j + p' j - p' i ∧
        mDg n (dflipSeq n T ks) i j + p' j - p' i ≤ 1) →
      (∀ x y z, 0 < polyD n (dflipSeq n T ks) x y → 0 < polyD n (dflipSeq n T ks) y z →
        ¬ (mDg n (dflipSeq n T ks) x y + p' y - p' x = 1 ∧
          mDg n (dflipSeq n T ks) y z + p' z - p' y = 1)) → p' e - p' f ≤ c) :
    p e - p f ≤ c := by
  obtain ⟨o', hr, hlp⟩ := htlp.2 ks
  obtain ⟨p', h1, h2⟩ := track_runD hn ks hT hd hr
  rw [← polyD_dflipSeq hn ks hT] at hlp
  have hB := polyD_isSkew n (dflipSeq n T ks)
  have := H p' (fun i j hij => by
      have e := h2 i j hij
      simp only at e
      rw [← e]
      rcases cutDeg_mem o' i j with h | h <;> rw [h] <;> norm_num)
    (fun x y z hxy hyz => by
      have e1 := h2 x y hxy; have e2 := h2 y z hyz
      simp only at e1 e2
      rw [← e1, ← e2]
      exact hlp.not_cut_cut hB y hxy hyz)
  rw [h1 e he, h1 f hf] at this; exact this

/-- **Keeping two radii at distinct points and removing the others.** -/
theorem two_radii (hn : 2 ≤ n) {e f : Fin m} : ∀ (N : ℕ) (T : Fin m → DArc), IsDTri n T →
    (Finset.univ.filter (fun i => IsRad n (T i))).card ≤ N →
    IsRad n (T e) → IsRad n (T f) → (T e).a ≠ (T f).a →
    ∃ ks : List (Fin m), e ∉ ks ∧ f ∉ ks ∧ ∀ i, IsRad n (dflipSeq n T ks i) → i = e ∨ i = f := by
  intro N
  induction N with
  | zero =>
    intro T hT hN he hf hef
    have : e ∈ Finset.univ.filter (fun i => IsRad n (T i)) := by simpa using he
    have := Finset.card_pos.2 ⟨e, this⟩
    omega
  | succ N ih =>
    intro T hT hN he hf hef
    by_cases hall : ∀ i, IsRad n (T i) → i = e ∨ i = f
    · exact ⟨[], by simp, by simp, hall⟩
    push Not at hall
    obtain ⟨k, hk, hke, hkf⟩ := hall
    have hF : ¬ IsFolded n T := by
      rintro ⟨a, ha⟩
      exact hef ((folded_rad hT ha he).trans (folded_rad hT ha hf).symm)
    have hupd : ∀ i, i ≠ k → dflip n T k i = T i := fun i hi => dflip_apply_ne T hi
    have hT' := isDTri_dflip hT hn k
    have hek : e ≠ k := fun h => hke h.symm
    have hfk : f ≠ k := fun h => hkf h.symm
    have hy : ¬ IsRad n (dflip n T k k) := by
      intro hy
      obtain ⟨a, ha⟩ := folded_of_spoke_flip hT hn hk hF hy
      have h1 := folded_rad hT' ha (show IsRad n (dflip n T k e) by rw [hupd e hek]; exact he)
      have h2 := folded_rad hT' ha (show IsRad n (dflip n T k f) by rw [hupd f hfk]; exact hf)
      rw [hupd e hek] at h1; rw [hupd f hfk] at h2
      exact hef (h1.trans h2.symm)
    have hsub : Finset.univ.filter (fun i => IsRad n (dflip n T k i)) ⊂
        Finset.univ.filter (fun i => IsRad n (T i)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k, by simp [hk], by simp [hy]⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_cases hik : i = k
        · subst hik; exact absurd hi hy
        · rwa [hupd i hik] at hi
    have := Finset.card_lt_card hsub
    obtain ⟨ks, h1, h2, h3⟩ := ih (dflip n T k) hT' (by omega) (by rw [hupd e hek]; exact he)
      (by rw [hupd f hfk]; exact hf) (by rw [hupd e hek, hupd f hfk]; exact hef)
    refine ⟨k :: ks, ?_, ?_, h3⟩
    · intro h; rcases List.mem_cons.1 h with h | h; exacts [hek h, h1 h]
    · intro h; rcases List.mem_cons.1 h with h | h; exacts [hfk h, h2 h]

set_option maxHeartbeats 4000000 in
/-- **Two spokes** at `u < w`: `p r_u ≤ p r_w ≤ p r_u + 1`. -/
theorem nec_spokes {T : Fin m → DArc} (hT : IsDTri n T) (hn : 3 ≤ n) {o : Equiv.Perm (Fin m)}
    (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
    (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) {e f : Fin m}
    (he : IsRad n (T e)) (hf : IsRad n (T f)) (huw : (T e).a < (T f).a) :
    p e - p f ≤ 0 ∧ p f - p e ≤ 1 := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  obtain ⟨ks, hke, hkf, hall⟩ := two_radii hn2 _ T hT le_rfl he hf (by omega)
  have ee := dflipSeq_apply_of_not_mem (n := n) ks T hke
  have ef := dflipSeq_apply_of_not_mem (n := n) ks T hkf
  have hT' := isDTri_dflipSeq hn2 ks T hT
  set T' := dflipSeq n T ks with hT'd
  have ce := valid_coord hT e; have cf := valid_coord hT f
  have heb : (T e).b = (T e).a + n := he
  have hfb : (T f).b = (T f).a + n := hf
  set u := (T e).a with hu
  set w := (T f).a with hw
  have hun : u < n := ce.1
  have hwn : w < n := cf.1
  have he' : IsRad n (T' e) := by rw [ee]; exact he
  have hf' : IsRad n (T' f) := by rw [ef]; exact hf
  have hF' : ¬ IsFolded n T' := by
    rintro ⟨a, ha⟩
    have h1 := folded_rad hT' ha he'; have h2 := folded_rad hT' ha hf'
    rw [ee] at h1; rw [ef] at h2; omega
  have hes : SpokeLab n T' (T' e) := ⟨he', hF'⟩
  have hfs : SpokeLab n T' (T' f) := ⟨hf', hF'⟩
  obtain ⟨a', c', h1, h2, h3, h4, h5, hsa, hsc, e1, e2, -, -⟩ := exists_sector hT' hfs
  rw [ef] at h1 h2 h3 h4 e1 e2
  -- the neighbouring spokes are lifts of `e`
  have spoke_e : ∀ q, EdgeL n T' (q, none) → w + n < q → q < w + 3 * n → q ≠ w + 2 * n →
      q = u + 2 * n ∨ q = u + 3 * n := by
    intro q hq hq1 hq2 hq3
    rcases hq with h | ⟨i, hi⟩
    · simp at h
    obtain ⟨hi1, s, hs, hq⟩ := sits_spoke hi
    rcases hall i hi1.1 with rfl | rfl
    · rw [ee] at hq; unfold Sh at hs; omega
    · rw [ef] at hq; unfold Sh at hs; omega
  have ha' : a' = u + 2 * n := by
    rcases spoke_e a' hsa (by omega) (by omega) (by omega) with h | h <;> omega
  have hc' : c' = u + 3 * n := by
    rcases spoke_e c' hsc (by omega) (by omega) (by omega) with h | h <;> omega
  subst ha'; subst hc'
  have h2n : Sh n (2 * n) := by unfold Sh; omega
  have sU : Sits n T' e (u + 2 * n, none) := by
    have := sits_of_spoke hes h2n; rwa [ee] at this
  have sU' : Sits n T' e (u + 3 * n, none) := by
    have := sits_of_spoke hes (by unfold Sh; omega : Sh n (3 * n)); rwa [ee] at this
  have sW : Sits n T' f (w + 2 * n, none) := by
    have := sits_of_spoke hfs h2n; rwa [ef] at this
  -- the sector base `z = (U, W)`
  have hz : w = u + 1 ∨ ∃ l, Sits n T' l (u + 2 * n, some (w + 2 * n)) := by
    rcases e1 with h | ⟨l, hl⟩
    · left; simp only [Option.some.injEq] at h; omega
    · exact Or.inr ⟨l, hl⟩
  have hz' : u + n = w + 1 ∨ ∃ l, Sits n T' l (w + 2 * n, some (u + 3 * n)) := by
    rcases e2 with h | ⟨l, hl⟩
    · left; simp only [Option.some.injEq] at h; omega
    · exact Or.inr ⟨l, hl⟩
  -- arrows at `z`
  have arrZ : ∀ l, Sits n T' l (u + 2 * n, some (w + 2 * n)) →
      ∀ p' : Fin m → ℤ, (∀ i j, 0 < polyD n T' i j →
        0 ≤ mDg n T' i j + p' j - p' i ∧ mDg n T' i j + p' j - p' i ≤ 1) →
      0 < polyD n T' f l ∧ 0 < polyD n T' l e ∧ mDg n T' f l = 1 ∧ mDg n T' l e = 0 := by
    intro l hl p' hdeg
    obtain ⟨hls, s, hs, el1, el2⟩ := sits_fin hl
    have cl := valid_coord hT' l
    have hs2 : s = 2 * n := by unfold Sh at hs; omega
    subst hs2
    have hlr : ¬ IsRad n (T' l) := fun h => by have := cl.2.2.2.1.2 h; omega
    have hF : IsFace n T' ((T' l).a + 2 * n, (T' l).b + 2 * n, none) := by
      refine ⟨by show (T' l).a + 2 * n < (T' l).b + 2 * n; omega, fun w h => by simp at h, ?_, ?_, ?_⟩
      · exact Or.inr ⟨l, sits_of_fin hls h2n⟩
      · show EdgeL n T' ((T' l).a + 2 * n, none)
        rw [← el1]; exact Or.inr ⟨e, sU⟩
      · show EdgeL n T' ((T' l).b + 2 * n, none)
        rw [← el2]; exact Or.inr ⟨f, sW⟩
    obtain ⟨a1, a2⟩ := arrow_S1 hT' hlr hF
    refine ⟨a1 f (by rw [← el2]; exact sW), a2 e (by rw [← el1]; exact sU), ?_, ?_⟩
    · unfold mDg
      exact (by
        have := (mD_chain hn0 (num_of hT' l) (num_of hT' f) h2n h2n
          (by unfold LCh; rw [ef]; omega)).2
        rw [this]; norm_num)
    · unfold mDg
      have := (mD_chain hn0 (num_of hT' l) (num_of hT' e) h2n h2n
          (by unfold LCh; rw [ee]; omega)).1
      rw [this]; norm_num
  -- arrows at `z'`
  have arrZ' : ∀ l, Sits n T' l (w + 2 * n, some (u + 3 * n)) →
      0 < polyD n T' e l ∧ 0 < polyD n T' l f ∧ mDg n T' e l = 0 ∧ mDg n T' l f = 0 := by
    intro l hl
    obtain ⟨hls, s, hs, el1, el2⟩ := sits_fin hl
    have cl := valid_coord hT' l
    have hs2 : s = 2 * n := by unfold Sh at hs; omega
    subst hs2
    have hlr : ¬ IsRad n (T' l) := fun h => by have := cl.2.2.2.1.2 h; omega
    have hF : IsFace n T' ((T' l).a + 2 * n, (T' l).b + 2 * n, none) := by
      refine ⟨by show (T' l).a + 2 * n < (T' l).b + 2 * n; omega, fun w h => by simp at h, ?_, ?_, ?_⟩
      · exact Or.inr ⟨l, sits_of_fin hls h2n⟩
      · show EdgeL n T' ((T' l).a + 2 * n, none)
        rw [← el1]; exact Or.inr ⟨f, sW⟩
      · show EdgeL n T' ((T' l).b + 2 * n, none)
        rw [← el2]; exact Or.inr ⟨e, sU'⟩
    obtain ⟨a1, a2⟩ := arrow_S1 hT' hlr hF
    refine ⟨a1 e (by rw [← el2]; exact sU'), a2 f (by rw [← el1]; exact sW), ?_, ?_⟩
    · unfold mDg
      have := (mD_chain hn0 (num_of hT' e) (num_of hT' l) h2n h2n
          (by unfold LCh; rw [ee]; omega)).1
      rw [this]; norm_num
    · unfold mDg
      have := (mD_chain hn0 (num_of hT' l) (num_of hT' f) h2n h2n
          (by unfold LCh; rw [ef]; omega)).1
      rw [this]; norm_num
  constructor
  · refine test_by_word2 hn2 hT htlp hd ks hke hkf (fun p' hdeg hcc => ?_)
    rcases hz' with hz' | ⟨l, hl⟩
    · rcases hz with hz | ⟨l, hl⟩
      · omega
      obtain ⟨a1, a2, m1, m2⟩ := arrZ l hl p' hdeg
      have d1 := hdeg f l a1; have d2 := hdeg l e a2
      have := hcc f l e a1 a2
      rw [m1] at d1 this; rw [m2] at d2 this
      omega
    · obtain ⟨a1, a2, m1, m2⟩ := arrZ' l hl
      have d1 := hdeg e l a1; have d2 := hdeg l f a2
      rw [m1] at d1; rw [m2] at d2
      omega
  · refine test_by_word2 hn2 hT htlp hd ks hkf hke (fun p' hdeg hcc => ?_)
    rcases hz with hz | ⟨l, hl⟩
    · rcases hz' with hz' | ⟨l, hl⟩
      · omega
      obtain ⟨a1, a2, m1, m2⟩ := arrZ' l hl
      have d1 := hdeg e l a1; have d2 := hdeg l f a2
      have := hcc e l f a1 a2
      rw [m1] at d1 this; rw [m2] at d2 this
      omega
    · obtain ⟨a1, a2, m1, m2⟩ := arrZ l hl p' hdeg
      have d1 := hdeg f l a1; have d2 := hdeg l e a2
      rw [m1] at d1; rw [m2] at d2
      omega

end QuiverMutation.TLP.Punctured
