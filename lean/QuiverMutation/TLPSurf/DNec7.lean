import QuiverMutation.TLPSurf.DNec6

/-!
# Type D necessity, part 7: all pairs of peripheral arcs (TLPSURF, M2)

`nec_per`: for two distinct peripheral labels `e`, `f` of a TLP order with degrees `mD + δp`,
`p e - p f ≤ mD (T e) (T f)`. Lift `e` by `2n` and `f` so that it starts in `[U, U + n)`; the cases
are common start, common end, nested, disjoint, and (wrapping) common end / nested with `e + n`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The test for two peripheral arcs** [P10-PROOF, type D, Necessity]. -/
theorem nec_per {T : Fin m → DArc} (hT : IsDTri n T) (hn : 3 ≤ n) {o : Equiv.Perm (Fin m)}
    (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
    (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) {e f : Fin m}
    (he : ¬ IsRad n (T e)) (hf : ¬ IsRad n (T f)) (hef : e ≠ f) :
    p e - p f ≤ mD n (T e) (T f) := by
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  have pe := per_facts hT he; have pf := per_facts hT hf
  have hc : ¬ PCross n (T e) (T f) := fun h => hT.comp e f (Or.inr (Or.inr (Or.inr ⟨he, hf, h⟩)))
  unfold PCross Cross at hc
  have hne : ¬ ((T e).a = (T f).a ∧ (T e).b = (T f).b) := by
    rintro ⟨h1, h2⟩
    apply hef; apply hT.inj
    have t1 := (hT.valid e).2; have t2 := (hT.valid f).2
    unfold DValid at t1 t2
    exact darc_eq h1 h2 (by
      rcases t1 with ⟨-, -, t1⟩ | t1
      · rcases t2 with ⟨-, -, t2⟩ | t2
        · rw [t1, t2]
        · exact absurd (show IsRad n (T f) from t2) hf
      · exact absurd (show IsRad n (T e) from t1) he)
  have mdeq := fun {s t : ℕ} (hs : Sh n s) (ht : Sh n t) (h1 : (T e).a + s ≤ (T f).a + t)
      (h2 : (T e).b + s ≤ (T f).b + t)
      (h3 : ¬ ((T e).a + s + n ≤ (T f).a + t ∧ (T e).b + s + n ≤ (T f).b + t)) =>
    mD_eq hn0 pe.1 pf.1 (by omega) (by omega) hs ht hne h1 h2 h3
  obtain ⟨sf, hsf, hU1, hU2⟩ : ∃ sf, (sf = 2 * n ∨ sf = 3 * n) ∧ (T e).a + 2 * n ≤ (T f).a + sf ∧
      (T f).a + sf < (T e).a + 3 * n := by
    by_cases h : (T e).a ≤ (T f).a
    · exact ⟨2 * n, Or.inl rfl, by omega, by omega⟩
    · exact ⟨3 * n, Or.inr rfl, by omega, by omega⟩
  have hsfS : Sh n sf := by unfold Sh; omega
  -- (a) common start
  by_cases ha : (T e).a = (T f).a
  · have hsf2 : sf = 2 * n := by omega
    rcases lt_or_gt_of_ne (show (T e).b ≠ (T f).b from fun h => hne ⟨ha, h⟩) with hb | hb
    · exact (nec_cstart hT hn htlp hd he hf ha hb).1
    · exact (nec_cstart hT hn htlp hd hf he ha.symm hb).2
  -- (b) `f` starts inside `e`
  by_cases hb : (T f).a + sf < (T e).b + 2 * n
  · have hVf : (T f).b + sf ≤ (T e).b + 2 * n := by
      rcases hsf with rfl | rfl <;> omega
    by_cases hV : (T f).b + sf = (T e).b + 2 * n
    · exact (nec_cend hT hn htlp hd he hf hsf (by omega) hV).1
    · have h := nec_nest2 hT hn htlp hd he hf hsf (by omega) (by omega)
      have hm := mdeq (s := 2 * n) (t := sf + n) (by unfold Sh; omega) (by unfold Sh; omega)
        (by omega) (by omega) (by omega)
      rcases hsf with rfl | rfl
      · rw [hm, show 2 * n + n = 3 * n by ring, c3, c2]; rw [c2] at h; linarith
      · rw [hm, show 3 * n + n = 4 * n by ring, c4, c2]; rw [c3] at h; linarith
  -- (c) `f` starts after the end of `e`
  push Not at hb
  by_cases hd' : (T f).b + sf ≤ (T e).a + 3 * n
  · have h := nec_disj hT hn htlp hd he hf hsf hb hd'
    have hm := mdeq (s := 2 * n) (t := sf) (by unfold Sh; omega) hsfS (by omega) (by omega) (by omega)
    rw [hm, c2]; exact h
  · push Not at hd'
    have hVf : (T e).b + 3 * n ≤ (T f).b + sf := by rcases hsf with rfl | rfl <;> omega
    have hse : (5 * n - sf = 2 * n ∨ 5 * n - sf = 3 * n) := by omega
    by_cases hV : (T f).b + sf = (T e).b + 3 * n
    · exact (nec_cend hT hn htlp hd hf he hse (by omega) (by omega)).2
    · have h := nec_nest1 hT hn htlp hd hf he hse (by omega) (by omega)
      have hm := mdeq (s := 2 * n) (t := sf) (by unfold Sh; omega) hsfS (by omega) (by omega) (by omega)
      rw [hm]
      rcases hsf with rfl | rfl
      · rw [show 5 * n - 2 * n = 3 * n by omega, c3] at h; rw [c2]; linarith
      · rw [show 5 * n - 3 * n = 2 * n by omega, c2] at h; rw [c3, c2]; linarith

end QuiverMutation.TLP.Punctured
