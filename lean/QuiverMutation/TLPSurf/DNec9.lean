import QuiverMutation.TLPSurf.DNec8

/-!
# Type D necessity, part 9: a radius and a peripheral arc with a common end (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity": "In the
folded interval `[t,t+n]`, treat a specified radius as its base side ... two arcs with a shared end in
the interval satisfy the unit interval bound ... by inserting the third side."

* `nec_rad_start`: `y` starts at the point `u` of the radius `r` (fold at `u`, right fan keeping `y`;
  base face `(A, b, A + n)` with `b` the other end of `y`): `y → r`.
* `nec_rad_end`: `y` ends at `u` (left fan): `r → y`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

lemma cnt_add (hn : 0 < n) {a b : ℕ} (ha : Sh n a) (hb : Sh n b) (hab : Sh n (a + b)) :
    cnt n (a + b) = cnt n a + cnt n b := by
  rcases cnt_cases hn ha with ⟨e1, f1⟩ | ⟨e1, f1⟩ | ⟨e1, f1⟩ | ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
  rcases cnt_cases hn hb with ⟨e2, f2⟩ | ⟨e2, f2⟩ | ⟨e2, f2⟩ | ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
  rcases cnt_cases hn hab with ⟨e3, f3⟩ | ⟨e3, f3⟩ | ⟨e3, f3⟩ | ⟨e3, f3⟩ | ⟨e3, f3⟩ <;>
  rw [f1, f2, f3] <;> omega

section Rad

variable {T : Fin m → DArc} (hT : IsDTri n T) (hn : 3 ≤ n) {o : Equiv.Perm (Fin m)}
  (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
  (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i))
include hT hn htlp hd

set_option maxHeartbeats 2000000 in
/-- **Radius and an arc starting at its point**. -/
theorem nec_rad_start {r y : Fin m} (hr : IsRad n (T r)) (hy : ¬ IsRad n (T y))
    (hu : (T y).a = (T r).a) :
    p r - p y ≤ mD n (T r) (T y) ∧ p y - p r ≤ mD n (T y) (T r) := by
  have hn2 : 2 ≤ n := by omega
  have py := per_facts hT hy
  have cr := valid_coord hT r
  have hrb : (T r).b = (T r).a + n := hr
  set u := (T r).a with hud
  have ht : u < n := cr.1
  have hwy : wR n u (T y) ≠ u + 2 * n := by unfold wR; split_ifs <;> omega
  obtain ⟨ks, hke, hkf, hT', hF', er, ey, hgood⟩ := exists_right_config hn2 hT ht (e := r) (f := y)
    (g := y) (Or.inr rfl) hy ⟨fun h => h.1 hr, fun _ => rfl⟩
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩
    (fun i hi => by
      rcases hi with rfl | rfl
      · exact Or.inr (Or.inr hr)
      · exact Or.inr (Or.inl rfl))
  refine adj_both hT htlp hd hn2 ks hke hkf (Or.inr ?_)
  set T' := dflipSeq n T ks with hT'd
  have hr' : IsRad n (T' r) := by rw [er]; exact hr
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have eAb : EdgeL n T' ((T' r).a + n, some ((T y).b + n)) :=
    Or.inr ⟨y, sits_at hys (by unfold Sh; omega : Sh n n) (by rw [ey, er]; omega) (by rw [ey])⟩
  have ebA : EdgeL n T' ((T y).b + n, some ((T' r).a + n + n)) := by
    by_cases hb : (T y).b + 1 = u + n
    · left; rw [er]; simp only [Option.some.injEq]; omega
    · obtain ⟨s, hs, hz1, hz2⟩ : ∃ s, (s = n ∨ s = 2 * n) ∧ (T y).b + n < s + n ∧ s ≤ (T y).b + n := by
        by_cases h : (T y).b < n
        · exact ⟨n, Or.inl rfl, by omega, by omega⟩
        · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
      obtain ⟨l, hl⟩ := fanR_edge hT' hF' hy' (by rw [ey]; exact hwy) hgood
        (z := ⟨(T y).b + n - s, u + 2 * n - s, false⟩) (by simp only; omega) rfl
        (by unfold wR; simp only; split_ifs <;> omega) (by unfold Inside; simp only; omega)
        (by rw [ey]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls (by unfold Sh; omega : Sh n s) (by rw [hl]; simp only; omega)
        (by rw [hl, er]; simp only; omega)⟩
  have nb := nbr_S1 hT' hr' ⟨u, hF'⟩ (A := (T' r).a + n) rfl (b := (T y).b + n)
    (by rw [er]; omega) (by rw [er]; omega) eAb ebA y
  have h1 : Sits n T' y ((T' r).a + n, some ((T y).b + n)) :=
    sits_at hys (by unfold Sh; omega : Sh n n) (by rw [ey, er]; omega) (by rw [ey])
  have h2 : ¬ Sits n T' y ((T y).b + n, some ((T' r).a + n + n)) := fun h =>
    sits_two hT' h1 h (by rw [er]; omega) (by rw [er]; omega)
  rw [nb, ind_pos h1, ind_neg h2]; norm_num

set_option maxHeartbeats 2000000 in
/-- **Radius and an arc ending at its point**. -/
theorem nec_rad_end {r y : Fin m} (hr : IsRad n (T r)) (hy : ¬ IsRad n (T y))
    (hu : wR n (T r).a (T y) = (T r).a + 2 * n) (hyi : ¬ Inside n (T r).a (T y)) :
    p r - p y ≤ mD n (T r) (T y) ∧ p y - p r ≤ mD n (T y) (T r) := by
  have hn2 : 2 ≤ n := by omega
  have py := per_facts hT hy
  have cr := valid_coord hT r
  have hrb : (T r).b = (T r).a + n := hr
  set u := (T r).a with hud
  have ht : u < n := cr.1
  have hya : (T y).a ≠ u := by unfold wR at hu; split_ifs at hu <;> omega
  -- the window lift `(Y1, A + n)` of `y`
  obtain ⟨sy, hsy, hY1, hY2⟩ : ∃ sy, (sy = n ∨ sy = 2 * n) ∧ u + n < (T y).a + sy ∧
      (T y).b + sy = u + 2 * n := by
    unfold wR at hu
    split_ifs at hu with h
    · exact ⟨n, Or.inl rfl, by omega, by omega⟩
    · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
  obtain ⟨ks, hke, hkf, hT', hF', er, ey, hgood⟩ := exists_left_config hn2 hT ht (e := r) (f := y)
    (g := y) (Or.inr rfl) hy ⟨fun h => h.1 hr, fun _ => rfl⟩
    ⟨fun h => hyi h.2, fun h => absurd h hy⟩
    (fun i hi => by
      rcases hi with rfl | rfl
      · exact Or.inr (Or.inr hr)
      · exact Or.inr (Or.inl rfl))
  refine adj_both hT htlp hd hn2 ks hke hkf (Or.inl ?_)
  set T' := dflipSeq n T ks with hT'd
  have hr' : IsRad n (T' r) := by rw [er]; exact hr
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have hyt : (T' y).a ≠ u := by rw [ey]; exact hya
  have hsyS : Sh n sy := by unfold Sh; omega
  have ebA : EdgeL n T' ((T y).a + sy, some ((T' r).a + n + n)) :=
    Or.inr ⟨y, sits_at hys hsyS (by rw [ey]) (by rw [ey, er]; omega)⟩
  have eAb : EdgeL n T' ((T' r).a + n, some ((T y).a + sy)) := by
    by_cases hb : (T y).a + sy = u + n + 1
    · left; rw [er]; simp only [Option.some.injEq]; omega
    · obtain ⟨l, hl⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).a + sy - n) (by omega) (by omega)
        (by rw [ey]; unfold PCross Cross; simp only; unfold Sh at hsyS; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls (by unfold Sh; omega : Sh n n) (by rw [hl, er])
        (by rw [hl]; simp only; omega)⟩
  have nb := nbr_S1 hT' hr' ⟨u, hF'⟩ (A := (T' r).a + n) rfl (b := (T y).a + sy)
    (by rw [er]; omega) (by rw [er]; omega) eAb ebA y
  have h2 : Sits n T' y ((T y).a + sy, some ((T' r).a + n + n)) :=
    sits_at hys hsyS (by rw [ey]) (by rw [ey, er]; omega)
  have h1 : ¬ Sits n T' y ((T' r).a + n, some ((T y).a + sy)) := fun h =>
    sits_two hT' h h2 (by rw [er]; omega) (by rw [er]; omega)
  rw [polyD_isSkew n T' y r, nb, ind_neg h1, ind_pos h2]; norm_num

set_option maxHeartbeats 4000000 in
/-- **Radius and an arc strictly inside its folded interval**, first bound: `p y - p r ≤ mD(y, r)`. -/
theorem nec_rad_in1 {r y : Fin m} (hr : IsRad n (T r)) (hy : ¬ IsRad n (T y)) {sy : ℕ}
    (hsy : sy = n ∨ sy = 2 * n) (h1 : (T r).a + n < (T y).a + sy)
    (h2 : (T y).b + sy < (T r).a + 2 * n) : p y - p r ≤ mD n (T y) (T r) := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  have py := per_facts hT hy
  have cr := valid_coord hT r
  have hrb : (T r).b = (T r).a + n := hr
  set u := (T r).a with hud
  have ht : u < n := cr.1
  have hsyS : Sh n sy := by unfold Sh; omega
  have hm : mD n (T y) (T r) = 2 - cnt n sy := by
    have := mD_eq hn0 py.1 cr.1 (by omega) (by omega) hsyS (by unfold Sh; omega : Sh n (2 * n))
      (by omega) (by omega) (by omega) (by omega)
    rw [this, c2]
  rw [hm]
  obtain ⟨ks, hke, hkf, hT', hF', ey, er, hgood⟩ := exists_left_config hn2 hT ht (e := y) (f := r)
    (g := y) (Or.inl rfl) hy
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩ ⟨fun h => h.1 hr, fun _ => rfl⟩
    (fun i hi => by
      rcases hi with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hr))
  refine test_by_word hn2 hT htlp hd ks hke hkf (fun p' hdeg => ?_)
  set T' := dflipSeq n T ks with hT'd
  have hr' : IsRad n (T' r) := by rw [er]; exact hr
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have hyt : (T' y).a ≠ u := by rw [ey]; omega
  have h2n : Sh n (2 * n) := by unfold Sh; omega
  -- the arc `z = (u, Y2)`
  obtain ⟨z, hz⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).b + sy - n) (by omega) (by omega)
    (by rw [ey]; unfold PCross Cross; simp only; unfold Sh at hsyS; omega)
  have hzr : ¬ IsRad n (T' z) := by rw [hz]; unfold IsRad; simp only; omega
  have hzs : ¬ SpokeLab n T' (T' z) := fun h => hzr h.1
  -- the edge `(u + 2n, Y1 + n)`
  have eUY : EdgeL n T' (u + 2 * n, some ((T y).a + sy + n)) := by
    by_cases hU : (T y).a + sy + n = u + 2 * n + 1
    · left; simp only [Option.some.injEq]; omega
    · obtain ⟨l, hl⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).a + sy - n) (by omega) (by omega)
        (by rw [ey]; unfold PCross Cross; simp only; unfold Sh at hsyS; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls h2n (by rw [hl]) (by rw [hl]; simp only; omega)⟩
  have hsy1 : Sh n (sy + n) := by unfold Sh; omega
  have hF : IsFace n T' ((T' z).a + 2 * n, (T y).a + sy + n, some ((T' z).b + 2 * n)) := by
    refine ⟨by rw [hz]; show u + 2 * n < (T y).a + sy + n; omega,
      fun w hw => by dsimp only at hw ⊢; cases hw; rw [hz]; simp only; omega,
      by rw [hz]; exact eUY, Or.inr ⟨z, sits_of_fin hzs h2n⟩, ?_⟩
    show EdgeL n T' ((T y).a + sy + n, some ((T' z).b + 2 * n))
    exact Or.inr ⟨y, sits_at hys hsy1 (by rw [ey]; omega) (by rw [ey, hz]; simp only; omega)⟩
  have harr := (arrow_S2 hT' hzr hF).2 y (sits_at hys hsy1 (by rw [ey]; omega)
    (by rw [ey, hz]; simp only; omega))
  have hdy := (hdeg z y harr).2
  have hmz := (mD_chain hn0 (num_of hT' z) (num_of hT' y) h2n hsy1
    (by unfold LCh; rw [hz, ey]; simp only; omega)).1
  unfold mDg at hdy
  rw [hmz, c2] at hdy
  -- the last fan arc `l = (u, u + n - 1)` and the base face
  obtain ⟨l, hl⟩ := fanL_edge hT' hF' hy' hyt hgood (b := u + n - 1) (by omega) (by omega)
    (by rw [ey]; unfold PCross Cross; simp only; unfold Sh at hsyS; omega)
  have hlr : ¬ IsRad n (T' l) := by rw [hl]; unfold IsRad; simp only; omega
  have hls : ¬ SpokeLab n T' (T' l) := fun h => hlr h.1
  have hsl : Sits n T' l ((T' r).a + n, some ((T' r).a + n + n - 1)) :=
    sits_at hls (by unfold Sh; omega : Sh n n) (by rw [hl, er]) (by rw [hl, er]; simp only; omega)
  have nb := nbr_S1 hT' hr' ⟨u, hF'⟩ (A := (T' r).a + n) rfl (b := (T' r).a + n + n - 1)
    (by omega) (by omega) (Or.inr ⟨l, hsl⟩) (by left; simp only [Option.some.injEq]; omega) l
  have hlr' : 0 < polyD n T' l r := by
    rw [nb, ind_pos hsl, ind_neg (fun h => sits_two hT' hsl h (by omega) (by omega))]; norm_num
  have hdl := (hdeg l r hlr').1
  have hml : mDg n T' l r = 0 := by
    unfold mDg mD; rw [hl, er]; simp only
    rw [if_pos ⟨le_rfl, by omega, fun h => absurd h.2 (by omega)⟩]
  rw [hml] at hdl
  have hzl : p' z ≤ p' l := by
    have ezb : (T' z).b = (T y).b + sy - n := by rw [hz]
    have elb : (T' l).b = u + n - 1 := by rw [hl]
    by_cases hzl : (T y).b + sy - n = u + n - 1
    · have : z = l := hT'.inj (by rw [hz, hl, hzl])
      rw [this]
    · exact left_mono hT' hn2 hdeg (T' l).b z l (by omega) (by rw [hz, hl]) (by omega) hlr
  rcases hsy with h | h
  · rw [h] at hdy ⊢; rw [show n + n = 2 * n by ring, c2] at hdy; rw [c1]; linarith
  · rw [h] at hdy ⊢; rw [show 2 * n + n = 3 * n by ring, c3] at hdy; rw [c2]; linarith

set_option maxHeartbeats 4000000 in
/-- **Radius and an arc strictly inside its folded interval**, second bound: `p r - p y ≤ mD(r, y)`. -/
theorem nec_rad_in2 {r y : Fin m} (hr : IsRad n (T r)) (hy : ¬ IsRad n (T y)) {sy : ℕ}
    (hsy : sy = n ∨ sy = 2 * n) (h1 : (T r).a + n < (T y).a + sy)
    (h2 : (T y).b + sy < (T r).a + 2 * n) : p r - p y ≤ mD n (T r) (T y) := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  have py := per_facts hT hy
  have cr := valid_coord hT r
  have hrb : (T r).b = (T r).a + n := hr
  set u := (T r).a with hud
  have ht : u < n := cr.1
  have hsyS : Sh n sy := by unfold Sh; omega
  have hm : mD n (T r) (T y) = cnt n (sy + n) - 1 := by
    have := mD_eq hn0 cr.1 py.1 (by omega) (by omega) (by unfold Sh; omega : Sh n n)
      (by unfold Sh; omega : Sh n (sy + n)) (by omega) (by omega) (by omega) (by omega)
    rw [this, c1]
  rw [hm]
  have hwy : wR n u (T y) ≠ u + 2 * n := by unfold wR; split_ifs <;> omega
  obtain ⟨ks, hke, hkf, hT', hF', er, ey, hgood⟩ := exists_right_config hn2 hT ht (e := r) (f := y)
    (g := y) (Or.inr rfl) hy ⟨fun h => h.1 hr, fun _ => rfl⟩
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩
    (fun i hi => by
      rcases hi with rfl | rfl
      · exact Or.inr (Or.inr hr)
      · exact Or.inr (Or.inl rfl))
  refine test_by_word hn2 hT htlp hd ks hke hkf (fun p' hdeg => ?_)
  set T' := dflipSeq n T ks with hT'd
  have hr' : IsRad n (T' r) := by rw [er]; exact hr
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have h2n : Sh n (2 * n) := by unfold Sh; omega
  set δ := 2 * n - sy with hδ
  have hδS : Sh n δ := by unfold Sh; omega
  -- `z' = (Y1, A + n)`, lifted by `s`
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, (s = n ∨ s = 2 * n) ∧ (T y).a + sy < s + n ∧ s ≤ (T y).a + sy := by
    by_cases h : (T y).a + sy < 2 * n
    · exact ⟨n, Or.inl rfl, by omega, by omega⟩
    · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
  obtain ⟨z, hz⟩ := fanR_edge hT' hF' hy' (by rw [ey]; exact hwy) hgood
    (z := ⟨(T y).a + sy - s, u + 2 * n - s, false⟩) (by simp only; omega) rfl
    (by unfold wR; simp only; split_ifs <;> omega) (by unfold Inside; simp only; omega)
    (by rw [ey]; unfold PCross Cross; simp only; omega)
  have hzr : ¬ IsRad n (T' z) := by rw [hz]; unfold IsRad; simp only; omega
  have hzs : ¬ SpokeLab n T' (T' z) := fun h => hzr h.1
  have hsδ : Sh n (s + δ) := by unfold Sh; omega
  -- the edge `(Y2, A + n)` in the frame of `y` lifted by `2n`
  have eYA : EdgeL n T' ((T y).b + 2 * n, some (u + 2 * n + δ)) := by
    by_cases hb : (T y).b + sy + 1 = u + 2 * n
    · left; simp only [Option.some.injEq]; omega
    · obtain ⟨s2, hs2', hz1, hz2⟩ : ∃ s2, (s2 = n ∨ s2 = 2 * n) ∧ (T y).b + sy < s2 + n ∧
          s2 ≤ (T y).b + sy := by
        by_cases h : (T y).b + sy < 2 * n
        · exact ⟨n, Or.inl rfl, by omega, by omega⟩
        · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
      obtain ⟨l, hl⟩ := fanR_edge hT' hF' hy' (by rw [ey]; exact hwy) hgood
        (z := ⟨(T y).b + sy - s2, u + 2 * n - s2, false⟩) (by simp only; omega) rfl
        (by unfold wR; simp only; split_ifs <;> omega) (by unfold Inside; simp only; omega)
        (by rw [ey]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls (by unfold Sh; omega : Sh n (s2 + δ)) (by rw [hl]; simp only; omega)
        (by rw [hl]; simp only; omega)⟩
  have hF : IsFace n T' ((T' y).a + 2 * n, (T' y).b + 2 * n, some (u + 2 * n + δ)) := by
    refine ⟨by rw [ey]; show (T y).a + 2 * n < (T y).b + 2 * n; omega,
      fun w hw => by dsimp only at hw ⊢; cases hw; rw [ey]; omega,
      Or.inr ⟨y, sits_of_fin hys h2n⟩, ?_, by rw [ey]; exact eYA⟩
    show EdgeL n T' ((T' y).a + 2 * n, some (u + 2 * n + δ))
    exact Or.inr ⟨z, sits_at hzs hsδ (by rw [hz, ey]; simp only; omega) (by rw [hz]; simp only; omega)⟩
  have harr := (arrow_S1 hT' hy' hF).2 z
    (sits_at hzs hsδ (by rw [hz, ey]; simp only; omega) (by rw [hz]; simp only; omega))
  have hdy := (hdeg y z harr).2
  have hmz := (mD_chain hn0 (num_of hT' y) (num_of hT' z) h2n hsδ
    (by unfold LCh; rw [hz, ey]; simp only; omega)).1
  unfold mDg at hdy
  rw [hmz, c2] at hdy
  -- `l' = (A + 1, A + n)` and the base face `(A, A + 1, A + n)`
  obtain ⟨s3, hs3, hs31, hs32⟩ : ∃ s3, (s3 = n ∨ s3 = 2 * n) ∧ u + n + 1 < s3 + n ∧ s3 ≤ u + n + 1 := by
    by_cases h : u + n + 1 < 2 * n
    · exact ⟨n, Or.inl rfl, by omega, by omega⟩
    · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
  obtain ⟨l, hl⟩ := fanR_edge hT' hF' hy' (by rw [ey]; exact hwy) hgood
    (z := ⟨u + n + 1 - s3, u + 2 * n - s3, false⟩) (by simp only; omega) rfl
    (by unfold wR; simp only; split_ifs <;> omega) (by unfold Inside; simp only; omega)
    (by rw [ey]; unfold PCross Cross; simp only; omega)
  have hlr : ¬ IsRad n (T' l) := by rw [hl]; unfold IsRad; simp only; omega
  have hls : ¬ SpokeLab n T' (T' l) := fun h => hlr h.1
  have hs3S : Sh n s3 := by unfold Sh; omega
  have hsl : Sits n T' l ((T' r).a + n + 1, some ((T' r).a + n + n)) :=
    sits_at hls hs3S (by rw [hl, er]; simp only; omega) (by rw [hl, er]; simp only; omega)
  have nb := nbr_S1 hT' hr' ⟨u, hF'⟩ (A := (T' r).a + n) rfl (b := (T' r).a + n + 1)
    (by omega) (by omega) (by left; simp only [Option.some.injEq]) (Or.inr ⟨l, hsl⟩) l
  have hrl : 0 < polyD n T' r l := by
    rw [polyD_isSkew n T' l r, nb, ind_neg (fun h => sits_two hT' h hsl (by omega) (by omega)),
      ind_pos hsl]; norm_num
  have hdl := (hdeg r l hrl).1
  have hml := (mD_chain hn0 (num_of hT' r) (num_of hT' l) (by unfold Sh; omega : Sh n n) hs3S
    (by unfold LCh; rw [hl, er]; simp only; omega)).1
  unfold mDg at hdl
  rw [hml, c1] at hdl
  -- `right_mono` from `l'` to `z'`
  have hlz : p' l + 2 ≤ p' z + cnt n (s + 2 * n - s3) := by
    by_cases hlz : (T y).a + sy = u + n + 1
    · have hss : s = s3 := by omega
      subst hss
      have : z = l := hT'.inj (by rw [hz, hl, hlz])
      rw [this, show s + 2 * n - s = 2 * n by omega, c2]
    · have hss : s + 2 * n - s3 = 2 * n ∨ s + 2 * n - s3 = 3 * n := by omega
      exact right_mono hT' hn2 hdeg (2 * n) l z (s + 2 * n - s3) (by rw [hz, hl]; simp only; omega)
        hlr hss (by rw [hz, hl]; simp only; omega) (by rw [hz, hl]; simp only; omega)
  have e1 : cnt n (s + δ) = cnt n s + cnt n δ := cnt_add hn0 (by unfold Sh; omega) hδS hsδ
  have e2 : cnt n (s + 2 * n - s3) + cnt n s3 = cnt n s + 2 := by
    rw [← c2, ← cnt_add hn0 (by unfold Sh; omega) hs3S (by unfold Sh; omega),
      ← cnt_add hn0 (by unfold Sh; omega) h2n (by unfold Sh; omega),
      show s + 2 * n - s3 + s3 = s + 2 * n by omega]
  have e3 : cnt n δ + cnt n sy = 2 := by
    rw [← cnt_add hn0 hδS hsyS (by unfold Sh; omega), show δ + sy = 2 * n by omega, c2]
  have e4 : cnt n (sy + n) = cnt n sy + 1 := by
    rw [cnt_add hn0 hsyS (by unfold Sh; omega) (by unfold Sh; omega), c1]
  rw [e4]
  linarith

end Rad

end QuiverMutation.TLP.Punctured
