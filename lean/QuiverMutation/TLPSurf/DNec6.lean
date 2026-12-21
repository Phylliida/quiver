import QuiverMutation.TLPSurf.DNec5

/-!
# Type D necessity, part 6: pairs of peripheral arcs (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity". All lemmas
assume a TLP order with degrees `mD + δp` and use a word avoiding the two labels (`test_by_word`).
Lifts: `x` at `2n`, `y` at `sy ∈ {2n, 3n}`.

* `nec_disj`: disjoint arcs, `x` before `y` (`(T x).b + 2n ≤ (T y).a + sy`, `(T y).b + sy ≤ (T x).a + 3n`):
  `p x - p y ≤ cnt sy - 2` (fold at the start of `x`, left fan keeping `y`, the face `(U, U', V')`,
  the arrow `y → (U, U')` and `left_mono`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

section Cases

variable {T : Fin m → DArc} (hT : IsDTri n T) (hn : 3 ≤ n) {o : Equiv.Perm (Fin m)}
  (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
  (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i))
include hT hn htlp hd

set_option maxHeartbeats 2000000 in
/-- **Disjoint arcs**, `x` before `y`. -/
theorem nec_disj {x y : Fin m} (hx : ¬ IsRad n (T x)) (hy : ¬ IsRad n (T y)) {sy : ℕ}
    (hsy : sy = 2 * n ∨ sy = 3 * n) (h1 : (T x).b + 2 * n ≤ (T y).a + sy)
    (h2 : (T y).b + sy ≤ (T x).a + 3 * n) : p x - p y ≤ cnt n sy - 2 := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  have px := per_facts hT hx; have py := per_facts hT hy
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, (δ = 0 ∨ δ = n) ∧ sy = 2 * n + δ := by
    rcases hsy with rfl | rfl
    · exact ⟨0, Or.inl rfl, by ring⟩
    · exact ⟨n, Or.inr rfl, by ring⟩
  set t := (T x).a with htd
  have ht : t < n := px.1
  obtain ⟨ks, hke, hkf, hT', hF', ex, ey, hgood⟩ := exists_left_config hn2 hT ht (e := x) (f := y)
    (g := y) (Or.inr rfl) hy
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hx⟩
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩
    (fun i hi => by rcases hi with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)])
  refine test_by_word hn2 hT htlp hd ks hke hkf (fun p' hdeg => ?_)
  set T' := dflipSeq n T ks with hT'd
  have hx' : ¬ IsRad n (T' x) := by rw [ex]; exact hx
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hxs : ¬ SpokeLab n T' (T' x) := fun h => hx' h.1
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have hyt : (T' y).a ≠ t := by rw [ey]; omega
  have hδs : Sh n (2 * n - δ) := by unfold Sh; omega
  -- the edge `(U, U')` carried by `z`
  obtain ⟨z, hzx, hz, hza, hzb⟩ : ∃ z, (z = x ∨ (T' z).b > (T' x).b) ∧
      Sits n T' z (t + 2 * n - δ, some ((T y).a + 2 * n)) ∧ (T' z).a = t ∧
      (T' z).b = (T y).a + δ := by
    by_cases hU : (T y).a + δ = (T x).b
    · exact ⟨x, Or.inl rfl, sits_at hxs hδs (by rw [ex]; omega) (by rw [ex]; omega), by rw [ex],
        by rw [ex]; omega⟩
    · obtain ⟨l, hl⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).a + δ) (by omega) (by omega)
        (by rw [ey]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact ⟨l, Or.inr (by rw [hl, ex]; simp only; omega),
        sits_at hls hδs (by rw [hl]; simp only; omega) (by rw [hl]; simp only; omega), by rw [hl],
        by rw [hl]⟩
  -- the edge `(U, V')`
  have eUV : EdgeL n T' (t + 2 * n - δ, some ((T y).b + 2 * n)) := by
    by_cases hV : (T y).b + δ = t + n
    · have hF0 := hF'
      obtain ⟨⟨r, hr⟩, -⟩ := hF0
      have hrs : ¬ SpokeLab n T' (T' r) := fun h => h.2 ⟨t, hF'⟩
      exact Or.inr ⟨r, sits_at hrs hδs (by rw [hr]; simp only; omega) (by rw [hr]; simp only; omega)⟩
    · obtain ⟨l, hl⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).b + δ) (by omega) (by omega)
        (by rw [ey]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls hδs (by rw [hl]; simp only; omega) (by rw [hl]; simp only; omega)⟩
  have hsy2 : Sits n T' y ((T' y).a + 2 * n, some ((T' y).b + 2 * n)) :=
    sits_of_fin hys (by unfold Sh; omega)
  have hF : IsFace n T' (t + 2 * n - δ, (T' y).a + 2 * n, some ((T' y).b + 2 * n)) := by
    refine ⟨by rw [ey]; show t + 2 * n - δ < (T y).a + 2 * n; omega,
      fun w hw => by dsimp only at hw ⊢; cases hw; rw [ey]; omega, ?_, ?_, Or.inr ⟨y, hsy2⟩⟩
    · rw [ey]; exact Or.inr ⟨z, hz⟩
    · rw [ey]; exact eUV
  have harr := (arrow_S3 hT' hy' hF).2 z (by rw [ey]; exact hz)
  have hdy := (hdeg y z harr).2
  have hm := (mD_chain hn0 (num_of hT' z) (num_of hT' y) hδs (by unfold Sh; omega : Sh n (2 * n))
    (by unfold LCh; rw [hza, hzb, ey]; omega)).2
  unfold mDg at hdy
  rw [hm] at hdy
  have hmono : p' x ≤ p' z := by
    rcases hzx with rfl | hzx
    · exact le_rfl
    · have hzr : ¬ IsRad n (T' z) := fun h => by
        have := (valid_coord hT' z).2.2.2.1.2 h; omega
      exact left_mono hT' hn2 hdeg (T' z).b x z (by omega) (by rw [hza, ex]) hzx hzr
  rcases hδ with h | h
  · subst h
    simp only [Nat.sub_zero, add_zero] at hdy ⊢
    rw [c2] at hdy ⊢; linarith
  · rw [h] at hdy ⊢
    rw [show 2 * n - n = n by omega, c1, c2] at hdy
    rw [show 2 * n + n = 3 * n by ring, c3]; linarith

omit hn in
/-- **Adjacent after a word**: both bounds. -/
theorem adj_both (hn2 : 2 ≤ n) (ks : List (Fin m)) {x y : Fin m} (hke : x ∉ ks) (hkf : y ∉ ks)
    (harr : 0 < polyD n (dflipSeq n T ks) x y ∨ 0 < polyD n (dflipSeq n T ks) y x) :
    p x - p y ≤ mD n (T x) (T y) ∧ p y - p x ≤ mD n (T y) (T x) := by
  have ex := dflipSeq_apply_of_not_mem (n := n) ks T hke
  have ey := dflipSeq_apply_of_not_mem (n := n) ks T hkf
  have hT' := isDTri_dflipSeq hn2 ks T hT
  constructor
  · refine test_by_word hn2 hT htlp hd ks hke hkf (fun p' hdeg => ?_)
    have := (test_of_adj hn2 hT' hdeg harr).1; rwa [ex, ey] at this
  · refine test_by_word hn2 hT htlp hd ks hkf hke (fun p' hdeg => ?_)
    have := (test_of_adj hn2 hT' hdeg harr).2; rwa [ex, ey] at this

set_option maxHeartbeats 2000000 in
/-- **Common end** `x ⊃ y` (lifts `(U, V) ⊃ (U', V)`): adjacent after a left fan at the start of `x`. -/
theorem nec_cend {x y : Fin m} (hx : ¬ IsRad n (T x)) (hy : ¬ IsRad n (T y)) {sy : ℕ}
    (hsy : sy = 2 * n ∨ sy = 3 * n) (h1 : (T x).a + 2 * n < (T y).a + sy)
    (h2 : (T y).b + sy = (T x).b + 2 * n) :
    p x - p y ≤ mD n (T x) (T y) ∧ p y - p x ≤ mD n (T y) (T x) := by
  have hn2 : 2 ≤ n := by omega
  have px := per_facts hT hx; have py := per_facts hT hy
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, (δ = 0 ∨ δ = n) ∧ sy = 2 * n + δ := by
    rcases hsy with rfl | rfl
    · exact ⟨0, Or.inl rfl, by ring⟩
    · exact ⟨n, Or.inr rfl, by ring⟩
  set t := (T x).a with htd
  have ht : t < n := px.1
  obtain ⟨ks, hke, hkf, hT', hF', ex, ey, hgood⟩ := exists_left_config hn2 hT ht (e := x) (f := y)
    (g := y) (Or.inr rfl) hy
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hx⟩
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩
    (fun i hi => by rcases hi with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)])
  refine adj_both hT htlp hd hn2 ks hke hkf (Or.inl ?_)
  set T' := dflipSeq n T ks with hT'd
  have hx' : ¬ IsRad n (T' x) := by rw [ex]; exact hx
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have hxs : ¬ SpokeLab n T' (T' x) := fun h => hx' h.1
  have hyt : (T' y).a ≠ t := by rw [ey]; omega
  have hδs : Sh n (2 * n + δ) := by unfold Sh; omega
  have eUU : EdgeL n T' (t + 2 * n, some ((T y).a + 2 * n + δ)) := by
    by_cases hU : (T y).a + δ = t + 1
    · left; simp only [Option.some.injEq]; omega
    · obtain ⟨l, hl⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).a + δ) (by omega) (by omega)
        (by rw [ey]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls (by unfold Sh; omega : Sh n (2 * n)) (by rw [hl]) (by rw [hl]; simp only; omega)⟩
  have hF : IsFace n T' ((T' x).a + 2 * n, (T y).a + 2 * n + δ, some ((T' x).b + 2 * n)) := by
    refine ⟨by rw [ex]; show (T x).a + 2 * n < (T y).a + 2 * n + δ; omega,
      fun w hw => by dsimp only at hw ⊢; cases hw; rw [ex]; omega, by rw [ex]; exact eUU,
      Or.inr ⟨x, sits_of_fin hxs (by unfold Sh; omega)⟩, ?_⟩
    show EdgeL n T' ((T y).a + 2 * n + δ, some ((T' x).b + 2 * n))
    exact Or.inr ⟨y, sits_at hys hδs (by rw [ey]; omega) (by rw [ey, ex]; omega)⟩
  exact (arrow_S2 hT' hx' hF).2 y (sits_at hys hδs (by rw [ey]; omega) (by rw [ey, ex]; omega))

set_option maxHeartbeats 2000000 in
/-- **Common start** `x ⊂ y` (same start, `(T x).b < (T y).b`): adjacent after a right fan at the end
of `y`. -/
theorem nec_cstart {x y : Fin m} (hx : ¬ IsRad n (T x)) (hy : ¬ IsRad n (T y))
    (h1 : (T x).a = (T y).a) (h2 : (T x).b < (T y).b) :
    p x - p y ≤ mD n (T x) (T y) ∧ p y - p x ≤ mD n (T y) (T x) := by
  have hn2 : 2 ≤ n := by omega
  have px := per_facts hT hx; have py := per_facts hT hy
  obtain ⟨t, ht, htb⟩ : ∃ t, t < n ∧ ((T y).b = t ∨ (T y).b = t + n) := by
    by_cases h : (T y).b < n
    · exact ⟨(T y).b, h, Or.inl rfl⟩
    · exact ⟨(T y).b - n, by omega, Or.inr (by omega)⟩
  have hwy : wR n t (T y) = t + 2 * n := by unfold wR; split_ifs <;> omega
  have hwx : wR n t (T x) ≠ t + 2 * n := by unfold wR; split_ifs <;> omega
  obtain ⟨ks, hke, hkf, hT', hF', ex, ey, hgood⟩ := exists_right_config hn2 hT ht (e := x) (f := y)
    (g := x) (Or.inl rfl) hx
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hx⟩
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩
    (fun i hi => by rcases hi with rfl | rfl; exacts [Or.inr (Or.inl rfl), Or.inl hwy])
  refine adj_both hT htlp hd hn2 ks hke hkf (Or.inl ?_)
  set T' := dflipSeq n T ks with hT'd
  have hx' : ¬ IsRad n (T' x) := by rw [ex]; exact hx
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have hxs : ¬ SpokeLab n T' (T' x) := fun h => hx' h.1
  have h2n : Sh n (2 * n) := by unfold Sh; omega
  have eVV : EdgeL n T' ((T x).b + 2 * n, some ((T y).b + 2 * n)) := by
    by_cases hV : (T y).b = (T x).b + 1
    · left; simp only [Option.some.injEq]; omega
    · obtain ⟨s, hs, hz⟩ : ∃ s, (s = 2 * n ∨ s = 3 * n) ∧ (T x).b + 2 * n < s + n ∧ s ≤ (T x).b + 2 * n := by
        by_cases h : (T x).b < n
        · exact ⟨2 * n, Or.inl rfl, by omega, by omega⟩
        · exact ⟨3 * n, Or.inr rfl, by omega, by omega⟩
      obtain ⟨l, hl⟩ := fanR_edge hT' hF' hx' (by rw [ex]; exact hwx) hgood
        (z := ⟨(T x).b + 2 * n - s, (T y).b + 2 * n - s, false⟩) (by simp only; omega) rfl
        (by unfold wR; simp only; split_ifs <;> omega) (by unfold Inside; simp only; omega)
        (by rw [ex]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls (by unfold Sh; omega : Sh n s) (by rw [hl]; simp only; omega)
        (by rw [hl]; simp only; omega)⟩
  have hF : IsFace n T' ((T' y).a + 2 * n, (T x).b + 2 * n, some ((T' y).b + 2 * n)) := by
    refine ⟨by rw [ey]; show (T y).a + 2 * n < (T x).b + 2 * n; omega,
      fun w hw => by dsimp only at hw ⊢; cases hw; rw [ey]; omega, ?_,
      Or.inr ⟨y, sits_of_fin hys h2n⟩, by rw [ey]; exact eVV⟩
    show EdgeL n T' ((T' y).a + 2 * n, some ((T x).b + 2 * n))
    exact Or.inr ⟨x, sits_at hxs h2n (by rw [ex, ey]; omega) (by rw [ex])⟩
  exact (arrow_S2 hT' hy' hF).1 x (sits_at hxs h2n (by rw [ex, ey]; omega) (by rw [ex]))

set_option maxHeartbeats 2000000 in
/-- **Nested** `x ⊃ y` strictly, first bound: `p y - p x ≤ 3 - cnt sy` (left fan at the start of `x`,
the arc `z = (U, V')`, the arrow `z → y` and `left_mono`). -/
theorem nec_nest1 {x y : Fin m} (hx : ¬ IsRad n (T x)) (hy : ¬ IsRad n (T y)) {sy : ℕ}
    (hsy : sy = 2 * n ∨ sy = 3 * n) (h1 : (T x).a + 2 * n < (T y).a + sy)
    (h2 : (T y).b + sy < (T x).b + 2 * n) : p y - p x ≤ 3 - cnt n sy := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  have px := per_facts hT hx; have py := per_facts hT hy
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, (δ = 0 ∨ δ = n) ∧ sy = 2 * n + δ := by
    rcases hsy with rfl | rfl
    · exact ⟨0, Or.inl rfl, by ring⟩
    · exact ⟨n, Or.inr rfl, by ring⟩
  set t := (T x).a with htd
  have ht : t < n := px.1
  obtain ⟨ks, hke, hkf, hT', hF', ey, ex, hgood⟩ := exists_left_config hn2 hT ht (e := y) (f := x)
    (g := y) (Or.inl rfl) hy
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hx⟩
    (fun i hi => by rcases hi with rfl | rfl; exacts [Or.inr (Or.inl rfl), Or.inl rfl])
  refine test_by_word hn2 hT htlp hd ks hke hkf (fun p' hdeg => ?_)
  set T' := dflipSeq n T ks with hT'd
  have hx' : ¬ IsRad n (T' x) := by rw [ex]; exact hx
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have hyt : (T' y).a ≠ t := by rw [ey]; omega
  have h2n : Sh n (2 * n) := by unfold Sh; omega
  have hδs : Sh n (2 * n + δ) := by unfold Sh; omega
  obtain ⟨z, hz⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).b + δ) (by omega) (by omega)
    (by rw [ey]; unfold PCross Cross; simp only; omega)
  have hzr : ¬ IsRad n (T' z) := by rw [hz]; unfold IsRad; simp only; omega
  have hzs : ¬ SpokeLab n T' (T' z) := fun h => hzr h.1
  have eUU : EdgeL n T' (t + 2 * n, some ((T y).a + 2 * n + δ)) := by
    by_cases hU : (T y).a + δ = t + 1
    · left; simp only [Option.some.injEq]; omega
    · obtain ⟨l, hl⟩ := fanL_edge hT' hF' hy' hyt hgood (b := (T y).a + δ) (by omega) (by omega)
        (by rw [ey]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls h2n (by rw [hl]) (by rw [hl]; simp only; omega)⟩
  have hF : IsFace n T' ((T' z).a + 2 * n, (T y).a + 2 * n + δ, some ((T' z).b + 2 * n)) := by
    refine ⟨by rw [hz]; show t + 2 * n < (T y).a + 2 * n + δ; omega,
      fun w hw => by dsimp only at hw ⊢; cases hw; rw [hz]; simp only; omega,
      by rw [hz]; exact eUU, Or.inr ⟨z, sits_of_fin hzs h2n⟩, ?_⟩
    show EdgeL n T' ((T y).a + 2 * n + δ, some ((T' z).b + 2 * n))
    exact Or.inr ⟨y, sits_at hys hδs (by rw [ey]; omega) (by rw [ey, hz]; simp only; omega)⟩
  have harr := (arrow_S2 hT' hzr hF).2 y (sits_at hys hδs (by rw [ey]; omega)
    (by rw [ey, hz]; simp only; omega))
  have hdy := (hdeg z y harr).2
  have hm := (mD_chain hn0 (num_of hT' z) (num_of hT' y) h2n hδs
    (by unfold LCh; rw [hz, ey]; simp only; omega)).1
  unfold mDg at hdy
  rw [hm, c2] at hdy
  have hmono := left_mono hT' hn2 hdeg (T' x).b z x (by omega) (by rw [hz, ex]) (by rw [hz, ex]; simp only; omega) hx'
  rcases hδ with h | h
  · subst h; simp only [add_zero] at hdy ⊢; rw [c2] at hdy ⊢; linarith
  · rw [h] at hdy ⊢; rw [show 2 * n + n = 3 * n by ring, c3] at hdy ⊢; linarith

set_option maxHeartbeats 2000000 in
/-- **Nested** `x ⊃ y` strictly, second bound: `p x - p y ≤ cnt sy - 1` (right fan at the end of
`x`, the arc `z' = (U', V)`, the arrow `y → z'` and `right_mono`). -/
theorem nec_nest2 {x y : Fin m} (hx : ¬ IsRad n (T x)) (hy : ¬ IsRad n (T y)) {sy : ℕ}
    (hsy : sy = 2 * n ∨ sy = 3 * n) (h1 : (T x).a + 2 * n < (T y).a + sy)
    (h2 : (T y).b + sy < (T x).b + 2 * n) : p x - p y ≤ cnt n sy - 1 := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  have px := per_facts hT hx; have py := per_facts hT hy
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, (δ = 0 ∨ δ = n) ∧ sy = 2 * n + δ := by
    rcases hsy with rfl | rfl
    · exact ⟨0, Or.inl rfl, by ring⟩
    · exact ⟨n, Or.inr rfl, by ring⟩
  obtain ⟨t, ht, htb⟩ : ∃ t, t < n ∧ ((T x).b = t ∨ (T x).b = t + n) := by
    by_cases h : (T x).b < n
    · exact ⟨(T x).b, h, Or.inl rfl⟩
    · exact ⟨(T x).b - n, by omega, Or.inr (by omega)⟩
  have hwx : wR n t (T x) = t + 2 * n := by unfold wR; split_ifs <;> omega
  have hwy : wR n t (T y) ≠ t + 2 * n := by unfold wR; split_ifs <;> omega
  obtain ⟨ks, hke, hkf, hT', hF', ex, ey, hgood⟩ := exists_right_config hn2 hT ht (e := x) (f := y)
    (g := y) (Or.inr rfl) hy
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hx⟩
    ⟨fun h => by unfold Cont Inside at h; omega, fun h => absurd h hy⟩
    (fun i hi => by rcases hi with rfl | rfl; exacts [Or.inl hwx, Or.inr (Or.inl rfl)])
  refine test_by_word hn2 hT htlp hd ks hke hkf (fun p' hdeg => ?_)
  set T' := dflipSeq n T ks with hT'd
  have hx' : ¬ IsRad n (T' x) := by rw [ex]; exact hx
  have hy' : ¬ IsRad n (T' y) := by rw [ey]; exact hy
  have hys : ¬ SpokeLab n T' (T' y) := fun h => hy' h.1
  have h2n : Sh n (2 * n) := by unfold Sh; omega
  obtain ⟨z, hz⟩ := fanR_edge hT' hF' hy' (by rw [ey]; exact hwy) hgood
    (z := ⟨(T y).a, (T x).b - δ, false⟩) (by simp only; omega) rfl
    (by unfold wR; simp only; split_ifs <;> omega) (by unfold Inside; simp only; omega)
    (by rw [ey]; unfold PCross Cross; simp only; omega)
  have hzr : ¬ IsRad n (T' z) := by rw [hz]; unfold IsRad; simp only; omega
  have hzs : ¬ SpokeLab n T' (T' z) := fun h => hzr h.1
  have eVV : EdgeL n T' ((T y).b + 2 * n, some ((T x).b + 2 * n - δ)) := by
    by_cases hV : (T x).b + 2 * n - δ = (T y).b + 2 * n + 1
    · left; simp only [Option.some.injEq]; omega
    · obtain ⟨s, hs, hz1, hz2⟩ : ∃ s, (s = 2 * n ∨ s = 3 * n) ∧ (T y).b + 2 * n < s + n ∧
          s ≤ (T y).b + 2 * n := by
        by_cases h : (T y).b < n
        · exact ⟨2 * n, Or.inl rfl, by omega, by omega⟩
        · exact ⟨3 * n, Or.inr rfl, by omega, by omega⟩
      obtain ⟨l, hl⟩ := fanR_edge hT' hF' hy' (by rw [ey]; exact hwy) hgood
        (z := ⟨(T y).b + 2 * n - s, (T x).b + 2 * n - δ - s, false⟩) (by simp only; omega) rfl
        (by unfold wR; simp only; split_ifs <;> omega) (by unfold Inside; simp only; omega)
        (by rw [ey]; unfold PCross Cross; simp only; omega)
      have hls : ¬ SpokeLab n T' (T' l) := fun h => by
        have := h.1; rw [hl] at this; unfold IsRad at this; simp only at this; omega
      exact Or.inr ⟨l, sits_at hls (by unfold Sh; omega : Sh n s) (by rw [hl]; simp only; omega)
        (by rw [hl]; simp only; omega)⟩
  have hF : IsFace n T' ((T' y).a + 2 * n, (T' y).b + 2 * n, some ((T x).b + 2 * n - δ)) := by
    refine ⟨by rw [ey]; show (T y).a + 2 * n < (T y).b + 2 * n; omega,
      fun w hw => by dsimp only at hw ⊢; cases hw; rw [ey]; omega,
      Or.inr ⟨y, sits_of_fin hys h2n⟩, ?_, by rw [ey]; exact eVV⟩
    show EdgeL n T' ((T' y).a + 2 * n, some ((T x).b + 2 * n - δ))
    exact Or.inr ⟨z, sits_at hzs h2n (by rw [hz, ey]) (by rw [hz]; simp only; omega)⟩
  have harr := (arrow_S1 hT' hy' hF).2 z (sits_at hzs h2n (by rw [hz, ey]) (by rw [hz]; simp only; omega))
  have hdy := (hdeg y z harr).2
  have hm : mDg n T' y z = 0 := by
    unfold mDg mD; rw [hz, ey]; simp only
    rw [if_pos ⟨le_rfl, by omega, fun h => absurd h.2 (by omega)⟩]
  rw [hm] at hdy
  have hmono := right_mono hT' hn2 hdeg (2 * n) x z (2 * n + δ) (by rw [hz, ex]; simp only; omega) hx'
    (by rcases hδ with h | h <;> [left; right] <;> omega) (by rw [hz, ex]; simp only; omega)
    (by rw [hz, ex]; simp only; omega)
  linarith

end Cases

end QuiverMutation.TLP.Punctured
