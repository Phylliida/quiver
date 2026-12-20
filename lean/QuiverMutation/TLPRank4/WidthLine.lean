import QuiverMutation.TLPRank4.ZLine
import QuiverMutation.TLPRank4.Tests

/-!
# The width lemma along a line with joined centres (TLP3)

[P10-PROOF, "Width lemma", case `a → b` of weight `r > 0`]. For a line of alternating formal plus
steps (`IsLine`) with central weight `r ≥ 1`, central formal degree `0`, and two exterior vertices
`x, y` such that every other vertex is one of the two centres, there is `m` with both `m` and
`m + 1` passing the path tests between `x` and `y` at every time (`IsLine.width_pos`).

Proof: the slot differences `D s = lam x s - lam y s` take at most two consecutive values
(`IsLine.lam_diff`), say `S - 1, S`; a directed two-path at a slot shifts `D` by one at the slot two
steps away, so its interval is `[S - 1, S]`; a two-path through a source or sink gives
`[D - 1, D + 1] ⊇ [S - 1, S]`. The edge between `x` and `y` has the interval of a directed two-path
whenever one is present, and is unchanged across steps at a centre carrying none; if no directed
two-path ever occurs the edge is persistent and its own unit interval lies in every two-path
interval (triangle windings).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- A directed two-path between `x` and `y` through the first centre at time `t`. -/
def DirF (Bt : ℤ → Mat n) (c : ℤ → Fin n) (x y : Fin n) (t : ℤ) : Prop :=
  (0 < xs Bt c x t ∧ xs Bt c y t < 0) ∨ (0 < xs Bt c y t ∧ xs Bt c x t < 0)

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr : 0 < r)
  (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0) {x y : Fin n} (hx : ∀ t, x ≠ c t) (hy : ∀ t, y ≠ c t)
include L hR hr hG0 hx hy

/-- The slot cost two steps later, along the reversed incidence. -/
lemma lam_add_two {u : Fin n} (hu : ∀ t, u ≠ c t) {t : ℤ} (h : xs Bt c u t ≠ 0) :
    lam Bt Gt c u (t + 2) = lam Bt Gt c u t - (if xs Bt c u t < 0 then 1 else 0) := by
  rw [L.lam_of_prev hR hu hr hG0 (by rwa [add_sub_cancel_right]),
    show t + 2 - 1 = t + 1 by ring, L.kap'_succ hR hu hr hG0 h, L.lam_of_ne hR hu hr hG0 h]

/-- The `D`-values lie in two consecutive integers. -/
lemma exists_S : ∃ S : ℤ, ∀ s, Inc Bt c x s → Inc Bt c y s →
    lam Bt Gt c x s - lam Bt Gt c y s = S ∨ lam Bt Gt c x s - lam Bt Gt c y s = S - 1 := by
  classical
  have hd := fun {s s'} h1 h2 h3 h4 => L.lam_diff hR hr hG0 hx hy (s := s) (s' := s') h1 h2 h3 h4
  by_cases h0 : ∃ s, Inc Bt c x s ∧ Inc Bt c y s
  · obtain ⟨s0, a0, b0⟩ := h0
    set D0 := lam Bt Gt c x s0 - lam Bt Gt c y s0
    by_cases h1 : ∃ s, Inc Bt c x s ∧ Inc Bt c y s ∧ lam Bt Gt c x s - lam Bt Gt c y s = D0 + 1
    · obtain ⟨s1, a1, b1, e1⟩ := h1
      refine ⟨D0 + 1, fun s a b => ?_⟩
      have := hd a b a0 b0; have := hd a0 b0 a b; have := hd a b a1 b1; have := hd a1 b1 a b
      omega
    · push Not at h1
      refine ⟨D0, fun s a b => ?_⟩
      have := hd a b a0 b0; have := hd a0 b0 a b; have := h1 s a b
      omega
  · push Not at h0
    exact ⟨0, fun s a b => absurd b (h0 s a)⟩

variable {S : ℤ} (hS : ∀ s, Inc Bt c x s → Inc Bt c y s →
    lam Bt Gt c x s - lam Bt Gt c y s = S ∨ lam Bt Gt c x s - lam Bt Gt c y s = S - 1)
include hS

/-- **The tests at the first centre contain `[S - 1, S]`.** -/
lemma ctest_first (t : ℤ) {δ : ℤ} (hδ : δ = S - 1 ∨ δ = S) :
    CTest (Bt t) (Gt t) x y (c t) δ := by
  rw [ctest_iff (L.skew t)]
  have ex : ∀ u, (∀ t, u ≠ c t) → xs Bt c u t ≠ 0 → cost (Bt t) (Gt t) u (c t) = lam Bt Gt c u t :=
    fun u hu h => (L.lam_of_ne hR hu hr hG0 h).symm
  have inc2 : ∀ u, xs Bt c u t ≠ 0 → Inc Bt c u (t + 2) := fun u h =>
    Or.inr (by rwa [add_sub_cancel_right])
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · have ha : xs Bt c x t ≠ 0 := a.ne'
    have hb : xs Bt c y t ≠ 0 := b.ne
    rw [ex x hx ha, ex y hy hb]
    have e1 := L.lam_add_two hR hr hG0 hx hy hx ha
    have e2 := L.lam_add_two hR hr hG0 hx hy hy hb
    rw [if_neg (show ¬ xs Bt c x t < 0 from by unfold xs; omega)] at e1
    rw [if_pos (show xs Bt c y t < 0 from b)] at e2
    have h1 := hS t (Or.inl ha) (Or.inl hb)
    have h2 := hS (t + 2) (inc2 x ha) (inc2 y hb)
    omega
  · have ha : xs Bt c x t ≠ 0 := b.ne
    have hb : xs Bt c y t ≠ 0 := a.ne'
    rw [ex x hx ha, ex y hy hb]
    have e1 := L.lam_add_two hR hr hG0 hx hy hx ha
    have e2 := L.lam_add_two hR hr hG0 hx hy hy hb
    rw [if_pos (show xs Bt c x t < 0 from b)] at e1
    rw [if_neg (show ¬ xs Bt c y t < 0 from by unfold xs; omega)] at e2
    have h1 := hS t (Or.inl ha) (Or.inl hb)
    have h2 := hS (t + 2) (inc2 x ha) (inc2 y hb)
    omega
  · rw [ex x hx a, ex y hy b]
    have h1 := hS t (Or.inl a) (Or.inl b)
    omega

/-- **The tests at the second centre contain `[S - 1, S]`.** -/
lemma ctest_second (t : ℤ) {δ : ℤ} (hδ : δ = S - 1 ∨ δ = S) :
    CTest (Bt t) (Gt t) x y (c (t + 1)) δ := by
  rw [ctest_iff (L.skew t)]
  have ent : ∀ u, Bt t u (c (t + 1)) = -xs Bt c u (t - 1) := fun u => by
    have := L.skew t (c (t + 1)) u; rw [L.second] at this; linarith
  have ex : ∀ u, (∀ t, u ≠ c t) → xs Bt c u (t - 1) ≠ 0 →
      cost (Bt t) (Gt t) u (c (t + 1)) = lam Bt Gt c u (t + 1) := fun u hu h => by
    rw [L.lam_of_prev hR hu hr hG0 (by rwa [show t + 1 - 2 = t - 1 by ring]), add_sub_cancel_right]
    rfl
  have back : ∀ u, (∀ t, u ≠ c t) → xs Bt c u (t - 1) ≠ 0 →
      lam Bt Gt c u (t + 1) = lam Bt Gt c u (t - 1) - (if xs Bt c u (t - 1) < 0 then 1 else 0) :=
    fun u hu h => by
      have := L.lam_add_two hR hr hG0 hx hy hu h
      rwa [show t - 1 + 2 = t + 1 by ring] at this
  have inc1 : ∀ u, xs Bt c u (t - 1) ≠ 0 → Inc Bt c u (t + 1) := fun u h =>
    Or.inr (by rwa [show t + 1 - 2 = t - 1 by ring])
  have inc0 : ∀ u, xs Bt c u (t - 1) ≠ 0 → Inc Bt c u (t - 1) := fun u h => Or.inl h
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [ent] at a b
    have ha : xs Bt c x (t - 1) ≠ 0 := by omega
    have hb : xs Bt c y (t - 1) ≠ 0 := by omega
    rw [ex x hx ha, ex y hy hb]
    have e1 := back x hx ha; have e2 := back y hy hb
    rw [if_pos (show xs Bt c x (t - 1) < 0 by omega)] at e1
    rw [if_neg (show ¬ xs Bt c y (t - 1) < 0 by omega)] at e2
    have h1 := hS (t + 1) (inc1 x ha) (inc1 y hb)
    have h2 := hS (t - 1) (inc0 x ha) (inc0 y hb)
    omega
  · rw [ent] at a b
    have ha : xs Bt c x (t - 1) ≠ 0 := by omega
    have hb : xs Bt c y (t - 1) ≠ 0 := by omega
    rw [ex x hx ha, ex y hy hb]
    have e1 := back x hx ha; have e2 := back y hy hb
    rw [if_neg (show ¬ xs Bt c x (t - 1) < 0 by omega)] at e1
    rw [if_pos (show xs Bt c y (t - 1) < 0 by omega)] at e2
    have h1 := hS (t + 1) (inc1 x ha) (inc1 y hb)
    have h2 := hS (t - 1) (inc0 x ha) (inc0 y hb)
    omega
  · rw [ent] at a b
    have ha : xs Bt c x (t - 1) ≠ 0 := by omega
    have hb : xs Bt c y (t - 1) ≠ 0 := by omega
    rw [ex x hx ha, ex y hy hb]
    have h1 := hS (t + 1) (inc1 x ha) (inc1 y hb)
    omega

omit hS in
/-- The edge test holds on `[S - 1, S]` at a time carrying a directed two-path. -/
lemma etest_dp {t : ℤ} (hd : DirF Bt c x y t ∨ DirF Bt c x y (t - 1))
    (hS : ∀ s, Inc Bt c x s → Inc Bt c y s →
      lam Bt Gt c x s - lam Bt Gt c y s = S ∨ lam Bt Gt c x s - lam Bt Gt c y s = S - 1)
    {δ : ℤ} (hδ : δ = S - 1 ∨ δ = S) : ETest (Bt t) (Gt t) x y δ := by
  have hM := L.skew t
  have hG := L.ref t
  have c1 := L.ctest_first hR hr hG0 hx hy hS t hδ
  have c2 := L.ctest_second hR hr hG0 hx hy hS t hδ
  have sx := hM x (c t); have sy := hM y (c t)
  have sx' := hM x (c (t + 1)); have sy' := hM y (c (t + 1))
  have ex : Bt t (c (t + 1)) x = xs Bt c x (t - 1) := L.second x t
  have ey : Bt t (c (t + 1)) y = xs Bt c y (t - 1) := L.second y t
  unfold DirF at hd
  rcases hd with (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩)
  · have a' : 0 < Bt t x (c t) := a
    have b' : Bt t y (c t) < 0 := b
    exact etest_of_dir hM hG a' (by omega) (c1.1 a' (by omega))
  · have a' : 0 < Bt t y (c t) := a
    have b' : Bt t x (c t) < 0 := b
    exact etest_symm.2 (etest_of_dir hM hG a' (by omega) (by have := c1.2.1 a' (by omega); omega))
  · rw [← ex] at a; rw [← ey] at b
    exact etest_symm.2 (etest_of_dir hM hG (by omega : 0 < Bt t y (c (t + 1))) a
      (by have := c2.2.1 (by omega) a; omega))
  · rw [← ey] at a; rw [← ex] at b
    exact etest_of_dir hM hG (by omega : 0 < Bt t x (c (t + 1))) a (c2.1 (by omega) a)

omit hS in
/-- Across a step at a centre carrying no directed two-path the edge is unchanged. -/
lemma etest_step {t : ℤ} (hnd : ¬ DirF Bt c x y t) (δ : ℤ) :
    Bt (t + 1) x y = Bt t x y ∧
      (ETest (Bt (t + 1)) (Gt (t + 1)) x y δ ↔ ETest (Bt t) (Gt t) x y δ) := by
  have hM := L.skew t
  have sx := hM x (c t); have sy := hM y (c t)
  unfold DirF xs at hnd
  obtain ⟨e, h⟩ := etest_mut_nodir hM (G := Gt t) (δ := δ) (hx t) (hy t)
    (fun h => hnd (Or.inl ⟨h.1, by omega⟩)) (fun h => hnd (Or.inr ⟨h.1, by omega⟩))
  rw [← L.step t] at e h
  exact ⟨e, ((L.gstep t).etest).trans h⟩

end IsLine

lemma int_spread (P : ℤ → Prop) (t₀ : ℤ) (h0 : P t₀) (hup : ∀ t, t₀ ≤ t → P t → P (t + 1))
    (hdn : ∀ t, t < t₀ → P (t + 1) → P t) : ∀ t, P t := by
  have up : ∀ k : ℕ, P (t₀ + k) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := hup _ (by omega) ih
      rwa [show t₀ + (k : ℤ) + 1 = t₀ + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have dn : ∀ k : ℕ, P (t₀ - k) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      refine hdn _ (by omega) ?_
      rwa [show t₀ - ((k + 1 : ℕ) : ℤ) + 1 = t₀ - k by push_cast; ring]
  intro t
  rcases le_or_gt t₀ t with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have := up k; rwa [← hk, add_sub_cancel] at this
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h.le)
    have := dn k; rwa [← hk, sub_sub_cancel] at this

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

/-- **Width lemma along a line with joined centres** [P10-PROOF, "Width lemma", `r > 0`]: some `m`
and `m + 1` both pass the path tests between `x` and `y` at every time. -/
theorem width_pos {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr : 0 < r)
    (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0) {x y : Fin n} (hx : ∀ t, x ≠ c t) (hy : ∀ t, y ≠ c t)
    (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1)) :
    ∃ m, ∀ t, PTest (Bt t) (Gt t) x y m ∧ PTest (Bt t) (Gt t) x y (m + 1) := by
  classical
  obtain ⟨S, hS⟩ := L.exists_S hR hr hG0 hx hy
  -- the centre tests on `[S - 1, S]`
  have hC : ∀ t δ, (δ = S - 1 ∨ δ = S) → ∀ v, v ≠ x → v ≠ y → CTest (Bt t) (Gt t) x y v δ := by
    intro t δ hδ v hvx hvy
    rcases hall t v hvx hvy with rfl | rfl
    · exact L.ctest_first hR hr hG0 hx hy hS t hδ
    · exact L.ctest_second hR hr hG0 hx hy hS t hδ
  by_cases hA : ∃ t₀, DirF Bt c x y t₀
  · obtain ⟨t₀, h₀⟩ := hA
    have hE : ∀ t δ, (δ = S - 1 ∨ δ = S) → ETest (Bt t) (Gt t) x y δ := by
      refine int_spread _ t₀ (fun δ hδ => L.etest_dp hR hr hG0 hx hy (Or.inl h₀) hS hδ)
        (fun t _ ih δ hδ => ?_) (fun t _ ih δ hδ => ?_)
      · by_cases hd : DirF Bt c x y t
        · exact L.etest_dp hR hr hG0 hx hy (Or.inr (by rwa [add_sub_cancel_right])) hS hδ
        · exact ((L.etest_step hR hr hG0 hx hy hd δ).2).2 (ih δ hδ)
      · by_cases hd : DirF Bt c x y t
        · exact L.etest_dp hR hr hG0 hx hy (Or.inl hd) hS hδ
        · exact ((L.etest_step hR hr hG0 hx hy hd δ).2).1 (ih δ hδ)
    refine ⟨S - 1, fun t => ⟨ptest_iff.2 ⟨hE t _ (Or.inl rfl), hC t _ (Or.inl rfl)⟩,
      ptest_iff.2 ⟨hE t _ (Or.inr (by ring)), hC t _ (Or.inr (by ring))⟩⟩⟩
  · push Not at hA
    -- the edge never changes
    have hconst : ∀ t, Bt t x y = Bt 0 x y ∧
        ∀ δ, ETest (Bt t) (Gt t) x y δ ↔ ETest (Bt 0) (Gt 0) x y δ := by
      refine int_spread _ 0 ⟨rfl, fun δ => Iff.rfl⟩ (fun t _ ih => ?_) (fun t _ ih => ?_)
      · obtain ⟨e, h⟩ := ih
        exact ⟨(L.etest_step hR hr hG0 hx hy (hA t) 0).1.trans e,
          fun δ => ((L.etest_step hR hr hG0 hx hy (hA t) δ).2).trans (h δ)⟩
      · obtain ⟨e, h⟩ := ih
        exact ⟨(L.etest_step hR hr hG0 hx hy (hA t) 0).1.symm.trans e,
          fun δ => ((L.etest_step hR hr hG0 hx hy (hA t) δ).2).symm.trans (h δ)⟩
    by_cases hE0 : Bt 0 x y = 0
    · have hE : ∀ t δ, ETest (Bt t) (Gt t) x y δ := by
        intro t δ
        have e := (hconst t).1
        have s := L.skew t x y
        exact ⟨fun h => by omega, fun h => by omega⟩
      exact ⟨S - 1, fun t => ⟨ptest_iff.2 ⟨hE t _, hC t _ (Or.inl rfl)⟩,
        ptest_iff.2 ⟨hE t _, hC t _ (Or.inr (by ring))⟩⟩⟩
    · -- a persistent edge: its own unit interval
      have s0 := L.skew 0 x y
      obtain ⟨m, hm0, hm1⟩ : ∃ m, ETest (Bt 0) (Gt 0) x y m ∧ ETest (Bt 0) (Gt 0) x y (m + 1) := by
        rcases lt_or_gt_of_ne hE0 with h | h
        · exact ⟨-Gt 0 y x, ⟨fun a => by omega, fun _ => by omega⟩,
            ⟨fun a => by omega, fun _ => by omega⟩⟩
        · exact ⟨Gt 0 x y - 1, ⟨fun _ => by omega, fun a => by omega⟩,
            ⟨fun _ => by omega, fun a => by omega⟩⟩
      have hC' : ∀ t δ, ETest (Bt t) (Gt t) x y δ → ∀ v, v ≠ x → v ≠ y →
          CTest (Bt t) (Gt t) x y v δ := by
        intro t δ hE v hvx hvy
        have hM := L.skew t
        have he : Bt t x y ≠ 0 := by rw [(hconst t).1]; exact hE0
        have nd1 : ¬ ((0 < Bt t x (c t) ∧ Bt t y (c t) < 0) ∨
            (0 < Bt t y (c t) ∧ Bt t x (c t) < 0)) := hA t
        have nd2 : ¬ ((0 < Bt t (c (t + 1)) x ∧ Bt t (c (t + 1)) y < 0) ∨
            (0 < Bt t (c (t + 1)) y ∧ Bt t (c (t + 1)) x < 0)) := by
          rw [L.second x t, L.second y t]; exact hA (t - 1)
        rw [ctest_iff hM]
        rcases hall t v hvx hvy with rfl | rfl
        · have sx := hM x (c t); have sy := hM y (c t)
          refine ⟨fun a b => absurd (Or.inl ⟨a, b⟩) nd1, fun a b => absurd (Or.inr ⟨a, b⟩) nd1,
            fun a b => ctest_of_etest hM (L.ref t) a b ⟨fun h => ?_, fun h => ?_⟩ he hE⟩
          · by_contra h'; exact nd1 (Or.inl ⟨h, by omega⟩)
          · by_contra h'; exact nd1 (Or.inr ⟨h, by omega⟩)
        · have sx := hM x (c (t + 1)); have sy := hM y (c (t + 1))
          refine ⟨fun a b => absurd (Or.inr ⟨by omega, by omega⟩) nd2,
            fun a b => absurd (Or.inl ⟨by omega, by omega⟩) nd2,
            fun a b => ctest_of_etest hM (L.ref t) a b ⟨fun h => ?_, fun h => ?_⟩ he hE⟩
          · by_contra h'; exact nd2 (Or.inr ⟨by omega, by omega⟩)
          · by_contra h'; exact nd2 (Or.inl ⟨by omega, by omega⟩)
      refine ⟨m, fun t => ⟨?_, ?_⟩⟩
      · have h := ((hconst t).2 m).2 hm0
        exact ptest_iff.2 ⟨h, hC' t m h⟩
      · have h := ((hconst t).2 (m + 1)).2 hm1
        exact ptest_iff.2 ⟨h, hC' t (m + 1) h⟩

end IsLine

end QuiverMutation.TLP
