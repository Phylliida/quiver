import QuiverMutation.TLPRank4.TwoIndexOne

/-!
# Two-index words in arbitrary rank, VIII: central weight one, the gauges (TLP5, M1)

[P10-PROOF, "In the formal degree recurrence with s = 0 … At the end of one period the formal
degrees differ from the initial ones by a potential"]. For `r = 1` the formal degrees after ten steps
are those before, shifted by the potential `-2` on the two centres (`IsLine.gauge_ten`): a potential
exists since both are references of the totally proper class (`isRef_unique`), it is the same at
every position (`drift_succ`, `drift_pred`), the slot costs drop by exactly two in ten steps
(`IsLine.lam_count`, five-periodicity), and arrows at exterior vertices with zero rows never change.
Hence every source ten positions further is the translate by `(10, 2)`, and the window `[-20, 20]`
decides the pair conditions (**`IsLine.cond_of_condW_one`**).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

lemma edgeCons_congr {B : Mat n} {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g') :
    edgeCons B g = edgeCons B g' := by
  unfold edgeCons
  congr 1; funext i; congr 1; funext j
  split_ifs with hij
  · rw [h i j hij]
  · rfl

lemma endCons_congr {B : Mat n} {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g') :
    endCons B g = endCons B g' := by
  unfold endCons
  congr 1; funext i; congr 1; funext k; congr 1; funext j
  split_ifs with hij
  · rw [h i k hij.1, h k j hij.2]
  · rfl

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  (hR : ∀ t, Bt t (c t) (c (t + 1)) = 1) (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0)
include L hR hG0

/-- The drift relation at position `t`. -/
def Drift (Bt : ℤ → Mat n) (Gt : ℤ → Fin n → Fin n → ℤ) (π : Fin n → ℤ) (t : ℤ) : Prop :=
  EqOnArr (Bt t) (Gt (t + 10)) (cob (Gt t) π)

omit hG0 in
lemma drift_succ {π : Fin n → ℤ} {t : ℤ} (h : Drift Bt Gt π t) : Drift Bt Gt π (t + 1) := by
  have hp := L.period_ten hR t
  have c0 := L.c_add_ten t
  have g1 := L.gstep (t + 10)
  rw [c0, show t + 10 + 1 = t + 1 + 10 by ring, hp] at g1
  have hp1 : Bt (t + 1 + 10) = Bt (t + 1) := L.period_ten hR (t + 1)
  rw [hp1] at g1
  have e1 := h.fstep (L.skew t) (c t)
  rw [← L.step t, fstep_cob] at e1
  exact g1.trans (e1.trans ((L.gstep t).symm.cob π))

omit hG0 in
lemma drift_pred {π : Fin n → ℤ} {t : ℤ} (h : Drift Bt Gt π (t + 1)) : Drift Bt Gt π t := by
  have hp := L.period_ten hR t
  have c0 := L.c_add_ten t
  have hB : mutate (c t) (Bt (t + 1)) = Bt t := by rw [L.step t, mutate_mutate]
  have e1 := h.fstep (L.skew (t + 1)) (c t)
  rw [hB, fstep_cob] at e1
  -- the left side: two steps at `c t` from position `t + 10`
  have g1 := L.gstep (t + 10)
  rw [c0, show t + 10 + 1 = t + 1 + 10 by ring, hp, L.period_ten hR (t + 1)] at g1
  have l1 := g1.fstep (L.skew (t + 1)) (c t)
  rw [hB] at l1
  have l2 := fstep_fstep (L.skew (t + 10)) (L.ref (t + 10)) (c t)
  rw [hp, ← L.step t] at l2
  -- the right side: two steps at `c t` from position `t`
  have r1 := (L.gstep t).fstep (L.skew (t + 1)) (c t)
  rw [hB] at r1
  have r2 := fstep_fstep (L.skew t) (L.ref t) (c t)
  rw [← L.step t] at r2
  have key : EqOnArr (Bt t) (cob (Gt (t + 10)) (ind (c t) (-1)))
      (cob (cob (Gt t) (ind (c t) (-1))) π) :=
    (l1.trans l2).symm.trans (e1.trans ((r1.trans r2).cob π))
  have := key.cob (ind (c t) 1)
  rw [cob_ind_cancel, cob_cob, cob_cob] at this
  have e : ind (c t) (-1) + (π + ind (c t) 1) = π := by
    funext v; simp only [ind, Pi.add_apply]; split_ifs <;> ring
  rwa [e] at this

omit hG0 in
lemma drift_all {π : Fin n → ℤ} (h : Drift Bt Gt π 0) : ∀ t, Drift Bt Gt π t := by
  intro t
  induction t using Int.induction_on with
  | zero => exact h
  | succ i ih => exact L.drift_succ hR ih
  | pred i ih => exact L.drift_pred hR (by rwa [sub_add_cancel])

/-- Cost to the first centre after ten steps. -/
lemma kap_ten {π : Fin n → ℤ} (hD : ∀ t, Drift Bt Gt π t) {u : Fin n} {t : ℤ}
    (h : Bt t u (c t) ≠ 0) : kap Bt Gt c u (t + 10) = kap Bt Gt c u t + π (c t) - π u := by
  unfold kap
  rw [L.c_add_ten, L.period_ten hR, (hD t).cost_eq (L.skew t) h, cost_cob]

lemma kap'_ten {π : Fin n → ℤ} (hD : ∀ t, Drift Bt Gt π t) {u : Fin n} {t : ℤ}
    (h : Bt t u (c (t + 1)) ≠ 0) :
    kap' Bt Gt c u (t + 10) = kap' Bt Gt c u t + π (c (t + 1)) - π u := by
  unfold kap'
  rw [show t + 10 + 1 = t + 1 + 10 by ring, L.c_add_ten, L.period_ten hR,
    (hD t).cost_eq (L.skew t) h, cost_cob]

lemma cnt_ten {u : Fin n} (hu : ∀ t, u ≠ c t) (hnz : ∃ s, xs Bt c u s ≠ 0) (α : ℤ) :
    cnt (BSt (xs Bt c u)) α 10 = 2 := by
  have rs := L.recSeq hR hu (by norm_num)
  have hne : ∀ t, xs Bt c u (t - 1) ≠ 0 ∨ xs Bt c u t ≠ 0 := by
    intro t; by_contra hc; push Not at hc
    obtain ⟨s, hs⟩ := hnz; exact hs (rs.eq_zero hc.1 hc.2 s)
  have := cnt_add (BSt (xs Bt c u)) α 5 5
  rw [rs.cnt_five hne, rs.cnt_five hne] at this
  simpa using this

/-- **The potential of an exterior vertex adjacent to a centre is that of the centre plus two.** -/
lemma drift_adj {π : Fin n → ℤ} (hD : ∀ t, Drift Bt Gt π t) {u : Fin n} (hu : ∀ t, u ≠ c t)
    {t : ℤ} : (Bt t u (c t) ≠ 0 → π (c t) - π u = -2) ∧
      (Bt t u (c (t + 1)) ≠ 0 → π (c (t + 1)) - π u = -2) := by
  have xs10 : ∀ s, xs Bt c u (s + 10) = xs Bt c u s := fun s => by
    have rs := L.recSeq hR hu (by norm_num)
    rw [show s + 10 = s + 5 + 5 by ring, rs.period, rs.period]
  constructor
  · intro h
    have hx : xs Bt c u t ≠ 0 := h
    have i1 : Inc Bt c u t := Or.inl hx
    have i2 : Inc Bt c u (t + ((10 : ℕ) : ℤ)) := Or.inl (by push_cast; rw [xs10]; exact hx)
    have := L.lam_count hR hu (by norm_num) hG0 10 i1 i2
    rw [L.cnt_ten hR hG0 hu ⟨t, hx⟩, L.lam_of_ne hR hu (by norm_num) hG0 hx,
      L.lam_of_ne hR hu (by norm_num) hG0 (by push_cast; rw [xs10]; exact hx)] at this
    push_cast at this
    rw [L.kap_ten hR hG0 hD h] at this
    linarith
  · intro h
    have hx : xs Bt c u (t - 1) ≠ 0 := by
      have := L.second u t; have := L.skew t (c (t + 1)) u; intro e; apply h; linarith
    have i1 : Inc Bt c u (t + 1) := Or.inr (by rwa [show t + 1 - 2 = t - 1 by ring])
    have i2 : Inc Bt c u (t + 1 + ((10 : ℕ) : ℤ)) :=
      Or.inr (by push_cast; rw [show t + 1 + 10 - 2 = t - 1 + 10 by ring, xs10]; exact hx)
    have := L.lam_count hR hu (by norm_num) hG0 10 i1 i2
    rw [L.cnt_ten hR hG0 hu ⟨t - 1, hx⟩,
      L.lam_of_prev hR hu (by norm_num) hG0 (by rwa [show t + 1 - 2 = t - 1 by ring]),
      L.lam_of_prev hR hu (by norm_num) hG0
        (by push_cast; rw [show t + 1 + 10 - 2 = t - 1 + 10 by ring, xs10]; exact hx)] at this
    push_cast at this
    rw [show t + 1 + 10 - 1 = t + 10 by ring, show t + 1 - 1 = t by ring,
      L.kap'_ten hR hG0 hD h] at this
    linarith

omit hR hG0 in
/-- Rows of an exterior vertex that is never adjacent to a centre do not change. -/
lemma zero_row_const {u : Fin n} (hu : ∀ t, u ≠ c t) (hz : ∀ s, xs Bt c u s = 0) (v : Fin n)
    (t : ℤ) : Bt (t + 1) u v = Bt t u v ∧ (0 < Bt t u v → Gt (t + 1) u v = Gt t u v) ∧
      (0 < Bt t v u → Gt (t + 1) v u = Gt t v u) := by
  have hz0 : Bt t u (c t) = 0 := hz t
  have hv0 : Bt t (c t) u = 0 := by have := L.skew t u (c t); rw [hz0] at this; linarith
  have hBuv : Bt (t + 1) u v = Bt t u v := by
    rw [L.step t]
    by_cases hv : v = c t
    · subst hv; rw [mutate_apply_k_right, hz0]; simp
    · simp only [mutate, hu t, hv, or_self, if_false, hz0, hv0, neg_zero]; simp [pos]
  have hBvu : Bt (t + 1) v u = Bt t v u := by
    have := L.skew (t + 1) u v; have := L.skew t u v; linarith
  refine ⟨hBuv, fun h => ?_, fun h => ?_⟩
  · have hv : v ≠ c t := fun e => by subst e; rw [hz0] at h; exact lt_irrefl _ h
    rw [L.gstep t u v (by rw [hBuv]; exact h)]
    unfold fstep; rw [if_neg (hu t), if_neg hv, if_pos h]
  · have hv : v ≠ c t := fun e => by subst e; rw [hv0] at h; exact lt_irrefl _ h
    rw [L.gstep t v u (by rw [hBvu]; exact h)]
    unfold fstep; rw [if_neg hv, if_neg (hu t), if_pos h]

omit hR hG0 in
lemma zero_row_ten {u : Fin n} (hu : ∀ t, u ≠ c t) (hz : ∀ s, xs Bt c u s = 0) (v : Fin n)
    (t : ℤ) : (0 < Bt t u v → Gt (t + 10) u v = Gt t u v) ∧
      (0 < Bt t v u → Gt (t + 10) v u = Gt t v u) := by
  have key : ∀ k : ℕ, Bt (t + k) u v = Bt t u v ∧ (0 < Bt t u v → Gt (t + k) u v = Gt t u v) ∧
      (0 < Bt t v u → Gt (t + k) v u = Gt t v u) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := L.zero_row_const hu hz v (t + k)
      have hvu : Bt (t + k) v u = Bt t v u := by
        have := L.skew (t + k) u v; have := L.skew t u v; linarith [ih.1]
      push_cast
      rw [← add_assoc]
      refine ⟨by rw [h1, ih.1], fun h => ?_, fun h => ?_⟩
      · rw [h2 (by rw [ih.1]; exact h), ih.2.1 h]
      · rw [h3 (by rw [hvu]; exact h), ih.2.2 h]
  have := key 10
  push_cast at this
  exact ⟨this.2.1, this.2.2⟩

omit hR hG0 in
lemma isCen_iff (t : ℤ) (v : Fin n) : IsCen c t v ↔ v = c 0 ∨ v = c 1 := by
  constructor
  · rintro (rfl | rfl)
    · rcases L.c_cases 0 t with h | h <;> simp [h]
    · rcases L.c_cases 0 (t + 1) with h | h <;> simp [h]
  · intro h; exact L.cover h t

/-- **After ten steps the formal degrees are shifted by `-2` on the two centres** (`r = 1`). -/
theorem gauge_ten (t : ℤ) :
    EqOnArr (Bt t) (Gt (t + 10)) (cob (Gt t) (fun v => if IsCen c t v then -2 else 0)) := by
  obtain ⟨π, hπ⟩ := isRef_unique (L.skew 0) (L.ref 0)
    (by have := L.ref 10; rwa [show (10 : ℤ) = 0 + 10 by ring, L.period_ten hR 0] at this)
  have hD : ∀ t, Drift Bt Gt π t := L.drift_all hR (by simpa [Drift] using hπ)
  -- the two centres have the same potential
  have hcc : π (c 1) = π (c 0) := by
    have g10 : Gt (0 + 10) (c 0) (c 1) = 0 := by
      have := hG0 (0 + 10)
      rwa [L.c_add_ten 0, show (0 : ℤ) + 10 + 1 = 1 + 10 by ring, L.c_add_ten 1] at this
    have g0 : Gt 0 (c 0) (c 1) = 0 := by simpa using hG0 0
    have := hD 0 (c 0) (c 1) (by have := hR 0; simp only [zero_add] at this; rw [this]; norm_num)
    rw [g10] at this; simp only [cob, g0] at this; linarith
  have hcen : ∀ s, π (c s) = π (c 0) := fun s => by
    rcases L.c_cases 0 s with h | h <;> rw [h]; exact hcc
  -- nonzero rows
  have hnz : ∀ u, (∀ t, u ≠ c t) → (∃ s, xs Bt c u s ≠ 0) → π u = π (c 0) + 2 := by
    intro u hu ⟨s, hs⟩
    have := (L.drift_adj hR hG0 hD hu (t := s)).1 hs
    rw [hcen] at this; linarith
  refine (hD t).trans (fun i j hij => ?_)
  simp only [cob]
  have hi := L.isCen_iff t i
  have hj := L.isCen_iff t j
  have sk := L.skew t
  by_cases ci : IsCen c t i <;> by_cases cj : IsCen c t j <;> simp only [ci, cj, if_true, if_false]
  · have pi : π i = π (c 0) := by rcases ci with rfl | rfl <;> exact hcen _
    have pj : π j = π (c 0) := by rcases cj with rfl | rfl <;> exact hcen _
    linarith [pi, pj]
  · -- `i` centre, `j` exterior
    have hj' : ∀ s, j ≠ c s := L.ext_all (fun e => cj (Or.inl e)) (fun e => cj (Or.inr e))
    have := hnz j hj' (by
      rcases ci with rfl | rfl
      · exact ⟨t, by have := sk (c t) j; unfold xs; intro e; rw [e] at this; linarith⟩
      · exact ⟨t - 1, by
          have := L.second j t; intro e; rw [e] at this; rw [this] at hij; exact lt_irrefl _ hij⟩)
    have pi : π i = π (c 0) := by rcases ci with rfl | rfl <;> exact hcen _
    rw [pi, this]; ring
  · -- `i` exterior, `j` centre
    have hi' : ∀ s, i ≠ c s := L.ext_all (fun e => ci (Or.inl e)) (fun e => ci (Or.inr e))
    have := hnz i hi' (by
      rcases cj with rfl | rfl
      · exact ⟨t, by unfold xs; intro e; rw [e] at hij; exact lt_irrefl _ hij⟩
      · exact ⟨t - 1, by
          have h2 := L.second i t; have := sk (c (t + 1)) i; intro e; rw [e] at h2
          rw [h2] at this; rw [this] at hij; simp at hij⟩)
    have pj : π j = π (c 0) := by rcases cj with rfl | rfl <;> exact hcen _
    rw [pj, this]; ring
  · -- both exterior
    have hi' : ∀ s, i ≠ c s := L.ext_all (fun e => ci (Or.inl e)) (fun e => ci (Or.inr e))
    have hj' : ∀ s, j ≠ c s := L.ext_all (fun e => cj (Or.inl e)) (fun e => cj (Or.inr e))
    by_cases zi : ∀ s, xs Bt c i s = 0
    · have e := (L.zero_row_ten hi' zi j t).1 hij
      have := hD t i j hij; rw [e] at this; simp only [cob] at this; linarith
    by_cases zj : ∀ s, xs Bt c j s = 0
    · have e := (L.zero_row_ten hj' zj i t).2 hij
      have := hD t i j hij; rw [e] at this; simp only [cob] at this; linarith
    push Not at zi zj
    rw [hnz i hi' zi, hnz j hj' zj]; ring

omit hR hG0 in
lemma cen_ten (t : ℤ) (v : Fin n) : IsCen c (t + 10) v ↔ IsCen c t v := by
  rw [L.isCen_iff, L.isCen_iff]

omit hR hG0 in
lemma slot_ten (t : ℤ) (v : Fin n) (_ : IsCen c (t + 10) v) :
    slotOf c (t + 10) v = slotOf c t v + 10 := by
  unfold slotOf; rw [L.c_add_ten]; split_ifs <;> ring

/-- Every source ten positions further is the translate by `(10, 2)`. -/
lemma translate_ten (a₀ b₀ : ℤ) (σ : Src) (hσ : σ ≠ .pin) :
    Translate (lowS Bt Gt c a₀ b₀ σ) (lowS Bt Gt c a₀ b₀ (σ.sh 10)) 10 2 ∧
      Translate (upS Bt Gt c a₀ b₀ σ) (upS Bt Gt c a₀ b₀ (σ.sh 10)) 10 2 := by
  cases σ with
  | pin => exact absurd rfl hσ
  | edge t =>
    simp only [lowS, upS, Src.sh]
    rw [L.period_ten hR t, edgeCons_congr (L.gauge_ten hR hG0 t)]
    exact ⟨translate_cob_lows c _ (mem_edgeCons_cob _) (fun v => rfl) (L.cen_ten t) (L.slot_ten t),
      translate_cob_ups c _ (mem_edgeCons_cob _) (fun v => rfl) (L.cen_ten t) (L.slot_ten t)⟩
  | fin t =>
    simp only [lowS, upS, Src.sh]
    rw [L.period_ten hR t, endCons_congr (L.gauge_ten hR hG0 t)]
    exact ⟨translate_cob_lows c _ (mem_endCons_cob _) (fun v => rfl) (L.cen_ten t) (L.slot_ten t),
      translate_cob_ups c _ (mem_endCons_cob _) (fun v => rfl) (L.cen_ten t) (L.slot_ten t)⟩

lemma kok_ten (t : ℤ) : KOK Bt Gt c (t + 10) ↔ KOK Bt Gt c t := by
  unfold KOK
  rw [L.period_ten hR t, edgeCons_congr (L.gauge_ten hR hG0 t),
    endCons_congr (L.gauge_ten hR hG0 t),
    constOK_cob c _ (mem_edgeCons_cob _) (fun v => rfl) (L.cen_ten t),
    constOK_cob c _ (mem_endCons_cob _) (fun v => rfl) (L.cen_ten t)]

/-- **The window `[-20, 20]` decides the pair conditions for `r = 1`.** -/
theorem cond_of_condW_one (a₀ b₀ : ℤ) (hW : CondW Bt Gt c a₀ b₀ 20) : Cond Bt Gt c a₀ b₀ :=
  cond_of_window (lowS Bt Gt c a₀ b₀) (upS Bt Gt c a₀ b₀) (KOK Bt Gt c) (ρ := 10) (v := 2)
    (T := 0) (N := 20) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun σ x hx => slot_range Bt Gt c a₀ b₀ hx)
    (fun σ hσ _ => L.translate_ten hR hG0 a₀ b₀ σ hσ)
    (fun σ hσ _ => by
      have h1 := L.translate_ten hR hG0 a₀ b₀ (σ.sh (-10)) (Src.sh_ne_pin hσ _)
      rw [Src.sh_sh, neg_add_cancel, Src.sh_zero] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩)
    (fun t _ => L.kok_ten hR hG0 t)
    (fun t _ => by
      have := L.kok_ten hR hG0 (t - 10); rw [sub_add_cancel] at this; exact this.symm)
    hW.1 hW.2

end IsLine

end QuiverMutation.TLP
