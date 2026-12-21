import QuiverMutation.TLPRank4.TwoIndexZero

/-!
# Two-index words in arbitrary rank, X: central weight zero, short words suffice (TLP5, M1)

[P10-PROOF, "Computing the whole table…": "When r = 0 it suffices to test the empty word, the
single letters and the two orders of the distinct letters"]. With central weight `0` the constraints
of a position split into those of the first centre, of the second centre and constants
(`IsLine.ledge_next`, `IsLine.ledge_prev`: the second centre's constraints do not change when the
first one is mutated), and they repeat after four steps with heights `+1` (`ledge_four`,
`lend_four`). A slot function `phiZ` of period four (`+1`) built from realizations of the words
`[]`, `[c 0]`, `[c 1]`, `[c 0, c 1]` realizes every walk (**`IsLine.wsol_of_short`**).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The slot function of period four with increment one. -/
def phiZ (a₀ b₀ y z t : ℤ) : ℤ :=
  (if t % 4 = 0 then a₀ else if t % 4 = 1 then b₀ else if t % 4 = 2 then y else z) + t / 4

lemma phiZ_add_four (a₀ b₀ y z t : ℤ) : phiZ a₀ b₀ y z (t + 4) = phiZ a₀ b₀ y z t + 1 := by
  unfold phiZ
  rw [show (t + 4) % 4 = t % 4 by omega, show (t + 4) / 4 = t / 4 + 1 by omega]; ring

lemma phiZ_mod (a₀ b₀ y z t : ℤ) :
    phiZ a₀ b₀ y z t = phiZ a₀ b₀ y z (t % 4) + t / 4 := by
  unfold phiZ
  rw [show t % 4 % 4 = t % 4 by omega, show t % 4 / 4 = 0 by omega]; ring

lemma phiZ_vert {a₀ b₀ y z : ℤ} (hy : a₀ ≤ y ∧ y ≤ a₀ + 1) (hz : b₀ ≤ z ∧ z ≤ b₀ + 1) (t : ℤ) :
    0 ≤ phiZ a₀ b₀ y z (t + 2) - phiZ a₀ b₀ y z t ∧
      phiZ a₀ b₀ y z (t + 2) - phiZ a₀ b₀ y z t ≤ 1 := by
  unfold phiZ
  have h4 : 0 ≤ t % 4 ∧ t % 4 < 4 := ⟨Int.emod_nonneg t (by norm_num), Int.emod_lt_of_pos t (by norm_num)⟩
  have e : t = t % 4 + 4 * (t / 4) := by omega
  split_ifs <;> omega

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  (hR : ∀ t, Bt t (c t) (c (t + 1)) = 0)
include L hR

omit hR in
lemma cenH_four (t x y : ℤ) :
    cenH c (t + 4) (x + 1) (y + 1) + (fun v => if IsCen c t v then (-1 : ℤ) else 0) =
      cenH c t x y := by
  have c4 := L.c_add_four t
  have c5 : c (t + 4 + 1) = c (t + 1) := by rw [show t + 4 + 1 = t + 1 + 4 by ring, L.c_add_four]
  have hne := L.ne t
  funext v
  simp only [cenH, Pi.add_apply, IsCen, c4, c5]
  by_cases h1 : v = c t
  · subst h1; simp [Ne.symm hne]
  · by_cases h2 : v = c (t + 1)
    · subst h2; simp [hne]
    · simp [h1, h2]

lemma ledge_four (t x y : ℤ) : LEdge Bt Gt c (t + 4) (x + 1) (y + 1) ↔ LEdge Bt Gt c t x y := by
  unfold LEdge
  rw [L.period_four hR t, (L.gauge_four hR t).edgeOK_iff, edgeOK_cob, L.cenH_four]

lemma lend_four (t x y : ℤ) : LEnd Bt Gt c (t + 4) (x + 1) (y + 1) ↔ LEnd Bt Gt c t x y := by
  unfold LEnd
  rw [L.period_four hR t, (L.gauge_four hR t).endOK_iff, endOK_cob, L.cenH_four]

lemma ledge_shift (t x y k : ℤ) :
    LEdge Bt Gt c (t + 4 * k) (x + k) (y + k) ↔ LEdge Bt Gt c t x y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show t + 4 * ((i : ℤ) + 1) = t + 4 * i + 4 by ring, show x + ((i : ℤ) + 1) = x + i + 1 by ring,
      show y + ((i : ℤ) + 1) = y + i + 1 by ring, L.ledge_four hR, ih]
  | pred i ih =>
    have := L.ledge_four hR (t + 4 * (-(i : ℤ) - 1)) (x + (-(i : ℤ) - 1)) (y + (-(i : ℤ) - 1))
    rw [show t + 4 * (-(i : ℤ) - 1) + 4 = t + 4 * -(i : ℤ) by ring,
      show x + (-(i : ℤ) - 1) + 1 = x + -(i : ℤ) by ring,
      show y + (-(i : ℤ) - 1) + 1 = y + -(i : ℤ) by ring] at this
    exact this.symm.trans ih

lemma lend_shift (t x y k : ℤ) :
    LEnd Bt Gt c (t + 4 * k) (x + k) (y + k) ↔ LEnd Bt Gt c t x y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show t + 4 * ((i : ℤ) + 1) = t + 4 * i + 4 by ring, show x + ((i : ℤ) + 1) = x + i + 1 by ring,
      show y + ((i : ℤ) + 1) = y + i + 1 by ring, L.lend_four hR, ih]
  | pred i ih =>
    have := L.lend_four hR (t + 4 * (-(i : ℤ) - 1)) (x + (-(i : ℤ) - 1)) (y + (-(i : ℤ) - 1))
    rw [show t + 4 * (-(i : ℤ) - 1) + 4 = t + 4 * -(i : ℤ) by ring,
      show x + (-(i : ℤ) - 1) + 1 = x + -(i : ℤ) by ring,
      show y + (-(i : ℤ) - 1) + 1 = y + -(i : ℤ) by ring] at this
    exact this.symm.trans ih

/-- Arrows at the second centre are the same one step later, with the same degrees. -/
lemma second_arrow (t : ℤ) {j : Fin n} (hj : j ≠ c t) :
    (0 < Bt (t + 1) (c (t + 1)) j ↔ 0 < Bt t (c (t + 1)) j) ∧
      (0 < Bt (t + 1) j (c (t + 1)) ↔ 0 < Bt t j (c (t + 1))) ∧
      (0 < Bt t (c (t + 1)) j → Gt (t + 1) (c (t + 1)) j = Gt t (c (t + 1)) j) ∧
      (0 < Bt t j (c (t + 1)) → Gt (t + 1) j (c (t + 1)) = Gt t j (c (t + 1))) := by
  have e := L.other_entry hR t j
  have e' : Bt (t + 1) (c (t + 1)) j = Bt t (c (t + 1)) j := by
    have := L.skew (t + 1) j (c (t + 1)); have := L.skew t j (c (t + 1)); linarith
  have hne := L.ne t
  refine ⟨by rw [e'], by rw [e], fun h => ?_, fun h => ?_⟩
  · rw [L.gstep t _ _ (by rw [e']; exact h)]
    unfold fstep; rw [if_neg hne, if_neg hj, if_pos h]
  · rw [L.gstep t _ _ (by rw [e]; exact h)]
    unfold fstep; rw [if_neg hj, if_neg hne, if_pos h]

lemma no_central (t : ℤ) : ¬ 0 < Bt t (c t) (c (t + 1)) ∧ ¬ 0 < Bt t (c (t + 1)) (c t) := by
  have := L.skew t (c t) (c (t + 1)); rw [hR t] at this
  constructor <;> intro h
  · rw [hR t] at h; exact lt_irrefl _ h
  · linarith

/-- **Moving the second centre's height to the next position.** -/
lemma ledge_next {t x y y' z : ℤ} (h1 : LEdge Bt Gt c t x y)
    (h2 : LEdge Bt Gt c (t + 1) y' z) : LEdge Bt Gt c (t + 1) y z := by
  intro i j hij
  have c2 : c (t + 1 + 1) = c t := L.c_succ_succ t
  have same : ∀ v, v ≠ c (t + 1) → cenH c (t + 1) y z v = cenH c (t + 1) y' z v := by
    intro v hv; simp [cenH, hv]
  by_cases hi : i = c (t + 1)
  · subst hi
    have hj1 : j ≠ c (t + 1) := fun e => by
      rw [e] at hij; have := L.skew (t + 1) (c (t + 1)) (c (t + 1)); linarith
    have hj2 : j ≠ c t := fun e => by
      subst e; have := (L.no_central hR (t + 1)).1; rw [c2] at this; exact this hij
    obtain ⟨a1, -, a3, -⟩ := L.second_arrow hR t hj2
    have hij' := a1.1 hij
    have := h1 (c (t + 1)) j hij'
    rw [a3 hij']
    have v1 : cenH c (t + 1) y z (c (t + 1)) = y := by simp [cenH]
    have v2 : cenH c (t + 1) y z j = 0 := by simp [cenH, hj1, c2, hj2]
    have w1 : cenH c t x y (c (t + 1)) = y := by simp [cenH, L.ne t]
    have w2 : cenH c t x y j = 0 := by simp [cenH, hj1, hj2]
    rw [v1, v2]; rw [w1, w2] at this; exact this
  by_cases hj : j = c (t + 1)
  · subst hj
    have hi2 : i ≠ c t := fun e => by
      subst e; have := (L.no_central hR (t + 1)).2; rw [c2] at this; exact this hij
    obtain ⟨-, a2, -, a4⟩ := L.second_arrow hR t hi2
    have hij' := a2.1 hij
    have := h1 i (c (t + 1)) hij'
    rw [a4 hij']
    have v1 : cenH c (t + 1) y z (c (t + 1)) = y := by simp [cenH]
    have v2 : cenH c (t + 1) y z i = 0 := by simp [cenH, hi, c2, hi2]
    have w1 : cenH c t x y (c (t + 1)) = y := by simp [cenH, L.ne t]
    have w2 : cenH c t x y i = 0 := by simp [cenH, hi, hi2]
    rw [v1, v2]; rw [w1, w2] at this; exact this
  · rw [same i hi, same j hj]; exact h2 i j hij

/-- **Moving the second centre's height to the previous position.** -/
lemma ledge_prev {t x y y' z : ℤ} (h1 : LEdge Bt Gt c (t + 1) y z)
    (h2 : LEdge Bt Gt c t x y') : LEdge Bt Gt c t x y := by
  intro i j hij
  have c2 : c (t + 1 + 1) = c t := L.c_succ_succ t
  have same : ∀ v, v ≠ c (t + 1) → cenH c t x y v = cenH c t x y' v := by
    intro v hv; simp [cenH, hv]
  by_cases hi : i = c (t + 1)
  · subst hi
    have hj1 : j ≠ c (t + 1) := fun e => by
      rw [e] at hij; have := L.skew t (c (t + 1)) (c (t + 1)); linarith
    have hj2 : j ≠ c t := fun e => by subst e; exact (L.no_central hR t).2 hij
    obtain ⟨a1, -, a3, -⟩ := L.second_arrow hR t hj2
    have := h1 (c (t + 1)) j (a1.2 hij)
    rw [a3 hij] at this
    have v1 : cenH c (t + 1) y z (c (t + 1)) = y := by simp [cenH]
    have v2 : cenH c (t + 1) y z j = 0 := by simp [cenH, hj1, c2, hj2]
    have w1 : cenH c t x y (c (t + 1)) = y := by simp [cenH, L.ne t]
    have w2 : cenH c t x y j = 0 := by simp [cenH, hj1, hj2]
    rw [w1, w2]; rw [v1, v2] at this; exact this
  by_cases hj : j = c (t + 1)
  · subst hj
    have hi2 : i ≠ c t := fun e => by subst e; exact (L.no_central hR t).1 hij
    obtain ⟨-, a2, -, a4⟩ := L.second_arrow hR t hi2
    have := h1 i (c (t + 1)) (a2.2 hij)
    rw [a4 hij] at this
    have v1 : cenH c (t + 1) y z (c (t + 1)) = y := by simp [cenH]
    have v2 : cenH c (t + 1) y z i = 0 := by simp [cenH, hi, c2, hi2]
    have w1 : cenH c t x y (c (t + 1)) = y := by simp [cenH, L.ne t]
    have w2 : cenH c t x y i = 0 := by simp [cenH, hi, hi2]
    rw [w1, w2]; rw [v1, v2] at this; exact this
  · rw [same i hi, same j hj]; exact h2 i j hij

/-- Realization by `phiZ` from the four positions of one period. -/
lemma wsol_of_phiZ {a₀ b₀ y z : ℤ} (hy : a₀ ≤ y ∧ y ≤ a₀ + 1) (hz : b₀ ≤ z ∧ z ≤ b₀ + 1)
    (E0 : LEdge Bt Gt c 0 a₀ b₀) (E1 : LEdge Bt Gt c 1 b₀ y) (E2 : LEdge Bt Gt c 2 y z)
    (E3 : LEdge Bt Gt c 3 z (a₀ + 1)) (w : List (Fin n))
    (hN : LEnd Bt Gt c (wend c 0 w % 4) (phiZ a₀ b₀ y z (wend c 0 w % 4))
      (phiZ a₀ b₀ y z (wend c 0 w % 4 + 1))) :
    WSol Bt Gt c 0 a₀ b₀ w := by
  set φ := phiZ a₀ b₀ y z with hφ
  have per : ∀ t, φ t = φ (t % 4) + t / 4 := fun t => phiZ_mod a₀ b₀ y z t
  have per1 : ∀ t, φ (t + 1) = φ (t % 4 + 1) + t / 4 := by
    intro t
    rw [per (t + 1), per (t % 4 + 1)]
    have h4 : 0 ≤ t % 4 ∧ t % 4 < 4 := ⟨Int.emod_nonneg t (by norm_num),
      Int.emod_lt_of_pos t (by norm_num)⟩
    rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h
    · rw [h, show (t + 1) % 4 = 1 by omega, show (t + 1) / 4 = t / 4 by omega]; simp
    · rw [h, show (t + 1) % 4 = 2 by omega, show (t + 1) / 4 = t / 4 by omega]; simp
    · rw [h, show (t + 1) % 4 = 3 by omega, show (t + 1) / 4 = t / 4 by omega]; simp
    · rw [h, show (t + 1) % 4 = 0 by omega, show (t + 1) / 4 = t / 4 + 1 by omega]
      simp only [hφ, phiZ]; norm_num; ring
  have base : ∀ m, 0 ≤ m → m < 4 → LEdge Bt Gt c m (φ m) (φ (m + 1)) := by
    intro m h0 h4
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
    · simpa [hφ, phiZ] using E0
    · simpa [hφ, phiZ] using E1
    · simpa [hφ, phiZ] using E2
    · have e4 : φ (3 + 1) = a₀ + 1 := by simp [hφ, phiZ]
      rw [e4]; simpa [hφ, phiZ] using E3
  have hE : ∀ t, LEdge Bt Gt c t (φ t) (φ (t + 1)) := by
    intro t
    have := (L.ledge_shift hR (t % 4) (φ (t % 4)) (φ (t % 4 + 1)) (t / 4)).2
      (base _ (Int.emod_nonneg t (by norm_num)) (Int.emod_lt_of_pos t (by norm_num)))
    rwa [show t % 4 + 4 * (t / 4) = t by omega, ← per, ← per1] at this
  obtain ⟨Lo, Ro, hin⟩ := exists_WIn c w 0
  have key := wsol_of_fun Bt Gt c φ (L := Lo) (R := Ro) (q := wend c 0 w)
    (fun t _ _ => hE t) (fun t _ _ => phiZ_vert hy hz t)
    (by
      have := (L.lend_shift hR (wend c 0 w % 4) _ _ (wend c 0 w / 4)).2 hN
      rwa [show wend c 0 w % 4 + 4 * (wend c 0 w / 4) = wend c 0 w by omega, ← per,
        ← per1] at this)
    w 0 hin rfl
  have e0 : φ 0 = a₀ := by simp [hφ, phiZ]
  have e1 : φ (0 + 1) = b₀ := by simp [hφ, phiZ]
  rwa [e0, e1] at key

/-- **For central weight `0` the words `[]`, `[c 0]`, `[c 1]`, `[c 0, c 1]` suffice.** -/
theorem wsol_of_short {a₀ b₀ : ℤ} (T0 : WSol Bt Gt c 0 a₀ b₀ []) (T1 : WSol Bt Gt c 0 a₀ b₀ [c 0])
    (T2 : WSol Bt Gt c 0 a₀ b₀ [c 1]) (T3 : WSol Bt Gt c 0 a₀ b₀ [c 0, c 1])
    (w : List (Fin n)) : WSol Bt Gt c 0 a₀ b₀ w := by
  have hne : c 1 ≠ c 0 := by simpa using L.ne 0
  obtain ⟨E0, N0⟩ := T0
  obtain ⟨-, T1⟩ := T1
  rw [if_pos rfl] at T1
  obtain ⟨y₁, hy₁, hy₁', E1, N1⟩ := T1
  obtain ⟨-, T2⟩ := T2
  rw [if_neg hne] at T2
  obtain ⟨x₂, hx₂, hx₂', E2m, N2m⟩ := T2
  obtain ⟨-, T3⟩ := T3
  rw [if_pos rfl] at T3
  obtain ⟨y₃, hy₃, hy₃', E1', T3⟩ := T3
  rw [if_pos (by simp)] at T3
  obtain ⟨z₃, hz₃, hz₃', E2', N2'⟩ := T3
  simp only [zero_add] at E1 N1 E1'
  simp only [zero_sub] at E2m N2m
  norm_num at E2' N2'
  -- the fourth position from the backward letter
  have E3 : LEdge Bt Gt c 3 (x₂ + 1) (a₀ + 1) := by
    have := (L.ledge_four hR (-1) x₂ a₀).2 E2m; norm_num at this; exact this
  have N3 : LEnd Bt Gt c 3 (x₂ + 1) (a₀ + 1) := by
    have := (L.lend_four hR (-1) x₂ a₀).2 N2m; norm_num at this; exact this
  have h4 : 0 ≤ wend c 0 w % 4 ∧ wend c 0 w % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  by_cases hq : wend c 0 w % 4 = 2
  · have E3' : LEdge Bt Gt c 3 z₃ (a₀ + 1) := by
      have := L.ledge_next hR (t := 2) E2' (by norm_num; exact E3); norm_num at this; exact this
    refine L.wsol_of_phiZ hR ⟨hy₃, hy₃'⟩ ⟨hz₃, hz₃'⟩ E0 E1' E2' E3' w ?_
    rw [hq]; simpa [phiZ] using N2'
  · have E2a : LEdge Bt Gt c 2 y₁ z₃ := by
      have := L.ledge_next hR (t := 1) E1 (by norm_num; exact E2'); norm_num at this; exact this
    have E2 : LEdge Bt Gt c 2 y₁ (x₂ + 1) :=
      L.ledge_prev hR (t := 2) (by norm_num; exact E3) E2a
    refine L.wsol_of_phiZ hR ⟨hy₁, hy₁'⟩ ⟨by linarith, by linarith⟩ E0 E1 E2 E3 w ?_
    rcases (show wend c 0 w % 4 = 0 ∨ wend c 0 w % 4 = 1 ∨ wend c 0 w % 4 = 3 by omega)
      with h | h | h <;> rw [h]
    · simpa [phiZ] using N0
    · simpa [phiZ] using N1
    · norm_num [phiZ]; exact N3

end IsLine

end QuiverMutation.TLP
