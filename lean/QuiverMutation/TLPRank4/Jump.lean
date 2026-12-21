import QuiverMutation.TLPRank4.Decide

/-!
# The affine jump along a line of central weight two (TLP4, milestone M4)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank": "For `r = 2` the positive
recurrence is affine. … To skip `l` steps add `l(x - p)` to both members of every pair."]

Along a line (`IsLine`) with central weight `2` and central formal degree `0`, while every exterior
row is zero or positive, two steps act on the matrix by the affine map `jumpM _ _ _ 1`: for an
exterior vertex `u` with `q = M u c` and `p = M c' u` (`c, c'` the two centres), the new entries are
`q + 2(q - p)` and `p + 2(q - p)`; all other entries, the sign pattern and the formal degrees on the
arrows are unchanged (`IsLine.two_step`). Hence `2k` steps are one jump `jumpM _ _ _ k`
(`IsLine.jump`), forwards and backwards (`IsLine.jump_back`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- **The jump of `2k` steps** (central weight two): for exterior `i` (not a centre), with
`q = M i c`, `p = M c' i`, the entries `M i c`, `M c' i` become `q + 2k(q - p)`, `p + 2k(q - p)`
(and the skew entries accordingly). -/
def jumpM (M : Mat n) (c c' : Fin n) (k : ℤ) : Mat n := fun i j =>
  if i = c ∨ i = c' then
    (if j = c ∨ j = c' then M i j
     else if i = c then -(M j c + 2 * k * (M j c - M c' j))
     else M c' j + 2 * k * (M j c - M c' j))
  else if j = c then M i c + 2 * k * (M i c - M c' i)
  else if j = c' then -(M c' i + 2 * k * (M i c - M c' i))
  else M i j

section JumpM

variable (M : Mat n) {c c' : Fin n} (k : ℤ)

lemma jumpM_ext_c {i : Fin n} (h1 : i ≠ c) (h2 : i ≠ c') :
    jumpM M c c' k i c = M i c + 2 * k * (M i c - M c' i) := by
  simp [jumpM, h1, h2]

lemma jumpM_c'_ext (hcc : c ≠ c') {j : Fin n} (h1 : j ≠ c) (h2 : j ≠ c') :
    jumpM M c c' k c' j = M c' j + 2 * k * (M j c - M c' j) := by
  simp [jumpM, h1, h2, Ne.symm hcc]

lemma jumpM_c_ext {j : Fin n} (h1 : j ≠ c) (h2 : j ≠ c') :
    jumpM M c c' k c j = -(M j c + 2 * k * (M j c - M c' j)) := by
  simp [jumpM, h1, h2]

lemma jumpM_ext_c' (hcc : c ≠ c') {i : Fin n} (h1 : i ≠ c) (h2 : i ≠ c') :
    jumpM M c c' k i c' = -(M c' i + 2 * k * (M i c - M c' i)) := by
  simp [jumpM, h1, h2, Ne.symm hcc]

lemma jumpM_ext_ext {i j : Fin n} (h1 : i ≠ c) (h2 : i ≠ c') (h3 : j ≠ c) (h4 : j ≠ c') :
    jumpM M c c' k i j = M i j := by
  simp [jumpM, h1, h2, h3, h4]

lemma jumpM_cen {i j : Fin n} (hi : i = c ∨ i = c') (hj : j = c ∨ j = c') :
    jumpM M c c' k i j = M i j := by
  simp [jumpM, hi, hj]

end JumpM

lemma jumpM_jumpM (M : Mat n) {c c' : Fin n} (hcc : c ≠ c') (a b : ℤ) :
    jumpM (jumpM M c c' a) c c' b = jumpM M c c' (a + b) := by
  funext i j
  by_cases hi : i = c ∨ i = c'
  · by_cases hj : j = c ∨ j = c'
    · rw [jumpM_cen _ _ hi hj, jumpM_cen _ _ hi hj, jumpM_cen _ _ hi hj]
    · push Not at hj
      rcases hi with h | h <;> rw [h]
      · rw [jumpM_c_ext _ _ hj.1 hj.2, jumpM_c_ext _ _ hj.1 hj.2, jumpM_ext_c _ _ hj.1 hj.2,
          jumpM_c'_ext _ _ hcc hj.1 hj.2]
        ring
      · rw [jumpM_c'_ext _ _ hcc hj.1 hj.2, jumpM_c'_ext _ _ hcc hj.1 hj.2,
          jumpM_ext_c _ _ hj.1 hj.2, jumpM_c'_ext _ _ hcc hj.1 hj.2]
        ring
  · push Not at hi
    by_cases hj1 : j = c
    · rw [hj1, jumpM_ext_c _ _ hi.1 hi.2, jumpM_ext_c _ _ hi.1 hi.2, jumpM_ext_c _ _ hi.1 hi.2,
        jumpM_c'_ext _ _ hcc hi.1 hi.2]
      ring
    · by_cases hj2 : j = c'
      · rw [hj2, jumpM_ext_c' _ _ hcc hi.1 hi.2, jumpM_ext_c' _ _ hcc hi.1 hi.2,
          jumpM_ext_c _ _ hi.1 hi.2, jumpM_c'_ext _ _ hcc hi.1 hi.2]
        ring
      · rw [jumpM_ext_ext _ _ hi.1 hi.2 hj1 hj2, jumpM_ext_ext _ _ hi.1 hi.2 hj1 hj2,
          jumpM_ext_ext _ _ hi.1 hi.2 hj1 hj2]

lemma jumpM_zero {M : Mat n} (hM : IsSkew M) {c c' : Fin n} (hcc : c ≠ c') :
    jumpM M c c' 0 = M := by
  funext i j
  by_cases hi : i = c ∨ i = c'
  · by_cases hj : j = c ∨ j = c'
    · exact jumpM_cen _ _ hi hj
    · push Not at hj
      rcases hi with h | h <;> rw [h]
      · rw [jumpM_c_ext _ _ hj.1 hj.2, hM c j]; ring
      · rw [jumpM_c'_ext _ _ hcc hj.1 hj.2]; ring
  · push Not at hi
    by_cases hj1 : j = c
    · rw [hj1, jumpM_ext_c _ _ hi.1 hi.2]; ring
    · by_cases hj2 : j = c'
      · rw [hj2, jumpM_ext_c' _ _ hcc hi.1 hi.2, hM c' i]; ring
      · exact jumpM_ext_ext _ _ hi.1 hi.2 hj1 hj2

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

lemma c_add_two_mul (t : ℤ) : ∀ k : ℕ, c (t + 2 * k) = c t
  | 0 => by simp
  | k + 1 => by
    have := L.alt (t + 2 * k)
    rw [show t + 2 * ((k + 1 : ℕ) : ℤ) = t + 2 * k + 2 by push_cast; ring, this]
    exact c_add_two_mul t k

lemma c_cases (s t : ℤ) : c t = c s ∨ c t = c (s + 1) := by
  have h2 : ∀ m : ℤ, c (s + 2 * m) = c s := by
    intro m
    rcases le_or_gt 0 m with h | h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact L.c_add_two_mul s k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have := L.c_add_two_mul (s + 2 * m) k
      rw [show s + 2 * m + 2 * (k : ℤ) = s by omega] at this
      exact this.symm
  obtain ⟨m, hm | hm⟩ : ∃ m, t - s = 2 * m ∨ t - s = 2 * m + 1 := by
    rcases Int.even_or_odd' (t - s) with ⟨m, h | h⟩
    · exact ⟨m, Or.inl (by omega)⟩
    · exact ⟨m, Or.inr (by omega)⟩
  · left; rw [show t = s + 2 * m by omega]; exact h2 m
  · right
    have := L.c_add_two_mul (s + 1) 0
    rw [show t = s + 2 * m + 1 by omega]
    have h3 := h2 m
    rcases le_or_gt 0 m with h | h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have := L.c_add_two_mul (s + 1) k
      rwa [show s + 1 + 2 * (k : ℤ) = s + 2 * k + 1 by ring] at this
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have := L.c_add_two_mul (s + 2 * m + 1) k
      rw [show s + 2 * m + 1 + 2 * (k : ℤ) = s + 1 by omega] at this
      exact this.symm

lemma ext_all {u : Fin n} {s : ℤ} (h1 : u ≠ c s) (h2 : u ≠ c (s + 1)) : ∀ t, u ≠ c t := by
  intro t
  rcases L.c_cases s t with h | h <;> rw [h] <;> assumption

variable (hR : ∀ t, Bt t (c t) (c (t + 1)) = 2) (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0)
include hR hG0

/-- **Two steps of weight two in the positive regime** are the jump `jumpM _ _ _ 1`; they keep the
sign pattern and the formal degrees on the arrows. -/
theorem two_step {s : ℤ} (hrow : ∀ u, u ≠ c s → u ≠ c (s + 1) →
    (∀ j, xs Bt c u j = 0) ∨ (∀ j, s - 1 ≤ j → j ≤ s + 2 → 0 < xs Bt c u j)) :
    Bt (s + 2) = jumpM (Bt s) (c s) (c (s + 1)) 1 ∧
    (∀ i j, 0 < Bt (s + 2) i j ↔ 0 < Bt s i j) ∧
    (∀ i j, 0 < Bt s i j → Gt (s + 2) i j = Gt s i j) := by
  have hc2 : c (s + 2) = c s := L.alt s
  have hc3 : c (s + 2 + 1) = c (s + 1) := by
    have := L.alt (s + 1); rwa [show s + 1 + 2 = s + 2 + 1 by ring] at this
  have hc1 : c (s + 1 + 1) = c s := L.c_succ_succ s
  have hne : c s ≠ c (s + 1) := (L.ne s).symm
  -- values of an exterior row
  have val : ∀ u, u ≠ c s → u ≠ c (s + 1) →
      xs Bt c u (s + 2) = xs Bt c u s + 2 * (xs Bt c u s - xs Bt c u (s - 1)) ∧
      xs Bt c u (s + 1) = xs Bt c u (s - 1) + 2 * (xs Bt c u s - xs Bt c u (s - 1)) ∧
      0 ≤ xs Bt c u s ∧ 0 ≤ xs Bt c u (s + 1) ∧
      ((xs Bt c u (s - 1) = 0 ∧ xs Bt c u s = 0 ∧ xs Bt c u (s + 1) = 0 ∧ xs Bt c u (s + 2) = 0) ∨
       (0 < xs Bt c u (s - 1) ∧ 0 < xs Bt c u s ∧ 0 < xs Bt c u (s + 1) ∧
        0 < xs Bt c u (s + 2))) := by
    intro u h1 h2
    rcases hrow u h1 h2 with hz | hp
    · simp only [hz]; norm_num
    · have rs := L.recSeq hR (L.ext_all h1 h2) (by norm_num)
      have e1 := rs s
      have e2 := rs (s + 1)
      rw [show s + 1 + 1 = s + 2 by ring, add_sub_cancel_right] at e2
      have p0 := hp (s - 1) le_rfl (by omega)
      have p1 := hp s (by omega) (by omega)
      have p2 := hp (s + 1) (by omega) (by omega)
      have p3 := hp (s + 2) (by omega) le_rfl
      rw [pos_of_nonneg p1.le] at e1
      rw [pos_of_nonneg p2.le] at e2
      refine ⟨by rw [e2, e1]; ring, by rw [e1]; ring, p1.le, p2.le, Or.inr ⟨p0, p1, p2, p3⟩⟩
  -- entries
  have eA : ∀ u t, Bt t u (c t) = xs Bt c u t := fun _ _ => rfl
  have e_ext_c : ∀ u, Bt (s + 2) u (c s) = xs Bt c u (s + 2) := fun u => by rw [← hc2]; rfl
  have e_c'_ext : ∀ u, Bt (s + 2) (c (s + 1)) u = xs Bt c u (s + 1) := fun u => by
    rw [← hc3, L.second]; ring_nf
  have e0_c'_ext : ∀ u, Bt s (c (s + 1)) u = xs Bt c u (s - 1) := fun u => L.second u s
  have ee : ∀ i j, i ≠ c s → i ≠ c (s + 1) → j ≠ c s → j ≠ c (s + 1) →
      Bt (s + 2) i j = Bt s i j := by
    intro i j hi1 hi2 hj1 hj2
    obtain ⟨-, -, a0, a1, -⟩ := val i hi1 hi2
    obtain ⟨-, -, b0, b1, -⟩ := val j hj1 hj2
    have st1 : Bt (s + 1) i j = Bt s i j := by
      rw [L.step s]
      have sk := L.skew s j (c s)
      simp only [mutate, hi1, hj1, or_self, if_false]
      have : pos (Bt s (c s) j) = 0 := pos_of_nonpos (by rw [L.skew s j (c s)] at *; unfold xs at b0; linarith)
      have h2 : pos (-Bt s i (c s)) = 0 := pos_of_nonpos (by unfold xs at a0; linarith)
      rw [this, h2]; ring
    rw [show s + 2 = s + 1 + 1 by ring, L.step (s + 1)]
    have hi1' : i ≠ c (s + 1) := hi2
    simp only [mutate, hi1', hj2, or_self, if_false]
    have b1' : 0 ≤ Bt (s + 1) j (c (s + 1)) := b1
    have a1' : 0 ≤ Bt (s + 1) i (c (s + 1)) := a1
    have : pos (Bt (s + 1) (c (s + 1)) j) = 0 :=
      pos_of_nonpos (by rw [L.skew (s + 1) j (c (s + 1))]; linarith)
    have h2 : pos (-Bt (s + 1) i (c (s + 1))) = 0 := pos_of_nonpos (by linarith)
    rw [this, h2, st1]; ring
  -- the four central entries
  have cen : ∀ i j, (i = c s ∨ i = c (s + 1)) → (j = c s ∨ j = c (s + 1)) →
      Bt (s + 2) i j = Bt s i j := by
    have d1 : ∀ t v, Bt t v v = 0 := fun t v => by have := L.skew t v v; omega
    have k1 : Bt (s + 2) (c s) (c (s + 1)) = Bt s (c s) (c (s + 1)) := by
      have := hR (s + 2); rw [hc2, hc3] at this; rw [this, hR s]
    have k2 : Bt (s + 2) (c (s + 1)) (c s) = Bt s (c (s + 1)) (c s) := by
      rw [L.skew (s + 2) (c s) (c (s + 1)), L.skew s (c s) (c (s + 1)), k1]
    rintro i j (rfl | rfl) (rfl | rfl)
    · rw [d1, d1]
    · exact k1
    · exact k2
    · rw [d1, d1]
  have hmat : Bt (s + 2) = jumpM (Bt s) (c s) (c (s + 1)) 1 := by
    funext i j
    by_cases hi : i = c s ∨ i = c (s + 1)
    · by_cases hj : j = c s ∨ j = c (s + 1)
      · rw [jumpM_cen _ _ hi hj]; exact cen i j hi hj
      · push Not at hj
        obtain ⟨v1, v2, -⟩ := val j hj.1 hj.2
        rcases hi with h | h <;> rw [h]
        · rw [jumpM_c_ext _ _ hj.1 hj.2, L.skew (s + 2) j (c s), e_ext_c, v1, eA, e0_c'_ext]; ring
        · rw [jumpM_c'_ext _ _ hne hj.1 hj.2, e_c'_ext, v2, eA, e0_c'_ext]; ring
    · push Not at hi
      obtain ⟨v1, v2, -⟩ := val i hi.1 hi.2
      by_cases hj1 : j = c s
      · rw [hj1, jumpM_ext_c _ _ hi.1 hi.2, e_ext_c, v1, eA, e0_c'_ext]; ring
      · by_cases hj2 : j = c (s + 1)
        · rw [hj2, jumpM_ext_c' _ _ hne hi.1 hi.2, L.skew (s + 2) (c (s + 1)) i, e_c'_ext, v2, eA,
            e0_c'_ext]; ring
        · rw [jumpM_ext_ext _ _ hi.1 hi.2 hj1 hj2]; exact ee i j hi.1 hi.2 hj1 hj2
  refine ⟨hmat, ?_, ?_⟩
  · -- signs
    intro i j
    by_cases hi : i = c s ∨ i = c (s + 1)
    · by_cases hj : j = c s ∨ j = c (s + 1)
      · rw [cen i j hi hj]
      · push Not at hj
        obtain ⟨-, -, -, -, hz | hp⟩ := val j hj.1 hj.2
        · rcases hi with h | h <;> rw [h]
          · rw [L.skew (s + 2) j (c s), L.skew s j (c s), e_ext_c, eA, hz.2.2.2, hz.2.1]
          · rw [e_c'_ext, e0_c'_ext, hz.1, hz.2.2.1]
        · rcases hi with h | h <;> rw [h]
          · rw [L.skew (s + 2) j (c s), L.skew s j (c s), e_ext_c, eA]
            constructor <;> intro _ <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
          · rw [e_c'_ext, e0_c'_ext]
            constructor <;> intro _ <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    · push Not at hi
      by_cases hj : j = c s ∨ j = c (s + 1)
      · obtain ⟨-, -, -, -, hz | hp⟩ := val i hi.1 hi.2
        · rcases hj with h | h <;> rw [h]
          · rw [e_ext_c, eA, hz.2.2.2, hz.2.1]
          · rw [L.skew (s + 2) (c (s + 1)) i, L.skew s (c (s + 1)) i, e_c'_ext, e0_c'_ext, hz.1,
              hz.2.2.1]
        · rcases hj with h | h <;> rw [h]
          · rw [e_ext_c, eA]
            constructor <;> intro _ <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
          · rw [L.skew (s + 2) (c (s + 1)) i, L.skew s (c (s + 1)) i, e_c'_ext, e0_c'_ext]
            constructor <;> intro _ <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      · push Not at hj
        rw [ee i j hi.1 hi.2 hj.1 hj.2]
  · -- formal degrees on the arrows
    intro i j hij
    have hr : (0 : ℤ) < 2 := by norm_num
    by_cases hi : i = c s ∨ i = c (s + 1)
    · by_cases hj : j = c s ∨ j = c (s + 1)
      · rcases hi with h1 | h1 <;> rcases hj with h2 | h2 <;> rw [h1, h2] at hij ⊢
        · have := L.skew s (c s) (c s); omega
        · have := hG0 (s + 2); rw [hc2, hc3] at this; rw [this, hG0 s]
        · have := L.skew s (c s) (c (s + 1)); rw [hR s] at this; omega
        · have := L.skew s (c (s + 1)) (c (s + 1)); omega
      · push Not at hj
        rcases hi with h | h <;> rw [h] at hij ⊢
        · exfalso
          obtain ⟨-, -, a0, -⟩ := val j hj.1 hj.2
          have := L.skew s j (c s); unfold xs at a0; linarith
        · -- the arrow `c (s+1) → j`
          have hu := L.ext_all hj.1 hj.2
          obtain ⟨-, -, -, -, hz | hp⟩ := val j hj.1 hj.2
          · rw [e0_c'_ext, hz.1] at hij; exact absurd hij (lt_irrefl 0)
          obtain ⟨p0, p1, p2, p3⟩ := hp
          have l1 := L.lam_of_prev hR hu hr hG0 (s := s + 1) (by rw [show s + 1 - 2 = s - 1 by ring]; exact p0.ne')
          have l3 := L.lam_of_prev hR hu hr hG0 (s := s + 2 + 1) (by rw [show s + 2 + 1 - 2 = s + 1 by ring]; exact p2.ne')
          have inc : ∀ σ, (xs Bt c j σ ≠ 0) → Inc Bt c j σ := fun σ h => Or.inl h
          have m1 := L.lam_succ hR hu hr hG0 (σ := s + 1) (inc _ p2.ne') (inc _ (by rw [show s + 1 + 1 = s + 2 by ring]; exact p3.ne'))
          have m2 := L.lam_succ hR hu hr hG0 (σ := s + 2) (inc _ p3.ne')
            (Or.inr (by rw [show s + 2 + 1 - 2 = s + 1 by ring]; exact p2.ne'))
          rw [if_neg (fun h => by rw [show s + 1 - 1 = s by ring] at h; exact absurd h.1 (not_lt.2 p1.le))] at m1
          rw [if_neg (fun h => by rw [show s + 2 - 1 = s + 1 by ring] at h; exact absurd h.1 (not_lt.2 p2.le))] at m2
          rw [show s + 1 + 1 = s + 2 by ring] at m1
          rw [show s + 2 + 1 - 1 = s + 2 by ring] at l3
          rw [show s + 1 - 1 = s by ring] at l1
          unfold kap' cost at l1 l3
          rw [if_neg (by rw [L.skew s (c (s + 1)) j, e0_c'_ext]; linarith)] at l1
          rw [hc3, if_neg (by rw [L.skew (s + 2) (c (s + 1)) j, e_c'_ext]; linarith)] at l3
          linarith
    · push Not at hi
      by_cases hj1 : j = c s
      · -- the arrow `i → c s`
        rw [hj1] at hij ⊢
        have hu := L.ext_all hi.1 hi.2
        obtain ⟨-, -, -, -, hz | hp⟩ := val i hi.1 hi.2
        · rw [eA, hz.2.1] at hij; exact absurd hij (lt_irrefl 0)
        obtain ⟨p0, p1, p2, p3⟩ := hp
        have l0 := L.lam_of_ne hR hu hr hG0 (s := s) p1.ne'
        have l2 := L.lam_of_ne hR hu hr hG0 (s := s + 2) p3.ne'
        have inc : ∀ σ, (xs Bt c i σ ≠ 0) → Inc Bt c i σ := fun σ h => Or.inl h
        have m1 := L.lam_succ hR hu hr hG0 (σ := s) (inc _ p1.ne') (inc _ p2.ne')
        have m2 := L.lam_succ hR hu hr hG0 (σ := s + 1) (inc _ p2.ne')
          (inc _ (by rw [show s + 1 + 1 = s + 2 by ring]; exact p3.ne'))
        rw [if_neg (fun h => absurd h.1 (not_lt.2 p0.le))] at m1
        rw [if_neg (fun h => by rw [show s + 1 - 1 = s by ring] at h; exact absurd h.1 (not_lt.2 p1.le))] at m2
        rw [show s + 1 + 1 = s + 2 by ring] at m2
        unfold kap cost at l0 l2
        rw [if_pos (show 0 < Bt s i (c s) from p1)] at l0
        rw [hc2, if_pos (by rw [e_ext_c]; exact p3)] at l2
        linarith
      · by_cases hj2 : j = c (s + 1)
        · exfalso
          rw [hj2] at hij
          obtain ⟨-, -, -, -, hz | hp⟩ := val i hi.1 hi.2
          · rw [L.skew s (c (s + 1)) i, e0_c'_ext, hz.1] at hij; simp at hij
          · rw [L.skew s (c (s + 1)) i, e0_c'_ext] at hij; linarith [hp.1]
        · -- exterior–exterior arrows
          have hij2 : 0 < Bt (s + 2) i j := by rw [ee i j hi.1 hi.2 hj1 hj2]; exact hij
          have hij1 : 0 < Bt (s + 1) i j := by
            rw [L.step s]
            simp only [mutate, hi.1, hj1, or_self, if_false]
            obtain ⟨-, -, a0, -⟩ := val i hi.1 hi.2
            obtain ⟨-, -, b0, -⟩ := val j hj1 hj2
            have : pos (Bt s (c s) j) = 0 :=
              pos_of_nonpos (by rw [L.skew s j (c s)]; unfold xs at b0; linarith)
            have h2 : pos (-Bt s i (c s)) = 0 := pos_of_nonpos (by unfold xs at a0; linarith)
            rw [this, h2]; linarith
          have g2 := L.gstep (s + 1) i j (by rwa [show s + 1 + 1 = s + 2 by ring])
          have g1 := L.gstep s i j hij1
          rw [show s + 1 + 1 = s + 2 by ring] at g2
          unfold fstep at g1 g2
          rw [if_neg hi.2, if_neg hj2, if_pos hij1] at g2
          rw [if_neg hi.1, if_neg hj1, if_pos hij] at g1
          rw [g2, g1]

/-- **The jump of `2k` steps forwards.** -/
theorem jump {t : ℤ} : ∀ k : ℕ, (∀ u, u ≠ c t → u ≠ c (t + 1) →
    (∀ j, xs Bt c u j = 0) ∨ (∀ j, t - 1 ≤ j → j ≤ t + 2 * k → 0 < xs Bt c u j)) →
    Bt (t + 2 * k) = jumpM (Bt t) (c t) (c (t + 1)) k ∧
    (∀ i j, 0 < Bt (t + 2 * k) i j ↔ 0 < Bt t i j) ∧
    (∀ i j, 0 < Bt t i j → Gt (t + 2 * k) i j = Gt t i j)
  | 0, _ => by
    refine ⟨?_, fun _ _ => by simp, fun _ _ _ => by simp⟩
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact (jumpM_zero (L.skew t) (L.ne t).symm).symm
  | k + 1, hrow => by
    obtain ⟨h1, h2, h3⟩ := jump k (fun u hu1 hu2 => (hrow u hu1 hu2).imp id
      (fun h j hj1 hj2 => h j hj1 (by push_cast; omega)))
    have ec : c (t + 2 * k) = c t := L.c_add_two_mul t k
    have ec' : c (t + 2 * k + 1) = c (t + 1) := by
      have := L.c_add_two_mul (t + 1) k
      rwa [show t + 1 + 2 * (k : ℤ) = t + 2 * k + 1 by ring] at this
    obtain ⟨s1, s2, s3⟩ := L.two_step hR hG0 (s := t + 2 * k) (fun u hu1 hu2 => by
      rw [ec] at hu1; rw [ec'] at hu2
      exact (hrow u hu1 hu2).imp id (fun h j hj1 hj2 => h j (by omega) (by push_cast; omega)))
    rw [show t + 2 * ((k + 1 : ℕ) : ℤ) = t + 2 * k + 2 by push_cast; ring]
    refine ⟨?_, fun i j => (s2 i j).trans (h2 i j), fun i j hij => ?_⟩
    · rw [s1, ec, ec', h1, jumpM_jumpM _ (L.ne t).symm]; push_cast; ring_nf
    · rw [s3 i j ((h2 i j).2 hij), h3 i j hij]

/-- **The jump of `2k` steps backwards.** -/
theorem jump_back {t : ℤ} (k : ℕ) (hrow : ∀ u, u ≠ c t → u ≠ c (t + 1) →
    (∀ j, xs Bt c u j = 0) ∨ (∀ j, t - 2 * k - 1 ≤ j → j ≤ t → 0 < xs Bt c u j)) :
    Bt (t - 2 * k) = jumpM (Bt t) (c t) (c (t + 1)) (-k) ∧
    (∀ i j, 0 < Bt (t - 2 * k) i j ↔ 0 < Bt t i j) ∧
    (∀ i j, 0 < Bt t i j → Gt (t - 2 * k) i j = Gt t i j) := by
  have ec : c (t - 2 * k) = c t := by
    have := L.c_add_two_mul (t - 2 * k) k; rw [sub_add_cancel] at this; exact this.symm
  have ec' : c (t - 2 * k + 1) = c (t + 1) := by
    have := L.c_add_two_mul (t - 2 * k + 1) k
    rw [show t - 2 * (k : ℤ) + 1 + 2 * k = t + 1 by ring] at this; exact this.symm
  obtain ⟨h1, h2, h3⟩ := L.jump hR hG0 (t := t - 2 * k) k (fun u hu1 hu2 => by
    rw [ec] at hu1; rw [ec'] at hu2
    exact (hrow u hu1 hu2).imp id (fun h j hj1 hj2 => h j (by omega) (by omega)))
  rw [sub_add_cancel, ec, ec'] at h1
  rw [sub_add_cancel] at h2 h3
  refine ⟨?_, fun i j => (h2 i j).symm, fun i j hij => (h3 i j ((h2 i j).1 hij)).symm⟩
  rw [h1, jumpM_jumpM _ (L.ne t).symm, add_neg_cancel, jumpM_zero (L.skew _) (L.ne t).symm]

end IsLine

end QuiverMutation.TLP
