import QuiverMutation.FiniteType.BGZWalk

/-!
# BGZ, part 7: the remaining configurations of Case 2 (FZFT, Theorem 3)

Case 2 of [BGZ, Lemma 4.4] (arXiv:math/0411341), skew-symmetric case: `w` a non-oriented chordless cycle of
`B'` avoiding `k`, `B = μ_k B'` with all chordless cycles oriented. Besides the wheel (`wheel_false`):
* `k` has at most one neighbour on `w`: then `w` is a chordless cycle of `B` with the same arrows (`case_few`);
* `k` has exactly two neighbours on `w`, adjacent on `w`: then `k` and `w` form a longer non-oriented
  chordless cycle of `B` (`case_exc`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-! ### Triangles -/

lemma tri_chordless {B : Mat n} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : B x y ≠ 0) (h2 : B y z ≠ 0) (h3 : B z x ≠ 0) : IsChordlessCycle B ![x, y, z] := by
  refine ⟨le_refl _, fun i j hij => ?_, fun i => ?_, fun i j hij h1 h2 => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · fin_cases i <;> simpa [finRotate_succ_apply] using (by assumption)
  · fin_cases i <;> fin_cases j <;> simp_all [finRotate_succ_apply] <;> exact absurd rfl ‹_›

lemma tri_signs {B : Mat n} {x y z : Fin n} (h : IsFwd B ![x, y, z] ∨ IsBwd B ![x, y, z]) :
    (0 < B x y ∧ 0 < B y z ∧ 0 < B z x) ∨ (B x y < 0 ∧ B y z < 0 ∧ B z x < 0) := by
  rcases h with h | h
  · left; have a := h 0; have b := h 1; have c := h 2
    simp [finRotate_succ_apply] at a b c; exact ⟨a, b, c⟩
  · right; have a := h 0; have b := h 1; have c := h 2
    simp [finRotate_succ_apply] at a b c; exact ⟨a, b, c⟩

/-! ### Positions along the cycle -/

section Pos

variable {ℓ : ℕ} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ)

lemma zz_adj {B : Mat n} (hw : IsChordlessCycle B w) {t : ℕ} (ht : t < ℓ) :
    B (zz w hℓ t) (zz w hℓ (t + 1)) ≠ 0 := by
  rw [zz_lt hℓ ht, zz_succ hℓ ht]; exact hw.adj _

lemma zz_ne' (hw : Function.Injective w) {a b : ℕ} (hab : a < b) (hb : b ≤ ℓ) (hd : ¬ (a = 0 ∧ b = ℓ)) :
    zz w hℓ a ≠ zz w hℓ b := by
  intro h
  by_cases hbl : b = ℓ
  · subst hbl
    rw [zz_lt hℓ (by omega), zz_end] at h
    have := congrArg Fin.val (hw h); simp at this; omega
  · rw [zz_lt hℓ (by omega), zz_lt hℓ (by omega)] at h
    have := congrArg Fin.val (hw h); simp at this; omega

lemma zz_ne_k' {k : Fin n} (hkw : ∀ i, w i ≠ k) (t : ℕ) : zz w hℓ t ≠ k := by
  unfold zz; split_ifs <;> exact hkw _

/-- Edges of the cycle, read along positions. -/
lemma w_edges {B : Mat n} (P : ℤ → Prop) (h : ∀ t, t < ℓ → P (B (zz w hℓ t) (zz w hℓ (t + 1)))) :
    ∀ i, P (B (w i) (w (finRotate ℓ i))) := fun i => by
  have := h i i.isLt; rwa [zz_lt hℓ i.isLt, zz_succ hℓ i.isLt] at this

/-- Edges of a sector. -/
lemma sec_edges {B : Mat n} {k : Fin n} {p q : ℕ} (hpq : p < q) (P : ℤ → Prop)
    (h : ∀ i, P (B (secC w hℓ k p q i) (secC w hℓ k p q (finRotate (q - p + 2) i)))) :
    P (B k (zz w hℓ p)) ∧ (∀ t, p ≤ t → t < q → P (B (zz w hℓ t) (zz w hℓ (t + 1)))) ∧
      P (B (zz w hℓ q) k) := by
  have hrot : ∀ i : Fin (q - p + 2), (finRotate (q - p + 2) i : ℕ) =
      if (i : ℕ) = q - p + 1 then (0 : ℕ) else (i : ℕ) + 1 := rot_val' (by omega)
  refine ⟨?_, fun t h1 h2 => ?_, ?_⟩
  · have := h 0
    rwa [show finRotate (q - p + 2) 0 = ⟨1, by omega⟩ from Fin.ext (by rw [hrot]; simp), secC_zero,
      secC_pos' hℓ _ (by simp), show p + (⟨1, by omega⟩ : Fin (q - p + 2)).val - 1 = p by simp] at this
  · have := h ⟨t - p + 1, by omega⟩
    rwa [show finRotate (q - p + 2) ⟨t - p + 1, by omega⟩ = ⟨t - p + 2, by omega⟩ from
        Fin.ext (by rw [hrot]; simp; omega), secC_pos' hℓ _ (by simp), secC_pos' hℓ _ (by simp),
      show p + (⟨t - p + 1, by omega⟩ : Fin (q - p + 2)).val - 1 = t by simp; omega,
      show p + (⟨t - p + 2, by omega⟩ : Fin (q - p + 2)).val - 1 = t + 1 by simp; omega] at this
  · have := h ⟨q - p + 1, by omega⟩
    rwa [show finRotate (q - p + 2) ⟨q - p + 1, by omega⟩ = 0 from Fin.ext (by rw [hrot]; simp), secC_zero,
      secC_pos' hℓ _ (by simp), show p + (⟨q - p + 1, by omega⟩ : Fin (q - p + 2)).val - 1 = q by
        simp; omega] at this

/-- **Sectors are chordless cycles** (version with explicit hypotheses on the rim). -/
lemma sec_chordless_gen {B : Mat n} (hB : IsSkew B) {k : Fin n} {p q : ℕ} (hpq : p < q)
    (hk : ∀ t, zz w hℓ t ≠ k) (hinj : ∀ a b, p ≤ a → a < b → b ≤ q → zz w hℓ a ≠ zz w hℓ b)
    (hadj : ∀ t, p ≤ t → t < q → B (zz w hℓ t) (zz w hℓ (t + 1)) ≠ 0)
    (hnon : ∀ a b, p ≤ a → a + 2 ≤ b → b ≤ q → B (zz w hℓ a) (zz w hℓ b) = 0)
    (hpN : B k (zz w hℓ p) ≠ 0) (hqN : B k (zz w hℓ q) ≠ 0)
    (hmid : ∀ t, p < t → t < q → B k (zz w hℓ t) = 0) : IsChordlessCycle B (secC w hℓ k p q) := by
  have hrot : ∀ i : Fin (q - p + 2), (finRotate (q - p + 2) i : ℕ) =
      if (i : ℕ) = q - p + 1 then (0 : ℕ) else (i : ℕ) + 1 := rot_val' (by omega)
  refine ⟨by omega, fun i j hij => ?_, fun i => ?_, fun i j hij h1 h2 => ?_⟩
  · -- injective
    apply Fin.ext
    have hil := i.isLt; have hjl := j.isLt
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · omega
    · rw [secC_pos' hℓ j hj, show i = 0 from Fin.ext hi, secC_zero] at hij; exact absurd hij.symm (hk _)
    · rw [secC_pos' hℓ i hi, show j = 0 from Fin.ext hj, secC_zero] at hij; exact absurd hij (hk _)
    · rw [secC_pos' hℓ i hi, secC_pos' hℓ j hj] at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hinj (p + i - 1) (p + j - 1) (by omega) (by omega) (by omega) hij
      · exact hinj (p + j - 1) (p + i - 1) (by omega) (by omega) (by omega) hij.symm
  · -- adjacency
    have hr := hrot i
    have hil := i.isLt
    by_cases hi0 : (i : ℕ) = 0
    · rw [show i = 0 from Fin.ext hi0, secC_zero]
      have : (finRotate (q - p + 2) 0 : ℕ) = 1 := by rw [hrot]; simp
      rw [secC_pos' hℓ _ (by omega), this, show p + 1 - 1 = p by omega]; exact hpN
    by_cases hil' : (i : ℕ) = q - p + 1
    · rw [if_pos hil'] at hr
      rw [show finRotate (q - p + 2) i = 0 from Fin.ext hr, secC_zero, secC_pos' hℓ i hi0,
        show p + i - 1 = q by omega, hB]
      exact neg_ne_zero.2 hqN
    · rw [if_neg hil'] at hr
      rw [secC_pos' hℓ i hi0, secC_pos' hℓ _ (by omega), hr, show p + (i + 1) - 1 = (p + i - 1) + 1 by omega]
      exact hadj _ (by omega) (by omega)
  · -- chordless
    have hri := hrot i; have hrj := hrot j
    have hil := i.isLt; have hjl := j.isLt
    have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    have h1' : (j : ℕ) ≠ (finRotate _ i : ℕ) := fun e => h1 (Fin.ext e)
    have h2' : (i : ℕ) ≠ (finRotate _ j : ℕ) := fun e => h2 (Fin.ext e)
    rw [hri] at h1'; rw [hrj] at h2'
    by_cases hi0 : (i : ℕ) = 0
    · rw [show i = 0 from Fin.ext hi0, secC_zero, secC_pos' hℓ j (by omega)]
      split_ifs at h1' h2' <;> exact hmid _ (by omega) (by omega)
    by_cases hj0 : (j : ℕ) = 0
    · rw [show j = 0 from Fin.ext hj0, secC_zero, secC_pos' hℓ i hi0, hB]
      split_ifs at h1' h2' <;> rw [hmid _ (by omega) (by omega), neg_zero]
    rw [secC_pos' hℓ i hi0, secC_pos' hℓ j hj0]
    have hji : (j : ℕ) ≠ (i : ℕ) + 1 ∨ (i : ℕ) = q - p + 1 := by split_ifs at h1' <;> omega
    have hij2 : (i : ℕ) ≠ (j : ℕ) + 1 ∨ (j : ℕ) = q - p + 1 := by split_ifs at h2' <;> omega
    have hilast : (i : ℕ) = q - p + 1 → (j : ℕ) ≠ 1 ∨ q - p ≥ 2 := by
      intro hi; split_ifs at h2' <;> omega
    have hjlast : (j : ℕ) = q - p + 1 → (i : ℕ) ≠ 1 ∨ q - p ≥ 2 := by
      intro hj; split_ifs at h1' <;> omega
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · exact hnon (p + i - 1) (p + j - 1) (by omega) (by omega) (by omega)
    · rw [hB, hnon (p + j - 1) (p + i - 1) (by omega) (by omega) (by omega), neg_zero]

end Pos

/-! ### At most one neighbour -/

lemma finRotate_ne_self {ℓ : ℕ} (h : 2 ≤ ℓ) (i : Fin ℓ) : finRotate ℓ i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  intro e
  have := congrArg Fin.val e
  rw [rot_val' (by omega)] at this
  split_ifs at this <;> omega

/-- **`k` has at most one neighbour on `w`**: `w` is a chordless cycle of `μ_k B'` with the same arrows. -/
theorem case_few {B' : Mat n} (hB' : IsSkew B') {k : Fin n} (hco : CyclesOriented (mutate k B'))
    {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B' w) (hno : ¬ (IsFwd B' w ∨ IsBwd B' w))
    (hkw : ∀ i, w i ≠ k) (hfew : ∀ i j, i ≠ j → B' k (w i) = 0 ∨ B' k (w j) = 0) : False := by
  have heq : ∀ i j, i ≠ j → mutate k B' (w i) (w j) = B' (w i) (w j) := fun i j hij =>
    mutate_apply_of_nonadj hB' (hkw i) (hkw j) (hfew i j hij)
  have hrot : ∀ i : Fin ℓ, i ≠ finRotate ℓ i := fun i => (finRotate_ne_self (by have := hw.three; omega) i).symm
  have hw' : IsChordlessCycle (mutate k B') w :=
    ⟨hw.three, hw.inj, fun i => by rw [heq _ _ (hrot i)]; exact hw.adj i,
      fun i j hij h1 h2 => by rw [heq _ _ hij]; exact hw.chordless i j hij h1 h2⟩
  rcases hco _ _ hw' with hf | hb
  · exact hno (Or.inl fun i => by rw [← heq _ _ (hrot i)]; exact hf i)
  · exact hno (Or.inr fun i => by rw [← heq _ _ (hrot i)]; exact hb i)

/-! ### Two adjacent neighbours -/

/-- Mutating at the tip of an oriented triangle `k, a, b` removes the edge `a — b`. -/
lemma tri_mut {B' : Mat n} (hB' : IsSkew B') {k a b : Fin n} (hak : a ≠ k) (hbk : b ≠ k)
    (hb : ∀ i j, |B' i j| ≤ 1)
    (htri : (0 < B' k a ∧ 0 < B' a b ∧ 0 < B' b k) ∨ (B' k a < 0 ∧ B' a b < 0 ∧ B' b k < 0)) :
    mutate k B' a b = 0 := by
  have vka := hb k a; have vab := hb a b; have vbk := hb b k
  rw [abs_le] at vka vab vbk
  have hBs : IsSkew (mutate k B') := mutate_isSkew hB'
  rcases htri with ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩
  · have hc : mutate k B' b a = B' b a + B' b k * B' k a := mutate_corner hbk hak t3 t1
    rw [hBs b a, hc, hB' a b]
    have e1 : B' a b = 1 := by omega
    have e2 : B' b k = 1 := by omega
    have e3 : B' k a = 1 := by omega
    rw [e1, e2, e3]; norm_num
  · have hc : mutate k B' a b = B' a b + B' a k * B' k b :=
      mutate_corner hak hbk (by rw [hB' k a]; omega) (by rw [hB' b k]; omega)
    rw [hc, hB' k a, hB' b k]
    have e1 : B' a b = -1 := by omega
    have e2 : B' k a = -1 := by omega
    have e3 : B' b k = -1 := by omega
    rw [e1, e2, e3]; norm_num

/-- **`k` has exactly two neighbours on `w`, adjacent on `w`** (positions `p` and `q = p + ℓ - 1`, `p ≤ 1`):
`k` and `w` form a longer non-oriented chordless cycle of `μ_k B'`. -/
theorem case_exc {B' : Mat n} (hB' : IsSkew B') {A : Mat n} (hA : PosComp A B') {k : Fin n}
    (hco : CyclesOriented (mutate k B')) (hok : OrientedAt B' k)
    {ℓ : ℕ} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ) (hw : IsChordlessCycle B' w)
    (hno : ¬ (IsFwd B' w ∨ IsBwd B' w)) (hkw : ∀ i, w i ≠ k) {p q : ℕ} (hp : p ≤ 1)
    (hpq : q = p + (ℓ - 1)) (hq : q ≤ ℓ)
    (hpN : B' k (zz w hℓ p) ≠ 0) (hqN : B' k (zz w hℓ q) ≠ 0)
    (hmid : ∀ t, p < t → t < q → B' k (zz w hℓ t) = 0) : False := by
  have h3 := hw.three
  have hb := hA.abs_le hB'
  have hzk := zz_ne_k' hℓ hkw
  have hz : zz w hℓ ℓ = zz w hℓ 0 := by rw [zz_end, zz_lt]
  set B := mutate k B' with hBdef
  have hBs : IsSkew B := mutate_isSkew hB'
  -- the edge between `(zz w hℓ q)` and `(zz w hℓ p)` on `w`
  have hE : B' (zz w hℓ q) (zz w hℓ p) ≠ 0 := by
    rcases Nat.lt_or_ge p 1 with h0 | h1
    · obtain rfl : p = 0 := by omega
      have := zz_adj hℓ hw (t := ℓ - 1) (by omega)
      rwa [show ℓ - 1 + 1 = ℓ by omega, hz, show ℓ - 1 = q by omega] at this
    · obtain rfl : p = 1 := by omega
      have := zz_adj hℓ hw (t := 0) (by omega)
      have e0 : zz w hℓ 0 = zz w hℓ q := by rw [← hz]; congr 1; omega
      rwa [e0] at this
  have hab : (zz w hℓ p) ≠ (zz w hℓ q) := zz_ne' hℓ hw.inj (by omega) hq (by omega)
  -- the triangle `k, (zz w hℓ p), (zz w hℓ q)` is oriented
  have htri := tri_signs (hok _ _ (tri_chordless (hzk p).symm hab (hzk q).symm
    hpN (fun e => hE (by rw [hB', e, neg_zero])) (fun e => hqN (by rw [hB', e, neg_zero]))) ⟨0, rfl⟩)
  simp only [Matrix.cons_val_zero] at htri
  have hBab : B (zz w hℓ p) (zz w hℓ q) = 0 := tri_mut hB' (hzk p) (hzk q) hb htri
  have hunch : ∀ x y, p ≤ x → x ≤ q → p ≤ y → y ≤ q → (p < x ∧ x < q) ∨ (p < y ∧ y < q) →
      B (zz w hℓ x) (zz w hℓ y) = B' (zz w hℓ x) (zz w hℓ y) := by
    intro x y _ _ _ _ h
    apply mutate_apply_of_nonadj hB' (hzk x) (hzk y)
    rcases h with h | h
    · exact Or.inl (hmid x h.1 h.2)
    · exact Or.inr (hmid y h.1 h.2)
  -- the long cycle `k, (zz w hℓ p), …, (zz w hℓ q)` is chordless in `μ_k B'`
  have hW : IsChordlessCycle B (secC w hℓ k p q) := by
    refine sec_chordless_gen hℓ hBs (by omega) hzk
      (fun x y h1 h2 h3' => zz_ne' hℓ hw.inj h2 (by omega) (by omega)) (fun t h1 h2 => ?_)
      (fun x y h1 h2 h3' => ?_) ?_ ?_ (fun t h1 h2 => ?_)
    · rw [hunch t (t + 1) h1 h2.le (by omega) (by omega) (by
        rcases Nat.lt_or_ge p t with h | h
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨by omega, by omega⟩)]
      exact zz_adj hℓ hw (by omega)
    · by_cases hxy : x = p ∧ y = q
      · obtain ⟨rfl, rfl⟩ := hxy; exact hBab
      · rw [hunch x y h1 (by omega) (by omega) h3' (by
          rcases Nat.lt_or_ge p x with h | h
          · exact Or.inl ⟨h, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩)]
        exact zz_nonadj hℓ hw h2 (by omega) (by omega)
    · rw [hBdef, mutate_apply_k_left]; exact neg_ne_zero.2 hpN
    · rw [hBdef, mutate_apply_k_left]; exact neg_ne_zero.2 hqN
    · rw [hBdef, mutate_apply_k_left, hmid t h1 h2, neg_zero]
  -- and non-oriented
  have hrimE : ∀ t, p ≤ t → t < q → B (zz w hℓ t) (zz w hℓ (t + 1)) = B' (zz w hℓ t) (zz w hℓ (t + 1)) :=
    fun t h1 h2 => hunch t (t + 1) h1 h2.le (by omega) (by omega) (by
      rcases Nat.lt_or_ge p t with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨by omega, by omega⟩)
  -- edges of `w` from the rim `p → q` and the edge `(zz w hℓ q) → (zz w hℓ p)`
  have hfromrim : ∀ P : ℤ → Prop, (∀ t, p ≤ t → t < q → P (B' (zz w hℓ t) (zz w hℓ (t + 1)))) →
      P (B' (zz w hℓ q) (zz w hℓ p)) → ∀ i, P (B' (w i) (w (finRotate ℓ i))) := by
    intro P hr hl
    refine w_edges hℓ P fun t ht => ?_
    by_cases h1 : p ≤ t ∧ t < q
    · exact hr t h1.1 h1.2
    · rcases Nat.lt_or_ge p 1 with h0 | h1'
      · obtain rfl : p = 0 := by omega
        have ht' : t = q := by omega
        rw [ht', show q + 1 = ℓ by omega, hz]; exact hl
      · obtain rfl : p = 1 := by omega
        have ht' : t = 0 := by omega
        have e0 : zz w hℓ 0 = zz w hℓ q := by rw [← hz]; congr 1; omega
        rw [ht', e0]; exact hl
  rcases hco _ _ hW with hf | hbw
  · obtain ⟨e1, e2, e3⟩ := sec_edges hℓ (by omega) (fun x => 0 < x) hf
    rw [hBdef, mutate_apply_k_left] at e1
    rw [hBdef, mutate_apply_k_right] at e3
    rcases htri with ⟨t1, _, _⟩ | ⟨_, t2, _⟩
    · omega
    · exact hno (Or.inl (hfromrim (fun x => 0 < x) (fun t h1 h2 => by rw [← hrimE t h1 h2]; exact e2 t h1 h2)
        (by rw [hB']; omega)))
  · obtain ⟨e1, e2, e3⟩ := sec_edges hℓ (by omega) (fun x => x < 0) hbw
    rw [hBdef, mutate_apply_k_left] at e1
    rw [hBdef, mutate_apply_k_right] at e3
    rcases htri with ⟨_, t2, _⟩ | ⟨t1, _, _⟩
    · exact hno (Or.inr (hfromrim (fun x => x < 0) (fun t h1 h2 => by rw [← hrimE t h1 h2]; exact e2 t h1 h2)
        (by rw [hB']; omega)))
    · omega

/-! ### Case 2 -/

/-- Case 2 with `k` joined to `w 0`. -/
theorem case_off0 {B' : Mat n} (hB' : IsSkew B') {A : Mat n} (hA : PosComp A B') {k : Fin n}
    (hco : CyclesOriented (mutate k B')) (hok : OrientedAt B' k)
    {ℓ : ℕ} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ) (hw : IsChordlessCycle B' w)
    (hno : ¬ (IsFwd B' w ∨ IsBwd B' w)) (hkw : ∀ i, w i ≠ k) (hz0 : B' k (zz w hℓ 0) ≠ 0) : False := by
  have h3 := hw.three
  obtain ⟨hq0, hq0'⟩ := nxtP_spec (B' := B') (k := k) (w := w) hℓ hℓ
  have hle0 := nxtP_le (B' := B') (k := k) (w := w) hℓ hℓ
  have hmid0 : ∀ t, 0 < t → t < nxtP B' k w hℓ 0 hℓ → B' k (zz w hℓ t) = 0 := fun t h1 h2 =>
    nxtP_min (B' := B') (k := k) (w := w) hℓ hℓ h1 h2
  set q0 := nxtP B' k w hℓ 0 hℓ with hq0def
  have hz : zz w hℓ ℓ = zz w hℓ 0 := by rw [zz_end, zz_lt]
  by_cases hA1 : q0 = ℓ
  · -- one neighbour
    apply case_few hB' hco hw hno hkw
    intro i j hij
    by_cases hi : (i : ℕ) = 0
    · right
      have hj : (j : ℕ) ≠ 0 := fun e => hij (Fin.ext (by omega))
      have := hmid0 j (by omega) (by have := j.isLt; omega); rwa [zz_lt hℓ j.isLt] at this
    · left
      have := hmid0 i (by omega) (by have := i.isLt; omega); rwa [zz_lt hℓ i.isLt] at this
  have hq0N : B' k (zz w hℓ q0) ≠ 0 := (hq0'.resolve_left hA1).2
  by_cases hA2 : q0 = ℓ - 1
  · exact case_exc hB' hA hco hok hℓ hw hno hkw (p := 0) (q := q0) (by omega) (by omega) (by omega)
      hz0 hq0N hmid0
  have hlen0 : q0 + 2 ≤ ℓ := by omega
  by_cases hB1 : B' k (zz w hℓ 1) ≠ 0 ∧ nxtP B' k w hℓ 1 (by omega) = ℓ
  · obtain ⟨h1N, h1q⟩ := hB1
    have hmid1 : ∀ t, 1 < t → t < ℓ → B' k (zz w hℓ t) = 0 := fun t h1 h2 =>
      nxtP_min (B' := B') (k := k) (w := w) hℓ (show 1 < ℓ by omega) h1 (by rw [h1q]; exact h2)
    exact case_exc hB' hA hco hok hℓ hw hno hkw (p := 1) (q := ℓ) (by omega) (by omega) le_rfl h1N
      (by rw [hz]; exact hz0) hmid1
  · refine wheel_false hℓ hB' hA hw hkw hok hz0 hlen0 fun h1 h1N => ?_
    have := nxtP_le (B' := B') (k := k) (w := w) hℓ h1
    have hne : nxtP B' k w hℓ 1 h1 ≠ ℓ := fun e => hB1 ⟨h1N, e⟩
    omega

/-- **Case 2 of [BGZ, Lemma 4.4]** (skew-symmetric): `B'` with a positive quasi-Cartan companion, all
chordless cycles through `k` oriented, `μ_k B'` with all chordless cycles oriented: no non-oriented chordless
cycle of `B'` avoids `k`. -/
theorem case_off {B' : Mat n} (hB' : IsSkew B') {A : Mat n} (hA : PosComp A B') {k : Fin n}
    (hco : CyclesOriented (mutate k B')) (hok : OrientedAt B' k)
    {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B' w) (hno : ¬ (IsFwd B' w ∨ IsBwd B' w))
    (hkw : ∀ i, w i ≠ k) : False := by
  by_cases hfew : ∀ i j, i ≠ j → B' k (w i) = 0 ∨ B' k (w j) = 0
  · exact case_few hB' hco hw hno hkw hfew
  push_neg at hfew
  obtain ⟨i0, -, -, hi0, -⟩ := hfew
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := hw.three; omega⟩
  have hw1 := shiftW_chordless i0 hw
  have hno1 : ¬ (IsFwd B' (shiftW i0 w) ∨ IsBwd B' (shiftW i0 w)) := by
    rw [shiftW_fwd, shiftW_bwd]; exact hno
  refine case_off0 hB' hA hco hok (Nat.succ_pos m) hw1 hno1 (fun i => hkw _) ?_
  rw [zz_lt _ (Nat.succ_pos m)]
  simpa [shiftW] using hi0

end FiniteType

end QuiverMutation
