import QuiverMutation.FiniteType.BGZCyc

/-!
# BGZ, part 5: the wheel case (FZFT, Theorem 3)

Case 2 of [BGZ, Lemma 4.4] (arXiv:math/0411341), skew-symmetric case, with BGZ's wheel lemma [BGZ, Lemma 3.6]
replaced by a parity argument. Setting: `B'` skew with a positive quasi-Cartan companion `A'`, a non-oriented
chordless cycle `w` of `B'` avoiding `k` with `w 0` joined to `k`, and every chordless cycle of `B'` through `k`
cyclically oriented.

Walk around `w` from one neighbour of `k` to the next. Each *sector* (`k`, then the path of `w` between two
consecutive neighbours `p < q`) is a chordless cycle through `k` (`sec_chordless`, when `q - p ≤ ℓ - 2`), hence
oriented — so the arrows between `k` and consecutive neighbours alternate — and carries an odd number of
positive entries of `A'` (`PosComp.odd_pos`). After `c` sectors: `c − 1 + rim + spoke₀ + spoke_p` is even and
the spoke at `p` is `(−1)^{c−1}` times the first one (`rim_step`). Closing up, `c` is odd (`w` has an odd
number of positive entries) and even (alternation): a contradiction (`wheel_false`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- The cycle along positions `0, …, ℓ` (position `ℓ` is `w 0` again). -/
def zz {ℓ : ℕ} (w : Fin ℓ → Fin n) (hℓ : 0 < ℓ) (t : ℕ) : Fin n :=
  if h : t < ℓ then w ⟨t, h⟩ else w ⟨0, hℓ⟩

section Wheel

variable {ℓ : ℕ} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ)

lemma zz_lt {t : ℕ} (ht : t < ℓ) : zz w hℓ t = w ⟨t, ht⟩ := by simp [zz, ht]

lemma zz_end : zz w hℓ ℓ = w ⟨0, hℓ⟩ := by simp [zz]

lemma zz_succ {t : ℕ} (ht : t < ℓ) : zz w hℓ (t + 1) = w (finRotate ℓ ⟨t, ht⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  by_cases h : t = m
  · subst h
    rw [show (⟨t, ht⟩ : Fin (t + 1)) = Fin.last t from rfl, finRotate_last, zz_end]; rfl
  · rw [zz_lt hℓ (by omega)]
    congr 1; apply Fin.ext
    rw [coe_finRotate_of_ne_last (fun e => h (by simpa [Fin.ext_iff] using e))]

/-- Positions `a < b ≤ ℓ` with `b - a ≤ ℓ - 2` give distinct vertices. -/
lemma zz_ne (hw : Function.Injective w) {a b : ℕ} (hab : a < b) (hb : b ≤ ℓ) (hd : b - a + 2 ≤ ℓ) :
    zz w hℓ a ≠ zz w hℓ b := by
  intro h
  by_cases hbl : b = ℓ
  · subst hbl
    rw [zz_lt hℓ (by omega), zz_end] at h
    have := congrArg Fin.val (hw h); simp at this; omega
  · rw [zz_lt hℓ (by omega), zz_lt hℓ (by omega)] at h
    have := congrArg Fin.val (hw h); simp at this; omega

/-- Positions `a < b ≤ ℓ` with `2 ≤ b - a ≤ ℓ - 2` give non-adjacent vertices of a chordless cycle. -/
lemma zz_nonadj {B : Mat n} (hw : IsChordlessCycle B w) {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ ℓ)
    (hd : b - a + 2 ≤ ℓ) : B (zz w hℓ a) (zz w hℓ b) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm1 : 1 ≤ m := by have := hw.three; omega
  have hrot := rot_val' hm1
  by_cases hbl : b = m + 1
  · subst hbl
    rw [zz_lt hℓ (by omega), zz_end]
    refine hw.chordless _ _ ?_ ?_ ?_
    · intro e; have := congrArg Fin.val e; simp at this; omega
    · intro e; have := congrArg Fin.val e; rw [hrot] at this; simp at this; (try split_ifs at this) <;> omega
    · intro e; have := congrArg Fin.val e; rw [hrot] at this; simp at this; (try split_ifs at this) <;> omega
  · rw [zz_lt hℓ (by omega), zz_lt hℓ (by omega)]
    refine hw.chordless _ _ ?_ ?_ ?_
    · intro e; have := congrArg Fin.val e; simp at this; omega
    · intro e; have := congrArg Fin.val e; rw [hrot] at this; simp at this; (try split_ifs at this) <;> omega
    · intro e; have := congrArg Fin.val e; rw [hrot] at this; simp at this; (try split_ifs at this) <;> omega

end Wheel

/-- The sector from position `p` to position `q`: `k`, then `zz p, …, zz q`. -/
def secC {ℓ : ℕ} (w : Fin ℓ → Fin n) (hℓ : 0 < ℓ) (k : Fin n) (p q : ℕ) : Fin (q - p + 2) → Fin n :=
  fun i => if (i : ℕ) = 0 then k else zz w hℓ (p + i - 1)

section Sector

variable {ℓ : ℕ} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ) {B' : Mat n} (hB' : IsSkew B') {k : Fin n}
  (hw : IsChordlessCycle B' w) (hkw : ∀ i, w i ≠ k) {p q : ℕ} (hpq : p < q) (hq : q ≤ ℓ)
  (hlen : q - p + 2 ≤ ℓ)
include hℓ hB' hw hkw hpq hq hlen

lemma zz_ne_k (t : ℕ) : zz w hℓ t ≠ k := by
  unfold zz; split_ifs <;> exact hkw _

omit hB' hw hpq hq hlen hkw in
lemma secC_zero : secC w hℓ k p q 0 = k := by simp [secC]

omit hB' hw hpq hq hlen hkw in
lemma secC_pos' (i : Fin (q - p + 2)) (hi : (i : ℕ) ≠ 0) : secC w hℓ k p q i = zz w hℓ (p + i - 1) := by
  simp [secC, hi]

/-- **Sectors are chordless cycles.** -/
lemma sec_chordless (hpN : B' k (zz w hℓ p) ≠ 0) (hqN : B' k (zz w hℓ q) ≠ 0)
    (hmid : ∀ t, p < t → t < q → B' k (zz w hℓ t) = 0) : IsChordlessCycle B' (secC w hℓ k p q) := by
  have hm1 : 1 ≤ q - p + 1 := by omega
  have hrot : ∀ i : Fin (q - p + 2), (finRotate (q - p + 2) i : ℕ) =
      if (i : ℕ) = q - p + 1 then (0 : ℕ) else (i : ℕ) + 1 := rot_val' hm1
  have hzk := zz_ne_k hℓ hB' hw hkw hpq hq hlen
  have hinjw := hw.inj
  refine ⟨by omega, fun i j hij => ?_, fun i => ?_, fun i j hij h1 h2 => ?_⟩
  · -- injective
    apply Fin.ext
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · omega
    · rw [secC_pos' hℓ j hj, show i = 0 from Fin.ext hi, secC_zero] at hij; exact absurd hij.symm (hzk _)
    · rw [secC_pos' hℓ i hi, show j = 0 from Fin.ext hj, secC_zero] at hij; exact absurd hij (hzk _)
    · rw [secC_pos' hℓ i hi, secC_pos' hℓ j hj] at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact zz_ne hℓ hinjw (a := p + i - 1) (b := p + j - 1) (by omega) (by omega) (by omega) hij
      · exact zz_ne hℓ hinjw (a := p + j - 1) (b := p + i - 1) (by omega) (by omega) (by omega) hij.symm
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
        show p + i - 1 = q by omega, hB']
      exact neg_ne_zero.2 hqN
    · rw [if_neg hil'] at hr
      rw [secC_pos' hℓ i hi0, secC_pos' hℓ _ (by omega), hr, show p + (i + 1) - 1 = (p + i - 1) + 1 by omega,
        zz_lt hℓ (show p + i - 1 < ℓ by omega), zz_succ hℓ (show p + i - 1 < ℓ by omega)]
      exact hw.adj _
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
    · rw [show j = 0 from Fin.ext hj0, secC_zero, secC_pos' hℓ i hi0, hB']
      split_ifs at h1' h2' <;> rw [hmid _ (by omega) (by omega), neg_zero]
    rw [secC_pos' hℓ i hi0, secC_pos' hℓ j hj0]
    have hji : (j : ℕ) ≠ (i : ℕ) + 1 ∨ (i : ℕ) = q - p + 1 := by split_ifs at h1' <;> omega
    have hij2 : (i : ℕ) ≠ (j : ℕ) + 1 ∨ (j : ℕ) = q - p + 1 := by split_ifs at h2' <;> omega
    have hilast : (i : ℕ) = q - p + 1 → (j : ℕ) ≠ 1 ∨ q - p ≥ 2 := by
      intro hi; split_ifs at h2' <;> omega
    have hjlast : (j : ℕ) = q - p + 1 → (i : ℕ) ≠ 1 ∨ q - p ≥ 2 := by
      intro hj; split_ifs at h1' <;> omega
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · exact zz_nonadj hℓ hw (a := p + i - 1) (b := p + j - 1) (by omega) (by omega) (by omega)
    · rw [hB', zz_nonadj hℓ hw (a := p + j - 1) (b := p + i - 1) (by omega) (by omega) (by omega), neg_zero]

/-- **Alternation**: an oriented sector reverses the arrow between `k` and the next neighbour. -/
lemma sec_alt (hpN : B' k (zz w hℓ p) ≠ 0) (hqN : B' k (zz w hℓ q) ≠ 0)
    (hpv : |B' k (zz w hℓ p)| ≤ 1) (hqv : |B' k (zz w hℓ q)| ≤ 1)
    (hor : IsFwd B' (secC w hℓ k p q) ∨ IsBwd B' (secC w hℓ k p q)) :
    B' k (zz w hℓ q) = -B' k (zz w hℓ p) := by
  have hm1 : 1 ≤ q - p + 1 := by omega
  have hrot : ∀ i : Fin (q - p + 2), (finRotate (q - p + 2) i : ℕ) =
      if (i : ℕ) = q - p + 1 then (0 : ℕ) else (i : ℕ) + 1 := rot_val' hm1
  set last : Fin (q - p + 2) := ⟨q - p + 1, by omega⟩
  have r0 : finRotate (q - p + 2) 0 = ⟨1, by omega⟩ := Fin.ext (by rw [hrot]; simp)
  have rl : finRotate (q - p + 2) last = 0 := Fin.ext (by rw [hrot]; simp [last])
  have e1 : secC w hℓ k p q ⟨1, by omega⟩ = zz w hℓ p := by
    rw [secC_pos' hℓ _ (by simp)]; simp
  have el : secC w hℓ k p q last = zz w hℓ q := by
    rw [secC_pos' hℓ _ (by simp [last])]; simp only [last]; congr 1; omega
  rw [abs_le] at hpv hqv
  rcases hor with hf | hb
  · have a := hf 0; have b := hf last
    rw [r0, secC_zero, e1] at a; rw [rl, secC_zero, el, hB'] at b
    omega
  · have a := hb 0; have b := hb last
    rw [r0, secC_zero, e1] at a; rw [rl, secC_zero, el, hB'] at b
    omega

end Sector

/-! ### Counting positive entries -/

/-- `1` on positive integers, `0` otherwise. -/
def ind (x : ℤ) : ℕ := if 0 < x then 1 else 0

lemma card_filter_pos {L : ℕ} (f : Fin L → ℤ) :
    (Finset.univ.filter fun i => 0 < f i).card = ∑ i, ind (f i) := by
  rw [Finset.card_filter]; rfl

/-- Summing a function of consecutive positions around a cycle of length `m + 2`. -/
lemma sum_rot (m : ℕ) (g : Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℕ) :
    ∑ i, g i (finRotate (m + 1 + 1) i) =
      g 0 ⟨1, by omega⟩ + ∑ i : Fin m, g ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ + g ⟨m + 1, by omega⟩ 0 := by
  have hrot : ∀ i : Fin (m + 1 + 1), (finRotate (m + 1 + 1) i : ℕ) =
      if (i : ℕ) = m + 1 then 0 else (i : ℕ) + 1 := rot_val' (by omega)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have e0 : finRotate (m + 1 + 1) 0 = ⟨1, by omega⟩ := Fin.ext (by rw [hrot]; simp)
  have eL : finRotate (m + 1 + 1) (Fin.last m).succ = 0 := Fin.ext (by rw [hrot]; simp)
  have hs : ∑ i : Fin m, g (Fin.castSucc i).succ (finRotate (m + 1 + 1) (Fin.castSucc i).succ) =
      ∑ i : Fin m, g ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : finRotate (m + 1 + 1) (Fin.castSucc i).succ = ⟨i + 2, by omega⟩ :=
      Fin.ext (by rw [hrot]; simp; omega)
    rw [hr]; rfl
  rw [e0, eL, hs, ← add_assoc]; rfl

section Count

variable {ℓ : ℕ} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ) {A : Mat n} {k : Fin n}

/-- The positive entries along the sector `p → q`. -/
lemma sec_pos {p q : ℕ} (hpq : p < q) :
    (Finset.univ.filter fun i => 0 < A (secC w hℓ k p q i) (secC w hℓ k p q (finRotate (q - p + 2) i))).card =
      ind (A k (zz w hℓ p)) + ∑ t ∈ Finset.Ico p q, ind (A (zz w hℓ t) (zz w hℓ (t + 1))) +
        ind (A (zz w hℓ q) k) := by
  rw [card_filter_pos]
  refine (sum_rot (q - p) (fun i j => ind (A (secC w hℓ k p q i) (secC w hℓ k p q j)))).trans ?_
  simp only [secC_zero]
  rw [secC_pos' hℓ _ (by simp), secC_pos' hℓ _ (by simp)]
  have e1 : p + (⟨1, by omega⟩ : Fin (q - p + 2)).val - 1 = p := by simp
  have e2 : p + (⟨q - p + 1, by omega⟩ : Fin (q - p + 2)).val - 1 = q := by simp; omega
  rw [e1, e2]
  congr 2
  rw [Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [secC_pos' hℓ _ (by simp), secC_pos' hℓ _ (by simp)]
  congr 3 <;> simp <;> omega

/-- The positive entries along `w`. -/
lemma w_pos :
    (Finset.univ.filter fun i => 0 < A (w i) (w (finRotate ℓ i))).card =
      ∑ t ∈ Finset.range ℓ, ind (A (zz w hℓ t) (zz w hℓ (t + 1))) := by
  rw [card_filter_pos, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zz_lt hℓ i.isLt, zz_succ hℓ i.isLt]

end Count

/-! ### Consecutive neighbours -/

/-- The next neighbour of `k` after position `p` (or `ℓ`). -/
noncomputable def nxtP {ℓ : ℕ} (B' : Mat n) (k : Fin n) (w : Fin ℓ → Fin n) (hℓ : 0 < ℓ) (p : ℕ)
    (hp : p < ℓ) : ℕ :=
  haveI := Classical.decPred fun q => p < q ∧ (q = ℓ ∨ (q < ℓ ∧ B' k (zz w hℓ q) ≠ 0))
  Nat.find (⟨ℓ, hp, Or.inl rfl⟩ : ∃ q, p < q ∧ (q = ℓ ∨ (q < ℓ ∧ B' k (zz w hℓ q) ≠ 0)))

section Next

variable {ℓ : ℕ} {B' : Mat n} {k : Fin n} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ) {p : ℕ} (hp : p < ℓ)

lemma nxtP_spec : p < nxtP B' k w hℓ p hp ∧ (nxtP B' k w hℓ p hp = ℓ ∨
    (nxtP B' k w hℓ p hp < ℓ ∧ B' k (zz w hℓ (nxtP B' k w hℓ p hp)) ≠ 0)) := by
  classical
  unfold nxtP; convert Nat.find_spec (⟨ℓ, hp, Or.inl rfl⟩ : ∃ q, p < q ∧
    (q = ℓ ∨ (q < ℓ ∧ B' k (zz w hℓ q) ≠ 0)))

lemma nxtP_le : nxtP B' k w hℓ p hp ≤ ℓ := by
  classical
  unfold nxtP; convert Nat.find_min' (⟨ℓ, hp, Or.inl rfl⟩ : ∃ q, p < q ∧
    (q = ℓ ∨ (q < ℓ ∧ B' k (zz w hℓ q) ≠ 0))) ⟨hp, Or.inl rfl⟩

lemma nxtP_min {t : ℕ} (h1 : p < t) (h2 : t < nxtP B' k w hℓ p hp) : B' k (zz w hℓ t) = 0 := by
  classical
  have hle := nxtP_le (B' := B') (k := k) (w := w) hℓ hp
  by_contra hne
  have := Nat.find_min (⟨ℓ, hp, Or.inl rfl⟩ : ∃ q, p < q ∧ (q = ℓ ∨ (q < ℓ ∧ B' k (zz w hℓ q) ≠ 0)))
    (m := t) (by unfold nxtP at h2; convert h2)
  exact this ⟨h1, Or.inr ⟨by omega, hne⟩⟩

end Next

end FiniteType

end QuiverMutation
