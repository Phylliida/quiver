import QuiverMutation.Basic

/-!
# The rank-two recurrence `x_{t+1} = r [x_t]₊ - x_{t-1}` (TLP3)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank", "Width lemma"]. For an
exterior vertex `u` and the two alternating centres, `x_t(u)` satisfies this recurrence.

* `RecSeq r f`: the recurrence on all of `ℤ`; `RecSeq.eq_zero`: two consecutive zeros force `f = 0`.
* `BSt f t` (start of a negative block): `f t < 0 ≤ f (t-1)`.
* `RecSeq.bs_unique` (`r ≥ 2`): at most one negative block [P10-PROOF: "either all entries are
  positive, or two adjacent negatives surrounded by positives, or a block 0,-,0"].
* `RecSeq.period` (`r = 1`): period five; `RecSeq.cnt_five`: exactly one block start in every window
  of five [P10-PROOF: "these patterns repeat with period five, with one negative block per period"].
* `cnt P α m`: the number of `t ∈ [α, α + m)` with `P t`; `cnt_diff_le`: two sequences for the same
  `r ≥ 1` have block-start counts differing by at most one on every window.
-/

namespace QuiverMutation.TLP

open QuiverMutation

/-- The recurrence `f (t+1) = r [f t]₊ - f (t-1)` on all of `ℤ`. -/
def RecSeq (r : ℤ) (f : ℤ → ℤ) : Prop := ∀ t, f (t + 1) = r * pos (f t) - f (t - 1)

/-- Start of a negative block. -/
def BSt (f : ℤ → ℤ) (t : ℤ) : Prop := f t < 0 ∧ 0 ≤ f (t - 1)

instance (f : ℤ → ℤ) : DecidablePred (BSt f) := fun t => by unfold BSt; infer_instance

lemma pos_of_nonpos {x : ℤ} (h : x ≤ 0) : pos x = 0 := max_eq_right h

lemma pos_of_nonneg {x : ℤ} (h : 0 ≤ x) : pos x = x := max_eq_left h

/-- `r [x]₊` for `r ≥ 1`. -/
lemma rpos_facts {r : ℤ} (hr : 1 ≤ r) (x : ℤ) :
    (x ≤ 0 → r * pos x = 0) ∧ (0 < x → x ≤ r * pos x) ∧ 0 ≤ r * pos x := by
  refine ⟨fun h => by rw [pos_of_nonpos h, mul_zero], fun h => ?_, ?_⟩
  · rw [pos_of_nonneg h.le]; nlinarith
  · exact mul_nonneg (by omega) (le_max_right _ _)

/-- `r [x]₊ ≥ 2x` for `r ≥ 2`, `x > 0`. -/
lemma rpos_two {r : ℤ} (hr : 2 ≤ r) {x : ℤ} (h : 0 < x) : 2 * x ≤ r * pos x := by
  rw [pos_of_nonneg h.le]; nlinarith

namespace RecSeq

variable {r : ℤ} {f : ℤ → ℤ}

lemma at' (h : RecSeq r f) (t : ℤ) : f t = r * pos (f (t - 1)) - f (t - 2) := by
  have := h (t - 1)
  rwa [sub_add_cancel, show t - 1 - 1 = t - 2 by ring] at this

/-- Two consecutive zeros force the zero sequence. -/
lemma eq_zero (h : RecSeq r f) {t₀ : ℤ} (h1 : f (t₀ - 1) = 0) (h2 : f t₀ = 0) : ∀ t, f t = 0 := by
  have up : ∀ k : ℕ, f (t₀ + k - 1) = 0 ∧ f (t₀ + k) = 0 := by
    intro k
    induction k with
    | zero => simpa using ⟨h1, h2⟩
    | succ k ih =>
      have e := h (t₀ + k)
      rw [ih.2, ih.1, pos_of_nonpos le_rfl] at e
      push_cast
      refine ⟨by rw [show t₀ + (k + 1 : ℤ) - 1 = t₀ + k by ring]; exact ih.2, ?_⟩
      rw [show t₀ + (k + 1 : ℤ) = t₀ + k + 1 by ring, e]; ring
  have down : ∀ k : ℕ, f (t₀ - k - 1) = 0 ∧ f (t₀ - k) = 0 := by
    intro k
    induction k with
    | zero => simpa using ⟨h1, h2⟩
    | succ k ih =>
      have e := h (t₀ - k - 1)
      rw [show t₀ - k - 1 + 1 = t₀ - k by ring, ih.1, pos_of_nonpos le_rfl, ih.2] at e
      push_cast
      refine ⟨?_, by rw [show t₀ - (k + 1 : ℤ) = t₀ - k - 1 by ring]; exact ih.1⟩
      rw [show t₀ - (k + 1 : ℤ) - 1 = t₀ - k - 1 - 1 by ring]; linarith
  intro t
  rcases le_or_gt t₀ t with ht | ht
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 ht)
    have := (up k).2; rwa [← hk, add_sub_cancel] at this
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 ht.le)
    have := (down k).2; rwa [← hk, sub_sub_cancel] at this

/-- **Increasing positive pairs stay increasing** (`r ≥ 2`). -/
lemma incr (h : RecSeq r f) (hr : 2 ≤ r) {t₀ : ℤ} (h0 : 0 < f t₀) (h1 : f t₀ < f (t₀ + 1)) :
    ∀ k : ℕ, 0 < f (t₀ + k) ∧ f (t₀ + k) < f (t₀ + k + 1) := by
  intro k
  induction k with
  | zero => simpa using ⟨h0, h1⟩
  | succ k ih =>
    have e := h (t₀ + k + 1)
    rw [show t₀ + k + 1 - 1 = t₀ + k by ring] at e
    have := rpos_two hr (show 0 < f (t₀ + k + 1) by omega)
    push_cast
    rw [show t₀ + (k + 1 : ℤ) = t₀ + k + 1 by ring]
    constructor <;> omega

/-- **At most one negative block** (`r ≥ 2`). -/
lemma bs_unique (h : RecSeq r f) (hr : 2 ≤ r) {t₁ t₂ : ℤ} (h₁ : BSt f t₁) (h₂ : BSt f t₂) :
    t₁ = t₂ := by
  have key : ∀ {t₁ t₂ : ℤ}, BSt f t₁ → BSt f t₂ → ¬ t₁ < t₂ := by
    intro t₁ t₂ h₁ h₂ hlt
    obtain ⟨a1, a2⟩ := h₁
    obtain ⟨b1, b2⟩ := h₂
    have rp := rpos_facts (by omega : (1 : ℤ) ≤ r)
    have e1 := h t₁
    have e2 := h (t₁ + 1)
    rw [show t₁ + 1 - 1 = t₁ by ring] at e2
    have e3 := h (t₁ + 1 + 1)
    rw [show t₁ + 1 + 1 - 1 = t₁ + 1 by ring] at e3
    have p1 := (rp (f t₁)).1 a1.le
    have q1 : f (t₁ + 1) ≤ 0 := by omega
    have p2 := (rp (f (t₁ + 1))).1 q1
    have q2 : 0 < f (t₁ + 1 + 1) := by omega
    have p3 := rpos_two hr q2
    have q3 : f (t₁ + 1 + 1) < f (t₁ + 1 + 1 + 1) := by omega
    have hinc := incr h hr q2 q3
    rcases (show t₂ = t₁ + 1 ∨ t₁ + 2 ≤ t₂ by omega) with e | e
    · subst e; rw [show t₁ + 1 - 1 = t₁ by ring] at b2; omega
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t₂ - (t₁ + 1 + 1) by omega)
      have := (hinc k).1
      rw [← hk, show t₁ + 1 + 1 + (t₂ - (t₁ + 1 + 1)) = t₂ by ring] at this
      omega
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd hlt (key h₁ h₂)
  · exact heq
  · exact absurd hgt (key h₂ h₁)

/-- **Period five** for `r = 1`. -/
lemma period (h : RecSeq 1 f) (t : ℤ) : f (t + 5) = f t := by
  have e1 := h t; have e2 := h (t + 1); have e3 := h (t + 2); have e4 := h (t + 3)
  have e5 := h (t + 4)
  simp only [one_mul, pos] at e1 e2 e3 e4 e5
  rw [show t + 1 - 1 = t by ring] at e2
  rw [show t + 2 - 1 = t + 1 by ring, show t + 2 = t + 1 + 1 by ring] at e3
  rw [show t + 3 - 1 = t + 1 + 1 by ring, show t + 3 = t + 1 + 1 + 1 by ring] at e4
  rw [show t + 4 - 1 = t + 1 + 1 + 1 by ring, show t + 4 = t + 1 + 1 + 1 + 1 by ring] at e5
  rw [show t + 5 = t + 1 + 1 + 1 + 1 + 1 by ring]
  have e0 := h (t - 1)
  rw [sub_add_cancel] at e0
  simp only [one_mul, pos] at e0
  omega

end RecSeq

/-! ### Counting block starts -/

/-- The number of `t ∈ [α, α + m)` with `P t`. -/
def cnt (P : ℤ → Prop) [DecidablePred P] (α : ℤ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cnt P α m + if P (α + m) then 1 else 0

section Cnt

variable (P : ℤ → Prop) [DecidablePred P]

lemma cnt_add (α : ℤ) (m : ℕ) : ∀ k : ℕ, cnt P α (m + k) = cnt P α m + cnt P (α + m) k
  | 0 => rfl
  | k + 1 => by
    rw [← add_assoc, cnt, cnt_add α m k, cnt]
    push_cast
    rw [add_assoc α]; ring

lemma cnt_succ' (α : ℤ) (m : ℕ) : cnt P α (m + 1) = (if P α then 1 else 0) + cnt P (α + 1) m := by
  rw [add_comm m 1, cnt_add P α 1 m]
  simp [cnt]

lemma cnt_mono (α : ℤ) {m k : ℕ} (h : m ≤ k) : cnt P α m ≤ cnt P α k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cnt_add]; omega

lemma exists_of_cnt_pos {α : ℤ} : ∀ {m : ℕ}, 0 < cnt P α m → ∃ i : ℕ, i < m ∧ P (α + i)
  | 0, h => absurd h (by simp [cnt])
  | m + 1, h => by
    rw [cnt] at h
    by_cases hp : P (α + m)
    · exact ⟨m, by omega, hp⟩
    · rw [if_neg hp, add_zero] at h
      obtain ⟨i, hi, hpi⟩ := exists_of_cnt_pos h
      exact ⟨i, by omega, hpi⟩

/-- A predicate with at most one point counts at most one. -/
lemma cnt_le_one (hu : ∀ t₁ t₂, P t₁ → P t₂ → t₁ = t₂) (α : ℤ) : ∀ m : ℕ, cnt P α m ≤ 1
  | 0 => by simp [cnt]
  | m + 1 => by
    rw [cnt]
    by_cases hp : P (α + m)
    · rw [if_pos hp]
      have : cnt P α m = 0 := by
        by_contra hc
        obtain ⟨i, hi, hpi⟩ := exists_of_cnt_pos P (Nat.pos_of_ne_zero hc)
        have := hu _ _ hpi hp
        omega
      omega
    · rw [if_neg hp]; exact cnt_le_one hu α m

/-- Exactly one point in every window of five gives `⌊m/5⌋ ≤ cnt ≤ ⌊m/5⌋ + 1`. -/
lemma cnt_five_bounds (h5 : ∀ α, cnt P α 5 = 1) (α : ℤ) (m : ℕ) :
    m / 5 ≤ cnt P α m ∧ cnt P α m ≤ m / 5 + 1 := by
  induction m using Nat.strong_induction_on generalizing α with
  | _ m ih =>
    rcases lt_or_ge m 5 with hm | hm
    · have := cnt_mono P α (show m ≤ 5 by omega)
      rw [h5] at this
      constructor <;> omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [cnt_add, h5]
      have := ih k (by omega) (α + 5)
      have e : (5 + k) / 5 = k / 5 + 1 := by omega
      push_cast at this ⊢
      constructor <;> omega

end Cnt

namespace RecSeq

variable {r : ℤ} {f : ℤ → ℤ}

/-- **One block start in every window of five** (`r = 1`, nonzero sequence). -/
lemma cnt_five (h : RecSeq 1 f) (hne : ∀ t, f (t - 1) ≠ 0 ∨ f t ≠ 0) (α : ℤ) :
    cnt (BSt f) α 5 = 1 := by
  have e0 := h α; have e1 := h (α + 1); have e2 := h (α + 2); have e3 := h (α + 3)
  simp only [one_mul, pos] at e0 e1 e2 e3
  have n0 := hne α
  simp only [cnt, BSt, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
  have r1 : α + 1 - 1 = α := by ring
  have r2 : α + 2 - 1 = α + 1 := by ring
  have r3 : α + 3 - 1 = α + 2 := by ring
  have r4 : α + 4 - 1 = α + 3 := by ring
  have s1 : α + 1 + 1 = α + 2 := by ring
  have s2 : α + 2 + 1 = α + 3 := by ring
  have s3 : α + 3 + 1 = α + 4 := by ring
  simp only [r1, r2, r3, r4]
  rw [r1, s1] at e1
  rw [r2, s2] at e2
  rw [r3, s3] at e3
  split_ifs <;> omega

/-- **Interleaving of blocks**: for the same `r ≥ 1`, two sequences (nonzero if `r = 1`) have
block-start counts differing by at most one on every window. -/
lemma cnt_diff_le {g : ℤ → ℤ} (hf : RecSeq r f) (hg : RecSeq r g) (hr : 1 ≤ r)
    (hfne : ∀ t, f (t - 1) ≠ 0 ∨ f t ≠ 0) (hgne : ∀ t, g (t - 1) ≠ 0 ∨ g t ≠ 0) (α : ℤ) (m : ℕ) :
    (cnt (BSt f) α m : ℤ) - cnt (BSt g) α m ≤ 1 ∧
      (cnt (BSt g) α m : ℤ) - cnt (BSt f) α m ≤ 1 := by
  rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
  · have a := cnt_five_bounds _ (cnt_five hf hfne) α m
    have b := cnt_five_bounds _ (cnt_five hg hgne) α m
    constructor <;> omega
  · have a := cnt_le_one _ (fun _ _ h1 h2 => bs_unique hf hr2 h1 h2) α m
    have b := cnt_le_one _ (fun _ _ h1 h2 => bs_unique hg hr2 h1 h2) α m
    constructor <;> omega

end RecSeq

end QuiverMutation.TLP
