import QuiverMutation.SkewP.UnitBlockS

/-!
# The pivot companion, skew-symmetrizable (SKEWP, M3)

Symmetrizable version of `UnitPivot.lean`. `DmatS d B π`: `2 d_a` on the diagonal, `d_π b_πj` in row and column
`π`, and the Cartan signs `-|d_a b_ab|` elsewhere (this is the library's `Dmat (D B) π` with the diagonal `2 d`).
`pivot_admissibleS`: at a block of the final source game it is an admissible companion of `B`, hence equal to the
true companion up to simultaneous sign changes (`pivot_aTS`, by `admissible_uniqueS`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma sz_neg_of_pos (hB : IsSymz d B) {a b : Fin n} (h : 0 < B a b) : B b a < 0 :=
  (Om_neg_iff hB b a).1 (by rw [hB.skew a b]; exact neg_neg_of_pos ((Om_pos_iff hB a b).2 h))

lemma sz_pos_of_neg (hB : IsSymz d B) {a b : Fin n} (h : B a b < 0) : 0 < B b a :=
  (Om_pos_iff hB b a).1 (by rw [hB.skew a b]; exact neg_pos.2 ((Om_neg_iff hB a b).2 h))

lemma sz_nonpos_of_nonneg (hB : IsSymz d B) {a b : Fin n} (h : 0 ≤ B a b) : B b a ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (sz_neg_of_pos hB h).le
  · exact ((Om_zero_iff hB b a).1 (by rw [hB.skew a b, (Om_zero_iff hB a b).2 h.symm, neg_zero])).le

lemma sz_nonneg_of_nonpos (hB : IsSymz d B) {a b : Fin n} (h : B a b ≤ 0) : 0 ≤ B b a := by
  rcases h.lt_or_eq with h | h
  · exact (sz_pos_of_neg hB h).le
  · exact ((Om_zero_iff hB b a).1 (by rw [hB.skew a b, (Om_zero_iff hB a b).2 h, neg_zero])).ge

lemma sz_zero_iff (hB : IsSymz d B) (a b : Fin n) : B a b = 0 ↔ B b a = 0 := by
  rw [← Om_zero_iff hB, ← Om_zero_iff hB, hB.skew a b, neg_eq_zero]

/-- The pivot companion: `2d` on the diagonal, the row `d_π b_π·` at `π`, Cartan signs `-|d_a b_ab|` off `π`. -/
def DmatS (d : Fin n → ℤ) (B : Mat n) (π : Fin n) : Mat n := fun a b =>
  if a = b then 2 * d a else if a = π then d π * B π b else if b = π then d π * B π a else -|d a * B a b|

lemma DmatS_symm (hB : IsSymz d B) (π a b : Fin n) : DmatS d B π a b = DmatS d B π b a := by
  unfold DmatS
  by_cases hab : a = b
  · rw [hab]
  rw [if_neg hab, if_neg (Ne.symm hab)]
  by_cases ha : a = π
  · rw [if_pos ha, if_neg (fun h => hab (ha.trans h.symm)), if_pos ha]
  · rw [if_neg ha]
    by_cases hb : b = π
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb, if_neg ha, hB.2 a b, abs_neg]

lemma DmatS_left {π b : Fin n} (hb : π ≠ b) : DmatS d B π π b = d π * B π b := by
  unfold DmatS; rw [if_neg hb, if_pos rfl]

lemma DmatS_right {π a : Fin n} (ha : a ≠ π) : DmatS d B π a π = d π * B π a := by
  unfold DmatS; rw [if_neg ha, if_neg ha, if_pos rfl]

lemma DmatS_diag (π i : Fin n) : DmatS d B π i i = 2 * d i := by simp [DmatS]

lemma DmatS_off {π i j : Fin n} (hij : i ≠ j) (hi : i ≠ π) (hj : j ≠ π) :
    DmatS d B π i j = -|d i * B i j| := by
  unfold DmatS; rw [if_neg hij, if_neg hi, if_neg hj]

lemma DmatS_pos (hB : IsSymz d B) {π a b : Fin n} (hab : a ≠ b) (h : 0 < DmatS d B π a b) :
    (a = π ∧ 0 < B π b) ∨ (b = π ∧ 0 < B π a) := by
  unfold DmatS at h; rw [if_neg hab] at h
  have hd := hB.pos π
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, by nlinarith⟩
  · exact Or.inr ⟨h2, by nlinarith⟩
  · exact absurd h (not_lt.2 (neg_nonpos.2 (abs_nonneg _)))

lemma cyc_neS (hB : IsSymz d B) {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w) (i : Fin ℓ) :
    w i ≠ w (finRotate ℓ i) := fun h => hw.adj i (by rw [h]; exact hB.diag _)

/-- A cycle in a part of `B` with a ranking is not oriented. -/
lemma not_oriented_of_rankS {P : Fin n → Prop} (r : Fin n → ℕ)
    (hr : ∀ a b, P a → P b → 0 < B a b → r a < r b) (hB : IsSymz d B) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : IsChordlessCycle B w) (hP : ∀ i, P (w i)) : ¬ (IsFwd B w ∨ IsBwd B w) := by
  have := not_oriented_of_rank r (fun a b ha hb h => hr a b ha hb ((Om_pos_iff hB a b).1 h)) hB.skew
    ((isChordlessCycle_Om_iff hB).2 hw) hP
  rwa [isFwd_Om_iff hB, isBwd_Om_iff hB] at this

/-- **The pivot companion is admissible.** -/
theorem pivot_admissibleS {d : Fin n → ℤ} {S B : Mat n} (hB : IsSymz d B) (hadm : AdmissibleS d S B)
    (hsym : ∀ i j, S i j = S j i)
    (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {π : Fin n} (hrad : RadAt S π)
    (r : Fin n → ℕ) (hr : ∀ a b, a ≠ π → b ≠ π → 0 < B a b → r a < r b)
    {x0 : Vec n} (hx0 : x0 ≠ 0) (hq0 : bil S x0 x0 = 0) (hsink : ∀ j, x0 j ≠ 0 → B π j ≤ 0) :
    AdmissibleS d (DmatS d B π) B := by
  classical
  refine ⟨fun i => by simp [DmatS], fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · unfold DmatS; rw [if_neg hij]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2, hB.2, abs_neg]
    · rw [abs_neg, abs_abs]
  set F := Finset.univ.filter fun i => 0 < DmatS d B π (w i) (w (finRotate ℓ i))
  by_cases hπ : ∃ i0, w i0 = π
  swap
  · push Not at hπ
    have hno := not_oriented_of_rankS r hr hB hw hπ
    obtain ⟨x, hx, hq, hsupp⟩ := blocking_radicalS hadm hsym hB hpsd hw hno
    refine absurd (hrad x hx hq) (not_not.2 ?_)
    by_contra h
    obtain ⟨i, hi⟩ := (hsupp π).1 h
    exact hπ i hi
  obtain ⟨i0, hi0⟩ := hπ
  by_cases ho : IsFwd B w ∨ IsBwd B w
  · rw [iff_true_intro ho, iff_true]
    rcases ho with hf | hb
    · have hF : F = {i0} := by
        ext i
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rcases DmatS_pos hB (cyc_neS hB hw i) h with ⟨h1, -⟩ | ⟨h1, h2⟩
          · exact hw.inj (h1.trans hi0.symm)
          · have := hf i; rw [h1] at this; have := (sz_neg_of_pos hB this); omega
        · rintro rfl
          rw [hi0, DmatS_left (hi0 ▸ cyc_neS hB hw i)]
          have := hf i; rw [hi0] at this; exact mul_pos (hB.pos π) this
      rw [hF, Finset.card_singleton]; exact odd_one
    · set i1 := (finRotate ℓ).symm i0
      have hi1 : finRotate ℓ i1 = i0 := Equiv.apply_symm_apply _ _
      have hF : F = {i1} := by
        ext i
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rcases DmatS_pos hB (cyc_neS hB hw i) h with ⟨h1, h2⟩ | ⟨h1, -⟩
          · have := hb i; rw [h1] at this; omega
          · have : finRotate ℓ i = i0 := hw.inj (h1.trans hi0.symm)
            rw [← hi1] at this; exact (finRotate ℓ).injective this
        · rintro rfl
          have hne := cyc_neS hB hw i1
          rw [hi1, hi0] at hne
          rw [hi1, hi0, DmatS_right hne]
          have := hb i1; rw [hi1, hi0] at this; exact mul_pos (hB.pos π) (sz_pos_of_neg hB this)
      rw [hF, Finset.card_singleton]; exact odd_one
  · rw [iff_false_intro ho, iff_false]
    obtain ⟨x, hx, hq, hsupp⟩ := blocking_radicalS hadm hsym hB hpsd hw ho
    have hs : ∀ i, B π (w i) ≤ 0 := fun i =>
      hsink _ (hrad.supp hsym hpsd hx0 hq0 hq ((hsupp (w i)).2 ⟨i, rfl⟩))
    have hF : F = ∅ := Finset.filter_eq_empty_iff.2 fun i _ h => by
      rcases DmatS_pos hB (cyc_neS hB hw i) h with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact absurd (hs _) (not_le.2 h2)
      · exact absurd (hs _) (not_le.2 h2)
    rw [hF, Finset.card_empty]; exact Nat.not_odd_zero


/-- **The true companion is the pivot companion up to simultaneous sign changes** (skew-symmetrizable). -/
theorem pivot_aTS {S : Mat n} (hB : IsSymz d B) (hadm : AdmissibleS d S B)
    (hsym : ∀ i j, S i j = S j i) (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {π : Fin n} (hrad : RadAt S π)
    (r : Fin n → ℕ) (hr : ∀ a b, a ≠ π → b ≠ π → 0 < B a b → r a < r b)
    {x0 : Vec n} (hx0 : x0 ≠ 0) (hq0 : bil S x0 x0 = 0) (hsink : ∀ j, x0 j ≠ 0 → B π j ≤ 0) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, S i j = ε i * ε j * DmatS d B π i j :=
  admissible_uniqueS hB (pivot_admissibleS hB hadm hsym hpsd hrad r hr hx0 hq0 hsink) hadm
    (DmatS_symm hB π) hsym

end QuiverMutation.SkewP
