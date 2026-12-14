import QuiverMutation.DyadicDecide.HeightsArith

/-!
# The specification of `_heights` (DYAD2)

For any real row `x` enclosed by the computed intervals (`boundsAt`), an accepted trial `hTry` returns `w` with
`|w_k − φ_k| ≤ 3/4` for `φ = 2^bits · x / size` (a positive multiple of `x`), where `|x_k| ≤ size` and
`size ≤ |x_j| + size/(4·2^bits)` for some `j` (`hTry_spec`). `hLoop`/`heightsD` return the result of some trial.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-! ### `max` folds -/

lemma foldl_max_ge (f : Fin n → ℚ) : ∀ (l : List (Fin n)) (s : ℚ),
    s ≤ l.foldl (fun s k => max s (f k)) s ∧ ∀ k ∈ l, f k ≤ l.foldl (fun s k => max s (f k)) s := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    obtain ⟨h1, h2⟩ := ih (max s (f a))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

lemma foldl_max_eq (f : Fin n → ℚ) : ∀ (l : List (Fin n)) (s : ℚ),
    l.foldl (fun s k => max s (f k)) s = s ∨ ∃ k ∈ l, l.foldl (fun s k => max s (f k)) s = f k := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max s (f a)) with h | ⟨k, hk, h⟩
    · rw [h]
      rcases le_total s (f a) with h' | h'
      · right; exact ⟨a, Or.inl rfl, max_eq_right h'⟩
      · left; exact max_eq_left h'
    · right; exact ⟨k, Or.inr hk, h⟩

/-! ### One trial -/

/-- **An accepted trial.** If the intervals `boundsAt` enclose the real row `x`, `hTry` returns `w` within `3/4` of
`2^bits · x / size`, `size > 0` bounds every `|x_k|`, and `size ≤ |x_j| + size/(4·2^bits)` for some `j`. -/
theorem hTry_spec {e : EO n} {pr : Fin n → List ℤ × List ℤ} {bits W : ℕ} {w : Fin n → ℤ} {x : Fin n → ℝ}
    (hencl : ∀ k, ((boundsAt e pr W k).1 : ℝ) ≤ x k ∧ x k ≤ (boundsAt e pr W k).2)
    (h : hTry e pr bits W = some w) :
    0 < (sizeAt e pr W : ℝ) ∧ (∀ k, |x k| ≤ sizeAt e pr W) ∧
      (∃ j, (sizeAt e pr W : ℝ) ≤ |x j| + sizeAt e pr W / (4 * 2 ^ bits)) ∧
      ∀ k, |(w k : ℝ) - 2 ^ bits * x k / sizeAt e pr W| ≤ 3 / 4 := by
  unfold hTry at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  obtain ⟨hs0, hw⟩ := hc
  set size := sizeAt e pr W with hsize
  set f : Fin n → ℚ := fun k => max (-(boundsAt e pr W k).1) (boundsAt e pr W k).2 with hf
  have hsz : size = (List.finRange n).foldl (fun s k => max s (f k)) 0 := rfl
  obtain ⟨hnn, hge⟩ := foldl_max_ge f (List.finRange n) 0
  rw [← hsz] at hnn hge
  have hpos : (0 : ℚ) < size := lt_of_le_of_ne hnn (Ne.symm hs0)
  have hposR : (0 : ℝ) < size := by exact_mod_cast hpos
  have habs : ∀ k, |x k| ≤ size := by
    intro k
    have h1 := hge k (List.mem_finRange k)
    obtain ⟨hl, hh⟩ := hencl k
    have h2 : ((f k : ℚ) : ℝ) ≤ size := by exact_mod_cast h1
    have h3 : (-(boundsAt e pr W k).1 : ℝ) ≤ f k := by
      have := le_max_left (-(boundsAt e pr W k).1) (boundsAt e pr W k).2; exact_mod_cast this
    have h4 : ((boundsAt e pr W k).2 : ℝ) ≤ f k := by
      have := le_max_right (-(boundsAt e pr W k).1) (boundsAt e pr W k).2; exact_mod_cast this
    rw [abs_le]; constructor <;> push_cast at h3 <;> linarith
  have hS : (0 : ℝ) < 2 ^ bits := by positivity
  have hwidth : ∀ k, ((boundsAt e pr W k).2 : ℝ) - (boundsAt e pr W k).1 ≤ size / (4 * 2 ^ bits) := by
    intro k
    have := hw k
    rw [le_div_iff₀ (by positivity)]
    have : (4 * 2 ^ bits * ((boundsAt e pr W k).2 - (boundsAt e pr W k).1) : ℝ) ≤ size := by exact_mod_cast this
    linarith
  refine ⟨hposR, habs, ?_, fun k => ?_⟩
  · rcases foldl_max_eq f (List.finRange n) 0 with h0 | ⟨j, -, hj⟩
    · exact absurd (hsz.trans h0) hs0
    · refine ⟨j, ?_⟩
      have hjR : (size : ℝ) = ((f j : ℚ) : ℝ) := by rw [hsz, hj]
      obtain ⟨hl, hh⟩ := hencl j
      have hwj := hwidth j
      have hfj : ((f j : ℚ) : ℝ) ≤ |x j| + (((boundsAt e pr W j).2 : ℝ) - (boundsAt e pr W j).1) := by
        have h1 := neg_abs_le (x j)
        have h2 := le_abs_self (x j)
        rcases max_choice (-(boundsAt e pr W j).1) (boundsAt e pr W j).2 with hm | hm
        · have : ((f j : ℚ) : ℝ) = -((boundsAt e pr W j).1 : ℝ) := by
            rw [hf]; simp only [hm]; push_cast; ring
          rw [this]; linarith
        · have : ((f j : ℚ) : ℝ) = ((boundsAt e pr W j).2 : ℝ) := by rw [hf]; simp only [hm]
          rw [this]; linarith
      linarith
  · have hr := roundHE_spec (2 ^ bits * (boundsAt e pr W k).1 / size)
    have hr' := Rat.cast_le (K := ℝ) |>.mpr hr
    push_cast at hr'
    obtain ⟨hl, hh⟩ := hencl k
    have hwk := hwidth k
    have hd : |(2 : ℝ) ^ bits * (boundsAt e pr W k).1 / size - 2 ^ bits * x k / size| ≤ 1 / 4 := by
      rw [← sub_div, abs_div, abs_of_pos hposR, div_le_iff₀ hposR, ← mul_sub, abs_mul, abs_of_pos hS,
        abs_of_nonpos (by linarith)]
      have : x k - (boundsAt e pr W k).1 ≤ size / (4 * 2 ^ bits) := by linarith
      calc (2 : ℝ) ^ bits * -((boundsAt e pr W k).1 - x k) ≤ 2 ^ bits * (size / (4 * 2 ^ bits)) := by
            apply mul_le_mul_of_nonneg_left (by linarith) hS.le
        _ = 1 / 4 * size := by field_simp
    calc |(roundHE (2 ^ bits * (boundsAt e pr W k).1 / size) : ℝ) - 2 ^ bits * x k / size|
        ≤ |(roundHE (2 ^ bits * (boundsAt e pr W k).1 / size) : ℝ) - 2 ^ bits * (boundsAt e pr W k).1 / size|
          + |(2 : ℝ) ^ bits * (boundsAt e pr W k).1 / size - 2 ^ bits * x k / size| := abs_sub_le _ _ _
      _ ≤ 1 / 2 + 1 / 4 := add_le_add hr' hd
      _ = 3 / 4 := by norm_num

/-- `hLoop` returns the result of one of its trials. -/
lemma hLoop_some {e : EO n} {pr : Fin n → List ℤ × List ℤ} {bits : ℕ} :
    ∀ (f W : ℕ) {w : Fin n → ℤ}, hLoop e pr bits f W = some w → ∃ W', hTry e pr bits W' = some w := by
  intro f
  induction f with
  | zero => intro W w h; simp [hLoop] at h
  | succ f ih =>
    intro W w h
    simp only [hLoop] at h
    split at h
    · rename_i w' hw'; cases h; exact ⟨W, hw'⟩
    · exact ih _ h

end QuiverMutation.Dyadic
