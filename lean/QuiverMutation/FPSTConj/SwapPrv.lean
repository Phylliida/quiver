import QuiverMutation.FPSTConj.Scan

/-!
# Previous-event structure under adjacent transpositions

For an event word `ev` and the transposition `τ = (p p+1)` of positions, `ev ∘ τ` is the word with the letters at
`p`, `p+1` exchanged. If these two letters are at different levels, `τ` maps the region structure of `ev` onto
that of `ev ∘ τ`: `HasPrev (ev ∘ τ) (τ e) ↔ HasPrev ev e` and `prv (ev ∘ τ) (τ e) = τ (prv ev e)`.
-/

namespace QuiverMutation.FPSTConj

/-- The adjacent transposition `(p p+1)` of positions. -/
abbrev tsw (p : ℕ) : Equiv.Perm ℕ := Equiv.swap p (p + 1)

lemma tsw_apply (p x : ℕ) : tsw p x = if x = p then p + 1 else if x = p + 1 then p else x := by
  unfold tsw; rw [Equiv.swap_apply_def]

lemma tsw_tsw (p x : ℕ) : tsw p (tsw p x) = x := Equiv.swap_apply_self _ _ _

/-- `τ` preserves the order of every pair other than `{p, p+1}`. -/
lemma tsw_lt_iff {p x y : ℕ} (h1 : ¬ (x = p ∧ y = p + 1)) (h2 : ¬ (x = p + 1 ∧ y = p)) :
    tsw p x < tsw p y ↔ x < y := by
  rw [tsw_apply, tsw_apply]; split_ifs <;> omega

variable {ev : ℕ → Ev} {p : ℕ}

lemma tsw_lt_iff_of_lvl (hp : (ev p).lvl ≠ (ev (p + 1)).lvl) {x y : ℕ} (hxy : (ev x).lvl = (ev y).lvl) :
    tsw p x < tsw p y ↔ x < y := by
  apply tsw_lt_iff
  · rintro ⟨rfl, rfl⟩; exact hp hxy
  · rintro ⟨rfl, rfl⟩; exact hp hxy.symm

theorem hasPrev_tsw (hp : (ev p).lvl ≠ (ev (p + 1)).lvl) (e : ℕ) :
    HasPrev (ev ∘ tsw p) (tsw p e) ↔ HasPrev ev e := by
  constructor
  · rintro ⟨q, hq, hl⟩
    simp only [Function.comp, tsw_tsw] at hl
    refine ⟨tsw p q, ?_, hl⟩
    have := (tsw_lt_iff_of_lvl hp hl).1
    rw [tsw_tsw] at this
    exact (tsw_lt_iff_of_lvl hp hl).1 (by rwa [tsw_tsw])
  · rintro ⟨q, hq, hl⟩
    refine ⟨tsw p q, (tsw_lt_iff_of_lvl hp hl).2 hq, ?_⟩
    simp only [Function.comp, tsw_tsw]; exact hl

theorem prv_tsw (hp : (ev p).lvl ≠ (ev (p + 1)).lvl) {e : ℕ} (he : HasPrev ev e) :
    prv (ev ∘ tsw p) (tsw p e) = tsw p (prv ev e) := by
  have h1 := prv_lt he
  have h2 := prv_lvl he
  apply prv_eq_of
  · exact (tsw_lt_iff_of_lvl hp h2).2 h1
  · simp only [Function.comp, tsw_tsw]; exact h2
  · intro q hq hqe hl
    simp only [Function.comp, tsw_tsw] at hl
    have hl' : (ev (tsw p q)).lvl = (ev e).lvl := hl
    have a1 : prv ev e < tsw p q := by
      have := (tsw_lt_iff_of_lvl hp (h2.trans hl'.symm)).1
      rw [tsw_tsw] at this; exact this hq
    have a2 : tsw p q < e := by
      have := (tsw_lt_iff_of_lvl hp hl').1
      rw [tsw_tsw] at this; exact this hqe
    exact prv_max a1 a2 hl'

/-- If two words have the same levels everywhere, they have the same region structure. -/
theorem hasPrev_congr {ev ev' : ℕ → Ev} (h : ∀ x, (ev' x).lvl = (ev x).lvl) (e : ℕ) :
    HasPrev ev' e ↔ HasPrev ev e := by
  unfold HasPrev; simp only [h]

theorem prv_congr {ev ev' : ℕ → Ev} (h : ∀ x, (ev' x).lvl = (ev x).lvl) (e : ℕ) : prv ev' e = prv ev e := by
  unfold prv; simp only [h]

end QuiverMutation.FPSTConj
