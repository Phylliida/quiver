import QuiverMutation.FPSTConj.Words

/-!
# The braid move for double plabic fences (FPST Prop. 12.7)

FPST, proof of Prop. 12.7 (`pr:equal-braids=>move-equivalent`): the braid relation
`σ_i σ_{i+1} σ_i ↔ σ_{i+1} σ_i σ_{i+1}` is emulated on plabic fences by flip moves and one square move, so the
fence quivers are mutation equivalent. We prove the quiver statement directly from the closed form `fq` of the fence
quiver (`FPSTConj/Fence.lean`): if `w` has `σ_i σ_{i+1} σ_i` at the positions `p, p+1, p+2` and `w'` has
`σ_{i+1} σ_i σ_{i+1}` there (equal elsewhere), then the fence quiver of `w'` is the mutation of that of `w` at the
face ending at `p + 2` (between the two `σ_i`), followed by the relabelling of faces by the transposition `(p p+1)` of
right ends (`fq_braid`, `qequiv_braid`, list version `qequiv_braid_list`).

Faces are keyed by their right letter; under the move the right ends are moved by `tsw p` and the left ends by
`tsw (p + 1)` (`BrW.prv_eq`).
-/

namespace QuiverMutation.FPSTConj

open Tang

lemma wev_lvl (w : ℕ → Ltr) (x : ℕ) : (wev w x).lvl = (w x).lvl := rfl

/-- The braid-move configuration: `w` has `σ_i σ_j σ_i` at the positions `p, p+1, p+2`, `w'` has `σ_j σ_i σ_j`
there, and `w`, `w'` agree at all other positions (`i ≠ j`). -/
structure BrW (w w' : ℕ → Ltr) (p i j : ℕ) : Prop where
  ha : w p = ⟨true, i⟩
  hb : w (p + 1) = ⟨true, j⟩
  hc : w (p + 2) = ⟨true, i⟩
  ha' : w' p = ⟨true, j⟩
  hb' : w' (p + 1) = ⟨true, i⟩
  hc' : w' (p + 2) = ⟨true, j⟩
  ho : ∀ x, x ≠ p → x ≠ p + 1 → x ≠ p + 2 → w' x = w x
  hij : i ≠ j

namespace BrW

variable {w w' : ℕ → Ltr} {p i j : ℕ}

lemma symm (h : BrW w w' p i j) : BrW w' w p j i :=
  ⟨h.ha', h.hb', h.hc', h.ha, h.hb, h.hc, fun x h1 h2 h3 => (h.ho x h1 h2 h3).symm, h.hij.symm⟩

lemma la (h : BrW w w' p i j) : (w p).lvl = i := by rw [h.ha]
lemma lb (h : BrW w w' p i j) : (w (p + 1)).lvl = j := by rw [h.hb]
lemma lc (h : BrW w w' p i j) : (w (p + 2)).lvl = i := by rw [h.hc]
lemma la' (h : BrW w w' p i j) : (w' p).lvl = j := by rw [h.ha']
lemma lb' (h : BrW w w' p i j) : (w' (p + 1)).lvl = i := by rw [h.hb']
lemma lc' (h : BrW w w' p i j) : (w' (p + 2)).lvl = j := by rw [h.hc']

lemma lo (h : BrW w w' p i j) {x : ℕ} (h1 : x ≠ p) (h2 : x ≠ p + 1) (h3 : x ≠ p + 2) :
    (w' x).lvl = (w x).lvl := by rw [h.ho x h1 h2 h3]

/-- Faces of `w` go to faces of `w'` (right ends moved by `tsw p`). -/
theorem hasPrev (h : BrW w w' p i j) {e : ℕ} (he : HasPrev (wev w) e) : HasPrev (wev w') (tsw p e) := by
  obtain ⟨q, hq, hl⟩ := he
  simp only [wev_lvl] at hl
  have la := h.la; have lb := h.lb; have lc := h.lc
  have la' := h.la'; have lb' := h.lb'; have lc' := h.lc'
  have hij := h.hij
  by_cases e1 : e = p
  · subst e1; rw [tsw_left]
    refine ⟨q, by omega, ?_⟩
    simp only [wev_lvl]; rw [h.lo (by omega) (by omega) (by omega), hl, la, lb']
  by_cases e2 : e = p + 1
  · subst e2; rw [tsw_right]
    have hqp : q ≠ p := by rintro rfl; rw [la, lb] at hl; exact hij hl
    refine ⟨q, by omega, ?_⟩
    simp only [wev_lvl]; rw [h.lo hqp (by omega) (by omega), hl, lb, la']
  rw [tsw_other e1 e2]
  by_cases e3 : e = p + 2
  · subst e3; exact ⟨p, by omega, by simp only [wev_lvl]; rw [la', lc']⟩
  have hle : (w' e).lvl = (w e).lvl := h.lo e1 e2 e3
  by_cases hqw : q = p ∨ q = p + 1 ∨ q = p + 2
  · rcases hqw with hq0 | hq0 | hq0 <;> rw [hq0] at hl
    · exact ⟨p + 1, by omega, by simp only [wev_lvl]; rw [hle, ← hl, la, lb']⟩
    · exact ⟨p, by omega, by simp only [wev_lvl]; rw [hle, ← hl, lb, la']⟩
    · exact ⟨p + 1, by omega, by simp only [wev_lvl]; rw [hle, ← hl, lc, lb']⟩
  · simp only [not_or] at hqw
    exact ⟨q, hq, by simp only [wev_lvl]; rw [h.lo hqw.1 hqw.2.1 hqw.2.2, hle]; exact hl⟩

theorem hasPrev_iff (h : BrW w w' p i j) (e : ℕ) : HasPrev (wev w) e ↔ HasPrev (wev w') (tsw p e) := by
  refine ⟨h.hasPrev, fun he => ?_⟩
  have := h.symm.hasPrev he
  rwa [tsw_tsw] at this

/-- The left end of a face of `w'`: left ends are moved by `tsw (p + 1)`. -/
theorem prv_eq (h : BrW w w' p i j) {e : ℕ} (he : HasPrev (wev w) e) (hec : e ≠ p + 2) :
    prv (wev w') (tsw p e) = tsw (p + 1) (prv (wev w) e) := by
  have hy := prv_lt he
  have hyl : (w (prv (wev w) e)).lvl = (w e).lvl := prv_lvl he
  have hmax : ∀ q, prv (wev w) e < q → q < e → (w q).lvl ≠ (w e).lvl := fun q h1 h2 => prv_max h1 h2
  generalize prv (wev w) e = y at *
  have la := h.la; have lb := h.lb; have lc := h.lc
  have la' := h.la'; have lb' := h.lb'; have lc' := h.lc'
  have hij := h.hij
  by_cases e1 : e = p
  · subst e1
    rw [tsw_left, tsw_other (by omega) (by omega)]
    apply prv_eq_of (by omega)
    · simp only [wev_lvl]; rw [h.lo (by omega) (by omega) (by omega), hyl, la, lb']
    · intro q h1 h2
      simp only [wev_lvl]; rw [lb']
      by_cases hq : q = e
      · subst hq; rw [la']; exact Ne.symm hij
      · rw [h.lo hq (by omega) (by omega)]; have := hmax q h1 (by omega); rwa [la] at this
  by_cases e2 : e = p + 1
  · subst e2
    have hyp : y ≠ p := by rintro rfl; rw [la, lb] at hyl; exact hij hyl
    rw [tsw_right, tsw_other (by omega) (by omega)]
    apply prv_eq_of (by omega)
    · simp only [wev_lvl]; rw [h.lo hyp (by omega) (by omega), hyl, lb, la']
    · intro q h1 h2
      simp only [wev_lvl]; rw [la', h.lo (by omega) (by omega) (by omega)]
      have := hmax q h1 (by omega); rwa [lb] at this
  rw [tsw_other e1 e2]
  have hle : (w' e).lvl = (w e).lvl := h.lo e1 e2 hec
  by_cases hep : e < p
  · rw [tsw_other (by omega) (by omega)]
    apply prv_eq_of hy
    · simp only [wev_lvl]; rw [h.lo (by omega) (by omega) (by omega), hle, hyl]
    · intro q h1 h2
      simp only [wev_lvl]; rw [hle, h.lo (by omega) (by omega) (by omega)]; exact hmax q h1 h2
  have hep' : p + 2 < e := by omega
  by_cases y1 : y = p + 1
  · subst y1
    rw [tsw_left]
    apply prv_eq_of hep'
    · simp only [wev_lvl]; rw [lc', hle, ← hyl, lb]
    · intro q h1 h2
      simp only [wev_lvl]; rw [hle, h.lo (by omega) (by omega) (by omega)]; exact hmax q (by omega) h2
  by_cases y2 : y = p + 2
  · subst y2
    rw [tsw_right]
    apply prv_eq_of (by omega)
    · simp only [wev_lvl]; rw [lb', hle, ← hyl, lc]
    · intro q h1 h2
      simp only [wev_lvl]; rw [hle]
      by_cases hq : q = p + 2
      · subst hq; rw [lc', ← hyl, lc]; exact Ne.symm hij
      · rw [h.lo (by omega) (by omega) hq]; exact hmax q (by omega) h2
  have y0 : y ≠ p := by
    intro hy0
    rw [hy0] at hyl
    exact hmax (p + 2) (by omega) hep' (by rw [lc, ← hyl, la])
  rw [tsw_other y1 y2]
  apply prv_eq_of hy
  · simp only [wev_lvl]; rw [h.lo y0 y1 y2, hle, hyl]
  · intro q h1 h2
    simp only [wev_lvl]; rw [hle]
    by_cases hqw : q = p ∨ q = p + 1 ∨ q = p + 2
    · -- the window lies inside the interval `(y, e)`
      have hy' : y < p := by omega
      have n1 := hmax p (by omega) (by omega)
      have n2 := hmax (p + 1) (by omega) (by omega)
      rw [la] at n1; rw [lb] at n2
      rcases hqw with rfl | rfl | rfl
      · rw [la']; exact n2
      · rw [lb']; exact n1
      · rw [lc']; exact n2
    · simp only [not_or] at hqw
      rw [h.lo hqw.1 hqw.2.1 hqw.2.2]; exact hmax q h1 h2

end BrW

/-! ### The column of the face between the two equal letters -/

lemma prv_win {u : ℕ → Ltr} {p j k : ℕ} (ha : (u p).lvl = j) (hb : (u (p + 1)).lvl = k)
    (hc : (u (p + 2)).lvl = j) (hjk : j ≠ k) : prv (wev u) (p + 2) = p :=
  prv_eq_of (by omega) (by simp only [wev_lvl]; rw [ha, hc]) (fun q h1 h2 => by
    obtain rfl : q = p + 1 := by omega
    simp only [wev_lvl]; rw [hb, hc]; exact Ne.symm hjk)

lemma hasPrev_win {u : ℕ → Ltr} {p j : ℕ} (ha : (u p).lvl = j) (hc : (u (p + 2)).lvl = j) :
    HasPrev (wev u) (p + 2) := ⟨p, by omega, by simp only [wev_lvl]; rw [ha, hc]⟩

/-- **The column of the face `p + 2`** for a window `σ_j σ_k σ_j` (`|j - k| = 1`) at `p, p+1, p+2`: its neighbours
are the faces ending at `p` (`+1`), starting at `p + 2` (`-1`), ending at `p + 1` (`-1`), starting at `p + 1` (`+1`). -/
theorem fq_colK {u : ℕ → Ltr} {p j k : ℕ} (ha : u p = ⟨true, j⟩) (hb : u (p + 1) = ⟨true, k⟩)
    (hc : u (p + 2) = ⟨true, j⟩) (hjk : k = j + 1 ∨ j = k + 1) {x : ℕ} (hx : HasPrev (wev u) x)
    (hxc : x ≠ p + 2) :
    fq u x (p + 2) = (if x = p then 1 else 0) + (if prv (wev u) x = p + 1 then 1 else 0)
      - (if x = p + 1 then 1 else 0) - (if prv (wev u) x = p + 2 then 1 else 0) := by
  have la : (u p).lvl = j := by rw [ha]
  have lb : (u (p + 1)).lvl = k := by rw [hb]
  have lc : (u (p + 2)).lvl = j := by rw [hc]
  have hjk' : j ≠ k := by omega
  have hy := prv_lt hx
  have hyl : (u (prv (wev u) x)).lvl = (u x).lvl := prv_lvl hx
  have hmax : ∀ q, prv (wev u) x < q → q < x → (u q).lvl ≠ (u x).lvl := fun q h1 h2 => prv_max h1 h2
  rw [fq_eq_fqLoc, prv_win la lb lc hjk']
  generalize prv (wev u) x = y at *
  unfold fqLoc
  rw [ha, hc]
  dsimp only
  by_cases hLj : (u x).lvl = j
  · have hx1 : x ≠ p + 1 := fun h => by rw [h, lb] at hLj; exact hjk' hLj.symm
    have hy1 : y ≠ p + 1 := fun h => by rw [h, lb] at hyl; omega
    have hpos : x = p ∨ y = p + 2 ∨ x < p ∨ p + 2 < y := by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      have h2 : p + 2 < x := by omega
      have h3 : y < p + 2 := by omega
      exact hmax (p + 2) h3 h2 (by rw [lc, hLj])
    rcases hpos with h1 | h1 | h1 | h1
    · subst h1; rw [ha]
      simp (disch := omega) only [if_pos, if_neg]; simp [sgnLtr]
    · simp (disch := omega) only [if_pos, if_neg]; simp [sgnLtr]
    · simp (disch := omega) only [if_pos, if_neg]; simp
    · simp (disch := omega) only [if_pos, if_neg]; simp
  by_cases hLk : (u x).lvl = k
  · have hx0 : x ≠ p := fun h => by rw [h, la] at hLk; exact hjk' hLk
    have hy0 : y ≠ p := fun h => by rw [h, la] at hyl; omega
    have hy2 : y ≠ p + 2 := fun h => by rw [h, lc] at hyl; omega
    have hpos : x = p + 1 ∨ y = p + 1 ∨ x < p ∨ p + 2 < y := by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      have h2 : p + 1 < x := by omega
      have h3 : y < p + 1 := by omega
      exact hmax (p + 1) h3 h2 (by rw [lb, hLk])
    rcases hpos with h1 | h1 | h1 | h1
    · subst h1; rw [hb]
      rcases hjk with rfl | rfl
      · simp (disch := omega) only [if_pos, if_neg]; simp [horL, WhiteL] <;> omega
      · simp (disch := omega) only [if_pos, if_neg]; simp [horL, WhiteL] <;> omega
    · subst h1; rw [hb]
      rcases hjk with rfl | rfl
      · simp (disch := omega) only [if_pos, if_neg]; simp [horL, WhiteL] <;> omega
      · simp (disch := omega) only [if_pos, if_neg]; simp [horL, WhiteL] <;> omega
    · simp (disch := omega) only [if_pos, if_neg]; simp
    · simp (disch := omega) only [if_pos, if_neg]; simp
  · have hx0 : x ≠ p := fun h => by rw [h, la] at hLj; exact hLj rfl
    have hx1 : x ≠ p + 1 := fun h => by rw [h, lb] at hLk; exact hLk rfl
    have hy0 : y ≠ p := fun h => by rw [h, la] at hyl; omega
    have hy1 : y ≠ p + 1 := fun h => by rw [h, lb] at hyl; omega
    have hy2 : y ≠ p + 2 := fun h => by rw [h, lc] at hyl; omega
    simp (disch := omega) only [if_pos, if_neg]
    split_ifs <;> first | (exfalso; omega) | simp [horL]

/-! ### The braid move -/

/-- Indicator of the faces with an arrow into the face `p + 2` (for `σ_i σ_{i+1} σ_i`). -/
def bI (w : ℕ → Ltr) (p x : ℕ) : ℤ := if x = p ∨ prv (wev w) x = p + 1 then 1 else 0

/-- Indicator of the faces with an arrow from the face `p + 2`. -/
def bJ (w : ℕ → Ltr) (p x : ℕ) : ℤ := if x = p + 1 ∨ prv (wev w) x = p + 2 then 1 else 0

namespace BrW

variable {w w' : ℕ → Ltr} {p i j : ℕ}

/-- The five kinds of faces `≠ p + 2` of `w`, with the positions of their ends after the move. -/
lemma cls (h : BrW w w' p i j) {e : ℕ} (he : HasPrev (wev w) e) (hec : e ≠ p + 2) :
    (e = p ∧ prv (wev w) e < p ∧ tsw p e = p + 1 ∧ tsw (p + 1) (prv (wev w) e) = prv (wev w) e) ∨
    (e = p + 1 ∧ prv (wev w) e < p ∧ tsw p e = p ∧ tsw (p + 1) (prv (wev w) e) = prv (wev w) e) ∨
    (prv (wev w) e = p + 1 ∧ p + 2 < e ∧ tsw p e = e ∧ tsw (p + 1) (prv (wev w) e) = p + 2) ∨
    (prv (wev w) e = p + 2 ∧ p + 2 < e ∧ tsw p e = e ∧ tsw (p + 1) (prv (wev w) e) = p + 1) ∨
    (e ≠ p ∧ e ≠ p + 1 ∧ e ≠ p + 2 ∧ prv (wev w) e ≠ p ∧ prv (wev w) e ≠ p + 1 ∧ prv (wev w) e ≠ p + 2 ∧
      tsw p e = e ∧ tsw (p + 1) (prv (wev w) e) = prv (wev w) e) := by
  have hy := prv_lt he
  have hyl : (w (prv (wev w) e)).lvl = (w e).lvl := prv_lvl he
  have hmax : ∀ q, prv (wev w) e < q → q < e → (w q).lvl ≠ (w e).lvl := fun q h1 h2 => prv_max h1 h2
  generalize prv (wev w) e = y at *
  have la := h.la; have lb := h.lb; have lc := h.lc; have hij := h.hij
  by_cases e0 : e = p
  · subst e0
    exact Or.inl ⟨rfl, hy, tsw_left _, tsw_other (by omega) (by omega)⟩
  by_cases e1 : e = p + 1
  · subst e1
    have : y ≠ p := fun h' => by rw [h', la, lb] at hyl; exact hij hyl
    exact Or.inr (Or.inl ⟨rfl, by omega, tsw_right _, tsw_other (by omega) (by omega)⟩)
  by_cases y1 : y = p + 1
  · subst y1
    have : e ≠ p + 2 := hec
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, tsw_other e0 e1, tsw_left _⟩))
  by_cases y2 : y = p + 2
  · subst y2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, tsw_other e0 e1, tsw_right _⟩)))
  have y0 : y ≠ p := by
    intro hy0
    rw [hy0] at hyl
    exact hmax (p + 2) (by omega) (by omega) (by rw [lc, ← hyl, la])
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, e1, hec, y0, y1, y2, tsw_other e0 e1, tsw_other y1 y2⟩)))

lemma w'_tsw (h : BrW w w' p i j) {e : ℕ} (hec : e ≠ p + 2) : w' (tsw p e) = w e := by
  by_cases e0 : e = p
  · subst e0; rw [tsw_left, h.hb', h.ha]
  by_cases e1 : e = p + 1
  · subst e1; rw [tsw_right, h.ha', h.hb]
  rw [tsw_other e0 e1, h.ho e e0 e1 hec]

lemma w'_tsw1 (h : BrW w w' p i j) {y : ℕ} (hy : y ≠ p) : w' (tsw (p + 1) y) = w y := by
  by_cases y1 : y = p + 1
  · subst y1; rw [tsw_left, h.hc', h.hb]
  by_cases y2 : y = p + 2
  · subst y2; rw [show p + 2 = p + 1 + 1 by rfl, tsw_right, h.hb', h.hc]
  rw [tsw_other y1 y2, h.ho y hy y1 y2]

lemma prv_ne (h : BrW w w' p i j) {e : ℕ} (he : HasPrev (wev w) e) (hec : e ≠ p + 2) : prv (wev w) e ≠ p := by
  rcases h.cls he hec with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1, _⟩ <;> omega

/-- `fq w'` at the moved faces, in local form. -/
lemma fq_moved (h : BrW w w' p i j) {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f)
    (hec : e ≠ p + 2) (hfc : f ≠ p + 2) :
    fq w' (tsw p e) (tsw p f) = fqLoc (w (prv (wev w) e)) (w e) (w (prv (wev w) f)) (w f)
      (tsw (p + 1) (prv (wev w) e)) (tsw p e) (tsw (p + 1) (prv (wev w) f)) (tsw p f) := by
  rw [fq_eq_fqLoc, h.prv_eq he hec, h.prv_eq hf hfc, h.w'_tsw hec, h.w'_tsw hfc,
    h.w'_tsw1 (h.prv_ne he hec), h.w'_tsw1 (h.prv_ne hf hfc)]

/-- The pairs of faces whose relative position changes under the move. -/
def Special (w : ℕ → Ltr) (p e f : ℕ) : Prop :=
  (e = p ∧ f = p + 1) ∨ (e = p + 1 ∧ f = p) ∨
  (prv (wev w) e = p + 1 ∧ prv (wev w) f = p + 2) ∨ (prv (wev w) e = p + 2 ∧ prv (wev w) f = p + 1) ∨
  (e = p ∧ prv (wev w) f = p + 2) ∨ (prv (wev w) e = p + 2 ∧ f = p) ∨
  (prv (wev w) e = p + 1 ∧ f = p + 1) ∨ (e = p + 1 ∧ prv (wev w) f = p + 1)

/-- Away from the special pairs the move is a relabelling. -/
lemma fq_nonspecial (h : BrW w w' p i j) {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f)
    (hec : e ≠ p + 2) (hfc : f ≠ p + 2) (hns : ¬ Special w p e f) :
    fq w' (tsw p e) (tsw p f) = fq w e f := by
  rw [h.fq_moved he hf hec hfc, fq_eq_fqLoc]
  have ce := h.cls he hec
  have cf := h.cls hf hfc
  have hye := prv_lt he
  have hyf := prv_lt hf
  unfold Special at hns
  generalize prv (wev w) e = ye at *
  generalize prv (wev w) f = yf at *
  generalize tsw p e = e' at *
  generalize tsw p f = f' at *
  generalize tsw (p + 1) ye = ye' at *
  generalize tsw (p + 1) yf = yf' at *
  apply fqLoc_congr <;>
  rcases ce with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ |
    ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ <;>
  rcases cf with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ |
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ <;> omega

lemma corr_zero (h : BrW w w' p i j) {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f)
    (hec : e ≠ p + 2) (hfc : f ≠ p + 2) (hns : ¬ Special w p e f) :
    bI w p e * bJ w p f - bJ w p e * bI w p f = 0 := by
  have ce := h.cls he hec
  have cf := h.cls hf hfc
  unfold Special at hns
  unfold bI bJ
  generalize prv (wev w) e = ye at *
  generalize prv (wev w) f = yf at *
  rcases ce with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ |
    ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ <;>
  rcases cf with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ |
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ <;>
  first | (exfalso; omega) | (simp (disch := omega) only [if_pos, if_neg]; norm_num)

end BrW

namespace BrW

variable {w w' : ℕ → Ltr} {p i : ℕ}

lemma prv_p1_lt (h : BrW w w' p i (i + 1)) (hf : HasPrev (wev w) (p + 1)) : prv (wev w) (p + 1) < p := by
  rcases h.cls hf (by omega) with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

lemma special1 (h : BrW w w' p i (i + 1)) (he : HasPrev (wev w) p) (hf : HasPrev (wev w) (p + 1)) :
    fq w' (tsw p p) (tsw p (p + 1)) = fq w p (p + 1) + 1 := by
  rw [h.fq_moved he hf (by omega) (by omega), fq_eq_fqLoc]
  have c1 := prv_lt he
  have c2 := h.prv_p1_lt hf
  rw [tsw_left, tsw_right, tsw_other (by omega) (by omega), tsw_other (by omega) (by omega), h.ha, h.hb]
  generalize prv (wev w) p = α at *
  generalize prv (wev w) (p + 1) = β at *
  unfold fqLoc; try dsimp only
  simp (disch := omega) only [if_pos, if_neg, true_and, and_true]
  generalize (if β < α then w α else w β) = U
  by_cases hW : WhiteL (i + 1) U <;> simp only [horL, hW] <;> simp [WhiteL]

lemma special2 (h : BrW w w' p i (i + 1)) {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f)
    (h1 : prv (wev w) e = p + 1) (h2 : prv (wev w) f = p + 2) :
    fq w' (tsw p e) (tsw p f) = fq w e f + 1 := by
  have hye := prv_lt he; have hyf := prv_lt hf
  have hle : (w e).lvl = i + 1 := by
    have := prv_lvl he; rw [h1] at this; simp only [wev_lvl, h.hb] at this; omega
  have hlf : (w f).lvl = i := by
    have := prv_lvl hf; rw [h2] at this; simp only [wev_lvl, h.hc] at this; omega
  have he2 : e ≠ p + 2 := fun h' => by rw [h', h.hc] at hle; simp at hle
  rw [h.fq_moved he hf (by omega) (by omega), fq_eq_fqLoc, h1, h2,
    tsw_other (show e ≠ p by omega) (by omega), tsw_other (show f ≠ p by omega) (by omega), tsw_left,
    show p + 2 = p + 1 + 1 by rfl, tsw_right, h.hb, h.hc]
  unfold fqLoc; try dsimp only
  rw [hle, hlf]
  simp (disch := omega) only [if_pos, if_neg, true_and, and_true]
  generalize (if f < e then w f else w e) = V
  by_cases hW : WhiteL (i + 1) V <;> simp only [horL, hW] <;> simp [WhiteL]

lemma special3 (h : BrW w w' p i (i + 1)) {f : ℕ} (he : HasPrev (wev w) p) (hf : HasPrev (wev w) f)
    (h2 : prv (wev w) f = p + 2) :
    fq w' (tsw p p) (tsw p f) = fq w p f + 1 := by
  have hye := prv_lt he; have hyf := prv_lt hf
  have hlf : (w f).lvl = i := by
    have := prv_lvl hf; rw [h2] at this; simp only [wev_lvl, h.hc] at this; omega
  rw [h.fq_moved he hf (by omega) (by omega), fq_eq_fqLoc, h2,
    tsw_left, tsw_other (show f ≠ p by omega) (by omega), tsw_other (by omega) (by omega),
    show p + 2 = p + 1 + 1 by rfl, tsw_right, h.ha, h.hc]
  unfold fqLoc; try dsimp only
  rw [hlf]
  simp (disch := omega) only [if_pos, if_neg]
  simp [sgnLtr]

lemma special4 (h : BrW w w' p i (i + 1)) {e : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) (p + 1))
    (h1 : prv (wev w) e = p + 1) :
    fq w' (tsw p e) (tsw p (p + 1)) = fq w e (p + 1) + 1 := by
  have hye := prv_lt he
  have c2 := h.prv_p1_lt hf
  have hle : (w e).lvl = i + 1 := by
    have := prv_lvl he; rw [h1] at this; simp only [wev_lvl, h.hb] at this; omega
  have he2 : e ≠ p + 2 := fun h' => by rw [h', h.hc] at hle; simp at hle
  rw [h.fq_moved he hf (by omega) (by omega), fq_eq_fqLoc, h1,
    tsw_right, tsw_other (show e ≠ p by omega) (by omega), tsw_left, tsw_other (by omega) (by omega), h.hb]
  generalize prv (wev w) (p + 1) = β at *
  unfold fqLoc; try dsimp only
  rw [hle]
  simp (disch := omega) only [if_pos, if_neg]
  simp [sgnLtr]

/-- The move at the faces `≠ p + 2`: relabelling plus the mutation correction. -/
lemma fq_gen (h : BrW w w' p i (i + 1)) {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f)
    (hec : e ≠ p + 2) (hfc : f ≠ p + 2) :
    fq w' (tsw p e) (tsw p f) = fq w e f + (bI w p e * bJ w p f - bJ w p e * bI w p f) := by
  by_cases hs : Special w p e f
  · have hye := prv_lt he; have hyf := prv_lt hf
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst e; subst f
      have c2 := h.prv_p1_lt hf
      rw [h.special1 he hf]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
    · subst e; subst f
      have c2 := h.prv_p1_lt he
      rw [fq_antisymm, h.special1 hf he, fq_antisymm w (p + 1)]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
    · rw [h.special2 he hf h1 h2]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
    · rw [fq_antisymm, h.special2 hf he h2 h1, fq_antisymm w f]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
    · subst e
      rw [h.special3 he hf h2]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
    · subst f
      rw [fq_antisymm, h.special3 hf he h1, fq_antisymm w p]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
    · subst f
      have c2 := h.prv_p1_lt hf
      rw [h.special4 he hf h1]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
    · subst e
      have c2 := h.prv_p1_lt he
      rw [fq_antisymm, h.special4 hf he h2, fq_antisymm w f]
      (simp (disch := omega) only [bI, bJ, if_pos, if_neg, true_or, or_true, ite_true, ite_false]) <;> ring
  · rw [h.fq_nonspecial he hf hec hfc hs, h.corr_zero he hf hec hfc hs, add_zero]

lemma colK_w (h : BrW w w' p i (i + 1)) {x : ℕ} (hx : HasPrev (wev w) x) (hxc : x ≠ p + 2) :
    fq w x (p + 2) = bI w p x - bJ w p x := by
  rw [fq_colK h.ha h.hb h.hc (Or.inl rfl) hx hxc]
  have cx := h.cls hx hxc
  unfold bI bJ
  generalize prv (wev w) x = y at *
  rcases cx with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ |
    ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ <;> simp (disch := omega) only [if_pos, if_neg] <;> norm_num

lemma colK_w' (h : BrW w w' p i (i + 1)) {x : ℕ} (hx : HasPrev (wev w) x) (hxc : x ≠ p + 2) :
    fq w' (tsw p x) (p + 2) = -(bI w p x - bJ w p x) := by
  have hx' : tsw p x ≠ p + 2 := by
    rw [tsw_apply]; split_ifs <;> omega
  rw [fq_colK h.ha' h.hb' h.hc' (Or.inr rfl) (h.hasPrev hx) hx', h.prv_eq hx hxc]
  have cx := h.cls hx hxc
  unfold bI bJ
  generalize prv (wev w) x = y at *
  generalize tsw p x = x' at *
  rcases cx with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ |
    ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ <;> simp (disch := omega) only [if_pos, if_neg] <;> norm_num

lemma bIJ (h : BrW w w' p i (i + 1)) {x : ℕ} (hx : HasPrev (wev w) x) :
    (bI w p x = 0 ∨ bI w p x = 1) ∧ (bJ w p x = 0 ∨ bJ w p x = 1) ∧ bI w p x * bJ w p x = 0 := by
  have := prv_lt hx
  unfold bI bJ
  refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, ?_⟩
  split_ifs <;> first | (exfalso; omega) | simp

/-- **Braid move** (FPST, proof of Prop. 12.7): replacing `σ_i σ_{i+1} σ_i` at the positions `p, p+1, p+2` by
`σ_{i+1} σ_i σ_{i+1}` mutates the fence quiver at the face ending at `p + 2` and relabels the faces by the
transposition `(p p+1)` of their right ends. -/
theorem fq_braid (h : BrW w w' p i (i + 1)) {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f) :
    fq w' (tsw p e) (tsw p f) =
      if e = p + 2 ∨ f = p + 2 then -fq w e f
      else fq w e f + pos (fq w e (p + 2)) * pos (fq w (p + 2) f) -
        pos (-fq w e (p + 2)) * pos (-fq w (p + 2) f) := by
  have t2 : tsw p (p + 2) = p + 2 := tsw_other (by omega) (by omega)
  by_cases hec : e = p + 2
  · rw [if_pos (Or.inl hec)]
    subst hec
    by_cases hfc : f = p + 2
    · subst hfc; rw [t2, fq_self, fq_self]; ring
    · rw [t2, fq_antisymm w' (tsw p f) (p + 2), h.colK_w' hf hfc, fq_antisymm w f (p + 2), h.colK_w hf hfc]
  · by_cases hfc : f = p + 2
    · rw [if_pos (Or.inr hfc)]; subst hfc
      rw [t2, h.colK_w' he hec, h.colK_w he hec]
    · rw [if_neg (by tauto), h.fq_gen he hf hec hfc, h.colK_w he hec, fq_antisymm w f (p + 2),
        h.colK_w hf hfc]
      obtain ⟨a1, g1, x1⟩ := h.bIJ he
      obtain ⟨a2, g2, x2⟩ := h.bIJ hf
      have key := pos_arith (Or.inl rfl) a1 g1 a2 g2 x1 x2
      simp only [one_mul, neg_neg] at key ⊢
      linarith

end BrW

/-- **Braid move as a mutation equivalence** (one mutation and a relabelling). -/
theorem qequiv_braid {w w' : ℕ → Ltr} {N p i : ℕ} (hpN : p + 2 < N) (h : BrW w w' p i (i + 1)) :
    QEquiv (fenceQuiver w N) (fenceQuiver w' N) := by
  let e : Face w N ≃ Face w' N := faceEquiv (tsw p) (tsw_lt_iff_N (by omega)) (fun x => h.hasPrev_iff x)
  let k : Face w N := ⟨⟨p + 2, hpN⟩, hasPrev_win h.la h.lc⟩
  have hm : gmutate k (fenceQuiver w N) = (fenceQuiver w' N).submatrix e e := by
    ext a b
    simp only [gmutate, Matrix.submatrix_apply, fenceQuiver, e, faceEquiv, Equiv.coe_fn_mk]
    rw [h.fq_braid a.2 b.2]
    have ha : a = k ↔ (a : ℕ) = p + 2 := by
      constructor
      · rintro rfl; rfl
      · intro h; apply Subtype.ext; apply Fin.ext; exact h
    have hb : b = k ↔ (b : ℕ) = p + 2 := by
      constructor
      · rintro rfl; rfl
      · intro h; apply Subtype.ext; apply Fin.ext; exact h
    simp only [ha, hb]
    rfl
  exact (QEquiv.of_gmutate k).trans (QEquiv.of_eq_submatrix e hm)

lemma toW_win_out (u v : List Ltr) (a b c a' b' c' : Ltr) {x : ℕ} (h1 : x ≠ u.length)
    (h2 : x ≠ u.length + 1) (h3 : x ≠ u.length + 2) :
    toW (u ++ [a', b', c'] ++ v) x = toW (u ++ [a, b, c] ++ v) x := by
  simp only [toW, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge x u.length with h | h
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right h, List.getElem?_append_right h]
    obtain ⟨k, hk⟩ : ∃ k, x - u.length = k + 3 := ⟨x - u.length - 3, by omega⟩
    rw [hk]; simp

lemma toW_win (u v : List Ltr) (a b c : Ltr) :
    toW (u ++ [a, b, c] ++ v) u.length = a ∧ toW (u ++ [a, b, c] ++ v) (u.length + 1) = b ∧
      toW (u ++ [a, b, c] ++ v) (u.length + 2) = c := by
  simp [toW, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]

/-- **Braid move on fence words** (FPST Prop. 12.7, quiver version): `u σ_i σ_{i+1} σ_i v` and
`u σ_{i+1} σ_i σ_{i+1} v` have mutation equivalent fence quivers (one mutation and a relabelling). -/
theorem qequiv_braid_list (u v : List Ltr) (i : ℕ) :
    QEquiv (FQ (u ++ [⟨true, i⟩, ⟨true, i + 1⟩, ⟨true, i⟩] ++ v))
      (FQ (u ++ [⟨true, i + 1⟩, ⟨true, i⟩, ⟨true, i + 1⟩] ++ v)) := by
  unfold FQ
  have hl : (u ++ [(⟨true, i + 1⟩ : Ltr), ⟨true, i⟩, ⟨true, i + 1⟩] ++ v).length =
      (u ++ [(⟨true, i⟩ : Ltr), ⟨true, i + 1⟩, ⟨true, i⟩] ++ v).length := by simp
  rw [hl]
  obtain ⟨h1, h2, h3⟩ := toW_win u v ⟨true, i⟩ ⟨true, i + 1⟩ ⟨true, i⟩
  obtain ⟨h1', h2', h3'⟩ := toW_win u v ⟨true, i + 1⟩ ⟨true, i⟩ ⟨true, i + 1⟩
  exact qequiv_braid (by simp)
    ⟨h1, h2, h3, h1', h2', h3', fun x a b c => toW_win_out u v _ _ _ _ _ _ a b c, by omega⟩

end QuiverMutation.FPSTConj
