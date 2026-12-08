import QuiverMutation.FPSTConj.Fence

/-!
# End letters and the square move

* `fq_last`, `fq_first`: the type (`σ`/`τ`) of the last letter (position `N - 1`) or of the first letter
  (position `0`) of a fence word does not affect the quiver (FPST, proof of Lemma 12.6: tail removal/attachment).
* `fq_square`: exchanging two adjacent letters `σ_l τ_l ↔ τ_l σ_l` mutates the quiver at the face between them
  (FPST, proof of Lemma 12.6: square move).
-/

namespace QuiverMutation.FPSTConj

variable {w w' : ℕ → Ltr}

lemma prv_eq_of_lvl (h : ∀ x, (w' x).lvl = (w x).lvl) (e : ℕ) : prv (wev w') e = prv (wev w) e :=
  prv_congr (fun x => h x) e

lemma hasPrev_iff_of_lvl (h : ∀ x, (w' x).lvl = (w x).lvl) (e : ℕ) : HasPrev (wev w') e ↔ HasPrev (wev w) e :=
  hasPrev_congr (fun x => h x) e

/-- Changing the type of the last letter does not change the quiver entries. -/
theorem fq_last {N : ℕ} (hlvl : ∀ x, (w' x).lvl = (w x).lvl) (hag : ∀ x, x + 1 < N → w' x = w x)
    {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f) (heN : e < N) (hfN : f < N) :
    fq w' e f = fq w e f := by
  rw [fq_eq_fqLoc, fq_eq_fqLoc, prv_eq_of_lvl hlvl, prv_eq_of_lvl hlvl]
  have hae := prv_lt he
  have hbf := prv_lt hf
  rw [hag _ (by omega), hag (prv (wev w) f) (by omega)]
  generalize prv (wev w) e = a at *
  generalize prv (wev w) f = b at *
  have hE : (w' e).lvl = (w e).lvl := hlvl e
  have hF : (w' f).lvl = (w f).lvl := hlvl f
  by_cases h1 : e + 1 < N <;> by_cases h2 : f + 1 < N
  · rw [hag e h1, hag f h2]
  · -- f = N - 1, e < f
    rw [hag e h1]
    unfold fqLoc
    rw [hF]
    simp only [show ¬ a = f by omega, show ¬ f < e by omega, show e < f by omega, and_false, if_false,
      if_true]
  · rw [hag f h2]
    unfold fqLoc
    rw [hE]
    simp only [show ¬ b = e by omega, show ¬ e < f by omega, show f < e by omega, and_false, if_false,
      if_true]
  · have hef : e = f := by omega
    subst hef
    have hb : b ≠ e := by omega
    have ha : a ≠ e := by omega
    unfold fqLoc
    simp [hb, ha]

/-- Changing the type of the first letter does not change the quiver entries. -/
theorem fq_first (hlvl : ∀ x, (w' x).lvl = (w x).lvl) (hag : ∀ x, x ≠ 0 → w' x = w x)
    {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f) :
    fq w' e f = fq w e f := by
  rw [fq_eq_fqLoc, fq_eq_fqLoc, prv_eq_of_lvl hlvl, prv_eq_of_lvl hlvl]
  have hae := prv_lt he
  have hbf := prv_lt hf
  rw [hag e (by omega), hag f (by omega)]
  have hla : (w (prv (wev w) e)).lvl = (w e).lvl := prv_lvl he
  have hlb : (w (prv (wev w) f)).lvl = (w f).lvl := prv_lvl hf
  generalize prv (wev w) e = a at *
  generalize prv (wev w) f = b at *
  have hA : (w' a).lvl = (w a).lvl := hlvl a
  have hB : (w' b).lvl = (w b).lvl := hlvl b
  by_cases h1 : a = 0 <;> by_cases h2 : b = 0
  · subst h1; subst h2
    unfold fqLoc
    rw [if_neg (show ¬ ((w f).lvl = (w e).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((w e).lvl = (w f).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((w f).lvl = (w e).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((w e).lvl = (w f).lvl + 1 ∧ _) by omega)]
  · subst h1
    rw [hag b h2]
    unfold fqLoc
    simp only [show ¬ b < 0 by omega, show 0 < b by omega, if_true, if_false]
  · subst h2
    rw [hag a h1]
    unfold fqLoc
    simp only [show ¬ a < 0 by omega, show 0 < a by omega, if_true, if_false]
  · rw [hag a h1, hag b h2]

/-! ### The square move: local changes -/

/-- Flip the type of a letter. -/
def Ltr.flip (A : Ltr) : Ltr := ⟨!A.sig, A.lvl⟩

lemma horL_flip_right (s : ℕ) (U V : Ltr) (hV : V.lvl + 1 = s) :
    horL s U V.flip - horL s U V = sgnLtr V := by
  obtain ⟨us, ul⟩ := U
  obtain ⟨vs, vl⟩ := V
  simp only at *
  subst_vars
  cases us <;> cases vs <;> simp only [horL, WhiteL, sgnLtr, Ltr.flip, Bool.not_true, Bool.not_false] <;>
    split_ifs <;> simp_all <;> omega

lemma horL_flip_right' (s : ℕ) (U V : Ltr) (hV : V.lvl = s) :
    horL s U V.flip - horL s U V = -sgnLtr V := by
  obtain ⟨us, ul⟩ := U
  obtain ⟨vs, vl⟩ := V
  simp only at *
  subst_vars
  cases us <;> cases vs <;> simp only [horL, WhiteL, sgnLtr, Ltr.flip, Bool.not_true, Bool.not_false] <;>
    split_ifs <;> simp_all <;> omega

lemma horL_flip_left (s : ℕ) (U V : Ltr) (hU : U.lvl + 1 = s) :
    horL s U.flip V - horL s U V = -sgnLtr U := by
  obtain ⟨us, ul⟩ := U
  obtain ⟨vs, vl⟩ := V
  simp only at *
  subst_vars
  cases us <;> cases vs <;> simp only [horL, WhiteL, sgnLtr, Ltr.flip, Bool.not_true, Bool.not_false] <;>
    split_ifs <;> simp_all <;> omega

lemma horL_flip_left' (s : ℕ) (U V : Ltr) (hU : U.lvl = s) :
    horL s U.flip V - horL s U V = sgnLtr U := by
  obtain ⟨us, ul⟩ := U
  obtain ⟨vs, vl⟩ := V
  simp only at *
  subst_vars
  cases us <;> cases vs <;> simp only [horL, WhiteL, sgnLtr, Ltr.flip, Bool.not_true, Bool.not_false] <;>
    split_ifs <;> simp_all <;> omega

set_option maxHeartbeats 2000000 in
/-- (T-A) the face `e` ends at `p` and its right letter flips. -/
lemma fqLoc_flipE {A E B F : Ltr} {a p b f : ℕ} (hap : a < p) (hbf : b < f) (hbp : b ≠ p) (hfp : f ≠ p)
    (hfp1 : f ≠ p + 1) :
    fqLoc A E.flip B F a p b f - fqLoc A E B F a p b f =
      if (F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p < f then sgnLtr E else 0 := by
  have H1 : ∀ U, F.lvl = E.lvl + 1 → horL F.lvl U E.flip - horL F.lvl U E = sgnLtr E :=
    fun U h => horL_flip_right _ U E (by omega)
  have H2 : ∀ U, horL E.lvl U E.flip - horL E.lvl U E = -sgnLtr E := fun U => horL_flip_right' _ U E rfl
  have hEl : E.flip.lvl = E.lvl := rfl
  unfold fqLoc
  rw [hEl]
  rw [if_neg (show ¬ (F.lvl = E.lvl ∧ b = p) by omega), if_neg (show ¬ (F.lvl = E.lvl ∧ b = p) by omega)]
  generalize (if E.lvl = F.lvl ∧ a = f then sgnLtr F else 0) = T2
  rw [max_comm b a, min_comm f p]
  by_cases h1 : F.lvl = E.lvl + 1
  · rw [if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ _) by omega), if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ _) by omega)]
    by_cases h2 : max a b < min p f
    · have hbp' : b < p := by simp only [max_lt_iff, lt_min_iff] at h2; omega
      by_cases hpf : p < f
      swap
      · rw [if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p < f) by omega)]
        simp only [if_neg hpf]; ring
      rw [if_pos (show F.lvl = E.lvl + 1 ∧ max a b < min p f from ⟨h1, h2⟩),
        if_pos (show F.lvl = E.lvl + 1 ∧ max a b < min p f from ⟨h1, h2⟩),
        if_pos (show (F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p < f from ⟨Or.inl h1, hbp', hpf⟩)]
      simp only [if_pos hpf]
      have := H1 (if b < a then A else B) h1
      linarith
    · rw [if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ max a b < min p f) from fun h => h2 h.2),
        if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ max a b < min p f) from fun h => h2 h.2),
        if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p < f) by
          rintro ⟨-, h3, h4⟩; apply h2; simp only [max_lt_iff, lt_min_iff]; omega)]
      ring
  · rw [if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ _) by omega), if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ _) by omega)]
    by_cases h1' : E.lvl = F.lvl + 1
    · by_cases h2 : max a b < min p f
      · have hbp' : b < p := by simp only [max_lt_iff, lt_min_iff] at h2; omega
        by_cases hpf : p < f
        swap
        · rw [if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p < f) by omega)]
          simp only [if_pos (show f < p by omega)]; ring
        rw [if_pos (show E.lvl = F.lvl + 1 ∧ max a b < min p f from ⟨h1', h2⟩),
          if_pos (show E.lvl = F.lvl + 1 ∧ max a b < min p f from ⟨h1', h2⟩),
          if_pos (show (F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p < f from ⟨Or.inr (by omega), hbp', hpf⟩)]
        simp only [if_neg (show ¬ f < p by omega)]
        have := H2 (if a < b then B else A)
        linarith
      · rw [if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max a b < min p f) from fun h => h2 h.2),
          if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max a b < min p f) from fun h => h2 h.2),
          if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p < f) by
            rintro ⟨-, h3, h4⟩; apply h2; simp only [max_lt_iff, lt_min_iff]; omega)]
        ring
    · rw [if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ _) by omega), if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ _) by omega),
        if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ _) by omega)]
      ring

set_option maxHeartbeats 2000000 in
/-- (T-C) the face `e` starts at `p + 1` and its left letter flips. -/
lemma fqLoc_flipA {A E B F : Ltr} {p e b f : ℕ} (hAE : A.lvl = E.lvl) (hpe : p + 1 < e) (hbf : b < f)
    (hbp : b ≠ p) (hbp1 : b ≠ p + 1) (hfp : f ≠ p) (hfp1 : f ≠ p + 1) :
    fqLoc A.flip E B F (p + 1) e b f - fqLoc A E B F (p + 1) e b f =
      if (F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p + 1 < f then -sgnLtr A else 0 := by
  unfold fqLoc
  generalize (if F.lvl = E.lvl ∧ b = e then sgnLtr E else 0) = T1
  generalize (if E.lvl = F.lvl ∧ p + 1 = f then sgnLtr F else 0) = T2
  rw [max_comm b (p + 1), min_comm f e]
  by_cases hb : b < p
  · by_cases hf : p + 1 < f
    · have hov : max (p + 1) b < min e f := by simp only [max_lt_iff, lt_min_iff]; omega
      rw [if_pos (show b < p + 1 by omega), if_pos (show b < p + 1 by omega),
        if_neg (show ¬ p + 1 < b by omega), if_neg (show ¬ p + 1 < b by omega)]
      by_cases h1 : F.lvl = E.lvl + 1
      · rw [if_pos (show F.lvl = E.lvl + 1 ∧ max (p + 1) b < min e f from ⟨h1, hov⟩),
          if_pos (show F.lvl = E.lvl + 1 ∧ max (p + 1) b < min e f from ⟨h1, hov⟩),
          if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f) by omega),
          if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f) by omega),
          if_pos (show (F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p + 1 < f from ⟨Or.inl h1, hb, hf⟩)]
        have := horL_flip_left F.lvl A (if e < f then E else F) (by omega)
        linarith
      · rw [if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ max (p + 1) b < min e f) by omega),
          if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ max (p + 1) b < min e f) by omega)]
        by_cases h1' : E.lvl = F.lvl + 1
        · rw [if_pos (show E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f from ⟨h1', hov⟩),
            if_pos (show E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f from ⟨h1', hov⟩),
            if_pos (show (F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p + 1 < f from
              ⟨Or.inr (by omega), hb, hf⟩)]
          have := horL_flip_left' E.lvl A (if f < e then F else E) hAE
          linarith
        · rw [if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f) by omega),
            if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f) by omega),
            if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p + 1 < f) by omega)]
          ring
    · have hov : ¬ max (p + 1) b < min e f := by simp only [max_lt_iff, lt_min_iff]; omega
      rw [if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ max (p + 1) b < min e f) from fun h => hov h.2),
        if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ max (p + 1) b < min e f) from fun h => hov h.2),
        if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f) from fun h => hov h.2),
        if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max (p + 1) b < min e f) from fun h => hov h.2),
        if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p + 1 < f) by omega)]
      ring
  · rw [if_neg (show ¬ b < p + 1 by omega), if_neg (show ¬ b < p + 1 by omega),
      if_pos (show p + 1 < b by omega), if_pos (show p + 1 < b by omega),
      if_neg (show ¬ ((F.lvl = E.lvl + 1 ∨ F.lvl + 1 = E.lvl) ∧ b < p ∧ p + 1 < f) by omega)]
    ring

/-! ### General facts on `fq` -/

lemma fq_antisymm (w : ℕ → Ltr) (e f : ℕ) : fq w f e = -fq w e f := by
  rw [fq_eq_fqLoc, fq_eq_fqLoc, fqLoc_antisymm]

lemma fq_self (w : ℕ → Ltr) (e : ℕ) : fq w e e = 0 := by
  have := fq_antisymm w e e; omega

/-- Two faces at the same level with the same left end coincide. -/
lemma face_eq_of_prv {ev : ℕ → Ev} {e f : ℕ} (he : HasPrev ev e) (hf : HasPrev ev f)
    (hl : (ev e).lvl = (ev f).lvl) (hp : prv ev e = prv ev f) : e = f := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact prv_max (show prv ev f < e by rw [← hp]; exact prv_lt he) h hl
  · exact prv_max (show prv ev e < f by rw [hp]; exact prv_lt hf) h hl.symm

/-! ### The square move -/

section square

variable {w : ℕ → Ltr} {p : ℕ}

lemma sq_flip_p (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) :
    w (p + 1) = (w p).flip := by
  cases h1 : w p; cases h2 : w (p + 1)
  rw [h1, h2] at hl hs; simp only at hl hs; subst hl
  simp only [Ltr.flip, Ltr.mk.injEq, and_true]; cases ‹Bool› <;> simp_all

lemma sq_flip_p1 (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) :
    w p = (w (p + 1)).flip := by
  rw [sq_flip_p hl hs]; simp [Ltr.flip]

lemma sq_lvl (hl : (w p).lvl = (w (p + 1)).lvl) (x : ℕ) : ((w ∘ tsw p) x).lvl = (w x).lvl := by
  simp only [Function.comp]; rw [tsw_apply]; split_ifs with h1 h2
  · subst h1; exact hl.symm
  · subst h2; exact hl
  · rfl

lemma sgn_flip (W : Ltr) : sgnLtr W.flip = -sgnLtr W := by
  obtain ⟨s, l⟩ := W; cases s <;> simp [sgnLtr, Ltr.flip]

lemma horL_top_flip (W : Ltr) : horL (W.lvl + 1) W W.flip = sgnLtr W := by
  obtain ⟨s, l⟩ := W; cases s <;> simp [horL, WhiteL, sgnLtr, Ltr.flip]

lemma horL_bot_flip (W : Ltr) : horL W.lvl W W.flip = -sgnLtr W := by
  obtain ⟨s, l⟩ := W; cases s <;> simp [horL, WhiteL, sgnLtr, Ltr.flip]

lemma sgn_pair (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) :
    sgnLtr (w (p + 1)) = -sgnLtr (w p) := by
  rw [sq_flip_p hl hs]; exact sgn_flip _

lemma horL_pair_top (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) :
    horL ((w p).lvl + 1) (w p) (w (p + 1)) = sgnLtr (w p) := by
  rw [sq_flip_p hl hs]; exact horL_top_flip _

lemma horL_pair_bot (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) :
    horL (w p).lvl (w p) (w (p + 1)) = -sgnLtr (w p) := by
  rw [sq_flip_p hl hs]; exact horL_bot_flip _

lemma hasPrev_p1 (hl : (w p).lvl = (w (p + 1)).lvl) : HasPrev (wev w) (p + 1) := ⟨p, by omega, hl⟩

lemma prv_p1 (hl : (w p).lvl = (w (p + 1)).lvl) : prv (wev w) (p + 1) = p :=
  prv_eq_of (by omega) hl (fun q h1 h2 => by omega)

/-- A face whose left end is `p` is the face `p + 1`. -/
lemma eq_p1_of_prv (hl : (w p).lvl = (w (p + 1)).lvl) {e : ℕ} (he : HasPrev (wev w) e)
    (ha : prv (wev w) e = p) : e = p + 1 := by
  by_contra hne
  have h1 := prv_lt he
  have h2 := prv_lvl he
  rw [ha] at h1 h2
  exact prv_max (show prv (wev w) e < p + 1 by omega) (show p + 1 < e by omega)
    (show (wev w (p + 1)).lvl = (wev w e).lvl from hl.symm.trans h2)

/-- The predicate "`x` is a neighbour of the face `p+1` across a horizontal edge" (`G` or `H`). -/
def GH (w : ℕ → Ltr) (p x : ℕ) : Prop :=
  ((w x).lvl = (w p).lvl + 1 ∨ (w x).lvl + 1 = (w p).lvl) ∧ prv (wev w) x < p ∧ p + 1 < x

instance (w : ℕ → Ltr) (p x : ℕ) : Decidable (GH w p x) := by unfold GH; infer_instance

/-- The column of the face `p + 1`. -/
lemma fq_col (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) {x : ℕ}
    (hx : HasPrev (wev w) x) (hxk : x ≠ p + 1) :
    fq w x (p + 1) = (if x = p then sgnLtr (w p) else 0) + (if prv (wev w) x = p + 1 then sgnLtr (w p) else 0)
      - (if ((w x).lvl = (w p).lvl + 1 ∨ (w x).lvl + 1 = (w p).lvl) ∧ prv (wev w) x < p ∧ p + 1 < x
          then sgnLtr (w p) else 0) := by
  have hap : prv (wev w) x ≠ p := fun h => hxk (eq_p1_of_prv hl hx h)
  have hax := prv_lt hx
  have hla : (w (prv (wev w) x)).lvl = (w x).lvl := prv_lvl hx
  rw [fq_eq_fqLoc, prv_p1 hl]
  generalize prv (wev w) x = a at *
  unfold fqLoc
  have hT := horL_pair_top hl hs
  have hB := horL_pair_bot hl hs
  have hsg := sgn_pair hl hs
  by_cases h1 : x = p
  · subst x
    rw [if_pos rfl, if_neg (show ¬ a = p + 1 by omega),
      if_neg (show ¬ (((w p).lvl = (w p).lvl + 1 ∨ (w p).lvl + 1 = (w p).lvl) ∧ _) by omega),
      if_pos (show (w (p + 1)).lvl = (w p).lvl ∧ p = p from ⟨hl.symm, rfl⟩),
      if_neg (show ¬ ((w p).lvl = (w (p + 1)).lvl ∧ a = p + 1) by omega),
      if_neg (show ¬ ((w (p + 1)).lvl = (w p).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((w p).lvl = (w (p + 1)).lvl + 1 ∧ _) by omega)]
    ring
  · rw [if_neg (show ¬ ((w (p + 1)).lvl = (w x).lvl ∧ p = x) by omega), if_neg h1]
    have e2 : (if (w x).lvl = (w (p + 1)).lvl ∧ a = p + 1 then sgnLtr (w (p + 1)) else 0) =
        -(if a = p + 1 then sgnLtr (w p) else 0) := by
      by_cases ha1 : a = p + 1
      · subst ha1; rw [if_pos ⟨hla.symm, rfl⟩, if_pos rfl, hsg]
      · rw [if_neg (fun h => ha1 h.2), if_neg ha1]; ring
    rw [e2]
    by_cases h3 : (w x).lvl + 1 = (w p).lvl ∧ a < p ∧ p + 1 < x
    · rw [if_pos (show (w (p + 1)).lvl = (w x).lvl + 1 ∧ max a p < min x (p + 1) by
          simp only [max_lt_iff, lt_min_iff]; omega),
        if_neg (show ¬ ((w x).lvl = (w (p + 1)).lvl + 1 ∧ _) by omega),
        if_pos (show ((w x).lvl = (w p).lvl + 1 ∨ (w x).lvl + 1 = (w p).lvl) ∧ a < p ∧ p + 1 < x by omega),
        if_neg (show ¬ p < a by omega), if_neg (show ¬ x < p + 1 by omega), if_neg (show ¬ a = p + 1 by omega),
        ← hl, hB]
      ring
    · by_cases h4 : (w x).lvl = (w p).lvl + 1 ∧ a < p ∧ p + 1 < x
      · rw [if_neg (show ¬ ((w (p + 1)).lvl = (w x).lvl + 1 ∧ _) by omega),
          if_pos (show (w x).lvl = (w (p + 1)).lvl + 1 ∧ max p a < min (p + 1) x by
            simp only [max_lt_iff, lt_min_iff]; omega),
          if_pos (show ((w x).lvl = (w p).lvl + 1 ∨ (w x).lvl + 1 = (w p).lvl) ∧ a < p ∧ p + 1 < x by omega),
          if_pos (show a < p by omega), if_pos (show p + 1 < x by omega), if_neg (show ¬ a = p + 1 by omega),
          h4.1, hT]
        ring
      · rw [if_neg (show ¬ ((w (p + 1)).lvl = (w x).lvl + 1 ∧ max a p < min x (p + 1)) by
            simp only [max_lt_iff, lt_min_iff]; omega),
          if_neg (show ¬ ((w x).lvl = (w (p + 1)).lvl + 1 ∧ max p a < min (p + 1) x) by
            simp only [max_lt_iff, lt_min_iff]; omega),
          if_neg (show ¬ (((w x).lvl = (w p).lvl + 1 ∨ (w x).lvl + 1 = (w p).lvl) ∧ a < p ∧ p + 1 < x) by omega)]
        ring

lemma fqLoc_same_zero {A E B F : Ltr} {a e b f : ℕ} (hl : E.lvl = F.lvl) (h1 : b ≠ e) (h2 : a ≠ f) :
    fqLoc A E B F a e b f = 0 := by
  unfold fqLoc
  rw [if_neg (show ¬ (F.lvl = E.lvl ∧ b = e) by omega), if_neg (show ¬ (E.lvl = F.lvl ∧ a = f) by omega),
    if_neg (show ¬ (F.lvl = E.lvl + 1 ∧ _) by omega), if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ _) by omega)]
  ring

lemma sq_prv (hl : (w p).lvl = (w (p + 1)).lvl) (x : ℕ) : prv (wev (w ∘ tsw p)) x = prv (wev w) x :=
  prv_eq_of_lvl (sq_lvl hl) x

lemma sq_hasPrev (hl : (w p).lvl = (w (p + 1)).lvl) (x : ℕ) :
    HasPrev (wev (w ∘ tsw p)) x ↔ HasPrev (wev w) x := hasPrev_iff_of_lvl (sq_lvl hl) x

lemma sq_other {x : ℕ} (h1 : x ≠ p) (h2 : x ≠ p + 1) : (w ∘ tsw p) x = w x := by
  simp only [Function.comp, tsw_other h1 h2]

lemma sq_at_p : (w ∘ tsw p) p = w (p + 1) := by simp only [Function.comp, tsw_left]

lemma sq_at_p1 : (w ∘ tsw p) (p + 1) = w p := by simp only [Function.comp, tsw_right]

/-- The indicator "`x` is the left or right neighbour of the face `p+1` at its level". -/
def acI (w : ℕ → Ltr) (p x : ℕ) : ℤ := if x = p ∨ prv (wev w) x = p + 1 then 1 else 0

/-- The indicator of the neighbours across horizontal edges. -/
def ghI (w : ℕ → Ltr) (p x : ℕ) : ℤ :=
  if ((w x).lvl = (w p).lvl + 1 ∨ (w x).lvl + 1 = (w p).lvl) ∧ prv (wev w) x < p ∧ p + 1 < x then 1 else 0

set_option maxHeartbeats 2000000 in
/-- The change of the entries in the row of a neighbour `e` of the face `p + 1` at its level. -/
lemma fq_sq_change_AC (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) {e f : ℕ}
    (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f) (hek : e ≠ p + 1) (hfk : f ≠ p + 1)
    (hAC : e = p ∨ prv (wev w) e = p + 1) :
    fq (w ∘ tsw p) e f = fq w e f + sgnLtr (w p) * ghI w p f := by
  have hae := prv_lt he
  have hbf := prv_lt hf
  have hla : (w (prv (wev w) e)).lvl = (w e).lvl := prv_lvl he
  have hlb : (w (prv (wev w) f)).lvl = (w f).lvl := prv_lvl hf
  have hap : prv (wev w) e ≠ p := fun h => hek (eq_p1_of_prv hl he h)
  have hbp : prv (wev w) f ≠ p := fun h => hfk (eq_p1_of_prv hl hf h)
  have hflip := sq_flip_p hl hs
  have hflip1 := sq_flip_p1 hl hs
  have hsg := sgn_pair hl hs
  -- the case analysis on the roles of `e` and `f`
  by_cases hA : e = p
  · subst hA
    by_cases hfA : f = e
    · subst hfA; rw [fq_self, fq_self]; simp only [ghI]; rw [if_neg (by omega)]; ring
    by_cases hfC : prv (wev w) f = e + 1
    · -- `f` is the right neighbour: both entries vanish
      have hlf : (w f).lvl = (w e).lvl := by rw [← hlb, hfC]; exact hl.symm
      rw [fq_eq_fqLoc, fq_eq_fqLoc, sq_prv hl, sq_prv hl, hfC]
      rw [fqLoc_same_zero (by rw [sq_lvl hl, sq_lvl hl]; exact hlf.symm) (by omega) (by omega),
        fqLoc_same_zero hlf.symm (by omega) (by omega)]
      simp only [ghI]; rw [if_neg (by omega)]; ring
    · have hf1 : f ≠ e + 1 := hfk
      rw [fq_eq_fqLoc, fq_eq_fqLoc, sq_prv hl, sq_prv hl, sq_other (by omega) (by omega), sq_at_p,
        sq_other hbp hfC, sq_other hfA hf1, hflip]
      have := fqLoc_flipE (A := w (prv (wev w) e)) (E := w e) (B := w (prv (wev w) f)) (F := w f) hae hbf hbp
        hfA hf1
      have hgh : ghI w e f = if ((w f).lvl = (w e).lvl + 1 ∨ (w f).lvl + 1 = (w e).lvl) ∧ prv (wev w) f < e ∧
          e < f then 1 else 0 := by
        unfold ghI; congr 1; apply propext; omega
      rw [hgh]
      split_ifs at this ⊢ <;> linarith
  by_cases hC : prv (wev w) e = p + 1
  · have hle : (w e).lvl = (w p).lvl := by rw [← hla, hC]; exact hl.symm
    by_cases hfA : f = p
    · subst hfA
      rw [fq_eq_fqLoc, fq_eq_fqLoc, sq_prv hl, sq_prv hl, hC]
      rw [fqLoc_same_zero (by rw [sq_lvl hl, sq_lvl hl]; exact hle) (by omega) (by omega),
        fqLoc_same_zero hle (by omega) (by omega)]
      simp only [ghI]; rw [if_neg (by omega)]; ring
    by_cases hfC : prv (wev w) f = p + 1
    · have hef : e = f := face_eq_of_prv he hf (by
        show (w e).lvl = (w f).lvl
        rw [← hla, ← hlb, hC, hfC]) (hC.trans hfC.symm)
      subst hef; rw [fq_self, fq_self]; simp only [ghI]; rw [if_neg (by omega)]; ring
    · have he1 : p + 1 < e := by omega
      rw [fq_eq_fqLoc, fq_eq_fqLoc, sq_prv hl, sq_prv hl, hC, sq_at_p1, sq_other (by omega) hek,
        sq_other hbp hfC, sq_other hfA hfk, hflip1]
      have := fqLoc_flipA (A := w (p + 1)) (E := w e) (B := w (prv (wev w) f)) (F := w f)
        (by rw [hle]; exact hl.symm) he1 hbf hbp hfC hfA hfk
      have hgh : ghI w p f = if ((w f).lvl = (w e).lvl + 1 ∨ (w f).lvl + 1 = (w e).lvl) ∧ prv (wev w) f < p ∧
          p + 1 < f then 1 else 0 := by
        unfold ghI; rw [hle]
      have h2 : sgnLtr (w (p + 1)).flip = sgnLtr (w p) := by rw [sgn_flip, hsg]; ring
      rw [hgh, h2]
      rw [hsg] at this
      split_ifs at this ⊢ <;> linarith
  · exact absurd hAC (by tauto)

/-- The change of the entries not involving the face `p + 1`. -/
lemma fq_sq_change (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) {e f : ℕ}
    (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f) (hek : e ≠ p + 1) (hfk : f ≠ p + 1) :
    fq (w ∘ tsw p) e f = fq w e f + sgnLtr (w p) * (acI w p e * ghI w p f - ghI w p e * acI w p f) := by
  have hap : prv (wev w) e ≠ p := fun h => hek (eq_p1_of_prv hl he h)
  have hbp : prv (wev w) f ≠ p := fun h => hfk (eq_p1_of_prv hl hf h)
  have hla : (w (prv (wev w) e)).lvl = (w e).lvl := prv_lvl he
  have hlb : (w (prv (wev w) f)).lvl = (w f).lvl := prv_lvl hf
  by_cases hAC : e = p ∨ prv (wev w) e = p + 1
  · have hac : acI w p e = 1 := by unfold acI; rw [if_pos hAC]
    have hgh : ghI w p e = 0 := by
      unfold ghI; rw [if_neg]
      rcases hAC with h | h
      · subst h; omega
      · have : (w e).lvl = (w p).lvl := by rw [← hla, h]; exact hl.symm
        omega
    rw [fq_sq_change_AC hl hs he hf hek hfk hAC, hac, hgh]; ring
  · have hac : acI w p e = 0 := by unfold acI; rw [if_neg hAC]
    by_cases hAC' : f = p ∨ prv (wev w) f = p + 1
    · have hac' : acI w p f = 1 := by unfold acI; rw [if_pos hAC']
      have h1 := fq_sq_change_AC hl hs hf he hfk hek hAC'
      rw [fq_antisymm (w ∘ tsw p) e f, fq_antisymm w e f] at h1
      rw [hac, hac']
      linarith
    · have hac' : acI w p f = 0 := by unfold acI; rw [if_neg hAC']
      push_neg at hAC hAC'
      rw [fq_eq_fqLoc, fq_eq_fqLoc, sq_prv hl, sq_prv hl, sq_other hap hAC.2, sq_other hAC.1 hek,
        sq_other hbp hAC'.2, sq_other hAC'.1 hfk, hac, hac']
      ring

lemma fq_col' (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) {x : ℕ}
    (hx : HasPrev (wev w) x) (hxk : x ≠ p + 1) :
    fq w x (p + 1) = sgnLtr (w p) * (acI w p x - ghI w p x) := by
  rw [fq_col hl hs hx hxk]
  have hax := prv_lt hx
  unfold acI ghI
  split_ifs <;> first | (exfalso; omega) | ring1

/-- The column of `p + 1` changes sign under the square move. -/
lemma fq_sq_col (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) {x : ℕ}
    (hx : HasPrev (wev w) x) (hxk : x ≠ p + 1) :
    fq (w ∘ tsw p) x (p + 1) = -fq w x (p + 1) := by
  have hl' : ((w ∘ tsw p) p).lvl = ((w ∘ tsw p) (p + 1)).lvl := by rw [sq_at_p, sq_at_p1]; exact hl.symm
  have hs' : ((w ∘ tsw p) p).sig ≠ ((w ∘ tsw p) (p + 1)).sig := by rw [sq_at_p, sq_at_p1]; exact hs.symm
  rw [fq_col' hl' hs' ((sq_hasPrev hl x).2 hx) hxk, fq_col' hl hs hx hxk, sq_at_p, sgn_pair hl hs]
  have e1 : acI (w ∘ tsw p) p x = acI w p x := by unfold acI; rw [sq_prv hl]
  have e2 : ghI (w ∘ tsw p) p x = ghI w p x := by unfold ghI; rw [sq_prv hl, sq_lvl hl, sq_lvl hl]
  rw [e1, e2]; ring

lemma acI_ghI (hl : (w p).lvl = (w (p + 1)).lvl) {x : ℕ} (hx : HasPrev (wev w) x) :
    (acI w p x = 0 ∨ acI w p x = 1) ∧ (ghI w p x = 0 ∨ ghI w p x = 1) ∧ acI w p x * ghI w p x = 0 := by
  have hla : (w (prv (wev w) x)).lvl = (w x).lvl := prv_lvl hx
  unfold acI ghI
  refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, ?_⟩
  by_cases h : x = p ∨ prv (wev w) x = p + 1
  · rw [if_pos h, if_neg]; · ring
    rcases h with h | h
    · subst h; omega
    · rw [h] at hla; omega
  · rw [if_neg h]; ring

lemma sgnLtr_cases (A : Ltr) : sgnLtr A = 1 ∨ sgnLtr A = -1 := by unfold sgnLtr; split_ifs <;> simp

lemma pos_arith {s A1 G1 A2 G2 : ℤ} (hs : s = 1 ∨ s = -1) (ha1 : A1 = 0 ∨ A1 = 1) (hg1 : G1 = 0 ∨ G1 = 1)
    (ha2 : A2 = 0 ∨ A2 = 1) (hg2 : G2 = 0 ∨ G2 = 1) (x1 : A1 * G1 = 0) (x2 : A2 * G2 = 0) :
    pos (s * (A1 - G1)) * pos (-(s * (A2 - G2))) - pos (-(s * (A1 - G1))) * pos (s * (A2 - G2)) =
      s * (A1 * G2 - G1 * A2) := by
  rcases hs with rfl | rfl <;> rcases ha1 with rfl | rfl <;> rcases hg1 with rfl | rfl <;>
    rcases ha2 with rfl | rfl <;> rcases hg2 with rfl | rfl <;> simp_all [pos]

/-- **Square move** (FPST, proof of Lemma 12.6): exchanging adjacent letters `σ_l τ_l ↔ τ_l σ_l` is the mutation
of the fence quiver at the face between them. -/
theorem fq_square (hl : (w p).lvl = (w (p + 1)).lvl) (hs : (w p).sig ≠ (w (p + 1)).sig) {e f : ℕ}
    (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f) :
    fq (w ∘ tsw p) e f =
      if e = p + 1 ∨ f = p + 1 then -fq w e f
      else fq w e f + pos (fq w e (p + 1)) * pos (fq w (p + 1) f) -
        pos (-fq w e (p + 1)) * pos (-fq w (p + 1) f) := by
  by_cases hek : e = p + 1
  · rw [if_pos (Or.inl hek)]
    subst hek
    by_cases hfk : f = p + 1
    · subst hfk; rw [fq_self, fq_self]; ring
    · rw [fq_antisymm (w ∘ tsw p) f, fq_sq_col hl hs hf hfk, fq_antisymm w f]
  · by_cases hfk : f = p + 1
    · rw [if_pos (Or.inr hfk)]; subst hfk; exact fq_sq_col hl hs he hek
    · rw [if_neg (by tauto), fq_sq_change hl hs he hf hek hfk, fq_col' hl hs he hek,
        fq_antisymm w f (p + 1), fq_col' hl hs hf hfk]
      obtain ⟨a1, g1, x1⟩ := acI_ghI hl he
      obtain ⟨a2, g2, x2⟩ := acI_ghI hl hf
      have key := pos_arith (sgnLtr_cases (w p)) a1 g1 a2 g2 x1 x2
      simp only [neg_neg] at key ⊢
      linarith

end square

end QuiverMutation.FPSTConj
