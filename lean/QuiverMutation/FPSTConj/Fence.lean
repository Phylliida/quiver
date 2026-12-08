import QuiverMutation.FPSTConj.SwapPrv

/-!
# Double plabic fences and their quivers

FPST Def. 12.1: for a word in the letters `σ_l` (vertical connector between strands `l`, `l+1` with its black
endpoint at the bottom) and `τ_l` (black endpoint at the top), the plabic fence `Φ(w)` stacks horizontal strands
and places the connectors left to right. FPST Def. 6.5 (`def:Q(P)`): the quiver of a plabic graph has a vertex for
every internal face and, for every edge with endpoints of different colours between two distinct internal faces,
an arrow across it with the black endpoint on its right; then 2-cycles are removed.

**Closed form** (`fq`). Internal faces are the intervals between two consecutive letters at the same level; a face
is recorded by the position `e` of its right connector (left connector `prv e`). For faces `e`, `f`:
* same level, consecutive (`prv f = e`): one arrow across the connector `e`: `e → f` if `e` is a `σ`, `f → e` if
  `τ`;
* `f` one level above `e`, intervals overlapping: exactly one horizontal edge of strand `lvl e + 1` separates them,
  from `u = max (prv e) (prv f)` to `v = min e f`; its endpoint at `u` (resp. `v`) is white iff it is the top of a
  `σ` (level `lvl e`) or the bottom of a `τ` (level `lvl f`); white–black gives `e → f`, black–white `f → e`.
(No other pair of internal faces shares an edge; no 2-cycles arise.) Checked against Casals' Def. 4.6
(arXiv:2608.12484) for `σ`-words and against FPST's divide quivers
(`docs/formalization-survey/fpst-conj/scripts/fence2.py`).
-/

namespace QuiverMutation.FPSTConj

/-- A letter `σ_l` (`sig = true`) or `τ_l` (`sig = false`). -/
structure Ltr where
  sig : Bool
  lvl : ℕ
  deriving DecidableEq

/-- View a letter as an event (only the level is used by `HasPrev`/`prv`). -/
def Ltr.toEv (a : Ltr) : Ev := ⟨a.sig, a.lvl⟩

section fence

variable (w : ℕ → Ltr)

/-- The event function of a fence word (for `HasPrev`, `prv`). -/
def wev (x : ℕ) : Ev := (w x).toEv

/-- `±1` according to the type of the letter: `σ ↦ 1`, `τ ↦ -1`. -/
def sgnL (x : ℕ) : ℤ := if (w x).sig then 1 else -1

/-- Colour of the endpoint of connector `x` on strand `s` (`s = lvl x + 1`: its top end; `s = lvl x`: its bottom
end): white iff (top of a `σ`) or (bottom of a `τ`). -/
def White (s x : ℕ) : Prop := ((w x).lvl + 1 = s ∧ (w x).sig = true) ∨ ((w x).lvl = s ∧ (w x).sig = false)

instance (s x : ℕ) : Decidable (White w s x) := by unfold White; infer_instance

/-- The arrow count across the horizontal edge from `u` to `v` on strand `s` between a lower face and an upper
face: `+1` (lower → upper) if white–black, `-1` if black–white. -/
def hor (s u v : ℕ) : ℤ :=
  if White w s u ∧ ¬ White w s v then 1 else if ¬ White w s u ∧ White w s v then -1 else 0

/-- Contribution of the pair (lower face `e`, upper face `f`, `lvl f = lvl e + 1`). -/
def adjT (e f : ℕ) : ℤ :=
  if (w f).lvl = (w e).lvl + 1 ∧ max (prv (wev w) e) (prv (wev w) f) < min e f then
    hor w ((w f).lvl) (max (prv (wev w) e) (prv (wev w) f)) (min e f)
  else 0

/-- The exchange matrix entry between the faces ending at `e` and at `f` (closed form). -/
def fq (e f : ℕ) : ℤ :=
  (if (w f).lvl = (w e).lvl ∧ prv (wev w) f = e then sgnL w e else 0) -
  (if (w e).lvl = (w f).lvl ∧ prv (wev w) e = f then sgnL w f else 0) +
  adjT w e f - adjT w f e

/-- Internal faces of the fence `w 0, …, w (N-1)`. -/
abbrev Face (N : ℕ) := {e : Fin N // HasPrev (wev w) e}

/-- The quiver `Q(Φ(w))` of the double plabic fence of `w` (FPST Defs. 12.1, 6.5). -/
def fenceQuiver (N : ℕ) : Matrix (Face w N) (Face w N) ℤ := fun e f => fq w e.1 f.1

/-! ### Local form: `fq` depends only on four letters and the order type of four positions -/

/-- White endpoint on strand `s` (letter version of `White`). -/
def WhiteL (s : ℕ) (A : Ltr) : Prop := (A.lvl + 1 = s ∧ A.sig = true) ∨ (A.lvl = s ∧ A.sig = false)

instance (s : ℕ) (A : Ltr) : Decidable (WhiteL s A) := by unfold WhiteL; infer_instance

/-- Letter version of `hor`. -/
def horL (s : ℕ) (U V : Ltr) : ℤ :=
  if WhiteL s U ∧ ¬ WhiteL s V then 1 else if ¬ WhiteL s U ∧ WhiteL s V then -1 else 0

/-- `±1` for a letter. -/
def sgnLtr (A : Ltr) : ℤ := if A.sig then 1 else -1

/-- The local form of `fq`: faces `(a, e)` and `(b, f)` with letters `A = w a`, `E = w e`, `B = w b`,
`F = w f`. -/
def fqLoc (A E B F : Ltr) (a e b f : ℕ) : ℤ :=
  (if F.lvl = E.lvl ∧ b = e then sgnLtr E else 0) - (if E.lvl = F.lvl ∧ a = f then sgnLtr F else 0) +
  (if F.lvl = E.lvl + 1 ∧ max a b < min e f then
    horL F.lvl (if b < a then A else B) (if e < f then E else F) else 0) -
  (if E.lvl = F.lvl + 1 ∧ max b a < min f e then
    horL E.lvl (if a < b then B else A) (if f < e then F else E) else 0)

variable {w}

lemma hor_eq (s u v : ℕ) : hor w s u v = horL s (w u) (w v) := rfl

lemma sgnL_eq (x : ℕ) : sgnL w x = sgnLtr (w x) := rfl

lemma w_max (a b : ℕ) : w (max a b) = if b < a then w a else w b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [max_eq_right h.le, if_neg (by omega)]
  · subst h; simp
  · rw [max_eq_left h.le, if_pos h]

lemma w_min (a b : ℕ) : w (min a b) = if a < b then w a else w b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [min_eq_left h.le, if_pos h]
  · subst h; simp
  · rw [min_eq_right h.le, if_neg (by omega)]

lemma fq_eq_fqLoc (e f : ℕ) :
    fq w e f = fqLoc (w (prv (wev w) e)) (w e) (w (prv (wev w) f)) (w f) (prv (wev w) e) e
      (prv (wev w) f) f := by
  unfold fq fqLoc adjT
  rw [hor_eq, hor_eq, w_max (w := w), w_min (w := w), w_max (w := w), w_min (w := w), sgnL_eq, sgnL_eq]

/-- `fqLoc` only depends on the order type of the four positions. -/
lemma fqLoc_congr {A E B F : Ltr} {a e b f a' e' b' f' : ℕ}
    (h1 : a < b ↔ a' < b') (h2 : b < a ↔ b' < a') (h3 : e < f ↔ e' < f') (h4 : f < e ↔ f' < e')
    (h5 : a < f ↔ a' < f') (h6 : f < a ↔ f' < a') (h7 : b < e ↔ b' < e') (h8 : e < b ↔ e' < b')
    (h9 : a < e ↔ a' < e') (h10 : b < f ↔ b' < f') :
    fqLoc A E B F a' e' b' f' = fqLoc A E B F a e b f := by
  unfold fqLoc
  have k1 : (b' = e' ↔ b = e) := by omega
  have k2 : (a' = f' ↔ a = f) := by omega
  have k3 : (max a' b' < min e' f' ↔ max a b < min e f) := by
    simp only [max_lt_iff, lt_min_iff]; omega
  have k4 : (max b' a' < min f' e' ↔ max b a < min f e) := by
    simp only [max_lt_iff, lt_min_iff]; omega
  simp only [k1, k2, k3, k4, h1, h2, h3, h4]

/-! ### Far commutations and flips -/

lemma wev_comp (σ : ℕ → ℕ) : wev (w ∘ σ) = wev w ∘ σ := rfl

/-- `fqLoc` vanishes when the two faces are at levels differing by at least `2`. -/
lemma fqLoc_far {A E B F : Ltr} {a e b f : ℕ} (h : E.lvl + 2 ≤ F.lvl ∨ F.lvl + 2 ≤ E.lvl) :
    fqLoc A E B F a e b f = 0 := by
  unfold fqLoc
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

/-- Antisymmetry of the local form. -/
lemma fqLoc_antisymm (A E B F : Ltr) (a e b f : ℕ) : fqLoc B F A E b f a e = -fqLoc A E B F a e b f := by
  unfold fqLoc; ring

/-- Whiteness of two letters at adjacent levels with different types, on the strand between them. -/
lemma whiteL_iff {U V : Ltr} (hl : V.lvl = U.lvl + 1) (hs : U.sig ≠ V.sig) :
    WhiteL V.lvl U ↔ WhiteL V.lvl V := by
  unfold WhiteL; cases hU : U.sig <;> cases hV : V.sig <;> simp_all <;> omega

lemma tsw_left (p : ℕ) : tsw p p = p + 1 := Equiv.swap_apply_left _ _
lemma tsw_right (p : ℕ) : tsw p (p + 1) = p := Equiv.swap_apply_right _ _
lemma tsw_other {p x : ℕ} (h1 : x ≠ p) (h2 : x ≠ p + 1) : tsw p x = x := Equiv.swap_apply_of_ne_of_ne h1 h2

/-- When the second face is one level above the first, only the adjacency term survives. -/
lemma fqLoc_up {A E B F : Ltr} {a e b f : ℕ} (h : F.lvl = E.lvl + 1) :
    fqLoc A E B F a e b f =
      if max a b < min e f then horL F.lvl (if b < a then A else B) (if e < f then E else F) else 0 := by
  unfold fqLoc
  rw [if_neg (show ¬ (F.lvl = E.lvl ∧ b = e) by omega), if_neg (show ¬ (E.lvl = F.lvl ∧ a = f) by omega),
    if_neg (show ¬ (E.lvl = F.lvl + 1 ∧ max b a < min f e) by omega)]
  by_cases hm : max a b < min e f
  · rw [if_pos ⟨h, hm⟩, if_pos hm]; ring
  · rw [if_neg (fun h' => hm h'.2), if_neg hm]; ring

lemma horL_congr_left {s : ℕ} {U U' V : Ltr} (h : WhiteL s U ↔ WhiteL s U') : horL s U V = horL s U' V := by
  unfold horL; simp only [h]

lemma horL_congr_right {s : ℕ} {U V V' : Ltr} (h : WhiteL s V ↔ WhiteL s V') : horL s U V = horL s U V' := by
  unfold horL; simp only [h]

lemma horL_eq_zero {s : ℕ} {U V : Ltr} (h : WhiteL s U ↔ WhiteL s V) : horL s U V = 0 := by
  unfold horL
  by_cases hU : WhiteL s U
  · have hV : WhiteL s V := h.1 hU
    simp [hU, hV]
  · have hV : ¬ WhiteL s V := fun hv => hU (h.2 hv)
    simp [hU, hV]

/-- Flip of the two left ends (lower face's left end and upper face's left end adjacent). -/
lemma fqLoc_flip_ab {A E B F : Ltr} {x e f : ℕ} (hl : F.lvl = E.lvl + 1)
    (hw : WhiteL F.lvl A ↔ WhiteL F.lvl B) :
    fqLoc A E B F (x + 1) e x f = fqLoc A E B F x e (x + 1) f := by
  rw [fqLoc_up hl, fqLoc_up hl, if_pos (show x < x + 1 by omega), if_neg (show ¬ x + 1 < x by omega),
    max_eq_left (by omega : x ≤ x + 1), max_eq_right (by omega : x ≤ x + 1), horL_congr_left hw]

/-- Flip of the two right ends. -/
lemma fqLoc_flip_ef {A E B F : Ltr} {a b x : ℕ} (hl : F.lvl = E.lvl + 1)
    (hw : WhiteL F.lvl E ↔ WhiteL F.lvl F) :
    fqLoc A E B F a (x + 1) b x = fqLoc A E B F a x b (x + 1) := by
  rw [fqLoc_up hl, fqLoc_up hl, if_neg (show ¬ x + 1 < x by omega), if_pos (show x < x + 1 by omega),
    min_eq_right (by omega : x ≤ x + 1), min_eq_left (by omega : x ≤ x + 1), horL_congr_right hw.symm]

/-- Flip of the lower face's left end with the upper face's right end: both sides vanish. -/
lemma fqLoc_flip_af {A E B F : Ltr} {x e b : ℕ} (hl : F.lvl = E.lvl + 1) (he : x + 2 ≤ e) (hb : b < x)
    (hw : WhiteL F.lvl A ↔ WhiteL F.lvl F) :
    fqLoc A E B F (x + 1) e b x = fqLoc A E B F x e b (x + 1) := by
  rw [fqLoc_up hl, fqLoc_up hl, if_neg (by omega : ¬ max (x + 1) b < min e x)]
  by_cases hm : max x b < min e (x + 1)
  · rw [if_pos hm, if_pos hb, if_neg (show ¬ e < x + 1 by omega), horL_eq_zero hw]
  · rw [if_neg hm]

/-- Flip of the lower face's right end with the upper face's left end: both sides vanish. -/
lemma fqLoc_flip_eb {A E B F : Ltr} {a x f : ℕ} (hl : F.lvl = E.lvl + 1) (ha : a < x) (hf : x + 2 ≤ f)
    (hw : WhiteL F.lvl B ↔ WhiteL F.lvl E) :
    fqLoc A E B F a x (x + 1) f = fqLoc A E B F a (x + 1) x f := by
  rw [fqLoc_up hl, fqLoc_up hl, if_neg (by omega : ¬ max a (x + 1) < min x f)]
  by_cases hm : max a x < min (x + 1) f
  · rw [if_pos hm, if_neg (show ¬ x < a by omega), if_pos (show x + 1 < f by omega), horL_eq_zero hw]
  · rw [if_neg hm]

lemma whiteL_iff' {s : ℕ} {U V : Ltr} (hs' : V.lvl = s) (hl : V.lvl = U.lvl + 1) (hs : U.sig ≠ V.sig) :
    WhiteL s U ↔ WhiteL s V := by
  subst hs'; exact whiteL_iff hl hs

set_option maxHeartbeats 1000000 in
/-- The far/flip identity when the second face is one level above the first. -/
lemma key_up {p a e b f : ℕ} (hp : (w p).lvl ≠ (w (p + 1)).lvl)
    (ht : (w p).lvl + 2 ≤ (w (p + 1)).lvl ∨ (w (p + 1)).lvl + 2 ≤ (w p).lvl ∨ (w p).sig ≠ (w (p + 1)).sig)
    (hae : a < e) (hbf : b < f) (hla : (w a).lvl = (w e).lvl) (hlb : (w b).lvl = (w f).lvl)
    (hl : (w f).lvl = (w e).lvl + 1) :
    fqLoc (w a) (w e) (w b) (w f) (tsw p a) (tsw p e) (tsw p b) (tsw p f) =
      fqLoc (w a) (w e) (w b) (w f) a e b f := by
  by_cases hS : (a = p ∨ e = p ∨ b = p ∨ f = p) ∧ (a = p + 1 ∨ e = p + 1 ∨ b = p + 1 ∨ f = p + 1)
  · obtain ⟨h1 | h1 | h1 | h1, h2 | h2 | h2 | h2⟩ := hS
    all_goals first
      | (exfalso; omega)
      | (subst h1; subst h2; exact absurd hla hp)
      | (subst h1; subst h2; exact absurd hla.symm hp)
      | (subst h1; subst h2; exact absurd hlb hp)
      | (subst h1; subst h2; exact absurd hlb.symm hp)
      | skip
    -- the eight flip placements
    · -- a = p, b = p + 1
      subst h1; subst h2
      have hs : (w a).sig ≠ (w (a + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have he1 : e ≠ a + 1 := fun h => by subst h; omega
      have hf1 : f ≠ a := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other (by omega) he1, tsw_other hf1 (by omega)]
      exact fqLoc_flip_ab hl (whiteL_iff' hlb (by omega) hs)
    · -- a = p, f = p + 1
      subst h1; subst h2
      have hs : (w a).sig ≠ (w (a + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have he1 : e ≠ a + 1 := fun h => by subst h; omega
      have hb1 : b ≠ a := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other (by omega) he1, tsw_other hb1 (by omega)]
      exact fqLoc_flip_af hl (by omega) (by omega) (whiteL_iff' rfl (by omega) hs)
    · -- e = p, b = p + 1
      subst h1; subst h2
      have hs : (w e).sig ≠ (w (e + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have hf1 : f ≠ e := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other (by omega) (by omega), tsw_other hf1 (by omega)]
      exact (fqLoc_flip_eb hl hae (by omega) (whiteL_iff' hlb (by omega) hs).symm).symm
    · -- e = p, f = p + 1
      subst h1; subst h2
      have hs : (w e).sig ≠ (w (e + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have hb1 : b ≠ e := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other (by omega) (by omega), tsw_other hb1 (by omega)]
      exact fqLoc_flip_ef hl (whiteL_iff' rfl (by omega) hs)
    · -- b = p, a = p + 1
      subst h1; subst h2
      have hs : (w b).sig ≠ (w (b + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have he1 : e ≠ b := fun h => by subst h; omega
      have hf1 : f ≠ b + 1 := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other he1 (by omega), tsw_other (by omega) hf1]
      exact (fqLoc_flip_ab hl (whiteL_iff' hlb (by omega) hs.symm)).symm
    · -- b = p, e = p + 1
      subst h1; subst h2
      have hs : (w b).sig ≠ (w (b + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have ha1 : a ≠ b := fun h => by subst h; omega
      have hf1 : f ≠ b + 1 := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other ha1 (by omega), tsw_other (by omega) hf1]
      exact fqLoc_flip_eb hl (by omega) (by omega) (whiteL_iff' hlb (by omega) hs.symm).symm
    · -- f = p, a = p + 1
      subst h1; subst h2
      have hs : (w f).sig ≠ (w (f + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have hb1 : b ≠ f + 1 := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other (by omega) (by omega), tsw_other (by omega) hb1]
      exact (fqLoc_flip_af hl (by omega) (by omega) (whiteL_iff' rfl (by omega) hs.symm)).symm
    · -- f = p, e = p + 1
      subst h1; subst h2
      have hs : (w f).sig ≠ (w (f + 1)).sig := by rcases ht with h | h | h <;> first | omega | exact h
      have ha1 : a ≠ f := fun h => by subst h; omega
      rw [tsw_left, tsw_right, tsw_other ha1 (by omega), tsw_other (by omega) (by omega)]
      exact (fqLoc_flip_ef hl (whiteL_iff' rfl (by omega) hs.symm)).symm
  · -- no flipped pair: the order type is preserved
    have k : ∀ x y : ℕ, (x = a ∨ x = e ∨ x = b ∨ x = f) → (y = a ∨ y = e ∨ y = b ∨ y = f) →
        (x < y ↔ tsw p x < tsw p y) := by
      intro x y hx hy
      refine (tsw_lt_iff ?_ ?_).symm <;> (rintro ⟨rfl, rfl⟩; exact hS (by omega))
    exact fqLoc_congr (k a b (by omega) (by omega)) (k b a (by omega) (by omega))
      (k e f (by omega) (by omega)) (k f e (by omega) (by omega)) (k a f (by omega) (by omega))
      (k f a (by omega) (by omega)) (k b e (by omega) (by omega)) (k e b (by omega) (by omega))
      (k a e (by omega) (by omega)) (k b f (by omega) (by omega))

/-- **Far commutation / flip** (FPST, proof of Lemma 12.6 and Prop. 12.7: isotopy, flip move). Exchanging two
adjacent letters at different levels, if their levels differ by at least `2` or their types differ, relabels the
quiver by the transposition of positions. -/
theorem fq_tsw {p : ℕ} (hp : (w p).lvl ≠ (w (p + 1)).lvl)
    (ht : (w p).lvl + 2 ≤ (w (p + 1)).lvl ∨ (w (p + 1)).lvl + 2 ≤ (w p).lvl ∨ (w p).sig ≠ (w (p + 1)).sig)
    {e f : ℕ} (he : HasPrev (wev w) e) (hf : HasPrev (wev w) f) :
    fq (w ∘ tsw p) (tsw p e) (tsw p f) = fq w e f := by
  have hp' : (wev w p).lvl ≠ (wev w (p + 1)).lvl := hp
  rw [fq_eq_fqLoc, fq_eq_fqLoc, wev_comp, prv_tsw hp' he, prv_tsw hp' hf]
  simp only [Function.comp, tsw_tsw]
  have hae := prv_lt he
  have hbf := prv_lt hf
  have hla : (w (prv (wev w) e)).lvl = (w e).lvl := prv_lvl he
  have hlb : (w (prv (wev w) f)).lvl = (w f).lvl := prv_lvl hf
  generalize prv (wev w) e = a at *
  generalize prv (wev w) f = b at *
  rcases lt_trichotomy (w e).lvl (w f).lvl with hl | hl | hl
  · by_cases h1 : (w f).lvl = (w e).lvl + 1
    · exact key_up hp ht hae hbf hla hlb h1
    · rw [fqLoc_far (by omega), fqLoc_far (by omega)]
  · -- same level: no pair of the four positions is `{p, p+1}`
    have k : ∀ x y : ℕ, (x = a ∨ x = e ∨ x = b ∨ x = f) → (y = a ∨ y = e ∨ y = b ∨ y = f) →
        (x < y ↔ tsw p x < tsw p y) := by
      intro x y hx hy
      have hlx : (w x).lvl = (w e).lvl := by rcases hx with rfl | rfl | rfl | rfl <;> omega
      have hly : (w y).lvl = (w e).lvl := by rcases hy with rfl | rfl | rfl | rfl <;> omega
      exact (tsw_lt_iff_of_lvl (ev := wev w) hp' (show (wev w x).lvl = (wev w y).lvl from hlx.trans hly.symm)).symm
    exact fqLoc_congr (k a b (by omega) (by omega)) (k b a (by omega) (by omega))
      (k e f (by omega) (by omega)) (k f e (by omega) (by omega)) (k a f (by omega) (by omega))
      (k f a (by omega) (by omega)) (k b e (by omega) (by omega)) (k e b (by omega) (by omega))
      (k a e (by omega) (by omega)) (k b f (by omega) (by omega))
  · by_cases h1 : (w e).lvl = (w f).lvl + 1
    · have h := key_up hp ht hbf hae hlb hla h1
      have e1 := fqLoc_antisymm (w a) (w e) (w b) (w f) (tsw p a) (tsw p e) (tsw p b) (tsw p f)
      have e2 := fqLoc_antisymm (w a) (w e) (w b) (w f) a e b f
      linarith
    · rw [fqLoc_far (by omega), fqLoc_far (by omega)]

end fence





end QuiverMutation.FPSTConj
