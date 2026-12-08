import QuiverMutation.FPSTConj.Square

/-!
# Fence words as lists; the moves as mutation equivalences

`FQ l` is the quiver `Q(Φ(l))` of the double plabic fence of the word `l : List Ltr` (FPST Defs. 12.1, 6.8), on its
internal faces. The move lemmas of `Fence.lean`/`Square.lean` give mutation equivalences (`QEquiv`):
* `qequiv_swap`: exchanging adjacent letters at different levels that are far apart or of different types;
* `qequiv_square`: exchanging adjacent `σ_l τ_l ↔ τ_l σ_l` (one mutation);
* `qequiv_setLast`, `qequiv_setFirst`: changing the type of the last/first letter.
-/

namespace QuiverMutation.FPSTConj

open Tang

/-- The letter function of a list (default letter outside). -/
def toW (l : List Ltr) (x : ℕ) : Ltr := l.getD x ⟨true, 0⟩

/-- The quiver of the fence of a word. -/
abbrev FQ (l : List Ltr) := fenceQuiver (toW l) l.length

lemma toW_swap (u v : List Ltr) (x y : Ltr) :
    toW (u ++ [y, x] ++ v) = toW (u ++ [x, y] ++ v) ∘ tsw u.length := by
  funext z
  simp only [toW, Function.comp, tsw_apply]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · subst h1; simp [List.getElem?_append_right]
  · subst h2; simp [List.getElem?_append_right]
  · rcases Nat.lt_or_ge z u.length with h | h
    · simp [List.getElem?_append_left h]
    · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right h, List.getElem?_append_right h]
      have : z - u.length ≥ 2 := by omega
      obtain ⟨k, hk⟩ : ∃ k, z - u.length = k + 2 := ⟨z - u.length - 2, by omega⟩
      rw [hk]; simp

/-- Transport of a face along a bijection of positions preserving the face predicate. -/
def faceEquiv {w w' : ℕ → Ltr} {N : ℕ} (σ : Equiv.Perm ℕ) (hN : ∀ x, x < N ↔ σ x < N)
    (hP : ∀ x, HasPrev (wev w) x ↔ HasPrev (wev w') (σ x)) : Face w N ≃ Face w' N where
  toFun e := ⟨⟨σ e.1, (hN e.1).1 e.1.2⟩, (hP e.1).1 e.2⟩
  invFun e := ⟨⟨σ.symm e.1, (hN _).2 (by simpa using e.1.2)⟩, (hP _).2 (by simpa using e.2)⟩
  left_inv e := by apply Subtype.ext; apply Fin.ext; simp
  right_inv e := by apply Subtype.ext; apply Fin.ext; simp

lemma tsw_lt_iff_N {p N : ℕ} (hp : p + 1 < N) (x : ℕ) : x < N ↔ tsw p x < N := by
  rw [tsw_apply]; split_ifs <;> omega

/-- **Far commutation / flip** as a mutation equivalence (relabelling). -/
theorem qequiv_tsw {w : ℕ → Ltr} {N p : ℕ} (hpN : p + 1 < N) (hp : (w p).lvl ≠ (w (p + 1)).lvl)
    (ht : (w p).lvl + 2 ≤ (w (p + 1)).lvl ∨ (w (p + 1)).lvl + 2 ≤ (w p).lvl ∨ (w p).sig ≠ (w (p + 1)).sig) :
    QEquiv (fenceQuiver w N) (fenceQuiver (w ∘ tsw p) N) := by
  have hp' : (wev w p).lvl ≠ (wev w (p + 1)).lvl := hp
  refine QEquiv.of_eq_submatrix (faceEquiv (tsw p) (tsw_lt_iff_N hpN)
    (fun x => by rw [wev_comp]; exact (hasPrev_tsw hp' x).symm)) ?_
  ext e f
  simp only [Matrix.submatrix_apply, fenceQuiver, faceEquiv, Equiv.coe_fn_mk]
  exact (fq_tsw hp ht e.2 f.2).symm

/-- **Square move** as a mutation equivalence (one mutation at the face between the two letters). -/
theorem qequiv_square {w : ℕ → Ltr} {N p : ℕ} (hpN : p + 1 < N) (hl : (w p).lvl = (w (p + 1)).lvl)
    (hs : (w p).sig ≠ (w (p + 1)).sig) :
    QEquiv (fenceQuiver w N) (fenceQuiver (w ∘ tsw p) N) := by
  let e : Face w N ≃ Face (w ∘ tsw p) N := faceEquiv (Equiv.refl ℕ) (fun x => Iff.rfl)
    (fun x => (sq_hasPrev hl x).symm)
  let k : Face w N := ⟨⟨p + 1, hpN⟩, hasPrev_p1 hl⟩
  have h : gmutate k (fenceQuiver w N) = (fenceQuiver (w ∘ tsw p) N).submatrix e e := by
    ext i j
    simp only [gmutate, Matrix.submatrix_apply, fenceQuiver, e, faceEquiv, Equiv.coe_fn_mk, Equiv.refl_apply]
    rw [fq_square hl hs i.2 j.2]
    have hi : i = k ↔ (i : ℕ) = p + 1 := by
      constructor
      · rintro rfl; rfl
      · intro h; apply Subtype.ext; apply Fin.ext; exact h
    have hj : j = k ↔ (j : ℕ) = p + 1 := by
      constructor
      · rintro rfl; rfl
      · intro h; apply Subtype.ext; apply Fin.ext; exact h
    simp only [hi, hj]
    rfl
  exact (QEquiv.of_gmutate k).trans (QEquiv.of_eq_submatrix e h)

/-- Changing the type of the last letter: the quivers coincide. -/
theorem qequiv_last {w w' : ℕ → Ltr} {N : ℕ} (hlvl : ∀ x, (w' x).lvl = (w x).lvl)
    (hag : ∀ x, x + 1 < N → w' x = w x) : QEquiv (fenceQuiver w N) (fenceQuiver w' N) := by
  refine QEquiv.of_eq_submatrix (faceEquiv (Equiv.refl ℕ) (fun x => Iff.rfl)
    (fun x => (hasPrev_iff_of_lvl hlvl x).symm)) ?_
  ext i j
  simp only [Matrix.submatrix_apply, fenceQuiver, faceEquiv, Equiv.coe_fn_mk, Equiv.refl_apply]
  exact (fq_last hlvl hag i.2 j.2 i.1.2 j.1.2).symm

/-- Changing the type of the first letter: the quivers coincide. -/
theorem qequiv_first {w w' : ℕ → Ltr} {N : ℕ} (hlvl : ∀ x, (w' x).lvl = (w x).lvl)
    (hag : ∀ x, x ≠ 0 → w' x = w x) : QEquiv (fenceQuiver w N) (fenceQuiver w' N) := by
  refine QEquiv.of_eq_submatrix (faceEquiv (Equiv.refl ℕ) (fun x => Iff.rfl)
    (fun x => (hasPrev_iff_of_lvl hlvl x).symm)) ?_
  ext i j
  simp only [Matrix.submatrix_apply, fenceQuiver, faceEquiv, Equiv.coe_fn_mk, Equiv.refl_apply]
  exact (fq_first hlvl hag i.2 j.2).symm

/-! ### List versions -/

lemma qequiv_of_eq {l l' : List Ltr} (h : l = l') : QEquiv (FQ l) (FQ l') := by subst h; exact QEquiv.refl _

lemma toW_mid_left (u v : List Ltr) (x y : Ltr) : toW (u ++ [x, y] ++ v) u.length = x := by
  simp [toW, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]

lemma toW_mid_right (u v : List Ltr) (x y : Ltr) : toW (u ++ [x, y] ++ v) (u.length + 1) = y := by
  simp [toW, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]

lemma len_swap (u v : List Ltr) (x y : Ltr) : (u ++ [y, x] ++ v).length = (u ++ [x, y] ++ v).length := by
  simp

/-- Exchanging two adjacent letters of different types is a mutation equivalence (square move if they are at the
same level, flip or isotopy otherwise). -/
theorem qequiv_swap_diff (u v : List Ltr) (x y : Ltr) (h : x.sig ≠ y.sig) :
    QEquiv (FQ (u ++ [x, y] ++ v)) (FQ (u ++ [y, x] ++ v)) := by
  unfold FQ
  rw [len_swap u v x y, toW_swap u v x y]
  have hN : u.length + 1 < (u ++ [x, y] ++ v).length := by simp
  have h1 := toW_mid_left u v x y
  have h2 := toW_mid_right u v x y
  by_cases hl : x.lvl = y.lvl
  · exact qequiv_square (w := toW (u ++ [x, y] ++ v)) hN (by rw [h1, h2]; exact hl) (by rw [h1, h2]; exact h)
  · exact qequiv_tsw (w := toW (u ++ [x, y] ++ v)) hN (by rw [h1, h2]; exact hl)
      (Or.inr (Or.inr (by rw [h1, h2]; exact h)))

/-- Exchanging two adjacent letters at levels differing by at least `2` is a mutation equivalence (relabelling). -/
theorem qequiv_swap_far (u v : List Ltr) (x y : Ltr) (h : x.lvl + 2 ≤ y.lvl ∨ y.lvl + 2 ≤ x.lvl) :
    QEquiv (FQ (u ++ [x, y] ++ v)) (FQ (u ++ [y, x] ++ v)) := by
  unfold FQ
  rw [len_swap u v x y, toW_swap u v x y]
  have hN : u.length + 1 < (u ++ [x, y] ++ v).length := by simp
  have h1 := toW_mid_left u v x y
  have h2 := toW_mid_right u v x y
  exact qequiv_tsw (w := toW (u ++ [x, y] ++ v)) hN (by rw [h1, h2]; omega) (by rw [h1, h2]; omega)

/-- Changing the type of the last letter. -/
theorem qequiv_setLast (u : List Ltr) (x x' : Ltr) (h : x'.lvl = x.lvl) :
    QEquiv (FQ (u ++ [x])) (FQ (u ++ [x'])) := by
  unfold FQ
  rw [show (u ++ [x']).length = (u ++ [x]).length by simp]
  apply qequiv_last
  · intro z
    simp only [toW, List.getD_eq_getElem?_getD]
    rcases Nat.lt_trichotomy z u.length with hz | hz | hz
    · rw [List.getElem?_append_left hz, List.getElem?_append_left hz]
    · subst hz; simp [h]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp [show z - u.length ≠ 0 by omega]
  · intro z hz
    simp only [List.length_append, List.length_singleton] at hz
    simp only [toW, List.getD_eq_getElem?_getD, List.getElem?_append_left (show z < u.length by omega)]

/-- Changing the type of the first letter. -/
theorem qequiv_setFirst (u : List Ltr) (x x' : Ltr) (h : x'.lvl = x.lvl) :
    QEquiv (FQ (x :: u)) (FQ (x' :: u)) := by
  unfold FQ
  rw [show (x' :: u).length = (x :: u).length by simp]
  apply qequiv_first
  · intro z; cases z <;> simp [toW, h]
  · intro z hz; cases z
    · exact absurd rfl hz
    · simp [toW]

/-! ### Pushing a `τ` through `σ`'s; FPST Lemma 12.6; cyclic shifts -/

/-- A `τ` letter moves to the right through a block of `σ` letters (square moves, flips, isotopies). -/
theorem qequiv_push (t : Ltr) (ht : t.sig = false) (v : List Ltr) (hv : ∀ s ∈ v, s.sig = true) (u z : List Ltr) :
    QEquiv (FQ (u ++ [t] ++ v ++ z)) (FQ (u ++ v ++ [t] ++ z)) := by
  induction v generalizing u with
  | nil => rw [show u ++ [t] ++ [] ++ z = u ++ [] ++ [t] ++ z by simp]; exact QEquiv.refl _
  | cons s v ih =>
    have hs : s.sig = true := hv s (by simp)
    have h1 := qequiv_swap_diff u (v ++ z) t s (by rw [ht, hs]; decide)
    have h2 := ih (fun x hx => hv x (by simp [hx])) (u ++ [s])
    rw [show u ++ [t] ++ s :: v ++ z = u ++ [t, s] ++ (v ++ z) by simp]
    rw [show u ++ s :: v ++ [t] ++ z = u ++ [s] ++ v ++ [t] ++ z by simp]
    refine h1.trans ?_
    rw [show u ++ [s, t] ++ (v ++ z) = u ++ [s] ++ [t] ++ v ++ z by simp]
    exact h2

/-- FPST Def. 12.4: the braid word of a double fence word (the `σ`'s left to right, then the `τ`'s right to left, as
`σ`'s). -/
def bwwL (w : List Ltr) : List Ltr :=
  w.filter (fun a => a.sig) ++ (w.filter (fun a => !a.sig)).reverse.map (fun a => ⟨true, a.lvl⟩)

lemma last_tau (w : List Ltr) (h : ∃ a ∈ w, a.sig = false) :
    ∃ u t v, w = u ++ [t] ++ v ∧ t.sig = false ∧ ∀ s ∈ v, s.sig = true := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    by_cases hw : ∃ a ∈ w, a.sig = false
    · obtain ⟨u, t, v, rfl, ht, hv⟩ := ih hw
      exact ⟨x :: u, t, v, by simp, ht, hv⟩
    · push_neg at hw
      refine ⟨[], x, w, by simp, ?_, fun s hs => by simpa using hw s hs⟩
      obtain ⟨a, ha, hfa⟩ := h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hfa
      · exact absurd hfa (by simpa using hw a ha)

/-- **FPST Lemma 12.6** (quiver version): `Q(Φ(w))` and `Q(Φ(bww w))` are mutation equivalent. -/
theorem qequiv_bww (w : List Ltr) : QEquiv (FQ w) (FQ (bwwL w)) := by
  induction hn : (w.filter (fun a => !a.sig)).length generalizing w with
  | zero =>
    have hall : ∀ a ∈ w, a.sig = true := by
      intro a ha
      by_contra hc
      have : a ∈ w.filter (fun a => !a.sig) := List.mem_filter.2 ⟨ha, by simpa using hc⟩
      rw [List.length_eq_zero_iff] at hn; rw [hn] at this; simp at this
    have hb : bwwL w = w := by
      unfold bwwL
      rw [List.filter_eq_self.2 (by simpa using hall), List.filter_eq_nil_iff.2 (by simpa using hall)]
      simp
    rw [hb]; exact QEquiv.refl _
  | succ m ih =>
    obtain ⟨u, t, v, rfl, ht, hv⟩ := last_tau w (by
      by_contra hc; push_neg at hc
      rw [List.filter_eq_nil_iff.2 (by simpa using hc)] at hn; simp at hn)
    have h1 : QEquiv (FQ (u ++ [t] ++ v)) (FQ (u ++ v ++ [t])) :=
      (qequiv_of_eq (by simp)).trans ((qequiv_push t ht v hv u []).trans (qequiv_of_eq (by simp)))
    have h2 := qequiv_setLast (u ++ v) t (Ltr.mk true t.lvl) rfl
    have hcount : ((u ++ v ++ [Ltr.mk true t.lvl]).filter (fun a => !a.sig)).length = m := by
      have hvf : v.filter (fun a => !a.sig) = [] := List.filter_eq_nil_iff.2 (by simpa using hv)
      simp only [List.filter_append, List.length_append, hvf] at hn ⊢
      simp [ht] at hn ⊢; omega
    have h3 := ih (u ++ v ++ [Ltr.mk true t.lvl]) hcount
    have hb : bwwL (u ++ v ++ [Ltr.mk true t.lvl]) = bwwL (u ++ [t] ++ v) := by
      have hvf : v.filter (fun a => !a.sig) = [] := List.filter_eq_nil_iff.2 (by simpa using hv)
      have hvt : v.filter (fun a => a.sig) = v := List.filter_eq_self.2 (by simpa using hv)
      unfold bwwL
      simp [List.filter_append, hvf, hvt, ht]
    rw [← hb]
    exact h1.trans (h2.trans h3)

/-- **Cyclic shift** of a `σ`-word (FPST, proof of Prop. 13.11). -/
theorem qequiv_cyclic (u : List Ltr) (s : Ltr) (hs : s.sig = true) (hu : ∀ y ∈ u, y.sig = true) :
    QEquiv (FQ (u ++ [s])) (FQ (s :: u)) := by
  have h1 := qequiv_setLast u s (Ltr.mk false s.lvl) rfl
  have h2 : QEquiv (FQ ([Ltr.mk false s.lvl] ++ u)) (FQ (u ++ [Ltr.mk false s.lvl])) :=
    (qequiv_of_eq (by simp)).trans ((qequiv_push (Ltr.mk false s.lvl) rfl u hu [] []).trans
      (qequiv_of_eq (by simp)))
  have h3 := qequiv_setFirst u (Ltr.mk false s.lvl) s rfl
  exact h1.trans (h2.symm.trans ((qequiv_of_eq (by simp)).trans h3))

/-- A letter far from all letters of a block moves across it (isotopies). -/
theorem qequiv_moveFront (x : Ltr) (B : List Ltr) (hB : ∀ y ∈ B, x.lvl + 2 ≤ y.lvl ∨ y.lvl + 2 ≤ x.lvl)
    (u z : List Ltr) : QEquiv (FQ (u ++ B ++ [x] ++ z)) (FQ (u ++ [x] ++ B ++ z)) := by
  induction B generalizing u with
  | nil => rw [show u ++ [] ++ [x] ++ z = u ++ [x] ++ [] ++ z by simp]; exact QEquiv.refl _
  | cons y B ih =>
    have hy := hB y (by simp)
    have h1 := ih (fun w hw => hB w (by simp [hw])) (u ++ [y])
    have h2 := qequiv_swap_far u (B ++ z) y x (by omega)
    rw [show u ++ y :: B ++ [x] ++ z = u ++ [y] ++ B ++ [x] ++ z by simp,
      show u ++ [x] ++ y :: B ++ z = u ++ [x, y] ++ (B ++ z) by simp]
    refine h1.trans ?_
    rw [show u ++ [y] ++ [x] ++ B ++ z = u ++ [y, x] ++ (B ++ z) by simp]
    exact h2

end QuiverMutation.FPSTConj
