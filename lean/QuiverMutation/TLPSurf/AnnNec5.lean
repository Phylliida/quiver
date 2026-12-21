import QuiverMutation.TLPSurf.AnnNec4

/-!
# Necessity within a boundary: staged comparisons (TLPSURF5, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Preparing comparisons" ("We may also insert an
auxiliary label first, constrain its height by a face, and then use it in further tests. Every such
implication uses a fixed word.").

A TLP order performs every fixed word; along the run the orders have degrees in `{0,1}` (on the
arrows of the current matrix), and the final order is linearly proper (no cut–cut 2-path).

* `ASt.Pos y H W`: an order with degrees `y.D H` from which `W` can be performed, ending linearly
  proper; `ASt.Rel y e f c₀`: a fixed word forces `H e - H f ≤ c₀` for all such `H`.
* Combinators: `Rel.apply` (use at a TLP order), `Rel.final` (degrees and no cut–cut at `y`),
  `Rel.pre` (a first stage avoiding `e`, `f`), `Rel.congr` (another model of the same matrix, e.g.
  a re-cut), `Rel.faceL`/`Rel.faceR` (compose with a degree inequality at `y`), `Rel.ins` (insertion
  stage keeping `e`, `f`), `Rel.flip` (a flip stage).
* Face inequalities for peripheral chords (`le_ab_ae`, `le_ae_be`, `le_ab_be`), flips of a label
  (`step_ac`, `step_bd`, `step_AE`), the label of a diagonal (`label_at`), boundaries (`IsBd`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

/-- A boundary of the cut polygon: the vertices `lo, …, lo + s` (outer: `lo = 0`, `s = p`; inner:
`lo = p + 1`, `s = q`). -/
def IsBd (p q lo s : ℕ) : Prop := (lo = 0 ∧ s = p) ∨ (lo = p + 1 ∧ s = q)

lemma IsBd.nbr {lo s : ℕ} (hb : IsBd p q lo s) {z : ℕ × ℕ} (h1 : lo ≤ z.1) (h2 : z.2 ≤ lo + s) :
    ¬ IsBr p z := by
  unfold IsBr; unfold IsBd at hb; omega

namespace ASt

/-- Degrees in `{0,1}` on the arrows. -/
def DegOK (y : ASt p q m) (H : Fin (m + 1) → ℤ) : Prop :=
  ∀ i j, 0 < y.B i j → 0 ≤ y.D H i j ∧ y.D H i j ≤ 1

/-- No 2-path with both degrees one. -/
def NoCC (y : ASt p q m) (H : Fin (m + 1) → ℤ) : Prop :=
  ∀ a b c', 0 < y.B a b → 0 < y.B b c' → ¬ (y.D H a b = 1 ∧ y.D H b c' = 1)

/-- An order with degrees `y.D H` from which `W` can be performed, ending linearly proper. -/
def Pos (y : ASt p q m) (H : Fin (m + 1) → ℤ) (W : List (Fin (m + 1))) : Prop :=
  ∃ o, HasCut y.B o (y.D H) ∧ ∃ o', LRun y.B o W o' ∧ LinProper (mutateSeq W y.B) o'

/-- **A comparison forced by one fixed word.** -/
def Rel (y : ASt p q m) (e f : Fin (m + 1)) (c₀ : ℤ) : Prop :=
  ∃ W : List (Fin (m + 1)), ∀ H, y.Pos H W → H e - H f ≤ c₀

lemma Pos.deg {y : ASt p q m} {H : Fin (m + 1) → ℤ} {W : List (Fin (m + 1))} (h : y.Pos H W) :
    y.DegOK H := by
  obtain ⟨o, hd, -⟩ := h
  intro i j hij
  rw [← hd i j hij]; rcases cutDeg_mem o i j with e | e <;> rw [e] <;> norm_num

lemma Pos.nocc {y : ASt p q m} {H : Fin (m + 1) → ℤ} (h : y.Pos H []) : y.NoCC H := by
  obtain ⟨o, hd, o', hr, hlp⟩ := h
  have hB := y.B_isSkew
  cases hr with
  | nil hw =>
    have hd' := hd.of_lwEquiv hB hw
    intro a b c' hab hbc
    rw [← hd' a b hab, ← hd' b c' hbc]
    exact hlp.not_cut_cut hB b hab hbc

lemma Pos.step {y : ASt p q m} {H : Fin (m + 1) → ℤ} {w W : List (Fin (m + 1))}
    (h : y.Pos H (w ++ W)) : ∃ H' : Fin (m + 1) → ℤ, (∀ i, i ∉ w → H' i = H i) ∧
      (y.seq w).Pos H' W := by
  obtain ⟨o, hd, o', hr, hlp⟩ := h
  obtain ⟨o1, h1, h2⟩ := LRun.split w hr
  obtain ⟨H', hH, hd'⟩ := track_run w y hd h1
  refine ⟨H', hH, o1, hd', o', ?_, ?_⟩
  · rw [seq_B]; exact h2
  · rw [seq_B, ← mutateSeq_append]; exact hlp

lemma Pos.congr {y y' : ASt p q m} (hB : y'.B = y.B)
    (hg : ∀ i j, 0 < y.B i j → gP p y'.T i j = gP p y.T i j) {H : Fin (m + 1) → ℤ}
    {W : List (Fin (m + 1))} (h : y.Pos H W) : y'.Pos H W := by
  obtain ⟨o, hd, o', hr, hlp⟩ := h
  exact ⟨o, transfer hB hg hd, o', by rw [hB]; exact hr, by rw [hB]; exact hlp⟩

/-- **Use at a TLP order.** -/
theorem Rel.apply {x : ASt p q m} {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {e f : Fin (m + 1)} {c₀ : ℤ}
    (h : x.Rel e f c₀) : H e - H f ≤ c₀ := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨o', hr, hlp⟩ := htlp.2 W
  exact hW H ⟨o, hd, o', hr, hlp⟩

/-- **The final test**: degrees in `{0,1}` and no cut–cut 2-path. -/
theorem Rel.final {y : ASt p q m} {e f : Fin (m + 1)} {c₀ : ℤ}
    (h : ∀ H, y.DegOK H → y.NoCC H → H e - H f ≤ c₀) : y.Rel e f c₀ :=
  ⟨[], fun H hP => h H hP.deg hP.nocc⟩

/-- **A first stage** avoiding the two labels. -/
theorem Rel.pre {y : ASt p q m} {w : List (Fin (m + 1))} {e f : Fin (m + 1)} {c₀ : ℤ}
    (he : e ∉ w) (hf : f ∉ w) (h : (y.seq w).Rel e f c₀) : y.Rel e f c₀ := by
  obtain ⟨W, hW⟩ := h
  refine ⟨w ++ W, fun H hP => ?_⟩
  obtain ⟨H', hH, hP'⟩ := hP.step
  have := hW H' hP'
  rw [hH e he, hH f hf] at this; exact this

/-- **Another model of the same matrix** with the same reference degrees on the arrows. -/
theorem Rel.congr {y y' : ASt p q m} (hB : y'.B = y.B)
    (hg : ∀ i j, 0 < y.B i j → gP p y'.T i j = gP p y.T i j) {e f : Fin (m + 1)} {c₀ : ℤ}
    (h : y'.Rel e f c₀) : y.Rel e f c₀ := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W, fun H hP => hW H (hP.congr hB hg)⟩

/-- Compose with a degree inequality on the left. -/
theorem Rel.faceL {y : ASt p q m} {e g f : Fin (m + 1)}
    (h1 : ∀ H, y.DegOK H → H e ≤ H g) (h2 : y.Rel g f 0) : y.Rel e f 0 := by
  obtain ⟨W, hW⟩ := h2
  exact ⟨W, fun H hP => by have := h1 H hP.deg; have := hW H hP; linarith⟩

/-- Compose with a degree inequality on the right. -/
theorem Rel.faceR {y : ASt p q m} {e g f : Fin (m + 1)} (h1 : y.Rel e g 0)
    (h2 : ∀ H, y.DegOK H → H g ≤ H f) : y.Rel e f 0 := by
  obtain ⟨W, hW⟩ := h1
  exact ⟨W, fun H hP => by have := h2 H hP.deg; have := hW H hP; linarith⟩

/-- **An insertion stage** keeping the labels `e`, `f`. -/
theorem Rel.ins (y : ASt p q m) (L : List (ℕ × ℕ)) (hL : ∀ z ∈ L, z.1 < z.2 ∧ z.2 < p + q + 2)
    (hLL : ∀ z ∈ L, ∀ w ∈ L, ¬ Cross z w) {e f : Fin (m + 1)} {a b : ℕ × ℕ}
    (hTe : y.T e = a) (hTf : y.T f = b) (ha : ∀ z ∈ L, ¬ Cross z a) (hb : ∀ z ∈ L, ¬ Cross z b)
    {c₀ : ℤ} (h : ∀ y' : ASt p q m, y'.c = y.c → (∀ z ∈ L, AE p q y'.c y'.T z) →
      y'.T e = a → y'.T f = b → y'.Rel e f c₀) : y.Rel e f c₀ := by
  obtain ⟨ks, hks, hc, hE, hkeep⟩ := y.exists_insert L hL hLL (fun i => i = e ∨ i = f)
    (fun i hi _ => by
      rcases hi with rfl | rfl
      · rw [hTe]; exact ha
      · rw [hTf]; exact hb)
  refine Rel.pre (fun h' => (hks e h').1 (Or.inl rfl)) (fun h' => (hks f h').1 (Or.inr rfl))
    (h _ hc (by rw [hc]; exact hE) ?_ ?_)
  · rw [hkeep e (Or.inl rfl), hTe]
  · rw [hkeep f (Or.inr rfl), hTf]

/-- **A flip stage.** -/
theorem Rel.flip {y : ASt p q m} {k e f : Fin (m + 1)} {c₀ : ℤ} (he : e ≠ k) (hf : f ≠ k)
    (h : (y.step k).Rel e f c₀) : y.Rel e f c₀ :=
  Rel.pre (w := [k]) (by simpa using he) (by simpa using hf) h

/-! ### Labels, faces and flips -/

/-- The label of a diagonal of the cut polygon. -/
lemma label_at (y : ASt p q m) {z : ℕ × ℕ} (hz : AE p q y.c y.T z) (h2 : z.1 + 2 ≤ z.2)
    (h3 : ¬ (z.1 = 0 ∧ z.2 = p + q + 1)) : ∃ j, y.T j = z ∧ j ≠ y.c := by
  obtain ⟨j, hj, e⟩ := y.h.label_of_edge hz h2 h3
  exact ⟨j, e, hj⟩

/-- Face `a < b < e`: `H (ab) ≤ H (ae)` (arrow `ab → ae`, reference `0`). -/
lemma le_ab_ae (y : ASt p q m) {H : Fin (m + 1) → ℤ} (hdeg : y.DegOK H) {a b e : ℕ} (hbe : b < e)
    (h3 : AE p q y.c y.T (b, e)) {i j : Fin (m + 1)} (hi : y.T i = (a, b)) (hj : y.T j = (a, e))
    (hni : ¬ IsBr p (a, b)) (hnj : ¬ IsBr p (a, e)) : H i ≤ H j := by
  have hsi : Sits p y.c y.T i (a, b) := Or.inl hi.symm
  have hsj : Sits p y.c y.T j (a, e) := Or.inl hj.symm
  have := y.deg_face hdeg hsi hsj (y.h.face_ab_ae hbe h3 hsi hsj)
  unfold gC at this; rw [if_neg hni, if_neg hnj] at this; simp only [lt_irrefl, if_false] at this
  omega

/-- Face `a < b < e`: `H (ae) ≤ H (be)` (arrow `ae → be`, reference `0`). -/
lemma le_ae_be (y : ASt p q m) {H : Fin (m + 1) → ℤ} (hdeg : y.DegOK H) {a b e : ℕ} (hab : a < b)
    (h3 : AE p q y.c y.T (a, b)) {i j : Fin (m + 1)} (hi : y.T i = (a, e)) (hj : y.T j = (b, e))
    (hni : ¬ IsBr p (a, e)) (hnj : ¬ IsBr p (b, e)) : H i ≤ H j := by
  have hsi : Sits p y.c y.T i (a, e) := Or.inl hi.symm
  have hsj : Sits p y.c y.T j (b, e) := Or.inl hj.symm
  have := y.deg_face hdeg hsi hsj (y.h.face_ae_be hab h3 hsi hsj)
  unfold gC at this; rw [if_neg hni, if_neg hnj] at this
  simp only [show ¬ b < a by omega, if_false] at this
  omega

/-- Face `a < b < e`: `H (ab) ≤ H (be)` (arrow `be → ab`, reference `1`). -/
lemma le_ab_be (y : ASt p q m) {H : Fin (m + 1) → ℤ} (hdeg : y.DegOK H) {a b e : ℕ} (hab : a < b)
    (h3 : AE p q y.c y.T (a, e)) {i j : Fin (m + 1)} (hi : y.T i = (a, b)) (hj : y.T j = (b, e))
    (hni : ¬ IsBr p (a, b)) (hnj : ¬ IsBr p (b, e)) : H i ≤ H j := by
  have hsi : Sits p y.c y.T i (a, b) := Or.inl hi.symm
  have hsj : Sits p y.c y.T j (b, e) := Or.inl hj.symm
  have := y.deg_face hdeg hsj hsi (y.h.face_be_ab h3 hsj hsi)
  unfold gC at this; rw [if_neg hnj, if_neg hni] at this
  simp only [show a < b from hab, if_true] at this
  omega

/-- An old edge other than the flipped chord stays an edge. -/
lemma step_AE (y : ASt p q m) {k : Fin (m + 1)} (hk : k ≠ y.c) {z : ℕ × ℕ}
    (hz : AE p q y.c y.T z) (hne : z ≠ y.T k) : AE p q (y.step k).c (y.step k).T z := by
  rw [y.step_c hk]
  rcases hz with hs | ⟨i, hi⟩
  · exact Or.inl hs
  · refine Or.inr ⟨i, ?_⟩
    simp only [Function.comp_apply] at hi ⊢
    have : y.c.succAbove i ≠ k := fun e => hne (by rw [← e]; exact hi.symm)
    rw [y.step_T hk, aflip_apply_ne _ this]; exact hi

/-- **Forward flip** `ac ↦ bd` of a label. -/
lemma step_ac (y : ASt p q m) {k : Fin (m + 1)} (hk : k ≠ y.c) {a b e d : ℕ} (h1 : a < b)
    (h2 : b < e) (h3 : e < d) (E1 : AE p q y.c y.T (a, b)) (E2 : AE p q y.c y.T (b, e))
    (E3 : AE p q y.c y.T (e, d)) (E4 : AE p q y.c y.T (a, d)) (hTk : y.T k = (a, e)) :
    (y.step k).c = y.c ∧ (y.step k).T k = (b, d) ∧ ∀ i, i ≠ k → (y.step k).T i = y.T i := by
  obtain ⟨k', hk'⟩ := exists_pre hk
  have hq : Quad (p + q + 2) (y.T ∘ y.c.succAbove) a b e d := ⟨h1, h2, h3, E1, E2, E3, E4⟩
  refine ⟨y.step_c hk, ?_, fun i hi => by rw [y.step_T hk, aflip_apply_ne _ hi]⟩
  rw [y.step_T hk, aflip_eq y.T hk hk', Function.update_self,
    flipD_ac y.h.tri hq (by simp only [Function.comp_apply, hk']; exact hTk)]

/-- **Backward flip** `bd ↦ ac` of a label. -/
lemma step_bd (y : ASt p q m) {k : Fin (m + 1)} (hk : k ≠ y.c) {a b e d : ℕ} (h1 : a < b)
    (h2 : b < e) (h3 : e < d) (E1 : AE p q y.c y.T (a, b)) (E2 : AE p q y.c y.T (b, e))
    (E3 : AE p q y.c y.T (e, d)) (E4 : AE p q y.c y.T (a, d)) (hTk : y.T k = (b, d)) :
    (y.step k).c = y.c ∧ (y.step k).T k = (a, e) ∧ ∀ i, i ≠ k → (y.step k).T i = y.T i := by
  obtain ⟨k', hk'⟩ := exists_pre hk
  have hq : Quad (p + q + 2) (y.T ∘ y.c.succAbove) a b e d := ⟨h1, h2, h3, E1, E2, E3, E4⟩
  refine ⟨y.step_c hk, ?_, fun i hi => by rw [y.step_T hk, aflip_apply_ne _ hi]⟩
  rw [y.step_T hk, aflip_eq y.T hk hk', Function.update_self,
    flipD_bd y.h.tri hq (by simp only [Function.comp_apply, hk']; exact hTk)]

end ASt

end QuiverMutation.TLP.Annulus
