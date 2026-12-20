import QuiverMutation.TLPSurf.Deg

/-!
# Triangulations of a convex polygon in coordinates (TLPSURF, type A model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A", "Diagonals and reference
degrees": a convex `N`-gon with vertices `0, …, N-1` in boundary order; a chord is written as the
numbered pair `(a, b)`, `a < b < N`.

* `IsSide N z`: a boundary side `(a, a+1)` or `(0, N-1)`; `IsDiag N z`: a diagonal.
* `Cross z w`: the chords cross (an endpoint of `w` strictly inside `z`, the other strictly outside).
* `IsTri N T`: a labelled triangulation `T : Fin n → ℕ × ℕ`: diagonals, injective, pairwise
  noncrossing, and maximal (every diagonal crossing none of them is one of them).
* `Edge N T z`: `z` is a side or a diagonal of `T`.
* Faces: `InnerApex` (the third vertex of the face on the inner side `a < b < c` of a chord `(a, c)`),
  `OuterApex` (the third vertex on the other side), existence (`exists_innerApex`,
  `exists_outerApex`) and uniqueness (`innerApex_unique`, `outerApex_unique`).
* `Quad N T a b c d`: `a < b < c < d` with the four sides `ab, bc, cd, ad` edges; every diagonal is
  `ac` or `bd` of a unique such quadrilateral (`exists_quad`, `quad_unique_ac`, `quad_unique_bd`,
  `quad_ac_bd_false`).
* The flip `flip N T k` replaces `T k` by the other diagonal of its quadrilateral; it is again a
  triangulation (`isTri_flip`), it is the only other diagonal that does so (`eq_flipD_of_isTri`), and
  flipping twice is the identity (`flip_flip`).
-/

namespace QuiverMutation.TLP.Polygon

variable {n : ℕ} (N : ℕ)

/-- A boundary side of the `N`-gon: `(a, a+1)` or `(0, N-1)`. -/
def IsSide (z : ℕ × ℕ) : Prop := z.1 < z.2 ∧ z.2 < N ∧ (z.1 + 1 = z.2 ∨ (z.1 = 0 ∧ z.2 + 1 = N))

/-- A diagonal of the `N`-gon: a numbered pair `(a, b)`, `a < b < N`, that is not a side. -/
def IsDiag (z : ℕ × ℕ) : Prop := z.1 + 2 ≤ z.2 ∧ z.2 < N ∧ ¬ (z.1 = 0 ∧ z.2 + 1 = N)

/-- Two chords cross: one endpoint of `w` lies strictly between the endpoints of `z`, the other
strictly outside. -/
def Cross (z w : ℕ × ℕ) : Prop :=
  (z.1 < w.1 ∧ w.1 < z.2 ∧ (w.2 < z.1 ∨ z.2 < w.2)) ∨
  (z.1 < w.2 ∧ w.2 < z.2 ∧ (w.1 < z.1 ∨ z.2 < w.1))

/-- A labelled triangulation of the convex `N`-gon: a maximal family of pairwise noncrossing
diagonals, labelled injectively by `Fin n`. -/
structure IsTri (T : Fin n → ℕ × ℕ) : Prop where
  diag : ∀ i, IsDiag N (T i)
  inj : Function.Injective T
  noncross : ∀ i j, ¬ Cross (T i) (T j)
  maximal : ∀ z, IsDiag N z → (∀ i, ¬ Cross z (T i)) → ∃ i, T i = z

/-- A side of the polygon or a diagonal of the triangulation. -/
def Edge (T : Fin n → ℕ × ℕ) (z : ℕ × ℕ) : Prop := IsSide N z ∨ ∃ i, T i = z

variable {N}

lemma cross_comm {z w : ℕ × ℕ} (hz : z.1 < z.2) (hw : w.1 < w.2) : Cross z w ↔ Cross w z := by
  unfold Cross; omega

lemma not_cross_self (z : ℕ × ℕ) : ¬ Cross z z := by unfold Cross; omega

lemma Edge.lt {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {z : ℕ × ℕ} (h : Edge N T z) :
    z.1 < z.2 ∧ z.2 < N := by
  rcases h with ⟨h1, h2, -⟩ | ⟨i, rfl⟩
  · exact ⟨h1, h2⟩
  · have := hT.diag i; unfold IsDiag at this; omega

lemma IsTri.lt {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (i : Fin n) :
    (T i).1 + 2 ≤ (T i).2 ∧ (T i).2 < N := by
  have := hT.diag i; unfold IsDiag at this; omega

/-- Edges never cross. -/
theorem edge_noncross {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {z w : ℕ × ℕ} (hz : Edge N T z)
    (hw : Edge N T w) : ¬ Cross z w := by
  have hz' := hz.lt hT; have hw' := hw.lt hT
  rcases hz with hz | ⟨i, rfl⟩
  · unfold IsSide at hz; unfold Cross; omega
  rcases hw with hw | ⟨j, rfl⟩
  · unfold IsSide at hw; unfold Cross; omega
  exact hT.noncross i j

lemma Edge.update {T : Fin n → ℕ × ℕ} {z : ℕ × ℕ} (h : Edge N T z) {k : Fin n} (hk : z ≠ T k)
    (y : ℕ × ℕ) : Edge N (Function.update T k y) z := by
  rcases h with h | ⟨i, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨i, ?_⟩
    have : i ≠ k := fun e => hk (by rw [e])
    rw [Function.update_of_ne this]

lemma edge_of_diag {T : Fin n → ℕ × ℕ} (i : Fin n) : Edge N T (T i) := Or.inr ⟨i, rfl⟩

/-- A chord that is not a side and not crossed by any diagonal is an edge. -/
lemma edge_of_not_cross {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {z : ℕ × ℕ} (h1 : z.1 < z.2)
    (h2 : z.2 < N) (h : ∀ i, ¬ Cross z (T i)) : Edge N T z := by
  by_cases hs : z.1 + 1 = z.2 ∨ (z.1 = 0 ∧ z.2 + 1 = N)
  · exact Or.inl ⟨h1, h2, hs⟩
  · exact Or.inr (hT.maximal z ⟨by omega, h2, by omega⟩ h)

/-- A chord that is not an edge is crossed by a diagonal. -/
lemma exists_cross_of_not_edge {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {z : ℕ × ℕ} (h1 : z.1 < z.2)
    (h2 : z.2 < N) (h : ¬ Edge N T z) : ∃ i, Cross z (T i) := by
  by_contra hc
  push Not at hc
  exact h (edge_of_not_cross hT h1 h2 hc)

/-! ### Faces -/

variable (N) in
/-- `b` is the apex of the face on the inner side of the chord `(a, c)`. -/
def InnerApex (T : Fin n → ℕ × ℕ) (a c b : ℕ) : Prop :=
  a < b ∧ b < c ∧ Edge N T (a, b) ∧ Edge N T (b, c)

variable (N) in
/-- `d` is the apex of the face on the outer side of the chord `(a, c)`. -/
def OuterApex (T : Fin n → ℕ × ℕ) (a c d : ℕ) : Prop :=
  (c < d ∧ Edge N T (a, d) ∧ Edge N T (c, d)) ∨ (d < a ∧ Edge N T (d, a) ∧ Edge N T (d, c))

theorem exists_innerApex {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a c : ℕ} (hac : Edge N T (a, c))
    (h2 : a + 2 ≤ c) : ∃ b, InnerApex N T a c b := by
  classical
  have hc := hac.lt hT
  simp only at hc
  set S := (Finset.Ioo a c).filter (fun w => Edge N T (a, w)) with hS
  have hne : S.Nonempty := ⟨a + 1, by
    simp only [hS, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, Or.inl ⟨by simp, by simp; omega, Or.inl rfl⟩⟩⟩
  have hb := S.max'_mem hne
  have hbmax : ∀ w ∈ S, w ≤ S.max' hne := fun w hw => S.le_max' w hw
  set b := S.max' hne
  simp only [hS, Finset.mem_filter, Finset.mem_Ioo] at hb hbmax
  refine ⟨b, hb.1.1, hb.1.2, hb.2, ?_⟩
  by_contra hbc
  obtain ⟨i, hi⟩ := exists_cross_of_not_edge hT (z := (b, c)) (by simp; omega) (by simp; omega) hbc
  have h1 := edge_noncross hT hac (edge_of_diag i)
  have h2 := edge_noncross hT hb.2 (edge_of_diag i)
  have h3 : (T i).1 = a → (T i).2 < c → (T i).2 ≤ b := by
    intro e e2
    apply hbmax
    have hl := hT.lt i
    refine ⟨⟨by omega, e2⟩, Or.inr ⟨i, ?_⟩⟩
    ext <;> simp [e]
  have hl := hT.lt i
  unfold Cross at hi h1 h2
  simp only at hi h1 h2
  omega

theorem exists_outerApex {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {k : Fin n} {a c : ℕ}
    (hk : T k = (a, c)) : ∃ d, OuterApex N T a c d := by
  classical
  have hdg := hT.diag k
  rw [hk] at hdg
  unfold IsDiag at hdg
  simp only at hdg
  have hac : Edge N T (a, c) := Or.inr ⟨k, hk⟩
  set S2 := (Finset.range a).filter (fun w => Edge N T (w, c)) with hS2
  by_cases hne2 : S2.Nonempty
  · have hd := S2.max'_mem hne2
    have hdmax : ∀ w ∈ S2, w ≤ S2.max' hne2 := fun w hw => S2.le_max' w hw
    set d := S2.max' hne2
    simp only [hS2, Finset.mem_filter, Finset.mem_range] at hd hdmax
    refine ⟨d, Or.inr ⟨hd.1, ?_, hd.2⟩⟩
    by_contra hda
    obtain ⟨i, hi⟩ := exists_cross_of_not_edge hT (z := (d, a)) (by simp; omega) (by simp; omega) hda
    have h1 := edge_noncross hT hac (edge_of_diag i)
    have h2 := edge_noncross hT hd.2 (edge_of_diag i)
    have h3 : (T i).2 = c → (T i).1 < a → (T i).1 ≤ d := by
      intro e e2
      apply hdmax
      refine ⟨e2, Or.inr ⟨i, ?_⟩⟩
      ext <;> simp [e]
    have hl := hT.lt i
    unfold Cross at hi h1 h2
    simp only at hi h1 h2
    omega
  · have hS2e : ∀ w, w < a → ¬ Edge N T (w, c) := by
      intro w hw he
      exact hne2 ⟨w, by simp [hS2, hw, he]⟩
    have hc1 : c + 1 < N := by
      by_contra h
      apply hS2e 0 (by omega)
      exact Or.inl ⟨by simp; omega, by simp; omega, Or.inr ⟨rfl, by simp; omega⟩⟩
    set S1 := (Finset.Ioo c N).filter (fun w => Edge N T (c, w)) with hS1
    have hne1 : S1.Nonempty := ⟨c + 1, by
      simp only [hS1, Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by omega, by omega⟩, Or.inl ⟨by simp, by simp; omega, Or.inl rfl⟩⟩⟩
    have hd := S1.max'_mem hne1
    have hdmax : ∀ w ∈ S1, w ≤ S1.max' hne1 := fun w hw => S1.le_max' w hw
    set d := S1.max' hne1
    simp only [hS1, Finset.mem_filter, Finset.mem_Ioo] at hd hdmax
    refine ⟨d, Or.inl ⟨hd.1.1, ?_, hd.2⟩⟩
    by_contra had
    obtain ⟨i, hi⟩ := exists_cross_of_not_edge hT (z := (a, d)) (by simp; omega) (by simp; omega) had
    have h1 := edge_noncross hT hac (edge_of_diag i)
    have h2 := edge_noncross hT hd.2 (edge_of_diag i)
    have hl := hT.lt i
    have h3 : (T i).1 = c → (T i).2 ≤ d := by
      intro e
      apply hdmax
      refine ⟨⟨by omega, hl.2⟩, Or.inr ⟨i, ?_⟩⟩
      ext <;> simp [e]
    have h4 : (T i).2 = c → ¬ (T i).1 < a := by
      intro e e2
      apply hS2e _ e2
      refine Or.inr ⟨i, ?_⟩
      ext <;> simp [e]
    unfold Cross at hi h1 h2
    simp only at hi h1 h2
    omega

theorem innerApex_unique {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a c b b' : ℕ}
    (h : InnerApex N T a c b) (h' : InnerApex N T a c b') : b = b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  have e1 := edge_noncross hT h3 h4'
  have e2 := edge_noncross hT h3' h4
  unfold Cross at e1 e2
  simp only at e1 e2
  omega

theorem outerApex_unique {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a c d d' : ℕ} (hac : a < c)
    (h : OuterApex N T a c d) (h' : OuterApex N T a c d') : d = d' := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · have e1 := edge_noncross hT h3' h2
    have e2 := edge_noncross hT h3 h2'
    unfold Cross at e1 e2; simp only at e1 e2; omega
  · have e1 := edge_noncross hT h2 h3'
    unfold Cross at e1; simp only at e1; omega
  · have e1 := edge_noncross hT h2' h3
    unfold Cross at e1; simp only at e1; omega
  · have e1 := edge_noncross hT h2 h3'
    have e2 := edge_noncross hT h2' h3
    unfold Cross at e1 e2; simp only at e1 e2; omega

/-! ### Quadrilaterals -/

variable (N) in
/-- `a < b < c < d` with the four sides `ab, bc, cd, ad` edges of `T`. -/
def Quad (T : Fin n → ℕ × ℕ) (a b c d : ℕ) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ Edge N T (a, b) ∧ Edge N T (b, c) ∧ Edge N T (c, d) ∧ Edge N T (a, d)

/-- Every diagonal is `ac` or `bd` of a quadrilateral. -/
theorem exists_quad {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) :
    ∃ a b c d, Quad N T a b c d ∧ (T k = (a, c) ∨ T k = (b, d)) := by
  rcases hk : T k with ⟨u, v⟩
  have hl := hT.lt k
  rw [hk] at hl; simp only at hl
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_innerApex hT (a := u) (c := v) (Or.inr ⟨k, hk⟩) hl.1
  obtain ⟨z, hz⟩ := exists_outerApex hT hk
  rcases hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨u, w, v, z, ⟨hw1, hw2, h1, hw3, hw4, h3, h2⟩, Or.inl rfl⟩
  · exact ⟨z, u, w, v, ⟨h1, hw1, hw2, h2, hw3, hw4, h3⟩, Or.inr rfl⟩

lemma Quad.innerApex_ac {T : Fin n → ℕ × ℕ} {a b c d : ℕ} (h : Quad N T a b c d) :
    InnerApex N T a c b := ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

lemma Quad.outerApex_ac {T : Fin n → ℕ × ℕ} {a b c d : ℕ} (h : Quad N T a b c d) :
    OuterApex N T a c d := Or.inl ⟨h.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩

lemma Quad.innerApex_bd {T : Fin n → ℕ × ℕ} {a b c d : ℕ} (h : Quad N T a b c d) :
    InnerApex N T b d c := ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

lemma Quad.outerApex_bd {T : Fin n → ℕ × ℕ} {a b c d : ℕ} (h : Quad N T a b c d) :
    OuterApex N T b d a := Or.inr ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

/-- A diagonal is not both `ac` of one quadrilateral and `bd` of another. -/
theorem quad_ac_bd_false {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d a' b' c' d' : ℕ}
    (h : Quad N T a b c d) (h' : Quad N T a' b' c' d') (e : (a, c) = (b', d')) : False := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := outerApex_unique hT (by have := h.1; have := h.2.1; omega) h.outerApex_ac h'.outerApex_bd
  have := h.2.2.1; have := h'.1; have := h.1; have := h.2.1
  omega

theorem quad_unique_ac {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d a' b' c' d' : ℕ}
    (h : Quad N T a b c d) (h' : Quad N T a' b' c' d') (e : (a, c) = (a', c')) :
    b = b' ∧ d = d' := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨innerApex_unique hT h.innerApex_ac h'.innerApex_ac,
    outerApex_unique hT (by have := h.1; have := h.2.1; omega) h.outerApex_ac h'.outerApex_ac⟩

theorem quad_unique_bd {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d a' b' c' d' : ℕ}
    (h : Quad N T a b c d) (h' : Quad N T a' b' c' d') (e : (b, d) = (b', d')) :
    a = a' ∧ c = c' := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨outerApex_unique hT (by have := h.2.1; have := h.2.2.1; omega) h.outerApex_bd
      h'.outerApex_bd, innerApex_unique hT h.innerApex_bd h'.innerApex_bd⟩

/-! ### Crossing a quadrilateral -/

/-- A chord crossing `ac` crosses a side of the quadrilateral or is `bd`. -/
lemma cross_quad_ac {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) {z : ℕ × ℕ}
    (hz : z.1 < z.2) (h : Cross z (a, c)) :
    Cross z (a, b) ∨ Cross z (b, c) ∨ Cross z (c, d) ∨ Cross z (a, d) ∨ z = (b, d) := by
  obtain ⟨p, q⟩ := z
  unfold Cross at *
  simp only [Prod.mk.injEq] at *
  omega

/-- A chord crossing `bd` crosses a side of the quadrilateral or is `ac`. -/
lemma cross_quad_bd {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) {z : ℕ × ℕ}
    (hz : z.1 < z.2) (h : Cross z (b, d)) :
    Cross z (a, b) ∨ Cross z (b, c) ∨ Cross z (c, d) ∨ Cross z (a, d) ∨ z = (a, c) := by
  obtain ⟨p, q⟩ := z
  unfold Cross at *
  simp only [Prod.mk.injEq] at *
  omega

/-! ### Flips -/

variable (N) in
/-- The diagonal replacing `T k` under the flip: the other diagonal of its quadrilateral. -/
noncomputable def flipD (T : Fin n → ℕ × ℕ) (k : Fin n) : ℕ × ℕ := by
  classical
  exact if h : ∃ q : ℕ × ℕ × ℕ × ℕ, Quad N T q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ T k = (q.1, q.2.2.1) then
    (h.choose.2.1, h.choose.2.2.2)
  else if h' : ∃ q : ℕ × ℕ × ℕ × ℕ, Quad N T q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ T k = (q.2.1, q.2.2.2) then
    (h'.choose.1, h'.choose.2.2.1)
  else T k

variable (N) in
/-- The flip of `T` at `k`. -/
noncomputable def flip (T : Fin n → ℕ × ℕ) (k : Fin n) : Fin n → ℕ × ℕ :=
  Function.update T k (flipD N T k)

theorem flipD_ac {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {k : Fin n} {a b c d : ℕ}
    (hq : Quad N T a b c d) (hk : T k = (a, c)) : flipD N T k = (b, d) := by
  have hex : ∃ q : ℕ × ℕ × ℕ × ℕ, Quad N T q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ T k = (q.1, q.2.2.1) :=
    ⟨(a, b, c, d), hq, hk⟩
  unfold flipD
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have := quad_unique_ac hT hq h1 (hk.symm.trans h2)
  rw [this.1, this.2]

theorem flipD_bd {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {k : Fin n} {a b c d : ℕ}
    (hq : Quad N T a b c d) (hk : T k = (b, d)) : flipD N T k = (a, c) := by
  have hn : ¬ ∃ q : ℕ × ℕ × ℕ × ℕ, Quad N T q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ T k = (q.1, q.2.2.1) := by
    rintro ⟨q, h1, h2⟩
    exact quad_ac_bd_false hT h1 hq (h2.symm.trans hk)
  have hex : ∃ q : ℕ × ℕ × ℕ × ℕ, Quad N T q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ T k = (q.2.1, q.2.2.2) :=
    ⟨(a, b, c, d), hq, hk⟩
  unfold flipD
  rw [dif_neg hn, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have := quad_unique_bd hT hq h1 (hk.symm.trans h2)
  rw [this.1, this.2]

/-- **Flipping a diagonal of a quadrilateral gives a triangulation.** -/
theorem isTri_update_quad {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {k : Fin n} {a b c d : ℕ}
    (hq : Quad N T a b c d) {w : ℕ × ℕ}
    (hkw : (T k = (a, c) ∧ w = (b, d)) ∨ (T k = (b, d) ∧ w = (a, c))) :
    IsTri N (Function.update T k w) := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have hN := (ecd.lt hT).2
  simp only at hN
  -- quadrilateral sides are edges different from `T k`, hence edges after the update
  have hsides : ∀ z, Cross z (T k) → z.1 < z.2 →
      Cross z (a, b) ∨ Cross z (b, c) ∨ Cross z (c, d) ∨ Cross z (a, d) ∨ z = w := by
    intro z hz hz'
    rcases hkw with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · rw [hk] at hz; exact cross_quad_ac h1 h2 h3 hz' hz
    · rw [hk] at hz; exact cross_quad_bd h1 h2 h3 hz' hz
  have hwk : Cross w (T k) := by
    rcases hkw with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> rw [hk] <;> unfold Cross <;> simp only <;> omega
  have hwl : w.1 < w.2 := by rcases hkw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp only <;> omega
  -- the old diagonals other than `T k` do not cross `w`
  have hold : ∀ i, i ≠ k → ¬ Cross (T i) w := by
    intro i hik hc
    have hl := hT.lt i
    have : T i ≠ T k := fun e => hik (hT.inj e)
    -- `T i` crosses `w`, so `T i` crosses `T k` or a side
    rcases hkw with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · rcases cross_quad_bd h1 h2 h3 (by omega) hc with e | e | e | e | e
      · exact edge_noncross hT (edge_of_diag i) eab e
      · exact edge_noncross hT (edge_of_diag i) ebc e
      · exact edge_noncross hT (edge_of_diag i) ecd e
      · exact edge_noncross hT (edge_of_diag i) ead e
      · exact this (e.trans hk.symm)
    · rcases cross_quad_ac h1 h2 h3 (by omega) hc with e | e | e | e | e
      · exact edge_noncross hT (edge_of_diag i) eab e
      · exact edge_noncross hT (edge_of_diag i) ebc e
      · exact edge_noncross hT (edge_of_diag i) ecd e
      · exact edge_noncross hT (edge_of_diag i) ead e
      · exact this (e.trans hk.symm)
  have hold' : ∀ i, i ≠ k → ¬ Cross w (T i) := by
    intro i hik hc
    have hl := hT.lt i
    exact hold i hik ((cross_comm hwl (by omega)).1 hc)
  have hwdiag : IsDiag N w := by
    rcases hkw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> unfold IsDiag <;> simp only <;> omega
  refine ⟨fun i => ?_, ?_, fun i j => ?_, fun z hz hcz => ?_⟩
  · by_cases hi : i = k
    · subst hi; rw [Function.update_self]; exact hwdiag
    · rw [Function.update_of_ne hi]; exact hT.diag i
  · intro i j e
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj]
    · subst hi; rw [Function.update_self, Function.update_of_ne hj] at e
      exfalso; have := hT.noncross j i; rw [← e] at this; exact this hwk
    · subst hj; rw [Function.update_self, Function.update_of_ne hi] at e
      exfalso; have := hT.noncross i j; rw [e] at this; exact this hwk
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at e; exact hT.inj e
  · by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; rw [Function.update_self]; exact not_cross_self w
    · subst hi; rw [Function.update_self, Function.update_of_ne hj]; exact hold' j hj
    · subst hj; rw [Function.update_self, Function.update_of_ne hi]; exact hold i hi
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hT.noncross i j
  · have hzl : z.1 < z.2 := by unfold IsDiag at hz; omega
    by_cases hzk : Cross z (T k)
    · have hside : ∀ s, Edge N T s → s ≠ T k → ¬ Cross z s := by
        intro s hs hsk hc
        rcases hs with hs | ⟨i, rfl⟩
        · unfold IsSide at hs; unfold Cross at hc; unfold IsDiag at hz; omega
        · have hik : i ≠ k := fun e => hsk (by rw [e])
          have := hcz i; rw [Function.update_of_ne hik] at this; exact this hc
      have hne : ∀ s : ℕ × ℕ, (s = (a, b) ∨ s = (b, c) ∨ s = (c, d) ∨ s = (a, d)) → s ≠ T k := by
        intro s hs e
        rcases hkw with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hk] at e <;>
          rcases hs with rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega
      rcases hsides z hzk hzl with e | e | e | e | e
      · exact absurd e (hside _ eab (hne _ (by simp)))
      · exact absurd e (hside _ ebc (hne _ (by simp)))
      · exact absurd e (hside _ ecd (hne _ (by simp)))
      · exact absurd e (hside _ ead (hne _ (by simp)))
      · exact ⟨k, by rw [Function.update_self, e]⟩
    · obtain ⟨j, hj⟩ := hT.maximal z hz (fun i => by
        by_cases hik : i = k
        · subst hik; exact hzk
        · have := hcz i; rwa [Function.update_of_ne hik] at this)
      by_cases hjk : j = k
      · subst hjk
        exfalso
        have := hcz j
        rw [Function.update_self, ← hj] at this
        have hl := hT.lt j
        exact this ((cross_comm hwl (by omega)).1 hwk)
      · exact ⟨j, by rw [Function.update_of_ne hjk, hj]⟩

theorem isTri_flip {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) : IsTri N (flip N T k) := by
  obtain ⟨a, b, c, d, hq, hk | hk⟩ := exists_quad hT k
  · exact isTri_update_quad hT hq (Or.inl ⟨hk, flipD_ac hT hq hk⟩)
  · exact isTri_update_quad hT hq (Or.inr ⟨hk, flipD_bd hT hq hk⟩)

/-- **The flip is the only other diagonal completing the remaining ones to a triangulation.** -/
theorem eq_flipD_of_isTri {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {k : Fin n} {y : ℕ × ℕ}
    (h' : IsTri N (Function.update T k y)) (hy : y ≠ T k) : y = flipD N T k := by
  have hyk : Cross y (T k) := by
    by_contra hc
    obtain ⟨j, hj⟩ := hT.maximal y (by have := h'.diag k; rwa [Function.update_self] at this)
      (fun i => by
        by_cases hik : i = k
        · subst hik; exact hc
        · have := h'.noncross k i
          rwa [Function.update_self, Function.update_of_ne hik] at this)
    by_cases hjk : j = k
    · subst hjk; exact hy hj.symm
    · have := h'.inj (a₁ := j) (a₂ := k) (by rw [Function.update_of_ne hjk, Function.update_self, hj])
      exact hjk this
  have hyl : y.1 < y.2 := by have := h'.diag k; rw [Function.update_self] at this; unfold IsDiag at this; omega
  have hside : ∀ s, Edge N T s → s ≠ T k → ¬ Cross y s := by
    intro s hs hsk
    have := edge_noncross h' (z := y) (w := s) (Or.inr ⟨k, Function.update_self _ _ _⟩)
      (hs.update hsk y)
    exact this
  obtain ⟨a, b, c, d, ⟨h1, h2, h3, eab, ebc, ecd, ead⟩, hk | hk⟩ := exists_quad hT k
  · rw [flipD_ac hT ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ hk]
    rw [hk] at hyk hside
    rcases cross_quad_ac h1 h2 h3 hyl hyk with e | e | e | e | e
    · exact absurd e (hside _ eab (by simp; omega))
    · exact absurd e (hside _ ebc (by simp; omega))
    · exact absurd e (hside _ ecd (by simp; omega))
    · exact absurd e (hside _ ead (by simp; omega))
    · exact e
  · rw [flipD_bd hT ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ hk]
    rw [hk] at hyk hside
    rcases cross_quad_bd h1 h2 h3 hyl hyk with e | e | e | e | e
    · exact absurd e (hside _ eab (by simp; omega))
    · exact absurd e (hside _ ebc (by simp; omega))
    · exact absurd e (hside _ ecd (by simp; omega))
    · exact absurd e (hside _ ead (by simp; omega))
    · exact e

lemma flipD_ne {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) : flipD N T k ≠ T k := by
  obtain ⟨a, b, c, d, hq, hk | hk⟩ := exists_quad hT k
  · rw [flipD_ac hT hq hk, hk]; obtain ⟨h1, h2, h3, -⟩ := hq
    intro e; simp only [Prod.mk.injEq] at e; omega
  · rw [flipD_bd hT hq hk, hk]; obtain ⟨h1, h2, h3, -⟩ := hq
    intro e; simp only [Prod.mk.injEq] at e; omega

/-- **Flipping twice is the identity.** -/
theorem flip_flip {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) :
    flip N (flip N T k) k = T := by
  have h1 := isTri_flip hT k
  have e : Function.update (flip N T k) k (T k) = T := by
    unfold flip; rw [Function.update_idem, Function.update_eq_self]
  have h2 : IsTri N (Function.update (flip N T k) k (T k)) := by rw [e]; exact hT
  have hne : T k ≠ flip N T k k := by
    unfold flip; rw [Function.update_self]; exact (flipD_ne hT k).symm
  have := eq_flipD_of_isTri h1 h2 hne
  unfold flip at this ⊢
  rw [← this, Function.update_idem, Function.update_eq_self]

lemma flip_apply_ne (T : Fin n → ℕ × ℕ) {k i : Fin n} (h : i ≠ k) : flip N T k i = T i := by
  unfold flip; rw [Function.update_of_ne h]

lemma flip_apply_self (T : Fin n → ℕ × ℕ) (k : Fin n) : flip N T k k = flipD N T k := by
  unfold flip; rw [Function.update_self]

end QuiverMutation.TLP.Polygon
