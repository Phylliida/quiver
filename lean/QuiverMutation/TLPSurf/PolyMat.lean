import QuiverMutation.TLPSurf.PolyGeom

/-!
# The signed adjacency matrix of a polygon triangulation and flips (TLPSURF, type A model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A", "Diagonals and reference
degrees": each triangular face `a < b < c` gives the cycle `ab → ac → bc → ab`, restricted to the sides
that are diagonals; the reference degree is `1` on `bc → ab` and `0` on the other two arrows (the cut
degrees of the lexicographic order of the pairs).

* `ArrE E x y`: `x → y` in a face whose sides satisfy `E` (three shapes: `ab → ac`, `ac → bc`,
  `bc → ab`, the third side satisfying `E`). `polyB N T`: the signed adjacency matrix (`1` for an
  arrow, `-1` for a reversed arrow); `polyB_isSkew`.
* `gref T i j = [(T j).1 < (T i).1]`: the reference degrees.
* Neighbours of the diagonals of a quadrilateral `a < b < c < d`: `arr_to_ac`, `arr_from_ac`,
  `arr_to_bd`, `arr_from_bd` (the arrows at `ac` are `ab → ac → bc`, `cd → ac → ad`).
* `arr_update_ac`: the arrows between the other diagonals after the flip `ac ↦ bd`.
-/

namespace QuiverMutation.TLP.Polygon

open QuiverMutation
open scoped Classical

variable {n N : ℕ}

/-- Arrows in the faces of a triangulation with edge predicate `E`: `ab → ac`, `ac → bc`, `bc → ab`
for `a < b < c`, the third side satisfying `E`. -/
def ArrE (E : ℕ × ℕ → Prop) (x y : ℕ × ℕ) : Prop :=
  (x.1 = y.1 ∧ x.2 < y.2 ∧ E (x.2, y.2)) ∨ (x.2 = y.2 ∧ x.1 < y.1 ∧ E (x.1, y.1)) ∨
  (x.1 = y.2 ∧ E (y.1, x.2))

variable (N) in
/-- **The signed adjacency matrix of a triangulation** of the `N`-gon, labelled by `T`. -/
noncomputable def polyB (T : Fin n → ℕ × ℕ) : Mat n := by
  classical
  exact fun i j => if ArrE (Edge N T) (T i) (T j) then 1
    else if ArrE (Edge N T) (T j) (T i) then -1 else 0

/-- **Reference degrees**: `1` exactly on the arrows `bc → ab` (the first coordinate decreases). -/
def gref (T : Fin n → ℕ × ℕ) (i j : Fin n) : ℤ := if (T j).1 < (T i).1 then 1 else 0

lemma arrE_asymm {E : ℕ × ℕ → Prop} {x y : ℕ × ℕ} (hx : x.1 < x.2) (hy : y.1 < y.2)
    (h : ArrE E x y) : ¬ ArrE E y x := by
  unfold ArrE at *
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;>
    rintro (⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ | ⟨h3, -⟩) <;> omega

lemma not_arrE_self {E : ℕ × ℕ → Prop} {x : ℕ × ℕ} (hx : x.1 < x.2) : ¬ ArrE E x x := by
  unfold ArrE
  rintro (⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ | ⟨h3, -⟩) <;> omega

/-- The indicator of a proposition. -/
noncomputable def ind (P : Prop) : ℤ := if P then 1 else 0

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h

lemma polyB_apply {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (i j : Fin n) :
    polyB N T i j = ind (ArrE (Edge N T) (T i) (T j)) - ind (ArrE (Edge N T) (T j) (T i)) := by
  have hi := hT.lt i; have hj := hT.lt j
  unfold polyB
  by_cases h1 : ArrE (Edge N T) (T i) (T j)
  · have h2 := arrE_asymm (by omega) (by omega) h1
    rw [ind_pos h1, ind_neg h2]; simp only [h1, if_true]; ring
  · by_cases h2 : ArrE (Edge N T) (T j) (T i)
    · rw [ind_neg h1, ind_pos h2]; simp only [h1, h2, if_true, if_false]; ring
    · rw [ind_neg h1, ind_neg h2]; simp only [h1, h2, if_false]; ring

theorem polyB_isSkew {T : Fin n → ℕ × ℕ} (hT : IsTri N T) : IsSkew (polyB N T) := by
  intro i j
  rw [polyB_apply hT, polyB_apply hT]; ring

lemma polyB_pos_iff {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (i j : Fin n) :
    0 < polyB N T i j ↔ ArrE (Edge N T) (T i) (T j) := by
  have hi := hT.lt i; have hj := hT.lt j
  rw [polyB_apply hT]
  by_cases h1 : ArrE (Edge N T) (T i) (T j)
  · have h2 := arrE_asymm (by omega) (by omega) h1
    rw [ind_pos h1, ind_neg h2]; simp [h1]
  · by_cases h2 : ArrE (Edge N T) (T j) (T i)
    · rw [ind_neg h1, ind_pos h2]; simp [h1]
    · rw [ind_neg h1, ind_neg h2]; simp [h1]

lemma polyB_self {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (i : Fin n) : polyB N T i i = 0 := by
  rw [polyB_apply hT]; ring

/-! ### Neighbours of the diagonals of a quadrilateral -/

section Quad

variable {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d : ℕ} (hq : Quad N T a b c d)
include hT hq

theorem arr_to_ac (j : Fin n) :
    ArrE (Edge N T) (T j) (a, c) ↔ T j = (a, b) ∨ T j = (c, d) := by
  have hl := hT.lt j
  have hj : Edge N T (T j) := edge_of_diag j
  have hin := hq.innerApex_ac; have hout := hq.outerApex_ac
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases hTj : T j with ⟨p, q⟩
  rw [hTj] at hl hj
  simp only at hl
  unfold ArrE
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e3⟩)
    · subst e1
      exact Or.inl ⟨rfl, innerApex_unique hT ⟨by omega, e2, hj, e3⟩ hin⟩
    · subst e1
      have := outerApex_unique hT (by omega) (Or.inr ⟨e2, e3, hj⟩) hout
      omega
    · subst e1
      exact Or.inr ⟨rfl, outerApex_unique hT (by omega) (Or.inl ⟨by omega, e3, hj⟩) hout⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, h2, ebc⟩
    · exact Or.inr (Or.inr ⟨rfl, ead⟩)

theorem arr_from_ac (j : Fin n) :
    ArrE (Edge N T) (a, c) (T j) ↔ T j = (b, c) ∨ T j = (a, d) := by
  have hl := hT.lt j
  have hj : Edge N T (T j) := edge_of_diag j
  have hin := hq.innerApex_ac; have hout := hq.outerApex_ac
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases hTj : T j with ⟨p, q⟩
  rw [hTj] at hl hj
  simp only at hl
  unfold ArrE
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e3⟩)
    · subst e1
      exact Or.inr ⟨rfl, outerApex_unique hT (by omega) (Or.inl ⟨e2, hj, e3⟩) hout⟩
    · subst e1
      exact Or.inl ⟨innerApex_unique hT ⟨e2, by omega, e3, hj⟩ hin, rfl⟩
    · subst e1
      have := outerApex_unique hT (by omega) (Or.inr ⟨by omega, hj, e3⟩) hout
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, h1, eab⟩)
    · exact Or.inl ⟨rfl, h3, ecd⟩

theorem arr_to_bd (j : Fin n) :
    ArrE (Edge N T) (T j) (b, d) ↔ T j = (b, c) ∨ T j = (a, d) := by
  have hl := hT.lt j
  have hj : Edge N T (T j) := edge_of_diag j
  have hin := hq.innerApex_bd; have hout := hq.outerApex_bd
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases hTj : T j with ⟨p, q⟩
  rw [hTj] at hl hj
  simp only at hl
  unfold ArrE
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e3⟩)
    · subst e1
      exact Or.inl ⟨rfl, innerApex_unique hT ⟨by omega, e2, hj, e3⟩ hin⟩
    · subst e1
      exact Or.inr ⟨outerApex_unique hT (by omega) (Or.inr ⟨e2, e3, hj⟩) hout, rfl⟩
    · subst e1
      have := outerApex_unique hT (by omega) (Or.inl ⟨by omega, e3, hj⟩) hout
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, h3, ecd⟩
    · exact Or.inr (Or.inl ⟨rfl, h1, eab⟩)

theorem arr_from_bd (j : Fin n) :
    ArrE (Edge N T) (b, d) (T j) ↔ T j = (a, b) ∨ T j = (c, d) := by
  have hl := hT.lt j
  have hj : Edge N T (T j) := edge_of_diag j
  have hin := hq.innerApex_bd; have hout := hq.outerApex_bd
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases hTj : T j with ⟨p, q⟩
  rw [hTj] at hl hj
  simp only at hl
  unfold ArrE
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e3⟩)
    · subst e1
      have := outerApex_unique hT (by omega) (Or.inl ⟨e2, hj, e3⟩) hout
      omega
    · subst e1
      exact Or.inr ⟨innerApex_unique hT ⟨e2, by omega, e3, hj⟩ hin, rfl⟩
    · subst e1
      exact Or.inl ⟨outerApex_unique hT (by omega) (Or.inr ⟨by omega, hj, e3⟩) hout, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, ead⟩)
    · exact Or.inr (Or.inl ⟨rfl, h2, ebc⟩)

end Quad

/-! ### Edges after a flip -/

lemma edge_update_iff {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {k : Fin n} {w : ℕ × ℕ} (z : ℕ × ℕ) :
    Edge N (Function.update T k w) z ↔ (Edge N T z ∧ z ≠ T k) ∨ z = w := by
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · left
      refine ⟨Or.inl h, fun e => ?_⟩
      have := hT.diag k
      rw [← e] at this; unfold IsSide at h; unfold IsDiag at this; omega
    · by_cases hik : i = k
      · subst hik; right; rw [Function.update_self]
      · left
        rw [Function.update_of_ne hik]
        exact ⟨edge_of_diag i, fun e => hik (hT.inj e)⟩
  · rintro (⟨h, hne⟩ | rfl)
    · exact h.update hne w
    · exact Or.inr ⟨k, Function.update_self _ _ _⟩

lemma Quad.update {T : Fin n → ℕ × ℕ} {a b c d : ℕ} (hq : Quad N T a b c d) {k : Fin n}
    (hk : T k = (a, c) ∨ T k = (b, d)) (w : ℕ × ℕ) : Quad N (Function.update T k w) a b c d := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have hne : ∀ s : ℕ × ℕ, (s = (a, b) ∨ s = (b, c) ∨ s = (c, d) ∨ s = (a, d)) → s ≠ T k := by
    intro s hs e
    rcases hk with hk | hk <;> rw [hk] at e <;>
      rcases hs with rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega
  exact ⟨h1, h2, h3, eab.update (hne _ (by simp)) w, ebc.update (hne _ (by simp)) w,
    ecd.update (hne _ (by simp)) w, ead.update (hne _ (by simp)) w⟩

/-- **Arrows between the other diagonals after the flip `ac ↦ bd`**: the arrows `bc → ab` and
`ad → cd` disappear (their face contained `ac`), the arrows `ab → ad` and `cd → bc` appear (faces
`abd`, `bcd`), all others are unchanged. -/
theorem arr_update_ac {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d : ℕ} (hq : Quad N T a b c d)
    {k : Fin n} (hk : T k = (a, c)) {i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    ArrE (Edge N (Function.update T k (b, d))) (T i) (T j) ↔
      (ArrE (Edge N T) (T i) (T j) ∧ ¬ (T i = (b, c) ∧ T j = (a, b)) ∧
        ¬ (T i = (a, d) ∧ T j = (c, d))) ∨
      (T i = (a, b) ∧ T j = (a, d)) ∨ (T i = (c, d) ∧ T j = (b, c)) := by
  have hT' := isTri_update_quad hT hq (Or.inl ⟨hk, rfl⟩)
  have hq' := hq.update (Or.inl hk) (b, d)
  have hE' := edge_update_iff hT (k := k) (w := (b, d))
  rw [hk] at hE'
  have hinA := hq.innerApex_ac; have houtA := hq.outerApex_ac
  have hinB := hq'.innerApex_bd; have houtB := hq'.outerApex_bd
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have hxl := hT.lt i; have hyl := hT.lt j
  have hx : Edge N T (T i) := edge_of_diag i
  have hy : Edge N T (T j) := edge_of_diag j
  have hxk : T i ≠ (a, c) := fun e => hi (hT.inj (e.trans hk.symm))
  have hyk : T j ≠ (a, c) := fun e => hj (hT.inj (e.trans hk.symm))
  have hx' : Edge N (Function.update T k (b, d)) (T i) := (hE' _).2 (Or.inl ⟨hx, hxk⟩)
  have hy' : Edge N (Function.update T k (b, d)) (T j) := (hE' _).2 (Or.inl ⟨hy, hyk⟩)
  set E' := Edge N (Function.update T k (b, d))
  rcases hTi : T i with ⟨x1, x2⟩
  rcases hTj : T j with ⟨y1, y2⟩
  rw [hTi] at hxl hx hx' hxk
  rw [hTj] at hyl hy hy' hyk
  simp only at hxl hyl
  unfold ArrE
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e3⟩)
    · rcases (hE' _).1 e3 with ⟨e4, -⟩ | e4
      · refine Or.inl ⟨Or.inl ⟨e1, e2, e4⟩, by omega, by omega⟩
      · simp only [Prod.mk.injEq] at e4
        obtain ⟨rfl, rfl⟩ := e4
        subst e1
        have := outerApex_unique hT' (by omega) (Or.inr ⟨by omega, hx', hy'⟩) houtB
        exact Or.inr (Or.inl ⟨⟨this, rfl⟩, this, rfl⟩)
    · rcases (hE' _).1 e3 with ⟨e4, e5⟩ | e4
      · refine Or.inl ⟨Or.inr (Or.inl ⟨e1, e2, e4⟩), by omega, ?_⟩
        rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact e5 rfl
      · simp only [Prod.mk.injEq] at e4
        obtain ⟨rfl, rfl⟩ := e4
        subst e1
        have := outerApex_unique hT' (by omega) (Or.inl ⟨by omega, hx', hy'⟩) houtB
        omega
    · rcases (hE' _).1 e3 with ⟨e4, e5⟩ | e4
      · refine Or.inl ⟨Or.inr (Or.inr ⟨e1, e4⟩), ?_, by omega⟩
        rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact e5 rfl
      · simp only [Prod.mk.injEq] at e4
        obtain ⟨rfl, rfl⟩ := e4
        subst e1
        have := innerApex_unique hT' ⟨by omega, by omega, hy', hx'⟩ hinB
        exact Or.inr (Or.inr ⟨⟨this, rfl⟩, rfl, this⟩)
  · rintro (⟨(⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e3⟩), n1, n2⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ |
      ⟨⟨rfl, rfl⟩, rfl, rfl⟩)
    · refine Or.inl ⟨e1, e2, (hE' _).2 (Or.inl ⟨e3, ?_⟩)⟩
      intro e4
      simp only [Prod.mk.injEq] at e4
      obtain ⟨rfl, rfl⟩ := e4
      subst e1
      have := outerApex_unique hT (by omega) (Or.inr ⟨by omega, hx, hy⟩) houtA
      omega
    · refine Or.inr (Or.inl ⟨e1, e2, (hE' _).2 (Or.inl ⟨e3, ?_⟩)⟩)
      intro e4
      simp only [Prod.mk.injEq] at e4
      obtain ⟨rfl, rfl⟩ := e4
      subst e1
      have := outerApex_unique hT (by omega) (Or.inl ⟨by omega, hx, hy⟩) houtA
      exact n2 ⟨⟨rfl, this⟩, rfl, this⟩
    · refine Or.inr (Or.inr ⟨e1, (hE' _).2 (Or.inl ⟨e3, ?_⟩)⟩)
      intro e4
      simp only [Prod.mk.injEq] at e4
      obtain ⟨rfl, rfl⟩ := e4
      subst e1
      have := innerApex_unique hT ⟨by omega, by omega, hy, hx⟩ hinA
      exact n1 ⟨⟨this, rfl⟩, rfl, this⟩
    · exact Or.inl ⟨rfl, by omega, (hE' _).2 (Or.inr rfl)⟩
    · exact Or.inr (Or.inr ⟨rfl, (hE' _).2 (Or.inr rfl)⟩)

end QuiverMutation.TLP.Polygon
