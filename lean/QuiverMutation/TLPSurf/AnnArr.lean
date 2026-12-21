import QuiverMutation.TLPSurf.AnnModel

/-!
# Arrows between arbitrary edges under a flip (TLPSURF4, affine A)

The type A lemmas `arr_to_ac`, …, `arr_update_ac` of `PolyMat.lean` for arbitrary edges (sides of the
polygon included), and the per-chord form of the flip–mutation identity:
`phi E' x y = phi E x y + pos(phi E x κ)·pos(phi E κ y) − pos(−phi E x κ)·pos(−phi E κ y)` for the
flip `κ = ac ↦ bd` (`phi_update_ac`), and `phi E' bd y = −phi E ac y` (`phi_update_k`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n N : ℕ}

/-- The indicator identity behind the flip (copy of the private lemma of `PolyMut.lean`). -/
lemma ind_identity' {Axy Ayx A'xy A'yx PA PB PC PD QA QB QC QD : Prop}
    (h1 : A'xy ↔ (Axy ∧ ¬(PB ∧ QA) ∧ ¬(PD ∧ QC)) ∨ (PA ∧ QD) ∨ (PC ∧ QB))
    (h2 : A'yx ↔ (Ayx ∧ ¬(QB ∧ PA) ∧ ¬(QD ∧ PC)) ∨ (QA ∧ PD) ∨ (QC ∧ PB))
    (f1 : PB → QA → Axy) (f2 : PD → QC → Axy) (f3 : PA → QD → ¬Axy) (f4 : PC → QB → ¬Axy)
    (g1 : QB → PA → Ayx) (g2 : QD → PC → Ayx) (g3 : QA → PD → ¬Ayx) (g4 : QC → PB → ¬Ayx)
    (hs : Axy → ¬ Ayx)
    (hP : (PA ∧ ¬PB ∧ ¬PC ∧ ¬PD) ∨ (¬PA ∧ PB ∧ ¬PC ∧ ¬PD) ∨ (¬PA ∧ ¬PB ∧ PC ∧ ¬PD) ∨
      (¬PA ∧ ¬PB ∧ ¬PC ∧ PD) ∨ (¬PA ∧ ¬PB ∧ ¬PC ∧ ¬PD))
    (hQ : (QA ∧ ¬QB ∧ ¬QC ∧ ¬QD) ∨ (¬QA ∧ QB ∧ ¬QC ∧ ¬QD) ∨ (¬QA ∧ ¬QB ∧ QC ∧ ¬QD) ∨
      (¬QA ∧ ¬QB ∧ ¬QC ∧ QD) ∨ (¬QA ∧ ¬QB ∧ ¬QC ∧ ¬QD)) :
    ind A'xy - ind A'yx =
      ind Axy - ind Ayx + pos (ind (PA ∨ PC) - ind (PB ∨ PD)) * pos (ind (QB ∨ QD) - ind (QA ∨ QC)) -
        pos (-(ind (PA ∨ PC) - ind (PB ∨ PD))) * pos (-(ind (QB ∨ QD) - ind (QA ∨ QC))) := by
  simp only [ind]
  rcases hP with ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ | ⟨pa, pb, pc, pd⟩ |
      ⟨pa, pb, pc, pd⟩ <;>
    rcases hQ with ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ | ⟨qa, qb, qc, qd⟩ |
      ⟨qa, qb, qc, qd⟩ <;>
    by_cases ax : Axy <;> by_cases ay : Ayx <;>
    simp only [pa, pb, pc, pd, qa, qb, qc, qd, ax, ay, true_and, and_true, false_and, and_false,
      not_true_eq_false, not_false_eq_true, or_false, false_or, true_or, or_true, iff_true,
      iff_false, true_implies, false_implies, imp_false, not_true, if_true, if_false,
      IsEmpty.forall_iff, forall_const] at h1 h2 f1 f2 f3 f4 g1 g2 g3 g4 hs ⊢ <;>
    simp only [h1, h2, if_true, if_false, pos] <;> norm_num

private lemma five_cases' {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (x : ℕ × ℕ) :
    (x = (a, b) ∧ ¬x = (b, c) ∧ ¬x = (c, d) ∧ ¬x = (a, d)) ∨
    (¬x = (a, b) ∧ x = (b, c) ∧ ¬x = (c, d) ∧ ¬x = (a, d)) ∨
    (¬x = (a, b) ∧ ¬x = (b, c) ∧ x = (c, d) ∧ ¬x = (a, d)) ∨
    (¬x = (a, b) ∧ ¬x = (b, c) ∧ ¬x = (c, d) ∧ x = (a, d)) ∨
    (¬x = (a, b) ∧ ¬x = (b, c) ∧ ¬x = (c, d) ∧ ¬x = (a, d)) := by
  obtain ⟨p, q⟩ := x
  simp only [Prod.mk.injEq]
  omega

section Quad

variable {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {a b c d : ℕ} (hq : Quad N T a b c d)
include hT hq

theorem arrE_to_ac {y : ℕ × ℕ} (hj : Edge N T y) :
    ArrE (Edge N T) y (a, c) ↔ y = (a, b) ∨ y = (c, d) := by
  have hl := hj.lt hT
  have hin := hq.innerApex_ac; have hout := hq.outerApex_ac
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases y with ⟨p, q⟩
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

theorem arrE_from_ac {y : ℕ × ℕ} (hj : Edge N T y) :
    ArrE (Edge N T) (a, c) y ↔ y = (b, c) ∨ y = (a, d) := by
  have hl := hj.lt hT
  have hin := hq.innerApex_ac; have hout := hq.outerApex_ac
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases y with ⟨p, q⟩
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

theorem arrE_to_bd {y : ℕ × ℕ} (hj : Edge N T y) :
    ArrE (Edge N T) y (b, d) ↔ y = (b, c) ∨ y = (a, d) := by
  have hl := hj.lt hT
  have hin := hq.innerApex_bd; have hout := hq.outerApex_bd
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases y with ⟨p, q⟩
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

theorem arrE_from_bd {y : ℕ × ℕ} (hj : Edge N T y) :
    ArrE (Edge N T) (b, d) y ↔ y = (a, b) ∨ y = (c, d) := by
  have hl := hj.lt hT
  have hin := hq.innerApex_bd; have hout := hq.outerApex_bd
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  rcases y with ⟨p, q⟩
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

/-- **Arrows between other edges after the flip `ac ↦ bd`.** -/
theorem arrE_update_ac {k : Fin n} (hk : T k = (a, c)) {x y : ℕ × ℕ} (hx : Edge N T x)
    (hy : Edge N T y) (hxk : x ≠ (a, c)) (hyk : y ≠ (a, c)) :
    ArrE (Edge N (Function.update T k (b, d))) x y ↔
      (ArrE (Edge N T) x y ∧ ¬ (x = (b, c) ∧ y = (a, b)) ∧ ¬ (x = (a, d) ∧ y = (c, d))) ∨
      (x = (a, b) ∧ y = (a, d)) ∨ (x = (c, d) ∧ y = (b, c)) := by
  have hT' := isTri_update_quad hT hq (Or.inl ⟨hk, rfl⟩)
  have hq' := hq.update (Or.inl hk) (b, d)
  have hE' := edge_update_iff hT (k := k) (w := (b, d))
  rw [hk] at hE'
  have hinA := hq.innerApex_ac; have houtA := hq.outerApex_ac
  have hinB := hq'.innerApex_bd; have houtB := hq'.outerApex_bd
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have hxl := hx.lt hT; have hyl := hy.lt hT
  have hx' : Edge N (Function.update T k (b, d)) x := (hE' _).2 (Or.inl ⟨hx, hxk⟩)
  have hy' : Edge N (Function.update T k (b, d)) y := (hE' _).2 (Or.inl ⟨hy, hyk⟩)
  set E' := Edge N (Function.update T k (b, d))
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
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

/-- `phi` at the flipped diagonal before the flip. -/
lemma phi_ac {y : ℕ × ℕ} (hy : Edge N T y) :
    phi (Edge N T) (a, c) y = ind (y = (b, c) ∨ y = (a, d)) - ind (y = (a, b) ∨ y = (c, d)) := by
  unfold phi; rw [arrE_from_ac hT hq hy, arrE_to_ac hT hq hy]

/-- **Per-chord flip identity** for edges other than the flipped diagonal. -/
theorem phi_update_ac {k : Fin n} (hk : T k = (a, c)) {x y : ℕ × ℕ} (hx : Edge N T x)
    (hy : Edge N T y) (hxk : x ≠ (a, c)) (hyk : y ≠ (a, c)) :
    phi (Edge N (Function.update T k (b, d))) x y = phi (Edge N T) x y +
      pos (phi (Edge N T) x (a, c)) * pos (phi (Edge N T) (a, c) y) -
      pos (-phi (Edge N T) x (a, c)) * pos (-phi (Edge N T) (a, c) y) := by
  have hac : Edge N T (a, c) := Or.inr ⟨k, hk⟩
  have hbd : ¬ Edge N T (b, d) := not_edge_bd_of_ac hT hq hk
  have hxl := hx.lt hT; have hyl := hy.lt hT
  have ex : phi (Edge N T) x (a, c) = ind (x = (a, b) ∨ x = (c, d)) - ind (x = (b, c) ∨ x = (a, d)) := by
    unfold phi; rw [arrE_from_ac hT hq hx, arrE_to_ac hT hq hx]
  rw [ex, phi_ac hT hq hy]
  unfold phi
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  refine ind_identity' (arrE_update_ac hT ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ hk hx hy hxk hyk)
    (arrE_update_ac hT ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ hk hy hx hyk hxk) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (arrE_asymm hxl.1 hyl.1) (five_cases' h1 h2 h3 _) (five_cases' h1 h2 h3 _)
  · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inr ⟨rfl, hac⟩)
  · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inl ⟨rfl, by omega, hac⟩)
  · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
    rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact hbd h
    · omega
    · omega
  · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · omega
    · omega
    · exact hbd h
  · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inr ⟨rfl, hac⟩)
  · intro e1 e2; rw [e1, e2]; exact Or.inr (Or.inl ⟨rfl, by omega, hac⟩)
  · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
    rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact hbd h
    · omega
    · omega
  · intro e1 e2; rw [e1, e2]; unfold ArrE; simp only
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · omega
    · omega
    · exact hbd h

/-- **The flipped diagonal reverses its arrows.** -/
theorem phi_update_k {k : Fin n} (hk : T k = (a, c)) {y : ℕ × ℕ} (hy : Edge N T y)
    (hyk : y ≠ (a, c)) :
    phi (Edge N (Function.update T k (b, d))) (b, d) y = -phi (Edge N T) (a, c) y := by
  have hT' := isTri_update_quad hT hq (Or.inl ⟨hk, rfl⟩)
  have hq' := hq.update (Or.inl hk) (b, d)
  have hy' : Edge N (Function.update T k (b, d)) y :=
    (edge_update_iff hT (k := k) (w := (b, d)) y).2 (Or.inl ⟨hy, by rw [hk]; exact hyk⟩)
  rw [phi_ac hT hq hy]
  unfold phi
  rw [arrE_from_bd hT' hq' hy', arrE_to_bd hT' hq' hy']
  ring

end Quad

end QuiverMutation.TLP.Annulus
