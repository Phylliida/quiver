import QuiverMutation.TLPSurf.AnnNec6

/-!
# Necessity within a boundary: nested arcs, the local cases (TLPSURF5, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Necessary bounds within a boundary", "Nested
intervals". On a boundary `lo, …, lo + s`, for peripheral labels `A = (a1, a2) ⊋ B = (b1, b2)`
(`a1 ≤ b1 < b2 ≤ a2`):

* `H A ≤ H B`: `n1a` (`b2 = a2`, one face), `n1b` (`a2 - b2 ≥ 2`: right side `(b2, a2)` and the
  wrap test), `n1c` (`a2 + 2 ≤ lo + s`: the face `(a1, a2, a2+2)` and the wrap test), `n1d`
  (`a2 = b2 + 1`, `B` of length `≥ 3`: `(b1, b2-1) ≤ B` and `n1b`), `n1e` (`a2 = lo + s - 1`,
  `B` of length `2`: the flip of `A` to `(b2, lo+s)`, [P10]'s third case);
* `H B ≤ H A`: the mirror cases `n2a`–`n2e`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

lemma IsBd.nb {lo s : ℕ} (hb : IsBd p q lo s) {u v : ℕ} (h1 : lo ≤ u) (h2 : v ≤ lo + s) :
    ¬ IsBr p (u, v) := hb.nbr h1 h2

namespace ASt

section Nested

variable {lo s : ℕ} (hb : IsBd p q lo s) (hc : D2Core p q m lo s) (y : ASt p q m)
  {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
include hb hc hA hB

/-- `b2 = a2`: the face `(a1, b1, a2)`. -/
theorem n1a (h1 : lo ≤ a1) (h2 : a1 < b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 = a2) (h5 : a2 ≤ lo + s) :
    y.Rel A B 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  subst h4
  refine Rel.ins y [(a1, b1)] (by lst_tac) (by lst_tac) hA hB (by lst_tac) (by lst_tac)
    (fun y' _ hE hA' hB' => Rel.final fun H hd _ => ?_)
  have := y'.le_ae_be hd h2 (hE (a1, b1) (by simp)) hA' hB' (hb.nb (by omega) (by omega))
    (hb.nb (by omega) (by omega))
  omega

/-- `a2 - b2 ≥ 2`: the right side `R = (b2, a2)`, then the wrap test for `B`, `R`. -/
theorem n1b (h1 : lo ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 + 2 ≤ a2)
    (h5 : a2 ≤ lo + s) : y.Rel A B 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(a1, b2), (b2, a2)] (by lst_tac) (by lst_tac) hA hB (by lst_tac) (by lst_tac)
    (fun y' _ hE hA' hB' => ?_)
  obtain ⟨R, hR, -⟩ := y'.label_at (hE (b2, a2) (by simp)) (by simp only; omega)
    (by simp only; omega)
  exact Rel.faceL (g := R) (fun H hd => y'.le_ae_be hd (show a1 < b2 by omega)
    (hE (a1, b2) (by simp)) hA' hR (hb.nb (by omega) (by omega)) (hb.nb (by omega) (by omega)))
    (relD2 hb hc y' hB' hR (by omega) (by omega) (by omega) (by omega) (by omega))

/-- `a2 + 2 ≤ lo + s`: the face `(a1, a2, a2+2)`, then the wrap test for `B`, `(a2, a2+2)`. -/
theorem n1c (h1 : lo ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2)
    (h5 : a2 + 2 ≤ lo + s) : y.Rel A B 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(a1, a2 + 2), (a2, a2 + 2)] (by lst_tac) (by lst_tac) hA hB (by lst_tac)
    (by lst_tac) (fun y' _ hE hA' hB' => ?_)
  obtain ⟨R, hR, -⟩ := y'.label_at (hE (a2, a2 + 2) (by simp)) (by simp only; omega)
    (by simp only; omega)
  exact Rel.faceL (g := R) (fun H hd => y'.le_ab_be hd (show a1 < a2 by omega)
    (hE (a1, a2 + 2) (by simp)) hA' hR (hb.nb (by omega) (by omega))
    (hb.nb (by omega) (by omega)))
    (relD2 hb hc y' hB' hR (by omega) (by omega) (by omega) (by omega) (by omega))

/-- `a2 = b2 + 1`, `B` of length at least three: `(b1, b2 - 1) ≤ B`, then `n1b`. -/
theorem n1d (h1 : lo ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 3 ≤ b2) (h4 : b2 + 1 = a2)
    (h5 : a2 ≤ lo + s) : y.Rel A B 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(b1, b2 - 1), (b2 - 1, b2)] (by lst_tac) (by lst_tac) hA hB (by lst_tac)
    (by lst_tac) (fun y' _ hE hA' hB' => ?_)
  obtain ⟨C, hC, -⟩ := y'.label_at (hE (b1, b2 - 1) (by simp)) (by simp only; omega)
    (by simp only; omega)
  exact Rel.faceR (g := C) (n1b hb hc y' hA' hC (by omega) (by omega) (by omega) (by omega) h5)
    (fun H hd => y'.le_ab_ae hd (show b2 - 1 < b2 by omega) (hE (b2 - 1, b2) (by simp)) hC hB'
      (hb.nb (by omega) (by omega)) (hb.nb (by omega) (by omega)))

/-- `a2 = lo + s - 1`, `a2 = b2 + 1`, `B` of length two: [P10]'s flip of `A` in the
quadrilateral `(a1, b2, a2, lo + s)` to `(b2, lo + s)`, then the wrap test. -/
theorem n1e (h1 : lo ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 = b2) (h4 : b2 + 1 = a2)
    (h5 : a2 + 1 = lo + s) : y.Rel A B 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(a1, b2), (b2, a2), (a2, lo + s), (a1, lo + s)] (by lst_tac) (by lst_tac) hA
    hB (by lst_tac) (by lst_tac) (fun y1 _ hE hA1 hB1 => ?_)
  obtain ⟨F, hF, -⟩ := y1.label_at (hE (a1, lo + s) (by simp)) (by simp only; omega)
    (by simp only; omega)
  have hAc : A ≠ y1.c := fun e => by
    have := y1.h.cut; rw [← e, hA1] at this; simp only [Prod.mk.injEq] at this; omega
  have hFA : F ≠ A := fun e => by rw [e, hA1] at hF; simp only [Prod.mk.injEq] at hF; omega
  have hBA : B ≠ A := fun e => by rw [e, hA1] at hB1; simp only [Prod.mk.injEq] at hB1; omega
  refine Rel.faceL (g := F) (fun H hd => y1.le_ab_ae hd (show a2 < lo + s by omega)
    (hE (a2, lo + s) (by simp)) hA1 hF (hb.nb (by omega) (by omega))
    (hb.nb (by omega) (by omega))) ?_
  obtain ⟨-, hA2, hK2⟩ := y1.step_ac hAc (a := a1) (b := b2) (e := a2) (d := lo + s) (by omega)
    (by omega) (by omega) (hE _ (by simp)) (hE _ (by simp)) (hE _ (by simp)) (hE _ (by simp)) hA1
  refine Rel.flip (k := A) hFA hBA ?_
  have hE2 : AE p q (y1.step A).c (y1.step A).T (a1, b2) :=
    y1.step_AE hAc (hE _ (by simp)) (by rw [hA1]; simp only [ne_eq, Prod.mk.injEq]; omega)
  refine Rel.faceL (g := A) (fun H hd => (y1.step A).le_ae_be hd (show a1 < b2 by omega) hE2
    ((hK2 F hFA).trans hF) hA2 (hb.nb (by omega) (by omega))
    (hb.nb (by omega) (by omega))) ?_
  exact relD2 hb hc (y1.step A) ((hK2 B hBA).trans hB1) hA2 (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- `b1 = a1`: the face `(a1, b2, a2)`. -/
theorem n2a (h1 : lo ≤ a1) (h2 : a1 = b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 < a2) (h5 : a2 ≤ lo + s) :
    y.Rel B A 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  subst h2
  refine Rel.ins y [(b2, a2)] (by lst_tac) (by lst_tac) hB hA (by lst_tac) (by lst_tac)
    (fun y' _ hE hB' hA' => Rel.final fun H hd _ => ?_)
  have := y'.le_ab_ae hd h4 (hE (b2, a2) (by simp)) hB' hA' (hb.nb (by omega) (by omega))
    (hb.nb (by omega) (by omega))
  omega

/-- `b1 - a1 ≥ 2`: the left side `L = (a1, b1)`, then the wrap test for `L`, `B`. -/
theorem n2b (h1 : lo ≤ a1) (h2 : a1 + 2 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2)
    (h5 : a2 ≤ lo + s) : y.Rel B A 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(a1, b1), (b1, a2)] (by lst_tac) (by lst_tac) hB hA (by lst_tac) (by lst_tac)
    (fun y' _ hE hB' hA' => ?_)
  obtain ⟨L, hL, -⟩ := y'.label_at (hE (a1, b1) (by simp)) (by simp only; omega)
    (by simp only; omega)
  exact Rel.faceR (g := L)
    (relD2 hb hc y' hL hB' (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun H hd => y'.le_ab_ae hd (show b1 < a2 by omega) (hE (b1, a2) (by simp)) hL hA'
      (hb.nb (by omega) (by omega)) (hb.nb (by omega) (by omega)))

/-- `a1 ≥ lo + 2`: the face `(a1 - 2, a1, a2)`, then the wrap test for `(a1 - 2, a1)`, `B`. -/
theorem n2c (h1 : lo + 2 ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2)
    (h5 : a2 ≤ lo + s) : y.Rel B A 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(a1 - 2, a1), (a1 - 2, a2)] (by lst_tac) (by lst_tac) hB hA (by lst_tac)
    (by lst_tac) (fun y' _ hE hB' hA' => ?_)
  obtain ⟨L, hL, -⟩ := y'.label_at (hE (a1 - 2, a1) (by simp)) (by simp only; omega)
    (by simp only; omega)
  exact Rel.faceR (g := L)
    (relD2 hb hc y' hL hB' (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun H hd => y'.le_ab_be hd (show a1 - 2 < a1 by omega) (hE (a1 - 2, a2) (by simp)) hL hA'
      (hb.nb (by omega) (by omega)) (hb.nb (by omega) (by omega)))

/-- `b1 = a1 + 1`, `B` of length at least three: `B ≤ (b1 + 1, b2)`, then `n2b`. -/
theorem n2d (h1 : lo ≤ a1) (h2 : a1 + 1 = b1) (h3 : b1 + 3 ≤ b2) (h4 : b2 ≤ a2)
    (h5 : a2 ≤ lo + s) : y.Rel B A 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(b1 + 1, b2), (b1, b1 + 1)] (by lst_tac) (by lst_tac) hB hA (by lst_tac)
    (by lst_tac) (fun y' _ hE hB' hA' => ?_)
  obtain ⟨C, hC, -⟩ := y'.label_at (hE (b1 + 1, b2) (by simp)) (by simp only; omega)
    (by simp only; omega)
  exact Rel.faceL (g := C) (fun H hd => y'.le_ae_be hd (show b1 < b1 + 1 by omega)
    (hE (b1, b1 + 1) (by simp)) hB' hC (hb.nb (by omega) (by omega))
    (hb.nb (by omega) (by omega)))
    (n2b hb hc y' hA' hC h1 (by omega) (by omega) h4 h5)

/-- `a1 = lo + 1`, `b1 = a1 + 1`, `B` of length two: the flip of `A` in the quadrilateral
`(lo, a1, b1, a2)` to `(lo, b1)`, then the wrap test (mirror of `n1e`). -/
theorem n2e (h1 : lo + 1 = a1) (h2 : a1 + 1 = b1) (h3 : b1 + 2 = b2) (h4 : b2 ≤ a2)
    (h5 : a2 ≤ lo + s) : y.Rel B A 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(lo, a1), (a1, b1), (b1, a2), (lo, a2)] (by lst_tac) (by lst_tac) hB hA
    (by lst_tac) (by lst_tac) (fun y1 _ hE hB1 hA1 => ?_)
  obtain ⟨F, hF, -⟩ := y1.label_at (hE (lo, a2) (by simp)) (by simp only; omega)
    (by simp only; omega)
  have hAc : A ≠ y1.c := fun e => by
    have := y1.h.cut; rw [← e, hA1] at this; simp only [Prod.mk.injEq] at this; omega
  have hFA : F ≠ A := fun e => by rw [e, hA1] at hF; simp only [Prod.mk.injEq] at hF; omega
  have hBA : B ≠ A := fun e => by rw [e, hA1] at hB1; simp only [Prod.mk.injEq] at hB1; omega
  refine Rel.faceR (g := F) ?_ (fun H hd => y1.le_ae_be hd (show lo < a1 by omega)
    (hE (lo, a1) (by simp)) hF hA1 (hb.nb (by omega) (by omega)) (hb.nb (by omega) (by omega)))
  obtain ⟨-, hA2, hK2⟩ := y1.step_bd hAc (a := lo) (b := a1) (e := b1) (d := a2) (by omega)
    (by omega) (by omega) (hE _ (by simp)) (hE _ (by simp)) (hE _ (by simp)) (hE _ (by simp)) hA1
  refine Rel.flip (k := A) hBA hFA ?_
  have hE2 : AE p q (y1.step A).c (y1.step A).T (b1, a2) :=
    y1.step_AE hAc (hE _ (by simp)) (by rw [hA1]; simp only [ne_eq, Prod.mk.injEq]; omega)
  refine Rel.faceR (g := A) ?_ (fun H hd => (y1.step A).le_ab_ae hd (show b1 < a2 by omega) hE2
    hA2 ((hK2 F hFA).trans hF) (hb.nb (by omega) (by omega))
    (hb.nb (by omega) (by omega)))
  exact relD2 hb hc (y1.step A) hA2 ((hK2 B hBA).trans hB1) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end Nested

end ASt

end QuiverMutation.TLP.Annulus
