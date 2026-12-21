import QuiverMutation.TLPSurf.AnnNec7

/-!
# Necessity within a boundary: translation by re-cutting (TLPSURF5, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Nested intervals" ("Use translates …"). The
boundary is a circle; in the cut polygon a translation of its marked points is a re-cut along a
bridge inserted at the new base point (`Rel.recut`: the re-cut model has the same matrix and the
same reference degrees on the arrows).

* `AlignL`: labels inside `[a1, a2]` (`lo < a1`) may be assumed translated by `a1 ↦ lo`
  (`alignL_out`: bridge `(a1, N-1)`; `alignL_in`: bridge `(0, a1)`);
* `AlignR`: labels inside `[a1, a2]` (`a2 < lo + s`) may be assumed translated by `a2 ↦ lo + s`
  (`alignR_out`: bridge `(a2, N-1)`; `alignR_in`: bridge `(0, a2)`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

namespace ASt

/-- **A re-cut along a bridge.** -/
theorem Rel.recut (y : ASt p q m) {d : Fin (m + 1)} (hd : d ≠ y.c) (hbr : IsBr p (y.T d))
    {e f : Fin (m + 1)} {c₀ : ℤ} (h : (y.recutTo d hd hbr).Rel e f c₀) : y.Rel e f c₀ :=
  Rel.congr (y.recutTo_B hd hbr) (fun _ _ hij => y.recutTo_gP hd hbr (ne_of_gt hij)) h

/-- The chord of a label after a re-cut. -/
lemma recutTo_T (y : ASt p q m) {d : Fin (m + 1)} (hd : d ≠ y.c) (hbr : IsBr p (y.T d))
    {u v : ℕ} (hTd : y.T d = (u, v)) {i : Fin (m + 1)} (hi : i ≠ d) :
    (y.recutTo d hd hbr).T i = cmap p q u v (y.T i) := by
  have hb := hbr; rw [hTd] at hb
  exact recut_ne y.h hd hTd hb hi

/-- Left alignment: chords inside `[a1, a2]` are translated by `a1 ↦ lo`. -/
def AlignL (p q m lo s : ℕ) : Prop :=
  ∀ (y : ASt p q m) (e f : Fin (m + 1)) (a1 a2 e1 e2 f1 f2 : ℕ) (c₀ : ℤ),
    lo < a1 → a1 ≤ e1 → e1 + 2 ≤ e2 → e2 ≤ a2 → a1 ≤ f1 → f1 + 2 ≤ f2 → f2 ≤ a2 → a2 ≤ lo + s →
    y.T e = (e1, e2) → y.T f = (f1, f2) →
    (∀ y' : ASt p q m, y'.T e = (e1 + lo - a1, e2 + lo - a1) →
      y'.T f = (f1 + lo - a1, f2 + lo - a1) → y'.Rel e f c₀) → y.Rel e f c₀

/-- Right alignment: chords inside `[a1, a2]` are translated by `a2 ↦ lo + s`. -/
def AlignR (p q m lo s : ℕ) : Prop :=
  ∀ (y : ASt p q m) (e f : Fin (m + 1)) (a1 a2 e1 e2 f1 f2 : ℕ) (c₀ : ℤ),
    lo ≤ a1 → a1 ≤ e1 → e1 + 2 ≤ e2 → e2 ≤ a2 → a1 ≤ f1 → f1 + 2 ≤ f2 → f2 ≤ a2 → a2 < lo + s →
    y.T e = (e1, e2) → y.T f = (f1, f2) →
    (∀ y' : ASt p q m, y'.T e = (e1 + (lo + s) - a2, e2 + (lo + s) - a2) →
      y'.T f = (f1 + (lo + s) - a2, f2 + (lo + s) - a2) → y'.Rel e f c₀) → y.Rel e f c₀

/-- The common shape of the four alignments: insert the bridge `(u, v)`, re-cut along it. -/
theorem align_core (y : ASt p q m) {e f : Fin (m + 1)} {e1 e2 f1 f2 u v : ℕ} {c₀ : ℤ}
    (hTe : y.T e = (e1, e2)) (hTf : y.T f = (f1, f2)) (huv : u + 2 ≤ v) (hv : v ≤ p + q + 1)
    (hs1 : ¬ (u = 0 ∧ v = p + q + 1)) (hbr : u ≤ p ∧ p < v)
    (he : ¬ Cross (u, v) (e1, e2)) (hf : ¬ Cross (u, v) (f1, f2))
    (hne : (e1, e2) ≠ (u, v)) (hnf : (f1, f2) ≠ (u, v))
    (h : ∀ y' : ASt p q m, y'.T e = cmap p q u v (e1, e2) → y'.T f = cmap p q u v (f1, f2) →
      y'.Rel e f c₀) : y.Rel e f c₀ := by
  refine Rel.ins y [(u, v)] (by simp only [List.mem_singleton, forall_eq]; omega)
    (by simp only [List.mem_singleton, forall_eq]; exact not_cross_self _) hTe hTf
    (by simp only [List.mem_singleton, forall_eq]; exact he)
    (by simp only [List.mem_singleton, forall_eq]; exact hf) (fun y' _ hE hTe' hTf' => ?_)
  obtain ⟨d, hd, hdc⟩ := y'.label_at (hE (u, v) (by simp)) (by simp only; omega) hs1
  have hbr' : IsBr p (y'.T d) := by rw [hd]; exact hbr
  refine Rel.recut y' hdc hbr' (h _ ?_ ?_)
  · rw [y'.recutTo_T hdc hbr' hd (fun h' => hne (by rw [← hTe', h', hd])), hTe']
  · rw [y'.recutTo_T hdc hbr' hd (fun h' => hnf (by rw [← hTf', h', hd])), hTf']

theorem alignL_out : AlignL p q m 0 p := by
  intro y e f a1 a2 e1 e2 f1 f2 c₀ h0 he1 he2 he3 hf1 hf2 hf3 ha hTe hTf hcont
  have hp := y.h.hp; have hq := y.h.hq
  refine align_core y hTe hTf (u := a1) (v := p + q + 1) (by omega) le_rfl (by omega)
    ⟨by omega, by omega⟩ (by unfold Cross; simp only; omega) (by unfold Cross; simp only; omega)
    (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (fun y' h1 h2 => hcont y' ?_ ?_)
  · rw [h1]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · rw [h2]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem alignR_out : AlignR p q m 0 p := by
  intro y e f a1 a2 e1 e2 f1 f2 c₀ h0 he1 he2 he3 hf1 hf2 hf3 ha hTe hTf hcont
  have hp := y.h.hp; have hq := y.h.hq
  refine align_core y hTe hTf (u := a2) (v := p + q + 1) (by omega) le_rfl (by omega)
    ⟨by omega, by omega⟩ (by unfold Cross; simp only; omega) (by unfold Cross; simp only; omega)
    (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (fun y' h1 h2 => hcont y' ?_ ?_)
  · rw [h1]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · rw [h2]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem alignL_in : AlignL p q m (p + 1) q := by
  intro y e f a1 a2 e1 e2 f1 f2 c₀ h0 he1 he2 he3 hf1 hf2 hf3 ha hTe hTf hcont
  have hp := y.h.hp; have hq := y.h.hq
  refine align_core y hTe hTf (u := 0) (v := a1) (by omega) (by omega) (by omega)
    ⟨by omega, by omega⟩ (by unfold Cross; simp only; omega) (by unfold Cross; simp only; omega)
    (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (fun y' h1 h2 => hcont y' ?_ ?_)
  · rw [h1]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · rw [h2]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem alignR_in : AlignR p q m (p + 1) q := by
  intro y e f a1 a2 e1 e2 f1 f2 c₀ h0 he1 he2 he3 hf1 hf2 hf3 ha hTe hTf hcont
  have hp := y.h.hp; have hq := y.h.hq
  refine align_core y hTe hTf (u := 0) (v := a2) (by omega) (by omega) (by omega)
    ⟨by omega, by omega⟩ (by unfold Cross; simp only; omega) (by unfold Cross; simp only; omega)
    (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (fun y' h1 h2 => hcont y' ?_ ?_)
  · rw [h1]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · rw [h2]; unfold cmap InR psiR psiL; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

end ASt

end QuiverMutation.TLP.Annulus
