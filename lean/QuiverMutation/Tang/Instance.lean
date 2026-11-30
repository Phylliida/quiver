import QuiverMutation.Tang.QuiverReduction
import QuiverMutation.Tang.Frame
import QuiverMutation.Tang.Lam

/-!
# The instance of the reduction for a presentation (data part)

Milestone Q11 of `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.9.1 (data and the quiver-side
hypotheses; the final equivalence `isTrivial_iff_mutEquiv` needs Q9 and is added later).

For a finite presentation `rels : List (Word k)`:
* `KT rels = Fin (mT rels) × Bool`, `ET rels = Emat (vT rels)`, the rows `XT rels` (source) and
  `YT rels u` (target, through `LT rels u`);
* the frozen scales `pT rels f = Pb + idxFr rels f` with `Pb = Kstar (ET rels) + (2·mT + 4) + 1`;
* an explicit computable equivalence `eT rels : I7 (KT rels) V4 ≃ Fin (NT rels)` built from
  `finSumFinEquiv`, `finProdFinEquiv` and `finTwoEquiv.symm` (no `Fintype.equivFin`);
* `quiverOf rels d : Mat (NT rels)`, the reindexed `M7`.
All data are computable.
-/

namespace Tang

open QuiverMutation Matrix

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-! ### The data -/

/-- Column index type of the row-orbit instance (Tang's `i±`). -/
abbrev KT := Fin (mT rels) × Bool

/-- The skew matrix `E` of the instance. -/
def ET : Matrix (KT rels) (KT rels) ℤ := Emat (vT rels)

/-- Source rows `X a = f(e_a)`. -/
def XT : V4 → KT rels → ℤ := fun a => fRow (vT rels) (Pi.single a 1)

/-- Target rows `Y a = f(L e_a)` with `L = LT rels u`. -/
def YT (u : WordProblem.Word k) : V4 → KT rels → ℤ :=
  fun a => fRow (vT rels) (LT rels u *ᵥ Pi.single a 1)

/-- An injective numbering of the frozen indices, with values `< 2·mT + 4`. -/
def idxFr : Fr (KT rels) V4 → ℕ
  | Sum.inl s => 2 * s.1.val + s.2.toNat
  | Sum.inr c => 2 * mT rels + 2 * c.1.val + c.2.val

/-- The frozen scales `p_f = Pb + idx f`. -/
def pT : Fr (KT rels) V4 → ℕ := fun f => (Kstar (ET rels) + (2 * mT rels + 4) + 1) + idxFr rels f

/-! ### The explicit numbering of `I7` -/

/-- `KT ≃ Fin (mT·2)`. -/
def eKT : KT rels ≃ Fin (mT rels * 2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

/-- `V4 ≃ Fin (2·2)`. -/
def eV4T : V4 ≃ Fin (2 * 2) := finProdFinEquiv

/-- Frozen indices. -/
def eFrT : Fr (KT rels) V4 ≃ Fin (mT rels * 2 + 2 * 2) :=
  (Equiv.sumCongr (eKT rels) eV4T).trans finSumFinEquiv

/-- Main-component indices. -/
def eKpT : Kp (KT rels) ≃ Fin (mT rels * 2 * 2) :=
  (Equiv.prodCongr (eKT rels) finTwoEquiv.symm).trans finProdFinEquiv

/-- Gadget indices. -/
def eGadT : Gad (KT rels) V4 ≃
    Fin ((mT rels * 2 + 2 * 2) * (mT rels * 2 + 2 * 2) * 4) :=
  (Equiv.prodCongr ((Equiv.prodCongr (eFrT rels) (eFrT rels)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

/-- Triangle indices. -/
def eTriT : Tri (Fr (KT rels) V4) ≃ Fin ((mT rels * 2 + 2 * 2) * (2 * 3)) :=
  (Equiv.prodCongr (eFrT rels)
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)).trans finProdFinEquiv

/-- The size of the final quiver (the literal arithmetic expression of `eT`'s type). -/
def NT : ℕ :=
  ((mT rels * 2 * 2 + (mT rels * 2 + 2 * 2) * (mT rels * 2 + 2 * 2) * 4) + (mT rels * 2 + 2 * 2)) +
    (mT rels * 2 + 2 * 2) * (2 * 3)

/-- The numbering `I7 (KT rels) V4 ≃ Fin (NT rels)` (computable). -/
def eT : I7 (KT rels) V4 ≃ Fin (NT rels) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr ((Equiv.sumCongr (eKpT rels) (eGadT rels)).trans finSumFinEquiv)
      (eFrT rels)).trans finSumFinEquiv)
    (eTriT rels)).trans finSumFinEquiv

/-- The quiver of the instance with data rows `d`. -/
def quiverOf (d : V4 → KT rels → ℤ) : Mat (NT rels) :=
  Matrix.reindex (eT rels) (eT rels) (M7 (ET rels) (pT rels) d)

/-! ### Hypotheses of the quiver side -/

lemma idxFr_lt (f : Fr (KT rels) V4) : idxFr rels f < 2 * mT rels + 4 := by
  rcases f with ⟨i, b⟩ | ⟨a, c⟩
  · have := i.2; have := Bool.toNat_le b; simp only [idxFr]; omega
  · have := a.2; have := c.2; simp only [idxFr]; omega

lemma idxFr_injective : Function.Injective (idxFr rels) := by
  intro f g h
  rcases f with ⟨i, b⟩ | ⟨a, c⟩ <;> rcases g with ⟨i', b'⟩ | ⟨a', c'⟩ <;> simp only [idxFr] at h
  · have hb := Bool.toNat_le b; have hb' := Bool.toNat_le b'
    have hi : i.val = i'.val := by omega
    have hbb : b.toNat = b'.toNat := by omega
    have : b = b' := by cases b <;> cases b' <;> simp_all
    rw [Fin.ext hi, this]
  · have := i.2; have := Bool.toNat_le b; omega
  · have := i'.2; have := Bool.toNat_le b'; omega
  · have := a.2; have := c.2; have := a'.2; have := c'.2
    have ha : a.val = a'.val := by omega
    have hc : c.val = c'.val := by omega
    rw [Fin.ext ha, Fin.ext hc]

theorem phyp_pT : PHyp (ET rels) (pT rels) where
  inj f g h := by
    simp only [pT] at h
    exact idxFr_injective rels (by omega)
  big f := by simp only [pT]; omega
  notSq f g := by
    have h2 : 2 ≤ Kstar (ET rels) := le_max_left _ _
    have hf := idxFr_lt rels f
    simp only [pT]
    intro h
    have hP : Kstar (ET rels) + (2 * mT rels + 4) + 1 ≤
        Kstar (ET rels) + (2 * mT rels + 4) + 1 + idxFr rels g := Nat.le_add_right _ _
    nlinarith

theorem quiverOf_skew (d : V4 → KT rels → ℤ) : IsSkew (quiverOf rels d) := by
  intro i j
  have hE := ehyp_Emat (vT rels) (frameHyp_vT rels)
  simp only [quiverOf, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact M7_skew hE (pT rels) d _ _

/-! ### Smoke test (the data compute) -/

/- Checked in `lean/scratch-Q11/Smoke.lean` (each runs in well under a second):
#eval NT ([] : List (WordProblem.Word 1))                                                -- 1160
#eval (quiverOf ([] : List (WordProblem.Word 1)) (XT _)) ⟨0, by decide⟩ ⟨4, by decide⟩   -- 8198
#eval (quiverOf ([] : List (WordProblem.Word 1)) (XT _)) ⟨4, by decide⟩ ⟨0, by decide⟩   -- -8198
-/

end Tang

/-
Axiom check (`lean/scratch-Q11/Axioms.lean`, 2026-11-29): `phyp_pT`, `quiverOf_skew` depend on
[propext, Classical.choice, Quot.sound].
-/
