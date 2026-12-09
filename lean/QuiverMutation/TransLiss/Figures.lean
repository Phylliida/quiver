import QuiverMutation.TransLiss.Lissajous

/-!
# FPST's figure scans of type `(6, 4)` and `(8, 4)`

FPST (arXiv:1711.10598) draw scannable divides with columns of crossings: `\sssonethree` is a column `σ_1 σ_3`,
`\ssstwo` a column `σ_2`, `\sssone`/`\sssthree` columns `σ_1`/`σ_3` (4 strands at heights `-15, -5, 5, 15`);
`\opening`/`\closing` boxes centred at height `-10`, `0`, `10` are caps at levels `1`, `2`, `3`; strands without
caps end at the boundary (`L = []` or `R = []`).

* `x^6 + y^4` (FPST Fig. `fig:divides-quasihom`, lower right; Example after Thm. `th:malleable+positive-isotopic`):
  `D_1 = liss 6 4 1`, `D_2 = liss 6 4 0` are Lissajous divides; `D_3` is not scannable; FPST's sequence of triangle
  moves (Fig. `fig:transforming-into-scannable`) ends in the bottom row with three scannable divides `fig64B1`,
  `fig64B2`, `fig64D` (`D` of the Example, `β(D) = Δ³`, `fig64D_braidWord_fpst`).
* `x^8 + y^4` (FPST Fig. `fig:link-equivalent=>mutation-equivalent`, Example after Cor. 13.12): the left divide
  `fig84L` (braid `Δ⁴`) and the right divide `liss 8 4 1` (`fig84R_eq`).

All of them have quivers mutation equivalent to the Lissajous quivers (`fig64_qequiv`, `fig84L_qequiv`), since
their braids equal `(P_1 P_0)^a` in `B_4⁺` (alternating half-twist identity). The equalities in `B_4⁺` are
certified by explicit chains of Artin moves (`artinMvs`, found by `docs/formalization-survey/transliss/scripts/
braid_chain.py`) and re-checked by `decide`.

`qhExt_qequiv`: extension of `qhSym_qequiv` by these figure scans.
-/

namespace QuiverMutation.FPSTConj

/-! ### A checker for chains of Artin moves -/

/-- One Artin move at position `p` of a word: replace `i, i+1, i` by `i+1, i, i+1` (or conversely) at positions
`p, p+1, p+2`, or else swap far letters at positions `p, p+1`; the identity if no move applies. -/
def artinMv : List ℕ → ℕ → List ℕ
  | x :: y :: z :: r, 0 =>
    if x = z ∧ (y = x + 1 ∨ x = y + 1) then y :: x :: y :: r
    else if x + 2 ≤ y ∨ y + 2 ≤ x then y :: x :: z :: r else x :: y :: z :: r
  | [x, y], 0 => if x + 2 ≤ y ∨ y + 2 ≤ x then [y, x] else [x, y]
  | x :: r, p + 1 => x :: artinMv r p
  | l, _ => l

theorem artinMv_braidEq : ∀ (l : List ℕ) (p : ℕ), BraidEq l (artinMv l p)
  | x :: y :: z :: r, 0 => by
    simp only [artinMv]
    split_ifs with h1 h2
    · obtain ⟨rfl, h | h⟩ := h1
      · subst h; simpa using BraidEq.of_rel (BRel.braid [] r x)
      · subst h; simpa using (BraidEq.of_rel (BRel.braid [] r y)).symm
    · simpa using BraidEq.of_rel (BRel.comm [] (z :: r) h2)
    · exact BraidEq.refl _
  | [x, y], 0 => by
    simp only [artinMv]
    split_ifs with h
    · simpa using BraidEq.of_rel (BRel.comm [] [] h)
    · exact BraidEq.refl _
  | [x], 0 => BraidEq.refl _
  | [], 0 => BraidEq.refl _
  | x :: r, p + 1 => by simp only [artinMv]; exact BraidEq.cons x (artinMv_braidEq r p)
  | [], _ + 1 => BraidEq.refl _

/-- Apply a list of Artin moves. -/
def artinMvs (l : List ℕ) : List ℕ → List ℕ
  | [] => l
  | p :: ps => artinMvs (artinMv l p) ps

theorem artinMvs_braidEq : ∀ (l : List ℕ) (ps : List ℕ), BraidEq l (artinMvs l ps)
  | _, [] => BraidEq.refl _
  | l, p :: ps => (artinMv_braidEq l p).trans (artinMvs_braidEq (artinMv l p) ps)

/-- Certify `BraidEq u v` by a chain of moves. -/
theorem braidEq_of_artinMvs {u v : List ℕ} (ps : List ℕ) (h : artinMvs u ps = v) : BraidEq u v :=
  h ▸ artinMvs_braidEq u ps

/-! ### The divides -/

/-- FPST Fig. `fig:transforming-into-scannable`, bottom row, left: columns `σ_1σ_3, σ_1, σ_2, σ_1σ_3, σ_2, σ_2`,
caps at levels `1, 3` on the right. -/
def fig64B1 : ScanDivide := ⟨[], [1, 3, 1, 2, 1, 3, 2, 2], [1, 3]⟩

/-- FPST Fig. `fig:transforming-into-scannable`, bottom row, middle: columns `σ_1σ_3, σ_2, σ_1, σ_2, σ_3, σ_2, σ_2`,
caps at levels `1, 3` on the right. -/
def fig64B2 : ScanDivide := ⟨[], [1, 3, 2, 1, 2, 3, 2, 2], [1, 3]⟩

/-- FPST Fig. `fig:transforming-into-scannable`, bottom row, right (the scannable divide `D` of FPST's Example for
`x^6 + y^4`): columns `σ_1σ_3, σ_2, σ_1σ_3, σ_2, σ_3, σ_2`, caps at levels `1, 3` on the right. -/
def fig64D : ScanDivide := ⟨[], [1, 3, 2, 1, 3, 2, 3, 2], [1, 3]⟩

/-- FPST Fig. `fig:link-equivalent=>mutation-equivalent`, left (a morsification of a real form of `x^8 + y^4`):
columns `σ_1σ_3, σ_2, σ_1σ_3, σ_2, σ_2, σ_1σ_3, σ_2, σ_1σ_3`, no caps. -/
def fig84L : ScanDivide := ⟨[], [1, 3, 2, 1, 3, 2, 2, 1, 3, 2, 1, 3], []⟩

/-- FPST Fig. `fig:link-equivalent=>mutation-equivalent`, right: caps at levels `1, 3` on both sides and columns
`σ_2, σ_1σ_3, σ_2, σ_1σ_3, σ_2, σ_1σ_3, σ_2`; this is the Lissajous divide `liss 8 4 1`. -/
def fig84R : ScanDivide := ⟨[1, 3], [2, 1, 3, 2, 1, 3, 2, 1, 3, 2], [1, 3]⟩

theorem fig84R_eq : fig84R = liss 8 4 1 := by
  unfold fig84R liss; simp only [ScanDivide.mk.injEq]; decide

/-- The divides `D_1`, `D_2` of FPST's Example for `x^6 + y^4` (Fig. `fig:divides-quasihom`, lower right:
caps at levels `1, 3` and columns `σ_2, σ_1σ_3, σ_2, σ_1σ_3, σ_2`; caps at level `2` and columns
`σ_1σ_3, σ_2, σ_1σ_3, σ_2, σ_1σ_3`) are the Lissajous divides `liss 6 4 1` and `liss 6 4 0`. -/
theorem fig64_D1_D2 : (⟨[1, 3], [2, 1, 3, 2, 1, 3, 2], [1, 3]⟩ : ScanDivide) = liss 6 4 1 ∧
    (⟨[2], [1, 3, 2, 1, 3, 2, 1, 3], [2]⟩ : ScanDivide) = liss 6 4 0 := by
  unfold liss; simp only [ScanDivide.mk.injEq]; decide

lemma fig64B1_valid : fig64B1.Valid 4 := by unfold ScanDivide.Valid; decide
lemma fig64B2_valid : fig64B2.Valid 4 := by unfold ScanDivide.Valid; decide
lemma fig64D_valid : fig64D.Valid 4 := by unfold ScanDivide.Valid; decide
lemma fig84L_valid : fig84L.Valid 4 := by unfold ScanDivide.Valid; decide

/-! ### Their braids -/

/-- `β(D)` agrees with the word given by FPST, `σ₁σ₃σ₂σ₁σ₃σ₂ · σ₃σ₂σ₁σ₃σ₂σ₃ · σ₂σ₁σ₃σ₂σ₁σ₃`, up to commutations. -/
theorem fig64D_braidWord_fpst :
    BraidEq fig64D.braidWord [1, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 1, 3] :=
  braidEq_of_artinMvs [13, 16] (by decide)

theorem fig64D_braidEq : BraidEq fig64D.braidWord (alt 4 1 (2 * 6)) :=
  braidEq_of_artinMvs [9, 7, 6, 13, 14, 12, 14, 15, 13, 15] (by decide)

theorem fig64B1_braidEq : BraidEq fig64B1.braidWord (alt 4 1 (2 * 6)) :=
  braidEq_of_artinMvs [2, 4, 13, 11, 9, 7, 6, 13, 14, 12, 14, 15, 13, 15] (by decide)

theorem fig64B2_braidEq : BraidEq fig64B2.braidWord (alt 4 1 (2 * 6)) :=
  braidEq_of_artinMvs [4, 11, 9, 7, 6, 13, 14, 12, 14, 15, 13, 15] (by decide)

theorem fig84L_braidEq : BraidEq fig84L.braidWord (alt 4 1 (2 * 8)) :=
  braidEq_of_artinMvs [7, 8, 6, 8, 9, 7, 6, 12, 15, 19, 20, 18, 20, 21, 19, 21] (by decide)

/-! ### Quivers -/

/-- A scannable divide on `b` strands whose braid equals `β(Lissajous(a, b; 1))` in `B_b⁺` has quiver mutation
equivalent to every divide in `QHDivideSym a b`. -/
theorem qequiv_of_braidEq_liss {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {D D' : ScanDivide} (hD : D.Valid b)
    (h : BraidEq D.braidWord (alt b 1 (2 * a))) (hD' : QHDivideSym a b D') : QEquiv D.quiver D'.quiver := by
  have h1 : QEquiv D.quiver (liss a b 1).quiver :=
    scannable_posIso hD (liss_valid a b 1)
      (PosIso.of_braidEq b (h.trans (liss_braidWord_braidEq a b 1 ha).symm))
  exact h1.trans (qhSym_qequiv ha hb (Or.inl (Or.inr (Or.inl rfl))) hD')

/-- **FPST's `(6, 4)` figure scans** (`x^6 + y^4`): the three scannable divides of the bottom row of FPST Fig.
`fig:transforming-into-scannable` (in particular the divide `D` of FPST's Example, triangle-move equivalent to the
non-scannable divide `D_3` of Fig. `fig:divides-quasihom`) have quivers mutation equivalent to the Lissajous
divides of `x^6 + y^4` (and to every divide in `QHDivideSym 6 4`). -/
theorem fig64_qequiv {D D' : ScanDivide} (hD : D = fig64B1 ∨ D = fig64B2 ∨ D = fig64D)
    (hD' : QHDivideSym 6 4 D') : QEquiv D.quiver D'.quiver := by
  rcases hD with rfl | rfl | rfl
  · exact qequiv_of_braidEq_liss (by norm_num) (by norm_num) fig64B1_valid fig64B1_braidEq hD'
  · exact qequiv_of_braidEq_liss (by norm_num) (by norm_num) fig64B2_valid fig64B2_braidEq hD'
  · exact qequiv_of_braidEq_liss (by norm_num) (by norm_num) fig64D_valid fig64D_braidEq hD'

/-- **FPST's `(8, 4)` figure** (`x^8 + y^4`, Fig. `fig:link-equivalent=>mutation-equivalent`): the quiver of the
left divide is mutation equivalent to that of the right divide (FPST's Example after Cor. 13.12) and to every
divide in `QHDivideSym 8 4`. -/
theorem fig84L_qequiv {D' : ScanDivide} (hD' : QHDivideSym 8 4 D') : QEquiv fig84L.quiver D'.quiver :=
  qequiv_of_braidEq_liss (by norm_num) (by norm_num) fig84L_valid fig84L_braidEq hD'

theorem fig84_qequiv : QEquiv fig84L.quiver fig84R.quiver :=
  fig84L_qequiv (by rw [fig84R_eq]; exact Or.inl (Or.inr (Or.inl rfl)))

/-! ### The extended class -/

/-- The figure scans of FPST for `x^6 + y^4` and `x^8 + y^4` (beyond the Lissajous divides). -/
def FigScan (a b : ℕ) (D : ScanDivide) : Prop :=
  (a = 6 ∧ b = 4 ∧ (D = fig64B1 ∨ D = fig64B2 ∨ D = fig64D)) ∨ (a = 8 ∧ b = 4 ∧ D = fig84L)

/-- `QHDivideSym` together with FPST's figure scans. -/
def QHDivideExt (a b : ℕ) (D : ScanDivide) : Prop := QHDivideSym a b D ∨ FigScan a b D

lemma qhExt_to_liss1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {D : ScanDivide} (hD : QHDivideExt a b D) :
    QEquiv D.quiver (liss a b 1).quiver := by
  have hl : QHDivideSym a b (liss a b 1) := Or.inl (Or.inr (Or.inl rfl))
  rcases hD with hD | ⟨rfl, rfl, hD⟩ | ⟨rfl, rfl, rfl⟩
  · exact qhSym_qequiv ha hb hD hl
  · exact fig64_qequiv hD hl
  · exact fig84L_qequiv hl

/-- **Theorem 3.1, extended** (PROOF.md §3, transposition, FPST's figures): for all `a, b ≥ 1`, all divides in
`QHDivideExt a b` have mutation equivalent quivers. -/
theorem qhExt_qequiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {D D' : ScanDivide} (hD : QHDivideExt a b D)
    (hD' : QHDivideExt a b D') : QEquiv D.quiver D'.quiver :=
  (qhExt_to_liss1 ha hb hD).trans (qhExt_to_liss1 ha hb hD').symm

end QuiverMutation.FPSTConj
