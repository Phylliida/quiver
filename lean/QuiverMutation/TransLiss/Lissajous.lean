import QuiverMutation.TransLiss.Strand
import QuiverMutation.FPSTConj2.Wiring

/-!
# Transposed Lissajous divides

FPST Def. 16.1: the Lissajous divide of `x^a + y^b` is the `(b-1) × (a-1)` checkerboard grid with crossings in the
black squares; scanned along the `x`-axis it is the scannable divide `liss a b c` on `b` strands. Scanned along the
`y`-axis it is the scannable divide `liss b a c'` on `a` strands (`transLiss a b c'`; checked against the polyline
construction of FPST Def. 16.1 by `docs/formalization-survey/transliss/scripts/check_transliss.py`).

* `liss_braidWord_braidEq`: `β(Lissajous(a,b;c)) = (P_c P_{c+1})^a` in `B_b⁺` (commutations; PROOF.md Lemma 3.2).
* `liss_braidWord_posIso`: `(b, β(liss a b c)) ~ (a, β(liss b a c'))` (FPST Def. 13.1), from the transposed-torus
  strand reduction `torus_posIso_perm` (the bipartite word `P_c P_{c+1}` is a Coxeter word).
* **`liss_transpose_qequiv`**: `Q(liss a b c) ~ Q(liss b a c')` for all `a, b ≥ 1` and colourings `c, c'`
  (FPST Cor. 13.12, `scannable_posIso`).
* **`qhSym_qequiv`**: extension of `qh_qequiv` (PROOF.md Thm 3.1) to the class `QHDivideSym a b` of divides of
  `x^a + y^b` consisting of the Lissajous divides in both scan directions and both colourings and the alternating
  wiring diagrams of `x^a + y^b` (`b ∣ a`) and of `x^b + y^a` (`a ∣ b`, i.e. after swapping the coordinates).
-/

namespace QuiverMutation.FPSTConj

/-! ### The braid word of a Lissajous divide -/

/-- Reversing a block of pairwise far letters is a sequence of commutations. -/
theorem braidEq_revBlock (B : List ℕ) (hB : B.Pairwise (fun x y => x + 2 ≤ y)) : BraidEq B.reverse B := by
  induction B with
  | nil => exact BraidEq.refl _
  | cons x B ih =>
    rw [List.pairwise_cons] at hB
    rw [List.reverse_cons]
    exact (BraidEq.append (ih hB.2) (BraidEq.refl [x])).trans
      (BraidEq.comm_letter x B (fun y hy => Or.inl (hB.1 y hy))).symm

theorem braidEq_revBlocks (J : List ℕ) (g : ℕ → List ℕ) (hg : ∀ j, (g j).Pairwise (fun x y => x + 2 ≤ y)) :
    BraidEq (J.flatMap (fun j => (g j).reverse)) (J.flatMap g) := by
  induction J with
  | nil => exact BraidEq.refl _
  | cons j J ih =>
    simp only [List.flatMap_cons]
    exact BraidEq.append (braidEq_revBlock _ (hg j)) ih

/-- The braid word of `Lissajous(a,b;c)` is `(P_c P_{c+1})^a` up to commutations (PROOF.md Lemma 3.2). -/
theorem liss_braidWord_braidEq (a b c : ℕ) (ha : 1 ≤ a) : BraidEq (liss a b c).braidWord (alt b c (2 * a)) := by
  have hw : (liss a b c).w = alt b (c + 1) (a - 1) := rfl
  have hrev : (liss a b c).w.reverse =
      (List.range (a - 1)).reverse.flatMap (fun j => (P (c + 1 + j) b).reverse) := by
    rw [hw]; unfold alt; rw [List.reverse_flatMap]; rfl
  have h1 := braidEq_revBlocks (List.range (a - 1)).reverse (fun j => P (c + 1 + j) b) (fun j => P_pairwise _ _)
  rw [← hrev, revRange_flatMap, show c + 1 + (a - 1) + 1 = c + a + 1 by omega] at h1
  have h2 := BraidEq.ctx h1 (P c b ++ alt b (c + 1) (a - 1) ++ P (c + a) b) []
  rw [List.append_nil, List.append_nil, ← alt_two_mul b c a ha] at h2
  exact h2

lemma alt_shift_two_mul (b c t n : ℕ) : alt b (c + 2 * t) n = alt b c n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [show c + 2 * (t + 1) = (c + 2 * t) + 2 by omega, alt_shift2, ih]

/-- `A(c, 2t) = (P_c P_{c+1})^t`. -/
lemma alt_two_mul_wpow (b c t : ℕ) : alt b c (2 * t) = wpow (P c b ++ P (c + 1) b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, alt_add, ih, wpow_succ, alt_shift_two_mul]
    simp [alt, List.range_succ]

/-- The bipartite word `P_c P_{c+1}` is a Coxeter word of `B_b` (a permutation of `σ_1, …, σ_{b-1}`). -/
lemma bip_perm (b c : ℕ) : (P c b ++ P (c + 1) b).Perm (dseg 1 (b - 1)) := by
  have hl : (List.range (b - 1)).map (· + 1) = aseg 1 (b - 1) := by
    unfold aseg; congr 1; funext x; omega
  unfold P
  rw [hl]
  have h2 : (aseg 1 (b - 1)).filter (fun l => decide (l % 2 = (c + 1) % 2)) =
      (aseg 1 (b - 1)).filter (fun l => !decide (l % 2 = c % 2)) := by
    apply List.filter_congr
    intro x _
    by_cases h : x % 2 = c % 2 <;> simp [h] <;> omega
  rw [h2]
  exact (List.filter_append_perm _ _).trans (aseg_perm 1 _)

/-! ### Transposed Lissajous divides -/

/-- The **transposed Lissajous divide** of `x^a + y^b` with colouring `c`: the Lissajous divide of FPST Def. 16.1
(the `(b-1) × (a-1)` grid) scanned along the `y`-axis, i.e. `Lissajous(b, a; c)` as a scannable divide on `a`
strands. -/
def transLiss (a b c : ℕ) : ScanDivide := liss b a c

lemma transLiss_valid (a b c : ℕ) : (transLiss a b c).Valid a := liss_valid b a c

/-- `(b, β(Lissajous(a,b;c))) ~ (a, β(Lissajous(b,a;c')))` (FPST Def. 13.1) for all `a, b ≥ 1`. -/
theorem liss_braidWord_posIso (a b c c' : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PosIso (b, (liss a b c).braidWord) (a, (liss b a c').braidWord) := by
  have h1 := PosIso.of_braidEq b (liss_braidWord_braidEq a b c ha)
  have h2 := PosIso.of_braidEq a (liss_braidWord_braidEq b a c' hb)
  rw [alt_two_mul_wpow] at h1 h2
  exact h1.trans ((torus_posIso_perm hb ha (bip_perm b c) (bip_perm a c')).trans h2.symm)

/-- **Transposed Lissajous divides** (FPST Cor. 13.12 + the transposed-torus strand reduction): for all `a, b ≥ 1`
and colourings `c, c'`, the quivers of `Lissajous(a,b;c)` (`b` strands) and `Lissajous(b,a;c')` (`a` strands) are
mutation equivalent. -/
theorem liss_transpose_qequiv (a b c c' : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    QEquiv (liss a b c).quiver (liss b a c').quiver :=
  scannable_posIso (liss_valid a b c) (liss_valid b a c') (liss_braidWord_posIso a b c c' ha hb)

/-- The transposed Lissajous divides of `x^a + y^b` have quivers mutation equivalent to the Lissajous divides. -/
theorem transLiss_qequiv (a b c c' : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    QEquiv (transLiss a b c).quiver (liss a b c').quiver :=
  (liss_transpose_qequiv a b c' c ha hb).symm

/-! ### Extension of PROOF.md Theorem 3.1 -/

/-- Divides of `x^a + y^b` in the explicit families: Lissajous divides scanned along `x` (`liss a b c`) or along `y`
(`transLiss a b c = liss b a c`), alternating wiring diagrams of `x^a + y^b` (`b ∣ a`), and alternating wiring
diagrams of `x^b + y^a` (`a ∣ b`; a divide of `x^a + y^b` after swapping the coordinates). -/
def QHDivideSym (a b : ℕ) (D : ScanDivide) : Prop := QHDivide a b D ∨ QHDivide b a D

lemma qhSym_to_liss0 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {D : ScanDivide} (hD : QHDivideSym a b D) :
    QEquiv D.quiver (liss a b 0).quiver := by
  rcases hD with hD | hD
  · exact qh_to_liss0 ha hD
  · exact (qh_to_liss0 hb hD).trans (liss_transpose_qequiv b a 0 0 hb ha)

/-- **Theorem 3.1, extended** (PROOF.md §3 + transposition): for all `a, b ≥ 1`, all divides in `QHDivideSym a b`
(Lissajous divides of `x^a + y^b` in both scan directions and both colourings, and the alternating wiring diagrams
of type `(a, b)` for `b ∣ a` and `(b, a)` for `a ∣ b`) have mutation equivalent quivers. -/
theorem qhSym_qequiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {D D' : ScanDivide} (hD : QHDivideSym a b D)
    (hD' : QHDivideSym a b D') : QEquiv D.quiver D'.quiver :=
  (qhSym_to_liss0 ha hb hD).trans (qhSym_to_liss0 ha hb hD').symm

end QuiverMutation.FPSTConj
