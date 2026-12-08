import QuiverMutation.FPSTConj2.Delta

/-!
# Wiring divides of `x^a + y^b`: mutation equivalent to the Lissajous divides when `b ∣ a`

FPST Def. 16.3 (`def:wiring-a-ac`): the alternating wiring diagram of type `(a, b)` is obtained from a
`(b-1) × a` grid (`b` horizontal lines, `a + 1` vertical segments) with a checkerboard colouring by replacing each
black square by a crossing and removing all remaining vertical segments. For `b ∣ a` it is a morsification divide
of `x^a + y^b` (FPST §16). As a scannable divide (`wiring a b c`): `b` strands, no caps, columns `j = 0, …, a-1`
with crossings at the levels `l ∈ [1, b-1]` of parity `c + 1 + j` (checked against the polyline construction
`docs/formalization-survey/fpst/scripts/generators.py` with `docs/formalization-survey/fpst-conj2/scripts/
check_wiring.py`).

`wiring_qequiv`: if `b ∣ a` then `Q(Wiring(a,b;c)) ~ Q(Lissajous(a,b;c+1))` (PROOF.md Theorem 3.1(ii)); the proof
is FPST's: `Q(D) ~ Q(fence of β(D))` (`quiver_qequiv_beta`), `β(Wiring) = A(c+1, a) · A(c+a, a)` up to commutations,
`K(b)` applied `a / b` times (`alt_braidEq`), braid moves on fences (`qequiv_of_braidEq`).
-/

namespace QuiverMutation.FPSTConj

/-- The alternating wiring diagram `Wiring(a, b; c)` (FPST Def. 16.3) as a scannable divide. -/
def wiring (a b c : ℕ) : ScanDivide := ⟨[], (List.range a).flatMap (fun j => P (c + 1 + j) b), []⟩

lemma wiring_valid (a b c : ℕ) : (wiring a b c).Valid b := by
  refine ⟨?_, List.Pairwise.nil, List.Pairwise.nil⟩
  intro l hl
  simp only [wiring, List.nil_append, List.append_nil, List.mem_flatMap] at hl
  obtain ⟨j, -, h⟩ := hl
  exact ⟨(mem_P h).1, (mem_P h).2.1⟩

lemma wiring_w (a b c : ℕ) : (wiring a b c).w = alt b (c + 1) a := rfl

/-- The braid word of `Wiring(a,b;c)` is, up to commutations, `A(c+1, a) · A(c+a, a)` (PROOF.md Lemma 3.2). -/
theorem wiring_beta_qequiv (a b c : ℕ) :
    QEquiv (FQ (wiring a b c).beta) (FQ (σL (alt b (c + 1) a ++ alt b (c + a) a))) := by
  have hrev : (wiring a b c).w.reverse =
      (List.range a).reverse.flatMap (fun j => (P (c + 1 + j) b).reverse) := by
    rw [wiring_w]; unfold alt; rw [List.reverse_flatMap]; rfl
  have hb : (wiring a b c).beta = σL (alt b (c + 1) a) ++
      σL ((List.range a).reverse.flatMap (fun j => (P (c + 1 + j) b).reverse)) ++ [] := by
    rw [List.append_nil, ← σL_append, ← hrev]
    unfold ScanDivide.beta σL
    rw [show (wiring a b c).L = [] from rfl, show (wiring a b c).R = [] from rfl, wiring_w]
    simp
  have h1 := qequiv_revBlocks (List.range a).reverse (fun j => P (c + 1 + j) b) (fun j => P_pairwise _ _)
    (σL (alt b (c + 1) a)) []
  rw [hb]
  refine h1.trans (qequiv_of_eq ?_)
  rw [List.append_nil, ← σL_append, revRange_flatMap, show c + 1 + a + 1 = (c + a) + 2 by omega, alt_shift2]

/-- `K(b)` applied `m` times: `A(q, m b) = A(q + 1, m b)` in `B_b⁺`. -/
theorem alt_mul_braidEq (b q m : ℕ) : BraidEq (alt b q (m * b)) (alt b (q + 1) (m * b)) := by
  induction m with
  | zero => simpa using BraidEq.refl _
  | succ m ih =>
    rw [Nat.succ_mul, alt_add, alt_add]
    refine BraidEq.append ih ?_
    rw [show q + 1 + m * b = (q + m * b) + 1 by omega]
    exact alt_braidEq b _ _

/-- **Theorem 3.1(ii)** (PROOF.md). If `b ∣ a` (`a ≥ 1`), the quiver of the wiring divide `Wiring(a,b;c)`
(FPST Def. 16.3) is mutation equivalent to the quiver of the Lissajous divide `Lissajous(a,b;c+1)`
(FPST Def. 16.1), both divides of `x^a + y^b`. -/
theorem wiring_qequiv (a b c : ℕ) (ha : 1 ≤ a) (hba : b ∣ a) :
    QEquiv (wiring a b c).quiver (liss a b (c + 1)).quiver := by
  have hK : BraidEq (alt b (c + 1) a ++ alt b (c + a) a) (alt b (c + 1) (2 * a)) := by
    obtain ⟨m, rfl⟩ := hba
    rw [show 2 * (b * m) = b * m + b * m by omega, alt_add, show c + 1 + b * m = (c + b * m) + 1 by omega]
    refine BraidEq.append (BraidEq.refl _) ?_
    rw [Nat.mul_comm b m]
    exact alt_mul_braidEq b _ m
  exact ((wiring a b c).quiver_qequiv_beta (wiring_valid _ _ _)).trans <|
    (wiring_beta_qequiv _ _ _).trans <| (qequiv_of_braidEq hK).trans <|
      (liss_beta_qequiv _ b (c + 1) ha).symm.trans ((liss _ b (c + 1)).quiver_qequiv_beta (liss_valid _ _ _)).symm

lemma liss_add_two (a b c : ℕ) : liss a b (c + 2) = liss a b c := by
  unfold liss
  rw [P_add_two, show c + 2 + a = (c + a) + 2 by omega, P_add_two]
  congr 2
  funext j
  rw [show c + 2 + 1 + j = (c + 1 + j) + 2 by omega, P_add_two]

/-- The divides of `x^a + y^b` considered in PROOF.md §3: the Lissajous divides (both colourings) and, when
`b ∣ a`, the alternating wiring diagrams (both colourings). -/
def QHDivide (a b : ℕ) (D : ScanDivide) : Prop :=
  D = liss a b 0 ∨ D = liss a b 1 ∨ (b ∣ a ∧ (D = wiring a b 0 ∨ D = wiring a b 1))

lemma qh_to_liss0 {a b : ℕ} (ha : 1 ≤ a) {D : ScanDivide} (hD : QHDivide a b D) :
    QEquiv D.quiver (liss a b 0).quiver := by
  rcases hD with rfl | rfl | ⟨hba, rfl | rfl⟩
  · exact QEquiv.refl _
  · exact (liss_qequiv a b ha).symm
  · exact (wiring_qequiv a b 0 ha hba).trans (liss_qequiv a b ha).symm
  · have := wiring_qequiv a b 1 ha hba
    rw [show (1 : ℕ) + 1 = 0 + 2 from rfl, liss_add_two] at this
    exact this

/-- **Theorem 3.1** (PROOF.md): all Lissajous divides of `x^a + y^b` and (for `b ∣ a`) all alternating wiring
diagrams of type `(a, b)` have mutation equivalent quivers. -/
theorem qh_qequiv {a b : ℕ} (ha : 1 ≤ a) {D D' : ScanDivide} (hD : QHDivide a b D) (hD' : QHDivide a b D') :
    QEquiv D.quiver D'.quiver :=
  (qh_to_liss0 ha hD).trans (qh_to_liss0 ha hD').symm

/-- The seven quasi-homogeneous cases left open in `docs/formalization-survey/fpst/DATA.md` §4
(`(5,5), (6,4), (6,6), (8,4), (9,3), (10,4), (12,3)`): for each, all Lissajous and wiring divides have mutation
equivalent quivers. -/
theorem qh_seven (a b : ℕ) (hab : (a, b) ∈ [(5, 5), (6, 4), (6, 6), (8, 4), (9, 3), (10, 4), (12, 3)])
    {D D' : ScanDivide} (hD : QHDivide a b D) (hD' : QHDivide a b D') : QEquiv D.quiver D'.quiver := by
  have ha : 1 ≤ a := by simp at hab; omega
  exact qh_qequiv ha hD hD'

end QuiverMutation.FPSTConj
