import QuiverMutation.FPSTDec.FenceGrid
import QuiverMutation.FPSTDec.Rank
import QuiverMutation.FPSTDec.Recovery
import QuiverMutation.FPSTConj2.Wiring

/-!
# The ungraded decision theorem for the Lissajous/wiring class of `x^a + y^b`

Notes: `docs/formalization-survey/agents/FPDEC.md`; astraprover's proof of Theorem S
(`docs/prover-prompts-2026-12-08/P1-PROOF.md`).

For divides `D`, `D'` of `x^a + y^b`, `x^{a'} + y^{b'}` in the class `FPSTConj.QHDivide` (Lissajous divides, and
alternating wiring diagrams when `b ∣ a`), **`qh_classify`**:
`QEquiv D.quiver D'.quiver ↔ ({a, b} = {a', b'} ∨ ((a - 1)(b - 1) = 0 ∧ (a' - 1)(b' - 1) = 0))`.

Proof: every such quiver is mutation equivalent to the square grid `B₀(a, b)` (`fence_grid`, via
`FPSTConj.qh_to_liss0`, `quiver_qequiv_beta`, `liss_beta_qequiv`); the number of vertices `μ`, the rank
(`rankQ_grid`, giving `gcd(a, b)`) and the tropical order `o(B₀)` (`hasOrd_grid`; mutation invariant by
`HasOrd.of_mutEquiv`, unique by `HasOrd.unique`) determine `{a, b}` (`recovery`). The converse direction is
`FPSTConj.qh_qequiv` together with the transpose symmetry `grid_swap`.

**`qhDec`** is a computable decider, **`qhDec_correct`** its correctness.
-/

namespace QuiverMutation.FPSTDec

open QuiverMutation FPSTConj

/-- Consequences of `QEquiv` between quivers on `Fin n` and `Fin n'`. -/
theorem qequiv_inv {n n' : ℕ} {B : Mat n} {B' : Mat n'} (hB : IsSkew B) (h : QEquiv B B') :
    n = n' ∧ FPST.rankQ B' = FPST.rankQ B ∧ ∀ k, HasOrd B k → HasOrd B' k := by
  obtain ⟨e, ks, π, he⟩ := h
  have hn : n = n' := by simpa using Fintype.card_congr e
  subst hn
  have hm : MutEquiv B B' := ⟨ks, π.trans e, by
    show Tang.gmutateSeq ks B = _
    rw [he]; ext i j; rfl⟩
  exact ⟨rfl, FPST.rankQ_eq_of_mutEquiv hB hm, fun k hk => HasOrd.of_mutEquiv hB hm hk⟩

/-- Quivers on empty vertex sets are equivalent. -/
theorem qequiv_of_empty {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} (h : Fintype.card ι = 0) (h' : Fintype.card κ = 0) :
    QEquiv B B' := by
  refine QEquiv.of_eq_submatrix (Fintype.equivOfCardEq (h.trans h'.symm)) ?_
  ext i j
  exact absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)

/-- The divides of the class are mutation equivalent to the fence quiver `F_{a,b}`. -/
theorem divide_fence {a b : ℕ} (ha : 1 ≤ a) {D : ScanDivide} (hD : QHDivide a b D) :
    QEquiv D.quiver (FQ (fw a b)) :=
  (qh_to_liss0 ha hD).trans (((liss a b 0).quiver_qequiv_beta (liss_valid a b 0)).trans
    (liss_beta_qequiv a b 0 ha))

theorem card_face (a b : ℕ) (hb : 1 ≤ b) :
    Fintype.card (Face (toW (fw a b)) (fw a b).length) = (a - 1) * (b - 1) := by
  rcases Nat.lt_or_ge b 2 with h | h
  · obtain rfl : b = 1 := by omega
    simp only [Nat.sub_self, mul_zero]
    rw [Fintype.card_eq_zero_iff]
    constructor
    intro f
    have h2 : (fw a 1).length = 0 := by rw [fw_length]; simp
    have := f.1.2
    omega
  · rw [Fintype.card_congr (fe a b h), Fintype.card_fin]

theorem card_V {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {D : ScanDivide} (hD : QHDivide a b D) :
    Fintype.card D.V = (a - 1) * (b - 1) := by
  obtain ⟨e, _⟩ := divide_fence ha hD
  rw [Fintype.card_congr e, card_face a b hb]

/-- **The divides of the class are mutation equivalent to the square grid `B₀(a, b)`.** -/
theorem divide_grid {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {D : ScanDivide} (hD : QHDivide a b D) :
    QEquiv D.quiver (gridBs (a - 1) (b - 1) 0) :=
  (divide_fence ha hD).trans (fence_grid a b hb)

/-- Transposition: `B₀(a, b)` and `B₀(b, a)` are mutation equivalent. -/
theorem grid_swap (p q : ℕ) : QEquiv (gridBs p q 0) (gridBs q p 0) := by
  have h1 : gridBs q p 0 = (gridBs p q 1).submatrix (tau p q) (tau p q) := by
    rw [gridBs_tr, show (1 : ℕ) = 0 + 1 from rfl, gridBs_succ]; rfl
  have h2 : QEquiv (gridBs p q 0) (gridBs p q 1) :=
    ⟨Equiv.refl _, by simpa using (⟨cls p q 0, 1, by rw [mut_stage]; rfl⟩ : MutEquiv (gridBs p q 0) (gridBs p q 1))⟩
  exact h2.trans (QEquiv.of_eq_submatrix (tau p q) h1).symm

/-- **Classification** (Theorem S of astraprover's proof, completed with the degenerate cases): for `a, b, a', b' ≥ 1`
and divides `D`, `D'` of `x^a + y^b`, `x^{a'} + y^{b'}` in the Lissajous/wiring class, the quivers are mutation
equivalent iff `{a, b} = {a', b'}` or both quivers are empty. -/
theorem qh_classify {a b a' b' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : 1 ≤ a') (hb' : 1 ≤ b')
    {D D' : ScanDivide} (hD : QHDivide a b D) (hD' : QHDivide a' b' D') :
    QEquiv D.quiver D'.quiver ↔
      (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∨ ((a - 1) * (b - 1) = 0 ∧ (a' - 1) * (b' - 1) = 0)) := by
  have hc := card_V ha hb hD
  have hc' := card_V ha' hb' hD'
  constructor
  · intro h
    have hμ : (a - 1) * (b - 1) = (a' - 1) * (b' - 1) := by
      obtain ⟨e, _⟩ := h
      rw [← hc, ← hc']; exact Fintype.card_congr e
    by_cases h0 : (a - 1) * (b - 1) = 0
    · right; exact ⟨h0, hμ ▸ h0⟩
    left
    have h0' : (a' - 1) * (b' - 1) ≠ 0 := hμ ▸ h0
    have ha2 : 2 ≤ a := by by_contra hc; apply h0; rw [show a - 1 = 0 by omega, zero_mul]
    have hb2 : 2 ≤ b := by by_contra hc; apply h0; rw [show b - 1 = 0 by omega, mul_zero]
    have ha2' : 2 ≤ a' := by by_contra hc; apply h0'; rw [show a' - 1 = 0 by omega, zero_mul]
    have hb2' : 2 ≤ b' := by by_contra hc; apply h0'; rw [show b' - 1 = 0 by omega, mul_zero]
    have hG : QEquiv (gridBs (a - 1) (b - 1) 0) (gridBs (a' - 1) (b' - 1) 0) :=
      (divide_grid ha hb2 hD).symm.trans (h.trans (divide_grid ha' hb2' hD'))
    obtain ⟨_, hr, ho⟩ := qequiv_inv (gridBs_skew _ _ 0) hG
    rw [rankQ_grid, rankQ_grid, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel ha',
      Nat.sub_add_cancel hb'] at hr
    have hg1 : Nat.gcd a b ≤ a := Nat.gcd_le_left b (by omega)
    have hg2 : Nat.gcd a' b' ≤ a' := Nat.gcd_le_left b' (by omega)
    have hm1 : a - 1 ≤ (a - 1) * (b - 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hm2 : a' - 1 ≤ (a' - 1) * (b' - 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hg : Nat.gcd a b = Nat.gcd a' b' := by omega
    refine recovery ha2 hb2 ha2' hb2' hμ hg fun h2 => ?_
    have h1 := hasOrd_grid (a - 1) (b - 1) (by omega) (by omega) h2
    have h2' := hasOrd_grid (a' - 1) (b' - 1) (by omega) (by omega) (hμ ▸ h2)
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h1
    rw [Nat.sub_add_cancel ha', Nat.sub_add_cancel hb'] at h2'
    exact HasOrd.unique (gridBs_skew _ _ 0) (ho _ h1) h2'
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h0, h0'⟩)
    · exact qh_qequiv ha hD hD'
    · by_cases h0 : (a - 1) * (b - 1) = 0
      · exact qequiv_of_empty (hc.trans h0) (hc'.trans (by rw [Nat.mul_comm]; exact h0))
      · have ha2 : 2 ≤ a := by by_contra hc; apply h0; rw [show a - 1 = 0 by omega, zero_mul]
        have hb2 : 2 ≤ b := by by_contra hc; apply h0; rw [show b - 1 = 0 by omega, mul_zero]
        exact (divide_grid ha hb2 hD).trans ((grid_swap (a - 1) (b - 1)).trans (divide_grid hb ha2 hD').symm)
    · exact qequiv_of_empty (hc.trans h0) (hc'.trans h0')

/-- **A computable decider** for mutation equivalence in the Lissajous/wiring class. -/
def qhDec (a b a' b' : ℕ) : Bool :=
  decide ((((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∨ ((a - 1) * (b - 1) = 0 ∧ (a' - 1) * (b' - 1) = 0)))

theorem qhDec_correct {a b a' b' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : 1 ≤ a') (hb' : 1 ≤ b')
    {D D' : ScanDivide} (hD : QHDivide a b D) (hD' : QHDivide a' b' D') :
    qhDec a b a' b' = true ↔ QEquiv D.quiver D'.quiver := by
  rw [qhDec, decide_eq_true_iff, qh_classify ha hb ha' hb' hD hD']

end QuiverMutation.FPSTDec
