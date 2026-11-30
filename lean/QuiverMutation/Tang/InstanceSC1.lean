import QuiverMutation.Tang.SCInv
import QuiverMutation.Tang.SCCore
import QuiverMutation.Tang.SCGuard

/-!
# The self-cancelling instance, stage 1 (milestone SC5)

`docs/size-reduction/SELF-CANCEL.md`, "Stage 1 (N = 4m + 7)" and the Lean plan. No gadgets, no mirror, no
per-pair markers, no anchor triangles:

* main component `Kp (Fin m × Bool)` with the per-pair-offset pairing matrix `EmatP v` (`Tang/FrameP.lean`),
  invertible because `m` is even (`EmatP_mulVec_inj`, `Tang/SCInv.lean`);
* two global markers `markSC j ((i,b),e) = 2 (i + 1) · sgn e · (j = 0 ? 1 : sgn b)`, four data rows `2 d`;
* the frozen–frozen block `FSC`: `2 · sign(idx c' − idx c)` between data rows (12 nonzero entries), the same at
  both ends (preserved exactly by full four-vertex moves, `fullMove_ff`);
* one guard with weights `4 p_f Q` (`Tang/SCGuard.lean`), frozen scales `pSC ∈ {5, …, 10}` and `QSC = 11`
  (`K* = 4` by `EmatP_four`).

Results: `quiverOfSC1m v d : Mat (NSC1of m)` (computable), `quiverOfSC1m_skew`, `refl_iff_mutEquivSC1m`; for a
presentation and any letter representation `ρ`: **`isTrivial_iff_mutEquivSC1`**, `isTrivial_iff_mutEquivSC1N`
(`ρ = repNP`), **`NSC1_eq : NSC1 rels = 4 · mTP rels + 7`**, `NSC1_eq' : NSC1 rels = 4 (2K + 2)(r + 1) + 7`;
sizes `⟨a | ⟩` `23`, `ℤ²` `55`, `S₃` `103`.
-/

namespace Tang

open QuiverMutation Matrix

section Data

variable {m : ℕ}

/-- The two global markers: `(c, −c, c, −c)` and `(c, −c, −c, c)` on block `i`, `c = 2 (i + 1)`. -/
def markSC (m : ℕ) (j : Fin 2) (a : Kp (Fin m × Bool)) : ℤ :=
  2 * ((a.1.1 : ℕ) + 1 : ℤ) * sgn a.2 * (if j = 0 then 1 else sgn a.1.2)

lemma markSC_mateAnti : MateAnti (markSC m) := by
  intro j s
  simp only [markSC, sgn_true, sgn_false]
  ring

lemma markSC_abs (j : Fin 2) (i : Fin m) (e : Bool) :
    markSC m j ((i, true), e) = markSC m j ((i, false), e) ∨
      markSC m j ((i, true), e) = -markSC m j ((i, false), e) := by
  simp only [markSC, sgn_true, sgn_false]
  split_ifs
  · left; ring
  · right; ring

lemma markSC_sep (a b : Kp (Fin m × Bool)) (h : ∀ j, markSC m j a = markSC m j b) : a = b := by
  obtain ⟨⟨i, x⟩, e⟩ := a
  obtain ⟨⟨i', x'⟩, e'⟩ := b
  have h0 := h 0
  have h1 := h 1
  simp only [markSC, if_true, mul_one, show (1 : Fin 2) ≠ 0 by decide, if_false] at h0 h1
  have hi : (i : ℕ) = i' ∧ e = e' ∧ x = x' := by
    cases e <;> cases e' <;> cases x <;> cases x' <;> simp only [sgn_true, sgn_false] at h0 h1 <;>
      first | exact ⟨by omega, rfl, rfl⟩ | (exfalso; omega)
  obtain ⟨hi, rfl, rfl⟩ := hi
  rw [Fin.ext hi]

/-- The constant frozen–frozen block: `2 · sign(idx c' − idx c)` between data rows, `0` elsewhere. -/
def FSC : Matrix (Fin 2 ⊕ V4) (Fin 2 ⊕ V4) ℤ := fun f g => match f, g with
  | Sum.inr c, Sum.inr c' => 2 * Int.sign (dIdx c' - dIdx c)
  | _, _ => 0

@[simp] lemma FSC_inr_inr (c c' : V4) : FSC (Sum.inr c) (Sum.inr c') = 2 * Int.sign (dIdx c' - dIdx c) :=
  rfl

lemma FSC_skew (f g : Fin 2 ⊕ V4) : FSC g f = -FSC f g := by
  rcases f with s | c <;> rcases g with s' | c'
  · rfl
  · rfl
  · rfl
  · show 2 * Int.sign (dIdx c - dIdx c') = -(2 * Int.sign (dIdx c' - dIdx c))
    rw [show dIdx c - dIdx c' = -(dIdx c' - dIdx c) by ring, Int.sign_neg]; ring

lemma FSC_even (f g : Fin 2 ⊕ V4) : Even (FSC f g) := by
  rcases f with s | c <;> rcases g with s' | c'
  · exact Even.zero
  · exact Even.zero
  · exact Even.zero
  · exact ⟨Int.sign (dIdx c' - dIdx c), by show 2 * _ = _; ring⟩

lemma FSC_partner (c : V4) : ∃ g h : V4,
    |FSC (Sum.inr c) (Sum.inr g)| = 2 ∧ |FSC (Sum.inr c) (Sum.inr h)| = 2 ∧
      2 * h.1.val + h.2.val = 2 * g.1.val + g.2.val + 1 := by
  obtain ⟨c1, c2⟩ := c
  fin_cases c1
  · refine ⟨(1, 0), (1, 1), ?_, ?_, rfl⟩ <;> fin_cases c2 <;> rw [FSC_inr_inr] <;> decide
  · refine ⟨(0, 0), (0, 1), ?_, ?_, rfl⟩ <;> fin_cases c2 <;> rw [FSC_inr_inr] <;> decide

/-- The frozen scales `5, 6` (markers) and `7, …, 10` (data rows). -/
def pSC : Fin 2 ⊕ V4 → ℕ
  | Sum.inl j => 5 + j.val
  | Sum.inr c => 7 + 2 * c.1.val + c.2.val

/-- The guard scale. -/
def QSC : ℕ := 11

lemma pSC_injective : Function.Injective pSC := by
  intro f g h
  rcases f with j | ⟨c1, c2⟩ <;> rcases g with j' | ⟨c1', c2'⟩ <;> simp only [pSC] at h
  · rw [Fin.ext (by omega : j.val = j'.val)]
  · have := j.2; omega
  · have := j'.2; omega
  · have := c1.2; have := c2.2; have := c1'.2; have := c2'.2
    rw [Fin.ext (by omega : c1.val = c1'.val), Fin.ext (by omega : c2.val = c2'.val)]

lemma pSC_big (f : Fin 2 ⊕ V4) : 4 < pSC f := by
  rcases f with j | c <;> simp only [pSC] <;> omega

lemma pSC_lt (f : Fin 2 ⊕ V4) : pSC f < QSC := by
  rcases f with j | ⟨c1, c2⟩
  · have := j.2; simp only [pSC, QSC]; omega
  · have := c1.2; have := c2.2; simp only [pSC, QSC]; omega

lemma QSC_odd : Odd QSC := ⟨5, rfl⟩

end Data

/-! ### Row facts for the old matrix -/

section Rows

variable {m : ℕ} {v : Fin m → V4 → ℤ}

lemma EmatP_blk (i : Fin m) (b b' : Bool) : EmatP v (i, b) (i, b') = 0 := by
  simp [EmatP]

theorem rowHypM_MSC (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) :
    RowHypM (MSC (EmatP v) (markSC m) d FSC) 4 pSC where
  skew := MSC_skew (ehyp_EmatP v hv).skew _ d FSC_skew
  even x y := by
    have hE := (ehyp_EmatP v hv).even
    rcases x with a | f <;> rcases y with b | g
    · exact (hE a.1 b.1).mul_left _
    · rcases g with j | c
      · simp only [MSC_mf, frSC_inl, even_neg, markSC]
        exact ⟨((a.1.1 : ℕ) + 1 : ℤ) * sgn a.2 * (if j = 0 then 1 else sgn a.1.2), by ring⟩
      · simp only [MSC_mf, frSC_inr, even_neg]; exact ⟨d c a.1, by ring⟩
    · rcases f with j | c
      · simp only [MSC_fm, frSC_inl, markSC]
        exact ⟨((b.1.1 : ℕ) + 1 : ℤ) * sgn b.2 * (if j = 0 then 1 else sgn b.1.2), by ring⟩
      · simp only [MSC_fm, frSC_inr]; exact ⟨d c b.1, by ring⟩
    · exact FSC_even f g
  act x := by
    obtain ⟨t, ht⟩ := EmatP_four hv x.1
    refine ⟨(t, false), ?_, ?_⟩
    · simp only [MSC_mm]
      rw [← abs_ne_zero, abs_B0, ht]; norm_num
    · simp only [MSC_mm]; rw [abs_B0, ht]; norm_num
  fr f := by
    rcases f with j | c
    · left
      have hm1 : 1 < m := hv.two
      refine ⟨(((⟨1, hm1⟩ : Fin m), false), false), ?_⟩
      simp only [MSC_fm, frSC_inl, markSC, sgn_false]
      split_ifs <;> norm_num
    · right
      obtain ⟨g, h, hg, hh, hgh⟩ := FSC_partner c
      refine ⟨Sum.inr g, Sum.inr h, hg, hh, ?_⟩
      simp only [pSC]
      omega

/-- Every old row sums to `0` over the main columns, for antisymmetric data rows. -/
theorem sum_MSC {d : V4 → Fin m × Bool → ℤ}
    (hd : ∀ c i, d c (i, true) = -d c (i, false)) (x : ISC (Fin m × Bool) (Fin 2) V4) :
    ∑ a, MSC (EmatP v) (markSC m) d FSC x (Sum.inl a) = 0 := by
  rcases x with a | f
  · exact sum_B0_row _ a
  · rw [Fintype.sum_prod_type]
    rcases f with j | c
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [Fintype.sum_bool]
      simp only [MSC_fm, frSC_inl]
      rw [markSC_mateAnti j s]; ring
    · simp only [MSC_fm, frSC_inr, Fintype.sum_bool]
      rw [sum_finBool]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hd c i]; ring

theorem inc_MSC (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) (a : Kp (Fin m × Bool)) :
    2 ≤ ∑ b, pos (MSC (EmatP v) (markSC m) d FSC (Sum.inl a) (Sum.inl b)) := by
  simp only [MSC_mm]
  rw [sum_pos_B0_row]
  have := (ehyp_EmatP v hv).budget a.1
  omega

end Rows

/-! ### The instance for arbitrary normals -/

section Generic

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The final index type: main component, two markers and four data rows, the guard. -/
abbrev ISC1 (m : ℕ) := ISC (Fin m × Bool) (Fin 2) V4 ⊕ Unit

instance instDecidableEqISC1 (m : ℕ) : DecidableEq (ISC1 m) := instDecidableEqSum

/-- The size: main component, markers, data rows, guard (the literal arithmetic expression of `eSCg`'s
type). -/
def NSC1of (m : ℕ) : ℕ := (m * 2 * 2 + (2 + 2 * 2)) + 1

/-- **The size**: `4 m + 7`. -/
theorem NSC1of_eq (m : ℕ) : NSC1of m = 4 * m + 7 := by unfold NSC1of; ring

/-- The numbering `ISC1 m ≃ Fin (NSC1of m)` (computable). -/
def eSCg (m : ℕ) : ISC1 m ≃ Fin (NSC1of m) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (eKpTm m) ((Equiv.sumCongr (Equiv.refl (Fin 2)) eV4T).trans finSumFinEquiv)).trans
      finSumFinEquiv)
    finOneEquiv.symm).trans finSumFinEquiv

/-- The self-cancelling quiver for the normals `v` with data rows `d` (computable). -/
def quiverOfSC1m (d : V4 → Fin m × Bool → ℤ) : Mat (NSC1of m) :=
  Matrix.reindex (eSCg m) (eSCg m) (MGd (MSC (EmatP v) (markSC m) d FSC) pSC QSC)

theorem quiverOfSC1m_skew (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) :
    IsSkew (quiverOfSC1m v d) := by
  intro i j
  have h := (rowHypM_MSC hv d).skew
  simp only [quiverOfSC1m, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact attachG_skew (scale_skew h pSC) _ _ _

lemma fRow_anti (z : V4 → ℤ) (i : Fin m) : fRow v z (i, true) = -fRow v z (i, false) := by
  simp [fRow, sgn]

/-- **Membership in the reflection monoid as mutation equivalence of the self-cancelling quivers**
(`m` even). -/
theorem refl_iff_mutEquivSC1m (hv : FrameHyp m v) (hm : Even m) (L L' : Matrix V4 V4 ℤ)
    (h1 : L * L' = 1) (h2 : L' * L = 1) :
    (∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L) ↔
      MutEquiv (quiverOfSC1m v fun a => fRow v (Pi.single a 1))
        (quiverOfSC1m v fun a => fRow v (L *ᵥ Pi.single a 1)) := by
  set X : V4 → Fin m × Bool → ℤ := fun a => fRow v (Pi.single a 1) with hX
  set Y : V4 → Fin m × Bool → ℤ := fun a => fRow v (L *ᵥ Pi.single a 1) with hY
  have hE := ehyp_EmatP v hv
  have hD : Dof (EmatP v) = DmatP v := (DmatP_eq_Dof v hv).symm
  have hnz : ∀ f, ∃ a, MSC (EmatP v) (markSC m) X FSC (Sum.inr f) (Sum.inl a) ≠ 0 := by
    intro f
    rcases f with j | c
    · refine ⟨(((⟨0, by have := hv.two; omega⟩ : Fin m), false), false), ?_⟩
      simp only [MSC_fm, frSC_inl, markSC, sgn_false]
      split_ifs <;> norm_num
    · have hne : X c ≠ 0 := by
        intro h0
        have : (Pi.single c 1 : V4 → ℤ) = 0 := by
          apply Frame.fRow_injective hv
          rw [fRow_zero]; exact h0
        have := congrFun this c
        simp at this
      obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
      refine ⟨(t, false), ?_⟩
      simp only [MSC_fm, frSC_inr]
      exact mul_ne_zero (by norm_num) ht
  rw [quiverOfSC1m, quiverOfSC1m, mutEquiv_reindex_iff,
    gMutEquiv_guard_iff (rowHypM_MSC hv X) (rowHypM_MSC hv Y)
      (sum_MSC (fun c i => fRow_anti v _ i)) (inc_MSC hv X) hnz pSC_injective pSC_big pSC_lt
      QSC_odd]
  constructor
  · rintro ⟨l, hl⟩
    refine mutEquivFixG_MSC_of_pairs hE.skew EmatP_blk markSC_mateAnti markSC_abs FSC_skew
      (fun l' c i => ?_) l.reverse (fun c => ?_)
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatP v hv)]
      exact fRow_anti v _ i
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatP v hv), List.reverse_reverse, hl]
  · intro h
    have hro := rowOrbit_of_mutEquivFixG_MSC hE (EmatP_mulVec_inj hv hm) markSC_mateAnti
      markSC_sep FSC_skew h
    exact (frame_iffP' hv L L' h1 h2).1 hro

end Generic

/-! ### The instance of a presentation (with the paddings as `t₀, s₀`) -/

section T1

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- The size of the self-cancelling instance. -/
def NSC1 : ℕ := NSC1of (mTP rels)

/-- The self-cancelling quiver of the presentation with data rows `d` (computable). -/
def quiverOfSC1 (d : V4 → KTP rels → ℤ) : Mat (NSC1 rels) := quiverOfSC1m (ρ.vTP rels) d

theorem quiverOfSC1_skew (d : V4 → KTP rels → ℤ) : IsSkew (quiverOfSC1 ρ rels d) :=
  quiverOfSC1m_skew _ (ρ.frameHyp_vTP rels) d

theorem mTP_even : Even (mTP rels) := by
  rw [mTP_eq]
  exact ⟨(k + 2) * (rels.length + 1), by ring⟩

/-- **Tang's reduction with the self-cancelling architecture, stage 1** (no gadgets, no mirror, two global
markers, one guard), for the presentation `rels` on `k + 1` generators and any letter representation `ρ`. -/
theorem isTrivial_iff_mutEquivSC1 (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfSC1 ρ rels (XTP ρ rels)) (quiverOfSC1 ρ rels (YTP ρ rels u)) := by
  rw [ρ.isTrivial_iff_reflP rels u]
  exact refl_iff_mutEquivSC1m (ρ.vTP rels) (ρ.frameHyp_vTP rels) (mTP_even rels) _ _
    (ρ.LTP_mul_inv rels u) (ρ.LTP_inv_mul rels u)

/-- **The size**: `4 · mTP + 7`. -/
theorem NSC1_eq : NSC1 rels = 4 * mTP rels + 7 := NSC1of_eq _

/-- **The size** for `K = k + 1` generators and `r` relators: `4 (2K + 2)(r + 1) + 7`. -/
theorem NSC1_eq' : NSC1 rels = 4 * ((2 * (k + 1) + 2) * (rels.length + 1)) + 7 := by
  rw [NSC1_eq, mTP_eq]

end T1

/-- The self-cancelling reduction with the T1-adapted parabolic letters `repNP`. -/
theorem isTrivial_iff_mutEquivSC1N {k : ℕ} (rels : List (WordProblem.Word (k + 1)))
    (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfSC1 (repNP k) rels (XTP (repNP k) rels))
        (quiverOfSC1 (repNP k) rels (YTP (repNP k) rels u)) :=
  isTrivial_iff_mutEquivSC1 (repNP k) rels u

/-! ### Sizes -/

/-- `⟨a | ⟩` (`K = 1`, `r = 0`): `23` vertices (mirrored `50`, trimmed gadget-based `186`). -/
example : NSC1 ([] : List (WordProblem.Word 1)) = 23 := rfl

/-- `ℤ²` (`K = 2`, `r = 1`): `55` vertices (mirrored `130`, trimmed gadget-based `490`). -/
example : NSC1 z2Rels = 55 := rfl

/-- `S₃` (`K = 2`, `r = 3`): `103` vertices (mirrored `250`, trimmed gadget-based `946`). -/
example : NSC1 s3Rels = 103 := rfl

/- `(23, 55, 103)` -/
#eval (NSC1 ([] : List (WordProblem.Word 1)), NSC1 z2Rels, NSC1 s3Rels)

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC.lean`, 2026-11-30): `quiverOfSC1m`, `quiverOfSC1m_skew`,
`refl_iff_mutEquivSC1m`, `quiverOfSC1`, `quiverOfSC1_skew`, `isTrivial_iff_mutEquivSC1`,
`isTrivial_iff_mutEquivSC1N` depend on [propext, Classical.choice, Quot.sound]; `NSC1_eq`, `NSC1_eq'` on
[propext, Quot.sound]. Smoke test (`lean/scratch-M/SmokeSC.lean`): the full `23 × 23` matrix of
`quiverOfSC1 (repNP 0) [] (XTP _ _)` evaluates in seconds; main entries up to `902` (row 4), markers `±20, ±24`
(scale `2 p = 10, 12`), data rows mate-constant and block-antisymmetric (`28, 28, −28, −28`), the data–data
block `±448, …`, guard row `220, 264, 308, 352, 396, 440` (`= 4 p_f · 11`).
-/
