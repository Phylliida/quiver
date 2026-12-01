import QuiverMutation.Tang.FrameQ
import QuiverMutation.Tang.SC2Core
import QuiverMutation.Tang.SC2Freeze
import QuiverMutation.Tang.SC2Mod4
import QuiverMutation.Tang.InstanceSC1

/-!
# The self-cancelling instance, stage 2 (milestone SC2-5)

`docs/size-reduction/SELF-CANCEL.md`, "Stage 2 (N = 4m + 4)" and the stage-2 Lean plan. No gadgets, no mirror, no
markers, no guard, no anchors: the quiver is the main component `Kp (Fin m × Bool)` with the distinct-offset pairing
matrix `EmatQ v` (`Tang/FrameQ.lean`) and the four data rows `2 d`, with the frozen–frozen block `FSC2` (`± 2`
between data rows), frozen rows and columns scaled by the odd scales `p2 m c = 2m² + 5 + 2 idx c`.

* (⟸) full four-vertex moves (`mutEquivFixG_MSC_of_pairs`);
* (⟹) gcd identification and self-freezing (`gMutEquiv_self_iff`), Prop 5.1 without markers
  (`rowOrbit_pm_of_mutEquivFixG`, via `aut_B0`), and the mod-4 exclusion of `−L` (`neg_not_prod_refl`).

Results: `quiverOfSC2m v d : Mat (NSC2of m)` (computable), `refl_iff_mutEquivSC2m`; for a presentation and any
letter representation `ρ`: **`isTrivial_iff_mutEquivSC2`**, `isTrivial_iff_mutEquivSC2N` (`ρ = repNP`),
**`NSC2_eq : NSC2 rels = 4 · mTP rels + 4`**, `NSC2_eq'`; sizes `⟨a | ⟩` `20`, `ℤ²` `52`, `S₃` `100`.
-/

namespace Tang

open QuiverMutation Matrix

section Data

variable {m : ℕ}

/-- The constant frozen–frozen block: `2 · sign(idx c' − idx c)` between data rows. -/
def FSC2 : Matrix (Empty ⊕ V4) (Empty ⊕ V4) ℤ := fun f g => match f, g with
  | Sum.inr c, Sum.inr c' => 2 * Int.sign (dIdx c' - dIdx c)
  | _, _ => 0

@[simp] lemma FSC2_inr_inr (c c' : V4) :
    FSC2 (Sum.inr c) (Sum.inr c') = 2 * Int.sign (dIdx c' - dIdx c) := rfl

lemma FSC2_skew (f g : Empty ⊕ V4) : FSC2 g f = -FSC2 f g := by
  rcases f with e | c
  · exact e.elim
  rcases g with e | c'
  · exact e.elim
  show 2 * Int.sign (dIdx c - dIdx c') = -(2 * Int.sign (dIdx c' - dIdx c))
  rw [show dIdx c - dIdx c' = -(dIdx c' - dIdx c) by ring, Int.sign_neg]; ring

lemma FSC2_partner (c : V4) : ∃ g h : V4,
    |FSC2 (Sum.inr c) (Sum.inr g)| = 2 ∧ |FSC2 (Sum.inr c) (Sum.inr h)| = 2 ∧
      2 * h.1.val + h.2.val = 2 * g.1.val + g.2.val + 1 := by
  obtain ⟨c1, c2⟩ := c
  fin_cases c1
  · refine ⟨(1, 0), (1, 1), ?_, ?_, rfl⟩ <;> fin_cases c2 <;> rw [FSC2_inr_inr] <;> decide
  · refine ⟨(0, 0), (0, 1), ?_, ?_, rfl⟩ <;> fin_cases c2 <;> rw [FSC2_inr_inr] <;> decide

/-- The active-gcd bound `4 + 2 m²`. -/
def KstQ (m : ℕ) : ℕ := 4 + 2 * (m * m)

/-- The odd frozen scales `2m² + 5 + 2 idx c` (`idx c = 2 c.1 + c.2`). -/
def p2 (m : ℕ) : Empty ⊕ V4 → ℕ
  | Sum.inl e => e.elim
  | Sum.inr c => 2 * (m * m) + 5 + 2 * (2 * c.1.val + c.2.val)

lemma p2_injective : Function.Injective (p2 m) := by
  intro f g h
  rcases f with e | ⟨c1, c2⟩
  · exact e.elim
  rcases g with e | ⟨c1', c2'⟩
  · exact e.elim
  simp only [p2] at h
  have := c1.2; have := c2.2; have := c1'.2; have := c2'.2
  rw [Fin.ext (by omega : c1.val = c1'.val), Fin.ext (by omega : c2.val = c2'.val)]

lemma p2_odd (f : Empty ⊕ V4) : Odd (p2 m f) := by
  rcases f with e | c
  · exact e.elim
  exact ⟨m * m + 2 + (2 * c.1.val + c.2.val), by simp only [p2]; ring⟩

lemma p2_big (f : Empty ⊕ V4) : KstQ m < 4 * p2 m f := by
  rcases f with e | c
  · exact e.elim
  simp only [p2, KstQ]; omega

end Data

/-! ### Row facts -/

section Rows

variable {m : ℕ} {v : Fin m → V4 → ℤ}

theorem rowHypS_MSC (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) :
    RowHypS (MSC (EmatQ v) (noMark m) d FSC2) (KstQ m) (p2 m) where
  skew := MSC_skew (ehyp_EmatQ v hv).skew _ d FSC2_skew
  even x y := by
    have hE := (ehyp_EmatQ v hv).even
    rcases x with a | (e | c)
    · rcases y with b | (e | c)
      · exact (hE a.1 b.1).mul_left _
      · exact e.elim
      · simp only [MSC_mf, frSC_inr, even_neg]; exact ⟨d c a.1, by ring⟩
    · exact e.elim
    · rcases y with b | (e | c')
      · simp only [MSC_fm, frSC_inr]; exact ⟨d c b.1, by ring⟩
      · exact e.elim
      · exact ⟨Int.sign (dIdx c' - dIdx c), by show 2 * _ = _; ring⟩
  act x := by
    obtain ⟨t, ht0, ht⟩ := EmatQ_small hv x.1
    refine ⟨(t, false), ?_, ?_⟩
    · simp only [MSC_mm]
      rw [← abs_ne_zero, abs_B0]; exact abs_ne_zero.2 ht0
    · simp only [MSC_mm]; rw [abs_B0]; simp only [KstQ]; push_cast; exact ht
  fr f := by
    rcases f with e | c
    · exact e.elim
    obtain ⟨g, h, hg, hh, hgh⟩ := FSC2_partner c
    refine ⟨Sum.inr g, Sum.inr h, hg, hh, ?_, p2_odd _⟩
    simp only [p2]
    omega

theorem sum_MSC2 {d : V4 → Fin m × Bool → ℤ} (hd : ∀ c i, d c (i, true) = -d c (i, false))
    (x : ISC (Fin m × Bool) Empty V4) :
    ∑ a, MSC (EmatQ v) (noMark m) d FSC2 x (Sum.inl a) = 0 := by
  rcases x with a | (e | c)
  · exact sum_B0_row _ a
  · exact e.elim
  · rw [Fintype.sum_prod_type]
    simp only [MSC_fm, frSC_inr, Fintype.sum_bool]
    rw [sum_finBool]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hd c i]; ring

theorem inc_MSC2 (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) (a : Kp (Fin m × Bool)) :
    2 ≤ ∑ b, pos (MSC (EmatQ v) (noMark m) d FSC2 (Sum.inl a) (Sum.inl b)) := by
  simp only [MSC_mm]
  rw [sum_pos_B0_row]
  have := (ehyp_EmatQ v hv).budget a.1
  omega

/-- Mate-constant frozen rows annihilate the main block. -/
theorem QP_MSC2 (d : V4 → Fin m × Bool → ℤ) (f : Empty ⊕ V4) (b : Kp (Fin m × Bool)) :
    ∑ a, MSC (EmatQ v) (noMark m) d FSC2 (Sum.inr f) (Sum.inl a) *
      MSC (EmatQ v) (noMark m) d FSC2 (Sum.inl a) (Sum.inl b) = 0 := by
  rcases f with e | c
  · exact e.elim
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Fintype.sum_bool]
  simp only [MSC_fm, frSC_inr, MSC_mm, B0_true_left]
  ring

end Rows

/-! ### The instance for arbitrary normals -/

section Generic

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The index type: main component and four data rows. -/
abbrev ISC2 (m : ℕ) := ISC (Fin m × Bool) Empty V4

instance instDecidableEqISC2 (m : ℕ) : DecidableEq (ISC2 m) := instDecidableEqSum

/-- The size (the literal arithmetic expression of `eSC2g`'s type). -/
def NSC2of (m : ℕ) : ℕ := m * 2 * 2 + (0 + 2 * 2)

/-- **The size**: `4 m + 4`. -/
theorem NSC2of_eq (m : ℕ) : NSC2of m = 4 * m + 4 := by unfold NSC2of; ring

/-- The numbering `ISC2 m ≃ Fin (NSC2of m)` (computable). -/
def eSC2g (m : ℕ) : ISC2 m ≃ Fin (NSC2of m) :=
  (Equiv.sumCongr (eKpTm m)
    ((Equiv.sumCongr (Equiv.equivOfIsEmpty Empty (Fin 0)) eV4T).trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- The stage-2 quiver for the normals `v` with data rows `d` (computable). -/
def quiverOfSC2m (d : V4 → Fin m × Bool → ℤ) : Mat (NSC2of m) :=
  Matrix.reindex (eSC2g m) (eSC2g m) (scale (lamG (p2 m)) (MSC (EmatQ v) (noMark m) d FSC2))

theorem quiverOfSC2m_skew (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) :
    IsSkew (quiverOfSC2m v d) := by
  intro i j
  have h := (rowHypS_MSC hv d).skew
  simp only [quiverOfSC2m, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact scale_skew h (p2 m) _ _

lemma fRow_neg' (z : V4 → ℤ) : fRow v (-z) = -fRow v z := by
  funext t; simp only [fRow, bil, Pi.neg_apply]; ring

/-- The target data rows are linearly independent. -/
lemma ind_MSC2 (hv : FrameHyp m v) {L L' : Matrix V4 V4 ℤ} (h2 : L' * L = 1)
    (w : Empty ⊕ V4 → ℤ)
    (hw : ∀ a, ∑ f, w f * MSC (EmatQ v) (noMark m) (fun c => fRow v (L *ᵥ Pi.single c 1)) FSC2
      (Sum.inr f) (Sum.inl a) = 0) : w = 0 := by
  set z : V4 → ℤ := ∑ c, w (Sum.inr c) • (Pi.single c 1 : V4 → ℤ) with hz
  have hrow : fRow v (L *ᵥ z) = 0 := by
    funext t
    have := hw (t, false)
    rw [Fintype.sum_sum_type] at this
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, MSC_fm, frSC_inr] at this
    rw [hz, mulVec_sum, fRow_sum]
    simp only [mulVec_smul, fRow_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : ∀ c, w (Sum.inr c) * (2 * fRow v (L *ᵥ Pi.single c 1) t) =
        2 * (w (Sum.inr c) * fRow v (L *ᵥ Pi.single c 1) t) := fun c => by ring
    simp only [e, ← Finset.mul_sum] at this
    linarith
  have hLz : L *ᵥ z = 0 := Frame.fRow_injective hv (by rw [hrow, fRow_zero])
  have hz0 : z = 0 := by
    have : L' *ᵥ (L *ᵥ z) = z := by rw [mulVec_mulVec, h2, one_mulVec]
    rw [← this, hLz, mulVec_zero]
  funext f
  rcases f with e | c
  · exact e.elim
  have := congrFun hz0 c
  simpa [hz, Pi.single_apply, Finset.sum_ite_eq] using this

/-- **Membership in the reflection monoid as mutation equivalence of the stage-2 quivers** (`m ≥ 3` even,
normals `≡ vec(1)` and `L ≡ 1` mod 4). -/
theorem refl_iff_mutEquivSC2m (hv : FrameHyp m v) (hm : Even m) (hm3 : 3 ≤ m)
    (hv4 : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4)) (L L' : Matrix V4 V4 ℤ)
    (h1 : L * L' = 1) (h2 : L' * L = 1) (hL4 : red4 L = 1) :
    (∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L) ↔
      MutEquiv (quiverOfSC2m v fun a => fRow v (Pi.single a 1))
        (quiverOfSC2m v fun a => fRow v (L *ᵥ Pi.single a 1)) := by
  set X : V4 → Fin m × Bool → ℤ := fun a => fRow v (Pi.single a 1) with hX
  set Y : V4 → Fin m × Bool → ℤ := fun a => fRow v (L *ᵥ Pi.single a 1) with hY
  have hE := ehyp_EmatQ v hv
  have hD : Dof (EmatQ v) = DmatQ v := (DmatQ_eq_Dof v hv).symm
  have hnz : ∀ f, ∃ a, MSC (EmatQ v) (noMark m) X FSC2 (Sum.inr f) (Sum.inl a) ≠ 0 := by
    intro f
    rcases f with e | c
    · exact e.elim
    have hne : X c ≠ 0 := by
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
  rw [quiverOfSC2m, quiverOfSC2m, mutEquiv_reindex_iff,
    gMutEquiv_self_iff (rowHypS_MSC hv X) (rowHypS_MSC hv Y)
      (sum_MSC2 (fun c i => fRow_anti v _ i)) (inc_MSC2 hv X) hnz (QP_MSC2 Y)
      (ind_MSC2 v hv h2) p2_injective p2_big p2_odd]
  constructor
  · rintro ⟨l, hl⟩
    refine mutEquivFixG_MSC_of_pairs hE.skew EmatQ_blk noMark_mateAnti (fun e => e.elim) FSC2_skew
      (fun l' c i => ?_) l.reverse (fun c => ?_)
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv)]
      exact fRow_anti v _ i
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv), List.reverse_reverse, hl]
  · intro h
    rcases rowOrbit_pm_of_mutEquivFixG hm3 hE (EmatQ_mulVec_inj hv hm)
      (fun s t hst => EmatQ_ne_zero hv hst) EmatQ_blk
      (fun i j hij b' => abs_EmatQ_flip_left hv hij b')
      (fun i j hij b => abs_EmatQ_flip_right hv hij b) smq
      (fun i j hij b b' => smq_le hv hij b b') (fun i j hij => smq_attained hv hij)
      (fun i j k l h => smq_inj h) FSC2_skew (fun c i => fRow_anti v _ i) h with hro | hro
    · exact (frame_iffQ' hv L L' h1 h2).1 hro
    · exfalso
      obtain ⟨ks, hks⟩ := hro
      have hro' : RowOrbit (Dof (EmatQ v)) X (fun a => fRow v ((-L) *ᵥ Pi.single a 1)) := by
        refine ⟨ks, fun c => ?_⟩
        show rowAct (Dof (EmatQ v)) ks (X c) = fRow v ((-L) *ᵥ Pi.single c 1)
        have := hks c
        rw [rowAct_neg] at this
        have e2 : fRow v ((-L) *ᵥ Pi.single c 1) = -(Y c) := by rw [neg_mulVec, fRow_neg']
        rw [e2, ← this, neg_neg]
      have hmem := (frame_iffQ' hv (-L) (-L') (by rw [neg_mul_neg, h1])
        (by rw [neg_mul_neg, h2])).1 hro'
      exact neg_not_prod_refl hv4 hL4 hmem

end Generic

/-! ### The instance of a presentation -/

section T1

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- The size of the stage-2 instance. -/
def NSC2 : ℕ := NSC2of (mTP rels)

/-- The stage-2 quiver of the presentation with data rows `d` (computable). -/
def quiverOfSC2 (d : V4 → KTP rels → ℤ) : Mat (NSC2 rels) := quiverOfSC2m (ρ.vTP rels) d

theorem quiverOfSC2_skew (d : V4 → KTP rels → ℤ) : IsSkew (quiverOfSC2 ρ rels d) :=
  quiverOfSC2m_skew _ (ρ.frameHyp_vTP rels) d

/-- **Tang's reduction with the self-cancelling architecture, stage 2** (no gadgets, no mirror, no markers, no
guard), for the presentation `rels` on `k + 1` generators and any letter representation `ρ`. -/
theorem isTrivial_iff_mutEquivSC2 (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfSC2 ρ rels (XTP ρ rels)) (quiverOfSC2 ρ rels (YTP ρ rels u)) := by
  rw [ρ.isTrivial_iff_reflP rels u]
  exact refl_iff_mutEquivSC2m (ρ.vTP rels) (ρ.frameHyp_vTP rels) (mTP_even rels)
    (by have := mTP_ge rels; omega) (vTP_mod4 ρ rels) _ _ (ρ.LTP_mul_inv rels u)
    (ρ.LTP_inv_mul rels u) (LTP_mod4 ρ rels u)

/-- **The size**: `4 · mTP + 4`. -/
theorem NSC2_eq : NSC2 rels = 4 * mTP rels + 4 := NSC2of_eq _

/-- **The size** for `K = k + 1` generators and `r` relators: `4 (2K + 2)(r + 1) + 4`. -/
theorem NSC2_eq' : NSC2 rels = 4 * ((2 * (k + 1) + 2) * (rels.length + 1)) + 4 := by
  rw [NSC2_eq, mTP_eq]

end T1

/-- The stage-2 reduction with the T1-adapted parabolic letters `repNP`. -/
theorem isTrivial_iff_mutEquivSC2N {k : ℕ} (rels : List (WordProblem.Word (k + 1)))
    (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfSC2 (repNP k) rels (XTP (repNP k) rels))
        (quiverOfSC2 (repNP k) rels (YTP (repNP k) rels u)) :=
  isTrivial_iff_mutEquivSC2 (repNP k) rels u

/-! ### Sizes -/

/-- `⟨a | ⟩`: `20` vertices (stage 1 `23`, mirrored `50`, trimmed gadget-based `186`). -/
example : NSC2 ([] : List (WordProblem.Word 1)) = 20 := rfl

/-- `ℤ²`: `52` vertices (stage 1 `55`). -/
example : NSC2 z2Rels = 52 := rfl

/-- `S₃`: `100` vertices (stage 1 `103`). -/
example : NSC2 s3Rels = 100 := rfl

/- `(20, 52, 100)` -/
#eval (NSC2 ([] : List (WordProblem.Word 1)), NSC2 z2Rels, NSC2 s3Rels)

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC2.lean`, 2026-11-30): `quiverOfSC2m`, `quiverOfSC2m_skew`,
`refl_iff_mutEquivSC2m`, `quiverOfSC2`, `quiverOfSC2_skew`, `isTrivial_iff_mutEquivSC2`,
`isTrivial_iff_mutEquivSC2N` depend on [propext, Classical.choice, Quot.sound]; `NSC2_eq`, `NSC2_eq'` on
[propext, Quot.sound]. Smoke test (`lean/scratch-M/SmokeSC2.lean`): the full `20 × 20` matrix of
`quiverOfSC2 (repNP 0) [] (XTP _ _)` evaluates in seconds; block-pair weights `(6, 8)`, `(8, 262)`, … (smaller weight
`4 + 2κ` distinct per pair), data rows scaled by `2 p = 74, 78, 82, 86` (`p = 37, 39, 41, 43`), data–data entries
`± 11544, …`.
-/
