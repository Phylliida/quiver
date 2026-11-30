import QuiverMutation.Tang.QuiverReduction

/-!
# Q6 for an arbitrary active/frozen matrix (size reduction, milestone S-A2)

`docs/size-reduction/BLUEPRINT-S.md`, §2.2 ("Q6 survives") and §2.3.

The committed Q6 (`gMutEquiv_M7_iff`, `Tang/QuiverReduction.lean`) is stated for Tang's `M6`. Its proof
only uses four facts about the rows of the old matrix; this file proves it for any matrix
`B : Matrix (α ⊕ β) (α ⊕ β) ℤ` (old active indices `α`, old frozen indices `β`) satisfying them
(`RowHyp`):
* skew and all-even;
* every active row has a nonzero *active* entry of absolute value `≤ K*`;
* every frozen row has an active entry `± 2`.

* `lamG`, `M7G B p`: frozen rows and columns scaled by `2 p_f`, two triangles of weight `4 p_f²` at each
  frozen `f` (`M7 E p d = M7G (M6 E d) p`: `M7_eq_M7G`).
* `MutEquivFixG B B'`: equivalence by old active mutations with a relabelling fixing every old frozen
  index (`MutEquivFix B B' ↔ MutEquivFixG B B'`: `mutEquivFix_iff_G`).
* Row gcds `rowGcd_M7G_act`, `rowGcd_M7G_frozen`, `rowGcd_M7G_tri`; scaling `mutEquivFixG_scale_iff`.
* **`gMutEquiv_M7G_iff`**: `GMutEquiv (M7G B p) (M7G B' p) ↔ MutEquivFixG B B'`.
* Cross-check: `rowHyp_M6` (Tang's `M6` satisfies `RowHyp` with `Kstar E`) and `gMutEquiv_M7_iff'`,
  the committed Q6 re-derived from the generic one.
-/

namespace Tang

open QuiverMutation Matrix

section Gen

variable {α β : Type*}

/-- The scales: `1` on old active indices, `2 p_f` on old frozen `f`. -/
def lamG (p : β → ℕ) : α ⊕ β → ℤ := fun x => match x with
  | Sum.inl _ => 1
  | Sum.inr f => 2 * (p f : ℤ)

@[simp] lemma lamG_inl (p : β → ℕ) (x : α) : lamG p (Sum.inl x : α ⊕ β) = 1 := rfl
@[simp] lemma lamG_inr (p : β → ℕ) (f : β) : lamG p (Sum.inr f : α ⊕ β) = 2 * (p f : ℤ) := rfl

lemma lamG_pos {p : β → ℕ} (hp : ∀ f, 0 < p f) : ∀ x : α ⊕ β, 0 < lamG p x := by
  intro x; rcases x with x | f
  · simp
  · have := hp f; simp only [lamG_inr]; omega

/-- The triangle weights `4 p_f²`. -/
def GwG (p : β → ℕ) (f : β) : ℤ := 4 * (p f : ℤ) ^ 2

variable [DecidableEq α] [DecidableEq β]

/-- The generic final matrix: `B` scaled, with two triangles attached at each old frozen index. -/
def M7G (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (p : β → ℕ) :
    Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ :=
  attach (scale (lamG p) B) (GwG p)

/-- Equivalence by old active mutations, with a relabelling fixing every old frozen index. -/
def MutEquivFixG (B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ) : Prop :=
  ∃ (ks : List α) (π : Equiv.Perm α), gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'

/-- The row hypotheses used by Q6. -/
structure RowHyp (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (Kst : ℕ) : Prop where
  skew : GIsSkew B
  even : ∀ x y, Even (B x y)
  act : ∀ x, ∃ y, B (Sum.inl x) (Sum.inl y) ≠ 0 ∧ |B (Sum.inl x) (Sum.inl y)| ≤ (Kst : ℤ)
  fr : ∀ f, ∃ y, |B (Sum.inr f) (Sum.inl y)| = 2

omit [DecidableEq α] [DecidableEq β] in
lemma scale_skew {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (p : β → ℕ) :
    GIsSkew (scale (lamG p) B) := by
  intro x y; simp only [scale_apply, hB x y]; ring

omit [DecidableEq α] [DecidableEq β] in
lemma scale_even {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : ∀ x y, Even (B x y)) (p : β → ℕ)
    (x y : α ⊕ β) : Even (scale (lamG p) B x y) :=
  (hB x y).mul_left _

/-- Scaling preserves `MutEquivFixG` (both directions). -/
theorem mutEquivFixG_scale_iff {p : β → ℕ} (hp : ∀ f, 0 < p f) (B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ) :
    MutEquivFixG (scale (lamG p) B) (scale (lamG p) B') ↔ MutEquivFixG B B' := by
  have hpos := lamG_pos (α := α) hp
  have hone : ∀ (ks : List α), ∀ k ∈ ks.map (Sum.inl : α → α ⊕ β), lamG p k = 1 := by
    intro ks k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    rfl
  have hinv : ∀ (π : Equiv.Perm α) (i : α ⊕ β), lamG p ((π.sumCongr 1) i) = lamG p i := by
    intro π i; rcases i with x | f <;> rfl
  constructor
  · rintro ⟨ks, π, h⟩
    refine ⟨ks, π, scale_injective (fun i => (hpos i).ne') ?_⟩
    rw [← gmutateSeq_scale hpos (hone ks), ← grelabel_scale (hinv π)]
    exact h
  · rintro ⟨ks, π, h⟩
    refine ⟨ks, π, ?_⟩
    rw [gmutateSeq_scale hpos (hone ks), h, grelabel_scale (hinv π)]

/-! ### Row gcds of `M7G` -/

section Gcds

variable [Fintype α] [Fintype β] {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}

omit [DecidableEq α] in
/-- (g1) Old active rows have gcd in `(0, K*]`. -/
lemma rowGcd_M7G_act (hB : RowHyp B Kst) (x : α) :
    0 < rowGcd (M7G B p) (Sum.inl (Sum.inl x)) ∧
      rowGcd (M7G B p) (Sum.inl (Sum.inl x)) ≤ Kst := by
  obtain ⟨y, hy0, hyK⟩ := hB.act x
  have he : M7G B p (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) = B (Sum.inl x) (Sum.inl y) := by
    simp [M7G]
  have hne : M7G B p (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) ≠ 0 := by rw [he]; exact hy0
  obtain ⟨h1, h2⟩ := rowGcd_pos_le hne
  exact ⟨h1, h2.trans (by rw [he]; exact hyK)⟩

omit [DecidableEq α] in
/-- (g2) The row of an old frozen index has gcd `4 p_f`. -/
lemma rowGcd_M7G_frozen (hB : RowHyp B Kst) (f : β) :
    rowGcd (M7G B p) (Sum.inl (Sum.inr f)) = 4 * (p f : ℤ) := by
  apply rowGcd_eq_of_dvd (by positivity)
  · intro y
    rcases y with y | t
    · simp only [M7G, attach_old_old, scale_apply, lamG_inr]
      obtain ⟨r, hr⟩ := hB.even (Sum.inr f) y
      rw [hr]
      exact ⟨lamG p y * r, by ring⟩
    · simp only [M7G, attach_of_tr, att, GwG]
      split_ifs
      · exact ⟨p f, by ring⟩
      · exact ⟨-p f, by ring⟩
      · exact dvd_zero _
  · obtain ⟨y, hy⟩ := hB.fr f
    have he : M7G B p (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y)) =
        2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y) := by
      simp [M7G]
    have hd := rowGcd_dvd (M7G B p) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y))
    rw [he] at hd
    have habs : |2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y)| = 4 * (p f : ℤ) := by
      rw [abs_mul, hy, abs_of_nonneg (by positivity)]; ring
    rw [← habs]
    exact (dvd_abs _ _).2 hd

omit [DecidableEq α] [Fintype α] [Fintype β] in
lemma M7G_tri_succ (t : Tri β) :
    M7G B p (Sum.inr t) (Sum.inr (t.1, t.2.1, t.2.2 + 1)) = GwG p t.1 := by
  simp [M7G, triBlock, cyc3]

omit [DecidableEq α] in
/-- (g3) The row of a triangle vertex at `f` has gcd `4 p_f²`. -/
lemma rowGcd_M7G_tri (t : Tri β) : rowGcd (M7G B p) (Sum.inr t) = GwG p t.1 := by
  apply rowGcd_eq_of_dvd (by unfold GwG; positivity)
  · intro y
    rcases y with (x | f) | t'
    · simp [M7G]
    · simp only [M7G, attach_tr_of, att]
      split_ifs with h1 h2
      · rw [← h1.1]; exact dvd_neg.2 dvd_rfl
      · rw [← h1.1]; simp
      · simp
    · simp only [M7G, attach_tr_tr, triBlock]
      split_ifs
      · exact dvd_mul_right _ _
      · exact dvd_zero _
  · have := rowGcd_dvd (M7G B p) (Sum.inr t) (Sum.inr (t.1, t.2.1, t.2.2 + 1))
    rwa [M7G_tri_succ] at this

end Gcds

/-! ### Q6 -/

/-- **Generic Q6.** Under `RowHyp` for both matrices and the scale hypotheses (`p` injective,
`p_f > K* ≥ 2`, `p_f ≠ p_g²`), ordinary mutation equivalence of the final matrices is equivalence by
old active mutations with frozen indices fixed. -/
theorem gMutEquiv_M7G_iff [Fintype α] [Fintype β] {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ}
    {Kst : ℕ} (hB : RowHyp B Kst) (hB' : RowHyp B' Kst) (hK : 2 ≤ Kst)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < p f) (hsq : ∀ f g, p f ≠ p g ^ 2) :
    GMutEquiv (M7G B p) (M7G B' p) ↔ MutEquivFixG B B' := by
  have hp0 : ∀ f, 0 < p f := fun f => by have := hbig f; omega
  rw [← mutEquivFixG_scale_iff hp0]
  have hbigZ : ∀ f, (Kst : ℤ) < p f := fun f => by exact_mod_cast hbig f
  have hK2 : (2 : ℤ) ≤ Kst := by exact_mod_cast hK
  constructor
  · rintro ⟨ks, π, h⟩
    have hg := rowGcd_of_gmutateSeq_eq h
    -- triangle gcds exceed `K*`
    have htri : ∀ t : Tri β, (Kst : ℤ) < rowGcd (M7G B' p) (Sum.inr t) := by
      intro t
      rw [rowGcd_M7G_tri]
      have := hbigZ t.1
      unfold GwG; nlinarith
    have hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y := by
      intro x
      rcases hx : π (Sum.inl x) with y | t
      · exact ⟨y, rfl⟩
      · exfalso
        have e := hg (Sum.inl x)
        rw [hx] at e
        have ht := htri t
        rcases x with a | f
        · have := (rowGcd_M7G_act (p := p) hB a).2
          linarith
        · rw [rowGcd_M7G_frozen hB, rowGcd_M7G_tri] at e
          apply hsq f t.1
          unfold GwG at e
          exact_mod_cast (by linarith : (p f : ℤ) = (p t.1 : ℤ) ^ 2)
    have hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f) := by
      intro f
      obtain ⟨y, hy⟩ := hold (Sum.inr f)
      have e := hg (Sum.inl (Sum.inr f))
      rw [hy, rowGcd_M7G_frozen hB] at e
      rcases y with a | f'
      · have := (rowGcd_M7G_act (p := p) hB' a).2
        have := hbigZ f
        linarith
      · rw [rowGcd_M7G_frozen hB'] at e
        have : p f = p f' := by exact_mod_cast (by linarith : (p f : ℤ) = p f')
        rw [hy, hinj this]
    obtain ⟨ks', π', h'⟩ := unfreeze_forward (scale_skew hB.skew p) (scale_even hB.even p)
      (fun f => by have := hbigZ f; unfold GwG; nlinarith)
      (fun f => ⟨2 * (p f : ℤ) ^ 2, by unfold GwG; ring⟩) h hold hfr
    exact ⟨ks', π', h'⟩
  · rintro ⟨ks, π, h⟩
    exact unfreeze_backward (GwG p) h

end Gen

/-! ### The committed construction is an instance -/

section Bridge

variable {K R : Type*} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

omit [Fintype K] [Fintype R] in
/-- Tang's final matrix is the generic one for `M6`. -/
theorem M7_eq_M7G (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d : R → K → ℤ) :
    M7 E p d = M7G (M6 E d) p := by
  unfold M7 M7G M6s Gw GwG
  congr 1
  ext x y; rcases x with x | x <;> rcases y with y | y <;> rfl

omit [Fintype K] [Fintype R] in
theorem mutEquivFix_iff_G (B B' : Matrix (I6 K R) (I6 K R) ℤ) :
    MutEquivFix B B' ↔ MutEquivFixG B B' := by
  unfold MutEquivFix MutEquivFixG; rfl

/-- Tang's `M6` satisfies the row hypotheses with `K* = Kstar E`. -/
theorem rowHyp_M6 {E : Matrix K K ℤ} (hE : EHyp E) (d : R → K → ℤ) :
    RowHyp (M6 E d) (Kstar E) where
  skew := M6_skew hE.skew d
  even := M6_even hE.even d
  act x := by
    rcases x with a | g
    · obtain ⟨t, _, ht⟩ : ∃ t ∈ Finset.univ, |E a.1 t| ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by have := hE.budget a.1; omega)
      refine ⟨Sum.inl (t, false), ?_, ?_⟩
      · simp only [M6_kp_kp, B0, sgn_false, mul_one]
        exact mul_ne_zero (by cases a.2 <;> simp) (abs_ne_zero.1 ht)
      · simp only [M6_kp_kp, B0, sgn_false, mul_one, abs_mul]
        have : |sgn a.2| = 1 := by cases a.2 <;> simp
        rw [this, one_mul]
        exact Kstar_ge E a.1 t
    · refine ⟨Sum.inr (g.1, g.2 + 1), ?_, ?_⟩
      · simp [gadP_succ]
      · simpa [gadP_succ] using two_le_Kstar E
  fr f := by
    have hcard : 1 < Fintype.card (Fr K R) := by
      have := hE.card; simp only [Fr, Fintype.card_sum]; omega
    obtain ⟨g, hg⟩ := Fintype.exists_ne_of_one_lt_card hcard f
    refine ⟨Sum.inr ((f, g), 0), ?_⟩
    simp [gadRow, gadQf, Ne.symm hg]

/-- The committed Q6 (`gMutEquiv_M7_iff`), re-derived from the generic statement. -/
theorem gMutEquiv_M7_iff' {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) (hp : PHyp E p)
    (X Y : R → K → ℤ) : GMutEquiv (M7 E p X) (M7 E p Y) ↔ MutEquivFix (M6 E X) (M6 E Y) := by
  rw [M7_eq_M7G, M7_eq_M7G, mutEquivFix_iff_G]
  exact gMutEquiv_M7G_iff (rowHyp_M6 hE X) (rowHyp_M6 hE Y) (le_max_left _ _) hp.inj hp.big hp.notSq

end Bridge

end Tang

/-
Axiom check (`lean/scratch-SA/AxiomsA2.lean`, 2026-11-30): `mutEquivFixG_scale_iff`, `rowGcd_M7G_act`,
`rowGcd_M7G_frozen`, `rowGcd_M7G_tri`, `gMutEquiv_M7G_iff`, `rowHyp_M6`, `gMutEquiv_M7_iff'` depend on
[propext, Classical.choice, Quot.sound]; `M7_eq_M7G`, `mutEquivFix_iff_G` on [propext, Quot.sound].
-/
