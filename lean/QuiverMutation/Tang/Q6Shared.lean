import QuiverMutation.Tang.SlimLift
import QuiverMutation.Tang.UnfreezeShared

/-!
# Q6 with two shared triangles (size reduction, trim T2)

`docs/size-reduction/TRIM.md`, §T2 ("Gcd separation"). The analogue of `Tang/Q6Gen.lean` for the
shared anchors of `Tang/UnfreezeShared.lean`:

* `M7G2 B p Q`: old frozen rows and columns scaled by `2 p_f`, the two shared triangles of weight
  `4 Q`, attachments `± 4 p_f Q`;
* row gcds: old active `∈ (0, K*]` (`rowGcd_M7G2_act`), old frozen `4 p_f` (`rowGcd_M7G2_frozen`),
  anchors `4 Q` (`rowGcd_M7G2_anc`);
* **`gMutEquiv_M7G2_iff`**: under `RowHyp`, `p` injective, `K* < p_f`, `K* < Q`, `Q ∉ range p`,
  `GMutEquiv (M7G2 B p Q) (M7G2 B' p Q) ↔ MutEquivFixG B B'` (no `p_f ≠ p_g²` needed);
* for slim gadget sets: `M7S2`, `rowOrbit_iff_gMutEquivS2`, **`rowOrbit_iff_mutEquivS2`**, stated
  for any active-gcd bound `Kst` (hypothesis `∀ d, RowHyp (M6S S E d) Kst`), and
  `rowOrbit_iff_mutEquivS2_Kstar` (`Kst = Kstar E`).
-/

namespace Tang

open QuiverMutation Matrix

section Gen

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The attachment weights `c f = 4 p_f Q`. -/
def cQ (p : β → ℕ) (Q : ℕ) (f : β) : ℤ := 4 * (p f : ℤ) * Q

/-- The final matrix with two shared triangles. -/
def M7G2 (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (p : β → ℕ) (Q : ℕ) :
    Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ :=
  attach2 (scale (lamG p) B) (cQ p Q) (4 * Q)

section Gcds

variable [Fintype α] [Fintype β] {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Q Kst : ℕ}

omit [DecidableEq α] [DecidableEq β] in
/-- (g1) Old active rows have gcd in `(0, K*]`. -/
lemma rowGcd_M7G2_act (hB : RowHyp B Kst) (x : α) :
    0 < rowGcd (M7G2 B p Q) (Sum.inl (Sum.inl x)) ∧
      rowGcd (M7G2 B p Q) (Sum.inl (Sum.inl x)) ≤ Kst := by
  obtain ⟨y, hy0, hyK⟩ := hB.act x
  have he : M7G2 B p Q (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) = B (Sum.inl x) (Sum.inl y) := by
    simp [M7G2]
  have hne : M7G2 B p Q (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) ≠ 0 := by rw [he]; exact hy0
  obtain ⟨h1, h2⟩ := rowGcd_pos_le hne
  exact ⟨h1, h2.trans (by rw [he]; exact hyK)⟩

omit [DecidableEq α] [DecidableEq β] in
/-- (g2) The row of an old frozen index has gcd `4 p_f`. -/
lemma rowGcd_M7G2_frozen (hB : RowHyp B Kst) (f : β) :
    rowGcd (M7G2 B p Q) (Sum.inl (Sum.inr f)) = 4 * (p f : ℤ) := by
  apply rowGcd_eq_of_dvd (by positivity)
  · intro y
    rcases y with y | t
    · simp only [M7G2, attach2_old_old, scale_apply, lamG_inr]
      obtain ⟨r, hr⟩ := hB.even (Sum.inr f) y
      rw [hr]
      exact ⟨lamG p y * r, by ring⟩
    · simp only [M7G2, attach2_of_an, att2, cQ]
      split_ifs
      · exact ⟨Q, by ring⟩
      · exact ⟨-Q, by ring⟩
      · exact dvd_zero _
  · obtain ⟨y, hy⟩ := hB.fr f
    have he : M7G2 B p Q (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y)) =
        2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y) := by
      simp [M7G2]
    have hd := rowGcd_dvd (M7G2 B p Q) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y))
    rw [he] at hd
    have habs : |2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y)| = 4 * (p f : ℤ) := by
      rw [abs_mul, hy, abs_of_nonneg (by positivity)]; ring
    rw [← habs]
    exact (dvd_abs _ _).2 hd

omit [DecidableEq α] [DecidableEq β] in
/-- (g3) Every anchor row has gcd `4 Q`. -/
lemma rowGcd_M7G2_anc (t : Anc) : rowGcd (M7G2 B p Q) (Sum.inr t) = 4 * (Q : ℤ) := by
  apply rowGcd_eq_of_dvd (by positivity)
  · intro y
    rcases y with (x | f) | t'
    · simp [M7G2]
    · simp only [M7G2, attach2_an_of, att2, cQ]
      split_ifs
      · exact ⟨-(p f : ℤ), by ring⟩
      · exact ⟨(p f : ℤ), by ring⟩
      · simp
    · simp only [M7G2, attach2_an_an, ancBlock]
      split_ifs
      · exact dvd_mul_right _ _
      · exact dvd_zero _
  · have he : M7G2 B p Q (Sum.inr t) (Sum.inr (t.1, t.2 + 1)) = 4 * (Q : ℤ) := by
      simp [M7G2, ancBlock, cyc3]
    have := rowGcd_dvd (M7G2 B p Q) (Sum.inr t) (Sum.inr (t.1, t.2 + 1))
    rwa [he] at this

end Gcds

/-- **Q6 with two shared triangles.** -/
theorem gMutEquiv_M7G2_iff [Fintype α] [Fintype β] {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ}
    {p : β → ℕ} {Q Kst : ℕ} (hB : RowHyp B Kst) (hB' : RowHyp B' Kst) (hK : 2 ≤ Kst)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < p f) (hQ : Kst < Q) (hQp : ∀ f, p f ≠ Q) :
    GMutEquiv (M7G2 B p Q) (M7G2 B' p Q) ↔ MutEquivFixG B B' := by
  have hp0 : ∀ f, 0 < p f := fun f => by have := hbig f; omega
  rw [← mutEquivFixG_scale_iff hp0]
  have hbigZ : ∀ f, (Kst : ℤ) < p f := fun f => by exact_mod_cast hbig f
  have hQZ : (Kst : ℤ) < Q := by exact_mod_cast hQ
  have hK2 : (2 : ℤ) ≤ Kst := by exact_mod_cast hK
  constructor
  · rintro ⟨ks, π, h⟩
    have hg := rowGcd_of_gmutateSeq_eq h
    have hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y := by
      intro x
      rcases hx : π (Sum.inl x) with y | t
      · exact ⟨y, rfl⟩
      · exfalso
        have e := hg (Sum.inl x)
        rw [hx, rowGcd_M7G2_anc] at e
        rcases x with a | f
        · have := (rowGcd_M7G2_act (p := p) (Q := Q) hB a).2
          linarith
        · rw [rowGcd_M7G2_frozen hB] at e
          exact hQp f (by exact_mod_cast (by linarith : (p f : ℤ) = Q))
    have hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f) := by
      intro f
      obtain ⟨y, hy⟩ := hold (Sum.inr f)
      have e := hg (Sum.inl (Sum.inr f))
      rw [hy, rowGcd_M7G2_frozen hB] at e
      rcases y with a | f'
      · have := (rowGcd_M7G2_act (p := p) (Q := Q) hB' a).2
        have := hbigZ f
        linarith
      · rw [rowGcd_M7G2_frozen hB'] at e
        have : p f = p f' := by exact_mod_cast (by linarith : (p f : ℤ) = p f')
        rw [hy, hinj this]
    have hc : ∀ f, 0 < cQ p Q f := fun f => by
      have := hbigZ f
      unfold cQ
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    obtain ⟨ks', π', h'⟩ := unfreeze_forward2 (scale_skew hB.skew p) (scale_even hB.even p) hc
      (fun f => ⟨2 * (p f : ℤ) * Q, by unfold cQ; ring⟩) (by linarith)
      ⟨2 * (Q : ℤ), by ring⟩ h hold hfr
    exact ⟨ks', π', h'⟩
  · rintro ⟨ks, π, h⟩
    exact unfreeze_backward2 (cQ p Q) (4 * Q) h

end Gen

/-! ### Slim gadget sets -/

section Slim

variable {K R P : Type*} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R] [Fintype P]
  [DecidableEq P]

/-- The slim final matrix with two shared triangles. -/
def M7S2 (S : SlimData K R P) (E : Matrix K K ℤ) (p : Fr K R → ℕ) (Q : ℕ) (d : R → K → ℤ) :
    Matrix (I6S K R P ⊕ Anc) (I6S K R P ⊕ Anc) ℤ :=
  M7G2 (M6S S E d) p Q

/-- The row-orbit relation is ordinary mutation equivalence of the slim final matrices with two
shared triangles, for any active-gcd bound `Kst` satisfied by all slim matrices `M6S S E d`. -/
theorem rowOrbit_iff_gMutEquivS2 (S : SlimData K R P) {E : Matrix K K ℤ} {p : Fr K R → ℕ}
    {Q Kst : ℕ} (hE : EHyp E) (hrow : ∀ d, RowHyp (M6S S E d) Kst) (hK : 2 ≤ Kst)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < p f) (hQ : Kst < Q) (hQp : ∀ f, p f ≠ Q)
    (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ GMutEquiv (M7S2 S E p Q X) (M7S2 S E p Q Y) := by
  rw [M7S2, M7S2, gMutEquiv_M7G2_iff (hrow X) (hrow Y) hK hinj hbig hQ hQp,
    mutEquivFixS_iff_rowOrbit S hE]

/-- **Intermediate theorem, slim version with two shared triangles** (generic active-gcd bound). -/
theorem rowOrbit_iff_mutEquivS2 (S : SlimData K R P) {E : Matrix K K ℤ} {p : Fr K R → ℕ}
    {Q Kst : ℕ} (hE : EHyp E) (hrow : ∀ d, RowHyp (M6S S E d) Kst) (hK : 2 ≤ Kst)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < p f) (hQ : Kst < Q) (hQp : ∀ f, p f ≠ Q)
    {N : ℕ} (e : I6S K R P ⊕ Anc ≃ Fin N) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔
      MutEquiv (reindex e e (M7S2 S E p Q X)) (reindex e e (M7S2 S E p Q Y)) := by
  rw [mutEquiv_reindex_iff, rowOrbit_iff_gMutEquivS2 S hE hrow hK hinj hbig hQ hQp]

/-- The same with `Kst = Kstar E` (`rowHyp_M6S`). -/
theorem rowOrbit_iff_mutEquivS2_Kstar (S : SlimData K R P) {E : Matrix K K ℤ} {p : Fr K R → ℕ}
    {Q : ℕ} (hE : EHyp E) (hinj : Function.Injective p) (hbig : ∀ f, Kstar E < p f)
    (hQ : Kstar E < Q) (hQp : ∀ f, p f ≠ Q) {N : ℕ} (e : I6S K R P ⊕ Anc ≃ Fin N)
    (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔
      MutEquiv (reindex e e (M7S2 S E p Q X)) (reindex e e (M7S2 S E p Q Y)) :=
  rowOrbit_iff_mutEquivS2 S hE (rowHyp_M6S S hE) (le_max_left _ _) hinj hbig hQ hQp e X Y

end Slim

end Tang

/-
Axiom check (`lean/scratch-ST/AxiomsQ.lean`, 2026-11-30): `rowGcd_M7G2_act`, `rowGcd_M7G2_frozen`,
`rowGcd_M7G2_anc`, `gMutEquiv_M7G2_iff`, `rowOrbit_iff_gMutEquivS2`, `rowOrbit_iff_mutEquivS2`,
`rowOrbit_iff_mutEquivS2_Kstar` depend on [propext, Classical.choice, Quot.sound].
-/
