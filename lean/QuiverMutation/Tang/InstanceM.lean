import QuiverMutation.Tang.MirrorReach
import QuiverMutation.Tang.InstanceT

/-!
# The mirrored instance (mirror variant, milestone M4)

`docs/size-reduction/MIRROR.md`, §"Unfreezing and gcds" and §"Size". No gadgets: the active indices are
the main component and its reversed mirror copy (`Tang/MirrorReach.lean`), the frozen indices are the
markers and data rows, plus the two shared anchor triangles of `Tang/UnfreezeShared.lean`.

**Gcd pinning.** Q6 (`gMutEquiv_M7G2_iff`) needs the row gcd of every old frozen index `f` in the final
matrix to be exactly `4 p_f`, independent of the data rows. Its `RowHyp.fr` gets this from an active
`± 2` entry (a gadget), which no longer exists. Here (`RowHypM.fr`, `rowGcd_M7G2_frozenM`):
* a **marker** row has the active entry `± 4` (scaled: `± 8 p_f`), and the anchor entry is `4 p_f Q`
  with `Q` **odd**, so the gcd divides `gcd(8 p_f, 4 p_f Q) = 4 p_f`;
* a **data** row has two frozen–frozen entries `± 2` to partners `g, h` with `p_h = p_g + 1` (scaled:
  `± 8 p_f p_g`, `± 8 p_f p_h`), so the gcd divides `8 p_f`, and again `4 p_f` by the anchor entry.
The frozen–frozen block is the constant pattern `FM`: `2 · sign(idx c' − idx c)` between the four data
rows `c, c'` only (12 nonzero entries), and `0` elsewhere. This is legal because the cancellation
theorem works for every `F`, and `F` is the same at both endpoints. (MIRROR.md's dense pattern
`F_fg = 2 · sign(g − f)` on all frozen pairs also works; the sparse one suffices since markers are pinned
by their own `± 4` entries.) `Q` is odd because `K*` is even (`Kstar_even`), so the trimmed anchor scale
`QTm` of `Tang/InstanceT.lean` is reused unchanged, as are the frozen scales `pTm`.

* generic: `RowHypM`, `rowGcd_M7G2_actM`, `rowGcd_M7G2_frozenM`, **`gMutEquiv_M7G2_iff_M`**;
* `FM`, `rowHypM_DM`, the numbering `eMg m : I7M m ≃ Fin (NMof m)`, **`NMof_eq : NMof m = 10 m + 10`**;
* `quiverOfMm v d : Mat (NMof m)` (computable), `quiverOfMm_skew`, `refl_iff_mutEquivMm`;
* for a presentation and a letter representation `ρ`: `quiverOfM`, **`isTrivial_iff_mutEquivM`**,
  `isTrivial_iff_mutEquivMN` (`ρ = repNP`), **`NM_eq : NM rels = 10 · mTP rels + 10`**,
  `NM_eq' : NM rels = 10 (2K + 2)(r + 1) + 10`; sizes `⟨a | ⟩` `50`, `ℤ²` `130`, `S₃` `250`.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Q6 with shared anchors, without gadgets -/

section Gen

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The row hypotheses for Q6 without gadgets: as `RowHyp`, but every frozen row is pinned either by an
active entry `± 4` or by two frozen–frozen entries `± 2` to partners with consecutive scales. -/
structure RowHypM (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (Kst : ℕ) (p : β → ℕ) : Prop where
  skew : GIsSkew B
  even : ∀ x y, Even (B x y)
  act : ∀ x, ∃ y, B (Sum.inl x) (Sum.inl y) ≠ 0 ∧ |B (Sum.inl x) (Sum.inl y)| ≤ (Kst : ℤ)
  fr : ∀ f, (∃ y, |B (Sum.inr f) (Sum.inl y)| = 4) ∨
    (∃ g h, |B (Sum.inr f) (Sum.inr g)| = 2 ∧ |B (Sum.inr f) (Sum.inr h)| = 2 ∧ p h = p g + 1)

section Gcds

variable [Fintype α] [Fintype β] {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Q Kst : ℕ}

omit [DecidableEq α] [DecidableEq β] in
/-- (g1) Old active rows have gcd in `(0, K*]`. -/
lemma rowGcd_M7G2_actM (hB : RowHypM B Kst p) (x : α) :
    0 < rowGcd (M7G2 B p Q) (Sum.inl (Sum.inl x)) ∧
      rowGcd (M7G2 B p Q) (Sum.inl (Sum.inl x)) ≤ Kst := by
  obtain ⟨y, hy0, hyK⟩ := hB.act x
  have he : M7G2 B p Q (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) = B (Sum.inl x) (Sum.inl y) := by
    simp [M7G2]
  have hne : M7G2 B p Q (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) ≠ 0 := by rw [he]; exact hy0
  obtain ⟨h1, h2⟩ := rowGcd_pos_le hne
  exact ⟨h1, h2.trans (by rw [he]; exact hyK)⟩

omit [DecidableEq α] [DecidableEq β] in
/-- (g2) **Gcd pinning**: with `Q` odd, the row of an old frozen index has gcd `4 p_f`. -/
lemma rowGcd_M7G2_frozenM (hB : RowHypM B Kst p) (hQ : Odd Q) (f : β) :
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
  · have hanc : rowGcd (M7G2 B p Q) (Sum.inl (Sum.inr f)) ∣ 4 * (p f : ℤ) * Q := by
      have := rowGcd_dvd (M7G2 B p Q) (Sum.inl (Sum.inr f)) (Sum.inr (true, 0))
      simpa [M7G2, att2, cQ] using this
    have h8 : rowGcd (M7G2 B p Q) (Sum.inl (Sum.inr f)) ∣ 8 * (p f : ℤ) := by
      rcases hB.fr f with ⟨y, hy⟩ | ⟨g, h, hg, hh, hgh⟩
      · have hd := rowGcd_dvd (M7G2 B p Q) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y))
        have he : M7G2 B p Q (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y)) =
            2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y) := by
          simp [M7G2]
        rw [he] at hd
        have habs : |2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y)| = 8 * (p f : ℤ) := by
          rw [abs_mul, hy, abs_of_nonneg (by positivity)]; ring
        rw [← habs]
        exact (dvd_abs _ _).2 hd
      · have hd1 := rowGcd_dvd (M7G2 B p Q) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr g))
        have hd2 := rowGcd_dvd (M7G2 B p Q) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr h))
        have he1 : M7G2 B p Q (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr g)) =
            2 * (p f : ℤ) * (2 * (p g : ℤ)) * B (Sum.inr f) (Sum.inr g) := by
          simp [M7G2]
        have he2 : M7G2 B p Q (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr h)) =
            2 * (p f : ℤ) * (2 * (p h : ℤ)) * B (Sum.inr f) (Sum.inr h) := by
          simp [M7G2]
        rw [he1] at hd1
        rw [he2] at hd2
        have habs1 : |2 * (p f : ℤ) * (2 * (p g : ℤ)) * B (Sum.inr f) (Sum.inr g)| =
            8 * (p f : ℤ) * p g := by
          rw [abs_mul, hg, abs_of_nonneg (by positivity)]; ring
        have habs2 : |2 * (p f : ℤ) * (2 * (p h : ℤ)) * B (Sum.inr f) (Sum.inr h)| =
            8 * (p f : ℤ) * p h := by
          rw [abs_mul, hh, abs_of_nonneg (by positivity)]; ring
        replace hd1 : rowGcd (M7G2 B p Q) (Sum.inl (Sum.inr f)) ∣ 8 * (p f : ℤ) * p g := by
          rw [← habs1]; exact (dvd_abs _ _).2 hd1
        replace hd2 : rowGcd (M7G2 B p Q) (Sum.inl (Sum.inr f)) ∣ 8 * (p f : ℤ) * p h := by
          rw [← habs2]; exact (dvd_abs _ _).2 hd2
        have hph : (p h : ℤ) = p g + 1 := by exact_mod_cast hgh
        have e : 8 * (p f : ℤ) = 8 * (p f : ℤ) * p h - 8 * (p f : ℤ) * p g := by rw [hph]; ring
        rw [e]
        exact dvd_sub hd2 hd1
    obtain ⟨t, ht⟩ := hQ
    have e : 4 * (p f : ℤ) = 4 * (p f : ℤ) * Q - t * (8 * (p f : ℤ)) := by
      rw [ht]; push_cast; ring
    rw [e]
    exact dvd_sub hanc (dvd_mul_of_dvd_right h8 _)

end Gcds

/-- **Q6 with two shared triangles and no gadgets.** Under `RowHypM` (frozen rows pinned by an active
`± 4` entry or by two frozen–frozen `± 2` entries), `p` injective, `K* < p_f`, `K* < Q`, `Q ∉ range p`
and `Q` odd. -/
theorem gMutEquiv_M7G2_iff_M [Fintype α] [Fintype β] {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ}
    {p : β → ℕ} {Q Kst : ℕ} (hB : RowHypM B Kst p) (hB' : RowHypM B' Kst p) (hK : 2 ≤ Kst)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < p f) (hQ : Kst < Q) (hQp : ∀ f, p f ≠ Q)
    (hQo : Odd Q) :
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
        · have := (rowGcd_M7G2_actM (p := p) (Q := Q) hB a).2
          linarith
        · rw [rowGcd_M7G2_frozenM hB hQo] at e
          exact hQp f (by exact_mod_cast (by linarith : (p f : ℤ) = Q))
    have hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f) := by
      intro f
      obtain ⟨y, hy⟩ := hold (Sum.inr f)
      have e := hg (Sum.inl (Sum.inr f))
      rw [hy, rowGcd_M7G2_frozenM hB hQo] at e
      rcases y with a | f'
      · have := (rowGcd_M7G2_actM (p := p) (Q := Q) hB' a).2
        have := hbigZ f
        linarith
      · rw [rowGcd_M7G2_frozenM hB' hQo] at e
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

/-! ### `K*` is even, so the trimmed anchor scale is odd -/

lemma Kstar_even {K : Type*} [Fintype K] {E : Matrix K K ℤ} (hE : ∀ s t, Even (E s t)) :
    Even (Kstar E) := by
  unfold Kstar
  have hs : Even (Finset.univ.sup fun q : K × K => (E q.1 q.2).natAbs) := by
    apply Finset.sup_induction (p := Even)
    · exact Even.zero
    · intro a ha b hb
      rcases le_total a b with h | h
      · rw [sup_eq_right.2 h]; exact hb
      · rw [sup_eq_left.2 h]; exact ha
    · intro q _
      exact Int.natAbs_even.2 (hE q.1 q.2)
  rcases le_total 2 (Finset.univ.sup fun q : K × K => (E q.1 q.2).natAbs) with h | h
  · rw [max_eq_right h]; exact hs
  · rw [max_eq_left h]; exact even_two

/-! ### The mirrored instance for arbitrary normals -/

section Generic

/-- The data-row index `2 c.1 + c.2 ∈ {0, 1, 2, 3}`. -/
def dIdx (c : V4) : ℤ := 2 * c.1.val + c.2.val

/-- The constant frozen–frozen block: `2 · sign(idx c' − idx c)` between data rows, `0` elsewhere. -/
def FM (m : ℕ) : Matrix (Fr (Fin m × Bool) V4) (Fr (Fin m × Bool) V4) ℤ := fun f g =>
  match f, g with
  | Sum.inr c, Sum.inr c' => 2 * Int.sign (dIdx c' - dIdx c)
  | _, _ => 0

variable {m : ℕ}

@[simp] lemma FM_inr_inr (c c' : V4) :
    FM m (Sum.inr c) (Sum.inr c') = 2 * Int.sign (dIdx c' - dIdx c) := rfl

lemma FM_skew (f g : Fr (Fin m × Bool) V4) : FM m g f = -FM m f g := by
  rcases f with s | c <;> rcases g with s' | c'
  · rfl
  · rfl
  · rfl
  · show 2 * Int.sign (dIdx c - dIdx c') = -(2 * Int.sign (dIdx c' - dIdx c))
    rw [show dIdx c - dIdx c' = -(dIdx c' - dIdx c) by ring, Int.sign_neg]; ring

lemma FM_even (f g : Fr (Fin m × Bool) V4) : Even (FM m f g) := by
  rcases f with s | c <;> rcases g with s' | c'
  · exact Even.zero
  · exact Even.zero
  · exact Even.zero
  · exact ⟨Int.sign (dIdx c' - dIdx c), by show 2 * _ = _; ring⟩

/-- Every data row has two partners with consecutive indices and entries `± 2`. -/
lemma FM_partner (c : V4) : ∃ g h : V4,
    |FM m (Sum.inr c) (Sum.inr g)| = 2 ∧ |FM m (Sum.inr c) (Sum.inr h)| = 2 ∧
      2 * h.1.val + h.2.val = 2 * g.1.val + g.2.val + 1 := by
  obtain ⟨c1, c2⟩ := c
  fin_cases c1
  · refine ⟨(1, 0), (1, 1), ?_, ?_, rfl⟩ <;> fin_cases c2 <;> rw [FM_inr_inr] <;> decide
  · refine ⟨(0, 0), (0, 1), ?_, ?_, rfl⟩ <;> fin_cases c2 <;> rw [FM_inr_inr] <;> decide

variable (v : Fin m → V4 → ℤ)

/-- The mirrored matrices satisfy the row hypotheses with `K* = Kstar (Emat v)` and the scales `pTm`. -/
theorem rowHypM_DM (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) :
    RowHypM (DM (Emat v) d (FM m)) (Kstar (Emat v)) (pTm v) where
  skew := DM_skew (ehyp_Emat v hv).skew FM_skew d
  even := DM_even (ehyp_Emat v hv).even FM_even d
  act := DM_act (ehyp_Emat v hv) d
  fr f := by
    rcases f with s | c
    · left
      refine ⟨Sum.inl (s, false), ?_⟩
      show |mkRow s (s, false)| = 4
      simp [mkRow, sgn]
    · right
      obtain ⟨g, h, hg, hh, hgh⟩ := FM_partner (m := m) c
      refine ⟨Sum.inr g, Sum.inr h, hg, hh, ?_⟩
      simp only [pTm, idxFrm]
      have : 2 * h.1.val + h.2.val = 2 * g.1.val + g.2.val + 1 := by exact_mod_cast hgh
      omega

lemma QTm_odd (hv : FrameHyp m v) : Odd (QTm v) := by
  obtain ⟨r, hr⟩ := Kstar_even (ehyp_Emat v hv).even
  exact ⟨r + (2 * m + 4), by unfold QTm; omega⟩

/-- The final index type: two copies of the main component, the frozen indices, the anchors. -/
abbrev I7M (m : ℕ) := ((Kp (Fin m × Bool) ⊕ Kp (Fin m × Bool)) ⊕ Fr (Fin m × Bool) V4) ⊕ Anc

/-- Instance search for these nested sums exceeds the default `synthInstance.maxSize`, so the
instance is given directly. -/
instance instDecidableEqI7M (m : ℕ) : DecidableEq (I7M m) := instDecidableEqSum

/-- The size of the mirrored quiver for `m` normals (the literal arithmetic expression of `eMg`'s type):
main component, mirror, frozen indices, anchors. -/
def NMof (m : ℕ) : ℕ := ((m * 2 * 2 + m * 2 * 2) + (m * 2 + 2 * 2)) + 2 * 3

/-- **The size**: `10 m + 10`. -/
theorem NMof_eq (m : ℕ) : NMof m = 10 * m + 10 := by unfold NMof; ring

/-- The numbering `I7M m ≃ Fin (NMof m)` (computable, `O(1)` arithmetic). -/
def eMg (m : ℕ) : I7M m ≃ Fin (NMof m) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr ((Equiv.sumCongr (eKpTm m) (eKpTm m)).trans finSumFinEquiv)
      (eFrTm m)).trans finSumFinEquiv)
    eAnc).trans finSumFinEquiv

/-- The mirrored quiver for the normals `v` with data rows `d` (computable). -/
def quiverOfMm (d : V4 → Fin m × Bool → ℤ) : Mat (NMof m) :=
  Matrix.reindex (eMg m) (eMg m) (M7G2 (DM (Emat v) d (FM m)) (pTm v) (QTm v))

theorem quiverOfMm_skew (hv : FrameHyp m v) (d : V4 → Fin m × Bool → ℤ) :
    IsSkew (quiverOfMm v d) := by
  intro i j
  have h := (rowHypM_DM v hv d).skew
  simp only [quiverOfMm, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact attach2_skew (scale_skew h (pTm v)) _ _ _ _

/-- The row-orbit relation is mutation equivalence of the mirrored quivers. -/
theorem rowOrbit_iff_mutEquivMm (hv : FrameHyp m v) (X Y : V4 → Fin m × Bool → ℤ) :
    RowOrbit (Dof (Emat v)) X Y ↔ MutEquiv (quiverOfMm v X) (quiverOfMm v Y) := by
  rw [quiverOfMm, quiverOfMm, mutEquiv_reindex_iff,
    gMutEquiv_M7G2_iff_M (rowHypM_DM v hv X) (rowHypM_DM v hv Y) (le_max_left _ _)
      (pTm_injective v) (pTm_big v) (QTm_gt v) (pTm_ne_QTm v) (QTm_odd v hv),
    mutEquivFixG_DM_iff (ehyp_Emat v hv)]

/-- **Membership in the reflection monoid as mutation equivalence of the mirrored quivers.** -/
theorem refl_iff_mutEquivMm (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1)
    (h2 : L' * L = 1) :
    (∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L) ↔
      MutEquiv (quiverOfMm v fun a => fRow v (Pi.single a 1))
        (quiverOfMm v fun a => fRow v (L *ᵥ Pi.single a 1)) := by
  rw [← frame_iff v hv L L' h1 h2, Dmat_eq_Dof v hv]
  exact rowOrbit_iff_mutEquivMm v hv _ _

end Generic

/-! ### The mirrored instance of a presentation (with the paddings as `t₀, s₀`) -/

section T1

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- The size of the mirrored instance. -/
def NM : ℕ := NMof (mTP rels)

/-- The mirrored quiver of the presentation with data rows `d` (computable). -/
def quiverOfM (d : V4 → KTP rels → ℤ) : Mat (NM rels) := quiverOfMm (ρ.vTP rels) d

theorem quiverOfM_skew (d : V4 → KTP rels → ℤ) : IsSkew (quiverOfM ρ rels d) :=
  quiverOfMm_skew _ (ρ.frameHyp_vTP rels) d

/-- **Tang's reduction with mirrored components** (no gadgets, two shared triangles, the paddings as
`t₀, s₀`), for the presentation `rels` on `k + 1` generators and any letter representation `ρ`. -/
theorem isTrivial_iff_mutEquivM (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfM ρ rels (XTP ρ rels)) (quiverOfM ρ rels (YTP ρ rels u)) := by
  rw [ρ.isTrivial_iff_reflP rels u]
  exact refl_iff_mutEquivMm (ρ.vTP rels) (ρ.frameHyp_vTP rels) _ _
    (ρ.LTP_mul_inv rels u) (ρ.LTP_inv_mul rels u)

/-- **The size**: `10 · mTP + 10`. -/
theorem NM_eq : NM rels = 10 * mTP rels + 10 := NMof_eq _

/-- **The size** for `K = k + 1` generators and `r` relators: `10 (2K + 2)(r + 1) + 10`. -/
theorem NM_eq' : NM rels = 10 * ((2 * (k + 1) + 2) * (rels.length + 1)) + 10 := by
  rw [NM_eq, mTP_eq]

end T1

/-- The mirrored reduction with the T1-adapted parabolic letters `repNP`. -/
theorem isTrivial_iff_mutEquivMN {k : ℕ} (rels : List (WordProblem.Word (k + 1)))
    (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfM (repNP k) rels (XTP (repNP k) rels))
        (quiverOfM (repNP k) rels (YTP (repNP k) rels u)) :=
  isTrivial_iff_mutEquivM (repNP k) rels u

/-! ### Sizes -/

/-- `⟨a | ⟩` (`K = 1`, `r = 0`): `50` vertices (trimmed gadget-based `186`). -/
example : NM ([] : List (WordProblem.Word 1)) = 50 := rfl

/-- `ℤ²` (`K = 2`, `r = 1`): `130` vertices (trimmed gadget-based `490`). -/
example : NM z2Rels = 130 := rfl

/-- `S₃ = ⟨a, b | a², b², (ab)³⟩` (`K = 2`, `r = 3`): `250` vertices (trimmed gadget-based `946`). -/
example : NM s3Rels = 250 := rfl

/- `(50, 130, 250)` -/
#eval (NM ([] : List (WordProblem.Word 1)), NM z2Rels, NM s3Rels)

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsM45.lean`, 2026-11-30): `gMutEquiv_M7G2_iff_M`, `rowHypM_DM`, `Kstar_even`,
`eMg`, `quiverOfMm`, `quiverOfMm_skew`, `rowOrbit_iff_mutEquivMm`, `refl_iff_mutEquivMm`, `quiverOfM`,
`quiverOfM_skew`, `isTrivial_iff_mutEquivM`, `isTrivial_iff_mutEquivMN` depend on
[propext, Classical.choice, Quot.sound]; `NM_eq`, `NM_eq'` on [propext, Quot.sound]; `NMof_eq` on [propext].
Smoke test (`lean/scratch-M/SmokeM1.lean`): row 0 of `quiverOf M (repNP 0) [] (XTP _ _)` (`N = 50`) is
`0,0,0,0,1798,−1798,1800,−1800,…` on the original copy (as `quiverOfT`), `0` on the mirror copy (indices
16–31), `−18088` at the marker 32 (`2 p_f · 4`, `p_f = 2261`); `K* = 2248` (even), `QTm = 2273` (odd).
-/
