import QuiverMutation.Tang.MembershipNP
import QuiverMutation.Tang.InstanceS2

/-!
# The trimmed instance: trims T1 + T2 (size reduction, milestone 5)

`docs/size-reduction/TRIM.md`, §T1, §T2 and the Lean plan (`InstanceT`, part 2). Slim gadgets, two
shared anchor triangles (`Tang/InstanceS2.lean`, numbering `eTTg`, `NTTof m = 38 m + 34`) and the
paddings as `t₀, s₀` (`Tang/WordsNP.lean`, `mTP = (2K + 2)(r + 1)`):

* generic in the normals `v : Fin m → V4 → ℤ`: the frozen scales `pTm v` and the anchor scale
  `QTm v` (as `pT`, `QT`), the computable quiver `quiverOfTm v hm d : Mat (NTTof m)`,
  `quiverOfTm_skew`, and `refl_iff_mutEquivTm`: `L` is a product of the reflections `refl (v i)`
  iff the source and target quivers are mutation equivalent (`frame_iff` + the generic Q6 of
  `Tang/Q6Shared.lean` with `Kst = K*`);
* for a presentation `rels : List (Word (k+1))` on `K = k + 1` generators and **any letter
  representation** `ρ : LetterRep k`: `quiverOfT ρ rels d : Mat (NTT rels)` and
  **`isTrivial_iff_mutEquivT`**: `u = 1` in the presented group iff `quiverOfT ρ rels (XTP ρ rels)`
  and `quiverOfT ρ rels (YTP ρ rels u)` are mutation equivalent; with the T1-adapted parabolic
  letters `repNP k` (every `a_j ↦ gmatH j`) this is `isTrivial_iff_mutEquivTN`;
* **sizes**: `NTT_eq : NTT rels = 38 · mTP rels + 34`, `NTT_eq' : NTT rels = 38 (2K + 2)(r + 1) + 34`;
  `⟨a | ⟩` `186`, `ℤ² = ⟨a, b | [a, b]⟩` `490`, `S₃` `946`.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### The trimmed instance for arbitrary normals -/

section Generic

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- An injective numbering of the frozen indices, with values `< 2 m + 4` (as `idxFr`). -/
def idxFrm : Fr (Fin m × Bool) V4 → ℕ
  | Sum.inl s => 2 * s.1.val + s.2.toNat
  | Sum.inr c => 2 * m + 2 * c.1.val + c.2.val

lemma idxFrm_lt (f : Fr (Fin m × Bool) V4) : idxFrm f < 2 * m + 4 := by
  rcases f with ⟨i, b⟩ | ⟨a, c⟩
  · have := i.2; have := Bool.toNat_le b; simp only [idxFrm]; omega
  · have := a.2; have := c.2; simp only [idxFrm]; omega

lemma idxFrm_injective : Function.Injective (idxFrm (m := m)) := by
  intro f g h
  rcases f with ⟨i, b⟩ | ⟨a, c⟩ <;> rcases g with ⟨i', b'⟩ | ⟨a', c'⟩ <;> simp only [idxFrm] at h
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

/-- The frozen scales `p_f = K* + (2m + 4) + 1 + idx f` (as `pT`). -/
def pTm : Fr (Fin m × Bool) V4 → ℕ := fun f => (Kstar (Emat v) + (2 * m + 4) + 1) + idxFrm f

/-- The anchor scale, just above the range of the frozen scales (as `QT`). -/
def QTm : ℕ := Kstar (Emat v) + 2 * (2 * m + 4) + 1

lemma pTm_injective : Function.Injective (pTm v) := by
  intro f g h
  simp only [pTm] at h
  exact idxFrm_injective (by omega)

lemma pTm_big (f : Fr (Fin m × Bool) V4) : Kstar (Emat v) < pTm v f := by
  simp only [pTm]; omega

lemma QTm_gt : Kstar (Emat v) < QTm v := by unfold QTm; omega

lemma pTm_ne_QTm (f : Fr (Fin m × Bool) V4) : pTm v f ≠ QTm v := by
  have := idxFrm_lt f
  simp only [pTm, QTm]
  omega

/-- The trimmed quiver for the normals `v` with data rows `d` (computable). -/
def quiverOfTm (hm : 0 < m) (d : V4 → Fin m × Bool → ℤ) : Mat (NTTof m) :=
  Matrix.reindex (eTTg m) (eTTg m) (M7S2 (slimG m hm) (Emat v) (pTm v) (QTm v) d)

theorem quiverOfTm_skew (hv : FrameHyp m v) (hm : 0 < m) (d : V4 → Fin m × Bool → ℤ) :
    IsSkew (quiverOfTm v hm d) := by
  intro i j
  have hE := ehyp_Emat v hv
  have h6 : GIsSkew (M6S (slimG m hm) (Emat v) d) := fun x y => M6_skew hE.skew d _ _
  simp only [quiverOfTm, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact attach2_skew (scale_skew h6 (pTm v)) _ _ _ _

/-- **Membership in the reflection monoid as mutation equivalence of the trimmed quivers.** -/
theorem refl_iff_mutEquivTm (hv : FrameHyp m v) (hm : 0 < m) (L L' : Matrix V4 V4 ℤ)
    (h1 : L * L' = 1) (h2 : L' * L = 1) :
    (∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L) ↔
      MutEquiv (quiverOfTm v hm fun a => fRow v (Pi.single a 1))
        (quiverOfTm v hm fun a => fRow v (L *ᵥ Pi.single a 1)) := by
  rw [← frame_iff v hv L L' h1 h2, Dmat_eq_Dof v hv]
  exact rowOrbit_iff_mutEquivS2_Kstar (slimG m hm) (ehyp_Emat v hv) (pTm_injective v) (pTm_big v)
    (QTm_gt v) (pTm_ne_QTm v) (eTTg m) _ _

end Generic

/-! ### The trimmed instance of a presentation (T1 + T2) -/

section T1

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- Column index type of the row-orbit instance. -/
abbrev KTP := Fin (mTP rels) × Bool

/-- Source rows `X a = f(e_a)`. -/
def XTP : V4 → KTP rels → ℤ := fun a => fRow (ρ.vTP rels) (Pi.single a 1)

/-- Target rows `Y a = f(L e_a)` with `L = ρ.LTP rels u`. -/
def YTP (u : WordProblem.Word (k + 1)) : V4 → KTP rels → ℤ :=
  fun a => fRow (ρ.vTP rels) (ρ.LTP rels u *ᵥ Pi.single a 1)

/-- The size of the trimmed instance. -/
def NTT : ℕ := NTTof (mTP rels)

lemma mTP_pos : 0 < mTP rels := by have := mTP_ge rels; omega

/-- The trimmed quiver of the presentation with data rows `d` (computable). -/
def quiverOfT (d : V4 → KTP rels → ℤ) : Mat (NTT rels) :=
  quiverOfTm (ρ.vTP rels) (mTP_pos rels) d

theorem quiverOfT_skew (d : V4 → KTP rels → ℤ) : IsSkew (quiverOfT ρ rels d) :=
  quiverOfTm_skew _ (ρ.frameHyp_vTP rels) _ d

/-- **Tang's reduction with slim gadgets, two shared triangles and the paddings as `t₀, s₀`**,
for the presentation `rels` on `k + 1` generators and any letter representation `ρ`. -/
theorem isTrivial_iff_mutEquivT (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfT ρ rels (XTP ρ rels)) (quiverOfT ρ rels (YTP ρ rels u)) := by
  rw [ρ.isTrivial_iff_reflP rels u]
  exact refl_iff_mutEquivTm (ρ.vTP rels) (ρ.frameHyp_vTP rels) (mTP_pos rels) _ _
    (ρ.LTP_mul_inv rels u) (ρ.LTP_inv_mul rels u)

/-- **The size**: `38 · mTP + 34`. -/
theorem NTT_eq : NTT rels = 38 * mTP rels + 34 := NTTof_eq _

/-- **The size** for `K = k + 1` generators and `r` relators: `38 (2K + 2)(r + 1) + 34`. -/
theorem NTT_eq' : NTT rels = 38 * ((2 * (k + 1) + 2) * (rels.length + 1)) + 34 := by
  rw [NTT_eq, mTP_eq]

end T1

/-- The trimmed reduction with the T1-adapted parabolic letters `repNP` (every substituted
generator `a_j` maps to `gmatH j`). -/
theorem isTrivial_iff_mutEquivTN {k : ℕ} (rels : List (WordProblem.Word (k + 1)))
    (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfT (repNP k) rels (XTP (repNP k) rels))
        (quiverOfT (repNP k) rels (YTP (repNP k) rels u)) :=
  isTrivial_iff_mutEquivT (repNP k) rels u

/-! ### Sizes -/

/-- `ℤ² = ⟨a, b | [a, b]⟩`. -/
def z2Rels : List (WordProblem.Word 2) := [[(0, true), (1, true), (0, false), (1, false)]]

/-- `⟨a | ⟩` (`K = 1`, `r = 0`): `186` vertices (T2 only `262`, slim `352`). -/
example : NTT ([] : List (WordProblem.Word 1)) = 186 := rfl

/-- `ℤ²` (`K = 2`, `r = 1`): `490` vertices (T2 only `642`, slim `852`). -/
example : NTT z2Rels = 490 := rfl

/-- `S₃ = ⟨a, b | a², b², (ab)³⟩` (`K = 2`, `r = 3`): `946` vertices (T2 only `1250`, slim `1652`). -/
example : NTT s3Rels = 946 := rfl

/- `(186, 490, 946)` -/
#eval (NTT ([] : List (WordProblem.Word 1)), NTT z2Rels, NTT s3Rels)
/- `(262, 642, 1250)` (T2 only, for comparison) -/
#eval (NTS2 ([] : List (WordProblem.Word 1)), NTS2 z2Rels, NTS2 s3Rels)

end Tang

/-
Axiom check (`lean/scratch-BL/AxiomsT.lean`, 2026-11-30): `refl_iff_mutEquivTm`, `quiverOfT`, `quiverOfT_skew`, `isTrivial_iff_mutEquivT`,
`isTrivial_iff_mutEquivTN` (and `NTT_eq`, `NTT_eq'` on [propext, Quot.sound]) depend on
[propext, Classical.choice, Quot.sound].
-/

/-
Smoke test (`lean/scratch-BL/AxiomsT.lean`, 2026-11-30), `rels = ([] : List (Word 1))`, `NTT = 186`,
`ρ = repNP 0`: normals `vec 1, vec gmatH (−1), vec (gmatH 0 · gmatH (−2)), vec gmatH (−2)⁻¹`; row `0`
of `quiverOfT _ _ (XTP _ _)` is `0, 0, 0, 0, 1798, −1798, 1800, −1800, …`; anchors are the last 6
indices (`180 + i`, `183 + i`): `4 Q = 9092` from `180` to `181`, `−9092` from `180` to `182`.
Letters of a two-generator presentation under `repNP 1`: `a ↦ !![1,0;4,1]`, `t ↦ !![9,−16;4,−7]`.
-/
