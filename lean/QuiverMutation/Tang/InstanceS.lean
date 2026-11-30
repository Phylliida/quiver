import QuiverMutation.Tang.SlimLift
import QuiverMutation.Tang.InstanceIff

/-!
# The slim instance of the reduction for a presentation (size reduction, milestone S-A5)

`docs/size-reduction/BLUEPRINT-S.md`, §2.3 (`Tang/InstanceS.lean`) and §2.5.

The instance of `Tang/Instance.lean` with the slim gadget set of reduction (A): one gadget per
marker–data pair `(s, c)` and one per unordered data–data pair, instead of one per ordered pair of
frozen indices. Everything is first defined for an arbitrary number `m` of normals, so that an
exporter can reuse it by `rfl`.

* `PG m = ((Fin m × Bool) × V4) ⊕ Fin 6`, `dPair` (the six unordered pairs of data rows), `endsG`,
  `slimG m : SlimData (Fin m × Bool) V4 (PG m)`.
* The explicit computable numbering `eTSg m : I7S (Fin m × Bool) V4 (PG m) ≃ Fin (NTSof m)`, from
  `finSumFinEquiv`, `finProdFinEquiv` and `finTwoEquiv.symm` only; `NTSof_eq : NTSof m = 50 m + 52`.
* For a presentation `rels`: `slimT rels`, `NTS rels = NTSof (mT rels)`, the computable
  `quiverOfS rels d : Mat (NTS rels)`, `quiverOfS_skew`, and
  **`isTrivial_iff_mutEquivS`**: `u = 1` in the presented group iff
  `quiverOfS rels (XT rels)` and `quiverOfS rels (YT rels u)` are mutation equivalent.
* Sizes: `NTS [] = 352` for `⟨a | ⟩` (old `NT = 1160`) and `NTS = 1652` for a 2-generator,
  3-relator presentation such as `S₃ = ⟨a, b | a², b², (ab)³⟩` (old `NT = 19100`).
-/

namespace Tang

open QuiverMutation Matrix

/-! ### The slim gadget set for `m` normals -/

/-- Slim gadget pairs: marker–data pairs `(s, c)` and the six unordered data–data pairs. -/
abbrev PG (m : ℕ) := ((Fin m × Bool) × V4) ⊕ Fin 6

/-- The six unordered pairs of distinct data rows. -/
def dPair : Fin 6 → V4 × V4 :=
  ![((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1)),
    ((0, 1), (1, 0)), ((0, 1), (1, 1)), ((1, 0), (1, 1))]

lemma dPair_injective : Function.Injective dPair := by decide

lemma dPair_ne (j : Fin 6) : (dPair j).1 ≠ (dPair j).2 := by fin_cases j <;> decide

lemma dPair_cover : ∀ c c' : V4, c ≠ c' → ∃ j, dPair j = (c, c') ∨ dPair j = (c', c) := by decide

/-- The ends of a slim pair: the gadget of `(s, c)` joins marker `s` (first) and data row `c`. -/
def endsG (m : ℕ) : PG m → Fr (Fin m × Bool) V4 × Fr (Fin m × Bool) V4
  | Sum.inl q => (Sum.inl q.1, Sum.inr q.2)
  | Sum.inr j => (Sum.inr (dPair j).1, Sum.inr (dPair j).2)

/-- The slim gadget set for `m > 0` normals. -/
def slimG (m : ℕ) (hm : 0 < m) : SlimData (Fin m × Bool) V4 (PG m) where
  ends := endsG m
  inj := by
    rintro (⟨s, c⟩ | j) (⟨s', c'⟩ | j') h <;>
      simp only [endsG, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
    · rw [h.1, h.2]
    · rw [dPair_injective (Prod.ext h.1 h.2)]
  ne := by
    rintro (⟨s, c⟩ | j)
    · simp [endsG]
    · simpa [endsG] using dPair_ne j
  cover := by
    rintro (s | c) (s' | c') hne hl
    · exact absurd ⟨rfl, rfl⟩ hl
    · exact ⟨Sum.inl (s, c'), Or.inl rfl⟩
    · exact ⟨Sum.inl (s', c), Or.inr rfl⟩
    · obtain ⟨j, hj⟩ := dPair_cover c c' (fun h => hne (by rw [h]))
      refine ⟨Sum.inr j, ?_⟩
      rcases hj with hj | hj
      · left; simp [endsG, hj]
      · right; simp [endsG, hj]
  touch := by
    rintro (s | c)
    · exact ⟨Sum.inl (s, (0, 0)), Or.inl rfl⟩
    · exact ⟨Sum.inl ((⟨0, hm⟩, false), c), Or.inr rfl⟩

/-! ### The explicit numbering of `I7S`, with `m` as an argument -/

section Numbering

variable (m : ℕ)

/-- `Fin m × Bool ≃ Fin (m·2)` (as `eKT`). -/
def eKTm : Fin m × Bool ≃ Fin (m * 2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

/-- Frozen indices (as `eFrT`). -/
def eFrTm : Fr (Fin m × Bool) V4 ≃ Fin (m * 2 + 2 * 2) :=
  (Equiv.sumCongr (eKTm m) eV4T).trans finSumFinEquiv

/-- Main-component indices (as `eKpT`). -/
def eKpTm : Kp (Fin m × Bool) ≃ Fin (m * 2 * 2) :=
  (Equiv.prodCongr (eKTm m) finTwoEquiv.symm).trans finProdFinEquiv

/-- Slim pairs. -/
def ePGm : PG m ≃ Fin (m * 2 * (2 * 2) + 6) :=
  (Equiv.sumCongr ((Equiv.prodCongr (eKTm m) eV4T).trans finProdFinEquiv) (Equiv.refl _)).trans
    finSumFinEquiv

/-- Slim gadget vertices. -/
def eGadSm : GadS (PG m) ≃ Fin ((m * 2 * (2 * 2) + 6) * 4) :=
  (Equiv.prodCongr (ePGm m) (Equiv.refl _)).trans finProdFinEquiv

/-- Triangle vertices (as `eTriT`). -/
def eTriTm : Tri (Fr (Fin m × Bool) V4) ≃ Fin ((m * 2 + 2 * 2) * (2 * 3)) :=
  (Equiv.prodCongr (eFrTm m)
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)).trans finProdFinEquiv

/-- The size of the slim quiver for `m` normals (the literal arithmetic expression of `eTSg`'s
type): main component, slim gadgets, frozen indices, triangles. -/
def NTSof : ℕ :=
  ((m * 2 * 2 + (m * 2 * (2 * 2) + 6) * 4) + (m * 2 + 2 * 2)) + (m * 2 + 2 * 2) * (2 * 3)

/-- **The size of the slim quiver**: `50 m + 52` (instead of `≈ 16 m²`). -/
theorem NTSof_eq : NTSof m = 50 * m + 52 := by unfold NTSof; ring

/-- The numbering `I7S (Fin m × Bool) V4 (PG m) ≃ Fin (NTSof m)` (computable, `O(1)` arithmetic). -/
def eTSg : I7S (Fin m × Bool) V4 (PG m) ≃ Fin (NTSof m) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr ((Equiv.sumCongr (eKpTm m) (eGadSm m)).trans finSumFinEquiv)
      (eFrTm m)).trans finSumFinEquiv)
    (eTriTm m)).trans finSumFinEquiv

end Numbering

/-! ### The instance of a presentation -/

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- The slim pairs of the instance. -/
abbrev PT := PG (mT rels)

/-- The slim gadget set of the instance. -/
def slimT : SlimData (KT rels) V4 (PT rels) := slimG (mT rels) (by have := mT_ge rels; omega)

/-- The size of the slim quiver of the instance. -/
def NTS : ℕ := NTSof (mT rels)

theorem NTS_eq : NTS rels = 50 * mT rels + 52 := NTSof_eq _

/-- The numbering of the slim instance. -/
def eTS : I7S (KT rels) V4 (PT rels) ≃ Fin (NTS rels) := eTSg (mT rels)

/-- The slim quiver of the instance with data rows `d` (computable). -/
def quiverOfS (d : V4 → KT rels → ℤ) : Mat (NTS rels) :=
  Matrix.reindex (eTS rels) (eTS rels) (M7S (slimT rels) (ET rels) (pT rels) d)

theorem quiverOfS_skew (d : V4 → KT rels → ℤ) : IsSkew (quiverOfS rels d) := by
  intro i j
  have hE := ehyp_Emat (vT rels) (frameHyp_vT rels)
  have h6 : GIsSkew (M6S (slimT rels) (ET rels) d) := fun x y => M6_skew hE.skew d _ _
  simp only [quiverOfS, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact attach_skew (scale_skew h6 (pT rels)) (GwG (pT rels)) _ _

/-- **Tang's reduction with slim gadgets** for the presentation `rels`. -/
theorem isTrivial_iff_mutEquivS (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfS rels (XT rels)) (quiverOfS rels (YT rels u)) := by
  have hv := frameHyp_vT rels
  have hf := frame_iff (vT rels) hv (LT rels u) (Lam (adj2 (wmat (commW u))) 1)
    (LT_mul_inv rels u) (LT_inv_mul rels u)
  have hr := rowOrbit_iff_mutEquivS (slimT rels) (ehyp_Emat (vT rels) hv) (phyp_pT rels)
    (eTS rels) (XT rels) (YT rels u)
  rw [isTrivial_iff_refl rels u, ← hf, Dmat_eq_Dof (vT rels) hv]
  exact hr

/-! ### Sizes against the full instance -/

/-- `⟨a | ⟩`: `NTS = 352` (old `NT = 1160`). -/
example : NTS ([] : List (WordProblem.Word 1)) = 352 ∧ NT ([] : List (WordProblem.Word 1)) = 1160 :=
  ⟨rfl, rfl⟩

/-- `S₃ = ⟨a, b | a², b², (ab)³⟩`. -/
def s3Rels : List (WordProblem.Word 2) :=
  [[(0, true), (0, true)], [(1, true), (1, true)],
   [(0, true), (1, true), (0, true), (1, true), (0, true), (1, true)]]

/-- `S₃`: `NTS = 1652` (old `NT = 19100`). -/
example : NTS s3Rels = 1652 ∧ NT s3Rels = 19100 := ⟨rfl, rfl⟩

/- `(352, 1160)` -/
#eval (NTS ([] : List (WordProblem.Word 1)), NT ([] : List (WordProblem.Word 1)))
/- `(1652, 19100)` -/
#eval (NTS s3Rels, NT s3Rels)

end Tang

/-
Smoke test (`lean/scratch-SA/SmokeA5.lean`, `SmokeA5b.lean`, 2026-11-30; each well under a second),
for `rels = ([] : List (Word 1))`, `NTS = 352`:
* main block, same numbering as `quiverOf` on the first `4 mT = 24` indices:
  `quiverOfS _ (XT _) 0 4 = 8198 = quiverOf _ (XT _) 0 4`, `quiverOfS _ (XT _) 4 0 = -8198`;
* first slim gadget vertex `24` (pair (marker `(0,false)`, data `(0,0)`), vertex `0`):
  entry `2` to vertex `25` (`gadP 0 1`), `-41060 = -2 · 2 p_f` to the marker `240`
  (`p_f = 10265`), `0` to the data row `252` (`gadQg 0 = 0`) and to the unattached marker `241`;
  `41060` from `240` to `24` (skew).

Axiom check (`lean/scratch-SA/AxiomsA5.lean`, 2026-11-30): `slimG`, `eTSg`, `quiverOfS`,
`quiverOfS_skew`, `isTrivial_iff_mutEquivS` depend on [propext, Classical.choice, Quot.sound];
`NTSof_eq` on [propext].
-/
