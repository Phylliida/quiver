import QuiverMutation.Exec.Export
import QuiverMutation.Tang.InstanceS

/-!
# A verified fast exporter for the slim quivers (size reduction, milestone S-A6)

`docs/size-reduction/BLUEPRINT-S.md`, §5.2 ("Exporter (S-A6)").

The slim quiver `Tang.quiverOfS rels d` (`Tang/InstanceS.lean`, `N = 50 mT + 52`) has the same
main component, frozen indices and triangles as `Tang.quiverOf rels d` and only the gadgets of slim
pairs.
This file gives its entries fast and dumps it sparsely, reusing `Export.lean`:
* the cached arguments `E`, `p`, `d` of `prep` (`PrepS` only adds `0 < m`), and `prep`'s equations
  `ET_eq`, `KF_eq`, `pT_eq`, `dF_eq` (`prepS_M7S`);
* the candidate columns of the full matrix, **through the embedding** `emb7 : I7S ↪ I7`:
  `M7S_apply_emb7` says that the slim matrix is the principal submatrix of `M7` on the image of
  `emb7`, so `candS x = (cand (emb7 x)).filterMap unembS` contains every nonzero column of row `x`
  (`mem_candS_of_ne`, from the committed `mem_cand_of_ne`);
* `rowGS`, `dumpGS`, `mem_dumpGS` (as `rowG`, `dumpG`, `mem_dumpG`, with `eTSg`, `NTSof`);
* `fastEntryS_eq`, **`mem_dumpS`** (soundness and completeness), `mem_dumpBS`, `mem_dumpXS` for the
  source `quiverOfS rels (XT rels)` and the target `quiverOfS rels (YT rels u)`.

The executable `group2quiverS` (`Exec/Group2QuiverS.lean`) streams `PrepS.row` for the rows
`0, …, N-1`, i.e. exactly `dumpBS rels` / `dumpXS rels u` (`PrepS.dump_eq_rows`).
-/

namespace Exec

open WordProblem Tang QuiverMutation Matrix

/-! ## 1. The slim indices inside the full ones (generic in `m`) -/

section Generic

variable (m : ℕ)

/-- The index type of the slim final quiver. -/
abbrev IxS := I7S (Fin m × Bool) V4 (PG m)

/-- The slim pair with the given ends, if any (partial inverse of `endsG`). -/
def slimIdx : Fr (Fin m × Bool) V4 × Fr (Fin m × Bool) V4 → Option (PG m)
  | (Sum.inl s, Sum.inr c) => some (Sum.inl (s, c))
  | (Sum.inr c, Sum.inr c') => ((List.finRange 6).find? fun j => dPair j = (c, c')).map Sum.inr
  | _ => none

theorem slimIdx_endsG (q : PG m) : slimIdx m (endsG m q) = some q := by
  rcases q with ⟨s, c⟩ | j
  · rfl
  · fin_cases j <;> rfl

/-- Partial inverse of the embedding `emb7`. -/
def unembS : Ix m → Option (IxS m)
  | Sum.inl (Sum.inl (Sum.inl a)) => some (Sum.inl (Sum.inl (Sum.inl a)))
  | Sum.inl (Sum.inl (Sum.inr g)) =>
      (slimIdx m g.1).map fun q => Sum.inl (Sum.inl (Sum.inr (q, g.2)))
  | Sum.inl (Sum.inr f) => some (Sum.inl (Sum.inr f))
  | Sum.inr t => some (Sum.inr t)

variable (hm : 0 < m)

/-- The slim final indices inside the full ones. -/
def emb7 : IxS m ↪ Ix m := (embS (slimG m hm)).sumMap (Function.Embedding.refl _)

theorem unembS_emb7 (y : IxS m) : unembS m (emb7 m hm y) = some y := by
  rcases y with ((a | ⟨q, i⟩) | f) | t
  · rfl
  · show (slimIdx m (endsG m q)).map _ = _
    rw [slimIdx_endsG]
    rfl
  · rfl
  · rfl

/-- **The slim matrix is the principal submatrix of `M7` on the image of `emb7`.** -/
theorem M7S_apply_emb7 (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (p : Fr (Fin m × Bool) V4 → ℕ)
    (d : V4 → Fin m × Bool → ℤ) (x y : IxS m) :
    M7S (slimG m hm) E p d x y = M7 E p d (emb7 m hm x) (emb7 m hm y) := by
  rw [M7_eq_M7G]
  rcases x with (x | f) | t <;> rcases y with (y | f') | t' <;> rfl

/-- **Candidate columns** of row `x` of the slim matrix: the slim preimages of the candidates of
the full matrix. -/
def candS (x : IxS m) : List (IxS m) := (cand m (emb7 m hm x)).filterMap (unembS m)

/-- **Completeness of the candidates**: a nonzero entry `M7S … x y` has `y ∈ candS m hm x`, for all
`E`, `p`, `d`. -/
theorem mem_candS_of_ne {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    {p : Fr (Fin m × Bool) V4 → ℕ} {d : V4 → Fin m × Bool → ℤ} {x y : IxS m}
    (h : M7S (slimG m hm) E p d x y ≠ 0) : y ∈ candS m hm x := by
  rw [M7S_apply_emb7] at h
  exact List.mem_filterMap.2 ⟨emb7 m hm y, mem_cand_of_ne m h, unembS_emb7 m hm y⟩

/-! ### Rows and the sparse dump -/

/-- Row `i` of `reindex (eTSg m) (eTSg m) (M7S (slimG m hm) E p d)`: the triples `(i, j, b)` with
`i < j` and `b ≠ 0`, sorted by `j`. Only the candidate columns of row `i` are evaluated. -/
def rowGS (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (p : Fr (Fin m × Bool) V4 → ℕ)
    (d : V4 → Fin m × Bool → ℤ) (i : ℕ) : List (ℕ × ℕ × ℤ) :=
  if h : i < NTSof m then
    let x := (eTSg m).symm ⟨i, h⟩
    ((candS m hm x).filterMap fun y =>
      let j := (eTSg m y).val
      if i < j then
        let b := M7S (slimG m hm) E p d x y
        if b ≠ 0 then some (i, j, b) else none
      else none).mergeSort fun e f => e.2.1 ≤ f.2.1
  else []

theorem mem_rowGS {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} {p : Fr (Fin m × Bool) V4 → ℕ}
    {d : V4 → Fin m × Bool → ℤ} {i i' j : ℕ} {b : ℤ} :
    (i', j, b) ∈ rowGS m hm E p d i ↔ i' = i ∧ ∃ (hi : i < NTSof m) (hj : j < NTSof m),
      i < j ∧ M7S (slimG m hm) E p d ((eTSg m).symm ⟨i, hi⟩) ((eTSg m).symm ⟨j, hj⟩) = b ∧
        b ≠ 0 := by
  unfold rowGS
  split_ifs with hi
  · rw [List.mem_mergeSort, List.mem_filterMap]
    constructor
    · rintro ⟨y, -, hy⟩
      dsimp only at hy
      split_ifs at hy with h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      refine ⟨rfl, hi, (eTSg m y).2, h1, ?_, h2⟩
      simp only [Fin.eta, Equiv.symm_apply_apply]
    · rintro ⟨rfl, hi', hj, hij, hb, hb0⟩
      have hy : M7S (slimG m hm) E p d ((eTSg m).symm ⟨i', hi⟩) ((eTSg m).symm ⟨j, hj⟩) ≠ 0 :=
        hb ▸ hb0
      refine ⟨(eTSg m).symm ⟨j, hj⟩, mem_candS_of_ne m hm hy, ?_⟩
      simp only [Equiv.apply_symm_apply, hij, if_true, hb, ne_eq, hb0, not_false_eq_true]
  · simp only [List.not_mem_nil, false_iff, not_and, not_exists]
    intro _ h'
    exact absurd h' hi

/-- The sparse dump, row by row. -/
def dumpGS (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (p : Fr (Fin m × Bool) V4 → ℕ)
    (d : V4 → Fin m × Bool → ℤ) : List (ℕ × ℕ × ℤ) :=
  (List.range (NTSof m)).flatMap (rowGS m hm E p d)

theorem mem_dumpGS {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} {p : Fr (Fin m × Bool) V4 → ℕ}
    {d : V4 → Fin m × Bool → ℤ} {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpGS m hm E p d ↔ ∃ (hi : i < NTSof m) (hj : j < NTSof m),
      i < j ∧ M7S (slimG m hm) E p d ((eTSg m).symm ⟨i, hi⟩) ((eTSg m).symm ⟨j, hj⟩) = b ∧
        b ≠ 0 := by
  simp only [dumpGS, List.mem_flatMap, List.mem_range, mem_rowGS]
  constructor
  · rintro ⟨i', -, rfl, h⟩
    exact h
  · rintro ⟨hi, h⟩
    exact ⟨i, hi, rfl, hi, h⟩

end Generic

/-! ## 2. The slim instance of a presentation -/

section Rels

variable {k : ℕ} (rels : List (WordProblem.Word k))

theorem eTS_eq : eTS rels = eTSg (mT rels) := rfl

theorem quiverOfS_apply (d : V4 → KT rels → ℤ) (i j : Fin (NTS rels)) :
    quiverOfS rels d i j =
      M7S (slimT rels) (ET rels) (pT rels) d ((eTSg (mT rels)).symm i)
        ((eTSg (mT rels)).symm j) := by
  simp only [quiverOfS, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- The cached arguments of `M7S`: those of `prep`, with `0 < m`. -/
structure PrepS extends Prep where
  /-- there is at least one normal -/
  hm : 0 < m

/-- **Precomputation** (that of `prep`). -/
def prepS (zq : V4 → Q4) : PrepS :=
  { prep rels zq with hm := by show 0 < mT rels; have := mT_ge rels; omega }

/-- **The cached arguments are the arguments of `quiverOfS`.** -/
theorem prepS_M7S (zq : V4 → Q4) :
    M7S (slimG (prepS rels zq).m (prepS rels zq).hm) (prepS rels zq).E (prepS rels zq).p
        (prepS rels zq).d =
      M7S (slimT rels) (ET rels) (pT rels) (rowsOf rels zq) := by
  show M7S (slimT rels) (EF (mT rels) (2 * (SF (mT rels) (Vr rels) : ℤ) + 3)
      (fun i j => bil4 (Vr rels i) (Vr rels j)))
    (pF (mT rels) (KF (mT rels) (EF (mT rels) (2 * (SF (mT rels) (Vr rels) : ℤ) + 3)
      (fun i j => bil4 (Vr rels i) (Vr rels j))))) (dF (mT rels) (Vr rels) zq) = _
  rw [← ET_eq, KF_eq, ← pT_eq, dF_eq]

/-- One entry from the cached data. -/
def PrepS.entry (P : PrepS) (i j : Fin (NTSof P.m)) : ℤ :=
  M7S (slimG P.m P.hm) P.E P.p P.d ((eTSg P.m).symm i) ((eTSg P.m).symm j)

/-- Row `i` of the sparse dump. -/
def PrepS.row (P : PrepS) (i : ℕ) : List (ℕ × ℕ × ℤ) := rowGS P.m P.hm P.E P.p P.d i

/-- The sparse dump: `(List.range N).flatMap P.row`. -/
def PrepS.dump (P : PrepS) : List (ℕ × ℕ × ℤ) := dumpGS P.m P.hm P.E P.p P.d

/-- The dump is the concatenation of the rows `0, …, N-1` (the executable streams them). -/
theorem PrepS.dump_eq_rows (P : PrepS) : P.dump = (List.range (NTSof P.m)).flatMap P.row := rfl

/-- **Fast entry** of `quiverOfS rels (rowsOf rels zq)`. -/
def fastEntryS (zq : V4 → Q4) (i j : Fin (NTS rels)) : ℤ := (prepS rels zq).entry i j

theorem fastEntryS_eq (zq : V4 → Q4) (i j : Fin (NTS rels)) :
    fastEntryS rels zq i j = quiverOfS rels (rowsOf rels zq) i j := by
  rw [quiverOfS_apply, ← prepS_M7S]
  rfl

/-- **Sparse dump** of `quiverOfS rels (rowsOf rels zq)`. -/
def dumpS (zq : V4 → Q4) : List (ℕ × ℕ × ℤ) := (prepS rels zq).dump

/-- **Soundness and completeness of the slim dump.** -/
theorem mem_dumpS (zq : V4 → Q4) {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpS rels zq ↔ ∃ (hi : i < NTS rels) (hj : j < NTS rels),
      i < j ∧ quiverOfS rels (rowsOf rels zq) ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 := by
  unfold dumpS PrepS.dump
  rw [mem_dumpGS, prepS_M7S]
  simp only [quiverOfS_apply]
  exact Iff.rfl

/-- The sparse dump of the slim source quiver `quiverOfS rels (XT rels)`. -/
def dumpBS : List (ℕ × ℕ × ℤ) := dumpS rels xq

/-- The sparse dump of the slim target quiver `quiverOfS rels (YT rels u)`. -/
def dumpXS (u : WordProblem.Word k) : List (ℕ × ℕ × ℤ) := dumpS rels (yq (w4 (commW u)))

theorem mem_dumpBS {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpBS rels ↔ ∃ (hi : i < NTS rels) (hj : j < NTS rels),
      i < j ∧ quiverOfS rels (XT rels) ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 := by
  rw [dumpBS, mem_dumpS, rowsOf_xq]

theorem mem_dumpXS (u : WordProblem.Word k) {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpXS rels u ↔ ∃ (hi : i < NTS rels) (hj : j < NTS rels),
      i < j ∧ quiverOfS rels (YT rels u) ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 := by
  rw [dumpXS, mem_dumpS, rowsOf_yq]

theorem fastEntryS_xq (i j : Fin (NTS rels)) :
    fastEntryS rels xq i j = quiverOfS rels (XT rels) i j := by
  rw [fastEntryS_eq, rowsOf_xq]

theorem fastEntryS_yq (u : WordProblem.Word k) (i j : Fin (NTS rels)) :
    fastEntryS rels (yq (w4 (commW u))) i j = quiverOfS rels (YT rels u) i j := by
  rw [fastEntryS_eq, rowsOf_yq]

end Rels

end Exec

/-
Demo (2026-11-30, compiled `group2quiverS` vs `group2quiver`, examples of
`docs/executable/examples/`, words as in the committed demo; time = bash `real` for writing B and X):

| group | mT | N slim / full | nnz B (i<j) slim / full | nnz X slim / full | max bits B/X | time slim / full | B file slim / full |
|---|---|---|---|---|---|---|---|
| ⟨a⟩ (u = a) | 6 | 352 / 1,160 | 1,020 / 2,944 | 1,028 / 2,952 | 29/59 | 0.08 / 0.30 s | 13.2 KB / 39.6 KB |
| ℤ/2 (u = a a) | 12 | 652 / 3,380 | 2,532 / 9,184 | 2,540 / 9,192 | 61/107 | 0.10 / 0.18 s | 44.3 KB / 161.5 KB |
| ℤ² (u = [a,b]) | 16 | 852 / 5,500 | 3,860 / 15,264 | 3,868 / 15,272 | 105/190 | 0.13 / 0.27 s | 92.8 KB / 342.6 KB |
| S₃ (u = a b) | 32 | 1,652 / 19,100 | 11,732 / 54,944 | 11,740 / 54,952 | 136/168 | 0.33 / 1.10 s | 341 KB / 1.45 MB |
| S₄ (`--stats`) | 70 | 3,552 / 84,232 | 46,844 / 247,680 | 46,852 / 247,688 | 249/249 | 0.57 / 2.96 s | – |

Cross-check (`lean/scratch-SA/check_embed.py`): every slim output is exactly the principal submatrix
of the full output on the image of `emb7` (index maps of `eTSg`/`eT`), 0 mismatches, same number
of entries; outputs sorted, `i < j`, no duplicates. The full outputs reproduce the committed example
files byte for byte.

Axiom check (`lean/scratch-SA/AxiomsA6.lean`, 2026-11-30): `M7S_apply_emb7`, `mem_candS_of_ne`,
`mem_dumpGS`, `prepS_M7S`, `fastEntryS_eq`, `mem_dumpS`, `mem_dumpBS`, `mem_dumpXS`,
`PrepS.dump_eq_rows` depend on [propext, Classical.choice, Quot.sound].
-/
