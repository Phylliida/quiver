# Mirrored components: removing the frozen–frozen gadgets (design note, 2026-11-30)

Source: external prover log `prover-logs/improved-gadget.txt`. Coordinator review below. User decision: formalize this as
an additional verified **variant**, keeping the gadget-based instances as they are. The gadget-based quivers have fewer
nonzeros (≈ 8·mT² above the diagonal); the mirrored ones have fewer vertices and about 2× the nonzeros, because the
dense main block appears twice.

## Construction
Original data: active block `P` (Tang's main component on `Kp`), mixed block `Q` (frozen rows on the active vertices:
markers and data rows), frozen–frozen block `F`. The mirrored matrix is

```
D(P,Q,F) = [  P    0   −Qᵀ ]
           [  0   −P    Qᵀ ]
           [  Q   −Q    F  ]
```

That is: a second copy of the active component with **all arrows reversed**, including its attachments to the shared
frozen vertices. The original's frozen rows are `Q`; on the mirror they are `−Q`.

## Cancellation theorem (checked)
For `k` active, let `μ̂_k = μ_{k⁺} μ_{k⁻}`. Then `μ̂_k D(P,Q,F) = D(P',Q',F)`, where `(P',Q')` is the result of
mutating the original data at `k`. In words: **every frozen–frozen entry is unchanged.**

Proof:
- `corr(−x,−y) = −corr(x,y)`, hence `μ_k(−B) = −μ_k(B)`.
- There are no edges between the two copies, so mutating either copy does not touch the other copy's rows. All the
  corrections `corr(B_{f,k±}, B_{k±,j∓})` vanish.
- The frozen–frozen corrections `corr(Q_fk, −Q_gk)` (original) and `corr(−Q_fk, Q_gk)` (mirror) cancel.
- The mirror's mixed block becomes `−Q'`.

In Lean this is about 100 lines, from `gmutate_apply` and `corr_neg_neg`-type facts in `Tang/GMat.lean`.

## Soundness for Tang's reduction
Source `X = D(B0, Q_X, F)`, target `Y = D(B0, Q_Y, F)`, with the same `F` at both ends.

- **(⟸)** Take Tang's path (pair moves, `reach5_of_rowOrbit`) and double every letter. By the cancellation theorem,
  `F` is never disturbed. The final relabelling is `σ` on both copies, with frozen vertices fixed.
- **(⟹)** Take any word and any relabelling π fixing the frozen vertices.
  - Delete the mirror letters. The original copy's `(P, Q)` data evolves only under the original letters.
  - Each copy stays a connected component throughout (block diagonality, as in Q4's `BD`, `KpConn`). So π either
    preserves the two copies or swaps them.
  - **Preserve:** this is Reach5 for the original copy, so `rowOrbit_of_reach5` (Prop 5.1) gives the row orbit.
    `F` plays no role.
  - **Swap:** the original copy would have to reach the reversed shape `(−B0∘σ, −markers∘σ, −data∘σ)`. This is
    excluded by **orientation separation**:
    - Run Prop 5.1's backward extraction (Lemma 4.1 strict normalization, `pull_last`, equal mates from marker
      charge, pair moves) with the invariant `−Shape`. Pair moves preserve `−Shape`, since `μ(−B) = −μ(B)`.
    - The source then satisfies `−Shape` for some σ: `mkRow = −mkRow∘σ` forces σ to swap the mates of every pair.
      But then `B0∘σ = B0`, so `B0 = −B0`, so `E = 0`, contradicting `EHyp`.
    - Lean: generalize `Tang/Core.lean`'s `decomp` / `Shape` to a sign parameter `ε ∈ {±1}`.

## Unfreezing and gcds
Frozen vertices still have to become mutable: Prop 7.1 plus the row-gcd separation.
- With no gadgets, the frozen rows no longer meet a ±2 gadget entry. The prover pins their gcd instead with a constant
  frozen–frozen pattern `F_fg = 2·sign(g − f)`. This is legal because the cancellation theorem works for any `F`, and
  `F` is the same at both endpoints.
- Combine this with our shared anchors (`Tang/UnfreezeShared.lean`, `Q6Shared.lean`): 6 anchor vertices in total.
- Check which `RowHyp` field needs the ±2 entry, and supply it from `F`. This needs at least 3 frozen vertices so the
  gcd of the cross terms `p_g` is 1; we always have `2mT+4 ≥ 3`.

## Size
Vertices:
- original copy: `4mT`
- mirror: `4mT`
- frozen: `2mT + 4`
- shared anchors: `6`

So **N = 10·mT + 10**. With pads reused as generators (T1, `Tang/WordsNP.lean`), `mT = (2K+2)(r+1)`.

| instance | gadget-based, trimmed (`InstanceT`) | mirrored |
|---|---|---|
| ⟨a⟩ | 186 | ≈ 50 |
| ℤ² | 490 | ≈ 130 |
| S₃ | 946 | ≈ 250 |
| Antihydra (A+B+C) | 39,022 | ≈ 10,300 |
| K211 | 1,166,254 | ≈ 307,000 |

The nonzero entries roughly double, since there are two dense `4mT × 4mT` blocks.

## Plan (to be refined by the implementing agent)
- M1 `Tang/Mirror.lean`: the cancellation theorem; `mirror_word` lifting.
- M2 `Tang/MirrorSep.lean`: the sign-generalized Shape/`decomp` and orientation separation.
- M3 `Tang/MirrorReach.lean`: projection plus components; `mutEquivFix_mirror_iff_rowOrbit`.
- M4 `Tang/InstanceM.lean`: the gcd pinning via `F`, shared anchors, numbering, `isTrivial_iff_mutEquivM`,
  `N = 10·mT + 10`.
- M5 `Exec/PerProgramM.lean`: Antihydra/K211/K215 sizes; optionally the exporter flag `--mirror`.

Estimated total ≈ 1–1.5k lines.
