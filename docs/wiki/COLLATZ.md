# Collatz in quiver mutation

Status tags as in [INVARIANTS.md](INVARIANTS.md). The full notes are in `docs/collatz/README.md` (verified) and
`docs/collatz/IDEAS.md` (prover batches 1–11).

## Verified

| result | statement | file |
|---|---|---|
| Collatz group | G_C = ⟨a, b, t, s, c \| 7 relators⟩, with [c, aⁿbaⁿ⁻¹] = 1 ⟺ n reaches 1 | `Collatz/Group.lean`, `Presentation.lean` (`isTrivial_collatz_iff`) |
| **Collatz quiver** | a fixed source and computable targets on **196 vertices**: `(∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceSC2 (collatzTargetBinSC2 n)` | `Collatz/Fast2.lean` (`collatz_quiverBinSC2_iff`) |
| **Collatz quiver, 100 vertices** | `(∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceJ (collatzTargetJ n)` on `Mat 100`, via free-product small cancellation | `SmallCancel/CollatzJ.lean` (`collatz_quiverJ_iff`) |
| ternary Collatz group and quiver | G_tern (BS(1,3) base, ℤ[1/3] model; 6 generators, 10 relators); `tern_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv srcT (tgtT n)` on `Mat 620`. Built for the band / digit-weighted distance project | `Collatz/Tern/` |
| variants | 199 (SC1), 391 (direct five-generator SC1); the binary spelling keeps entries at O(log n) digits | `Collatz/Quiver.lean`, `Binary.lean` |
| **finite-quotient blindness** | every hom to a finite group kills [c, b_n] for every n; G_C is not residually finite | `Collatz/FiniteQuotients.lean` |
| exporter | `lake exe collatzquiver <n>` writes matrices proven equal to the definitions (n = 10⁹: 7,626-digit entries, 4.3 s) | `Exec/ExportCollatz.lean` |
| metric extraction | any path of length d gives a reflection word of length ≤ d/4 | `Tang/MetricSC2.lean` |

## In progress

**Mutation distance vs stopping time.** Target theorem on the 388-vertex direct family: every path from the
source to target(n) has length ≥ 8·T(n) − 4, where T(n) is the stopping time. Then a matching upper bound, transfer
to the 196-vertex family, and a digit-weighted stretch. Blueprint: `docs/collatz/DISTANCE-BLUEPRINT.md`.

Done in Lean:
- **D1:** metric extraction, `refl_len_of_mutateSeq`.
- **D2:** `cdist_le_collatzStop` and `collatzStop_le_cdist_succ` (`Collatz/Distance.lean`).
- **D3:** `hlen_bb_ge : 2 * cdist n + 1 ≤ hlen (b_n)`, a graded Britton count over the HNN tower (`Collatz/GradedHNN.lean`, `BrittonCount.lean`).

- **D4:** ℓ ≥ \|b_n\|_H, via a discrepancy bound on an affine action (`Tang/Discrepancy.lean`, `Collatz/AffineAction.lean`).
- **D5, the headline:**
  ```lean
  theorem collatz_distance_lower (n : ℕ) (h : ∃ k, collatz^[k] n = 1) (ks : List (Fin 388))
      (π : Equiv.Perm (Fin 388)) (hw : mutateSeq ks src5 = relabel π (tgt5 n)) :
      8 * collatzStop n ≤ ks.length + 4
  ```
  This is in `Collatz/DistanceMain.lean`, alongside `collatz5_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv src5 (tgt5 n)`.
  Mutation distance is at least 8·T(n) − 4, while the targets have only O(log n)-digit entries; for n = 27 that is
  ≥ 884 mutations.

- **Upper bound:** `collatz_distance_upper` (`Collatz/DistanceUpper.lean`). The source reaches target(n) in at most
  416·S(n)² mutations, and `collatz_distance_upper'` gives ≤ 12,022,400·((T(n)+1)(M(n)+1))⁴, where M(n) is the largest
  trajectory value. So **8T(n) − 4 ≤ d(n) ≤ O(T(n)⁴M(n)⁴)**.
  - This is polynomial in the trajectory *values*, not their bit lengths. The binary group's odd step
    s a^{6k} s⁻¹ = a^{2k} is only derivable in unary; the ternary group (IDEAS batch 3) would fix it.

- **196-vertex transfer:** `collatz196_distance_fin` (`Collatz/DistanceMain196.lean`). On the exported family
  `src196` / `tgt196 n` (the matrices that `lake exe collatzquiver` prints):
  - every path has length ≥ 8·T(n) − 4;
  - some path has length ≤ 374,400·S(n)² ≤ 1.08·10¹⁰·((T+1)(M+1))⁴.
  - `collatz196_iff` confirms it is the same family as `collatz_quiverBinSC2_iff`.

- **Band project** (digit-weighted distance), in progress:
  - G_tern and its 620-vertex family are done (`tern_iff`).
  - **Transfer:** `area_of_mutateSeq` (generic) and `tern_transfer` show that a mutation word of length d yields a
    relator derivation of the target with at most d/4 terms, so area ≤ d/4.
  - Remaining: the band area lower bound A(u_n) ≥ 2Δ(n) + 2δ(n) + 1 (small-cancellation agent, corridors on
    `SmallCancel/Diagram`). Then d ≥ 8Δ + 8δ + 4 is a one-line assembly.
  - Also done:
    - λ(k) = Θ(log₃|k|), via `lam3_le_log` and `lam3_ge_log`;
    - the separating-edge projection `deltaW_le_ext`;
    - the assembly `tern_distance_lower_of_band`, *conditional on `BandLower`* until the band agent delivers it. It
      gives 8Δ + 8δ + 4 ≤ d and 16·T(n) ≤ d + 12.
    - `digits_le_deltaW`: 𝒮(n) ≤ Δ(n) + 6, where 𝒮 is the total ternary digit count. So **8·𝒮(n) ≤ d + 44**, once
      `band_lower` lands.
  - **DONE (2026-12-01): unconditional digit-weighted distance bound on the 620-vertex family** (Lean, standard axioms).
    - `SmallCancel.Band.tern_distance_digits`: 8·Σ_{i≤T(n)} (⌊log₃ collatzⁱ(n)⌋ + 1) ≤ d + 44.
    - `tern_distance_lower`: 8Δ(n) + 8δ(n) + 4 ≤ d.
    - `tern_distance_lower_stop`: 16T(n) ≤ d + 12.
    - The band bound `band_lower` (`SmallCancel/Band/`, 1.8k lines) sits on the corridor layer: cut along the
      c-corridor, kill c, then pinch innermost t,s-corridors with certified-letter bookkeeping.
  - **Generic corridor layer done** (`SmallCancel/Corridor/`, 2.4k lines, Lean): genus, token van Kampen and its converse,
    cutting, and the corridor lemma `pinch_linear`. Remaining: the excursion-tree instantiation giving the t,s count.
  - Split of the remaining band work: the distance agent does the diagram-free parts (c-use bound, |b_n|_H on the
    ternary tower, K-structure algebra); the small-cancellation agent does the corridors, the corridor lemma and the
    excursion trees.

## Prover claims (unverified, numerically spot-checked where noted)

- **Small-cancellation versions** at 98 and 134 vertices, which need the C′(1/6) embedding. Our formalization of
  that is in progress, with target 100 vertices.
- **Mutation certificates.** Straight-line programs; 1,728 mutations for n = 1. For n = 27: 10¹³, then 3.4·10¹¹
  (binary), then 4.1·10⁹ (local-edge compiler).
- **Ternary group** (p a p⁻¹ = a³): certificates of length O(Σ digits²), and O(Σ digits) with central-extension
  lifting.
- **Stopping-time lower bounds** at the group level: |b_n|_H = 2δ(n)+1, exact acceptance cost, a digit-weighted
  version Δ(n).
- **18-vertex exact distance 16mn** for [U^m, V^n]. Upper bound [num] replayed; lower bound conditional on two-row
  extraction.
- **Time / space / universality.** Mutation distance tracks time, peak weight tracks space; bounded reachability is
  PSPACE-complete at fixed order; a universal complexity-preserving quiver; triple-control and five-coordinate
  self-cancelling blocks ([num] identities).
- **Controllers:** five-coordinate (10m+2) and four-coordinate weighted (8 mutations per reflection) self-cancelling
  controllers; identities [num] verified.
- **Time-and-space compiler:** bounded-label decoders and central-extension lifting claim both time and memory
  preserved. **410-vertex Collatz** construction (not instantiated). A memory lower bound via an alternating-quadruple
  invariant and Bass–Serre trees.
- **Toward a direct quiver computer** (batch 13).
  - The difference channel of opposite-column pairs is nonlinear, Φ(x, y) = sgn x·sgn y·min(|x|, |y|) **[num]**.
  - Counter network (16m + 1 vertices) with a 32-mutation zero test.
  - A phase controller giving counter machines with Θ(T) time.
  - Clipped-shear stacks with a supplied capacity, then capacity-free tensor-lane circuits.
  - An 11-vertex ReLU gate **[num]** and a 5-vertex exponential capacity generator.
  - Chaining gates was blocked by the linear average channel; batch 14 resolves this.
- **Direct quiver computer** (latest batch, read in full).
  - **Arithmetic.** Composable 6-block ReLU macros with per-gate adaptive scales (routing identities |E| = L, E f =
    8b𝟏, …). An exact capacity detector: the output is either 0 or the full scale, never partial. Scale-safe guarded
    stack instructions: insufficient or negative capacity means identity.
  - **Control.** A private-tag scheduler with degree-3 legality polynomials, made all-mutable via markers, mirror,
    prime gcds and freezing triangles.
  - **Claim:** for a fixed two-stack machine, d_μ = Θ(T(C)) and peak bits Θ(S_max), on one fixed quiver.
  - **Size and checks:** enormous (~6·10⁸ vertices for one push's scheduler). The prover replayed 185/291/813-vertex
    demos. Unverified by us.
  - **Controller compression** (batch 15): selector and busy bit, unequal-sized blocks via a four-square norm fix, a
    shared scale with a 4-block macro, Pfaffian marker reduction, one shared freezing guard, a sliding instruction
    pointer and sparse affine legality tests. One push goes 5.9·10⁸ → **36,241** vertices and 133k mutations. The
    prover replayed a 358-vertex demo.
  - **Further compression** (batch 16): subroutines, vector-output gates, mirror removal via a logarithmic
    correction rack, character packing, reachable-phase compression and Gram lifting. One push is now **2,824**
    vertices and 23k mutations, with a 317-vertex demo.
  - **Batch 17:** independent block signs, merged anchors, shared arithmetic and control, rank-optimal markers,
    and a rank-6 correction lattice. One push is now **1,598** vertices and 12k mutations, with both endpoints
    instantiated. There is also a shared 12-rule machine (an eraser) on one 122-block arithmetic network, and an
    explicit extraction-audit checklist.
  - **Batch 18:** the first complete multi-instruction quiver computer, a 12-rule eraser on **21,341 vertices** with
    explicit entries and a 458k-mutation accepting certificate that separates nonaccepting inputs. Kernel pinning is
    certified by a matching argument. Next (the prover's): a stack-equality machine, then direct binary Collatz.

## Not progress on Collatz itself

The encoding turns Collatz into a statement about one fixed mutation class. It doesn't by itself predict stopping
times.

## Collatz quivers, verified sizes (Lean, standard axioms; 2026-12-01)
| theorem | vertices | form |
|---|---|---|
| `NormRoute.collatz_quiverN3_iff` | **54** | explicit source and target family (two data rows, norm route, 7 relators) |
| `NormRoute.collatz_quiverN_iff` | 56 | explicit (four data rows) |
| `SmallCancel.QuiverJ.collatz_quiverJ_iff` | 100 | explicit (Theorem J) |
| `NormRoute.collatz_quiver38` | **38** | **existential** source with a **computable** target family, via Ren's 3-relator universal group |

The 38 statement is `∃ src tgt, IsSkew src ∧ Computable tgt ∧ ∀ n, (reaches 1) ↔ MutEquiv src (tgt n)`.
Computability is essential: without it the statement is trivial.

An explicit Collatz quiver below 54 needs a Collatz group with ≤ 6 relators (giving 50; see
`docs/size-reduction/PROVER-PROMPT-COLLATZ-6REL.md`), or fewer infrastructure normals.
- **Batch 19 (prover):** a direct binary Collatz machine (18 states, 28 rules, ×3 transducer) compiled to a
  **48,435-vertex** quiver, paper-level. It is a different, non-group encoding; ours is the verified 54.

**Nontrivial Collatz cycles as one mutation-equivalence question (verified, 2026-12-07).** Statement:
`collatzCycle_iff_mutEquiv : (∃ n k, 0 < n ∧ 0 < k ∧ collatz^[k] n = n ∧ n ∉ {1,2,4}) ↔ MutEquiv (srcQuiverSC2
cycle16TM) (tgtQuiverSC2 cycle16TM [])`. The two quivers are fixed, explicit and computable, with **9868 vertices**
(`cycle16SC2_N`). The theorem is in `CollatzCycle/Main.lean`; it is unconditional and uses only the standard
axioms. `cycle16TM` is the 16-state binary cycle detector of Mira-Cult/math (adapted from C. Reams's weak-Collatz
machine). We transcribed the table and wrote our own proof: `cycle16_halts_iff`, simulation in
`CollatzCycle/Sim.lean`, least-cycle-maximum argument in `CollatzCycle/Arith.lean`. The same holds through the
stage-1 (9871), mirrored (24670) and (A)+(B)+(C) (164452) pipelines. This is a single pair of quivers, not a
family indexed by n. It covers only cycles: divergent orbits are not detected. Compare the reach-1 family above,
which has 54 vertices per n.
