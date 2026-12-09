# Novel results: undecidability, size records, Collatz (earlier project, 2026-11-20 … 12-01)

Sources: `docs/wiki/{UNDECIDABILITY,COLLATZ,CONSTRUCTIONS}.md`, `docs/tang-undecidability/README.md`,
`docs/size-reduction/{NOTE,SELF-CANCEL,REN,KLR}.md`, `docs/executable/ZF-MACHINES.md`, `docs/collatz/README.md`.
Tags as in [README.md](README.md); Lean names checked to exist (2026-12-08), standard axioms only.

**Priority.** Undecidability of quiver mutation equivalence is **Tang's theorem** (Q. Tang, *Undecidability of quiver
mutation equivalence*, hexagon:2611.00158v2). Our contributions are the formalization, the size reductions and
encodings, the per-program and Collatz instances, and the corollaries below. The finitely presented groups used for
the records are not ours: Kegel–Li–Ren's 3/9 group (their Lean, backported to `KLR/`) and Ren's 2-generator
3-relator universal group (Ren, hexagon:2611.00112; Lean repo `32805433/Small-Groups`, MIT, ported to `Ren/`).
Web searches (2026-12-08) found no other undecidability or size results for mutation classes (Tang's papers are on
hexagonmath, not arXiv).

## Size records and encodings

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Undecidable mutation equivalence on 62 vertices, explicit quiver** (vertex formula 4(r+6)+2 for an r-relator presentation, norm route + two data rows) | [new: likely] [Lean] | `NormRoute.exists_undecidable_quiver_62` (`NormRoute/InstancesN3.lean`) | Tang's universal instance has ≈ 6·10³⁹ vertices (our closed form of his construction, `docs/size-reduction/NOTE.md`); no other sizes published |
| **Undecidable mutation equivalence on 38 vertices** (existential: Ren's presentation comes from Higman's embedding) | [new: likely] [Lean] | `NormRoute.ren_undecidable_quiver38` (`Ren/QuiverN.lean`) | as above |
| Earlier records, each a different architecture: 244 explicit (`klrSource_undecidable`, `KLR/Explicit/Datum.lean`; existential `klr_undecidable_quiver`), 124 (Theorem J, free-product C′(1/6) small cancellation: `SmallCancel.QuiverJ.klrSourceJ_undecidable`), 64 (`exists_undecidable_quiver_64`), universal slim + two-generator 2.5·10¹² (`mutEquiv_undecidableS`) | [new: likely] [Lean] | as named | superseded by 62/38 |
| **Norm theorem**: for any finite presentation and window-certified words, IsTrivial rels u ↔ z_u ∈ ⟨⟨θ(g)g : g ∈ TLN⟩⟩ with r + 5 words (so m = r + 6 normals); no Ol'shanskii; with a σ-symmetric explicit CEP | [new: likely] [Lean] | `NormRoute.normThm` (`NormRoute/NormFwd.lean`), `symm_twist_mem_iff` (`NormRoute/SymCEP.lean`) | group-theoretic encoding device designed for the quiver bound; no counterpart found |
| **Two data rows suffice (stage 3)**: the x₀-isotropy lemma (each row reflection changes bil(Z, Z) by exactly 2x_{(j,0)}x_{(j,1)}) gives N = 4m + 2 (Tang uses four data rows) | [new: likely] [Lean] | `x0_isotropy` (`Tang/Stage3/Iso.lean`), `refl2_iff_mutEquivSC3E` (`Tang/Stage3/Instance3.lean`) | was a prover conjecture; proved here |
| **Self-cancelling architecture without global markers**: N = 4m + 4 (stage 2), any parity of m via a signed pairing matrix with a 2-adic corank-2 injectivity proof | [new: likely] [Lean] | `isTrivial_iff_mutEquivSC2` (`Exec/PerProgramSC.lean`), `refl_iff_mutEquivSC2E` (`Tang/InstanceSC2E.lean`), `EmatS_tri_inj` (`NormRoute/OddInj.lean`) | replaces Tang's O(m²) gadget layer |
| **Metric extraction**: a mutation word of length d between SC2 endpoints yields a reflection word of length ≤ d/4 | [new: likely] [Lean] | `refl_len_of_mutateSeq` (`Tang/MetricSC2.lean`) | tool for the distance bounds below |

## Per-program quivers and corollaries

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Per-program quivers**: "machine halts ⟺ two explicit quivers are mutation equivalent", N = 192(Q+1)(n_S+1) + 76: Antihydra (a Collatz-like cryptid) 4,108 vertices; K211 122,764; K215 125,068 | [new: likely] [Lean] | `antihydraSC2_halts_iff`, `antihydraSC2_N`, `k211SC2_halts_iff`, `k211SC2_N`, `k215SC2_halts_iff`, `k215SC2_N`, `zf_halts_iffSC2` (`Exec/PerProgramSC2.lean`) | new instances. **"K211 halts ⟺ ZFC is inconsistent" is an external theorem** (proved elsewhere in Lean/Rocq, not in this project; `docs/executable/ZF-MACHINES.md`), so the ZFC reading is conditional on that external proof |
| **Busy Beaver corollaries**: from a fixed explicit source, neither mutation distance nor peak arrow weight is bounded by any computable function of the target; same for the 264-vertex strict source | [new: likely] [Lean] | `klr_mutation_distance_not_computably_bounded`, `klr_mutation_weight_not_computably_bounded`, `strictSource_264_not_computably_bounded` (`KLR/BusyBeaver.lean`) | the distance statement is the standard consequence of undecidability (remarked by Soukup, arXiv 2306.03232, as an implication); the explicit sources and the weight version are ours |
| **Strict-source undecidability**: a 264-vertex all-even quiver with a strictly positive kernel vector and strict budgets has an undecidable class (heavy triangles and negative copies) — contrast the corank-1 decidability of [DECIDABILITY.md](DECIDABILITY.md) | [new: likely] [Lean] | `strictPos_undecidable` (`KLR/StrictPos.lean`) | positivity of a grading does not give decidability; no counterpart found |
| **Explicit universal program**: a concrete universal `Nat.Partrec.Code` program (1199 nodes) and its TM0 table (416,006 states × 1250 symbols), so Tang's quivers are plain computable `def`s (Mathlib's universal code comes from a non-constructive `exists_code`) | [new: likely] [Lean] | `univCodeE_eval` (`Exec/UnivCode.lean`), `univTableE_spec` (`Exec/Table.lean`) | engineering contribution; not searched |
| **Executable converse**: a quiver pair gives a group word (the reduction runs both ways computably) | [new: likely] [Lean] | `Exec.mutEquiv_to_word` (`Exec/QuiverToGroup.lean`) | — |

## Collatz

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Collatz group**: G_C = ⟨a, b, t, s, c \| 7 relators⟩ with [c, aⁿbaⁿ⁻¹] = 1 ⟺ n reaches 1 (HNN tower over the 1-D Aanderaa–Cohen base group) | [new: likely] [Lean] | `isTrivial_collatz_iff` (`Collatz/Presentation.lean`) | idea from an external prover log (`prover-logs/collatz quiver.txt`); proof ours. Web search: no Collatz ↔ mutation-equivalence result |
| **Collatz quivers**: a fixed source and computable targets with (∃k, collatz^[k] n = 1) ↔ MutEquiv src (tgt n): **54 vertices explicit**; **38 vertices** with an existential source and a computable target family; 196 vertices with a verified exporter (`lake exe collatzquiver`) | [new: likely] [Lean] | `NormRoute.collatz_quiverN3_iff` (`NormRoute/InstancesN3.lean`), `NormRoute.collatz_quiver38` (`Ren/Collatz38.lean`), `collatz_quiverBinSC2_iff` (`Collatz/Fast2.lean`); also 56 (`collatz_quiverN_iff`), 100 (`collatz_quiverJ_iff`), ternary 620 (`tern_iff`) | as above |
| **Finite-quotient blindness**: every homomorphism from G_C to a finite group kills [c, b_n] for every n; G_C is not residually finite. So no finite (or finite-dimensional linear) invariant can see a Collatz counterexample in this encoding | [new: likely] [Lean] | `finite_quotient_comm`, `not_residuallyFinite` (`Collatz/FiniteQuotients.lean`) | — |
| **Collatz distance bounds**: on the 388-vertex family every mutation path has length ≥ 8T(n) − 4 (T = stopping time) and some path has length ≤ 416·S(n)² ≤ 12,022,400·((T+1)(M+1))⁴; transferred to the exported 196-vertex family | [new: likely] [Lean] | `collatz_distance_lower` (`Collatz/DistanceMain.lean`), `collatz_distance_upper`, `collatz_distance_upper'` (`Collatz/DistanceUpper.lean`), `collatz196_distance_fin` (`Collatz/DistanceMain196.lean`); ingredients `hlen_bb_ge` (quantitative Britton) | targets have O(log n)-digit entries, so mutation distance is not bounded by entry size; n = 27 needs ≥ 884 mutations |
| **Digit-weighted distance bound** on the 620-vertex ternary family: 8·Σ_{i≤T(n)}(⌊log₃ collatzⁱ(n)⌋ + 1) ≤ d + 44; 16T(n) ≤ d + 12 (band area lower bound via corridors) | [new: likely] [Lean] | `SmallCancel.Band.tern_distance_digits`, `tern_distance_lower`, `tern_distance_lower_stop`, `band_lower` (`SmallCancel/Band/`) | — |
| **Window certificates for C′(1/6)**: Collatz 6 words of length 66 (windows of 10), KLR 4 words of length 54 (windows of 8) | [new: likely] [Lean] | `collatz_C6`, `klr_C6` (`SmallCancel/Certificate.lean`) | instance data for Theorem J |

**Addendum (survey era, missed by SURVEY-2026-12.md):** the nontrivial-Collatz-cycle pair has been compressed from
9,868 to **134 vertices** — `CollatzCycle.collatzCycle_iff_mutEquiv134` (`CollatzCycle/Compact.lean`, 2026-12-08;
`docs/collatz/CYCLE-134.md`) [new: likely] [Lean] — *work of another session, not yet committed at the time of the sweep*.

## First formalizations
- **Tang's undecidability theorem** (B₀ explicit, fully mutable; RE-complete class): `Tang.mutEquiv_undecidable`,
  `Tang.mutEquiv_reComplete`, `Tang.tangQuiver_spec` (`Tang/Main.lean`) — [first formalization]. Gaps in the source,
  all filled: Tang Prop 7.1 uses charge conservation (4.2) at a non-frozen index (restricted charge lemma needed);
  Prop 5.1 needs equal mate coordinates at every stage, not only at the endpoint (`docs/tang-undecidability/README.md`).
- **Novikov–Boone via Aanderaa–Cohen modular machines** (with tape cleanup; the source assumes halting on blank tape):
  `WordProblem.novikovBoone` (`WordProblem/Main.lean`), two-generator embedding `isTrivial_twoGen_iff`
  (`WordProblem/TwoGen.lean`). **Not clearly first**: concurrent Lean developments exist — Ren's `Small-Groups`
  (Higman embedding, undecidable word problems; Lean 4.35) and `aaslyan/Adian-Rabin` (Novikov–Boone via Aanderaa–Cohen
  and Adian–Rabin; Lean 4.36); dates not established. Tag: independent formalization.
- **van Kampen diagrams and corridors**: van Kampen's lemma and its converse with face tokens, cutting along a
  corridor, the corridor lemma — `pinch_linear` and `SmallCancel/Corridor/` — [first formalization] (not searched).

## Not included (not verified)
Prover proposals: 59/47/43/39/35/31/27-vertex architectures (CEP or open steps), the 18-vertex exact distance 16mn
(lower bound conditional), PSPACE-completeness of bounded reachability, the direct quiver computer (21,341-vertex
eraser), the 48,435-vertex binary Collatz machine, the logarithmic correction gadget; the C-matrix dichotomy and
tropical-orbit undecidability (Lean restatement queued, not done).
