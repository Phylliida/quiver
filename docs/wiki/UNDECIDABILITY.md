# Undecidability of mutation equivalence: results

Tang (hexagonmath 2611.00158) proved that quiver mutation equivalence is undecidable. Everything below is
machine-checked with only Lean's standard axioms (propext, Classical.choice, Quot.sound) unless tagged otherwise.
The details are in `docs/tang-undecidability/README.md`, `docs/size-reduction/NOTE.md` and `docs/executable/`.

## Core theorems

| theorem | statement | file |
|---|---|---|
| `Tang.mutEquiv_undecidable` | for a fixed explicit B₀, `MutEquiv B₀ ·` is not computable (fully mutable, no frozen vertices) | `Tang/Main.lean` |
| `Tang.mutEquiv_reComplete` | the mutation class is RE-complete | `Tang/` |
| `WordProblem.novikovBoone` | a finitely presented group with undecidable word problem, via Aanderaa–Cohen modular machines | `WordProblem/Main.lean` |
| `Exec.mutEquiv_to_word` | generic converse direction: a quiver pair gives a group word | `Exec/QuiverToGroup.lean` |
| `klrSource_undecidable` | an **explicit 244-vertex** quiver with undecidable class | `KLR/Explicit/Datum.lean` |
| `klr_undecidable_quiver` | an existential 244-vertex version | `KLR/Bridge.lean` |
| `strictPos_undecidable` | a 264-vertex all-even quiver with a strictly positive kernel vector and **strict budgets** whose class is undecidable (contrast: `KDesc.kdDecide_iff`) | `KLR/StrictPos.lean` |
| `klr_mutation_distance_not_computably_bounded`, `…_weight_…` | Busy-Beaver: neither mutation distance nor peak arrow weight is computably bounded | `KLR/BusyBeaver.lean`, `KDesc/BusyBeaver.lean` |

## Size of an undecidable quiver

| architecture | vertices | ⟨a⟩ instance | file |
|---|---|---|---|
| Tang's original instance (universal) | ≈10⁴⁰ (`tangN`) | — | `Tang/Main.lean` |
| slim gadgets + two generators + standard TMs | 2.5·10¹² (universal) | — | `Tang/MainS.lean` |
| trimmed, gadget-based (T1) | gadget-based (see `Tang/InstanceT.lean`) | 186 | `Tang/InstanceT.lean` |
| mirror (no frozen–frozen gadgets) | 10m + 10 | 50 | `Tang/InstanceM.lean` |
| self-cancelling, stage 1 | 4m + 7 | 23 | `Tang/InstanceSC1.lean` |
| **self-cancelling, stage 2** | **4m + 4** | **20** | `Tang/InstanceSC2.lean` |
| stage 3 (two data rows) | 4m + 2 | — | **blocked** on the x₀-isotropy conjecture (`SELF-CANCEL.md`) |
| KLR 3/9 group + TwoGen + SC2 | **244** | — | `KLR/` |
| small-cancellation compression | ~124 (KLR), ~100 (Collatz) | — | in progress (`SmallCancel/`) |

Per-program instances (SC2, standard TMs, N = 192(Q+1)(nS+1) + 76), each a theorem
"machine halts ⟺ two explicit quivers are mutation equivalent":
- **Antihydra** (a Collatz-like cryptid): 4,108 vertices;
- **K211** (halts iff ZFC is inconsistent): 122,764 vertices;
- **K215**: 125,068 vertices.

Files: `Exec/PerProgramSC2.lean`. Earlier versions: K211 at 1.1·10¹⁸ (`Exec/ZFMachine.lean`).

## Executable side

- Compiler from groups and programs to quivers, with exporters `group2quiver` and `group2quiverS`
  (`--twogen`/`--tm`), plus `collatzquiver` (COLLATZ.md).
- Explicit universal ToPartrec program `univCodeE` (1199 nodes; 416,006 TM0 states).

## Not verified (prover proposals)

| proposal | size | depends on |
|---|---|---|
| shared centralization | 78 | the CEP for C′(1/12) and stage 3 |
| periodic conjugation | 62 | Ol'shanskii's CEP and stage 3 |
| shared-cycle selector | 59 = 4r + 23 | Ol'shanskii's CEP and selector soundness |
| **small cancellation (Theorem J), verified** | **124** (KLR), Collatz **100** | **[Lean]** `SmallCancel.QuiverJ.klrSourceJ_undecidable`, `collatz_quiverJ_iff` (window certificates plus free-product C′(1/6) embedding plus Tang) |
| **relator packing** | **47** = 23 + 4(t + ⌈r/t⌉), r = 9, t = 3 | Ol'shanskii's CEP (twice) and selector soundness; CEP-free prompt written |
| recursive packing | **43** = 35 + 4⌈log₂log₂ r⌉ | CEP at 3 levels and selector soundness |
| octahedral initializer | 39 | needs S₄ in the baseline quotient (impossible in the current baseline) |
| **3-relator universal group** (Ren 2026) | **35** = 4·3 + 23 | Ren's preprint, CEP **once**, selector soundness; prompt `docs/size-reduction/PROVER-PROMPT-CEPFREE-35.md` |
| four-batch baseline + 3 helpers | 31 (target) | **open**: the new helpers impose θ(g)g and θ(h_g)h_g with h_g = α(g)⁻¹Gα(g)⁻¹, which don't force centrality |
| 27-vertex platform (two dual-purpose helpers) | 27 (target) | F₂×F₂ in the common quotient proved; **open**: encode an undecidable presentation by centralizations of involutive norm words |
| **selector-free norm architecture** | 4r + 26 (**38** with Ren) | (r+3)-norm presentation theorem (CEP once) + Tang soundness incl. two-row batch argument; no selector. **For our verified SC2 layer:** 4r + 28, rounded up to even m (SC2 parity), giving Collatz 60 / KLR 68 / Ren 44 once CEP is replaced by a window certificate (in progress) |

**For our verified pipeline:** importing Ren's 2-generator 3-relator group would give **100 vertices** with SC2 (no
new theory), and ~52 with small cancellation. A Ren-import investigation is queued.

- **Norm route, N1 done (Lean, 2026-12-01):** the σ-symmetric explicit CEP `symm_twist_mem_iff` (`NormRoute/SymCEP.lean`)
  plus the certified words inside R = ⟨cd, dc⟩: `winHyp_col : WinHyp (hh hCol) 146 23` (6 words, so 12 J₀-words) and
  `winHyp_klrN` (`NormRoute/Cert.lean`, merge-sort certificate). Next: N2 (the norm theorem), then N3 (Mat 60 / Mat 68).
- **Odd normal counts, no padding (Lean, 2026-12-01):** `Tang/InstanceSC2E.lean` proves `refl_iff_mutEquivSC2E`, the SC2
  instance for any parity of m. It uses a signed pairing matrix (same magnitudes as `EmatQ`) plus a mod-p
  injectivity certificate. This saves 4 vertices whenever m is odd: the norm route goes back to Collatz **56**, KLR 64.
- **Norm route, N2 done (Lean, 2026-12-01):** `NormRoute.normThm`: for any finite presentation and window-certified words,
  `IsTrivial rels u ↔ z_u ∈ ⟨⟨θ(g)g : g ∈ TLN⟩⟩`, where TLN = [T, G, T⁴G, acd, adc] ++ [q_r T] (r + 5 words, so m = r + 6).
  - Reverse: evaluate into (C × C) ⋊ ℤ with C = J₀/⟨⟨ψR ∪ σψR⟩⟩.
  - Forward: [L, R] = 1 in V and centrality of the q_r.
  - No Ol'shanskii. Next: N3, the quivers (Mat 56 / Mat 64 via `InstanceSC2E`).
- **Two data rows (stage 3), generic layer done (Lean, 2026-12-01):** N = 4m + 2.
  - `Tang/Stage3/`: `x0_isotropy`, `frame2_iff`, `RepJ.mem_NJ_iff_refl2`, `refl2_iff_mutEquivSC3E`.
  - The x₀-isotropy conjecture was proved: each row reflection changes bil(Z, Z) by exactly 2·x_{(j,0)}·x_{(j,1)},
    and Tang positivity does the rest.
  - **Vertex formula on the norm route: 4(r + 6) + 2.** Collatz 54, KLR 62, Ren 38. A six-relator Collatz encoding
    would give 50 (`docs/size-reduction/PROVER-PROMPT-COLLATZ-6REL.md`).
- **NEW RECORDS (Lean, 2026-12-01): Collatz Mat 56, undecidable Mat 64** via the norm route (`NormRoute/`).
  - `collatz_quiverN_iff (n) : (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceN (collatzTargetN n)` on Mat 56
    (was 100).
  - `klrSourceN_undecidable` / `exists_undecidable_quiver_64` (was 124).
  - E-injectivity for odd m is proved in general: `NormRoute/OddInj.lean`, `EmatS_tri_inj`, by a 2-adic corank-2
    descent with the triangle sign pattern. A computed certificate is impossible for KLR (its relators have about
    10²¹ letters).
  - Next: the stage-3 assembly gives Collatz 54, KLR 62.
- **NEW RECORDS (Lean, 2026-12-01, later): Collatz Mat 54, undecidable Mat 62.** The stage-3 two-row layer is assembled
  on the norm route (`NormRoute/QuiverN3.lean`, `InstancesN3.lean`).
  - `collatz_quiverN3_iff (n) : (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceN3 (collatzTargetN3 n)` on Mat 54.
  - `exists_undecidable_quiver_62`.
  - Formula: 4(r + 6) + 2.
  - Next levers: a six-relator Collatz group (giving 50), the five-norm infrastructure, and Ren's packing (Collatz 38
    in principle).
- **Ren's library ported (Lean, 2026-12-01):** 578 modules, about 98k lines, in `lean/QuiverMutation/Ren/`, namespace
  `Ren`. Standard axioms only (`lean/scratch-REN/Axioms.lean`).
  - Higman's embedding theorem (`Ren.UniversalGroup.higman_embedding`).
  - The 2-generator 3-relator universal group (`Ren.SmallPresentationStatements.exists_two_three_universal_with_abelianization_Z`).
  - The torsion-free and Adian–Rabin families.
  - **Bridges** (`Ren/Bridge.lean`, `Ren/QuiverN.lean`): undecidable quivers on 100 and 124 (old SC2 route), and on
    **40** and **38** via the norm route.
  - **NEW RECORD: undecidable mutation equivalence on 38 vertices**, `NormRoute.ren_undecidable_quiver38`. It is
    existential, since Ren's presentation comes from Higman's embedding.

**Strong NP-hardness (Tang §9) — [Lean] (2026-12-07):** `TangNP.tang_strong_np` (`lean/QuiverMutation/TangNP/`): the X3C reduction, exact cover ⇔ `MutEquiv`, order ≤ m₀ + 23K + 20, entries ≤ 400·N³, counted running time ≤ 10⁵(m₀+K+1)³ steps, unary output size ≤ 10⁶(m₀+K+1)⁵.

**PA-independent quiver family — [Lean] (2026-12-08):** `PAIndep.hardy_independence` (`lean/QuiverMutation/PAIndep/`, own Hilbert-calculus PA, ordinal analysis to ε₀, Σ₁ witness bounding; proof skeleton after Mira-Cult/math, all code ours). A computable family of skew quiver pairs (Q n, Q′ n) = (tangB0, tangQuiver c★ n), with c★ a Kleene-recursion-theorem guarded wrapper around a Hardy-hierarchy iteration: every pair is mutation equivalent (`hardy_family_mutEquiv`), and for every standard Σ₁ formula Chk defining "a mutation word of length ≤ x₁ connects Q x₀, Q′ x₀", the true sentence ∀x₀ ∃x₁ Chk is neither provable nor refutable in PA. The family is `Computable` but not `#eval`-able (c★ comes from `fixed_point₂`). Stair26 as growth source: **[Lean] (2026-12-08)** `PAIndepStair.stair_independence` (Stair26 from Mira-Cult/math, our own proof: `stair_never_stops_beeping`, cut law, Kapila-style ordinal bounds).
