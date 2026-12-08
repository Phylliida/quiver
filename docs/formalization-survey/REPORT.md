# What else could be formalized? (survey, 2026-12-07)

Scope: `lean/QuiverMutation/` (1,375 files, about 333k lines, standard axioms only) compared against
- the wiki zoos (`docs/wiki/*.md`, especially `INVARIANTS.md`),
- `docs/RESULTS.md`, `docs/mutation-equivalence/PAPER-DRAFT.md`, `docs/note-braid-orbit-acyclic.md`,
  `docs/skew-symmetrizable/PLAN.md` and `lean/PROGRESS.md`,
- the standard cluster/quiver literature.

Size estimates are rough guesses in Lean lines. "Infra" lists existing Lean the work would build on.

---

## 0. Already in Lean but listed in the wiki as not formalized (wiki fixes only)

| wiki item | where it is in Lean |
|---|---|
| A2, integral congruence | `Tang/GMat.lean`: `gmutate_eq_FT_mul_mul` (μ_k B = Fᵀ B F) and `Fmat_mul_self` (F² = 1) |
| A1, rank | follows in one line from A2, but there's no standalone `rank`/`det`/Smith-form invariance theorem for `MutEquiv` (tiny wrap-up, see §1) |
| A7, connectedness | `ConnMut.lean`, `isConnected_of_mutateSeq_eq` |
| D2/D3, Collatz distance "in progress" | done: `Collatz/DistanceMain.lean` (`collatz_distance_lower`, 8T(n) − 4) and the ternary/band version, unconditional via `SmallCancel/Band/Top.lean` (`band_lower`, `tern_distance_lower`) |
| COLLATZ/OPEN-PROBLEMS "distance in progress", "small cancellation" | done (see above; `collatz_quiverJ_iff`) |
| `lean/PROGRESS.md` rows `alg:select`, `conj:UG`, `thm:rank4` "not formalized" | stale: UG and SELECT have been in Lean since 2026-11-28/29 (see RESULTS headline updates) |

---

## 1. Quick wins (each under about 500 lines)

1. **Mutation invariants as standalone theorems.** For `MutEquiv B B'`: equal `rank`, equal `|det|`, equal Smith
   normal form (skew normal form), and integral congruence B' = Mᵀ(relabel B)M with M ∈ GL_n(ℤ). Everything needed
   is already in `Tang/GMat.lean`. (Wiki A1/A2.)
2. **Parity graph mod 4** (A4). For all-even B, the graph {b_ij ≡ 2 mod 4} is a mutation invariant. Proof: each
   correction is a product of two even numbers, so it's ≡ 0 mod 4.
3. **Reflection invariants for the GI paper.**
   - Sink/source reflections preserve |B|.
   - The subdivision argument: Q_G reflection-equivalent to Q_H ⇒ G ≅ H, for min degree ≥ 3.
   - This is the combinatorial half of GI-hardness in `PAPER-DRAFT.md`. The other half needs Caldero–Keller (§3.1).
4. **BGP: all orientations of a tree are reflection-equivalent.** Also the flip classes of Ã_n cycles, determined
   by {p, q} (PAPER-DRAFT "points to check" 2). Both are elementary. They are also the finite/affine half of
   Caldero–Keller (§2.2).
5. **Lipschitz obstruction** (OBSTRUCTIONS). A fixed mutation word acts on frozen rows as a piecewise-linear
   Lipschitz map. The variable-multiplication obstruction is a corollary.
6. **Finite-check facts stated as theorems** (C3–C6, CONSTRUCTIONS rows tagged [num]).
   - The Markov register: 3-vertex, injective up to sign, words 31/32 act as free shears.
   - The P₅ register's Lorentzian form.
   - The five-coordinate self-cancelling identities and the no-zero-subset control vectors.
   - Mostly `decide`/`norm_num`. The value is low unless a construction uses them.
   - The "acts as a free group" claims need a ping-pong argument; `Tang/PingPong.lean` exists.

## 2. Medium (about 0.5k–3k lines)

1. **Beineke–Brüstle–Hille rank-3 classification** (wiki A8).
   - Statement: for a cyclic triangle (a, b, c) with a, b, c ≥ 2, the Markov constant a² + b² + c² − abc is
     invariant while the triangle stays cyclic. The triangle is mutation-cyclic iff that constant is ≤ 4. Vieta
     jumping gives a unique minimal representative.
   - Our solver already uses it as a filter, and the Tri loop rule is related.
   - Infra: KDesc (DESCENT.md says BBH is its n = 3 case), `GadgetMin/Markov.lean`, `LowerBound.lean` (`triK`).
   - It would also be the base case of "connected mutation-finite with ≥ 3 vertices ⇒ all |b_ij| ≤ 2".
2. **Caldero–Keller for finite and affine type.**
   - Route:
     - `cGram_admissible` + `admissible_unique` give a ℤ-equivalence between the Cartan forms of any two acyclic
       seeds of the class;
     - so the same Dynkin/affine graph;
     - then §1.4 (BGP, Ã_n flip classes).
   - Infra: the Unit* files (Seven's companions), `abs_B_le_two`, `isotropic_full_support`.
   - Needs "ℤ-equivalent positive (semi)definite unit forms have the same graph". That might need the ADE/affine
     classification of graphs, which the project has avoided so far.
3. **Polygon-area invariant** (B4; [num] 5,639/5,639; "possibly new").
   - Statement: in rank 2, realize b_ij = det(z_i, z_j). Then Q(u) = Σu_i² − Σ_{i≺j} b_ij u_i u_j is invariant
     under mutation with kernel transport, for every real kernel vector.
   - Consequence (OBSTRUCTIONS): rank-2 transports have ≤ 1 expanding eigenvalue.
   - Infra: kernel transport (`Tang/Normalize.lean`).
4. **Weak sources in corank 1 are decidable** (FLAT-DECIDABILITY Thm 3, [paper]), plus Thm 4 ("universally
   nondecreasing" targets).
   - Today Lean (`KDesc/`) has only the strict case.
5. **Tang §9: strong NP-hardness of bounded mutation equivalence (via X3C).** It's in the paper we formalized
   Thm 1.1 of, and it was never started.
6. **"Congruence of unipotent companions is not a complete invariant."** (Corrected 2026-12-07 by agent FNP:
   there are two different Fomin–Neville 4-vertex pairs.)
   - Big pair (FN Remark `rem:conjugacy-vs-mut-equiv`; `out_e13_FN_certificate.txt`): integrally congruent
     companions (440-digit certificate); NEITHER side is mutation-acyclic (both have abundant forks); non-equivalence
     via Warkentin's fork lemma.
   - Small pair (`writeup/acyclicity.tex` §3.3): Q contains a Markov triangle (not mutation-acyclic), Q′ is acyclic;
     companions differ by one braid move and signs. Non-equivalence via BMR + BBH.
7. **Burcroff–Neville Conj. 7.2 (the eventual version) fails** (SIGN-COHERENCE row "eventual version", [paper]).
   - The example: principal framing plus rows a, −a.
   - Infra: `SignCoherence/` (`esc_counterexample`).
   - Also from OPEN-PROBLEMS: "all C-entries → ∞" for the 16-vertex example.
8. **Descent lower bounds.** `LowerBound.lean` has the triK bound for the algorithm's descent. Still on paper:
   - the "any move rule" version;
   - the Kronecker M/2 bound;
   - the kernel-descent Θ(max entry) example ([num]).
9. **Spectral leftovers** (RESULTS, Spectral section).
   - R15.2, a general Perron gap: log₂ρ ≥ 1/(18n²) for a simple, strictly dominant real root of a monic integer
     polynomial.
   - R16, base-field sign tests.
   - The bound m ≤ 1 + 241n⌈log₂H⌉.

## 3. Large / research-level

1. **Caldero–Keller, Thm 4 (all types)**: mutation-equivalent acyclic quivers are reflection-equivalent.
   - **This is the single most-cited missing fact.** It's the only thing blocking:
     - `cor_class` being unconditional (it now takes `CalderoKeller n` as a hypothesis, `ReflClass.lean`);
     - the canonical-companion theorem over the whole mutation class (step L3 of
       `CANON-COMPANION-BLUEPRINT.md`; only the reflection-class version is in Lean);
     - both directions of the GI-equivalence theorem (PAPER-DRAFT);
     - Corollary 1 of the braid-orbit note.
   - Infra:
     - ST/ has quiver representations, Ext¹, exceptional sequences, Happel–Ringel and Hurwitz transitivity
       (`hurwitz_transitive`, [IS Thm 1.4]);
     - `exists_isExcSeq_of_reflProd`;
     - GenSection (sections of ℤQ, moves), SlopeRefRot, Theorem M ("every axis chamber is a slice chamber").
   - Candidate routes (both need a blueprint):
     - **(a)** c-vectors of an acyclic seed give a reflection factorization of c (IS), hence lie in the Hurwitz
       orbit of the simples (in Lean). Then **braid-orbit Theorem A** (§3.3) finishes. The note's proof of
       Theorem A is derived-categorical (an A∞ parity lemma, Happel), so it would need a combinatorial reproof.
     - **(b)** Show that the c-vector chamber of an acyclic seed (after source steps to a slope reference) is an
       axis chamber. Then Theorem M makes it a slice chamber, i.e. a section, reachable by reflections. The
       2026-11-14 assessment was "research-level; wild case = acyclic seeds are slices".
   - Size: probably 5–15k.
2. **Buan–Marsh–Reiten: full subquivers of mutation-acyclic quivers are mutation-acyclic.**
   - Fundamental, and used as a filter by `mutation_acyclic.py` (BBH 3-subquiver and 4-subquiver filters), but not
     in Lean.
   - Infra: `Wide/` (wide subcategories, Statement S), ST.
   - Possible route: restricting a seed to I corresponds to the wide subcategory spanned by the c-vectors outside I
     (or its perpendicular category), which is rep of an acyclic quiver.
3. **Braid-orbit Theorem A and Corollary 1** (`note-braid-orbit-acyclic.md`, our own result, unrefereed).
   - Statement: U_Q′ ∈ B_n^±·U_Q ⇒ Q′ is reflection-equivalent to Q. So the orbit is a complete invariant on
     mutation-acyclic quivers.
   - Infra: `BraidCompanion.lean`, ST/Braid.
   - Needs a combinatorial proof first (see 3.1(a)).
4. **The GI-equivalence theorem** (PAPER-DRAFT). Mutation equivalence with one mutation-acyclic side is
   poly-time equivalent to GI.
   - The upper bound relative to an abstract isomorphism oracle is "plausible on top of decidePoly + relSeed +
     slopeRef_within".
   - Both directions need 3.1 to be an "iff".
5. **Skew-symmetrizable port** (PLAN track 3). The whole library is skew-symmetric only (no file mentions
   "symmetrizable"). Tang arXiv:2611.00163 has decidability for skew-symmetrizable matrices; our polynomial
   bound would be new there.
6. **Restoring-group structure theorems** (RESTORING-GROUPS, OBSTRUCTIONS; all [paper]).
   - The list:
     - embedding in GL_r(ℤ);
     - rank 2 ⇒ free;
     - corank 2 ⇒ trivial or ℤ;
     - abelian rank ≤ rank/2;
     - the resource law: F₂^t needs corank ≥ 3t and 5t vertices;
     - torsion-free;
     - the RACG embedding.
   - Corank 2 and rank 2 look the most tractable. OPEN-PROBLEMS suggests the RACG embedding via Tits' word
     problem instead of CAT(0).
7. **35-vertex undecidable quiver** (Ren's 3-relator group plus the programmable selector; [paper]). It would
   beat the verified 38. Blocked on the CEP-free version and a selector audit.
8. Smaller research items queued in OPEN-PROBLEMS:
   - the C-matrix dichotomy for the 244-vertex B₀ ("queued for Lean");
   - the cone theorem (t = 1 first);
   - the CEP-free (r+3)-norm theorem.

## 4. Fundamental literature theorems not in Lean (no matter how large)

| theorem | what exists | rough size | notes |
|---|---|---|---|
| **Laurent phenomenon** (Fomin–Zelevinsky 2002) | `ClusterAlg.lean` (ambient field ℚ(x,y), seeds, FZ IV g-vectors), `FK/` (exchange substitutions) | 3–6k | Self-contained (caterpillar or starfish lemma; Mathlib has UFD for `MvPolynomial`). Turns ClusterAlg into a real cluster-algebra library |
| **Sign-coherence of c-vectors for all skew-symmetric B** (Derksen–Weyman–Zelevinsky 2010; Gross–Hacking–Keel–Kontsevich 2018) | acyclic initial seed only (`NZ.cvec_signCoherent`, ST); partial re-rooting (`Comb/RerootA`) | huge (QPs or scattering diagrams) | Would make `FK.fuKeller_gvec_mutation_of_SC` unconditional. Its hypothesis `SCBoth` needs sign-coherence re-rooted at every seed of the class, which is **not** a small discharge even for acyclic B₀ |
| **Positivity** (Lee–Schiffler 2015; GHKK) | — | huge | |
| **Finite-type classification** (Fomin–Zelevinsky 2003) | Seven companions, PSD ⇒ \|b\| ≤ 2, Unit* | large | Pieces: (a) 2-finite ⇔ mutation-equivalent to ADE, which is combinatorial; (b) finite type ⇔ 2-finite, which needs Laurent and rank-2 growth; (c) clusters ↔ almost positive roots, with Catalan counts |
| **Barot–Geiss–Zelevinsky** criterion (chordless cycles cyclically oriented + positive quasi-Cartan companion) and Seven's minimal 2-infinite quivers | `SevenCycles`, `UnitAdmissible` | medium-large | Natural next step after the Unit branch |
| **Mutation-finite classification** (Felikson–Shapiro–Tumarkin 2012) | — | huge | Includes the surfaces of Fomin–Shapiro–Thurston and the 11 exceptional classes (Derksen–Owen X₆, X₇) |
| **Caldero–Keller**, **BMR full subquivers** | see §3.1, §3.2 | large | the most relevant to us |
| **Fomin–Neville / Neville–Thomas COQ theory in general** (proper mutation = braid move; uniqueness of totally proper orders, [FN Thm 2.16]) | only the source-rotation case (`tau_companion`), Theorem P, `fn_wiggle` | medium | Gives the braid-orbit mutation invariant of every totally proper COQ |
| **Gabriel's theorem**, BGP reflection functors; Kac's theorem | quiver reps, Hom/Ext¹, exceptional sequences in `ST/`; `Kac.lean` (sign of real roots only) | Gabriel/BGP medium-large; Kac's theorem huge | BGP would also support §2.2 |
| **McMullen**: spectral radius of a wild Coxeter element ≥ Lehmer's number | ρ ≥ 1 + 1/231 classification-free (`rho_ge_gap`) | large | needs the classification of minimal hyperbolic diagrams; the project prefers classification-free proofs |

---

## Suggested picks

1. **Caldero–Keller**, starting with the finite/affine half (§2.2 + §1.4), then a blueprint for the wild case
   comparing routes (a) and (b). It would unblock four existing theorems at once.
2. **The quick-win batch in §1** (invariants as theorems, parity graph, the GI subdivision half, BGP), plus wiki and
   PROGRESS corrections.
3. **The BBH rank-3 classification** (§2.1): classical, elementary, and both our solver and the loop rules use it.
4. For a self-contained classic: the **Laurent phenomenon**. For a structural theorem we rely on: **BMR**.
