# Kegel–Li–Ren's 3-generator 9-relator group as an input to the quiver pipeline (assessment, 2026-11-30)

Sources: arXiv:2609.10461v1 (M. Kegel, S. Y. Li, Q. Ren, *Small undecidable groups and unrecognizable
4-manifolds*; abstract, PDF and TeX in `docs/papers/klr-2609.10461/`), and the Lean formalization
`github.com/32805433/Adian-Rabin` at commit `fb4a401e8fbdba36e7b35c11fde2baa15592e185`, cloned to
`docs/papers/klr-adian-rabin/`. Journal: `docs/size-reduction/journal-KLR.md`. Scratch files: `lean/scratch-KLR/`.

## Verdict

- **Unconditional and standard-axioms-only: yes.** The Lean proof starts from Mathlib's halting problem and
  needs nothing assumed. It goes `Nat.Partrec.Code` → Mathlib's verified compilers → a Post machine → a Thue
  system → Matiyasevich's three-rule binary system → Borisov's group → the `FP 3 9` host. It uses no axiom,
  `sorry`, `native_decide` or `opaque`. Its axioms are propext, Classical.choice and Quot.sound.
- **The licence is MIT** (© 2026 Qiuyu Ren). It is compatible with publishing our repo under MIT, provided we keep
  their copyright notice on copied code.
- **The vertex count is small.** It depends only on the counts: K = 3 generators, r = 9 relators.

  | variant | direct (K = 3, r = 9) | with TwoGen (K = 2, r = 9) |
  |---|---|---|
  | SC stage 2 (`NSC2 = 4·mTP + 4`) | 324 | **244** |
  | SC stage 3 (`4·mTP + 2`, planned) | 322 | **242** |
  | SC stage 1 (`NSC1`) | 327 | 247 |
  | mirror (`NM`) | 810 | 610 |
  | trimmed gadget-based (`NTT`) | 3074 | 2314 |

  Here `mTP = (2K + 2)(r + 1)`, which is 80 directly and 60 with TwoGen. The TwoGen and stage-2 numbers were
  `#eval`ed in `lean/scratch-KLR/KLRSizes.lean`. Our current explicit universal fixed-source quiver is SC2 + TwoGen
  on `univTable`: nQ = 416006, nS = 1250, q = 1,561,273,020 quadruples, so N ≈ 1.5·10¹¹. KLR improves this
  by a factor of about 6·10⁸.
- **Explicit: no, not as formalized.** Both the public theorem and the construction are existential at a
  single point, the *Thue seed*:
  - the universal code is `obtain`ed from `ToPartrec.Code.exists_code`;
  - the Thue alphabet is enumerated by `Fintype.ofFinite` / `Fintype.equivFin`;
  - the finite rule *set* is enumerated through `Set.Finite`.

  Everything downstream is an explicit computable `def`: Matiyasevich's compression (`U₃ F E`, `V₃ F E`), the
  synchronizing code `η`, and the host presentation `Host.presentation F E P : FP 3 9`. The paper itself
  says the third rule and the target were "not explicitly stated". If the seed were made explicit, the
  quiver would be an explicit closed term with 244 vertices. But its long relator would have roughly
  10⁹–10¹¹ letters (rough estimate, see below), so its entries would have about 10¹⁰ bits: definable, not
  printable.
- **Recommendation.**
  1. Port the library (route (a2) below) and state the existential theorem `∃ B₀ : Mat 244, IsSkew B₀ ∧ ¬
     ComputablePred (MutEquiv B₀ ·)`. This is cheap after the port and gives the headline "an undecidable
     mutation class with 244 vertices (242 after stage 3)".
  2. Treat explicitness as a separate, larger project (route (b)). Its payoff is only symbolic, because the
     entries are astronomically large.

## 1. Provenance

| item | value |
|---|---|
| repo | `32805433/Adian-Rabin`, shallow clone @ `fb4a401` ("update version to 4.33.0") |
| licence | MIT, `Copyright (c) 2026 Qiuyu Ren` |
| `lean-toolchain` | `leanprover/lean4:v4.33.0` (ours: `v4.30.0-rc2`) |
| Mathlib | `v4.33.0` = `db584cd6d46c92f209a44c0f1c829460d327499d` (ours: `2f9133a`, 2026-04-21) |
| size | 88 files, 28,340 lines under `GroupUndecidability/` |
| authorship | README: "Essentially all of the Lean source was produced by GPT-5.6 Sol in Codex … GPT-6 subsequently adapted existing proofs for Lean and Mathlib 4.33.0"; `formalization.yaml`: review status "self-assessed"; `AXIOM_AUDIT.md`: "Separate statement comparison and proof replay have not been rerun for this version" |
| paper | arXiv:2609.10461v1 (Sep 2026); Lean formalizes Thms 1.1, 1.3, 1.4 |

`lakefile.toml` declares only the Mathlib requirement and three `lean_lib`s (`GroupUndecidability`,
`AxiomAudit`, `Challenge`). It has no scripts, no `extern_lib` and no custom targets.

## 2. Static inspection

- **Placeholders and escape hatches.** I grepped all `.lean` files for `axiom`, `constant`, `sorry`, `admit`,
  `sorryAx`, `native_decide`, `decide := true`, `opaque`, `unsafe`, `implemented_by` and `extern`. The library
  has **no** hits. The independent statement file `Challenge.lean` has three intentional `sorry`s; it is not
  imported by the library.
- **No metaprogramming or IO.** There is no `#eval`, `IO.`, `run_cmd`, `initialize`, `macro`, `elab`,
  `syntax` or `import Lean`.
- **Noncomputable defs.** 92 `noncomputable` markers. The relevant ones are in `Machine/` and
  `Thue/FixedSeed.lean`: `Primcodable`/`Fintype` instances via `Fintype.equivFin`, and `thueSystem`,
  `thueStart`, `thueBinaryCode`. The rest are in the Borisov/HNN models, which do not matter for us.
- **Kernel audit (theirs, 2026-09-09).** All three public theorems report propext, Classical.choice and
  Quot.sound. `comparator.json` pins the same three axioms against `Challenge.lean`.
- **Build.** Not done: `v4.33.0` is not installed in `~/.elan/toolchains`. Per the rules I installed no
  toolchain and downloaded no cache.
- **Backport probe (with our toolchain).** After the static check above, I concatenated four leaf files into
  `lean/scratch-KLR/probe/`:
  - `Presentation.lean` + `Computability.lean` + `Thue/Core.lean` (496 lines): **0 errors**;
  - `Machine/FixedTuringMachine.lean` (299 lines, Mathlib's TM compilers): **2 errors at one spot**, an
    `omega`/`Nat.div_lt_self` argument.

  All 39 Mathlib modules they import exist in our Mathlib.

### Main theorem statements (verbatim, `GroupUndecidability.lean`, namespace `Undecidability`)

```lean
theorem exists_three_generator_nine_relator_group_with_unsolvable_word_problem :
    ∃ P : FP 3 9,
      ¬ ComputablePred P.wordProblem := by
  obtain ⟨P, _, hP⟩ := Host.exists_threeNineHost
  exact ⟨P, hP⟩

theorem exists_four_generator_eleven_relator_adian_rabin_family :
    ∃ A : ℕ → FP 4 11,
      FP.IsAdianRabinFamily A := by …

theorem exists_two_generator_ten_relator_adian_rabin_family :
    ∃ A : ℕ → FP 2 10,
      FP.IsAdianRabinFamily A := by …
```

The definitions are in `Challenge.lean` and `Presentation.lean`:
- `abbrev Word (n : ℕ) := List (Fin n × Bool)`, the same as our `WordProblem.Word`;
- `structure FP (n m : ℕ) where relator : Fin m → Word n`;
- `FP.wordProblem P w := PresentedGroup.mk P.relSet (FreeGroup.mk w) = 1`, where
  `relSet = Set.range (FreeGroup.mk ∘ P.relator)`.

Our `IsTrivial rels w` is `FreeGroup.mk w ∈ normalClosure {mk r | r ∈ rels}`. The two agree for
`rels = List.ofFn P.relator` by `QuotientGroup.eq_one_iff`, a bridge of about 20 lines.

Two further facts are uniform in the datum:
- **`Host.wordProblem_unsolvable datum`**: `¬ ComputablePred (presentationOf datum).wordProblem` for
  *every* `Thue.StandingDatum`.
- **`Thue.exists_standingDatum : Nonempty StandingDatum`** is the only existential input.

### Key question: is unsolvability proved from scratch?

**Yes**, down to Mathlib's `ComputablePred.halting_problem`. The chain:
1. `Machine/FixedTuringMachine.lean`: `fixedUniversalEval n = Nat.Partrec.Code.eval (ofNat Code n) 0`.
   `exists_fixed_universal_code` obtains a `ToPartrec.Code` *existentially* via `ToPartrec.Code.exists_code`.
   This is compiled by Mathlib's `PartrecToTM2` → `TM2to1` → `TM1to0`. `post_halting_not_computable` applies
   `ComputablePred.halting_problem 0`.
2. `Machine/PostMachineThue.lean`, `SupportedTM1Thue.lean`: Post's 1947 machine-to-Thue reduction.
   `thue_target_not_computable`.
3. `Thue/FiniteReindex.lean`: the rule set (a `Set`, finite) and the alphabet are enumerated by choice, giving
   a `FiniteFixedTargetSeed` (`Fin n` alphabet, `Fin r` rules, target `P`).
4. `Thue/Matiyasevich/*` (about 4.5k lines): Matiyasevich 1995 compression to the binary system `0 0 1 0 1 ↔ 1 0 0`,
   `0 0 1 1 ↔ 1 0 0`, `U₃ ↔ V₃`. Here `U₃ F E`, `V₃ F E` are explicit `def`s, with padding
   `powerCount r = 2^⌈log₂ r⌉ ≤ 2r`, so the size is polynomial. Then the faithful code
   `η(x) = s₁s₂²s₁`, `η(y) = s₁s₂³s₁` gives a `StandingDatum` (`encodedDatum`).
5. `Borisov/`, `Host/`, `GroupTheory/` (about 15k lines): Borisov's group, the HNN tower `Γ₁ → … → Γ₆`, Britton
   normal forms, and Tietze compression to `FP 3 9`.

No base undecidable object is assumed. Our WordProblem library supplies a different undecidable base, Novikov–Boone via Aanderaa–Cohen.
It consists of modular machines, HNN, Britton, and the explicit universal `univTable` built from our explicit
`univCodeE`. It does **not** contain Post/Thue systems, Matiyasevich's compression or Borisov's group, so it
cannot replace their steps 2–5. It *could* replace the existential step 1: instantiate their `thueSystem c`
at our explicit `univCodeE`.

## 3. The explicit presentation (generators `D, S, Z`)

The host words come from `Host/Presentation.lean`:
- `t = Z⁻¹DZ`, `c = Z⁻¹tZ`, `y = Z⁻¹cZ`;
- `e = y⁻¹D⁻¹y`, `k = y⁻¹ty`, `s₂ = y⁻¹S⁻¹y`;
- `s₁ = S`, `d = D`;
- `pos(Q)` replaces each Thue letter by `S` (for 0) or `s₂` (for 1).

The relators are `rel(u, v) = u v⁻¹` and `[u, v] = u⁻¹v⁻¹uv`:

| # | relator | length (unreduced) |
|---|---|---|
| 1 | `rel(S⁻¹D⁴S, D)` | 7 |
| 2 | `rel(S⁻¹eS, e⁴)` | 77 |
| 3 | `[S, c]` | 12 |
| 4–6 | `rel(c⁻¹ Dⁱ pos(Fᵢ) eⁱ c, Dⁱ pos(Eᵢ) eⁱ)`, `i = 1, 2, 3` | 343, 343, `≈ 24 + 30i + Σ|pos|` |
| 7 | `[D, t]` | 8 |
| 8 | `[pos(P)⁻¹ t pos(P), k]` | `≈ 40 + 2|pos(P)|` |
| 9 | `rel(y⁻¹ey, D)` | 30 |

The rule words are:
- `F₁ = η(00101)`, `F₂ = η(0011)`, `E₁ = E₂ = η(100)`, which are known;
- `F₃ = η(U₃)`, `E₃ = η(V₃)` and `P = η(P₀)`, which are known only through the seed.

The transcription in `lean/scratch-KLR/KLRSizes.lean` (`KLR.rels F E P`) is parametric in `U₃`, `V₃`, `P₀`, and
evaluates the sizes above with placeholders. The sizes are independent of the words. **Input word family:**
Borisov's test words `testWord Q = [pos(Q)⁻¹ t pos(Q), k]` for binary `Q`, which is `testWord_computable`. In our
pipeline the target is `quiverOfSC2 … (YTP … (twoGenWord u))`, with the same N.

**Length of the long relator (rough, unverified).**
- Their seed comes from Mathlib's compiled universal machine. Our explicit compilation of the same pipeline has
  4352 TM2 labels, and the TM2→TM1 tape alphabet `Bool × (K' → Option Γ')` has 2·6⁴ = 2592 letters.
- After binary block coding and Post's construction, expect about 10⁶–10⁷ rules of length 10–30.
- The transposed long relation has at most 2(r + n + 1) rows, so `|U₃|` is about 10⁸–10⁹ letters, and relator 6
  is about 10⁹–10¹¹ host letters. Since `wmat` entries grow exponentially in word length, the quiver entries
  would have about 10¹⁰ bits.

## 4. Port plan

**(a1) Import as-is.** Impossible: one project would have to change toolchain. Bumping our whole repo to
Lean/Mathlib 4.33 is out of scale for this purpose.

**(a2) Backport their library to our toolchain, then bridge.** Recommended for the existential result.
- Copy the 28.3k lines into `lean/QuiverMutation/KLR/`, keeping the MIT notice (file headers plus a `NOTICE`
  entry), and fix the API drift. The probe gave 0 errors per 496 lines and 2 per 299 lines in the
  compiler-heavy file. Estimate about 50–150 local fixes, mostly renames and `omega`/`simp` adjustments, roughly
  1–3 agent-days. `autoImplicit`: their files rely on Lean's default (`true`) while our lakefile sets `false`.
  Either add `set_option autoImplicit true in` per file, or declare the variables (about 200 binders,
  mechanical).
- New bridge code, about 350 lines:
  - `FP`/`wordProblem` ↔ `List (Word 3)`/`IsTrivial` (20);
  - transfer of `¬ ComputablePred` through `twoGenWord`, which has `primrec_twoGenWord` (40);
  - computability of `u ↦ quiverOfSC2 ρ rels (YTP ρ rels u)`, analogous to `Tang/ComputabilityS.lean` (127
    lines), about 150;
  - the final statement (`MainKLR.lean`, 50–100):
    `theorem exists_undecidable_source_244 : ∃ B₀ : Mat 244, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 244 => MutEquiv B₀ B)`.
    The same holds with 324 without TwoGen, and with 242 once stage 3 exists.
- Result: unconditional, standard axioms. The source quiver *exists*, with an explicit vertex count, but is
  not a concrete term.

**(b) Explicit seed, on top of (a2).** About 1.5–2.5k further lines.
1. Instantiate their `FixedMachine` at our explicit `univCodeE`. Their `thue_target_not_computable` needs
   `hc : ∀ n, (c.eval [n]).Dom ↔ (fixedUniversalEval n).Dom`; either prove this for `univCodeE`, or generalize
   their lemma to any code with undecidable halting, which our `univTable_spec` supplies (100–200).
2. Replace the choice-based enumerations with computable ones: an explicit rule list for
   `SupportedTM1Thue.system`, an explicit `Fin n` enumeration of the Post alphabet, and computable `Primcodable`
   instances (800–1500).
3. Define `klrDatum : StandingDatum` and `klrRels := List.ofFn (Host.presentation klrDatum.F klrDatum.E klrDatum.P).relator`.
   Prove `¬ ComputablePred (fun u => IsTrivial klrRels u)` from their `Host.wordProblem_unsolvable`, then build
   the fixed-source quiver `quiverOfSC2 (repNP 1) (twoGenRels klrRels) (XTP …)` of 244 vertices (100–200).
4. Result: an explicit computable closed term, but not evaluable in practice (entries about 10¹⁰ bits, relator
   about 10¹⁰ letters).

**(b′) Re-formalize KLR's algebra on top of our WordProblem library instead of copying.** Our HNN/Britton/Tower
code covers part of their `GroupTheory/` (about 2.5k lines). Borisov's normal forms, the Host Y/Z stages, Post→Thue
and Matiyasevich (about 22k of their lines) would still have to be written. Estimate 10–20k lines. This is not
recommended, given the MIT licence.

## 5. Notes

- The 2-generator and 4-generator Adian–Rabin families concern triviality of presentations, not a fixed group's
  word problem, so they do not feed our pipeline. Our TwoGen reduction already turns the 3/9 group into a 2/9
  word problem with unchanged `r`.
- The paper (§1.5–1.6, "Note on AI use", "Lean autoformalization") reports AI-generated proofs with manual checking of the statements only. After
  a port, our own `#print axioms` and build would be the check of record.

## Decision (2026-11-30)
User chose **backport + explicit seed** (plan a2 followed by b). Queued for the next free agent slot.

## Status (2026-11-30)
- **A1** (backport) and **A2** (`klr_undecidable_quiver : ∃ B₀ : Mat 244, …`) are verified and committed.
- **B (explicit seed), verified.** `KLR/Explicit/` has 5 files and 724 lines. `klrRels : List (Word 3)` (9 relators)
  with `klrRels_undecidable`, and `klrSource : Mat 244` with `klrSource_undecidable : IsSkew klrSource ∧ ¬ ComputablePred
  (MutEquiv klrSource ·)`. Standard axioms only; the definitions are computable, and choice occurs only in proof
  arguments.
  - The seed is our universal program `Exec.univCodeE`.
  - The choice-based code, support, alphabet and rule set are replaced by explicit lists, with equality proofs.
- **Relator sizes** (corrects the earlier 10⁹–10¹¹ guess).
  - Seven fixed relators: 7, 77, 12, 343, 343, 8, 30.
  - The long relator has 106 + (869n + 3289)·t letters, where n ≈ 6.6·10⁸ is the alphabet and t = 2³³. That is about
    5·10²¹ letters, plausibly in the range 5·10²⁰–5·10²¹.
  - So `klrSource` is explicitly defined, but its entries run to roughly 10²¹ bits: not printable.
