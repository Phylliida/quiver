# Collatz formalization journal

## 2026-11-30 start
- Task: C1..C5 Collatz group theorem + quiver family in lean/QuiverMutation/Collatz/.
- Step 1: survey existing WordProblem files and prover log.
- read BaseGroup/HNN/Tower
- read AanderaaCohen, Presentation, Defs
- read TwoGen, InstanceSC1
- check lakefile, scratch-M smoke test, Mathlib EqvGen
- looking for fast wmat evaluators in Exec
- grep Mathlib API (EqvGen, orderOf_pow, Nat.div_eq_self)

## Plan (after survey)
- Map.lean: `collatz : ℕ → ℕ`, integer step `CStep m n := m = 2n ∨ ∃k, m = 2k+1 ∧ n = 6k+4`,
  `compOne := {n | EqvGen CStep n 1}`, `natCast_mem_compOne_iff : (p:ℤ) ∈ compOne ↔ ∃ k, collatz^[k] p = 1`
  (holds for ALL p : ℕ incl. 0, since 0's component is {0}).
- Base.lean: B = FreeGroup ℤ ⋊ Mult ℤ, action of w ↦ of (w+v) so bb n = A^n B0 A^-n; θ M c; Cl/retr/TS; liftB/hom_ext_B.
- Group.lean: data t: θ 1 0 ↦ θ 2 0 (t a t⁻¹ = a², t b t⁻¹ = b), s: θ 6 4 ↦ θ 2 1 (s a⁶ s⁻¹ = a², s b₄ s⁻¹ = b₁);
  tower letter 0 = t, 1 = s; tGen = ⟨emb b₁, t, s⟩; CG = HNN(tGen, id).
- Presentation: Fin 5 = a b t s c. Relators x⁻¹ u x v⁻¹ and c u c⁻¹ u⁻¹.
- FiniteQuotients: elementary (orderOf a coprime to 6, Bezout, translation by 1).
- Quiver: srcQ via quiverOfSC1 (repNP 1) (twoGenRels collatzRels); sizes 199 / 391 (NSC1_eq').
  NOTE: entries of wmat are List.prod of function-matrices => 2^|w| time; data rows of the
  target need a fast verified evaluator for a real smoke test (Exec/Export.lean has w4 for old wmat).
- build Collatz.Map
- build Collatz.Base
- fix Base errors, rebuild
- fix shiftAut map_mul
- C1 done (Base builds clean). build Collatz.Group
- fix datum goodness via generic datum_good
- C2 done: Group.lean builds clean (collatz_ac_main : t*bG n = bG n*t ↔ n ∈ compOne; collatz_group_iff for n:ℕ).
- writing C3 Presentation.lean (gens ga gb gt gs gc = 0..4; conjRel x u v = x⁻¹ u x v⁻¹; commC u = c u c⁻¹ u⁻¹)
- build Collatz.Presentation (first attempt)
- fix bnWord eval, open scoped commutatorElement
- C3 done (Presentation builds clean). C4: checking lemma names
- build Collatz.FiniteQuotients (first attempt)
- fix FiniteQuotients round 1
- C4 builds; confirming + axioms check in scratch-CZ
- C4 done, axioms clean. Starting C5: reading quiverOfSC1m layout
- C5 design: collatzSource/Target via quiverOfSC1 (repNP 1) (twoGenRels collatzRels); sizes via NSC1_eq'.
  Layout: main 0..191 (index 4i+2b+e, normal i = p/4; normals 0..5 short, 6..47 relator words = long),
  markers 192-193, data 194-197, guard 198. Raw entries cheap only when no long word is involved;
  target data rows need wmat of commWP (~1000+ letters) => 2^len raw. Plan: generic fold `wfast`
  (M2 data) with toMat_wfast = ρ.wmat, proven `collatzTarget_eq_fast`, and #eval data rows via it.
- build Collatz.Quiver (first attempt)
- open Matrix for *ᵥ, rebuild
- fix collatzSource_eq_fast via Lam_one_one
- tidy evals; rebuild Quiver
- axioms check for C5
- append axiom-check comments to files; final build

## 2026-11-30 — all milestones C1–C5 done (final targeted `lake build` of the 6 modules: clean, no warnings)
Files (all new, `lean/QuiverMutation/Collatz/`):
- `Map.lean`: `collatz`, `CStep`, `compOne`, `natCast_mem_compOne_iff : (p:ℤ) ∈ compOne ↔ ∃ k, collatz^[k] p = 1`
  (all p : ℕ), `zero_not_mem_compOne`.
- `Base.lean` (C1): `B = FreeGroup ℤ ⋊ Mult ℤ`, `bb_eq : bb n = A^n * B0 * A^(-n)`, `θ M c`, `θ_injective`,
  `Cl`/`retr`/`TS`, `θ_mem_TS_iff_of_preimage`, `liftB`, `hom_ext_B`.
- `Group.lean` (C2): `datum`, `collatzTower` (letter 0 = t, 1 = s), `tGen = ⟨b₁,t,s⟩`, `CG`,
  `collatz_ac_main (n : ℤ) : t * bG n = bG n * t ↔ n ∈ compOne`, `collatz_group_iff (n : ℕ)`.
- `Presentation.lean` (C3): `collatzRels` (literal form `collatzRels_eq`), `collatzWord`, ψ/χ,
  `isTrivial_iff_evalW`, `isTrivial_collatz_iff (n) (_hn : 1 ≤ n)`, `isTrivial_collatzWord_iff'` (no hn),
  `not_isTrivial_collatzWord_zero`, integer form `comm_bP_eq_one_iff (n : ℤ) : ⁅pg gc, bP n⁆ = 1 ↔ n ∈ compOne`.
- `FiniteQuotients.lean` (C4): `comm_all_of_rels` (pure group theory), `comm_of_isOfFinOrder`,
  `finite_quotient_comm`, `finite_quotient_collatzWord`, `evalW_collatzWord_eq_one_of_finite`,
  `not_residuallyFinite`.
- `Quiver.lean` (C5): `collatzSource`, `collatzTarget n` (via `quiverOfSC1 (repNP 1) (twoGenRels collatzRels)`),
  `collatz_quiver_iff (n) (_hn : 1 ≤ n)`, `collatz_quiver_iff'`, `collatzQuiver_size : NSC1 collatzRels2 = 199`,
  `collatz_mTP = 48`; direct family `collatzSource5/collatzTarget5`, `collatz_quiver5_iff`,
  `collatzQuiver5_size = 391`; verified fast evaluator `wfast`/`toMat_wfast`, `collatzSource_eq_fast`,
  `collatzTarget_eq_fast`; #evals (sizes, raw cheap entries, data rows of source and targets n=1,3).
Axioms: only propext/Classical.choice/Quot.sound (scratch-CZ/Axioms1.lean, Axioms2.lean).
Findings: every requested statement is true as written; `1 ≤ n` is not needed (both sides false at n = 0).
Raw-evaluation caveat: data rows of `collatzTarget n` are infeasible through the committed `wmat`
(2^|w|); evaluated through the proven-equal fast versions instead (entries ~190 digits for n=1, ~375 for n=3).

## 2026-11-30 — Follow-up: exporter `lake exe collatzquiver`
- Task: fast evaluator for SC2 (+ SC1, generic if cheap), Exec/ExportCollatz.lean main, lakefile stanza,
  docs/collatz/check_export.py, examples, README usage.
- Step 1: read Collatz/QuiverSC2.lean and Exec srcQSC2two/tgtQSC2two.
- read FrameQ EmatQ, noMark, scale/lamG
- check SCGuard notion of frozen/guard; check existing exe object files
- Design: Fast2.lean generic over ρ, rels: normalsOf (List M2, shared), vOf (getD), dataOf ns L,
  fastSC1/fastSC2 ns L; equalities quiverOfSC{1,2}_{XTP,YTP}_eq; Collatz instances
  collatzSourceSC2_eq_fast, collatzTargetSC2_eq_fast, collatzSource_eq_fastG, collatzTarget_eq_fastG.
  Layout SC2: main 0..191, data 192..195 (no markers/guard). SC1: markers 192,193, data 194..197, guard 198.
- writing Fast2.lean
- build Collatz.Fast2
- Fast2 builds; raw == fast on cheap entries. Writing Exec/ExportCollatz.lean
- add lakefile stanza; build Exec.ExportCollatz module
- ExportCollatz module builds (before binary addition). Lakefile stanza added (only committed-file edit).
- Coordinator addition: binary spelling. Plan: Collatz/Binary.lean with Horner word
  binW 0 = [], binW 1 = [a], binW (n+2) = a^{n%2} t binW((n+2)/2) t⁻¹ (freely reduced, length ≤ 3 log2 n + 1),
  collatzWordBin n = commC (binW n ++ b :: invWord (binW n)); evalW_binW (t a = a² t ⇒ a^n);
  isTrivial_collatzWordBin_iff via evalW pg equality. Then Fast2: collatzTargetBinSC2 / collatzTargetBin (SC1),
  iff theorems, fast versions; exporter default binary, --unary.
- build Collatz.Binary
- Fast2: binary targets added; build
- build ExportCollatz module + exe collatzquiver
- run exe smoke tests
- fix usage string; rebuild exe; rerun smoke tests with bash time
- First exe timings: source 7.5 s, bin n=27 11 s, unary 27 18 s, bin 10^9 74 s (13.9 MB, 7464 digits).
  Diagnosis: per-entry recomputation (mTP rels inside the matrix closure; target matrix L apparently
  copied into the specialized List.map body). Fix: @[noinline] row functions taking m and L as parameters.
  Also: Python json needs sys.set_int_max_str_digits(0) for > 4300-digit entries.
- rebuild exe with noinline row functions
- instrument main timings (L / entries / JSON)
- Timing breakdown: entries 0.4 s; JSON rendering dominates (Nat.repr is quadratic: 68 s for 10^9).
  Plan: divide-and-conquer decimal conversion; check how hard a proof vs runtime round-trip check is.
- reading core Nat.toDigits lemmas for a verified fast decimal printer
- Writing Collatz/Decimal.lean: padDigits, toDigits_mul_pow_add (via core toDigits_append_toDigits),
  padDigits_add, padFast/digitsFast (divide and conquer) with proofs = Nat.toDigits 10; intReprFast = toString.
- build Collatz.Decimal
- fix Decimal proofs
- exporter uses verified fast printer; rebuild exe and time
- Fast printer: 10^9 export 68.8 s -> 3.9 s; source 0.8 s; bin 27 1.1 s; unary 27 1.4 s (same byte sizes).
- Writing docs/collatz/check_export.py (skew, even, N, data-only differences, raw #eval cross-checks,
  SC1/SC2 data-row proportionality, bin==unary for n=0,1, timings/max digits table).
- run check_export.py
- checks pass; writing examples to docs/collatz/examples
- update docs/collatz/README.md (table rows + exporter usage)
- measure binary vs unary crossover
- README crossover numbers fixed; axioms check for Fast2/Binary/Decimal/Exec
- axiom comments added; final targeted builds + exe
- final run of check_export.py after final build

## 2026-11-30 — exporter done
New files: Collatz/Binary.lean, Collatz/Decimal.lean, Collatz/Fast2.lean, Exec/ExportCollatz.lean,
docs/collatz/check_export.py, docs/collatz/examples/{sc2_source,sc2_target_n0,n1,n3,n27}.json.
Edited: lean/lakefile.lean (one `lean_exe collatzquiver` stanza), docs/collatz/README.md (table + usage).
Final: targeted lake build of the 4 new modules + `lake build QuiverMutation.Exec.ExportCollatz` + `lake build
collatzquiver` clean; check_export.py ALL CHECKS PASSED; axioms standard (scratch-CZ/Axioms3.lean).
Timings (whole process): source 1.3 s; binary n=0/1/3/27 1.3–1.6 s; 2^20 2.3 s; 10^9 4.3 s; unary 27 1.9 s.
Max digits: source 231; binary n=1/3/27/2^20/10^9: 356/641/1465/4606/7626; unary 1/3/27: 356/539/2736.
