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
