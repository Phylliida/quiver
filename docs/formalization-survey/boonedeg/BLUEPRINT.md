# BOONEDEG blueprint: Boone's uniform degree theorem, then the Σ⁰₃ corollary

## 0. Statements (Lean targets)

`W e n :⟺ ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom` (CEFam convention, `Sigma3.lean`).

**Theorem BD (Boone 1966, Clapham 1967, Fridman; Aanderaa–Cohen 1980 Thm 2 + Thm 5 for the modular-machine
route).**
```
theorem boone_uniform_degree :
  ∃ (k : ℕ) (R₀ : List (Word k)) (q : ℕ → Word k), Computable q ∧
    ∀ e, TuringEquivalent (CEFam.chiP (IsTrivial (R₀ ++ [q e]))) (CEFam.chiP (W e))
```
(one fixed generator set and fixed relators; only the last relator depends on `e`; `R e := R₀ ++ [q e]` is
computable in `e`). Extras: the many-one half is uniform (`∃ f, Computable₂ f ∧ W e n ↔ IsTrivial (R e) (f e n)`),
and the corollary `∀ W, REPred W → ∃ e, …`.

**Corollary S3.** `DecWP := {P = (k, R) : finite presentation | ComputablePred (IsTrivial R)}` (presentations coded
as `ℕ × List (List (ℕ × Bool))`, validity primrec) is Σ⁰₃-complete (`CEFam.Sigma3Complete`), and so is
`{e | ComputablePred (IsTrivial (R e))}` (= REC). Proof pattern of `CEFam/IndexSet.lean`: upper bound
`computablePred_iff_code` + Σ¹ of the word problem (Ren `word_problem_enumerable`); lower bound
`Aset_computable_iff` + Theorem BD (`TuringEquivalent` preserves `ComputablePred`, via
`Nat.RecursiveIn.partrec_of_oracle`). **ICE version**: if `IceComp.theoremA` (both directions) is in the library
when this is reached, add `{e | ComputablePred (IceReach … (BP (R e)))}` Σ⁰₃-complete (one more `≡_T` link).

## 1. Why neither existing route works directly

* Track N (`novikovBoone`, `simMachine univTable`, A–C group `AC mm`): the k-subgroup sees the halting set of
  the modular machine over **all** of `ℤ²`, and for a universal machine every garbage configuration can simulate
  an arbitrary computation, so `WP(AC univMM) ≡ 0'`. A–C (Thm 2(ii)) get "every degree" by citing
  Börger/Overbeek for a Turing machine whose all-configuration halting set has a prescribed degree — that
  machine has to be built. Also the upper bound `WP ≤_T Halting` (A–C Thm 5 / Kalorkoti) is not in the library.
* Higman/Clapham (Ren's `higman_embedding`): degree preservation would need an analysis of the whole benign-
  subgroup construction. Infeasible.

## 2. Route

Use `WordProblem.AffineReach` (rules = pairs of affine embeddings `ℤʳ → ℤᵈ`; `Pres rules goal`;
`trivial_iff_connected : IsTrivial (rels rules goal) (queryWord p) ↔ Connected rules p goal`, Connected = EqvGen).

* **(B) a tame affine system** `rules` (fixed, 9 coordinates) and goals `goal_e` with
  `Comp_e := {x | Connected rules x goal_e}` satisfying `W e ≤_m Comp_e` and `Comp_e ≤_T W e` with ONE query.
* **(A) generic upper bound** for AffineReach presentations whose rules are *coordinate rules* (each parameter
  coordinate goes to one target coordinate with a nonzero scale; other target coordinates constant):
  `chiP (IsTrivial (rels rules goal)) ≤_T chiP (Connected rules · goal)` (in fact a truth-table reduction).
* Chain: `WP(R e) ≤_T Comp_e ≤_T W e` and `W e ≤_m Comp_e ≤_m WP(R e)` (queryWord). `R e = rels rules goal_e`
  differs from `rels rules 0` only in the last relator `queryWord goal_e`.

### (B) The tame system (the new idea replacing Börger/Overbeek)

Universal part: choose (classically) a `ToPartrec.Code V` with
`(V.eval [m]).Dom ↔ ∃ n e, m = m(n,e) ∧ W e n`-on-the-family, where `m(n,e)` has MSB-first binary digits
`1^{n+1} 0 1^e`, i.e. `m(n,e) = (2^{n+1}-1)·2^{e+1} + 2^e - 1` (V: rfind the unique `(n,e)` with `m(n,e) = m`, then
`eval`). `T := Exec.tableOf V` (`tableOf_spec`), `U := simMachine T` (fixed modular machine, modulus `M`).
`sim_halts_iff`: `U` reaches `(0,0)` from `Y(n,e) := (stD 0, tapeVal (T.input m(n,e)))` iff `W e n`.
Key arithmetic fact: inserting a bit `s` right after `d₀` on the input tape is the affine map
`A_s : Mρ + (d₀+1) ↦ M²ρ + M(s+1) + d₀+1` on `β`, so `Y(n,e)` is built from `(stD 0, d₀+1)` by
`A₁^e`, then `A₁ ∘ A₀`, then `A₁^n`.

Coordinates `(ph, α, β, E, Ē, P, P̄, τ, τ̄) ∈ ℤ⁹`; counters in base 3, `un j := (3^j-1)/2`, pop `3x+1 ↦ x`.
Barred coordinates are **inert copies** (never changed before ERASE). Rules (all coordinate rules):

| rule | source → target |
|---|---|
| link | `(0,0,0,a,a,b,b,c,c) ~ (0,0,0,a,a,b,b,3c+1,3c+1)` (clock links, the only non-functional rule) |
| start | `(0,0,0,a,a,b,b,c,c) → (1, stD 0, d₀+1, a,a,b,b,c,c)` |
| BE pop / end | ph 1: `E=3e'+1`: `β ↦ A₁β`, `E ↦ e'`; `E=0`: `β ↦ A₁A₀β`, ph 2 |
| BP pop / end | ph 2: `P=3p'+1`: `β ↦ A₁β`, `P ↦ p'`; `P=0`: ph 3 |
| run_q (q ∈ U.quads) | ph 3, `E=P=0`, `τ=3τ'+1`: `(α,β) ↦ U`-step via `q`, `τ ↦ τ'` |
| accept | `(3,0,0,0,Ē,0,P̄,0,τ̄) → (4,0,0,0,Ē,0,P̄,0,τ̄)` (exact zero tests via constant coordinates) |
| erase | ph 4: pop `P̄`, then (at `P̄=0`) pop `τ̄` |

`goal_e := (4,0,0,0,un e,0,0,0,0)` (terminal). `σ(Ē,P̄,τ̄) := (0,0,0,Ē,Ē,P̄,P̄,τ̄,τ̄)`.

Facts: all non-link rules form the graph of a partial function `F` (source images pairwise disjoint);
the potential `Φ = 5 - ph + |E|+|P|+|τ|+|P̄|+|τ̄|` strictly decreases, so `end x := F'^[Φ x] x` is terminal.
From `σ(un e, un n, un t)` the run ends at `goal_e` iff `U` reaches `(0,0)` from `Y(n,e)` in exactly `t` steps;
from any `σ(Ē,P̄,τ̄)` the run either ends at some `goal_{e'}` (then `Ē,P̄,τ̄` are `un`-values and the run was a
success) or at a terminal carrying the same `(Ē,P̄,τ̄)` (inertness).

**Decision with one query**:
`D_e x :⟺ end x = goal_e ∨ (end σ(Ē_z,P̄_z,τ̄_z) = z ∧ Ē_z = un e ∧ P̄_z = un n ∧ τ̄_z ∈ range un ∧ W e n)`,
`z = end x`. Lemma: `D_e` is invariant under every rule step (F-steps: same `end`; links:
`D_e σ(Ē,P̄,τ̄) ↔ Ē = un e ∧ P̄ = un n ∧ τ̄ ∈ range un ∧ W e n`, invariant under `τ̄ ↦ 3τ̄+1`), `D_e goal_e`, and
`D_e x → Connected x goal_e` (walk to `z`, back to `σ`, along links to the halting time, forward to `goal_e`).
Hence `Connected x goal_e ↔ D_e x`, `W e n ↔ Connected σ(un e, un n, 0) goal_e`, and
`Comp_e ≤_T W e` by `CEFam.reducible_one_query`.

### (A) Generic upper bound `WP(Pres rules goal) ≤_tt Connected(·, goal)`

1. `Pres ≅ Model` (inverse hom `Model → Pres` via `towerLift`, `AffineBase.lift`, `HNNExtension.lift`), so
   `IsTrivial w ↔ evalW modelGens w = 1`. (AffineReach's `model_relators` etc. are private: local copies.)
2. Base normal forms: `Base d = F(ℤᵈ) ⋊ ℤᵈ`, data `(L, v)` with `L` reduced (`FreeGroup.reduce` is a foldr),
   multiplication/inverse/evaluation.
3. Coordinate rules: membership in `src.hom.range` / `dst.hom.range` (vector in lattice, labels in the affine
   image), and `φ` computed coordinate-wise.
4. Tower = multi-letter HNN of `Base` (iterated `tower`): multi-words `(g₀, [(sᵢ, εᵢ, gᵢ)])`, one-pass stack
   pinch reduction, **multi-letter Britton** (reduced, ≥1 letter ⟹ value ∉ `emb.range`) by induction on the
   rule list from Mathlib's `ReducedWord.toList_eq_nil_of_mem_of_range` (outer letter segments are reduced
   one-letter words because inner segments with letters are not in `Base`, by induction).
5. `marked = ⟨emb B, letters⟩`, `B = F(Comp)` good for all rules. **Membership algorithm** on a reduced
   multi-word: left to right, at each letter `s^ε` take the canonical witness `c ∈ A(s,¬ε)` (strip the longest
   label suffix lying in the rule's affine image, requires `v ∈ L`), push it through; output
   `(cond, labels)` with `h ∈ marked ↔ cond ∧ ∀ p ∈ labels, p ∈ Comp`. Soundness: explicit factorization.
   Completeness: an element of `marked` has a reduced multi-word with all pieces in `B` (reduction preserves
   `B` by goodness); comparing with `h` by Britton forces a pinch at the junction, which gives a witness; the
   canonical witness then works (free-group lemma: `w ∈ F(S)F(P)` iff the reduced word splits as `S`-prefix ·
   `P`-suffix).
6. k-level (`φ = id`): segments `h₀ k^{ε₁} h₁ …`; pinch pieces are products of contiguous blocks, so the
   queries are `labels(block a..b)` for all `a ≤ b` — **non-adaptive**; stack reduction + Mathlib Britton.
7. tt-lemma (generalizes IceComp `turing_of_or`): if `qs, H` computable and `p a ↔ H a ((qs a).map r) = true`,
   then `chiP p ≤_T chiP r`.
8. Primrec/Computable proofs of `qs`, `H` (foldl/foldr stack passes, `Fin d → ℤ` via `Primrec.fin_curry`,
   `Tang/IntPrimrec`).

## 3. Files (`lean/QuiverMutation/BooneDeg/`) and estimates

| file | content | est. lines |
|---|---|---|
| `Oracle.lean` | tt-lemma, int div/mod primrec helpers | 200 |
| `Machine.lean` | `m(n,e)`, V, T, U, `A_s` = bit insertion, `Y(n,e)`, halting ↔ `W e n`, exact halting time | 350 |
| `System.lean` | coordinate rules → `AffineReach.Rule 9`, the rule list, `F`, every rule step is an F-step/link and conversely | 600 |
| `Run.lean` | potential, `end`, run of `σ`, inertness, success characterization | 600 |
| `Decide.lean` | `D_e`, invariance, `Connected ↔ D_e`, computability of `end`, `Comp_e ≤_T W e`, `W e ≤_m Comp_e` | 500 |
| `PresIso.lean` | `Model → Pres`, `IsTrivial ↔ evalW modelGens = 1` | 300 |
| `BaseNF.lean` | Base normal forms, free-group split lemma, coordinate-rule membership and `φ` | 500 |
| `TowerNF.lean` | multi-words, stack reduction, multi-letter Britton, tower WP | 700 |
| `Marked.lean` | goodness, membership algorithm, soundness/completeness | 650 |
| `KLevel.lean` | k-level reduction, `IsTrivial ↔ H w answers` | 450 |
| `Prim*.lean` | primrec of all algorithm pieces | 1200 |
| `Main.lean` | Theorem BD + extras | 150 |
| `IndexSet.lean` | Corollary S3 (+ ICE version if available) | 300 |
| `CheckAxioms.lean` | `#print axioms` | 30 |

Total ≈ 6.5k lines. Order: Machine → System → Run → Decide (B, ≈2k, gives the many-one half and
`Comp_e ≡_T W e`), then PresIso → BaseNF → TowerNF → Marked → KLevel → Prim → Main → IndexSet.

## 4. Risks

* Primrec plumbing is the largest single cost (data `List (Vec d × Bool) × Vec d`, nested stack passes).
* Mathlib `FreeGroup.reduce`/`toWord` API gaps (split lemma, `toWord` of `map` by an injective map).
* `U` is a fixed but noncomputably chosen machine (V via `Classical.choose`); the presentation is a constant, so
  `Computable q` only involves `queryWord goal_e`. No evaluation of the (astronomically large) relator list
  is ever needed.
