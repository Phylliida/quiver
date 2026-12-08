# GIUP journal

## Goal
Upper bound of PAPER-DRAFT in the library's cost model: computable `meqViaIso` (oracle `iso : (m:ℕ) → Mat m → Mat m → Bool`
+ correctness hypothesis on iso), `meqViaIso … = true ↔ MutEquiv B B'` when B mutation-acyclic (NO when B' not), with
polynomial bounds in (n, bitsize) on: cost excluding oracle calls, number of oracle calls, size of each query.
Lean dir: lean/QuiverMutation/GIUp/. Standard axioms, unconditional.

## Current state
- 2026-12-07 DONE: `GIUp.mutEquiv_reduces_to_iso` (Final.lean) builds, standard axioms only.
  Build: `cd lean && lake build QuiverMutation.GIUp.CheckAxioms`. 12 files, ~2250 lines, no warnings.
  Computability: lean/old/GIUp/EvalDemo.lean (`lake env lean`): with a brute-force oracle, A2~A2^op true,
  A2~A1×A1 false, A3 orientations true, A3~oriented 3-cycle true, Kronecker~A2 false. (A wild #eval, EvalWild.lean,
  does not finish in 300 s: the library's wild decider has huge closed-form parameters; irrelevant to proofs.)
  Helper build script retired to lean/old/GIUp/build.sh. Final report sent.
- 2026-12-07: started; reading library (cost model in DecideFinal / E2E).
- Built: GIUp/Twist.lean (Tw invariant, tw_of_reflTransGen, eq_of_tw = Pretzel uniqueness, ranked_of_reflTransGen),
  GIUp/Canon.lean (pushC/canonC, canonC_sources, canonC_refl/_ranked/_abs, cost_canonC_le), GIUp/HME.lean
  (reidx, HME equivalence, hme_iff_mutEquiv(_cast)). Build helper: GIUp/build.sh <Module>.
- Built: GIUp/Comps.lean (closure = least closed set, roots/rootOf/blk, MatchF, match_of_mutEquiv,
  mutEquiv_of_match, mutEquiv_iff_listMatch), GIUp/Oracle.lean (OCosted monad, ask, IsoOracle spec on skew
  inputs), GIUp/Greedy.lean (findO, greedyO, greedyO_iff for difunctional R, cost/queries bounds),
  GIUp/Test.lean (testT, testT_iff via CK + eq_of_tw, cost/queries bounds).
- Built: GIUp/Reps.lean (firstL/anyLO mirrors; certStageO/runOneO/runSeedO/decidePWO; pivotO/extO/decideUnitO;
  connRepO with connRepO_mirror (val.isSome & cost equal to decideConnC unitDecider.D), connRepO_sound,
  connRepO_isSome, cost_connRepO_le ≤ PU + PolW'; abs_le_of_acyclic_rep ≤ max (wT n β) 2).
- Built: GIUp/Main.lean: rootsC, repOf/repsC, meqViaIso; meqViaIso_iff (↔ MutationAcyclic B ∧ MutEquiv B B'),
  meqViaIso_iff_of_mutationAcyclic, meqViaIso_of_not_mutationAcyclic, meqViaIso_queries_length (≤ n·n·n),
  meqViaIso_queries_mem / meqViaIso_queries_size (size ≤ n, skew, entry bit size ≤ (n+1)(s+2)).
- Built: GIUp/Cost.lean (meqViaIso_cost ≤ (n+s+3)^274), GIUp/Final.lean (mutEquiv_reduces_to_iso bundle),
  GIUp/CheckAxioms.lean (17 theorems, all [propext, Classical.choice, Quot.sound]).
- Cost-model notes: rootsC/repsC are ⟨value, cost⟩ with explicit per-item charges (same pattern as the library's
  `DecideW.tupC`); Option-returning decider layers mirror the Bool layers tick-for-tick (cost equality proved);
  `ask` charges 2m² for writing a query. All matrices handled by my part have entries ≤ qBound n β (bit size
  ≤ (n+1)(s+2)), so unit-cost arithmetic is honest there.

## Plan
Key idea (2026-12-07): replace slope references by a purely combinatorial canonical form valid for ALL connected
acyclic quivers (finite/affine/wild alike): the unique orientation in the sink/source-reflection class with a
chosen vertex v as the UNIQUE source (Pretzel 1986 / Gioan). By CK (`CK.mutEquiv_iff_reflEquiv`) acyclic C ~ C'
iff ReflEquiv. Then C ~ C' iff ∃ v' ∈ C', canon(C,0) ≅ canon(C',v') (≤ |C'| oracle calls, no rooted gadget needed:
iso maps unique source to unique source).
* Existence/algorithm: repeat "flip some source u ≠ v" (fuel n²). Invariant: push counts p : V → ℤ, p(v)=0, along
  every edge p(x)-p(y) ∈ {0,1} (orientation of edge determined by p-difference). Connected ⇒ values of p form an
  interval [0,M] ⇒ p ≤ n-1 ⇒ ≤ n(n-1) flips < n² fuel. End: acyclic ⇒ has a source ⇒ v unique source.
* Uniqueness: O1, O2 reflection-equivalent, both acyclic with unique source v. Invariant ∃ p with
  O1-edge x→y: (p x = p y ∧ same sign) ∨ (p x = p y + 1 ∧ flipped). p ≤ p(v) (reachability from unique source
  in O1, p nonincreasing along O1 paths). Min level set S: O2 edges leave S (lower→higher) so a source of O2|S
  (= O1|S, acyclic) is an O2-source ⇒ it is v ⇒ min = p(v) = max ⇒ p const ⇒ O2 = O1.
Pipeline: (1) Option-returning copies of decidePoly layers (unit branch: final matrix M' of extC; wild: c.B0 of
tryG') with cost = original cost; (2) per-component acyclic reps; size bound via smallSeed + CK (maxAbs is a
reflection/relabel invariant); (3) canon forms; (4) greedy matching (equivalence relation ⇒ greedy correct);
(5) oracle monad logging queries; final statement `meqViaIso iso B B' = true ↔ MutationAcyclic B ∧ MutEquiv B B'`.
Design decisions:
* Algorithm: run decidePoly on B and B' (gives MutationAcyclic for free); if both true: roots(B) = vertices r with
  r = min (closure B r); reps per root via Option-version of decideConnC (unit: final M' of extC; wild: B0 of
  certStageC'); greedy matching over roots lists with test T(rep r, rep' r') (oracle); answer.
* HME on Σ m, Mat m: ∃ e : Fin m ≃ Fin m', ∃ ks, mutateSeq ks A = fun a b => A' (e a) (e b).
* (Comp) MutEquiv B B' ↔ ∃ f : Fin n → Fin n bijective roots(B)→roots(B') with HME (blk B r) (blk B' (f r)).
  closure = minimal closed set ∋ r (skew) ⇒ invariant under mutation; relabel transports.
* Greedy for difunctional R: greedy t L L' = true ↔ ∃ l ~ L', Forall₂ R L l. Conv list form ↔ function form.
* Oracle monad OCosted: val, cost, queries : List (Σ m, Mat m × Mat m). iso spec on skew inputs:
  iso m A A' = true ↔ ∃ π, relabel π A = A'.
* Entry bound of reps: smallSeed_connected (max (wT m β) 2) + CK ⇒ |R i j| ≤ max (wT n β) 2.
Files (GIUp/): Oracle, Twist, Canon, HME, Comps, Greedy, Reps, Test, Main, CheckAxioms.

## Log
- 2026-12-07 start.
- 2026-12-07 FINAL. Deviation from the suggested route (documented): slope references are NOT used. The
  canonical form is the rooted push-down normal form (unique quiver in the reflection class with vertex v as only
  source), valid for all connected acyclic quivers (finite, affine, wild), computable by ≤ n² source reflections,
  no arithmetic in ℚ(ρ). Forest/cycle criteria are not needed either. Oracle calls ≤ n³ (paper says n²; the
  sharper count Σ_{pairs} |C'_j| ≤ n² is not formalized).
