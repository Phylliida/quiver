# GIUP journal

## GIUP2 (new task, 2026-12-07)
Goal: PAPER-DRAFT main theorem fully formal in cost model: (1) costed reduction weighted-digraph (skew int matrix)
iso → SimpleGraph iso on Fin m (edge gadgets), so meqViaIso ∘ it uses a GI oracle; (2) costed reduction GI → GI on
min-degree ≥ 3 graphs, and lower bound GI → mutation equivalence (costed, computable) via quiverOfGraph and
CK.mutEquiv_quiverOfGraph_iff; (3) end-to-end theorem both directions; (4) if feasible, oracle calls ≤ n².
Status: DONE 2026-12-07. Headline `GIUp.meq_polyEquiv_GI` (Final2.lean), standard axioms only.
Build: `cd lean && lake build QuiverMutation.GIUp.CheckAxioms2` (16 theorems checked). New files (1584 lines):
GraphEnc, Gadget, GadgetIso, GadgetRed, Join, Lower, Queries2, EndToEnd, Final2, CheckAxioms2. No warnings.
Demo (lean/old/GIUp/EvalDemo2.lean): gadget graph of A2 (s=2) has 100 nodes, 87 edges (checked by hand);
giToMeq triangle/triangle has size 28 (K7: 7 + 21), triangle/path → (0, A2) of size 2.
Conventions: transl x R = run x with each oracle call replaced by subroutine R (value x.val, cost x.cost + Σ R-costs,
queries = R's queries); isoStep charges cGad (gadget construction, formula documented) + 2N² (writing the GI query);
giToMeqC/join4C are ⟨value, explicit step formula⟩ like rootsC.
Plan GIUP2:
* Graphs as 0/1 integer matrices (reuse OCosted/Query): sgOf A := SimpleGraph.fromRel (A i j ≠ 0); IsAdjMat;
  GIOracle gi := ∀ m A A', IsAdjMat A → IsAdjMat A' → (gi m A A' = true ↔ Nonempty (sgOf A ≃g sgOf A')).
* (1) Gadget (GIUp/Gadget.lean): nodes vert u | pad u k (P=3s+3) | tl u v | hd u v | hl u v | arc u v |
  bit u v j (j<s) | leaf u v j k (K=3s+1), ALL ordered pairs (u,v). Edges: vert u–pad u k, vert u–tl u v, tl–arc,
  arc–hd, hd u v–vert v, hd–hl, arc–bit, bit u v j–leaf k iff k < s+2+2j+b (b = bit j of w u v = max(A u v,0)).
  Degrees: vert P+2m, tl 2, hd 3, arc s+2, bit s+3+2j+b, pad/hl/leaf ≤1 (s≥2) ⇒ iso preserves kinds ⇒
  π on vert nodes, arcs map to arcs (π u, π v), bits equal ⇒ w' (π u)(π v) = w u v ⇒ (skew) relabel.
  Encoding GNode ≃ Fin N computably via Sum/Prod of Fin + finSumFinEquiv/finProdFinEquiv.
* Composition: transl (x : OCosted α) (R : Query → OCosted Bool) adds R-cost per query, replaces queries.
* (2a) join4 = four times "add a universal vertex" (Option / finSuccEquivLast); converse via swap of two
  universal vertices + Equiv.removeNone. Min degree ≥ 3: the 4 top vertices are universal.
* (2b) computable Q(A) from edge list of join4 graph; eG from list (noncomputable, proof only) to apply
  CK.mutEquiv_quiverOfGraph_iff; different edge counts ⇒ output (0₂, A2).
* (4) n² calls: Σ_{roots} |component| = n.
Progress GIUP2:
- Built GIUp/GraphEnc.lean (sgOf, IsAdjMat, GIOracle, adjMat, sgOf_adjMat_iso, Iso.degree_eq'),
  GIUp/Gadget.lean (GNode, gEnc computable, eB/gG, adj_* lemmas, degree_eq), GIUp/GadgetIso.lean
  (kind_of_dg, gadget_reverse, gadgetIso, gadget_iff, wOf, wOf_relabel_iff, wOf_lt). All build, no warnings.
- Built GIUp/GadgetRed.lean (gadS, gadMat, gadMat_iff, cGad, isoStep, isoOfGI, isoOracle_of_GI, transl, meqViaGI,
  meqViaGI_iff, queries_meqViaGI_length/_mem, meqViaGI_queries_size, meqViaGI_cost_le (structured)),
  GIUp/Join.lean (plusG, swapIso, plus_iff, joinU, join4, join4_iff, three_le_degree_join4),
  GIUp/Lower.lean (edgesOf, quivN, edgeEquivN, quivN_eq, giToMeq, giToMeq_iff, _skew, _fst_acyclic, _size, _abs).
- Next: costed versions (giToMeqC with cost formula), closed-form polynomial for meqViaGI, n² query count,
  EndToEnd.lean.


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
