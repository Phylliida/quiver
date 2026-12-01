# Collatz in quiver mutation (Lean, standard axioms only)

Source idea: external prover log `prover-logs/collatz quiver.txt`, lines ~529–1012. The soundness proof is the 1-D
analogue of our Aanderaa–Cohen argument (`WordProblem/BaseGroup`, `HNN`, `Tower`, `AanderaaCohen`).

| file | result |
|---|---|
| `Collatz/Map.lean` | `collatz n = if n % 2 = 0 then n/2 else 3n+1`; `natCast_mem_compOne_iff`: the undirected component of 1 under `2k ↔ k`, `2k+1 ↔ 6k+4` meets ℕ exactly in the integers that reach 1 |
| `Collatz/Base.lean` | 1-D base group `FreeGroup ℤ ⋊ Multiplicative ℤ` (`b_n = aⁿ b a⁻ⁿ`), affine maps, goodness |
| `Collatz/Group.lean` | HNN tower (t: `b_{2k} ↦ b_k`, s: `b_{2k+1} ↦ b_{6k+4}`), c-extension; `collatz_ac_main` |
| `Collatz/Presentation.lean` | `G_C = ⟨a,b,t,s,c \| 7 relators⟩` (`collatzRels`); **`isTrivial_collatz_iff : IsTrivial collatzRels [c, aⁿbaⁿ⁻¹] ↔ ∃ k, collatz^[k] n = 1`**; `[c,b] ≠ 1` |
| `Collatz/FiniteQuotients.lean` | **`finite_quotient_comm`**: every hom to a finite group kills `[c, b_n]` for every integer n (whether or not n reaches 1); `not_residuallyFinite` |
| `Collatz/Quiver.lean` | `collatz_quiver_iff'`: `(∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource (collatzTarget n)`, **199 vertices** (two generators + SC1); direct 5-generator family 391; linear-time evaluator `collatzTarget_eq_fast` (entries ≈ 190 digits for n = 1) |
| `Collatz/QuiverSC2.lean` | `collatz_quiverSC2_iff` with SC2: **196 vertices** (`collatzSC2_size`) |

Notes:
- Collatz itself is the Π₂ statement `∀ n ≥ 1, MutEquiv collatzSourceSC2 (collatzTargetSC2 n)`: one fixed source,
  a computable family of targets.
- Finite-quotient blindness: no finite quotient (hence, by Mal'cev, no finite-dimensional linear representation) of
  `G_C` can distinguish a Collatz counterexample in this encoding.
- Not formalized (from the log): the 98-vertex small-cancellation version (needs the free-product C'(1/6) embedding
  theorem; entries up to ~1,900 digits) and its congruence-approximation corollary.
