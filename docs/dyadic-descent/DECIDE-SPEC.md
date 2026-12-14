# DECIDE-SPEC: `decide(B)` of `mutation_acyclic_dyadic.py` vs the Lean library (DYAD2, Phase 1)

Source: `src-zip/mutation_acyclic_dyadic.py` (`decide`, `_connected`, `_extension_succeeds`, `_game`,
`_ancestors`, `_small`, `_select`, `_heights`, `_Frame`) and `src-zip/mutation_acyclic.py` (identical to the
repo-root file). Writeup pages 3-4 (`writeup/dyadic-descent.tex`).

Status legend: **=** same algorithm in Lean with proofs; **~** Lean object computes the same mathematical value by a
different algorithm (or is proved only on positive inputs); **missing**.

## 0. Control flow of `decide`

```
decide(B)      = all(_connected(B|C) for C in components(B))           # components: DFS, sorted lists
_connected(B)  = is_acyclic(B) or _extension_succeeds(B) or WILD(B)
WILD(B)        = σ := _select(B) (None -> False); U := U(B,σ);
                 bits := min(64, limit); loop:
                   w := _heights(σ, bits)
                   try V := _Frame(U, w, err = [bits < limit]).reduce(); return is_connected(sym V)
                   Obstruction  -> return False          (at ANY precision, also err = 1)
                   MorePrecision -> if bits == limit: return False else bits := min(2 bits, limit)
limit = bitlen(2n) + capExp(n) * bitlen(n(1+β)),  2^limit > 2n * capE n β
```

(sections 1-8 below are filled in as the audit proceeds)

## 1. Map: Python function -> Lean object/theorem

| Python | Lean | status |
|---|---|---|
| `check_skew` | hypothesis `IsSkew B` of the headline | n/a |
| `components` + `all(...)` | `Comp.closure B 0`, `Comp.subM`, recursion on the complement (`DecideTop.decideCompC` pattern); `mutationAcyclic_iff_split`, `Comp.isConnected_subM_closure`, `Comp.closed_closure` | **~** same components in the same order (component of the least remaining vertex first), same submatrices in sorted vertex order (`vlist = C.sort`); a 30-line wrapper `decideCompD` |
| `is_acyclic` (peel the least source) | no computable twin; `UnitAlgo.checkC` (rank `rk`) with `isAcyclic_of_checkC` | **missing**: transcribe source peeling, prove `↔ IsAcyclic` (small) |
| `_extension_succeeds`, `_game`, `_ancestors`, `_small` | `decideUnitC` (`UnitAlgoDefs.lean`) | **=** (see §2); `decideUnitC_sound`, `decideUnitC_complete` (+ `compSys_of` when `cartan Q0` PSD) |
| `_select`: `winding_order` | `Sel.lambdaOrder` (`SelectLambda.lean`) is a different algorithm (BFS-walk cochain `kap`, `bfIter` with `bfFuel`, never `None`); `windingorder_sound/complete` (`WindingOrder.lean`) cover step (3) only | **missing**: step (2) (chordless GF(2) basis, Gauss-Jordan over Q, integrality) and Python's Bellman-Ford (`n+1` rounds, negative cycle -> None) |
| `ExactOrder(B, o, dominance=False).type` | — | **missing** (see §3) |
| `perron_vectors(base)[0]` signs | `Sel.perronSign` (`goodRow` = first row of `adj(ρI-c)` with a nonzero entry, `zPoly` = `U^{-T}λ` in vertex coordinates, `sgnAt`) | **~** same vector; `sgnAt_spec` exact on transported orders only; Python's `0 in signs -> None` not in Lean |
| `orientation` flip + `linear_extension` (min-heap Kahn, lexicographically least) | `Sel.perronExt` (Bellman-Ford + `sortBy`), `perronExt_sameOr` | **missing**: Python's extension (different order, same orientation); proof `SameOr` when the orientation is acyclic |
| `selected.type == 'wild' and sign_test(selected, lp)` | `StOk` (`TheoremA.lean`) = `st_ok`; `two_test_iff_U`, `signTest_iff`, `select_stage` | **missing** checks (Lean `candidates` checks nothing) |
| `_heights` | Lean oracles (`ExactOracle.psiF`) are for `t = ρ^{1/q}` grid beacons | **missing** (§4) |
| `limit`, `exponent` | `capExp`, `capE` (`UserImpl/Cap/CapConst.lean`) | **=**; `2^limit > 2n·capE n β` (bitlength) |
| rounding guarantee `w·g_i ≥ nM > 0` | `CapSetup` (`capSetup_exists` needs `InScope β B σ`, `AdjBeaconOK U (sageS n) ψ`), `gvec_pos`, `gvec_le` (`M = capG`), `ratio_le` (`R = capRbar`), `capEL_le` (`capG·capRbar ≤ capE`, `n ≥ 2`, `β ≥ 1`) | **~** (§5): bridge dyadic `ψ` to Sage's beacon |
| `_Frame(U, w, err).reduce()` | DYAD1 `DyadicDescent/Spec.lean` | interface (§7) |
| `is_connected(sym(V))` | `Comp.closure` | small |
| YES certification (page 3) | `two_test_iff_U` / `two_test_sound`, `sign_test_from_U`; `sgnAt_spec` a posteriori; `coxeter_conj_of_gram`, `charpoly_eq_of_conj` | **~** (§6) |
| precision loop of `_connected` | — | **missing** (trivial fuel: `bits` strictly increases up to `limit`) |

## 2. `_extension_succeeds` vs `decideUnitC` (checked line by line)

* Guard on the input (`_small(B)` / `guardOK B`) and after every mutation (`_small` / `mutG`): same.
* `last` ranges over `0..n-1`; Python stops at the first success, Lean `anyL` evaluates all and ORs: same value.
* Insertions in index order of `others = V∖{last}` with `H = others[:k]` (`insLoop v (finRange n) ∅`, skipping
  `u = v`, `H` grows by `insert u I`): same.
* `_game` rounds `n³+1` (`fuel n = n^3+1`): round = done-test (`∀ i ∈ H, M d i ≤ 0`), pick the first `i ∈ H` (index
  order) with `z_i > 0` and `z = 0` on its strict `H`-ancestors (`pickB` over `List.finRange n`; `ancSet` = Python
  `_ancestors`: predecessor closure inside `H`); none: blocked with `positive[0]`; out of rounds: failed. Same.
* Ancestor clearing: first `k` (index order) in the ancestor set that is a source of `H`; none -> failed; mutate,
  recompute (`ancLoop` with fuel `n`). Python has no fuel; the fuel never binds: mutation at a source `k` of `H`
  changes only arrows at `k` inside `H` (no `j ∈ H` with `j -> k`), `k` becomes a sink of `H`, so the ancestor set of
  `i` loses `k` and gains nothing: at most `|H| < n` rounds. Then mutate `i` (`fireC`). Same.
* Final game `(V∖{last}, last)`; blocked -> the pivot game `(V∖{p}, p)` at the first `p ∈ others` with
  `z_p > 0` in the matrix at blocking (`pivotC`: first `p ≠ v` with `0 < M v p`). Same.
* Acceptance: Python `is_acyclic(current)`, Lean `checkC` (ranks `rk = n·#anc + i` increase along arrows). For skew
  `M` both are `IsAcyclic M` (sound: `isAcyclic_of_checkC`; complete: `i -> j` gives `anc(i) ⊊ anc(j)` in an acyclic
  quiver). Same value.
Conclusion: `_extension_succeeds(B) = (decideUnitC B).val` on every skew input; no new proof needed for the headline
(only `decideUnitC_sound` / `decideUnitC_complete`).

## 3. The exact real-algebraic layer (`ExactOrder`, `Rho`)

Python: Faddeev-LeVerrier `f, B_k` of `c = -U⁻¹Uᵀ`; strip cyclotomic factors (`'unit'` if nothing is left);
squarefree part `h`; Sturm isolation of the largest root of `h` in `(1, 1+max|h_i|]` (`'none'` if none); `ρ` simple
(`sign f'(ρ) ≠ 0`, else `'none'`); `lp`/`lm` = first row of `adj(ρI-c)` / `ρ^{n-1}adj(ρ⁻¹I-c)` with a nonzero entry
(integer polynomials in `ρ` mod `h`); `q = (lp+lm)U⁻¹(lp+lm)ᵀ`, `'none'` if `q(ρ) = 0`, flip `lm` if `q(ρ) < 0`.
`Rho.sign`: 48 bisections, then a gcd zero test, then bisection until decided.

Mathematical content (what the decision uses): `type = 'wild'` iff `f` has a real root `> 1`, the largest one `ρ`
is a simple root of `f`, and `β(lp+lm) ≠ 0` (`β = signForm`, `UserImpl/Model.lean`); all signs are exact signs at
`ρ`.

Lean: `LinAlg.berk`/`LinAlg.adjC` (Berkowitz; same polynomials as Faddeev-LeVerrier), `ExactOracle.rootTest`
bracketing (`rootTest_iff` needs dominance of `ρ` over the real parts of all roots), `Exact.signOf`/`sgnAt`
(`signOf_spec`/`sgnAt_spec`: exact under dominance + a positive eigenvector; at a transported order via
`seed_oracle_inputs`). No Sturm sequences, no gcd zero test in Lean.

**Proposed faithfulness level (needs coordinator OK):** transcribe every integer/combinatorial step literally and
realize the four exact primitives (largest real root > 1 + simplicity, exact sign of `p(ρ)`, the relative sign,
interval enclosures) with the Lean oracle, proving (a) unconditional soundness of what the YES proof uses (a real
root `> 1` certified by a sign change `f(lo) < 0 < f(hi)`, `lo ≥ 1`; every other sign is exact a posteriori because
a YES produces a frame `U = Lᵀ V L` with `V` connected wild acyclic, which gives the hypotheses of `sgnAt_spec`),
(b) exactness on positive instances (dominance: `spectral_dominant`). On negative inputs intermediate values of the
oracle may differ from Python's (Python is exact everywhere). APPROVED (see "Faithfulness statement" at the end). Full alternative: formalize
Sturm/gcd/cyclotomic code (large, ~3000 lines, no reuse).

## 4. `_heights(order, bits)` (missing)

`x_i = t·lp_i(ρ)|b| + lm_i(ρ)|a|` with `a, b` the first nonzero entries of `lp, lm`, `t = 2^{1/(n+1)}`; intervals
from `t ∈ [(u-1)/2^W, u/2^W]`, `u = iroot_ceil(2^{W(n+1)+1}, n+1)`, `Rho.bounds` (monotone evaluation, `ρ > 0`)
after `refine_to(W)`; `size = max|endpoint|`; accept when `size > 0` and every width `≤ size/(4S)`; `w_i =
round(S·lo_i/size)`; else `W := 2W`.
Spec proved for any bracket of `ρ`: with `φ := S·x/size` (a positive multiple of the beacon),
`|w_i - φ_i| ≤ 1/2 + 1/4 = 3/4`, and `size ≤ ‖x‖∞/(1 - 1/(4S))`.
Termination needs `x ≠ 0` (`t ∉ ℚ(ρ)`: `CapGeneric.sageS_sq_not_mem`; `lp_{k0} = a ≠ 0`) and, for an explicit fuel,
a Liouville lower bound for `max|x_i|` in `ℤ[ρ, t]`: `x_i` is an eigenvalue of the integer matrix
`T ⊗ P(c) + I ⊗ Q(c)` (`T` = companion of `X^{n+1} - 2` = `ExactSign.cyc (n+1) [2]`), so `|x_i| ≥ S'^{-(N-1)}`,
`N = n(n+1)` (generalize the argument of `ExactSign.liouville_t`).
The rounding (`round(scale·lo/size)`) depends on the bracket: Lean's bracket (rootTest bisection) differs from
Python's Sturm bracket, so `w` may differ by the rounding; both satisfy the spec above (documented deviation).

## 5. The guarantee at `S = 2^limit` and early trials

With `vp = lp/a` (echelon), `vm = lm/b` (echelon), `sageVm` = Sage's flip (`signForm(vp+vm) < 0 → -vm`), one gets
`x = sgn(a)·|a||b|·s·beaconOfR U s vp vm` with `s = sageS n` (`s² = t`; Python's relative sign `q > 0` is Sage's flip
after positive rescaling). So `x` is `±(positive)·ψ_Sage`, and `CapSetup B σ ψ_Sage` applies once
`AdjBeaconOK U (sageS n) ψ_Sage` and `InScope β B σ` hold. Needed on positive instances:
* `EigenOK U ρ ρ⁻¹ vp vm`: strict dominance (`spectral_dominant`), reciprocal roots, `signForm(vp+vm) ≠ 0`
  (= `β_A(ℓ⁺, ℓ⁻)` transported to `B0`, `= ev ellP yp ≠ 0`, `PerronLimit.ellP_yp_ne_zero`; `β` is frame invariant);
* `InLambda B σ` for Python's `σ` (the `select_stage` proof, redone for Python's winding order + extension) and
  `SageSelected U` (the sign test).
Then `gvec_pos`, `gvec_le`, `ratio_le` (`|ψ_j| ≤ capRbar·ψ(g)`, scale invariant) give, for the chamber vectors `g`
(`|g|∞ ≤ capG`): `φ(g) ≥ (S - 1/4)/capRbar` and `w·g ≥ φ(g) - (3/4)·n·capG > 0` because
`S > 2n·capE ≥ 2n·capEL = 2n·capG·capRbar` (`capEL_le`). (The writeup's `D ≥ ‖x‖∞` slack is absorbed by using
`φ = S·x/size`, any positive multiple of the beacon being admissible.)
Early trials (`err = 1`): the same `φ = S·x/size` is positive on the chamber and `|w - φ| ≤ 3/4 ≤ 1`; Python returns
False on an Obstruction at ANY precision and on a disconnected early endpoint, so the descent completeness must hold
for real heights `φ` with error `≤ 1` (§7). `φ` annihilates the radical of `U + Uᵀ` (radical vectors are fixed by `c`,
`λ±` are eigenrows for `ρ^{±1} ≠ 1`), needed for the equal-rows Obstruction.
Precision loop: `bits` strictly increases until `limit`; fuel `limit + 1` suffices for every input.

## 6. YES certification

`decideDyadic` accepts a wild component only if: the sign test passed at `σ` with the computed signs `s_k` of `lp`,
a real root `> 1` of `charpoly c_U` was certified, the descent returned `V`, and `sym V` is connected. Then:
`reduceD_sound` gives `V` upper unitriangular obtuse and `L` with `Lᵀ V L = U`, columns real roots of `V + Vᵀ`, i.e.
`IsFrame U Q L` for `Q = Vᵀ - V` (upper labelled, `companion Q = V`, `cartan Q = V + Vᵀ`); `Q` connected (checked);
`Q` wild: `coxeter Q · L = L · c_U` (`coxeter_conj_of_gram`), equal charpolys (`charpoly_eq_of_conj`), so the
certified root `> 1` is a Coxeter root of modulus `> 1` (`IsWild` is exactly that). Then `sgnAt_spec` (hypotheses
from the frame) makes `s_k = sgn lp_k(sd.ρ)`, `lp(sd.ρ)` is a left `ρ`-eigenrow of `c_U` (adjugate row), and
`two_test_iff_U` (⇐) gives `MutationAcyclic`.

## 7. Interface needed from DYAD1 (`DyadicDescent/Spec.lean`)

```lean
inductive Outcome (n : ℕ) | ok (V : Mat n) | more | obstruct      -- MorePrecision / Obstruction
def reduceD (U : Mat n) (w : Fin n → ℤ) (err : ℕ) : Outcome n     -- _Frame(U, w, err).reduce(), computable
-- (S) every input
theorem reduceD_sound (hU : IsUnitri U) (h : reduceD U w err = .ok V) :
  IsUnitri V ∧ (∀ i j, i < j → V i j ≤ 0) ∧
  ∃ L : Mat n, Lᵀ * V * L = U ∧ ∀ k, IsRealRoot (V + Vᵀ) (L *ᵥ simple k)
-- (C) chamber setting with real heights φ (DYAD2 constructs it from CapSetup)
structure Chamber (U : Mat n) (φ : Fin n → ℝ) where
  Q0 : Mat n; skew : IsSkew Q0; up : UpperLabelled Q0; conn : IsConnected Q0
  L0 : Mat n; gram : L0ᵀ * companion Q0 * L0 = U; roots : ∀ k, IsRealRoot (cartan Q0) (L0 *ᵥ simple k)
  pos : ∀ v, 0 < ev φ (L0⁻¹ *ᵥ simple v)          -- φ > 0 on the simple roots g_v
  rad : ∀ x : Vec n, (U + Uᵀ) *ᵥ x = 0 → ev φ x = 0 -- for the equal-rows Obstruction (err > 0)
theorem reduceD_complete (C : Chamber U φ) (hw : ∀ k, |(w k : ℝ) - φ k| ≤ err) :
  reduceD U w err ≠ .obstruct ∧ (err = 0 → reduceD U w err ≠ .more) ∧
  ∀ V, reduceD U w err = .ok V → IsConnected (Vᵀ - V)
```
(`err = 0` forces `φ = w`. The connectedness of the endpoint is page 3's permutation argument; DYAD1's journal
already plans it. If DYAD1 prefers another form of the chamber, any form I can build from `CapSetup` works.)

## 8. Gaps (rule 4) and plan

* G1 winding order step (2) + Python's Bellman-Ford: chordless GF(2) basis (invariant: GF(2)-independent simple
  cycles; one half of a chord split keeps independence), matrix odd determinant, Gauss-Jordan exactness,
  integrality = periods of the wrap cochain of any `o ∈ Λ`; then `windingorder_complete/sound`. Large (~1500 lines).
* G2 exact layer (§3), G3 `_heights` (§4, incl. Liouville in `ℤ[ρ,t]`), G4 the Sage bridge (§5), G5 YES (§6),
  G6 linear extension (Kahn/min-heap, `SameOr`), G7 `is_acyclic`, components, precision loop.
* See "Writeup corrections" below.
* Order of work: G7/components/G5 skeleton -> G6 -> G2 type check + signs -> select with Python's checks ->
  G3/G4 -> precision loop -> G1 -> assembly with DYAD1's theorems.

## Writeup corrections

1. Page 4, "Dividing the lower endpoints by D now gives ψ to within 1/(2S)": `D` is only an upper bound for
   `‖x‖∞` (`‖x‖∞ ≤ D ≤ ‖x‖∞ + D/(4S)`), so `lo/D` approximates `x/D`, a positive multiple of `ψ`, not `ψ` itself
   (the error relative to `ψ` is `1/(2S)·(1 + O(1/S))`). Harmless: use `φ = S·x/D`, still positive on the hidden
   simples with `φ(g) ≥ (S - 1/4)/R`, and `|w - φ| ≤ 3/4`; the guarantee `w·g > 0` holds since `S ≥ 2nE`.
2. Page 3/4 (and `ExactOrder`): the order is also rejected when `β(λ₊ + λ₋) = λU⁻¹λᵀ = 0` (`type 'none'`; the
   relative sign needs `β ≠ 0`). The writeup does not state this test. It never fires on positive instances:
   `β` is invariant under frames, and in the acyclic seed `β(ℓ⁺, ℓ⁻) = χ(y⁻, y⁺) = ℓ⁺·y⁺ ≠ 0` (left/right Perron
   vectors of a simple eigenvalue; `PerronLimit.ellP_yp_ne_zero`).

## Faithfulness statement (coordinator decision 2026-12-14)

`decideDyadic` follows `decide(B)`'s control flow; every integer/combinatorial step (components, acyclicity test,
extension games, winding order incl. chordless basis/Gauss-Jordan/Bellman-Ford, Perron-rule flip, Kahn extension,
sign test, rounding, descent, precision loop, connectivity) is transcribed; the real-algebraic primitives (largest
real root `> 1`, exact signs in `ℚ(ρ)`, enclosures) are realized with the library's oracle-based procedures; and it
is correct (`decideDyadic_iff`). We do not claim Boolean equality with the Python function.
