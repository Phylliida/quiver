# BLUEPRINT-Q: Tang's reduction, word problem → quiver mutation equivalence (Track Q)

Written 2026-11-29 for the zero-axiom project (only `propext`, `Classical.choice`, `Quot.sound`).
Source: Tang, *Undecidability of quiver mutation equivalence*, arXiv 2611.00158v2,
`docs/papers/tang-2611.00158v2/Quiver_Mutation.tex`. Lines 88–108 cover the conventions; lines 151–800 cover §§2–8.
Track N (Novikov–Boone) is given. Its exports are listed in `INTERFACE.md`. `WordProblem/Defs.lean` supplies
`WordProblem.Word` and `WordProblem.IsTrivial` exactly as INTERFACE.md states them.

This document is self-contained. A Lean agent working on one milestone needs only this file, the
existing Lean project and Mathlib. It does not need the paper. Section 2 contains every proof at paper level,
including the places where Tang is terse. Section 3 gives the milestones.

## 0. Status, interface remarks, conventions

### 0.1 Changes to INTERFACE.md

The mathematical content needs **no change**. Three remarks for the coordinator:

1. *(Spelling only.)* The `Primcodable (Mat N)` instance needed by `tangQuiver_computable` is declared in
   `Tang/Computability.lean` as `instance (N : ℕ) : Primcodable (QuiverMutation.Mat N) := Primcodable.finArrow`.
   This compiles (probe `lean/scratch-Q/Probe.lean`). Track N must not declare a competing instance.
2. *(Optional, build time only.)* `MutEquiv` lives in `ReflClass.lean`, which imports `TheoremA` (a large, axiom-free
   chain). Track Q imports `QuiverMutation.ReflClass` only for `MutEquiv`, `MutEquiv.symm` and `MutEquiv.trans`.
   This is correct but slow to build. If the coordinator ever moves `MutEquiv` into a light file, Track Q needs
   only a changed import line.
3. Track Q imports `QuiverMutation.WordProblem.Defs` (for `Word`, `IsTrivial`) everywhere except `Main.lean`.
   Only `Main.lean` imports Track N's top file (for `nbGens`, `nbRels`, `nbWord`, `nbWord_spec`, `nbWord_computable`).

### 0.2 Mutation convention check (done, exact match)

- `QuiverMutation.mutate k B i j = if i = k ∨ j = k then -B i j else B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)`
  with `pos x = max x 0`. This is Tang's (1.1) verbatim.
- `mutateSeq ks B = ks.foldl (fun B k => mutate k B) B` applies `k₁` first, as Tang's "k₁,…,k_t applied in that order" does.
- `MutEquiv B B' := ∃ ks π, mutateSeq ks B = relabel π B'` with `relabel π B' a b = B' (π a) (π b)`. Tang writes
  `C = Pᵀ μ(B) P`. That is the same relation with the permutation moved to the other side; `MutEquiv` is symmetric
  (`MutEquiv.symm`).
- Frozen indices (Tang, line 108 and §4): Tang mutates the full square matrix and only restricts which letters may
  be used. We do the same. Every intermediate relation is "a word whose letters lie in a set `act`, then a relabelling
  that fixes the frozen indices pointwise". Frozen–frozen entries are kept and compared (§6 restores them).
- Tang's `E_k` with `B' = E_k B E_kᵀ` (§4) is `Fᵀ` with `F = 1 + rowE 1 k B` from `NZ.lean`
  (`mutate_eq_transpose_mul_mul`, sign `s = 1`). We re-prove that identity for an arbitrary index type (Q0). The
  reason is that `NZ.lean` imports `Axioms.Literature` and works only over `Fin n`.

### 0.3 Global design decisions (deviations from the paper, all simplifications)

| Paper | Here | Why |
|---|---|---|
| §2: G ↪ G₀ via amalgamated products (`PushoutI`), relators q², extra C₂ factors | **No G₀, no `PushoutI`.** Generators t_i, s_i (with a_i = t_i s_i), two padding generators, x. Relators are only the substituted relators `subst r`. Injectivity comes from a permutation representation on `G` with coset-reversing involutions (§2.8.3) | about 1.5k Lean lines less; no normal forms |
| §2 eq. (commutator) via normal forms in G₀ * ⟨x⟩ | Permutation representation on `Bool × G` (§2.8.3) | no free-product normal forms |
| §2 θ-invariance of the normal closure | Not needed. Swap-invariance of M is used instead (§2.8.2) | shorter |
| §2 faithfulness of (F×F)⋊C₂ in GL₄ | Set Ω = {Λ(a,b)} ∪ {Λ(a,b)S} with (a,b) ∈ M; two direct matrix arguments (§2.8.4) | no semidirect products |
| §2 ping-pong on ℙ¹(ℝ) with the conjugation trick | `FreeGroup.injective_lift_of_ping_pong` on nonzero vectors of ℤ²; sets defined by integer inequalities (§2.8.1) | Mathlib lemma |
| §3 W = *(C₂×C₂), faithfulness on the quotient, stabilizer of S via ι | **No group W.** Lists of generators; a syllable normal form; Tang's positivity invariant from the row x₀ = −𝟙ᵀD; an adjointness identity (§2.7) | no `CoprodI` words, no radical or quotient |
| §3 ker A = ker T₀ (rank 4) | Only injectivity of f is needed. It follows from four *fixed* vectors (I and U^jVU^{-j}, j = 1,2,3), which sit at fixed positions of the list | `omega` |
| §7 distinct odd primes p_f > K_* | Any p_f with p injective, p_f > K_* and p_f ≠ p_g². Concretely p_f = Pbase + idx f (§2.5.4) | computable without prime search |
| §6 one gadget per unordered frozen pair | One gadget per **ordered** pair (f,g) ∈ Fr × Fr. It is attached iff f ≠ g; for f = g it is an isolated P-block | index type is a plain product; no order on Fr needed |

### 0.4 Design rule (data are computable top-level `def`s)

All data are `def`s without `noncomputable`: `tangN`, `tangB0`, `tangQuiver`, the list of reflection normals (as
words), the matrix D, the scales p_f, the gadget data, the index equivalence `ι₇ ≃ Fin N`, and the word map.
Forbidden in data: `Fintype.equivFin` (it is noncomputable through `Trunc.out`), `Classical.choose`, `Nat.find`,
`Matrix.adjugate` (computable but slow; use the explicit `adj2`), `Equiv.ofBijective`, and any ∃-witness.
Choice is allowed in proofs only (for example the coset representatives in §2.8.3). Each milestone file ends with
`#print axioms` checks of its main theorems in a comment, and the agent confirms that only the three standard
axioms appear. `native_decide` is forbidden because it adds `Lean.ofReduceBool`. `decide` is fine.

## 1. The chain end to end

Notation: `k`, `rels : List (Word k)` is an arbitrary finite presentation, `u : Word k` is the input word.

```
IsTrivial rels u                                                     (Track N notion)
  ⟺ ⁅x, subst u⁆ ∈ N := normalClosure {θ g * g | g ∈ 𝒯}             [Q9] isTrivial_iff_mem_N        §2.8.3
  ⟺ (⁅x, subst u⁆, 1) ∈ M := closure {(g, g⁻¹) | g ∈ 𝒯} ≤ F × F       [Q9] mem_N_iff_mem_M            §2.8.2
  ⟺ ∃ l : List (Fin m), (l.map (refl ∘ vT)).prod = Lam (φ w) 1        [Q9] isTrivial_iff_refl         §2.8.4   (eq. (membership))
  ⟺ RowOrbit (Dmat vT) X Y      (X a = fRow (e_a), Y a = fRow (L e_a))  [Q7] frame_iff                  §2.7     (eq. (frame))
  ⟺ Reach5 E X Y                (Shape-reachability, letters in Kp)  [Q2,Q3] reach5_iff_rowOrbit    §2.3     (Prop 5.1)
  ⟺ MutEquivFix (M6 E X) (M6 E Y)  (letters active, frozen fixed)    [Q4] mutEquivFix_iff_reach5     §2.4     (§6)
  ⟺ MutEquivFix (M6s X) (M6s Y)    (frozen rows scaled by 2p_f)      [Q6] scaling                    §2.5.3
  ⟺ GMutEquiv (M7 X) (M7 Y)        (triangles attached, all mutable) [Q5,Q6] Prop 7.1 + gcds         §2.5
  ⟺ MutEquiv (reindex e e (M7 X)) (reindex e e (M7 Y))   on Fin N    [Q0,Q6] mutEquiv_reindex_iff
```

The intermediate axiom-free theorem, **"the row-orbit problem reduces to MutEquiv"** (no group theory), is
`Tang.rowOrbit_iff_mutEquiv` in Q6:

```lean
theorem rowOrbit_iff_mutEquiv (hE : EHyp E) (hp : PHyp E p) (e : I7 K R ≃ Fin N) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7 E p X)) (reindex e e (M7 E p Y))
```

It is reached after Q0–Q6, before any group theory. `Main.lean` specialises to Track N:
`(c.eval n).Dom ⟺ IsTrivial nbRels (nbWord c n)` by `nbWord_spec`, followed by the chain above with
`u = nbWord c n`.

## 2. The mathematics, with every gap filled

Index types are arbitrary finite types `ι` with `[Fintype ι] [DecidableEq ι]`. Matrices are `Matrix ι ι ℤ`.
`gmutate`, `gmutateSeq`, `grelabel`, `GIsSkew` and `GMutEquiv` are the verbatim generalisations of the `Basic.lean`
notions (§3, Q0). Throughout, `pos x = max x 0` and

  **corr x y := pos x * pos y − pos (−x) * pos (−y)**, so `gmutate k B i j = B i j + corr (B i k) (B k j)` for `i, j ≠ k`.

Elementary facts, each proved by a 4-way sign split (`rcases le_total 0 x`, `le_total 0 y`):
(c1) `corr (−x) (−y) = −corr x y`; (c2) `corr x y + corr x (−y) = x * |y|`; (c3) `x ∣ corr x y`;
(c4) `corr 0 y = 0 = corr x 0`; (c5) `corr x (−x) = 0`; (c6) `corr (a*x) (b*y) = a*b*corr x y` for `0 ≤ a, 0 ≤ b`;
(c7) `corr x y = pos x * y + x * pos (−y)` (Tang §4, line 457).

### 2.1 Kernel transport, charge conservation, commutation (Tang §4, first half)

Fix `B` skew and `v : ι → ℤ`. Define

  `budget B v k := ∑ j, pos (B k j) * v j`,  `transport B v k := Function.update v k (budget B v k − v k)`.

**(T1)** If `(B *ᵥ v) k = 0`, then `budget B v k = ∑ j, pos (−B k j) * v j`. Proof: `B k j = pos (B k j) − pos (−B k j)`.

**(T2) F-identity.** Let `F := 1 + rowE k B` with `rowE k B a j = if a = k then (if j = k then −2 else pos (B k j)) else 0`.
This is NZ's `rowE 1 k B`. Then (i) `gmutate k B = Fᵀ * B * F` for skew `B`; the proof is the one in `NZ.lean`, generalised
to `ι`, with `pos_identity` replaced by (c7). (ii) `F * F = 1`. (iii) `F *ᵥ v = transport B v k`, because `B k k = 0`.

**(T3) Transport and charge conservation.** If `B` is skew and `(B *ᵥ v) k = 0`, then
  `gmutate k B *ᵥ transport B v k = B *ᵥ v`  (all rows, frozen ones included).
Proof: by (T2), the left side is `Fᵀ (B (F F v)) = Fᵀ (B v)`. For `u = B v` with `u k = 0`, we get `(Fᵀ u) i = u i + pos (B k i) * u k = u i`
for `i ≠ k` and `(Fᵀ u) k = −u k = 0`. Tang's (4.2), `q′v′ = qv`, is the frozen-row case of (T3).

**(T4) Budget and involution.** Under the hypotheses of (T3), `budget (gmutate k B) (transport B v k) k = budget B v k`,
by (T1), because row `k` of `gmutate k B` is `−(row k)`. Hence `transport (gmutate k B) (transport B v k) k = v`. Tang:
"the positive and negative budgets at k exchange".

**(T5) Zero-entry commutation.** If `k ≠ j` and `B k j = 0` (hence `B j k = 0`), then:
(a) `(gmutate k B) j y = B j y` for every `y` (for `y = k` both sides are 0), and dually for column `j`;
(b) `gmutate j (gmutate k B) = gmutate k (gmutate j B)`;
(c) the transports commute, and `v j` and `budget · · j` are unchanged by the mutation at `k`.
Proof of (b), entrywise for `x, y ∉ {j, k}`: both sides equal `B x y + corr (B x k) (B k y) + corr (B x j) (B j y)`.
This uses (a): the entries `B x j` and `B j y` are unchanged by `μ_k` and vice versa. The other cases are
negations. (c) holds because `budget B v j = ∑ pos (B j l) v l`, the only changed coordinate is `v k`, and its weight is `pos (B j k) = 0`.

**(T6) Double mutation.** If `B k j = 0 = B j k` and `k ≠ j`, then
`gmutate j (gmutate k B) x y` equals
`B x y + corr (B x k) (B k y) + corr (B x j) (B j y)` if `x, y ∉ {k, j}`;
`−B x y` if exactly one of `x, y` lies in `{k, j}`; and `B x y` if both do. (Direct from (T5a).)

**(T7) Locality.** Let `S : Finset ι` with `k ∈ S`, `B x k = 0` and `B k x = 0` for all `x ∉ S`. Then `gmutate k B x y = B x y`
unless `x, y ∈ S`. The support condition persists along words in `S`. For an embedding `e : κ ↪ ι` with
`S = range e`: `(gmutate (e k) B).submatrix e e = gmutate k (B.submatrix e e)`.

**(T8) Shift.** For `f ≠ g` let `sh f g x y := if (x, y) = (f, g) then 1 else if (x, y) = (g, f) then −1 else 0`.
For `k ∉ {f, g}` and every `b : ℤ`: `gmutate k (B + b • sh f g) = gmutate k B + b • sh f g`.
Reason: the corrections at `(x, y)` use only the entries `(x, k)` and `(k, y)`, and these never equal `(f, g)` or `(g, f)`.
This is the formal content of Tang's "the initial value of b_fg does not enter any correction" (§6).

**(T9) Scaling.** Let `λ : ι → ℤ` with `λ i > 0`, and set `scale λ B i j := λ i * λ j * B i j`. If `λ k = 1`, then
`gmutate k (scale λ B) = scale λ (gmutate k B)`. This is (c6): both correction factors pick up `λ i λ k` and `λ k λ j`.
If `λ ∘ π = λ`, then `grelabel π (scale λ B) = scale λ (grelabel π B)`. Finally `scale λ` is injective.

**(T10) Row gcd.** Let `rowGcd B x := Finset.univ.gcd (B x)` (nonnegative in ℤ). Then `rowGcd (gmutate k B) x = rowGcd B x`
and `rowGcd (grelabel π B) x = rowGcd B (π x)`. Proof of the first: for `x = k` the row is negated. For `x ≠ k`, each new
entry is `B x y + corr (B x k) (B k y)` or `−B x k`. By (c3) it is an old entry plus a multiple of the old entry `B x k`.
So the old gcd divides the new gcd, and involutivity gives the converse. Conclude with `Int.dvd_antisymm` and
`Finset.normalize_gcd`. The second identity: reindex the `Finset.univ.gcd` by `π`.

### 2.2 Lemma 4.1 (normalisation): exact statement and proof (barrier)

A *state* is `s = (B, v)`. `s.mut k := (gmutate k B, transport B v k)` and `s.run ks := ks.foldl (·.mut ·) s`.
Fix a predicate `act : ι → Prop` (the active indices). `s` is **Good** if
(G1) `B` is skew; (G2) `B i j` is even whenever `act i` and `act j`; (G3) `v i = 0` when `¬ act i`; (G4) `(B *ᵥ v) i = 0` when `act i`.
Good is preserved by `mut k` for active `k`. For (G2), all three terms of `B i j + corr (B i k) (B k j)` are even. For (G3), `k`
is active. For (G4), use (T3). We write `Inc s k :⟺ 2 * v k ≤ budget B v k` (mutating at `k` does not decrease
`v k`, since the new value is `budget − v k`) and `SInc s k :⟺ 2 * v k < budget B v k` (strict increase). A *strict decrease*
at `k` means `budget < 2 v k`. `NonDecPath act ks s` means that every letter is active and each step satisfies `Inc` at its current state;
`StrictPath` is the same with `SInc`.

**Critical pair lemma.** Let `s` be Good with `v ≥ 0`, let `k ≠ j` be active, assume a strict decrease at `k`
(`budget k < 2 v k`) and a non-increase at `j` (`budget j ≤ 2 v j`). Then `B k j = 0`.
*Proof.* `budget k ≥ 0` (since `v ≥ 0`), so `v k > 0`. Case `v j = 0`: then `budget j ≤ 0`, so `budget j = 0`.
`budget j ≥ pos (B j k) v k` and, by (T1), `budget j ≥ pos (−B j k) v k`. Hence `B j k = 0`, and `B k j = 0` by skewness.
Case `v j > 0`: suppose `c := |B k j| ≠ 0`. Then `c ≥ 2` by (G2). Using (T1) with the sign of `B k j`: `budget k ≥ c v j` and
`budget j ≥ c v k`. Then `budget k * budget j ≥ 4 v j v k`. But `budget k < 2 v k` and `0 < c v k ≤ budget j ≤ 2 v j` give
`budget k * budget j < 4 v k v j`. Contradiction (`nlinarith`).

**Bubble lemma.** Let `s` be Good with `v ≥ 0` and `Inc s k` for every active `k`. Suppose `NonDecPath act pre s`, `k` is active,
and `run pre s` has a strict decrease at `k`. Then there is `pre'` with `pre'.length + 1 = pre.length` and
`s.run pre' = s.run (pre ++ [k])`.
*Proof* by induction on `pre` from the right (`List.reverseRecOn`). For `pre = []` the strict decrease at `k`
in `s` contradicts `Inc s k`. Now let `pre = pre₀ ++ [j]`, `σ' = s.run pre₀`, `σ = σ'.mut j`. If `j = k`, take `pre' = pre₀`
(by (T4) `σ.mut k = σ'`). If `j ≠ k`: at `σ`, the step `j` would undo the last step, so it is a non-increase (by (T4)
the budget at `j` is the same at `σ'` and `σ`, and `v j` went up). `v ≥ 0` at `σ` because the coordinates rose along `pre`.
The critical pair lemma gives `B_σ k j = 0`, hence `B_{σ'} k j = 0` (μ_j only negates that entry). By (T5a,c), `k` is a strict
decrease at `σ'` with the same budget and coordinate. The induction hypothesis on `pre₀` gives `pre₀'` with
`|pre₀'| + 1 = |pre₀|` and `s.run pre₀' = σ'.mut k`. Put `pre' := pre₀' ++ [j]`. Then
`s.run pre' = (σ'.mut k).mut j = (σ'.mut j).mut k = σ.mut k` by (T5b,c), and `|pre'| = |pre₀| = |pre| − 1`.

**Lemma 4.1, non-strict (`normalize`).** Let `s` be Good with `v ≥ 0` and `Inc s k` for all active `k`. For every word `ks` of
active letters there is `ks'` with `NonDecPath act ks' s` and `s.run ks' = s.run ks`.
*Proof* by strong induction on `ks.length`. If `NonDecPath act ks s`, take `ks' = ks`. Otherwise split `ks = pre ++ [k] ++ post`,
where `pre` is the longest nondecreasing prefix, so step `k` is a strict decrease at `s.run pre`. The bubble lemma
replaces `pre ++ [k]` by a word that is 2 letters shorter with the same endpoint state. Apply the induction hypothesis to the resulting word.

**Lemma 4.1, strict (`normalize_strict`).** Additionally assume `v i > 0` and `SInc s i` for every active `i`. Then every
`NonDecPath` from `s` is a `StrictPath`, so `normalize` yields a `StrictPath`.
*Proof.* Invariant along a nondecreasing path: every active `i` has `v i > 0` and `budget i ≠ 2 v i` ("no flat direction").
At a step `k`, `Inc` together with "not flat" gives `SInc`. After the step, at `σ' = σ.mut k`: the direction `k` is now a strict
decrease, since `2 v' k − budget' k = budget k − 2 v k > 0` by (T4). A direction `j` with `B_σ j k = 0` is unchanged by (T5).
A neighbour `j` (`B j k ≠ 0`, unchanged by μ_k up to sign) cannot be a non-increase at `σ'`, by the critical pair lemma applied to
`k` (strict decrease) and `j`; so it is a strict increase, hence not flat. Positivity persists because the coordinates rise.

**Monotone coordinates.** Along `NonDecPath act (ks₁ ++ ks₂) s`, `(s.run ks₁).v i ≤ (s.run (ks₁ ++ ks₂)).v i` for every `i`,
and `s.v i ≤ (s.run ks₁).v i`. Used in §7: a coordinate that is 0 at the start and at the end is 0 throughout.

**Pull-last lemma (`pull_last`, used by Prop 5.1).** Let `s` be Good with `v ≥ 0` and `Inc s k` for all active `k`. Suppose
`StrictPath act ks s` and `j` is active and a strict decrease at `s.run ks`. Then there is `ks''` with
`StrictPath act (ks'' ++ [j]) s`, `s.run (ks'' ++ [j]) = s.run ks` and `ks''.length + 1 = ks.length`.
*Proof* by induction on `ks` from the right. `ks = []` contradicts `Inc s j`. Let `ks = ks₀ ++ [k]` with `σ' = s.run ks₀`
and `σ = σ'.mut k`. If `k = j`, take `ks'' = ks₀`. Otherwise, at `σ` both `k` (undoing a strict increase) and `j` are strict
decreases. The critical pair lemma gives `B_σ k j = 0`. So `j` is a strict decrease at `σ'` (T5c). The induction hypothesis gives
`ks₀''` with `StrictPath (ks₀'' ++ [j])` ending at `σ'`. Set `ks'' := ks₀'' ++ [k]`. The step `k` at `τ := s.run ks₀''` is a strict
increase: its row, budget and coordinate agree with those at `σ' = τ.mut j`, because `B_τ k j = 0` (T5).
The step `j` at `τ.mut k` is a strict increase for the same reason. The endpoint is `(τ.mut k).mut j = (τ.mut j).mut k = σ'.mut k = σ` (T5b).

What Tang writes in Lemma 4.1 corresponds as follows: "zero-entry commutations and cancellations" are (T5b) and (T4). "All states tested before the decreasing step
belong to the original nondecreasing prefix" is the hypothesis `NonDecPath pre` in the bubble lemma. "No flat directions" is the
invariant of `normalize_strict`.

### 2.3 The main component and Prop 5.1 (barrier: the reverse-induction bookkeeping)

**Data (generic).** `K`, `R` are finite types with decidable equality (`K` is Tang's index set of D, `R` indexes the
data rows; Tang has `|R| = 4`). `E : Matrix K K ℤ`. Index types:

```
Kp := K × Bool            -- Tang's s0, s1 are (s,false), (s,true)
Fr := K ⊕ R               -- frozen: markers (inl s) and data rows (inr c)
Gad := (Fr × Fr) × Fin 4  -- one 4-vertex gadget per ordered frozen pair (§2.4)
Act := Kp ⊕ Gad           -- active
I6 := Act ⊕ Fr
kp a := inl (inl a), gd g := inl (inr g), mk s := inr (inl s), dr c := inr (inr c)
sgn false = 1, sgn true = −1
B0 a b := sgn a.2 * sgn b.2 * E a.1 b.1                      (Tang's B_{sε,tη} = (−1)^{ε+η} E_st)
mkRow s a := if a.1 = s then 4 * sgn a.2 else 0               (marker 4(e_{s0} − e_{s1}))
Dof E s t := if s = t then 2 else −|E s t|                    (so rowRefl is Tang's (3.2) with D_st = −|E_st|)
```

`M6 E d : Matrix I6 I6 ℤ` (for data rows `d : R → K → ℤ`) is the skew matrix with:
Kp×Kp block `B0`; gadget blocks `gadP` on each `(f,g)` (Tang's P) and 0 between distinct gadgets; Kp×Gad = 0;
frozen rows on active columns `(mk s, kp a) ↦ mkRow s a`, `(dr c, kp a) ↦ 4 * d c a.1`,
`(h, gd ((f,g),i)) ↦ if f ≠ g then (if h = f then gadQf i else if h = g then gadQg i else 0) else 0`;
the transposed entries negated; Fr×Fr = 0. Here `gadP = !![0,2,0,-2; -2,0,2,0; 0,-2,0,2; 2,0,-2,0]`,
`gadQf = ![2,-2,2,-2]`, `gadQg = ![0,2,-2,0]`. Source `M6 E X`, target `M6 E Y`.

**Hypotheses on E** (bundled as `EHyp E`, verified for Tang's E in Q7):
(E1) skew; (E2) every entry even; (E3) `∀ s, 2 < ∑ t, |E s t|`; (E4) `∀ s t, E s t ≠ 0 ∨ ∃ u, E s u ≠ 0 ∧ E u t ≠ 0`;
(E5) `3 ≤ Fintype.card K`.

**Shape.** For `B : Matrix I6 I6 ℤ`, `σ : Equiv.Perm Kp` and `d : R → K → ℤ`, `Shape E B σ d` means:
(S1) `B (kp a) (kp b) = B0 E (σ a) (σ b)`; (S2) `B (mk s) (kp a) = mkRow s (σ a)`; (S3) `B (dr c) (kp a) = 4 * d c (σ a).1`;
(S4) `B (kp a) (gd g) = 0` and `B (gd g) (kp a) = 0`.
Then `Reach5 E X Y :⟺ ∃ (ks : List Kp) (σ : Perm Kp), Shape E (gmutateSeq (ks.map kp) (M6 E X)) σ Y`.

This is the exact invariant behind Tang's "same pair structure and the same named marker supports, with possible changes
of signs". If σ is updated by the swap at each pair move, **no sign changes occur**: the marker keeps the form `mkRow s ∘ σ`.
The sign change Tang mentions is the effect of the swap seen through the old σ.

**Pair-move lemma (`shape_pairMove`).** Assume (E1), `Shape E B σ d`, `s : K`, `k := kp (σ.symm (s,false))`,
`j := kp (σ.symm (s,true))`. Then
`Shape E (gmutate j (gmutate k B)) (σ.trans (Equiv.swap (s,false) (s,true))) (fun c => rowRefl (Dof E) s (d c))`,
and the same holds with the two mutations in the other order (they commute by (T5b)).
*Proof.* `B k j = B0 (s,false) (s,true) = −E s s = 0` and `B j k = 0`, so (T6) applies. Write `σ' = σ.trans swap`. On the
pair, `σ'` flips the Bool; elsewhere it equals σ.
(S1) For `a, b` off the pair, the two corrections are `corr (x, y)` and `corr (−x, −y)` with `x = B0 (σ a) (s,false)`,
`y = B0 (s,false) (σ b)`, because columns and rows `(s,true)` are the negatives of `(s,false)`. By (c1) they cancel. With exactly one
index on the pair, the entry is negated, which matches the flipped `sgn`. With both on the pair, both sides are `±E s s = 0`.
(S2) Off the pair: the corrections `corr (4[s'=s], y) + corr (−4[s'=s], −y)` cancel by (c1). On the pair: negation equals the flipped sign.
(S3) Off the pair, `σ b = (t, η)` with `t ≠ s`: the entry becomes `4 d c t + corr (4 d c s, y) + corr (4 d c s, −y) = 4 d c t + 4 d c s |E s t|`
by (c2), which is `4 · rowRefl (Dof E) s (d c) t`. On the pair: `−4 d c s = 4 (d c s − 2 d c s)` ✓.
(S4) The corrections contain `B k (gd g) = 0`; on the pair the entry is negated 0. ∎
(Sanity check: 200 random instances in `lean/scratch-Q/checks2.py`.)

**Converse direction (`reach5_of_rowOrbit`).** `RowOrbit (Dof E) X Y → Reach5 E X Y`. Induct on the generator list from the
right. The base case is `Shape E (M6 E X) 1 X`, which is immediate. For the step `l ++ [s]`, apply `shape_pairMove` (append the two letters,
update σ). Tang's "swaps can be moved to the end" is not needed: σ records them.

**Forward direction (`rowOrbit_of_reach5`).** Assume `EHyp E` and `Shape E (gmutateSeq (ks.map kp) (M6 E X)) σ Y`.

*Step 1 (normalise).* `s₀ := (M6 E X, v₀)` with `v₀ := indicator of Kp`, `act := (· ∈ range kp)`. `s₀` is Good: (G2) by (E2);
(G4) `∑_b B0 a b = sgn a.2 ∑_t E a.1 t (∑_η sgn η) = 0`. `v₀ > 0` on act. The budget at `kp (s,ε)` is
`∑_{t,η} pos (sgn ε sgn η E s t) = ∑_t |E s t| > 2 = 2 v₀` by (E3). `normalize_strict` gives a `StrictPath` word `ks'`
with the same endpoint state, so `Shape` holds at the endpoint of `ks'`.

*Step 2 (charges).* By (T3) applied along the path, `B_t *ᵥ v_t = M6 E X *ᵥ v₀` at every state. At the marker row `mk s` this value is
`4 − 4 = 0`. At any state where `Shape E B σ d` holds, the marker row gives `4 v (σ⁻¹(s,false)) − 4 v (σ⁻¹(s,true)) = 0`.
So **mates have equal coordinates at every such state**, not only at the final endpoint (Tang states it only there; the induction
needs it at each stage). Mates also have equal budgets: on Kp columns their rows are opposite (S1), and `v = 0` off Kp; apply (T1).

*Step 3 (decomposition lemma `decomp`).* For all `n`, `ks`, `σ`, `d`: if `ks.length = n`, `StrictPath act ks s₀` and
`Shape E (s₀.run ks).B σ d`, then `RowOrbit (Dof E) X d`. The proof is by strong induction on `n`.
- `n = 0`: the state is `s₀` and `Shape E (M6 E X) σ d`. By (S2), `mkRow s a = mkRow s (σ a)` for all `s, a`. Taking `s = a.1`,
  the left side is `±4 ≠ 0`, so `(σ a).1 = a.1` and `sgn (σ a).2 = sgn a.2`. Hence `σ = 1`. Then (S3) gives `d = X`, and we take `l = []`.
- `ks = ks₀ ++ [k]`, `k = kp a`: let `(s, ε) := σ a` and let `j := kp (σ⁻¹ (s, !ε))` be the mate. At the endpoint `σ_n`, `k` is a strict
  decrease (it undoes a strict increase, (T4)). `j` has the same coordinate and budget (Step 2), so it is a strict decrease too.
  `B_n k j = ±E s s = 0`, so `j` is a strict decrease at `σ_{n−1} = s₀.run ks₀` (T5c). `pull_last` gives `ks''` with
  `StrictPath (ks'' ++ [j])` ending at `σ_{n−1}` and `|ks''| = n − 2`. Then `τ := s₀.run ks''` satisfies
  `σ_n = (τ.mut j).mut k`, so `τ.B = gmutate j (gmutate k σ_n.B)`: a complete pair move at `s` on a matrix with `Shape σ d`.
  `shape_pairMove` gives `Shape E τ.B σ' d'` with `d' = rowRefl s ∘ d`. The induction hypothesis gives `l` with `rowAct l X = d'`, hence
  `rowAct (l ++ [s]) X = rowRefl s d' = d`. Here `rowRefl s` is an involution because `Dof E s s = 2`.

Then `rowOrbit_of_reach5` is `decomp` applied to the normalised word, and `reach5_iff_rowOrbit` combines both directions.
Tang's remaining sentences ("the endpoint permutation preserves each individual pair and acts trivially on the duplicated rows")
are not needed: the base case shows σ = 1 at the source, and the data rows are tracked by `d`.

### 2.4 Restoring frozen–frozen entries (Tang §6; barrier: the gadget for every value of b_fg)

`MutEquivFix B B' :⟺ ∃ (ks : List Act) (π : Equiv.Perm Act), gmutateSeq (ks.map inl) B = grelabel (π.sumCongr 1) B'`.
In words: mutations only at active letters, and a relabelling that fixes every frozen index. Target theorem:
`mutEquivFix_iff_reach5 (hE : EHyp E) : MutEquivFix (M6 E X) (M6 E Y) ↔ Reach5 E X Y`.

**Gadget computation for all b (the barrier).** Let `gad6 b : Matrix (Fin 6) (Fin 6) ℤ` be the gadget block (rows 0–3)
together with `f = 4`, `g = 5`, frozen rows `gadQf`, `gadQg`, and entry `(4,5) = b`. `decide` proves
`gmutateSeq [0,2,1,3] (gad6 0) = gad6 8` (compiled in `lean/scratch-Q/Probe2.lean`, kernel `decide`, no `native_decide`).
For general b, `gad6 b = gad6 0 + b • sh 4 5`, and (T8) applied four times (each letter is in {0,1,2,3}, so not in {4,5}) gives
`gmutateSeq [0,2,1,3] (gad6 b) = gad6 (b + 8)`. By `gmutateSeq_reverse`, `gmutateSeq [3,1,2,0] (gad6 b) = gad6 (b − 8)`.
This holds for every b; it is not a statement about tested values.

**Embedding into I6.** Fix `f ≠ g` in Fr and `e : Fin 6 ↪ I6`, `e i = gd ((f,g),i)` for `i < 4`, `e 4 = inr f`, `e 5 = inr g`. Suppose
`B` agrees with `M6` on every entry that has an index in gadget `(f,g)` (call this "gadget (f,g) pristine"), and `B` is skew. Then
the neighbours of the gadget vertices lie in `range e`, so (T7) applies and the support condition persists. Hence
`gmutateSeq (W_fg) B = B + 8 • sh (inr f) (inr g)` for `W_fg := [0,2,1,3].map (gd ((f,g), ·))`, and similarly with `−8` for
`W_fg.reverse`. All other entries are unchanged and the gadget stays pristine.

**Divisibility invariant.** Along any word of Kp letters starting at `M6 E X`: all entries `(h, kp a)` with `h ∈ Fr` are `≡ 0 mod 4`,
and all Fr×Fr entries are `≡ 0 mod 16`. The correction at `(h, kp a)` is `corr (B h k) (B k (kp a))`, and `4 ∣ B h k` gives
`4 ∣ pos (±B h k)`. The correction at `(h, h')` is a product of two multiples of 4. Kp letters do not touch gadget rows or columns,
because `B (gd ·) (kp k) = 0` is preserved: its correction involves `B (gd ·) (kp k) = 0`.

**Correction lemma.** Let `B` be skew, with all gadgets pristine and all Fr×Fr entries `≡ 0 mod 8`. Then there is a word
`W : List Gad` such that `gmutateSeq (W.map gd) B` equals `B` with the Fr×Fr block replaced by 0. The proof is by strong induction
on `μ(B) := ∑_{f,g} |B (inr f) (inr g)|`. If μ = 0, take `W = []`. Otherwise pick `B (inr f) (inr g) ≠ 0`; then `f ≠ g` by skewness.
Apply `W_fg` if the entry is negative and `W_fg.reverse` if it is positive. This lowers μ by 16 and keeps the hypotheses.

**(⟸) `mutEquivFix_of_reach5`.** Given `Shape E B₁ σ Y` with `B₁ = gmutateSeq (ks.map kp) (M6 E X)`, the matrix `B₁` agrees with
`grelabel ((σ.sumCongr 1).sumCongr 1) (M6 E Y)` everywhere except on Fr×Fr. Kp rows agree by Shape, Fr rows by skewness, and gadgets
are untouched (fixed by the relabelling, independent of the data rows). Fr×Fr of B₁ is `≡ 0 mod 16`; the target's is 0. The
correction lemma zeroes it. Word: `ks.map (inl ∘ inl) ++ W.map (inl ∘ inr)`; permutation `σ.sumCongr 1` on Act.

**(⟹) `reach5_of_mutEquivFix`.** Let `gmutateSeq (ks.map inl) (M6 E X) = grelabel (π.sumCongr 1) (M6 E Y)`.
1. *Block diagonality* `BD B`: Kp×Gad = 0 (both orders), and entries between distinct gadgets are 0. `BD` is preserved by `gmutate` at
   any active letter: a correction `corr (B x k) (B k y)` with `x, y` in different blocks has a factor 0. `M6` satisfies `BD`.
2. *Kp-row locality.* Let `P B := fun a y => B (kp a) y`. (a) If `P B = P B'`, then `P (gmutate (kp k) B) = P (gmutate (kp k) B')`,
   because the entry `(kp a, y)` uses only `B (kp a) y`, `B (kp a) (kp k)` and `B (kp k) y`. (b) For `BD B`,
   `P (gmutate (gd g) B) = P B`. Hence `P (gmutateSeq ks B) = P (gmutateSeq (ks.filter isKp) B)` by induction on `ks`.
3. *Connectivity.* `KpConn B :⟺ ∀ a b, ReflTransGen (fun a b => B (kp a) (kp b) ≠ 0) a b`. It holds for `M6` by (E4):
   `(s,ε)` and `(t,η)` are adjacent iff `E s t ≠ 0`; otherwise they are joined through `(u, false)`, where `u` comes from (E4).
   It is preserved by Kp letters: an edge `a–b` either survives, or its correction cancelled it, in which case `B a k ≠ 0 ≠ B k b`
   and `a–k–b` is a path. This is the argument of `ConnMut.adj_path_mutate`, restricted to Kp. It is preserved by gadget letters
   because they leave the Kp block unchanged (2b).
4. *π maps Kp onto Kp.* In `M6 E Y`, adjacent active vertices lie in the same block (Kp or one gadget). Let `C := gmutateSeq … = grelabel π̂ (M6 E Y)`.
   It is `KpConn`, and `C (kp a) (kp b) ≠ 0` implies `M6 E Y (π̂ (kp a)) (π̂ (kp b)) ≠ 0`. So all `π (inl a)`, `a ∈ Kp`, lie in one block.
   A gadget block has 4 elements and `|Kp| = 2|K| ≥ 6` (E5), so `Fintype.card_le_of_injective` rules out a gadget. Hence
   `π (inl a) = inl (σ a)` for a permutation σ of Kp (`Finite.injective_iff_bijective`, `Equiv.ofBijective`; this is in a
   proof, so noncomputable constructions are fine). Consequently π maps Gad to Gad.
5. *Shape.* By 2, `P (gmutateSeq (ksKp.map kp) (M6 E X)) = P C`, and `P C (a) y = M6 E Y (kp (σ a)) (π̂ y)`. This gives (S1);
   (S2) and (S3) via skewness, because π̂ fixes Fr; and (S4) because π̂ maps Gad to Gad. So `Reach5 E X Y` holds with the word `ksKp`.

### 2.5 Making every index mutable (Tang §7; barriers: Prop 7.1, gcd invariance, scaling, computable p_f)

#### 2.5.1 Triangles (generic)

`α` (old active) and `β` (old frozen) are finite types, `Tri β := β × Bool × Fin 3`, and the new index type is `(α ⊕ β) ⊕ Tri β`.
`cyc3 i i' := if i' = i + 1 then 1 else if i = i' + 1 then −1 else 0` on `Fin 3`; it is antisymmetric, with zero row and column sums.
`attach B G` for `B : Matrix (α ⊕ β) (α ⊕ β) ℤ` and `G : β → ℤ`:
- `(inl x, inl y) ↦ B x y`;
- `(inr (f,b,i), inr (f',b',i')) ↦ if (f,b) = (f',b') then G f * cyc3 i i' else 0` (two oriented 3-cycles of weight `G f` per `f`);
- `(inl (inr f'), inr (f,b,i)) ↦ if f' = f ∧ i = 0 then (if b then G f else −G f) else 0`, with the transpose negated
  (one edge of weight `G f` from `f` to vertex 0 of each triangle, with opposite signs);
- all other entries 0.

#### 2.5.2 Prop 7.1

**Statement (`unfreeze_forward`).** Assume `B`, `B'` are skew, every entry of `B` is even, and `G f` is even with `G f ≥ 2`. Suppose
`gmutateSeq ks (attach B G) = grelabel π (attach B' G)`, where π maps every `inl x` to some `inl y` and fixes every `inl (inr f)`.
Then there are `ks' : List α` and `π' : Perm α` with `gmutateSeq (ks'.map inl) B = grelabel (π'.sumCongr 1) B'`.
**Converse (`unfreeze_backward`).** If `gmutateSeq (ks.map inl) B = grelabel (π'.sumCongr 1) B'`, then
`GMutEquiv (attach B G) (attach B' G)`, witnessed by the word `ks.map (inl ∘ inl)` and the permutation `(π'.sumCongr 1).sumCongr 1`.
Reason: old active mutations never touch triangle data, because every triangle is attached only at a frozen index, which is never mutated.

**Proof of `unfreeze_forward`.** Write `B̂ := attach B G` and `v₀ := indicator of Tri` (0 on old indices). Let `act` be everything.
1. `(B̂, v₀)` is Good. All entries are even. Kernel: a triangle row has `G − G` inside its triangle, plus the attachment entry times
   `v₀ f = 0`. Row `f` has `+G f − G f` (the two attachments). The other old rows are 0.
   Budgets: `G f ≥ 2 = 2 v₀` at triangle vertices (exactly one positive in-triangle edge); `G f ≥ 0` at `f`; `0 ≥ 0` at old active
   indices. So **only the non-strict Lemma 4.1 applies** (old active budgets are 0 = 2v). `normalize` gives a `NonDecPath` word
   `ks'` with the same endpoint `(C, w) = (grelabel π (attach B' G), w)`.
2. *Old frozen coordinates vanish at the endpoint.* From `grelabel π A *ᵥ w = 0` we get `A *ᵥ (w ∘ π.symm) = 0`. Sum this kernel
   equation over the three vertices of triangle `(f, true)` of `A = attach B' G`. Column sums of `cyc3` vanish, and only vertex 0 meets
   `f`. The sum gives `−G f · (w ∘ π.symm) (inl (inr f)) = 0`. Since π fixes `inl (inr f)`, `w (inl (inr f)) = 0`.
3. By monotone coordinates (§2.2), `v (inl (inr f)) = 0` at **every** state of the normalised path.
4. *No letter of `ks'` is an old frozen index.* Suppose the first one is at position p, with letter `f`. Along the prefix, the following
   invariants hold. They are preserved by old active and triangle letters, using (c4) and the kernel:
   (I1) no entries between distinct triangles;
   (I2) entries between triangle `(f', b')` and old indices vanish except in row/column `inl (inr f')`;
   (I3) `∑_i B (inl (inr f)) (inr (f,true,i)) · v (inr (f,true,i)) = G f` ("restricted charge").
   (I3) is preserved by a mutation at a vertex `k` of triangle `(f,true)` by the **restricted charge lemma (T11)**. Let `T ∋ k`, `x ≠ k`,
   `∑_{j∈T} B k j v j = 0`, and `B k j * v j = 0` for every `j ∉ T`. Then `∑_{j∈T} (gmutate k B) x j · (transport B v k) j = ∑_{j∈T} B x j v j`.
   (Same computation as (T3), restricted to T: the corrections sum to `B x k · budget_k`, and the new k-term is `−B x k (budget_k − v_k)`.)
   Its hypotheses hold by (I1), (I2) and step 3 (`v f = 0`). A mutation elsewhere does not change the entries `(f, T)` (the corrections contain a 0 by (I1) or (I2)) nor `v` on T.
   Tang applies (4.2) here, but `f` is not frozen in the enlarged matrix; (T11) is the precise statement that is needed.
   At the state before step p: `budget f ≥ ∑_{j∈T} pos (B f j) v j ≥ ∑_{j∈T} B f j v j = G f > 0` (since `v ≥ 0`). After the mutation,
   `v f = budget f − 0 > 0`, which contradicts step 3.
5. *Old block evolution.* Along `ks'` (old active and triangle letters only, with (I1) and (I2) holding throughout), the old block of the
   current matrix equals `gmutateSeq (old active letters of ks') B`. A triangle letter `k` changes an old–old entry `(x,y)` by
   `corr (B x k) (B k y)`, which is nonzero only if `x = y = inl (inr f')`. In that case it is `corr (u, −u) = 0` by (c5).
   An old active letter acts on the old block as `gmutate`, since the corrections use only old entries.
6. π restricted to the old indices gives `π'' : Perm (α ⊕ β)` that fixes β pointwise (`Equiv.Perm.subtypePerm`, or `Sum.getLeft` with
   proofs). Then π'' = `π'.sumCongr 1` for `π' : Perm α`, and restricting the endpoint equation to the old block gives the claim. ∎

#### 2.5.3 Scaling (Tang: "multiply the frozen row and column at f by 2p_f")

`lam p : I6 → ℤ`, `lam p (inl _) = 1`, `lam p (inr f) = 2 * p f`, and `M6s E p d := scale (lam p) (M6 E d)`. By (T9) (λ = 1 on active
letters; `λ ∘ (π.sumCongr 1) = λ`; injectivity): `MutEquivFix (M6 E X) (M6 E Y) ↔ MutEquivFix (M6s E p X) (M6s E p Y)`.

#### 2.5.4 Row gcds and the choice of p_f (computable)

`Kstar E := max 2 (Finset.univ.sup fun q : K × K => (E q.1 q.2).natAbs)` is computable. `PHyp E p` for `p : Fr → ℕ` means:
(P1) p is injective; (P2) `Kstar E < p f`; (P3) `p f ≠ p g ^ 2` for all `f, g`.
`M7 E p d := attach (M6s E p d) (fun f => 4 * (p f)^2)` on `I7 := I6 ⊕ Tri Fr`. For every `d`, by (T10) and direct inspection:
- (g1) old active `x`: `0 < rowGcd ≤ Kstar`. A Kp row contains `±E s t ≠ 0` for some t (some term of (E3) is nonzero). A gadget row
  contains `±2`. The gcd divides that entry (`Int.le_of_dvd`) and is nonzero (`Finset.gcd_eq_zero_iff`).
- (g2) old frozen `f`: `rowGcd = 4 p f`. Every entry is `2 p f ·` (an even M6 entry), or 0, or `±4 (p f)^2`, so `4 p f` divides the
  gcd. Conversely the gcd divides the entry `2 p f · 2` in a gadget `(f, g)` with `g ≠ f`, which exists because `|Fr| ≥ 2`.
- (g3) a vertex of a triangle at `f`: `rowGcd = 4 (p f)^2`. All entries are `0` or `±4 (p f)^2`, and at least one is nonzero.
From `gmutateSeq ks (M7 X) = grelabel π (M7 Y)`, (T10) gives `rowGcd (M7 X) x = rowGcd (M7 Y) (π x)` for all x. By (P2) and (P3):
old active maps to old active, and `π (inl (inr f))` has gcd `4 p f`, so it is `inl (inr f')` with `p f' = p f`, hence `f' = f` by (P1).
(It cannot be a triangle vertex by (P3), nor old active by (P2).) These are the hypotheses of `unfreeze_forward`.

**Computable p.** In the instance (Q10), `p f := Pb + idxFr f` with `Pb := Kstar E + |Fr| + 1` and an explicit injective
`idxFr : Fr → ℕ` with values `< |Fr|`. Then (P2) is clear, and (P3) holds because `(p g)^2 ≥ Pb^2 ≥ 2·Pb > Pb + |Fr| > p f`.
Tang asks for distinct odd primes; primality and oddness are not used anywhere: the gcd at f is `2 p f · 2` regardless.
No `Nat.find` or prime search appears in the data.

#### 2.5.5 Assembly of the quiver side

`gMutEquiv_M7_iff (hE : EHyp E) (hp : PHyp E p) : GMutEquiv (M7 E p X) (M7 E p Y) ↔ MutEquivFix (M6 E X) (M6 E Y)` combines 2.5.2–2.5.4.
With §§2.3–2.4: `rowOrbit_iff_gMutEquiv : RowOrbit (Dof E) X Y ↔ GMutEquiv (M7 E p X) (M7 E p Y)`, and with `mutEquiv_reindex_iff`
(Q0) we get `rowOrbit_iff_mutEquiv` (§1), **the intermediate theorem**. Skewness: `M7_skew : GIsSkew (M7 E p d)`.

### 2.6 Row orbits (the interface between the quiver side and §3)

For `D : Matrix K K ℤ`:
`rowRefl D s x := fun t => x t − D s t * x s` (with `D s s = 2` this is Tang's (3.2): `x'_s = −x_s`, `x'_t = x_t − D_st x_s`),
`rowAct D ks x := ks.foldl (fun x s => rowRefl D s x) x`, and
`RowOrbit D X Y :⟺ ∃ ks : List K, ∀ a, rowAct D ks (X a) = Y a` (simultaneous orbit of the rows `X a`, `a : R`).
Basic lemmas: if `D s s = 2`, then `rowRefl D s` is an involution; `rowAct_append`; `rowAct D ks.reverse (rowAct D ks x) = x`;
`rowAct` is additive and ℤ-linear (`rowAct_add`, `rowAct_smul`, `rowAct_sum`); if `D s s' = 0 = D s' s`, then `rowRefl s`
and `rowRefl s'` commute.

### 2.7 The simultaneous orbit of four rows (Tang §3; barrier: faithfulness and the stabilizer)

**Data (generic).** `V4 := Fin 2 × Fin 2`. A 2×2 matrix `X` *is* the vector `fun q => X q.1 q.2`; the order (0,0),(0,1),(1,0),(1,1)
is Tang's (a,b,c,d). `bil x y := x(0,0) y(1,1) − x(0,1) y(1,0) − x(1,0) y(0,1) + x(1,1) y(0,0)` (Tang's `xᵀJy`). It is symmetric,
and `bil (vec g) (vec X) = tr (adj g · X)`. Let `jvec x := ![[x(1,1), −x(1,0)], [−x(0,1), x(0,0)]]` (so `bil x y = ∑ q, jvec x q * y q`)
and `refl v : Matrix V4 V4 ℤ := fun a b => (if a = b then 1 else 0) − v a * jvec v b`. Then `refl v *ᵥ z = z − bil v z • v`.
For `m : ℕ` and normals `v : Fin m → V4 → ℤ`, `FrameHyp m v` means:
(F1) `2 ≤ m`; (F2) `bil (v i) (v i) = 2`; (F3) `bil (v i) (v j) % 4 = 2`; (F4) `∀ z, (∀ i, bil z (v i) = 0) → z = 0`.
Let `A i j := bil (v i) (v j)` and `Lodd := 2 * (Finset.univ.sup fun q : Fin m × Fin m => (A q.1 q.2).natAbs) + 3`
(odd, and `> 2 + |A|/2`). On `K := Fin m × Bool` (Tang's i+ = (i,false), i− = (i,true)):
`Dmat (i,b) (j,c) := if i = j then (if b = c then 2 else 0) else (if b = c then −Lodd + A i j / 2 else −Lodd − A i j / 2)`.
`fRow z (i,b) := sgn b * bil z (v i)` (Tang's f). `Emat (i,b) (j,c) := if i < j then −Dmat … else if j < i then Dmat … else 0`.
Facts (Q7): `Dmat` is symmetric, has diagonal 2, mates (`(i,b),(i,!b)`) have entry 0, and entries between different blocks are even and `≤ −2`
(by (F3), `A/2` is odd and Lodd is odd). Hence `Dmat = Dof Emat` and `EHyp Emat`: the budget is `2·Lodd·(m−1) > 2`; connectivity
through a third block uses (F1); `card K = 2m ≥ 4`.

**Theorem (`frame_iff`).** Assume `FrameHyp m v` and `L L' : Matrix V4 V4 ℤ` with `L * L' = 1` and `L' * L = 1`. Then
```
RowOrbit (Dmat v) (fun a => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1))
  ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L.
```
Tang's W, the quotient by the radical, faithfulness and the ι-argument are all replaced by the steps below. Only the
"last-syllable" half of Tang's positivity argument is used. (Numerical sanity check: `lean/scratch-Q/checks3.py`.)

**(a) c_i on f-rows.** Let `pairOf i := [(i,false), (i,true)]`. Then `rowAct (pairOf i) (fRow z) = fRow (refl (v i) *ᵥ z)`.
Closed form of firing both mates: `x' (i,·) = −x (i,·)` and `x' t = x t − (D (i,false) t − D (i,true) t) · x (i,false)` for `t.1 ≠ i`.
Here `D(i,false)(j,c) − D(i,true)(j,c) = sgn c · A i j` and `bil (refl (v i) z) (v j) = bil z (v j) − A i j · bil z (v i)`.
Consequently `rowAct (l.flatMap pairOf) (fRow z) = fRow ((l.reverse.map (refl ∘ v)).prod *ᵥ z)`.
**(⟸)** Given `(l.map (refl ∘ v)).prod = L`, take `ks := l.reverse.flatMap pairOf`.

**(b) Symmetric and antisymmetric rows.** `Sym x :⟺ ∀ i, x (i,false) = x (i,true)` and `Anti x :⟺ ∀ i, x (i,true) = −x (i,false)`.
Every `fRow z` is Anti. Firing both mates preserves Sym, because `D (i,false) t + D (i,true) t = −2·Lodd` does not depend on the sign of t.

**(c) Syllable normal form.** A syllable is `(i, p)` with `p : Bool × Bool`, `p ≠ (false, false)`, acting by `rowRefl (i,false)` if `p.1`,
then `rowRefl (i,true)` if `p.2`. A syllable list is *reduced* if consecutive blocks differ. `syl : List K → List (Fin m × Bool × Bool)`
is the stack normalisation: to append the letter `(i, b)`, xor `b` into the top syllable if the top is in block i, delete the syllable
if it becomes `(false, false)`, and otherwise push a new syllable. `syl ks` is reduced and has the same action as `ks` on every row
(mates commute and each `rowRefl` is an involution, by (2.6)).

**(d) Positivity invariant (Tang's faithfulness argument, last-syllable form).** `x₀ := fun _ => 2·Lodd·(m−1) − 2 > 0`. It equals
`vecMul (−𝟙) Dmat` and is Sym. Let `Inv x i` be the conjunction of:
(i) for every `t` with `t.1 ≠ i`: `0 < x t` and `negMass i x ≤ x t`, where `negMass i x := ∑_b pos (−x (i,b))`;
(ii) `x (i,b) ≠ 0` for both b; (iii) `x (i,b) < 0` iff the syllable fired `(i,b)`.
If `x` is all positive, or `Inv x j` holds with `j ≠ i`, then after a syllable `(i,p)` we have `Inv x' i` with fired set p.
*Proof:* the fired coordinates satisfy `x_s ≥ negMass j x` and `T := ∑_{fired} x_s ≥ negMass j x`, with `T > 0`. Outside block i,
`x' t ≥ x t + 2T` because `D ≤ −2`. On block j, `x t ≥ −negMass j x ≥ −T`, so `x' t ≥ T = negMass i x'`. The unfired mate is unchanged
and positive. Hence, for a nonempty reduced list, the final row satisfies `Inv · i_last`, and its block `i_last` has opposite
signs if the last syllable is single (`p = (true,false)` or `(false,true)`). Such a row is not Sym.

**(e) Adjointness.** For symmetric D with diagonal 2 and `colRefl s y := y − (D *ᵥ y) s • Pi.single s 1`:
`rowRefl s (vecMul y D) = vecMul (colRefl s y) D` and `dot (rowRefl s x) y' = dot x (colRefl s y')`. By induction on `ks`
(from the right):
  `dot (rowAct ks (vecMul y D)) y' = dot (rowAct ks.reverse (vecMul y' D)) y`.

**(f) Proof of (⟹).** Suppose `rowAct ks (fRow e_a) = fRow (L e_a)` for all a.
1. Reversing gives `rowAct ks.reverse (fRow (L e_a)) = fRow e_a`.
2. `fRow (v i) = Σ_a c_a fRow (L e_a)` with `c := L' *ᵥ v i` (f is linear, `v i = L (L' v i)`). By linearity,
   `rowAct ks.reverse (fRow (v i)) = fRow c`, which is Anti.
3. `fRow (v i) = vecMul u_i Dmat` with `u_i := Pi.single (i,false) 1 − Pi.single (i,true) 1`. Check: `D(i,false)(j,c) − D(i,true)(j,c) = sgn c · A i j`,
   including `j = i`, where `A i i = 2`.
4. By (e) with `y = −𝟙` and `y' = u_i`: `(rowAct ks x₀)(i,false) − (rowAct ks x₀)(i,true) = dot (rowAct ks x₀) u_i
   = dot (rowAct ks.reverse (fRow (v i))) (−𝟙) = −(sum of an Anti row) = 0`. So `rowAct ks x₀` is Sym.
5. `rowAct ks x₀ = sylAct (syl ks) x₀` is Sym. By (d) and (b), induction from the end of the reduced list shows that **every syllable
   is full** `(true,true)`. The last one must be full by (d). Removing it applies a full syllable again (an involution), which keeps the
   row Sym by (b), and the remaining list is reduced. So `syl ks` is `l.map (·, true, true)` and `rowAct ks = rowAct (l.flatMap pairOf)` on all rows.
6. By (a), `fRow (L e_a) = fRow (P e_a)` with `P := (l.reverse.map (refl ∘ v)).prod`. By (F4), f is injective, so `L e_a = P e_a` for
   all a, hence `L = P`. Take the list `l.reverse`. ∎
The radical of D, the eigenvalue computation and the rank of T₀ are not needed. Only (F4), which is injectivity of f, is used, and it
is proved from four fixed vectors (§2.8.5).

### 2.8 A fixed reflection group with undecidable membership (Tang §2; barriers: ping-pong, (F×F)⋊C₂, r_g, G → G₀, eq. (commutator))

Fix `k` and `rels : List (Word k)`, and write `relSet := {g | ∃ r ∈ rels, FreeGroup.mk r = g}` and `G := FreeGroup (Fin k) ⧸ normalClosure relSet`.
Then `IsTrivial rels u ↔ (FreeGroup.mk u : G) = 1` (`QuotientGroup.eq_one_iff`).

#### 2.8.1 Generators and the ping-pong embedding F ↪ Γ(4)

`inductive Gen (k : ℕ) | x | t (i : Fin k) | s (i : Fin k) | pad (e : Fin 2)  deriving DecidableEq, Fintype`
(this compiles; `Nontrivial (Gen k)` holds via `x ≠ pad 0`). `F := FreeGroup (Gen k)`.
`Gen.idx : x ↦ 1, pad e ↦ 2 + e, t i ↦ 4 + 2i, s i ↦ 5 + 2i` is injective and takes values `≥ 1`.
`gmat j := !![1 + 16j, −64j²; 4, 1 − 16j]` (= U^j V U^{−j}, det 1). `genSL q : SL(2,ℤ) := ⟨gmat q.idx, _⟩` and
`φ := FreeGroup.lift genSL : F →* SL(2,ℤ)`.

**φ is injective** by `FreeGroup.injective_lift_of_ping_pong` (its `ι` and `G` must live in the same universe; both are in `Type`).
Mathlib has no `MulAction SL(2,ℤ) (Fin 2 → ℤ)` (probe). Define one on `NZ := {v : Fin 2 → ℤ // v ≠ 0}` by `g • v := ⟨g *ᵥ v, _⟩`
(nonzero because `adj g * g = 1`). For `q : Gen k`, put `j := q.idx`, `p' := v 0 − 4 j v 1`, `w := v 1`:
`X q := {v | w ≠ 0 ∧ 0 ≤ p' * w ∧ |p'| < |w|}` and `Y q := {v | p' * w < 0 ∧ |p'| < |w|}`.
In the coordinates `(p', w)`, `gmat j` acts as `(p', w) ↦ (p', w + 4p')` and its inverse as `(p', w) ↦ (p', w − 4p')`; this is a ring identity.
- `hX : genSL q • (Y q)ᶜ ⊆ X q`. If `p' w ≥ 0`: `p'(w + 4p') ≥ 0`. If `p' = 0`, then `w ≠ 0` (v ≠ 0) and `|p'| < |w|`. If `p' ≠ 0`,
  then `|w + 4p'| = |w| + 4|p'| > |p'|`. If `p' w < 0` and `|p'| ≥ |w|`: `|w + 4p'| ≥ 3|p'| > |p'|` and `p'(w + 4p') ≥ 3p'² > 0`.
- `hY` is symmetric, with `−4`.
- Disjointness: for `j ≠ j'`, `|p − 4jw| < |w|` and `|p − 4j'w| < |w|` give `4|j − j'||w| < 2|w|`, impossible. `X q ∩ Y q = ∅` by the sign condition.
  `X q` is nonempty (`(4j, 1)`).
All of these are `nlinarith`/`omega` goals after `rcases` on signs. (Sanity check: `lean/scratch-Q/checks4.py`.)
**Γ(4):** `φ w ∈ CongruenceSubgroup.Gamma 4` for all w (`FreeGroup.range_lift_le` and `CongruenceSubgroup.Gamma_mem`: the
generators are `≡ I mod 4`).

#### 2.8.2 θ, 𝒯, N, M and eq. (fibre) in the form needed

`subst := FreeGroup.lift (fun i => of (t i) * of (s i)) : FreeGroup (Fin k) →* F` and `θ := FreeGroup.lift (fun q => (of q)⁻¹)`
with `θ ∘ θ = id` (`FreeGroup.ext_hom`). `𝓡 := rels.map (subst ∘ FreeGroup.mk)`.
`𝒯 := allGens.map of ++ 𝓡 ++ (allGens ×ˢ 𝓡).map (fun (q,R) => of q * R)` with `allGens := [x, pad 0, pad 1] ++ ⋯`, listing every
generator. **The relators `q²` and the extra C₂ factors of the paper are not used.**
`N := normalClosure {θ g * g | g ∈ 𝒯}`. `M := Subgroup.closure {(g, g⁻¹) | g ∈ 𝒯} ≤ F × F`. `w u := ⁅of x, subst (mk u)⁆`.

**`mem_N_iff_mem_M` : `w ∈ N ↔ (w, 1) ∈ M`** for every `w : F`.
- `M` is swap-invariant: by closure induction, since `(g, g⁻¹) ↦ (g⁻¹, g) = (g, g⁻¹)⁻¹`.
- (⟸) `H := MonoidHom.eqLocus (π ∘ θ ∘ fst) (π ∘ snd)` with `π := QuotientGroup.mk' N` is a subgroup containing every generator,
  because `π (θ g) = π g⁻¹ ⟺ θ g * g ∈ N`. So `M ≤ H`. If `(w,1) ∈ M`, then `(1, w) ∈ M` by swap invariance, hence `π w = π (θ 1) = 1`.
- (⟹) `Δ := MonoidHom.prod id θ` has range in M (generators `Δ (of q) = (of q, (of q)⁻¹)`; `FreeGroup.range_lift_le`).
  `(g, θ g)⁻¹ (g, g⁻¹) = (1, (g θ g)⁻¹)`, so `(1, g θ g) ∈ M`. Conjugating by `Δ g` gives `(1, θ g * g) ∈ M`. The set `{c | (1, c) ∈ M}`
  is a subgroup, and it is normal: conjugating `(1, c)` by `Δ (θ b)` gives `(1, b c b⁻¹)`. Hence it contains N. So `(1, w) ∈ M`,
  and `(w, 1) ∈ M` by swap invariance.

#### 2.8.3 G → G₀ and eq. (commutator) by permutation representations (replaces `PushoutI` and normal forms)

**Coset-reversing involution.** For `a : G`, let `ρ h := Quotient.out ⟦h⟧` for the setoid `QuotientGroup.rightRel (zpowers a)`
(`rightRel_apply : r x y ↔ y * x⁻¹ ∈ s`). Then `ρ h * h⁻¹ ∈ zpowers a`, and `ρ (a^n h) = ρ h`. Define `T_a h := ρ h * h⁻¹ * ρ h`.
Then (i) `T_a ∘ T_a = id`, so T_a is a permutation; (ii) `T_a (a * T_a h) = a⁻¹ * h`.
Proof: `T_a h = (ρ h h⁻¹) ρ h` lies in the class of h, so `ρ (T_a h) = ρ h`, and (i) follows by computation. For (ii),
`ρ (a T_a h) = ρ h` as well, and `T_a (a T_a h) = h ρ⁻¹ a⁻¹ ρ = a⁻¹ h`, because `h ρ⁻¹ ∈ zpowers a` commutes with a.
Hence, with `L_a := MulAction.toPerm a` (left multiplication), `T_a² = 1` and `(T_a * L_a)² = 1`. Choice is used only inside proofs.

**χ.** `act σ : Perm (Bool × G)` applies σ on the `true` component; `act` is a hom `Perm G →* Perm (Bool × G)`. `swapB` flips the Bool.
`χ := FreeGroup.lift (x ↦ swapB, t i ↦ act T_{a_i}, s i ↦ act (T_{a_i} * L_{a_i}), pad e ↦ 1) : F →* Perm (Bool × G)`, where `a_i := [of i]`.
Every generator image is an involution, so `χ ∘ θ = χ` (`ext_hom`). `χ ∘ subst = act ∘ L ∘ mk` on `FreeGroup (Fin k)` (ext_hom:
`T T L = L`). So `χ R = 1` for every `R ∈ 𝓡`, and `χ (θ g * g) = (χ g)² = 1` for every `g ∈ 𝒯` (the three kinds). Hence `N ≤ ker χ`.

**`isTrivial_iff_mem_N` : `IsTrivial rels u ↔ w u ∈ N`.**
- (⟸) `χ (w u) = 1`. Evaluate at `(false, 1)`: `⁅swapB, act L_{[u]}⁆ (false, 1) = (false, [u])` (Perm product = composition,
  `Equiv.Perm.mul_apply`). So `[u] = 1`.
- (⟹) `π R` is central in `F ⧸ N` for `R ∈ 𝓡`. From `θ (of q * R) (of q * R) ∈ N` and `θ R * R ∈ N` we get
  `π (of q)⁻¹ π R⁻¹ π (of q) π R = 1`, so `π R` commutes with every `π (of q)`. These generate `F ⧸ N`
  (`FreeGroup.closure_range_of`, `mk'_surjective`). `comap π (center)` is normal (`Subgroup.Normal.comap`) and contains `𝓡`,
  hence contains `normalClosure 𝓡`, which contains `subst (mk u)` when `mk u ∈ normalClosure relSet` (comap of a normal subgroup along
  subst, `normalClosure_le_normal`). So `π (subst (mk u))` is central and `π (w u) = 1`.

#### 2.8.4 The representation of (F×F)⋊C₂ and eq. (membership)

`adj2 a := !![a 1 1, −a 0 1; −a 1 0, a 0 0]` (= `Matrix.adjugate` by `Matrix.adjugate_fin_two`; computable and fast).
`Lam a b : Matrix V4 V4 ℤ := fun p q => a p.1 q.1 * adj2 b q.2 p.2`, so `Lam a b *ᵥ vec X = vec (a * X * adj2 b)`.
`Smat := refl (vec 1)`, so `Smat *ᵥ vec X = vec (−adj2 X)`.
Ring identities (no det needed unless stated):
`Lam (a a') (b b') = Lam a b * Lam a' b'`; `Smat * Lam a b * Smat = Lam b a`; `Smat * Smat = 1`;
`refl (vec g) = Lam g (adj2 g) * Smat` if `det g = 1` (Tang's `r_g = −g adj(·) g`); `bil (vec g) (vec g) = 2 det g`.
Write `Λ̂ (a, b) := Lam (φ a) (φ b)` on `F × F`; it is multiplicative.

**`mem_M_iff_refl` : `(w, 1) ∈ M ↔ Λ̂ (w, 1) ∈ Submonoid.closure (range (refl ∘ vT))`.** The normals are `vT 0 = vec 1` and
`vT (1 + i) = vec (φ (𝒯 i))`.
- (⟹) `Subgroup.closure_induction_left` on M: `Λ̂ ((g, g⁻¹) y) = refl (vec φg) * Smat * Λ̂ y` and
  `Λ̂ ((g, g⁻¹)⁻¹ y) = Smat * refl (vec φg) * Λ̂ y`.
- (⟸) `Submonoid.exists_list_of_mem_closure` gives a list. By induction over the list, the product lies in
  `Ω := {Λ̂ m | m ∈ M} ∪ {Λ̂ m * Smat | m ∈ M}`. Left multiplication by `Smat` uses `Smat Λ̂(a,b) = Λ̂(b,a) Smat` and swap invariance.
  Left multiplication by `refl (vec φg) = Λ̂(g, g⁻¹) Smat` gives `Λ̂(g b, g⁻¹ a)` (times `Smat`), and `(g b, g⁻¹ a) = (g, g⁻¹)·(b, a) ∈ M`.
  Then:
  *Case `Λ̂ (w,1) = Λ̂ (a,b)`, `(a,b) ∈ M`* (faithfulness). Apply to `vec X` for `X = 1, E₀₀, E₀₁, E₁₀`. We get `φ w = φa · adj(φ b)`, and
  `C := adj (φ b)` commutes with the `E_ij`. So `C = c·1` with `c² = 1`, and `c ≡ 1 mod 4` (Γ(4)), so `c = 1`. Hence `φ b = 1`,
  `b = 1` (φ injective), `φ w = φ a`, `w = a`, and `(w, 1) = (a, b) ∈ M`.
  *Case `Λ̂ (w,1) = Λ̂ (a,b) * Smat`* (impossible; replaces Tang's determinant argument). We get `φw X = −φa adj(X) C` for all X.
  At `X = 1`, `C X = adj(X) C` for all X. Hence `C E₀₀ = E₁₁ C` and `C E₀₁ = −E₀₁ C`, so
  `C E₀₁ = C E₀₀ E₀₁ = E₁₁ C E₀₁ = −E₁₁ E₀₁ C = 0`. That forces `C 0 0 = C 1 0 = 0`, so `det C = 0 ≠ 1`.

**`isTrivial_iff_refl`** (eq. (membership), the export of Q8):
`IsTrivial rels u ↔ ∃ l : List (Fin (mT rels)), (l.map fun i => refl (vT rels i)).prod = LT rels u`
with `LT u := Lam (wmat (commW u)) 1` and the computable word data of §2.8.5. It combines 2.8.3, 2.8.2 and 2.8.4 with
`wmat (commW u) = φ (w u)` and `Submonoid.exists_list_of_mem_closure` (plus its converse `List.prod_mem`).

#### 2.8.5 Computable word data and `FrameHyp` for the instance

`GWord k := List (Gen k × Bool)`.
`substW u := u.flatMap (fun (i,b) => if b then [(t i,true),(s i,true)] else [(s i,false),(t i,false)])`.
`invW w := (w.map fun (q,b) => (q, !b)).reverse`.
`commW u := [(x,true)] ++ substW u ++ [(x,false)] ++ invW (substW u)`.
`TW := allGens.map (fun q => [(q,true)]) ++ rels.map substW ++ allGens.flatMap (fun q => (rels.map substW).map ((q,true) :: ·))`.
`gList := [] :: TW`, `mT := gList.length`.
`wmat w := (w.map fun (q,b) => if b then gmat q.idx else adj2 (gmat q.idx)).prod`, and `vT i q := wmat (gList.get i) q.1 q.2`.
Bridge lemmas: `FreeGroup.mk (substW u) = subst (FreeGroup.mk u)`, `mk (invW w) = (mk w)⁻¹`, `mk (commW u) = w u`,
`wmat w = ↑(φ (FreeGroup.mk w))` (`FreeGroup.lift_mk`, `SpecialLinearGroup.coe_inv`, `adjugate_fin_two`), and
`(TW.map FreeGroup.mk) = 𝒯`.
`FrameHyp (mT rels) (vT rels)`:
(F1) `mT ≥ 4`;
(F2) `bil (vec g) (vec g) = 2 det g = 2`;
(F3) `bil (vec g) (vec h) = tr (adj g · h)`, and `adj g · h ∈ Γ(4)` has diagonal `≡ 1 mod 4`, so the trace is `≡ 2 mod 4`;
(F4) the first four normals are fixed constants: `vec 1 = (1,0,0,1)`, `vec (gmat 1) = (17,−64,4,−15)`, `vec (gmat 2) = (33,−256,4,−31)`,
`vec (gmat 3) = (49,−576,4,−47)` (positions 0–3 of `gList`, coming from `[]`, `x`, `pad 0`, `pad 1`). The four equations
`bil z (·) = 0` force `z = 0`. This is a 4×4 linear system with determinant 16384 (checked numerically), solved by `omega` or
`linear_combination`. Tang needs `|𝒜| ≥ 2` for the same reason; the padding generators give it for every k, including k = 0.
`LT u` is invertible with `LT u * Lam (adj2 W) 1 = 1 = Lam (adj2 W) 1 * LT u`, where `W := wmat (commW u)` and `det W = 1`.

### 2.9 Instance, assembly and computability (Tang §8; barrier: computable data and the final statements)

#### 2.9.1 The instance for a presentation (all computable `def`s)

`KT := Fin (mT rels) × Bool`, `RT := V4`, `ET := Emat (vT rels)`, `XT a := fRow (vT rels) (Pi.single a 1)`,
`YT u a := fRow (vT rels) (LT rels u *ᵥ Pi.single a 1)`.
`idxFr : Fr KT V4 → ℕ`, `inl (i,b) ↦ 2i + b.toNat`, `inr (a,c) ↦ 2·mT + 2·a.val + c.val` (injective, `< |Fr| = 2mT + 4`).
`pT f := Pb + idxFr f` with `Pb := Kstar ET + (2·mT + 4) + 1`.
`I7 := ((Kp ⊕ Gad) ⊕ Fr) ⊕ Tri Fr` and `eT : I7 ≃ Fin NT`, built from `Equiv.sumCongr`, `Equiv.prodCongr`, `finSumFinEquiv`,
`finProdFinEquiv` and `finTwoEquiv.symm` (all computable; `#eval` works, see the probe). `NT` is the literal arithmetic expression that the
equivalence's type produces (with `nK = mT·2`, `nFr = nK + 2·2`: `NT = ((nK·2 + nFr·nFr·4) + nFr) + nFr·2·3`).
There is no `Fintype.card` and no `Fintype.equivFin` in the data.
`quiverOf rels (d : RT → KT → ℤ) : Mat (NT rels) := Matrix.reindex eT eT (M7 ET pT d)`.
**`isTrivial_iff_mutEquiv` : `IsTrivial rels u ↔ MutEquiv (quiverOf rels (XT rels)) (quiverOf rels (YT rels u))`**
is `isTrivial_iff_refl`, then `frame_iff` with `L = LT u`, `L' = Lam (adj2 W) 1`, then `Dmat_eq_Dof`, then `rowOrbit_iff_mutEquiv`
with `ehyp_Emat` and `phyp_pT`.

#### 2.9.2 Integer primitive recursion (missing from Mathlib: checked by grep, no `Primrec` lemma mentions ℤ)

`Primcodable ℤ` comes from `Denumerable.int` (`encode = Equiv.intEquivNat = intEquivNatSumNat.trans natSumNatEquivNat`).
`Primcodable (ℕ ⊕ ℕ)` encodes `inl n ↦ 2n` and `inr n ↦ 2n+1`, exactly as `natSumNatEquivNat` does. So
`encode (Equiv.intEquivNatSumNat z) = encode z`, and both `intEquivNatSumNat` and its inverse are primrec (via `Primrec.encode_iff` /
`Primrec.nat_iff`). Then `int_neg`, `int_add`, `int_sub`, `int_mul`, `int_pos` (`max · 0`), `int_ofNat` are built by `Primrec.sumCasesOn`,
`Primrec.ite`, and the ℕ operations (`nat_add`, `nat_sub`, `nat_mul`, comparison), by sign cases. Names live in namespace
`Tang` (e.g. `Tang.primrec_int_add`) to avoid future clashes with Mathlib.

#### 2.9.3 Computability of `tangQuiver`

`W u := wmat (commW u) = gmat 1 * P u * adj2 (gmat 1) * adj2 (P u)`, where `P u := wmat (substW u)` is a fold over u of
`lm : Fin k × Bool → Matrix (Fin 2) (Fin 2) ℤ`. The identity uses `wmat (invW w) = adj2 (wmat w)` (all letters have det 1).
`lm` is primrec by `Primrec.dom_finite`, and the fold by `Primrec.list_foldl`. Note that `List.prod` unfolds through `foldr`/`foldl`
depending on the core version; use `List.prod_eq_foldl` (or the corresponding core lemma) to match the shape of `Primrec.list_foldl`.
2×2 integer matrices are `Fin 2 → Fin 2 → ℤ` (`Primcodable.finArrow` twice), and their product is primrec by `Primrec.fin_curry` and the integer operations.
**Affine decomposition (`quiverOf_affine`).** `M7 E p d = M7 E p 0 + M7lin E p d` with `M7lin` additive and homogeneous in d (only data-row
entries depend on d). `YT u` is linear in `LT u = Lam (W u) 1`, which is linear in `W u`. Hence
`quiverOf (YT u) i j = κ₀ i j + ∑ q : V4, κ i j q * W u q.1 q.2`, where `κ₀ i j := (reindex eT eT (M7 ET pT 0)) i j` (all data rows zero) and
`κ i j q := (reindex eT eT (M7lin ET pT (YT_L (Lam (single q) 1)))) i j` are constants. They are primrec in `(i, j, q)` by `dom_finite`,
and `Primrec.fin_curry` (twice) assembles the matrix. So `Primrec (quiverOfW : Word k → Mat (NT rels))`, and
`tangQuiver_computable := (Primrec.to_comp …).comp₂ nbWord_computable` (`Computable.comp₂`).

#### 2.9.4 `REPred (MutEquiv B₀ ·)` for any fixed `B₀ : Mat N`

`mutEquivTest B₀ B n : Bool := match (decode n : Option (List (Fin N) × (Fin N → Fin N))) with
| some (ks, σ) => decide (Function.Bijective σ) && decide (mutateSeq ks B₀ = fun a b => B (σ a) (σ b)) | none => false`.
`MutEquiv B₀ B ↔ ∃ n, mutEquivTest B₀ B n = true`. (⟹) take `n := encode (ks, ⇑π)`. (⟸) take `π := Equiv.ofBijective σ` (in a proof).
Primrec of the test: `Primrec.decode`, `Primrec.option_casesOn`; `decide ∘ Bijective` by `Primrec.dom_finite` (the domain
`Fin N → Fin N` is finite and Primcodable); `mutate` by `fin_curry`, `Primrec.ite` (with `Primrec.eq` on `Fin N`), `fin_app` and the
integer operations; `mutateSeq` by `list_foldl`; equality by `Primrec.eq` (`DecidableEq (Mat N)` exists).
`rePred_mutEquiv : REPred (fun B : Mat N => MutEquiv B₀ B)` := `Partrec.dom_re` of `fun B => Nat.rfind fun n => Part.some (mutEquivTest B₀ B n)`
(`Partrec.rfind`; `Nat.rfind_dom`, where the side condition is trivial because `Part.some` is always defined).

#### 2.9.5 The final statements (Main.lean)

`tangN := NT nbRels`, `tangB0 := quiverOf nbRels (XT nbRels)`, `tangQuiver c n := quiverOf nbRels (YT nbRels (nbWord c n))`.
- `tangB0_skew`: `M7_skew` transported along reindexing.
- `tangQuiver_spec`: `nbWord_spec`, then `isTrivial_iff_mutEquiv`.
- `mutEquiv_undecidable`: if the predicate were computable, then `ComputablePred.computable_of_manyOneReducible` with
  `⟨fun c => tangQuiver c 0, _, tangQuiver_spec · 0⟩` would make `(·.eval 0).Dom` computable, contradicting
  `ComputablePred.halting_problem 0`. (Use `Computable₂.comp` with `Computable.id` and `Computable.const 0`.)
- `mutEquiv_reComplete`: the first half is `rePred_mutEquiv tangB0`. For the second, given `REPred A` on ℕ, unfold `REPred`/`Partrec` to a
  `Nat.Partrec` function and use `Nat.Partrec.Code.exists_code` to get `c` with `(c.eval n).Dom ↔ A n`. Then
  `f n := tangQuiver c n` (computable) reduces A. Track N's proof of `novikovBoone` contains the same unfolding and can be copied.
- `exists_undecidable_source := ⟨tangN, tangB0, tangB0_skew, mutEquiv_undecidable⟩`.

## 3. Milestones

All files go in `lean/QuiverMutation/Tang/`, in `namespace Tang` with `open QuiverMutation Matrix`. Every file starts with a module
docstring stating its Tang section. No `sorry`, no `axiom`, no `native_decide`. Final theorems are unconditional apart from their
displayed hypotheses, which are all discharged by Q11. Line counts include proofs and docstrings.
The milestone prompt for each agent should be "implement milestone Qn of BLUEPRINT-Q.md". Its section §2.x is the proof to follow.

### Q0: `Tang/GMat.lean`, `Tang/RowOrbit.lean` (generalised mutation; shared definitions). Depends on `Basic`, `ReflClass`. ~1.1k (0.9–1.3k)

`Tang/RowOrbit.lean` contains **definitions only, plus easy lemmas**. It is the interface for Q2–Q9 and should be written first.
It can be merged as soon as it compiles, so that Q7–Q9 can start.
```lean
variable {K R : Type*} [Fintype K] [DecidableEq K]
def sgn (b : Bool) : ℤ := if b then -1 else 1
def rowRefl (D : Matrix K K ℤ) (s : K) (x : K → ℤ) : K → ℤ := fun t => x t - D s t * x s
def rowAct (D : Matrix K K ℤ) (ks : List K) (x : K → ℤ) : K → ℤ := ks.foldl (fun x s => rowRefl D s x) x
def RowOrbit (D : Matrix K K ℤ) (X Y : R → K → ℤ) : Prop := ∃ ks : List K, ∀ a, rowAct D ks (X a) = Y a
def Dof (E : Matrix K K ℤ) : Matrix K K ℤ := fun s t => if s = t then 2 else -|E s t|
structure EHyp (E : Matrix K K ℤ) : Prop where
  skew : ∀ s t, E t s = -E s t
  even : ∀ s t, Even (E s t)
  budget : ∀ s, 2 < ∑ t, |E s t|
  conn : ∀ s t, E s t ≠ 0 ∨ ∃ u, E s u ≠ 0 ∧ E u t ≠ 0
  card : 3 ≤ Fintype.card K
abbrev V4 := Fin 2 × Fin 2
def bil (x y : V4 → ℤ) : ℤ := x (0,0) * y (1,1) - x (0,1) * y (1,0) - x (1,0) * y (0,1) + x (1,1) * y (0,0)
def jvec (x : V4 → ℤ) : V4 → ℤ := fun q => ![![x (1,1), -x (1,0)], ![-x (0,1), x (0,0)]] q.1 q.2
def refl (v : V4 → ℤ) : Matrix V4 V4 ℤ := fun a b => (if a = b then 1 else 0) - v a * jvec v b
structure FrameHyp (m : ℕ) (v : Fin m → V4 → ℤ) : Prop where
  two : 2 ≤ m
  norm : ∀ i, bil (v i) (v i) = 2
  mod4 : ∀ i j, bil (v i) (v j) % 4 = 2
  span : ∀ z, (∀ i, bil z (v i) = 0) → z = 0
def fRow {m : ℕ} (v : Fin m → V4 → ℤ) (z : V4 → ℤ) : Fin m × Bool → ℤ := fun t => sgn t.2 * bil z (v t.1)
theorem rowRefl_rowRefl {D : Matrix K K ℤ} {s : K} (h : D s s = 2) (x : K → ℤ) : rowRefl D s (rowRefl D s x) = x
theorem rowAct_append (D) (ks ls : List K) (x) : rowAct D (ks ++ ls) x = rowAct D ls (rowAct D ks x)
theorem rowAct_reverse_rowAct {D} (h : ∀ s, D s s = 2) (ks) (x) : rowAct D ks.reverse (rowAct D ks x) = x
theorem rowAct_add (D ks x y) : rowAct D ks (x + y) = rowAct D ks x + rowAct D ks y
theorem rowAct_smul (D ks) (c : ℤ) (x) : rowAct D ks (c • x) = c • rowAct D ks x
theorem bil_comm (x y) : bil x y = bil y x
theorem refl_mulVec (v z) : refl v *ᵥ z = z - bil v z • v
```
`Tang/GMat.lean`: §2 intro (corr facts c1–c7) and §2.1 (T1)–(T8). Exported:
```lean
variable {ι : Type*} [DecidableEq ι]
def corr (x y : ℤ) : ℤ := pos x * pos y - pos (-x) * pos (-y)
def gmutate (k : ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := fun i j =>
  if i = k ∨ j = k then -B i j else B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)
def gmutateSeq (ks : List ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := ks.foldl (fun B k => gmutate k B) B
def grelabel (π : Equiv.Perm ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := B.submatrix π π
def GIsSkew (B : Matrix ι ι ℤ) : Prop := ∀ i j, B j i = -B i j
def GMutEquiv (B B' : Matrix ι ι ℤ) : Prop := ∃ (ks : List ι) (π : Equiv.Perm ι), gmutateSeq ks B = grelabel π B'
theorem mutate_eq_gmutate {n : ℕ} (k : Fin n) (B : Mat n) : mutate k B = gmutate k B   -- rfl (probe: compiles)
theorem gmutate_apply_of_ne {k i j : ι} (hi : i ≠ k) (hj : j ≠ k) (B) : gmutate k B i j = B i j + corr (B i k) (B k j)
theorem gmutate_gmutate (k : ι) (B) : gmutate k (gmutate k B) = B
theorem GIsSkew.gmutate {B} (hB : GIsSkew B) (k : ι) : GIsSkew (gmutate k B)
theorem gmutateSeq_append (ks ls : List ι) (B) : gmutateSeq (ks ++ ls) B = gmutateSeq ls (gmutateSeq ks B)
theorem gmutateSeq_reverse (ks : List ι) (B) : gmutateSeq ks.reverse (gmutateSeq ks B) = B
theorem grelabel_gmutateSeq (π : Equiv.Perm ι) (ks) (B) : grelabel π (gmutateSeq (ks.map π) B) = gmutateSeq ks (grelabel π B)
theorem mutEquiv_reindex_iff [Fintype ι] {N : ℕ} (e : ι ≃ Fin N) (B B' : Matrix ι ι ℤ) :
    MutEquiv (reindex e e B) (reindex e e B') ↔ GMutEquiv B B'
variable [Fintype ι]
def budget (B : Matrix ι ι ℤ) (v : ι → ℤ) (k : ι) : ℤ := ∑ j, pos (B k j) * v j
def transport (B : Matrix ι ι ℤ) (v : ι → ℤ) (k : ι) : ι → ℤ := Function.update v k (budget B v k - v k)
theorem budget_eq_neg {B v k} (hk : (B *ᵥ v) k = 0) : budget B v k = ∑ j, pos (-B k j) * v j            -- T1
theorem mulVec_gmutate_transport {B v k} (hB : GIsSkew B) (hk : (B *ᵥ v) k = 0) :
    gmutate k B *ᵥ transport B v k = B *ᵥ v                                                              -- T2,T3
theorem budget_gmutate_transport {B v k} (hB : GIsSkew B) (hk : (B *ᵥ v) k = 0) :
    budget (gmutate k B) (transport B v k) k = budget B v k                                              -- T4
theorem transport_transport {B v k} (hB) (hk) : transport (gmutate k B) (transport B v k) k = v
theorem gmutate_comm {B} {k j : ι} (hkj : k ≠ j) (h1 : B k j = 0) (h2 : B j k = 0) :
    gmutate j (gmutate k B) = gmutate k (gmutate j B)                                                    -- T5
theorem gmutate_row_of_zero {B} {k j : ι} (hkj : k ≠ j) (h : B j k = 0) (y : ι) : gmutate k B j y = B j y
theorem gmutate_col_of_zero {B} {k j : ι} (hkj : k ≠ j) (h : B k j = 0) (y : ι) : gmutate k B y j = B y j
theorem transport_comm {B v} {k j} (hkj) (h1 : B k j = 0) (h2 : B j k = 0) :
    transport (gmutate k B) (transport B v k) j = transport (gmutate j B) (transport B v j) k
theorem budget_gmutate_transport_of_zero {B v} {k j} (hkj) (h1 : B j k = 0) :
    budget (gmutate k B) (transport B v k) j = budget B v j
theorem gmutate_pair_apply {B} {k j x y : ι} (hkj : k ≠ j) (h1 : B k j = 0) (h2 : B j k = 0)
    (hx : x ≠ k ∧ x ≠ j) (hy : y ≠ k ∧ y ≠ j) :
    gmutate j (gmutate k B) x y = B x y + corr (B x k) (B k y) + corr (B x j) (B j y)                     -- T6
theorem gmutate_submatrix {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (B : Matrix ι ι ℤ) (k : κ)
    (hsupp : ∀ z, z ∉ Set.range e → B z (e k) = 0 ∧ B (e k) z = 0) :
    (gmutate (e k) B).submatrix e e = gmutate k (B.submatrix e e)                                         -- T7
theorem gmutate_apply_of_not_mem {B} {k : ι} (S : Set ι) (hk : k ∈ S)
    (hsupp : ∀ z ∉ S, B z k = 0 ∧ B k z = 0) {x y} (hxy : x ∉ S ∨ y ∉ S) : gmutate k B x y = B x y
def sh (f g : ι) : Matrix ι ι ℤ := fun x y => if x = f ∧ y = g then 1 else if x = g ∧ y = f then -1 else 0
theorem gmutate_add_sh {f g k : ι} (hfg : f ≠ g) (hkf : k ≠ f) (hkg : k ≠ g) (B) (b : ℤ) :
    gmutate k (B + b • sh f g) = gmutate k B + b • sh f g                                                -- T8
```
Sketch: T2 copies `NZ.mutate_eq_transpose_mul_mul` with `Fin n` replaced by ι and `pos_identity` by (c7). The other results are entrywise
`by_cases` on `i = k`, `j = k` with `simp [gmutate]`, followed by the corr facts. `mutEquiv_reindex_iff` uses `reindex_gmutate` and
`Equiv.permCongr`.

### Q1: `Tang/Normalize.lean` (Lemma 4.1). Depends on Q0. ~0.95k (0.8–1.1k)

```lean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
structure St (ι : Type*) where (B : Matrix ι ι ℤ) (v : ι → ℤ)
def St.mut (k : ι) (s : St ι) : St ι := ⟨gmutate k s.B, transport s.B s.v k⟩
def St.run (ks : List ι) (s : St ι) : St ι := ks.foldl (fun s k => s.mut k) s
structure Good (act : ι → Prop) (s : St ι) : Prop where
  skew : GIsSkew s.B
  even : ∀ i j, act i → act j → Even (s.B i j)
  frz : ∀ i, ¬ act i → s.v i = 0
  ker : ∀ i, act i → (s.B *ᵥ s.v) i = 0
def Inc (s : St ι) (k : ι) : Prop := 2 * s.v k ≤ budget s.B s.v k
def SInc (s : St ι) (k : ι) : Prop := 2 * s.v k < budget s.B s.v k
def NonDecPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True | k :: ks, s => act k ∧ Inc s k ∧ NonDecPath act ks (s.mut k)
def StrictPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True | k :: ks, s => act k ∧ SInc s k ∧ StrictPath act ks (s.mut k)
theorem Good.mut {act s k} (hs : Good act s) (hk : act k) : Good act (s.mut k)
theorem Good.run {act s ks} (hs : Good act s) (hks : ∀ k ∈ ks, act k) : Good act (s.run ks)
theorem run_mulVec {act s ks} (hs : Good act s) (hks : ∀ k ∈ ks, act k) :
    (s.run ks).B *ᵥ (s.run ks).v = s.B *ᵥ s.v                                       -- charge conservation along words
theorem crit_pair {act s} {k j : ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i) (hk : act k) (hj : act j)
    (hkj : k ≠ j) (hdec : budget s.B s.v k < 2 * s.v k) (hni : budget s.B s.v j ≤ 2 * s.v j) : s.B k j = 0
theorem normalize {act s} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i) (hb : ∀ k, act k → Inc s k)
    (ks : List ι) (hks : ∀ k ∈ ks, act k) : ∃ ks', NonDecPath act ks' s ∧ s.run ks' = s.run ks
theorem normalize_strict {act s} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i) (hpos : ∀ i, act i → 0 < s.v i)
    (hb : ∀ k, act k → SInc s k) (ks : List ι) (hks : ∀ k ∈ ks, act k) :
    ∃ ks', StrictPath act ks' s ∧ s.run ks' = s.run ks
theorem NonDecPath.v_le {act s ks₁ ks₂} (hs : Good act s) (h : NonDecPath act (ks₁ ++ ks₂) s) (i : ι) :
    s.v i ≤ (s.run ks₁).v i ∧ (s.run ks₁).v i ≤ (s.run (ks₁ ++ ks₂)).v i
theorem StrictPath.append_left {act s ks₁ ks₂} (h : StrictPath act (ks₁ ++ ks₂) s) : StrictPath act ks₁ s
theorem pull_last {act s ks j} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i) (hb : ∀ k, act k → Inc s k)
    (hp : StrictPath act ks s) (hj : act j) (hdec : budget (s.run ks).B (s.run ks).v j < 2 * (s.run ks).v j) :
    ∃ ks'', StrictPath act (ks'' ++ [j]) s ∧ s.run (ks'' ++ [j]) = s.run ks ∧ ks''.length + 1 = ks.length
```
Sketch: §2.2. The bubble lemma is a private lemma. `normalize` is proved by strong induction on length (`Nat.strong_induction_on`), splitting at the longest nondecreasing
prefix. `pull_last` and the bubble lemma use `List.reverseRecOn`.

### Q2: `Tang/MainComp.lean`, `Tang/PairMove.lean` (§5 data, Shape, pair move, converse of Prop 5.1). Depends on Q0. ~1.1k (0.9–1.3k)

```lean
variable (K R : Type) [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
abbrev Kp := K × Bool
abbrev Fr := K ⊕ R
abbrev Gad := (Fr K R × Fr K R) × Fin 4
abbrev Act := Kp K ⊕ Gad K R
abbrev I6 := Act K R ⊕ Fr K R
-- kp, gd, mk, dr as in §2.3 (abbrevs)
def B0 (E : Matrix K K ℤ) : Matrix (Kp K) (Kp K) ℤ := fun a b => sgn a.2 * sgn b.2 * E a.1 b.1
def mkRow (s : K) (a : Kp K) : ℤ := if a.1 = s then 4 * sgn a.2 else 0
def gadP : Matrix (Fin 4) (Fin 4) ℤ := !![0,2,0,-2; -2,0,2,0; 0,-2,0,2; 2,0,-2,0]
def gadQf : Fin 4 → ℤ := ![2,-2,2,-2]
def gadQg : Fin 4 → ℤ := ![0,2,-2,0]
def actBlock (E) : Matrix (Act K R) (Act K R) ℤ    -- B0 on Kp, gadP on equal gadget labels, 0 otherwise
def frRow (d : R → K → ℤ) : Fr K R → Act K R → ℤ   -- mkRow / 4 * d c a.1 / gadget q-rows (attached iff f ≠ g)
def M6 (E : Matrix K K ℤ) (d : R → K → ℤ) : Matrix (I6 K R) (I6 K R) ℤ
  -- (inl x, inl y) ↦ actBlock E x y; (inr h, inl y) ↦ frRow d h y; (inl x, inr h) ↦ -frRow d h x; (inr _, inr _) ↦ 0
theorem M6_skew (hE : ∀ s t, E t s = -E s t) (d) : GIsSkew (M6 E d)
theorem M6_even (hE : ∀ s t, Even (E s t)) (d) (x y) : Even (M6 E d x y)
def Shape (E) (B : Matrix (I6 K R) (I6 K R) ℤ) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ) : Prop :=
  (∀ a b, B (kp a) (kp b) = B0 E (σ a) (σ b)) ∧ (∀ s a, B (mk s) (kp a) = mkRow s (σ a)) ∧
  (∀ c a, B (dr c) (kp a) = 4 * d c (σ a).1) ∧ (∀ a g, B (kp a) (gd g) = 0 ∧ B (gd g) (kp a) = 0)
def Reach5 (E) (X Y : R → K → ℤ) : Prop :=
  ∃ (ks : List (Kp K)) (σ : Equiv.Perm (Kp K)), Shape E (gmutateSeq (ks.map kp) (M6 E X)) σ Y
theorem shape_M6 (E) (d) : Shape E (M6 E d) 1 d
theorem shape_pairMove (hE : ∀ s t, E t s = -E s t) {B σ d} (h : Shape E B σ d) (s : K) :
    Shape E (gmutate (kp (σ.symm (s,true))) (gmutate (kp (σ.symm (s,false))) B))
      (σ.trans (Equiv.swap (s,false) (s,true))) (fun c => rowRefl (Dof E) s (d c))
theorem reach5_of_rowOrbit (hE : ∀ s t, E t s = -E s t) {X Y} (h : RowOrbit (Dof E) X Y) : Reach5 E X Y
```
Sketch: §2.3 (pair-move proof (S1)–(S4) with (T6), (c1), (c2)). `M6` is best defined by `match` on the sum constructors, with a
`@[simp]` lemma for each block. The agent should first prove the 16 block `@[simp]` lemmas. Pitfall: `σ.trans τ` applies σ first.

### Q3: `Tang/Core.lean` (Prop 5.1 forward). Depends on Q1, Q2. ~0.85k (0.7–1.0k)

```lean
def IsKp (x : I6 K R) : Prop := ∃ a, x = kp a
def v0 : I6 K R → ℤ | .inl (.inl _) => 1 | _ => 0
theorem good_M6 (hE : EHyp E) (d) : Good IsKp ⟨M6 E d, v0⟩
theorem sInc_M6 (hE : EHyp E) (d) (a : Kp K) : SInc ⟨M6 E d, v0⟩ (kp a)
theorem decomp (hE : EHyp E) (X : R → K → ℤ) : ∀ (n : ℕ) (ks : List (I6 K R)) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ),
    ks.length = n → StrictPath IsKp ks ⟨M6 E X, v0⟩ →
    Shape E (St.run ks ⟨M6 E X, v0⟩).B σ d → RowOrbit (Dof E) X d
theorem rowOrbit_of_reach5 (hE : EHyp E) {X Y} (h : Reach5 E X Y) : RowOrbit (Dof E) X Y
theorem reach5_iff_rowOrbit (hE : EHyp E) (X Y : R → K → ℤ) : Reach5 E X Y ↔ RowOrbit (Dof E) X Y
```
Sketch: §2.3, Steps 1–3. Useful private lemmas: `mates_eq` (charges at a Shape state, Step 2) and `budget_mates_eq`.

### Q4: `Tang/Gadget.lean` (§6). Depends on Q0, Q2. ~1.35k (1.1–1.6k)

```lean
def MutEquivFix (B B' : Matrix (I6 K R) (I6 K R) ℤ) : Prop :=
  ∃ (ks : List (Act K R)) (π : Equiv.Perm (Act K R)), gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'
def gad6 (b : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,2,0,-2,-2,0; -2,0,2,0,2,-2; 0,-2,0,2,-2,2; 2,0,-2,0,2,0; 2,-2,2,-2,0,b; 0,2,-2,0,-b,0]
theorem gad6_word0 : gmutateSeq [0,2,1,3] (gad6 0) = gad6 8                -- by decide (compiles, Probe2.lean)
theorem gad6_word (b : ℤ) : gmutateSeq [0,2,1,3] (gad6 b) = gad6 (b + 8)  -- gmutate_add_sh four times
def gadWord (f g : Fr K R) : List (Gad K R) := [((f,g),0), ((f,g),2), ((f,g),1), ((f,g),3)]
theorem gmutateSeq_gadWord {B} (hB : GIsSkew B) {f g} (hfg : f ≠ g) (hpr : GadPristine B (f,g)) :
    gmutateSeq ((gadWord f g).map gd) B = B + (8 : ℤ) • sh (Sum.inr f) (Sum.inr g)
theorem ff_mod16 (E X) (ks : List (Kp K)) (f g : Fr K R) : 16 ∣ gmutateSeq (ks.map kp) (M6 E X) (.inr f) (.inr g)
theorem ff_correct {B} (hB : GIsSkew B) (hpr : ∀ p, GadPristine B p) (h8 : ∀ f g, 8 ∣ B (.inr f) (.inr g)) :
    ∃ W : List (Gad K R), gmutateSeq (W.map gd) B = fun x y => match x, y with | .inr _, .inr _ => 0 | x, y => B x y
theorem mutEquivFix_of_reach5 (hE : EHyp E) {X Y} (h : Reach5 E X Y) : MutEquivFix (M6 E X) (M6 E Y)
theorem reach5_of_mutEquivFix (hE : EHyp E) {X Y} (h : MutEquivFix (M6 E X) (M6 E Y)) : Reach5 E X Y
theorem mutEquivFix_iff_reach5 (hE : EHyp E) (X Y : R → K → ℤ) : MutEquivFix (M6 E X) (M6 E Y) ↔ Reach5 E X Y
```
`GadPristine B p` means: every entry of B with an index in gadget p equals the corresponding entry of `M6 E 0` (data-independent).
Sketch: §2.4. Private lemmas: `BD`, `BD.gmutate`, `P_gmutate_kp`, `P_gmutate_gd`, `KpConn`, `KpConn.gmutate`, `kp_block_of_conn`.
Pitfall: the `match` in `ff_correct` can be replaced by an explicit `if` on `Sum.isRight`. Choose whatever is easiest to rewrite with.

### Q5: `Tang/Unfreeze.lean` (Prop 7.1, generic). Depends on Q0, Q1. ~1.25k (1.0–1.5k)

```lean
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
abbrev Tri (β : Type) := β × Bool × Fin 3
def cyc3 (i j : Fin 3) : ℤ := if j = i + 1 then 1 else if i = j + 1 then -1 else 0
def attach (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (G : β → ℤ) : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ   -- §2.5.1
theorem attach_skew {B} (hB : GIsSkew B) (G) : GIsSkew (attach B G)
theorem restricted_charge {ι} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℤ} {v : ι → ℤ} {k x : ι} (T : Finset ι)
    (hB : GIsSkew B) (hk : k ∈ T) (hx : x ≠ k) (hker : ∑ j ∈ T, B k j * v j = 0)
    (hout : ∀ j ∉ T, B k j = 0 ∨ v j = 0) :
    ∑ j ∈ T, gmutate k B x j * transport B v k j = ∑ j ∈ T, B x j * v j                         -- T11
theorem unfreeze_forward {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {G : β → ℤ} (hB : GIsSkew B) (hB' : GIsSkew B')
    (hev : ∀ x y, Even (B x y)) (hG : ∀ f, 2 ≤ G f) (hGe : ∀ f, Even (G f))
    {ks : List ((α ⊕ β) ⊕ Tri β)} {π : Equiv.Perm ((α ⊕ β) ⊕ Tri β)}
    (h : gmutateSeq ks (attach B G) = grelabel π (attach B' G))
    (hold : ∀ x, ∃ y, π (.inl x) = .inl y) (hfr : ∀ f, π (.inl (.inr f)) = .inl (.inr f)) :
    ∃ (ks' : List α) (π' : Equiv.Perm α), gmutateSeq (ks'.map (Sum.inl)) B = grelabel (π'.sumCongr 1) B'
theorem unfreeze_backward {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (G : β → ℤ) {ks : List α} {π' : Equiv.Perm α}
    (h : gmutateSeq (ks.map Sum.inl) B = grelabel (π'.sumCongr 1) B') : GMutEquiv (attach B G) (attach B' G)
```
Sketch: §2.5.2, steps 1–6. The invariants (I1)–(I3) form one private structure `TriInv`, preserved by non-frozen letters.

### Q6: `Tang/QuiverReduction.lean` (scaling, gcds, the intermediate theorem). Depends on Q3, Q4, Q5. ~1.1k (0.9–1.3k)

```lean
def scale {ι} (c : ι → ℤ) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := fun i j => c i * c j * B i j
theorem gmutate_scale {ι} [DecidableEq ι] {c : ι → ℤ} (hpos : ∀ i, 0 < c i) {k} (hk : c k = 1) (B) :
    gmutate k (scale c B) = scale c (gmutate k B)                                          -- T9
def rowGcd {ι} [Fintype ι] (B : Matrix ι ι ℤ) (x : ι) : ℤ := Finset.univ.gcd (B x)
theorem rowGcd_gmutate {ι} [Fintype ι] [DecidableEq ι] (k : ι) (B) (x) : rowGcd (gmutate k B) x = rowGcd B x   -- T10
theorem rowGcd_grelabel {ι} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) (B) (x) : rowGcd (grelabel π B) x = rowGcd B (π x)
def Kstar (E : Matrix K K ℤ) : ℕ := max 2 (Finset.univ.sup fun q : K × K => (E q.1 q.2).natAbs)
structure PHyp (E : Matrix K K ℤ) (p : Fr K R → ℕ) : Prop where
  inj : Function.Injective p
  big : ∀ f, Kstar E < p f
  notSq : ∀ f g, p f ≠ p g ^ 2
def lam (p : Fr K R → ℕ) : I6 K R → ℤ := fun x => match x with | .inl _ => 1 | .inr f => 2 * p f
def M6s (E) (p) (d) : Matrix (I6 K R) (I6 K R) ℤ := scale (lam p) (M6 E d)
abbrev I7 := I6 K R ⊕ Tri (Fr K R)
def M7 (E) (p) (d) : Matrix (I7 K R) (I7 K R) ℤ := attach (M6s E p d) (fun f => 4 * (p f : ℤ) ^ 2)
theorem M7_skew (hE : EHyp E) (p d) : GIsSkew (M7 E p d)
theorem mutEquivFix_scale_iff (p) (X Y) : MutEquivFix (M6s E p X) (M6s E p Y) ↔ MutEquivFix (M6 E X) (M6 E Y)
theorem rowGcd_M7_old_active, rowGcd_M7_frozen, rowGcd_M7_tri    -- (g1)-(g3) of §2.5.4
theorem gMutEquiv_M7_iff (hE : EHyp E) (hp : PHyp E p) (X Y) :
    GMutEquiv (M7 E p X) (M7 E p Y) ↔ MutEquivFix (M6 E X) (M6 E Y)
theorem rowOrbit_iff_gMutEquiv (hE : EHyp E) (hp : PHyp E p) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ GMutEquiv (M7 E p X) (M7 E p Y)
/-- **Intermediate theorem: the row-orbit problem reduces to quiver mutation equivalence.** -/
theorem rowOrbit_iff_mutEquiv (hE : EHyp E) (hp : PHyp E p) {N : ℕ} (e : I7 K R ≃ Fin N) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7 E p X)) (reindex e e (M7 E p Y))
```
Sketch: §2.5.3–2.5.5. Also prove `grelabel_scale` (`c ∘ π = c`) and `scale_injective` (all `c i ≠ 0`).

### Q7: `Tang/Frame.lean` (§3). Depends on Q0 (`RowOrbit.lean` only). ~1.55k (1.3–1.8k)

```lean
variable {m : ℕ} (v : Fin m → V4 → ℤ)
def Amat (i j : Fin m) : ℤ := bil (v i) (v j)
def Lodd : ℤ := 2 * ((Finset.univ.sup fun q : Fin m × Fin m => (Amat v q.1 q.2).natAbs : ℕ) : ℤ) + 3
def Dmat : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 = t.1 then (if s.2 = t.2 then 2 else 0)
  else (if s.2 = t.2 then -Lodd v + Amat v s.1 t.1 / 2 else -Lodd v - Amat v s.1 t.1 / 2)
def Emat : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 < t.1 then -Dmat v s t else if t.1 < s.1 then Dmat v s t else 0
theorem Dmat_eq_Dof (hv : FrameHyp m v) : Dmat v = Dof (Emat v)
theorem ehyp_Emat (hv : FrameHyp m v) : EHyp (Emat v)
-- syllables and the invariant (private where possible)
def sylAct (i : Fin m) (p : Bool × Bool) (x : Fin m × Bool → ℤ) : Fin m × Bool → ℤ
def syl : List (Fin m × Bool) → List (Fin m × Bool × Bool)        -- stack normal form, §2.7(c)
theorem rowAct_eq_syl (hv : FrameHyp m v) (ks) (x) : rowAct (Dmat v) ks x = (syl ks).foldl (fun x q => sylAct v q.1 q.2 x) x
theorem syl_reduced (ks) : (syl ks).Chain' (fun a b => a.1 ≠ b.1) ∧ ∀ q ∈ syl ks, q.2 ≠ (false, false)
theorem adjoint (hv : FrameHyp m v) (ks) (y y' : Fin m × Bool → ℤ) :
    dotProduct (rowAct (Dmat v) ks (vecMul y (Dmat v))) y' = dotProduct (rowAct (Dmat v) ks.reverse (vecMul y' (Dmat v))) y
theorem frame_iff (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1) :
    RowOrbit (Dmat v) (fun a : V4 => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1))
      ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L
```
Sketch: §2.7 (a)–(f). Remarks: `Amat v i j / 2` is `Int.ediv`, and `2 * (Amat / 2) = Amat` follows from (F3). The sum
`x₀ = vecMul (−𝟙) Dmat = const (2·Lodd·(m−1) − 2)` uses `Fintype.sum_prod_type`, `Fintype.sum_bool` and `Finset.sum_erase` over blocks.
The invariant `Inv` and the step lemma are best stated with the closed form `sylAct` (both mates fire simultaneously, using the
mate-zero entries).

### Q8: `Tang/PingPong.lean`, `Tang/Words.lean` (§2.8.1 and §2.8.5). Depends on Q0, `WordProblem.Defs`. ~0.9k (0.7–1.1k)

```lean
inductive Gen (k : ℕ) | x | t (i : Fin k) | s (i : Fin k) | pad (e : Fin 2)
  deriving DecidableEq, Fintype
def Gen.idx {k} : Gen k → ℕ | .x => 1 | .pad e => 2 + e | .t i => 4 + 2 * i | .s i => 5 + 2 * i
def gmat (j : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1 + 16 * j, -64 * j ^ 2; 4, 1 - 16 * j]
def adj2 (a : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a 1 1, -a 0 1; -a 1 0, a 0 0]
def genSL {k} (q : Gen k) : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨gmat q.idx, by simp [gmat, Matrix.det_fin_two]; ring⟩
def phi (k : ℕ) : FreeGroup (Gen k) →* Matrix.SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift genSL
theorem phi_injective (k) : Function.Injective (phi k)
theorem phi_mem_gamma4 (k) (w : FreeGroup (Gen k)) : phi k w ∈ CongruenceSubgroup.Gamma 4
abbrev GWord (k : ℕ) := List (Gen k × Bool)
def substW {k} (u : WordProblem.Word k) : GWord k
def invW {k} (w : GWord k) : GWord k := (w.map fun q => (q.1, !q.2)).reverse
def commW {k} (u : WordProblem.Word k) : GWord k := [(.x, true)] ++ substW u ++ [(.x, false)] ++ invW (substW u)
def allGens (k : ℕ) : List (Gen k) := [.x, .pad 0, .pad 1] ++ (List.finRange k).flatMap fun i => [.t i, .s i]
def TW {k} (rels : List (WordProblem.Word k)) : List (GWord k)
def gList {k} (rels) : List (GWord k) := [] :: TW rels
def mT {k} (rels : List (WordProblem.Word k)) : ℕ := (gList rels).length
def wmat {k} (w : GWord k) : Matrix (Fin 2) (Fin 2) ℤ := (w.map fun q => if q.2 then gmat q.1.idx else adj2 (gmat q.1.idx)).prod
def vT {k} (rels) (i : Fin (mT rels)) : V4 → ℤ := fun q => wmat ((gList rels).get i) q.1 q.2
theorem wmat_eq_phi {k} (w : GWord k) : wmat w = ((phi k (FreeGroup.mk w) : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
theorem frameHyp_vT {k} (rels : List (WordProblem.Word k)) : FrameHyp (mT rels) (vT rels)
```
Sketch: §2.8.1 (custom `MulAction` on `{v : Fin 2 → ℤ // v ≠ 0}`, the sets X, Y, and `FreeGroup.injective_lift_of_ping_pong`) and §2.8.5.
For (F4), first prove that `(gList rels).get ⟨i, _⟩` for `i < 4` is `[]`, `[(x,true)]`, `[(pad 0,true)]`, `[(pad 1,true)]` (by `rfl`/`simp`),
then use `omega` on the four linear equations. Pitfall: `List.prod` is `foldr` in current core; `wmat (a ++ b) = wmat a * wmat b` by `List.prod_append`.

### Q9: `Tang/Membership.lean` (§2.8.2–2.8.4, eq. (membership)). Depends on Q8. ~1.3k (1.1–1.6k)

```lean
variable {k : ℕ} (rels : List (WordProblem.Word k))
def theta : FreeGroup (Gen k) →* FreeGroup (Gen k) := FreeGroup.lift fun q => (FreeGroup.of q)⁻¹
def subst : FreeGroup (Fin k) →* FreeGroup (Gen k) := FreeGroup.lift fun i => FreeGroup.of (.t i) * FreeGroup.of (.s i)
def Tset : Set (FreeGroup (Gen k)) := {g | ∃ w ∈ TW rels, FreeGroup.mk w = g}
def Nsub : Subgroup (FreeGroup (Gen k)) := Subgroup.normalClosure {h | ∃ g ∈ Tset rels, h = theta g * g}
def Msub : Subgroup (FreeGroup (Gen k) × FreeGroup (Gen k)) := Subgroup.closure {p | ∃ g ∈ Tset rels, p = (g, g⁻¹)}
def wOf (u : WordProblem.Word k) : FreeGroup (Gen k) := ⁅FreeGroup.of .x, subst (FreeGroup.mk u)⁆
theorem isTrivial_iff_mem_N (u) : WordProblem.IsTrivial rels u ↔ wOf u ∈ Nsub rels
theorem mem_N_iff_mem_M (w : FreeGroup (Gen k)) : w ∈ Nsub rels ↔ (w, 1) ∈ Msub rels
def Lam (a b : Matrix (Fin 2) (Fin 2) ℤ) : Matrix V4 V4 ℤ := fun p q => a p.1 q.1 * adj2 b q.2 p.2
def LT (u : WordProblem.Word k) : Matrix V4 V4 ℤ := Lam (wmat (commW u)) 1
theorem mem_M_iff_refl (w : FreeGroup (Gen k)) :
    (w, 1) ∈ Msub rels ↔ Lam (phi k w) 1 ∈ Submonoid.closure (Set.range fun i => refl (vT rels i))
theorem isTrivial_iff_refl (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔ ∃ l : List (Fin (mT rels)), (l.map fun i => refl (vT rels i)).prod = LT rels u
theorem LT_mul_inv (u) : LT rels u * Lam (adj2 (wmat (commW u))) 1 = 1
theorem LT_inv_mul (u) : Lam (adj2 (wmat (commW u))) 1 * LT rels u = 1
```
Sketch: §2.8.2–2.8.4. The group G is `FreeGroup (Fin k) ⧸ Subgroup.normalClosure (relSet rels)`. If Track N's `Defs.lean` exports
`relSet` and `isTrivial_iff_mk`, reuse them; otherwise unfold `IsTrivial` directly. The permutations `T_a` and `χ` are local
`noncomputable def`s or `let`s inside proofs. They are not data, so they are allowed (noncomputability is fine in proofs).

### Q10: `Tang/IntPrimrec.lean`, `Tang/REMutEquiv.lean` (computability infrastructure). Depends on `Basic`, `ReflClass`. ~0.75k (0.6–0.9k)

```lean
theorem primrec_int_toSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ)
theorem primrec_int_ofSum : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ)
theorem primrec_int_neg : Primrec (fun z : ℤ => -z)
theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ)
theorem primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ)
theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ)
theorem primrec_int_pos : Primrec QuiverMutation.pos
instance (N : ℕ) : Primcodable (Mat N) := Primcodable.finArrow
theorem primrec_mutate (N : ℕ) : Primrec₂ (fun (k : Fin N) (B : Mat N) => mutate k B)
theorem primrec_mutateSeq (N : ℕ) : Primrec₂ (fun (ks : List (Fin N)) (B : Mat N) => mutateSeq ks B)
def mutEquivTest {N : ℕ} (B₀ B : Mat N) (n : ℕ) : Bool
theorem mutEquiv_iff_test {N} (B₀ B : Mat N) : MutEquiv B₀ B ↔ ∃ n, mutEquivTest B₀ B n = true
theorem rePred_mutEquiv {N : ℕ} (B₀ : Mat N) : REPred (fun B : Mat N => MutEquiv B₀ B)
```
Sketch: §2.9.2, §2.9.4. This milestone is independent of everything else in Track Q and can run at any time.

### Q11: `Tang/Instance.lean` (the reduction for an arbitrary presentation). Depends on Q6, Q7, Q9. ~0.7k (0.5–0.9k)

```lean
variable {k : ℕ} (rels : List (WordProblem.Word k))
abbrev KT := Fin (mT rels) × Bool
def ET : Matrix (KT rels) (KT rels) ℤ := Emat (vT rels)
def XT : V4 → KT rels → ℤ := fun a => fRow (vT rels) (Pi.single a 1)
def YT (u : WordProblem.Word k) : V4 → KT rels → ℤ := fun a => fRow (vT rels) (LT rels u *ᵥ Pi.single a 1)
def idxFr : Fr (KT rels) V4 → ℕ
def pT : Fr (KT rels) V4 → ℕ := fun f => (Kstar (ET rels) + (2 * mT rels + 4) + 1) + idxFr rels f
def NT : ℕ    -- literal arithmetic, matching eT's type
def eT : I7 (KT rels) V4 ≃ Fin (NT rels)          -- from finSumFinEquiv / finProdFinEquiv / finTwoEquiv.symm
def quiverOf (d : V4 → KT rels → ℤ) : Mat (NT rels) := Matrix.reindex (eT rels) (eT rels) (M7 (ET rels) (pT rels) d)
theorem phyp_pT : PHyp (ET rels) (pT rels)
theorem quiverOf_skew (d) : IsSkew (quiverOf rels d)
theorem isTrivial_iff_mutEquiv (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔ MutEquiv (quiverOf rels (XT rels)) (quiverOf rels (YT rels u))
```
Add `#eval (quiverOf ([] : List (WordProblem.Word 1)) (XT _)) 0 0` as a smoke test that the data compute (comment it out after checking if it is slow).

### Q12: `Tang/Computability.lean`, `Tang/Main.lean` (exports). Depends on Q10, Q11, Track N's top file. ~0.65k (0.5–0.8k)

`Computability.lean`: `primrec_wmat_commW : Primrec (fun u : WordProblem.Word k => wmat (commW u))` (as `Fin 2 → Fin 2 → ℤ`),
`quiverOf_affine` (§2.9.3), and `primrec_quiverOf_YT : Primrec (fun u => quiverOf rels (YT rels u))`.
`Main.lean`: exactly the INTERFACE.md exports, with
`def tangN : ℕ := NT WordProblem.nbRels`, `def tangB0 : Mat tangN := quiverOf WordProblem.nbRels (XT _)`,
`def tangQuiver (c : Nat.Partrec.Code) (n : ℕ) : Mat tangN := quiverOf WordProblem.nbRels (YT _ (WordProblem.nbWord c n))`,
and the proofs from §2.9.5. End the file with `#print axioms` for all six theorems (expect only `propext`, `Classical.choice`, `Quot.sound`).

## 4. Totals, dependencies, critical path, schedule

| Milestone | Content | Depends on | Lines (est.) |
|---|---|---|---|
| Q0 | GMat + RowOrbit (shared defs) | Basic, ReflClass | 1.1k (0.9–1.3) |
| Q1 | Lemma 4.1 | Q0 | 0.95k (0.8–1.1) |
| Q2 | §5 data, Shape, pair move, converse | Q0 | 1.1k (0.9–1.3) |
| Q3 | Prop 5.1 forward | Q1, Q2 | 0.85k (0.7–1.0) |
| Q4 | §6 gadgets and components | Q0, Q2 | 1.35k (1.1–1.6) |
| Q5 | Prop 7.1 (generic) | Q0, Q1 | 1.25k (1.0–1.5) |
| Q6 | scaling, gcds, **intermediate theorem** | Q3, Q4, Q5 | 1.1k (0.9–1.3) |
| Q7 | §3 frame | Q0 (RowOrbit.lean) | 1.55k (1.3–1.8) |
| Q8 | ping-pong, words, FrameHyp | Q0, WordProblem.Defs | 0.9k (0.7–1.1) |
| Q9 | §2 membership | Q8 | 1.3k (1.1–1.6) |
| Q10 | ℤ primrec, REPred MutEquiv | Basic, ReflClass | 0.75k (0.6–0.9) |
| Q11 | instance for a presentation | Q6, Q7, Q9 | 0.7k (0.5–0.9) |
| Q12 | computability of tangQuiver, Main | Q10, Q11, Track N | 0.65k (0.5–0.8) |
| | **Total** | | **≈ 13.6k (11.0–16.2k)** |

The earlier ASSESSMENT (T1–T7, 14–23k) included the Higman part and H. The savings here come from dropping `PushoutI`, the free-product normal
forms, the group W and its quotient action, and the radical computations.

**Critical path** (with unlimited parallelism): Q0 → Q2 → Q4 → Q6 → Q11 → Q12, about 6.0k lines. Q1 → Q3 and Q1 → Q5 run beside Q2 → Q4.
The group chain Q7, Q8 → Q9 (≈ 3.75k) is off the critical path.

**Independent pairs** (two Lean agents can work at the same time without touching each other's files):
- (Q1, Q2), once Q0 is merged;
- (Q4, Q3), (Q4, Q5), (Q3, Q5);
- any of Q7, Q8, Q9, Q10 alongside any of Q1–Q6. These are the two halves of the reduction: quiver side and group side;
- (Q7, Q8): both need only `RowOrbit.lean` (and Q8 also needs `WordProblem/Defs.lean`).

**Recommended order with one Track-Q agent at a time** (Track N uses the other slot): Q0, Q1, Q2, Q3, Q4, Q5, Q6. After Q6
the axiom-free intermediate theorem `rowOrbit_iff_mutEquiv` is available. Then Q7, Q8, Q9, Q10, Q11, and Q12 once Track N has merged
`Main.lean`. If a second slot opens, run Q7 → Q8 → Q9 → Q10 in parallel with Q1–Q6.

## 5. Errors and gaps found in Tang §§2–8 (all filled in §2 above; none affects the theorem)

1. **Prop 5.1, "with possible changes of signs".** The exact invariant is `Shape B σ d` (§2.3). If σ is updated by the swap at each
   pair move, the markers keep their form `mkRow s ∘ σ` with no sign change. The reverse induction also needs **equal mate coordinates at
   every intermediate endpoint**, not only at the final one. Tang states it only at the end; it follows the same way from charge
   conservation (Step 2). Tang also leaves implicit that j's strict decrease survives the commutations; this is `pull_last` (§2.2).
2. **Lemma 4.1.** Correct as stated. The formal content is the critical pair lemma, the bubble lemma (with measure "length, then position"),
   and the "no flat directions" invariant. In §7 only the *non-strict* version applies, because old active budgets are 0 = 2v. Tang uses
   it that way implicitly ("monotonicity").
3. **Prop 7.1, charge argument.** Tang cites (4.2) for the attachment row of `f`, but `f` is not frozen in the enlarged matrix. The
   correct statement is the restricted charge lemma (T11). Its hypotheses hold because `v f = 0` along the normalised path, which
   Tang derives just before. This is a real (small) gap in the written proof; it is filled in §2.5.2.
4. **§7 primes.** Primality and oddness are never used. Distinct `p_f > K_*` with `p_f ≠ p_g²` suffice, which allows a computable choice
   without prime search. The claim "gcd exactly 4p_f" needs every frozen index to lie in some gadget pair, which holds since there are
   ≥ 2 frozen indices.
5. **§6.** The claim for arbitrary b_fg holds, by the shift lemma (T8) plus one finite computation (`decide`). "The main component is the
   unique component with more than four vertices" needs connectivity of the main component after mutation (the ConnMut argument restricted
   to Kp) and block diagonality.
6. **§2.** (a) The relators `q²`, the extra C₂ factors and θ-invariance of the normal closure are unnecessary. (b) `G ↪ G₀` and
   eq. (commutator) can be proved without normal forms (§2.8.3). (c) `|𝒜| ≥ 2` is needed only for the spanning in §3; the padding generators
   provide it uniformly, including for k = 0.
7. **§3.** Tang's radical/quotient argument is correct, but it needs the symmetric block to be nonsingular (eigenvalue `2 − 2L(m−1) ≠ 0`),
   which Tang notes. Our route (§2.7) does not need it.
8. **§8 count.** With ordered gadget pairs and two triangles per frozen index, our order is
   `N = 4m + 4(2m+4)² + (2m+4) + 6(2m+4)` instead of Tang's `8m² + 46m + 52`. Only the existence of a fixed order matters.

## 6. Verified Lean/Mathlib API (2026-11-29, `lean/scratch-Q/Probe.lean`, `Probe2.lean`)

`FreeGroup.injective_lift_of_ping_pong` (hypotheses: `X Y : ι → Set α`, nonempty, pairwise disjoint, `X i ∩ Y j = ∅`,
`a i • (Y i)ᶜ ⊆ X i`, `a⁻¹ i • (X i)ᶜ ⊆ Y i`; ι and G in the same universe), `Monoid.CoprodI.lift_injective_of_ping_pong` (not needed),
`FreeGroup.lift`, `FreeGroup.mk`, `FreeGroup.lift_mk`, `FreeGroup.lift_apply_of`, `FreeGroup.ext_hom`, `FreeGroup.map`,
`FreeGroup.closure_range_of`, `FreeGroup.range_lift_le`, `FreeGroup.range_lift_eq_closure`, `FreeGroup.induction_on`, `FreeGroup.of_injective`,
`Subgroup.normalClosure`, `Subgroup.normalClosure_le_normal`, `Subgroup.subset_normalClosure`, `Subgroup.normalClosure_normal`,
`Subgroup.Normal.comap`, `Subgroup.mem_center_iff`, `Subgroup.closure_induction`, `Subgroup.closure_induction_left`,
`Subgroup.map_le_iff_le_comap`, `Subgroup.mem_zpowers_iff`, `MonoidHom.eqLocus`, `MonoidHom.prod`, `MonoidHom.prodMap`,
`MulEquiv.prodComm`, `QuotientGroup.eq_one_iff`, `QuotientGroup.ker_mk'`, `QuotientGroup.mk'_surjective`, `QuotientGroup.rightRel`,
`QuotientGroup.rightRel_apply`, `Quotient.mk_out`, `Quotient.out_eq`, `Submonoid.exists_list_of_mem_closure`, `MulAction.toPerm`,
`MulAction.toPermHom`, `Equiv.Perm.mul_apply`, `commutatorElement_def`, `Matrix.SpecialLinearGroup`, `Matrix.SpecialLinearGroup.coe_inv` (= adjugate),
`Matrix.SpecialLinearGroup.det_coe`, `Matrix.SpecialLinearGroup.ext`, `CongruenceSubgroup.Gamma`, `CongruenceSubgroup.Gamma_mem`,
`Matrix.adjugate_fin_two`, `Matrix.adjugate_mul_distrib`, `Matrix.reindex`, `Matrix.reindex_apply`, `Matrix.submatrix`, `Matrix.mulVec`, `Matrix.vecMul`,
`Finset.gcd_dvd`, `Finset.dvd_gcd`, `Finset.gcd_eq_zero_iff`, `Finset.normalize_gcd`, `Int.dvd_antisymm`, `Int.le_of_dvd`, `Int.natAbs_dvd_natAbs`,
`Fintype.sum_prod_type`, `Fintype.sum_sum_type`, `Fintype.sum_bool`, `Equiv.sum_comp`, `Finite.injective_iff_bijective`, `Equiv.ofBijective`,
`Fintype.card_le_of_injective`, `Equiv.Perm.sumCongr`, `Equiv.Perm.sumCongr_apply`, `Equiv.sumCongr`, `Equiv.Perm.subtypePerm`, `Equiv.permCongr`,
`finSumFinEquiv`, `finProdFinEquiv`, `finTwoEquiv` (computable; `#eval` works), `Function.update`,
`Primrec.dom_finite`, `Primrec.fin_curry`, `Primrec.fin_curry₁`, `Primrec.list_foldl`, `Primrec.list_map`, `Primrec.sumCasesOn`, `Primrec.of_equiv`,
`Primrec.decode`, `Primrec.option_casesOn`, `Primrec.eq`, `Primrec.to_comp`, `Primrec.nat_add`, `nat_sub`, `nat_mul`, `Primrec.ite`, `Primrec.cond`,
`Primcodable.finArrow` (instance for `Mat N` compiles), `Partrec.rfind`, `Nat.rfind_dom`, `Partrec.dom_re`, `REPred.of_eq`,
`Nat.Partrec.Code.exists_code`, `ComputablePred.halting_problem`, `ComputablePred.computable_of_manyOneReducible`, `Computable.comp₂`,
`Computable₂.comp`, `ManyOneReducible`.
Facts checked by compiling: `mutate k B = gmutate k B` is `rfl`; `inductive Gen … deriving DecidableEq, Fintype` works;
`DecidableEq (Mat N)` is found; `decide` proves the 6×6 gadget word at b = 0.
**Not available:** `MulAction SL(2,ℤ) (Fin 2 → ℤ)` (define the action on nonzero vectors), and any `Primrec` lemma for ℤ arithmetic
(Q10 supplies them). `FreeGroup.lift_of` does not exist (use `FreeGroup.lift_apply_of`).

## 7. Pitfalls

- Do not import `QuiverMutation.NZ` (it imports `Axioms.Literature`, which is axiom-free today but heavy). Re-prove the F-identity in Q0.
- `Equiv.trans`: `(σ.trans τ) a = τ (σ a)`. `grelabel π B a b = B (π a) (π b)`. `Equiv.Perm` multiplication is composition (`(f * g) x = f (g x)`).
- `rowAct` applies the list left to right (`foldl`), and so does `mutateSeq`. `(l.map refl).prod` is a product `r_{l₁} ⋯ r_{lₙ}`; the
  matching row word is `l.reverse.flatMap pairOf` (§2.7(a)).
- `λ` is a keyword; use other names for scale vectors.
- Keep `M6`, `attach` and the block constructors as `match` definitions with `@[simp]` block lemmas; avoid `Matrix.fromBlocks` (wrong
  index shapes) and unfolding giant `if` chains.
- `Int.ediv`: `A / 2` with `2 ∣ A` needs `Int.mul_ediv_cancel'`. Prefer to state `D` facts as `2 * D … = −2·Lodd ± A` to avoid division.
- `decide` on `gad6_word0` already compiles. Do not replace it with `native_decide`.
- Data must stay computable: no `Fintype.equivFin`, no `Classical.choose`, no `Nat.find`; `adj2` instead of `Matrix.adjugate` in data.
- Agents must not read conversation logs or transcripts (project rule), and must not edit files outside their milestone.
