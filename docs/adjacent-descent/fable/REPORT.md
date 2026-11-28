# Report: structural stopping rules for adjacent descent (Fable, 2026-11-28)

All files referred to below live in `docs/adjacent-descent/fable/` (`adjrun.py` simulator, `rules2.py` new rules,
`check1–4.py` experiments, `journal.md` running log). Nothing outside this folder was modified.

## 1. Summary

The goal (a cheap, sound, structural rule set that is complete for every `n` and every `V`) is **not reached**, but the
frontier moved in three places, all with complete proofs below, and none of them uses `V = 0`:

1. **Theorem C⁺ (any `n`, any `V`, any `Z`, any pencil parameter `s`).** A first-found run whose χ-Gram matrices take
   only finitely many values is finite. The old proof (V0-PROOF Thm C) needed `V = 0` and `Z = ∅`; the only property
   actually used is that `Aut(Zⁿ, χ)` maps the beacon pencil `{±ψ_σ}` to itself, which holds for every `V` because `ρ` is
   simple. Consequence, using COMPLETENESS Thm 20.1 steps 1–3 (re-checked, they never use `V`): **the regime `Z = ∅` is
   closed by Pair + ICC for every `n` and every `V`.** Previously it was closed only for `V = 0` or under the Salem
   hypothesis (R1).
2. **Two new sound rules, EIG and COX3** (§2). EIG fires when the heights restricted to a state subset `S` are an
   eigen-covector of the subset's own Coxeter transformation `c_S` for a positive eigenvalue `≠ 1`; soundness is a
   two-line Serre-duality computation on projectives and injectives. COX3 fires on a triple with indefinite
   nondegenerate `A`-Gram whose Coxeter trace is `≤ −3`. Together with TS and R3 they **close the regime "`|Z| = 3` with
   bounded `Z`-Gram" for every `V`, every `s`, indeed every covector `ψ`.** This is precisely the regime of the two
   evaders of COMPLETENESS §22/§24 (PROVER-PROMPT §8.5): both evaders have `ψ` equal to an eigen-covector of the
   block's Coxeter element (checked exactly: `ψ₁ = −λ₊^{(M)}`, `ψ₂ ∝ λ₋^{(M)}`), and EIG fires on them at step 0.
   The §5 "candidate rule" of the prompt is thereby replaced by a proved one.
3. The `|Z| = 2` regime is closed by Pair for every `V` (the pair rule fires with `D = 0` **exactly**, not only in the
   limit), by T-Thm 5.1(e) plus the `GL₂`-invariance of `D`.

What remains open is exactly: **`|Z| ≥ 3` with an indefinite `Z`-lattice having `p ≥ 2` positive eigenvalues and an
unbounded `Z`-Gram** (for `V = 0` this is the prompt's item 6.1 minus the `|Z| = 3` bounded case; for `V ≠ 0` it is the
"blind block" with unbounded `Z`-Gram), and, for `|Z| ≥ 4`, the bounded-`Z`-Gram case when the restricted heights are a
*mixture* of several eigen-covectors of `c_M`. §4 states these precisely. No size thresholds are used anywhere.

## 2. New rules

Notation: a state is `(γ₁,…,γₙ)`; for a subset `S = (z₁,…,z_k)` in position order, `U_S = (χ(z_a,z_b))` is upper
unitriangular, `A_S = U_S + U_Sᵀ`, and `c_S := −U_S⁻¹U_Sᵀ` (the product `s_{z₁}⋯s_{z_k}` restricted to
`M = span S`, i.e. the Coxeter transformation of the lattice `(M, χ|_M)`; it is intrinsic: a change of basis
`P ∈ GL_k(Z)` conjugates it). `ψ_S := (ψ(z₁),…,ψ(z_k))` is the height row on `S`.

### 2.1 Rule EIG (eigen-covector heights)

**Definition.** Fire if there is a subset `S` of the current state (`|S| ≥ 2`), a real eigenvalue `ν > 0, ν ≠ 1` of
`c_S`, and a nonzero row `ℓ` with `ℓ·c_S = νℓ` such that `ψ_S ∈ R·ℓ`.

(Equivalently `ψ_S (c_S − ν) = 0`. In exact arithmetic over `K(s²)` this is rational linear algebra; numerically,
`rules2.rule_eig` tests `‖ψ_S(c_S − ν)‖ ≤ 10^{−dps/3}‖ψ_S‖`.)

**Soundness.** Suppose some run at this order ends obtuse. By the obtuse-shadow principle (TERMINATION-PROOF
Lemma 6.1(c); Crawley-Boevey 1993 and Ringel 1994 for transitivity of the braid action, Igusa–Schiffler for the
wide subcategory), `S` is a complete exceptional sequence in a wide subcategory `W_S ≅ mod kQ_S`, `Q_S` acyclic on
`k` vertices, whose simples `σ₁,…,σ_k` form a `Z`-basis of `M`, and `ψ > 0` on every nonzero `N`-combination of the
`σ_i` (because the `σ_i` are modules of the final `mod kQ`, hence `N`-combinations of the final simples, on which
`ψ > 0`). Three facts, all pure linear algebra once the identification is made:

* (a) `c_S = Φ`, the Coxeter transformation of `Q_S`. Indeed for *any* basis with upper unitriangular Gram `G` the
  product of its reflections is `−G⁻¹Gᵀ` (the same computation that gives `c = s_{e₁}⋯s_{eₙ}` in §1 of the prompt);
  the product of reflections is invariant under braid moves `s_xs_y = s_{s_x(y)}s_x` and under transposing orthogonal
  pairs, and the braid group acts transitively on complete exceptional sequences of `mod kQ_S`, one of which is the
  simples in an admissible order. For that sequence `−G⁻¹Gᵀ = Φ`.
* (b) Serre duality for the Euler form: `χ(x,y) = −χ(y,Φx)` for all `x,y ∈ M` (since `U_σΦ = −U_σᵀ`). Equivalently
  `χ(x,y) = −χ(Φ⁻¹y,x)`.
* (c) Projectives and injectives: `χ(P_i,x) = x_i` and `χ(x,I_i) = x_i` for all `x` (coordinates in the simple
  basis), because `Hom(P_i,X) = X_i`, `Ext¹(P_i,−) = 0`, `Hom(X,I_i) = X_i`, `Ext¹(−,I_i) = 0`. `P_i, I_i` are
  exceptional modules, so their classes are positive roots and `ψ(P_i) > 0`, `ψ(I_i) > 0`.

Now let `ℓ·Φ = νℓ`. Write `ℓ = A(y,·)`; since `ΦᵀA_SΦ = A_S` this means `Φy = ν⁻¹y`, `y ≠ 0`. Then
`χ(y,P_i) = −χ(P_i,Φy) = −ν⁻¹y_i` and `χ(I_i,y) = −χ(Φ⁻¹y,I_i) = −ν y_i`, so

`A(y,P_i) = y_i(1 − ν⁻¹),   A(y,I_i) = y_i(1 − ν).`

If `ψ_S = cℓ` with `c ≠ 0`, then `ψ(P_i)ψ(I_i) = c²y_i²(1−ν)(1−ν⁻¹) = −c²y_i²(1−ν)²/ν < 0` for any `i` with
`y_i ≠ 0`, contradicting `ψ(P_i), ψ(I_i) > 0`. ∎

Remarks. (i) The sign `ν > 0` is essential: for `ν < 0` the two values have the same sign. (ii) No positivity theorem
for Coxeter eigenvectors is needed, only `y ≠ 0`. (iii) For `S` the whole state, `c_S = c` and `ψ = sλ₊ + λ₋/s` is
never an eigen-covector, so EIG is vacuous there; its content is on proper subsets. (iv) The rule is exactly the
mechanism of the §8.5 evaders: an infinite run of a YES-lattice at an eigen-covector height function (see §5).

**Cost.** For `|S| = 3` (the case needed for completeness below): `O(n³)` triples, each a `3×3` eigenproblem:
`O(n³)` per step. Checking all subsets costs `O(2ⁿ n³)`; this is unnecessary for the proved regime.

### 2.2 Rule COX3 (Coxeter trace of a triple)

**Definition.** Fire if some state triple `S` has `A_S` indefinite and nondegenerate (`det A_S ≠ 0`, not definite)
and `t_S := tr(c_S) + 1 ≤ −2`.

**Soundness.** In the obtuse-shadow world `S` is an exceptional sequence in `mod kQ_S` with `Q_S` acyclic on three
vertices. Order the vertices topologically; the Euler matrix is `U = [[1,−a,−b],[0,1,−c],[0,0,1]]` with
`a,b,c ∈ N` the arrow multiplicities. A direct computation (verified symbolically for `0 ≤ a,b,c ≤ 4` in the check
script) gives `tr(U⁻¹Uᵀ) = 3 − a² − b² − c² − abc`, hence

`t_S = tr Φ + 1 = a² + b² + c² + abc − 2 ≥ −2,`

with equality iff `a = b = c = 0`, i.e. `Q_S = A₁³`, whose Tits form `2I` is definite. Since `t_S` and the
signature of `A_S` are invariants of `(M, χ|_M)`, a triple with `A_S` indefinite and `t_S ≤ −2` cannot occur. ∎

(The Coxeter polynomial of `c_S` is `(x+1)(x² − t_Sx + 1)` because `det c_S = −1` and it is reciprocal.) Cost
`O(n³)` per step.

### 2.3 TS for larger subsets (remark on an existing rule)

TS as stated applies to triples. The same proof gives: **for any `k ≥ 3`, a `k`-subset whose `A`-Gram has at most one
positive eigenvalue is a sound NO witness.** Proof: in the shadow world `A_S ≅ 2I − N` with `N ≥ 0` symmetric,
zero diagonal; let `λ₁ ≥ … ≥ λ_k` be its eigenvalues, `Σλ_i = 0`, `|λ_i| ≤ λ₁` (Perron–Frobenius). If only `λ_k ≤ 0`
then `λ_k = −λ₁ − Σ_{1<i<k}λ_i < −λ₁` unless all middle eigenvalues vanish; in both cases at least two eigenvalues of
`N` are `≤ 0`, so `A_S` has at least two eigenvalues `≥ 2`. ∎ (Checked on 2000 random acyclic Tits forms of rank
3–6: no violations.) This is the version used in the row "`Z`-lattice with at most one positive eigenvalue".
Side remark: for a cyclic rank-3 quiver with weights `(a,b,c)`, `det A_S = 2(4 − C(a,b,c))` with `C` the Markov
constant, so TS on a cyclic triple coincides with the Beineke–Brüstle–Hille mutation-cyclicity criterion.

### 2.4 What the new rules close

| regime | closed by | hypotheses |
|---|---|---|
| `Z = ∅` | Pair + ICC (existing) via **Theorem C⁺** | none (`V` arbitrary, any `n`, any `s`) |
| `|Z| = 3`, bounded `Z`-Gram | R3 / TS / **COX3** / **EIG** | none (any `V`, any `s`, in fact any covector `ψ`) |
| the §8.5 evaders (both) | **EIG** at step 0 | — |

## 3. Completeness arguments

Conventions. Frames `C` are matrices whose rows are the state vectors; `G = CUCᵀ`; heights are `C·λ` where `λ` is the
beacon row (`ψ_σ := σλ₊ + λ₋/σ`, `σ > 0`; the actual beacon is `ψ_s`). `Aut(χ) := {X ∈ GL_n(Z) : XUXᵀ = U}` acts on
rows by `x ↦ xX`; `(ψ∘X)(x) := ψ(xX)` has row `λXᵀ`. Standing assumptions (those of the program): `ρ` simple, real,
strictly dominant; `λ₊ ∦ λ₋`; `A⁻¹(ψ,ψ) ≠ 0` (the sign rule). Everything below holds for any `V`.

### 3.1 Lemma P (the pencil is `Aut(χ)`-stable)

**Lemma P.** For `X ∈ Aut(χ)` there is `κ = κ(X) ∈ K^×` with `λ₊Xᵀ = κλ₊`, `λ₋Xᵀ = κ⁻¹λ₋`. Hence
`ψ_σ∘X = ψ_{σκ}` if `κ > 0` and `ψ_σ∘X = −ψ_{σ|κ|}` if `κ < 0`, for every `σ > 0`. Moreover `ψ_σ∘X = ψ_σ` for one
`σ` forces `κ = 1` and then `ψ_σ∘X = ψ_σ` for all `σ`.

*Proof.* From `XUXᵀ = U` and its transpose, `Xᵀ = U⁻¹X⁻¹U = U⁻ᵀX⁻¹Uᵀ`, so `Xᵀc = cXᵀ` with `c = −U⁻¹Uᵀ`. Thus
`λ₊Xᵀ` is a left `ρ`-eigenvector; `ρ` is simple, so `λ₊Xᵀ = κλ₊`, and `κ ∈ K` because `X` is rational. Likewise
`λ₋Xᵀ = κ'λ₋`. `X` preserves `A`, hence `Xᵀ` preserves the dual form `A⁻¹(λ,λ') = λA⁻¹λ'ᵀ` on rows. Writing
`λ± = x'±ᵀA`, `x'±` are `c`-eigenvectors with eigenvalues `ρ^{∓1} ≠ ±1`, so `A(x'±,x'±) = 0`, i.e.
`A⁻¹(λ±,λ±) = 0`, while `A⁻¹(λ₊,λ₋) = A(x'₊,x'₋) ≠ 0` (it equals `A⁻¹(ψ,ψ)/2`, nonzero by the sign rule).
Invariance gives `κκ' = 1`. The last claim follows from the linear independence of `λ₊, λ₋`. ∎

### 3.2 Theorem C⁺ (finitely many Grams ⇒ finite run), any `V`, any `Z`

**Theorem C⁺.** Let `ψ = ψ_s` be any pencil member (so both components are nonzero). A first-found run whose χ-Grams
`G(t)` take only finitely many values is finite. In particular every infinite first-found run has an unbounded Gram.

*Proof.* Suppose the run is infinite. Some Gram `G*` occurs at infinitely many times `t_k`.

1. *Parametrization.* Fix the frame `C* := C(t₀)`. For each `k`, `X_k := C*⁻¹C(t_k) ∈ Aut(χ)` and
   `C(t_k) = C*X_k`. By Lemma P, `ψ_s∘X_k = ε_kψ_{σ_k}` with `ε_k ∈ {±1}`, `σ_k = s|κ(X_k)|`. The heights at time
   `t_k` are `ψ_s(C*_iX_k) = ε_kψ_{σ_k}(C*_i) ∈ (0, H]` where `H` is the initial total height. Pass to a subsequence
   with constant `ε_k = ε`.
2. *Compactness.* If `σ_k → ∞` along a subsequence, then `ψ_{σ_k}(C*_i)/σ_k = λ₊(C*_i) + λ₋(C*_i)/σ_k² → λ₊(C*_i)`
   must vanish for all `i`, so `λ₊ = 0`: impossible. Similarly `σ_k → 0` forces `λ₋ = 0`. So the `σ_k` lie in a
   compact subset of `(0,∞)`; pass to a subsequence `σ_k → σ∞ ∈ (0,∞)`. If `σ_k = σ∞` for two indices, the
   corresponding states have the same height vector, contradicting strict decrease of the total height. So after
   discarding one term the `σ_k` are distinct, and a further subsequence approaches `σ∞` from one side, say from
   below.
3. *Equivariance.* First-found at frame `C` and covector `θ` decides by (i) the Gram (`α ≤ 0`, precedence, wiggles) and
   (ii) signs of `θ(w)` for finitely many integer vectors `w` built from `C` (`w = 2γ_m − αγ_p`, the sign of the new
   vector). Hence the run from `CX` at `θ` is the `X`-image of the run from `C` at `θ∘X`. So the actual run from
   time `t_k` is the `X_k`-image of the run from `C*` at covector `εψ_{σ_k}`.
4. *Limit orbit.* Consider the runs from `C*` at `εψ_σ` for `σ ∈ (0,∞)`. Each sign test is `sign(σλ₊(w) + λ₋(w)/σ)`
   for an integer `w`; as a function of `σ` it is identically zero (when `λ₊(w) = λ₋(w) = 0`, e.g. `w ∈ V`) or has at
   most one zero. By induction on the number of steps, for every `N` there is `η_N > 0` such that all these runs with
   `σ ∈ (σ∞ − η_N, σ∞)` make the same `N` moves (or all halt at the same step). Since the actual run never halts and
   is the `X_k`-image of such a run for `k` large, they do not halt. Call the common frames `C^{(0)} = C*, C^{(1)}, …`
   the *limit orbit*. For `k ≥ k(N)` the actual state at time `t_k + j` equals `C^{(j)}X_k`, `j ≤ N`.
5. *Constant heights along the limit orbit at `σ∞`.* The total height `L(t)` of the actual run decreases to some
   `L∞`. For fixed `j`, `L(t_k + j) = Σ_i εψ_{σ_k}(C^{(j)}_i) → Σ_i εψ_{σ∞}(C^{(j)}_i)` as `k → ∞`, and also
   `→ L∞`. So the total `σ∞`-height of `C^{(j)}` is `L∞` for all `j`. A move changes only the mover's height, from
   `h_m` to `|h_m − αh_p|`, and by continuity at `σ∞` this is `≤ h_m`; constancy of the total forces equality. Hence
   each particle's `σ∞`-height is constant along the limit orbit (it may be `0`; `Z ≠ ∅` is allowed).
6. *Pigeonhole.* The frames `C^{(j)}` have finitely many Grams (each equals a Gram of an actual state) and finitely
   many `σ∞`-height vectors (a permutation of `n` fixed numbers). Choose `j < j'` with the same Gram and the same
   height vector. Then `Y := (C^{(j)})⁻¹C^{(j')} ∈ Aut(χ)` and `εψ_{σ∞}(C^{(j)}_iY) = εψ_{σ∞}(C^{(j)}_i)` for all
   `i`, i.e. `ψ_{σ∞}∘Y = ψ_{σ∞}`. By Lemma P, `κ(Y) = 1` and `ψ_σ∘Y = ψ_σ` for **every** `σ`.
7. *Contradiction.* Take `k ≥ k(j')`. The actual states at times `t_k + j` and `t_k + j'` are `C^{(j)}X_k` and
   `C^{(j)}YX_k`. Their heights: `ψ_s(xYX_k) = (ψ_s∘X_k)(xY) = εψ_{σ_k}(xY) = ε(ψ_{σ_k}∘Y)(x) = εψ_{σ_k}(x) = ψ_s(xX_k)`.
   So the two states have identical height vectors, although `j' − j ≥ 1` strictly decreasing moves separate them. ∎

*Where the old hypotheses were used and why they are not needed.* V0-PROOF Thm C used `V = 0` to write `X = q(c)` and
to assert that each threshold function has nonzero derivative; neither is needed: Lemma P only needs `ρ` simple, and
step 4 only needs that each test has at most one zero or is constant. `Z = ∅` was used to make all heights converge to
positive limits; step 5 only needs convergence of the total height, which is automatic.

### 3.3 Corollary (regime `Z = ∅` closed for all `n`, all `V`)

**Corollary Z.** In an infinite first-found run with `Z = ∅` (all limit heights positive) at the actual beacon, Pair or
ICC fires.

*Proof.* COMPLETENESS Thm 20.1, steps 1–3, show that with Pair and ICC silent the Gram is bounded. I re-checked that
chain; it uses only: Theorem 2.2 (late moves have `α ∈ {1,2}` and decreases `→ 0`; uses Lemma 2.1, which is the
one-pair computation `D > 0 ⇒ h_m/h_p > μ₊(α)`), Lemma 8.1 (positive pairings `< K := H/L + L/H` with `L = L_min/2`,
since `A_ij ≥ K` gives `D_ij ≤ ψ_iψ_j(K − A_ij) ≤ 0`), Lemma 18.1 (`α = 2` moves: `A(r, m') ≥ min(A(r,m), −2 − K)` when
ICC is silent, because `A(a,δ⁺) = A(b,δ⁺) = 0` and ICC silence gives `A(r + a, δ⁺) ≤ 0` when `A(r,a) ≤ −2`), and
the level induction (`α = 1`: `A(r,s') = A(r,p) − A(r,s) > A(r,p) − K`, with `(r,p)` at the doubled level). None of
these mention `V`, `c`, or the field. Bounded integer Gram ⇒ finitely many Grams ⇒ Theorem C⁺ gives a finite run. ∎

### 3.4 `|Z| = 2` closed by Pair, any `V`

T-Thm 5.1(e) (proof re-read; it uses only that pair moves preserve `|A|` and the `α`-case analysis): after some `T` the
two `Z`-particles move only through each other with constant `α ≥ 3`, and `ψ(x − μy) = 0` exactly for the current
pair `(x,y)`, `μ² − αμ + 1 = 0`; the hypothesis is invariant under the pair moves. Then
`D(x,y) = ψ(y)²(μ² + 1 − αμ) = 0`, so Pair fires (as `D ≤ 0`) at every late state. (At the algebraic `s` with `V = 0`
the regime is impossible, T-Thm 2.1; with `V ≠ 0` it is caught.)

### 3.5 `|Z| = 3` with bounded `Z`-Gram: closed for any `V`, any `ψ`

**Theorem E3.** Take an infinite run (any move rule, any covector `ψ` with positive heights) with `|Z| = 3`, `Z`-lattice
`M` (T-Thm 5.1(c)), and suppose the `Z`-Gram `G_Z(t)` (the `3×3` χ-Gram of the `Z`-vectors in position order) takes
finitely many values. Then at every late state one of R3, TS, COX3, EIG fires on the triple `S = Z`.

*Proof.*
1. *Degenerate `A_M`.* If `A_M` is positive semidefinite and singular, TP Thm 3.1 (re-read: it only uses that the
   `Z`-vectors are roots in `M/rad`, a definite lattice, so finitely many Grams and `ψ((1−c_M)M) = 0`) gives
   `(1−c_M)M ⊂ V` (at the algebraic `s`), and R3 fires. If `A_M` is singular and indefinite, it has signature
   `(1,1,1)` or rank one: at most one positive eigenvalue, TS fires. `A_M` positive definite is impossible
   (T-Thm 5.1(c): `ker ψ|_M` contains an isotropic vector). So assume `A_M` nondegenerate: signature `(2,1)` (if
   `(1,2)`, TS fires).
2. *Recurrence.* Let `G*` recur at times `t_k`. Then `z(t_k) = z(t₀)X_k` with `X_k ∈ Aut(M, χ_M)` (same argument as
   Theorem C⁺ step 1, inside `M`). `Z`-heights `→ 0`, so the covectors `ψ∘X_k → 0` on `M`.
3. *Structure of `c_M`.* `det c_M = −1` and the characteristic polynomial is reciprocal, so it is
   `(x+1)(x² − tx + 1)`, `t ∈ Z`. Every `X ∈ Aut(M,χ_M)` commutes with `c_M` (Lemma P's computation).
   * `t = 2`: eigenvalue `1` ⇒ `ker(c_M − 1) = rad A_M ≠ 0`, excluded by nondegeneracy.
   * `|t| < 2`: eigenvalues `−1, e^{±iθ}` distinct, so `c_M` is regular semisimple and `X_k = q_k(c_M)`; χ-invariance
     gives `q_k(−1) = ±1` and `|q_k(e^{iθ})|² = q_k(e^{iθ})q_k(e^{−iθ}) = 1`, so the `X_k` are uniformly bounded and
     `ψ∘X_k → 0` is impossible.
   * `t = −2`: then by COX3's proof `(M,χ_M)` is not the lattice of any acyclic exceptional sequence (COX3 fires:
     `A_M` is indefinite nondegenerate and `t ≤ −2`).
   * `t < −2`: COX3 fires.
   * `t > 2`: eigenvalues `−1, μ, μ⁻¹` real, `μ > 1`, distinct; `X_k = q_k(c_M)` with `q_k(μ)q_k(μ⁻¹) = 1`,
     `q_k(−1) = ±1`. Decompose `ψ|_M = αℓ_μ + βℓ_{1/μ} + γℓ_{−1}` into left eigen-covectors. Then
     `ψ∘X_k = αq_k(μ)ℓ_μ + βq_k(μ)⁻¹ℓ_{1/μ} ± γℓ_{−1} → 0` forces `γ = 0` and `αβ = 0`. So `ψ|_M ∈ Rℓ_μ ∪ Rℓ_{1/μ}`
     with `μ^{±1} > 0`, `≠ 1`: EIG fires on `S = Z` (with `ν = μ` or `μ⁻¹`). ∎

This is V0-PROOF Lemma A with steps 1–3 kept and the field-theoretic step 4 (which needed `V = 0` and
`s² ∉ KF`) replaced by the sound rule EIG. Note that `ψ|_M` being an eigen-covector is here a *conclusion* of the
dynamics, so the rule is complete for this regime without any arithmetic hypothesis on `s`.

### 3.6 Regime table after this report

| regime of an infinite run | status | by |
|---|---|---|
| `Z = ∅` | **closed, any `V`, any `n`** | Pair + ICC, Thm 20.1(1–3) + Theorem C⁺ |
| `|Z| = 1` | impossible | T-Thm 5.1(d) |
| `|Z| = 2` | **closed, any `V`** | Pair (`D = 0` exactly) |
| `|Z| ≥ 3`, `A_M` semidefinite | closed | R3 (TP Thm 3.1, re-checked) |
| `|Z| ≥ 3`, `A_M` with `≤ 1` positive eigenvalue | closed | TS (§2.3 version) |
| `|Z| = 3`, `(2,1)`, bounded `Z`-Gram | **closed, any `V`, any `ψ`** | R3 / TS / COX3 / EIG (Thm E3) |
| `|Z| = 3`, `(2,1)`, unbounded `Z`-Gram, transversal | closed for `V = 0` at `s²` | Theorem B (Schmidt), any rule; **open for `V ≠ 0`** |
| `|Z| = 3`, `(2,1)`, unbounded `Z`-Gram, tangent | closed for `V = 0`, `[K:Q] ≤ 5` (Galois count); **open otherwise** | V0-PROOF remark after Thm B |
| `|Z| ≥ 4`, `p ≥ 2`, bounded `Z`-Gram | partially closed: EIG when `ψ|_M` is a single eigen-covector; **open** for mixtures | §4 |
| `|Z| ≥ 4`, `p ≥ 2`, unbounded `Z`-Gram | `n = 4` closed (end-minor ⇒ TS, parent's numerics, proof not re-derived here); **open for `n ≥ 5`** | — |

Cited theorems, exact statements.
* *Schmidt subspace theorem* (used only inside Theorem B, which I did not re-prove): let `L₁,…,L_m` be linearly
  independent linear forms in `m` variables with real algebraic coefficients and `ε > 0`. Then the set of `x ∈ Zᵐ` with
  `∏|L_i(x)| < ‖x‖^{−ε}` is contained in finitely many proper rational subspaces of `Qᵐ`.
* *Crawley-Boevey (1993), Ringel (1994):* the braid group `B_k` acts transitively on complete exceptional sequences in
  `mod kQ`, `Q` acyclic with `k` vertices. *Igusa–Schiffler (2010):* every exceptional sequence in `mod kQ` generates a
  wide subcategory equivalent to `mod kQ'` for an acyclic `Q'` with as many vertices, in which it is complete.
* *Dyer (arXiv:1210.5206, Thm 6.3) and Dyer–Hohlweg–Ripoll (arXiv:1303.6710):* for a reflection subgroup `W' ≤ W`,
  the imaginary cone satisfies `Z(W') ⊆ Z(W)`, and `Z̄(W)` is the cone over the limit roots. *Kac:* `A ≤ 0` on
  `Z̄ × Z̄`. (Used by ICC; not re-proved.)
* *Serre duality / Auslander–Reiten formula* for a hereditary finite-dimensional algebra: `Ext¹(X,Y) ≅ DHom(Y,τX)`,
  giving `χ(x,y) = −χ(y,Φx)` on `K₀`, with `Φ` the Coxeter transformation. (Used by EIG; in fact only the matrix
  identity `UΦ = −Uᵀ` is needed.)
* Ringel's theorem on the Coxeter spectral radius of wild quivers is **not** needed: COX3 is proved by the explicit
  trace formula.

## 4. The exact remaining obstructions

By T-Thm 5.1 and the table, an infinite run that keeps all rules (Pair, TS, ICC, R3, COX3, EIG) silent must have
`|Z| ≥ 3`, a `Z`-lattice `M` with `A_M` indefinite and `p ≥ 2` positive eigenvalues, and then one of:

**(O1) Unbounded `Z`-Gram, `|Z| = 3`, signature `(2,1)`.**
* `V = 0`, transversal (`Q*_M(ψ) ≠ 0`): impossible by Theorem B (needs Extended Theorem V, i.e. Schmidt applied inside
  `M`; the step "`W` degenerate ⇒ `V ≠ 0`" is where `V = 0` enters).
* `V = 0`, tangent (`Q*_M(ψ) = 0`, so `ψ|_M = A(ξ,·)` with `ξ` isotropic): by the degree argument (`[K(s²):K] ≥ 3`
  unless `2[K:Q] = n+1`) this forces `λ₊|_M ∥ λ₋|_M ∥ A(ξ,·)`, which the Galois count excludes when `[K:Q] ≤ 5`.
  **Open for `[K:Q] ≥ 6`.** If `ξ` happened to be a `c_M`-eigenvector, EIG would fire; the open case is
  `ξ` isotropic, `K`-rational, not a `c_M`-eigenvector, with heights scaling like `1/‖z‖` (Dirichlet exponent, so no
  Diophantine contradiction is available).
* `V ≠ 0` (blind block, `M ∩ V ≠ 0` or not): **open in both sub-cases**; Theorem B's Schmidt step breaks because a
  rational plane `W ⊂ M` containing a `V`-direction carries infinitely many small-height roots legitimately.

**(O2) Unbounded `Z`-Gram, `|Z| ≥ 4`, `p ≥ 2`.** Open for `n ≥ 5` (every `V`). For `n = 4` the parent's end-minor
formula closes it (TS must fire); I verified neither that proof line by line nor its extension to `n ≥ 5`, where the
end minors control only two principal `(n−1)`-minors, not the signature of the `Z`-block.

**(O3) Bounded `Z`-Gram, `|Z| ≥ 4`, `p ≥ 2`.** The recurrence argument of Thm E3 steps 2–3 still gives
`X_k ∈ Aut(M,χ_M)`, `X_k` commuting with `c_M`, `ψ∘X_k → 0`. Decomposing over the generalized eigenspaces of `c_M`:
unit-circle components cannot be contracted when `c_M` is semisimple there (χ-invariance gives `|q(e^{iθ})| = 1`);
so `ψ|_M` lies in the span of eigen-covectors `ℓ_ν` for real `ν` with `|ν| ≠ 1`, with no reciprocal pair
`{ν, ν⁻¹}` both present. If a single `ν > 0` occurs, EIG fires. **Open:** (i) mixtures of two or more such `ν`
(e.g. `ν₁ > 1 > ν₂ > 0`, `ν₁ν₂ ≠ 1`: the Serre-duality signs on `τ^m I_i`, `τ^{−m}P_i` constrain but do not
contradict); (ii) a negative real `ν < −1` component (EIG is not sound for `ν < 0`); (iii) non-semisimple `c_M`
with a `−1`-eigenspace on which `A_M` is indefinite (`ker(c_M + 1) = ker(χ_M − χ_Mᵀ)` is where `χ_M` is symmetric;
hyperbolic automorphisms of that sublattice are invisible to `λ±` — this is the general form of the blind
mechanism). All three are exact coincidences of the state with the field structure; none has been realised in any
run.

A complete rule set for every input must therefore handle (O1)–(O3). Everything else in the regime list is closed
by the existing rules plus EIG and COX3, with the proofs in §3.

## 5. Numerical checks (all scripts in this folder; `python3 checkN.py`)

* `check1.py` (300 digits, 400 steps). Loop **D**: `χ_c = (t+1)(t⁴ − 27t³ + 88t² − 27t + 1)`, `dim V = 1`; TS fires at
  step 0, ICC at 1, Pair at 2; the full Gram grows to `2·10³⁷` by step 400 while the smallest height falls to
  `4·10⁻³⁸` — unbounded, as Theorem C⁺ requires. Loop **E**: `χ_c = (t+1)²(⋯)`, `dim V = 2`; TS at 0, ICC at 2,
  Pair at 4; Gram `7·10³⁹` at step 400. (Prompt §3 says "all six certified loops within 13 steps": consistent.)
* `check1.py`, evader blocks. For `U = [[1,2,2],[0,1,−2],[0,0,1]]`: `c = [[15,−10,6],[−6,3,−2],[−2,2,−1]]`,
  `(c+1)(1,1,−1)ᵀ = 0`, `ρ ≈ 17.944`, `λ₊ = (1, −0.618…, 0.382…)`, and the evader covector
  `ψ₁ = (−1, φ−1, −(2−φ)) = −λ₊` **exactly**. For `U = [[1,3,3],[0,1,−3],[0,0,1]]`: `(c+1)(1,1,−1)ᵀ = 0`,
  `λ₋ = (−1, −2.732…, −3.732…)` and `ψ₂ = (2−√3)·λ₋` exactly. So both evaders sit at the projective endpoints of their
  block's pencil (an eigen-covector), not on the pencil; this is why Theorem C⁺ (which needs both pencil
  components) is not contradicted by their bounded Grams, and why EIG catches them.
* `check3.py`. EIG fires at **step 0** on both evaders (run at their special `ψ`). On **U8** (tubular loop,
  `dim V = 4`, `χ_c = (t+1)⁴(t⁴ − 15t³ + 32t² − 15t + 1)`): ICC fires at 7, TS (subsets of size ≤ 4) at 9, Pair at 10.
  (My R3 implementation did not fire within 60 steps on U8; I did not investigate whether this is a bug in
  `adjrun.rule_r3` or whether the tubular block is not yet a state subset by then. R3 is not needed for U8.)
* `check4.py`. The 200 YES inputs of `user-impl/dataset/data_200.jsonl`: all 200 runs end obtuse, and **EIG, COX3
  and TS never fire** (31 s). (Soundness of EIG/COX3 rests on the proofs; the numerical silence is a sanity check only,
  since EIG is a codimension-≥1 coincidence.)
* Trace formula `t = a² + b² + c² + abc − 2` verified for all `0 ≤ a,b,c ≤ 4`; the §2.3 TS claim verified on 2000
  random acyclic Tits forms of rank 3–6 (no violations).
* `check2.py`: Counterexample A at the 7-digit value `s = 0.6015461` follows the pair regime for only 14 steps
  (the exact `s*` is algebraic and the printed digits are insufficient); the Gram already reaches `5·10⁴` by
  step 10, and Pair fires at step 0. Not a test of anything in this report.
* **No counterexample to any [proved] claim of the prompt was found.** One correction of emphasis: V0-PROOF Thm C and
  COMPLETENESS Lemma 10.1 are stated with hypotheses (`V = 0`, `Z = ∅`, resp. (R1)) that are unnecessary
  (Theorem C⁺).

## 6. Honest status of the single goal

Not achieved. Proved here, with full proofs and no size caps: `Z = ∅` for all `n` and all `V` (Pair + ICC);
`|Z| = 2` for all `V` (Pair); `|Z| = 3` with bounded `Z`-Gram for all `V` and all `ψ` (R3/TS/COX3/EIG), which
removes the prompt's §5 "candidate rule" problem and the §8.5 evaders. Not proved: the unbounded-`Z`-Gram regimes
with an indefinite `Z`-lattice of `p ≥ 2` (O1 for `V ≠ 0` and the tangent `V = 0` case with `[K:Q] ≥ 6`; O2 for
`n ≥ 5`), and the mixed/negative/non-semisimple bounded cases O3 for `|Z| ≥ 4`.
