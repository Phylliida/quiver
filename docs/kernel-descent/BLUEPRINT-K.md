# BLUEPRINT-K: kernel-vector descent, a verified decision procedure (2026-11-29)

Formalization blueprint for the claim in `NOTE.md` (same directory). It contains a complete paper proof,
the exact Lean definitions and statements, the reusable pieces already in the library, and a milestone plan.
Each Lean agent should be able to work from this document and the files it names.

**Starter kit (already compiles, standard axioms only):** `lean/scratch-K/KDescKit.lean` (369 lines, about 5 s,
plus about 10 s for the `decide`/`#eval` tests at the end). It already proves Theorem (A), Theorem (B) at the
state level, the adjugate kernel lemmas, the bridge `KerDimOne ↔ adjugate ≠ 0`, the computable layer with its
bridging lemmas, and the kernel-dimension-2 counterexample. Milestones K1–K3 mostly move kit code into
production files and add routine lemmas. K4, the correctness glue for the decision procedure, is the only
substantial new proof.

---------------------------------------------------------------------------------------------------------

## 0. Verdict

* **(A) holds as stated**, for any kernel dimension and with frozen rows allowed. Every maximal greedy descent
  from a state `(T, w)` reachable from a strict source `(B, v)` has the same length `L` and ends exactly at
  `(B, v)`. `L` equals the length of any strictly increasing path from `(B, v)` to `(T, w)`, and
  `L ≤ Σw − Σv`. Proved in Lean in the kit (`KDesc.kd_descent`).
* **(B) holds at the state level unconditionally.** A transport orbit contains exactly one strict-source state
  (`KDesc.strictSource_unique_state`, in the kit).
  **At the matrix level (B) needs `dim ker B = 1`, and fails without it.** Let `S` have rows (0,6,−6,0),
  (−6,0,4,2), (6,−4,0,−2), (0,−2,2,0). Then `S` with `v = (5,6,6,3)` and `T = μ₄S` with `v' = (7,6,6,3)` are both
  strict sources, and `T` is not a relabelling of `S` (`|b₂₃|` is 4 in `S` and 8 in `T`). Both have
  2-dimensional kernels. This is `KDesc.not_unique_dim2` (by `decide`, in the kit) and is checked by hand in
  §2.3. Corrected statement: *if `dim_ℚ ker B = 1`, the mutation class of `B` (up to simultaneous
  permutation) contains exactly one strict-source matrix.*
* **(C) holds.** If `dim ker B = 1`, the transported vector is `w = gcd(v) · prim(T)`, where `prim(T)` is the
  primitive positive kernel vector of `T`. The procedure "descend both inputs, compare the endpoints up to
  permutation" decides mutation equivalence on the class 𝒦 (defined below). The procedure needs only
  scale-invariance, not the gcd: it descends from any positive kernel vector.
  - Termination: fuel `Σp`, where `p` is the computed kernel vector.
  - Rejection rule: reject if the input is not skew or not even, if the adjugate kernel column is zero or not
    sign-coherent, or if the final state is not a strict source.

  Lean statements (§5): `kdMem_iff : kdMem B = true ↔ InKD B` and
  `kdDecide_iff : kdDecide B B' = true ↔ InKD B ∧ MutEquiv B B'`. Both are unconditional.
* **Literature (§4).** Rank 3 is classical: Markov/ABBS, Beineke–Brüstle–Hille Lemma 2.1(a) and Thm 1.2(5),
  and Booker-Price Alg. 4.3.3. The transported vector is Grabowski's grading. No higher-rank statement was
  found. One possibly relevant source could not be checked: Hindmarch's 2026 Lancaster thesis *Degree growth
  in graded cluster algebras* (server unreachable from here, no arXiv version).

---------------------------------------------------------------------------------------------------------

## 1. Setting and notation (with Lean names)

* `n : ℕ`, indices `Fin n`. `Mat n = Matrix (Fin n) (Fin n) ℤ`, `Vec n = Fin n → ℤ` (`QuiverMutation.Basic`).
  `pos x = [x]₊ = max x 0`.
* Mutation `μ_k B`: `mutate k B = Tang.gmutate k B` (definitionally, `Tang.mutate_eq_gmutate`). The entry is
  `-b_ij` if `i = k` or `j = k`, and `b_ij + corr(b_ik, b_kj)` otherwise, where
  `corr x y = [x]₊[y]₊ − [−x]₊[−y]₊`. Words act left to right: `mutateSeq ks B = gmutateSeq ks B`.
* Relabelling: `relabel π B = B.submatrix π π`, i.e. `(relabel π B) a b = B (π a) (π b)`.
* `MutEquiv B B' := ∃ ks π, mutateSeq ks B = relabel π B'` (`QuiverMutation.ReflClass`; `MutEquiv.symm`,
  `MutEquiv.trans`). Reflexivity: `⟨[], 1, rfl⟩`.
* States `Tang.St ι = {B : Matrix ι ι ℤ, v : ι → ℤ}`. A step `s.mut k = ⟨gmutate k s.B, transport s.B s.v k⟩`.
  The budget is `budget B v k = Σ_j [b_kj]₊ v_j`, and `transport B v k = Function.update v k (budget B v k − v k)`.
  Runs: `s.run ks` (`Tang.Normalize`).
* Excess `e_k(s) = S_k − 2v_k` with `S_k = budget`. `Inc s k :⇔ 2v_k ≤ S_k`, `SInc s k :⇔ 2v_k < S_k` (ascent),
  `IsDesc s k :⇔ S_k < 2v_k` (descent, new).
* Active set `act : ι → Prop` (all of `Fin n` in the main development; general for frozen rows).
  `Good act s` is the invariant: `skew`, `even` on active×active entries, `frz : v = 0 off act`, and
  `ker : (B v)_i = 0` for active `i`.
* **Strict source** (Lean `IsStrictSource B v`): `B` skew, all entries even, `B v = 0`, `v_i > 0` and
  `2v_k < S_k` for all `i, k`.
* `KerDimOne B :⇔ finrank_ℚ (ker (B ⊗ ℚ)) = 1`.
* **The class 𝒦** (Lean `InKD B`): `∃ S v, IsStrictSource S v ∧ KerDimOne S ∧ MutEquiv S B`.

---------------------------------------------------------------------------------------------------------

## 2. Statements and complete paper proof

### 2.1 Elementary facts (all already formalized)

Let `s = (B, v)` be good and `k` active. Below, primes refer to `μ_k s = (B', v')`.

* **(T1)** If `(Bv)_k = 0` then `S_k = Σ_j [−b_kj]₊ v_j`. Hence, if `v ≥ 0`, then `|b_kl| v_l ≤ S_k` for every
  `l`, because `[b]₊ v_l` and `[−b]₊ v_l` are single nonnegative terms of the two equal sums.
  (`budget_eq_neg`, `abs_mul_le_budget`)
* **(T2)** `μ_k B = Fᵀ B F` with `F = Fmat k B = 1 + rowE k B`. The only nonzero row of `rowE k B` is row `k`:
  `([b_kj]₊)_{j≠k}`, and `−2` at `(k,k)`. Also `F² = 1` and `F v = v'`.
  (`gmutate_eq_FT_mul_mul`, `Fmat_mul_self`, `Fmat_mulVec`)
* **(T3)** `B' v' = B v`, because `Fᵀ u = u` whenever `u_k = 0` (`mulVec_gmutate_transport`). So good states go
  to good states (`Good.mut`; evenness from `corr x y = [x]₊ y + x[−y]₊`), and charge is conserved along runs
  (`run_mulVec`).
* **(T4)** `S_k(μ_k s) = S_k(s)`, `μ_k μ_k s = s`, and `e_k(μ_k s) = −e_k(s)`.
  (`budget_gmutate_transport`, `St.mut_mut`, `St.excess_mut`)
* **(T5)** If `j ≠ k` and `b_jk = 0`, then row `j` of `B'` equals row `j` of `B`, `v'_j = v_j` and
  `S_j(μ_k s) = S_j(s)` (`gmutate_row_of_zero`, `St.budget_mut_of_zero`, `St.mut_v_of_ne`). If moreover
  `b_kj = 0`, then `μ_j μ_k s = μ_k μ_j s` (`St.mut_comm`). Since `b'_kj = −b_kj`, the entry `(k,j)` is zero
  before `μ_k` iff it is zero after.
* **(T6) Monotonicity.** Along a nondecreasing path (each step `Inc`), every coordinate is nondecreasing and
  `v ≥ 0` is preserved (`NonDecPath.v_le_run`, `NonDecPath.nonneg`). Along a descent step `v_k` strictly
  decreases and nothing else changes, so `Σv` drops by `−e_k ≥ 1`.

### 2.2 The five lemmas

**Lemma 1 (critical pair, `crit_pair`).** Let `s` be good with `v ≥ 0`, let `k, j` be active, and suppose
`e_k(s) < 0` and `e_j(s) ≤ 0`. Then `b_kj = 0`.

*Proof.* Suppose `b_kj ≠ 0`. It is even, so `|b_kj| ≥ 2`, and `|b_jk| = |b_kj|`. By (T1),
`2v_j ≤ |b_kj| v_j ≤ S_k < 2v_k ≤ |b_jk| v_k ≤ S_j ≤ 2v_j`, a contradiction. ∎

**Lemma 2 (bubble, `bubble`).** Let `s₀` be good with `v ≥ 0` and `e_k(s₀) ≥ 0` for all active `k`. Let
`p = (k₁, …, k_m)` be a nondecreasing active path from `s₀` to `s_m`, and let `k` be active with
`e_k(s_m) < 0`. Then there is an active word `p'` with `|p'| = m − 1` and `s₀·p' = s_m·k`.

*Proof.* Induction on `m`. If `m = 0`, `e_k(s₀) < 0` contradicts the hypothesis. Otherwise put `j = k_m`,
`σ = s_{m−1}`, `s_m = μ_j σ`.

* If `j = k`, then `s_m·k = σ` by (T4), and `p' = (k₁, …, k_{m−1})`.
* If `j ≠ k`, then `e_j(s_m) = −e_j(σ) ≤ 0` and `e_k(s_m) < 0`. Also `v(s_m) ≥ 0` (T6). Lemma 1 at `s_m` gives
  `b_kj(s_m) = 0`, hence `b_kj(σ) = 0`, and by (T5) `e_k(σ) = e_k(s_m) < 0`. The induction hypothesis gives
  `p''` of length `m − 2` with `s₀·p'' = σ·k`. Then `s_m·k = σ·j·k = σ·k·j = s₀·p''·j` (T5). ∎

**Lemma 3 (normalization, Tang Lemma 4.1, `normalize`).** Under the hypotheses of Lemma 2 on `s₀`, every
active word `w` has a nondecreasing active word `w'` with `s₀·w' = s₀·w`.

*Proof.* Strong induction on `|w|`. If `w` is nondecreasing, take `w' = w`. Otherwise split `w = pre·k·post`
at the first strict decrease. Lemma 2 replaces `pre·k` by `pre'` of length `|pre| − 1`, which gives a word that
is shorter by 2 with the same endpoint. ∎

**Lemma 4 (strictness, `NoFlat.step`, `normalize_strict`).** Suppose `s` is good, `v ≥ 0`, `v_i > 0` and
`e_i(s) ≠ 0` for all active `i`, and `e_k(s) ≥ 0`. Then `e_k(s) > 0`, and `μ_k s` again has positive active
coordinates and no flat index. Consequently, if `s₀` is a strict source, every nondecreasing path from `s₀` is
strictly increasing, and every active word has a **strict** representative (`normalize_strict`).

*Proof.* `e_k > 0` because `e_k ≠ 0`. Then `v'_k = S_k − v_k > v_k > 0` and `e_k(μ_k s) = −e_k(s) ≠ 0`. Take
`i ≠ k`. If `b_ik = 0`, then `e_i` is unchanged (T5). If `b_ik ≠ 0` and `e_i(μ_k s) = 0`, then Lemma 1 at
`μ_k s`, with `e_k < 0` and `e_i ≤ 0`, gives `b_ki(μ_k s) = 0`, hence `b_ik(s) = 0`, a contradiction. ∎

**Lemma 5 (pull-last, `pull_last`).** Let `s₀` be good with `v ≥ 0` and all active `e_k(s₀) ≥ 0`. Let `p` be a
strict path of length `m` from `s₀` to `s_m`, and `j` active with `e_j(s_m) < 0`. Then there is a strict path
`q·j` from `s₀` of length `m` with `s₀·(q·j) = s_m`.

*Proof.* Induction on `m`. `m = 0` is impossible. Otherwise `s_m = μ_k σ` with `k` the last letter and
`e_k(σ) > 0`.

* If `k = j`, take `q` = the prefix.
* Otherwise `e_k(s_m) = −e_k(σ) < 0` and `e_j(s_m) < 0`. Lemma 1 gives `b_kj(s_m) = 0`, so `b_kj(σ) = 0`.
  Since `σ` is skew, `b_jk(σ) = 0` too, and `e_j(σ) = e_j(s_m) < 0` (T5).
* By induction there is a strict path `q·j` of length `m − 1` ending at `σ`. Put `τ = s₀·q`, so `σ = μ_j τ`.
* Then `b_kj(τ) = 0`, and `e_k(τ) = e_k(σ) > 0` (T5 for the step `j`). Also `e_j(μ_k τ) = e_j(τ) > 0`
  (T5 for the step `k`).
* So `q·k·j` is a strict path, and `τ·k·j = τ·j·k = σ·k = s_m`. ∎

### 2.3 Theorems A and B

Fix a strict source `s₀` (all of `Fin n` active; the proofs below use only `Good act`, positivity and
strictness on `act`, so they hold verbatim with frozen rows).

**Theorem A.** Let `w` be any word and `T = s₀·w`. Then:

1. **Normal form.** `T = s₀·p` for a strict path `p`. Every state `s₀·w` has `v ≥ v(s₀) > 0` coordinatewise
   and no flat index.
2. **Exchange.** For every descent path `d` from `T` (each letter is a descent at the time it is applied) there
   is a strict path `p'` from `s₀` with `s₀·p' = T·d` and `|p'| + |d| = |p|`. In particular `|d| ≤ |p|`.
3. **Terminal states.** For a strict path `q` from `s₀`, the state `s₀·q` has no descent iff `q = []`.
4. **Conclusion.** Maximal descent paths from `T` exist. Each one has length exactly `L := |p|` and ends at
   `s₀`. Consequently all strict paths from `s₀` to `T` have the same length.
5. **Bound.** `L ≤ Σ_i v_i(T) − Σ_i v_i(s₀)`, since each strict ascent raises `Σv` by `e_k ≥ 1`. Also
   `L < Σ_i v_i(T)` when `n ≥ 1`.

*Proof.*

1. Lemma 3 and Lemma 4, and (T6) along the strict path.
2. Induction on `d = j·d₁`. `j` is a descent at `T = s₀·p`, so Lemma 5 gives a strict path `q·j` of length
   `|p|` with endpoint `T`. Then `T·j = s₀·q·j·j = s₀·q` (T4), with `q` strict of length `|p| − 1`. Apply the
   induction hypothesis to `d₁` at `s₀·q`.
3. (⇐) `s₀` has `e_k > 0` for all `k`, so no descent. (⇒) If `q = q₀·k ≠ []` then
   `e_k(s₀·q) = −e_k(s₀·q₀) < 0` (T4): `k` is a descent.
4. Existence: induction along `p` from its end. If `p = p₀·k`, then `k` is a descent at `T`, and
   `T·k = s₀·p₀` (T4). Length and endpoint: if `d` is maximal, then by (2) `T·d = s₀·p'` has no descent, so by
   (3) `p' = []`, i.e. `|d| = |p|` and `T·d = s₀`.
5. (T6). ∎

In Lean (kit): `desc_exchange` is (2), `noDesc_iff` is (3), `exists_maximal` and `kd_descent` are (4). (1)
is `normalize_strict` together with `NonDecPath.v_le_run`.

**Theorem B (state level).** If `s₀·w` is a strict source then `s₀·w = s₀`.
*Proof.* The empty path is a maximal descent from `s₀·w`. By A(4) it has length `L` and ends at `s₀`. ∎
With relabelling: all notions are equivariant (§2.5), so `s₀·w = π·s₁` with `s₁` a strict source forces
`π·s₁ = s₀`.

**Theorem B (matrix level).** Let `S, S'` be strict sources with vectors `v, v'`, let `KerDimOne S`, and let
`MutEquiv S S'`, i.e. `mutateSeq ws S = relabel π S' =: T`. Then `relabel π S' = S`.

*Proof.*

1. Put `u' = v' ∘ π`. Then `(T, u')` is a strict source (§2.5).
2. Let `w = ((S,v)·ws).v`. It is a positive kernel vector of `T` (A(1), T3).
3. By §2.4, `adj S ≠ 0`, hence `adj T ≠ 0`, so some `adj(T)_{ji} ≠ 0`. Lemma K(b) applied to `w` and to `u'`
   gives `c_j w = w_j c` and `c_j u' = u'_j c`. Hence `a w = b u'` with `a = u'_j > 0` and `b = w_j > 0`
   (cancel `c_j ≠ 0`).
4. `(S, a v)` is a strict source (scaling, §2.5), and `(S, a v)·ws = (T, a w) = (T, b u')` is a strict source.
   By Theorem B (state level) this equals `(S, a v)`, so `T = S`. ∎

**Counterexample without `KerDimOne`.** `S` has rows (0,6,−6,0), (−6,0,4,2), (6,−4,0,−2), (0,−2,2,0), and
`T = μ₄ S` has rows (0,6,−6,0), (−6,0,8,−2), (6,−8,0,2), (0,2,−2,0); here `b₂₃` becomes `4 + corr(2,2) = 8`.

* `S v = 0` for `v = (5,6,6,3)`. Budgets `(36, 30, 30, 12) > 2v = (10, 12, 12, 6)`.
* `T v' = 0` for `v' = (7,6,6,3)`. Budgets `(36, 48, 48, 12) > (14, 12, 12, 6)`.
* The multisets of off-diagonal entries `|b_ij|`, `i<j`, differ: {6,6,0,4,2,2} against {6,6,0,8,2,2}. So `T` is
  not a relabelling of `S`.
* Both have rank 2. The transported vector at `T` is `(5,6,6,9)`, which is not a multiple of `v'`, and `4` is a
  descent there.

### 2.4 Invariants (all indices active)

* **Kernel dimension.** `μ_k B = Fᵀ B F` with `F² = 1`, so `ker(μ_k B) = F·ker B` and `dim_ℚ` is preserved
  (Grabowski Lemma 3.7). The transported vector is `F v`.
* **Adjugate.** `adj(F) = det F · F` (from `F² = 1`) and `(det F)² = 1`. Hence
  `adj(μ_k B) = adj(F)·adj(Fᵀ B) = adj(F) adj(B) adj(Fᵀ) = F adj(B) Fᵀ`, so `adj(μ_k B) ≠ 0 ⇔ adj(B) ≠ 0`
  (multiply by `F`, `Fᵀ` again). Lean: `adjugate_gmutate` (kit). For relabelling,
  `adj(relabel π B) = relabel π (adj B)` (`Matrix.adjugate_submatrix_equiv_self`).
* **Lemma K (kernel line).** Let `R` be a domain, `A ∈ R^{n×n}`, and `adj(A)_{ji} ≠ 0`.
  - (a) If `Ax = 0` and `x_j = 0`, then `x = 0`.
  - (b) If `det A = 0` and `c = (adj(A)_{ri})_r` is column `i`, then `Ac = 0` and `c_j u = u_j c` for every
    `u ∈ ker A`.

  *Proof.* (a) Let `M` be `A` with row `i` replaced by `e_jᵀ`. Then `det M = adj(A)_{ji}`
  (`Matrix.adjugate_apply`), and `Mx = 0`, so `det M · x = adj(M) M x = 0` and `x = 0`. (b) `A adj(A) = 0`, so
  `Ac = 0`. Apply (a) to `x = c_j u − u_j c`. ∎

  Lean: `eq_zero_of_adjugate_ne_zero`, `ker_line` (kit).
* **Bridge.** Let `B` be skew with an integer kernel vector `v ≠ 0`. Then `KerDimOne B ⇔ adj B ≠ 0`; more
  precisely, if `KerDimOne B` then `adj(B)_{ii} ≠ 0` whenever `v_i ≠ 0`.

  *Proof.* (⇐) By K(a) over ℚ, `x ↦ x_j` is injective on `ker`, so the dimension is ≤ 1; it is ≥ 1 since
  `v ∈ ker`.
  (⇒) `ker = ℚv`. Pick `v_i ≠ 0` and let `M` be `B_ℚ` with row `i` replaced by `e_iᵀ`. If `Mx = 0`, then
  `(Bx)_r = 0` for `r ≠ i` and `x_i = 0`. By skewness, `Σ_r v_r (Bx)_r = −(Bv)·x = 0`, so `v_i (Bx)_i = 0` and
  `Bx = 0`. Hence `x = cv` and `c v_i = x_i = 0`, so `c = 0`. Thus `M` is injective, so
  `det M = adj(B)_{ii} ≠ 0`. ∎

  Lean: `kerDimOne_of_adjugate`, `adjugate_ne_zero_of_kerDimOne` (kit). Note that no general "rank ⇒ minor"
  theorem is needed.
* **gcd.** `v'_k = S_k − v_k` is a ℤ-combination of the coordinates of `v`, and transport is involutive. So
  the ℤ-span of the coordinates, `gcd(v)·ℤ`, is invariant.

### 2.5 Scaling and relabelling

* **Scaling.** `budget B (c•v) k = c · budget B v k` and `transport B (c•v) k = c • transport B v k` for
  `c ∈ ℤ`. Hence `(St.smul c s).mut k = St.smul c (s.mut k)`, where `St.smul c s = ⟨s.B, c • s.v⟩`.
  - For `c > 0`, `IsDesc`, `SInc`, `DescPath`, `NoDesc`, positivity and `IsStrictSource B (c•v) ↔ IsStrictSource B v`
    are all invariant.
  - `firstDesc` is invariant and `descend` commutes with positive scaling. This is why the algorithm may use
    **any** positive kernel vector.
* **Relabelling.** Write `(π·s) = ⟨relabel π B, v ∘ π⟩`.
  - `budget (relabel π B) (v∘π) k = budget B v (π k)` (`Equiv.sum_comp`), and
    `(relabel π B *ᵥ v∘π) i = (B *ᵥ v)(π i)`.
  - Hence `IsStrictSource (relabel π B) (v∘π) ↔ IsStrictSource B v`. `IsSkew`, `AllEven` and `KerDimOne`
    (via the adjugate) are relabelling-invariant.
  - For matrices, `relabel π (mutateSeq (ks.map π) B) = mutateSeq ks (relabel π B)`
    (`QuiverMutation.relabel_mutateSeq`).
* **Normal form of 𝒦.** If `mutateSeq ks S = relabel π B`, then
  `mutateSeq (ks.map π) (relabel π⁻¹ S) = B`. So
  `InKD B ⇔ ∃ S₁ v₁ ks, IsStrictSource S₁ v₁ ∧ KerDimOne S₁ ∧ mutateSeq ks S₁ = B`. Proof: take
  `S₁ = relabel π.symm S`, `v₁ = v ∘ π.symm`, apply `relabel_mutateSeq` with `π.symm` and `ks.map π`, and use
  `relabel_relabel`.

### 2.6 Theorem C and the decision procedure

**(C1)** Let `(S,v)` be a strict source with `KerDimOne S` and `(T,w) = (S,v)·ws`. Then `w = gcd(v)·prim(T)`.
*Proof.* `dim ker T = 1` (§2.4) and `w > 0` (A(1)). `ker_ℤ T = ℤ·prim(T)`, where `prim(T)` is the primitive
integer generator of the line, sign-normalized to be positive (possible since `w > 0`). So `w = m·prim(T)`
with `m > 0`, and `m = gcd(w) = gcd(v)` (§2.4). ∎

**Procedure `kdSource(B)`** (paper form; Lean form in §5.3):

1. If `B` is not skew, or has an odd entry: **reject**.
2. Let `i` be the least column of `adj B` with a nonzero entry; if there is none, **reject**. Let `c` be that
   column. If `c > 0` coordinatewise and `Bc = 0`, put `p := c`. If `c < 0` and `Bc = 0`, put `p := −c`.
   Otherwise **reject**.
3. Greedy descent from `(B, p)`, always mutating at the least index `k` with `S_k < 2v_k`, for at most
   `F := Σ_i p_i` steps. Stop early when there is no descent.
4. If the final state `(S_f, w_f)` is a strict source, return `S_f`; otherwise **reject**.

`kdDecide(B, B')` is true iff both are accepted, with sources `S, S'`, and `relabel π S' = S` for some
permutation `π` (brute force).

**Correctness.**

* **Soundness:** if `kdSource B = S_f`, then `B ∈ 𝒦` and `S_f` is a strict source with `MutEquiv S_f B` and
  `KerDimOne S_f`.
  - Every state is good: `B` is skew and even, `Bp = 0` (checked), and (T3).
  - By (T4), reversing the descent word takes `(S_f, w_f)` back to `(B, p)`, so `mutateSeq ds.reverse S_f = B`.
  - Step 2 found `adj(B)_{ji} ≠ 0`. By §2.4 `adj S_f ≠ 0`, and `w_f ≠ 0` is a kernel vector of `S_f`, so the
    bridge gives `KerDimOne S_f`.
* **Completeness:** if `B ∈ 𝒦` with source `S`, then `kdSource B = relabel π⁻¹ S`.
  1. Take the normal form `mutateSeq ks S₁ = B` (§2.5). The transported vector `w'` at `B` is a positive
     kernel vector (A(1)).
  2. `adj B ≠ 0` (bridge at `S₁`, invariance), so step 2 finds `c` with `c_j = adj(B)_{ji} ≠ 0`. Since
     `Bw' = 0` with `w' ≠ 0`, `det B = 0` (`Matrix.exists_mulVec_eq_zero_iff` over ℤ).
  3. Lemma K(b) gives `c_j w' = w'_j c`, so `c` is sign-coherent, `Bc = 0`, and step 2 returns `p` with
     `w'_j • p = |c_j| • w'`.
  4. Put `b := w'_j > 0` and `a := |c_j| > 0`. Then `St.smul b (B,p) = St.smul a (B,w') = (St.smul a S₁)·ks`,
     and `St.smul a S₁` is a strict source.
  5. Let `ds` be the greedy path actually run (`descend_spec`). It is a descent path from `(B,p)`, hence (by
     scaling) from `(St.smul a S₁)·ks`.
  6. By Theorem A(2) the scaled endpoint lies on a strict path from `St.smul a S₁`, so it is positive, and so is
     the unscaled endpoint.
  7. By (T6), `|ds| + Σ(final) ≤ Σp`, and `Σ(final) ≥ 1` (here `n ≥ 1`, since `KerDimOne` fails for `n = 0`).
     So `|ds| < F`, and the run stopped because there is no descent.
  8. By Theorem A(4) the scaled endpoint is `St.smul a S₁`. So `S_f = S₁` and `b • w_f = a • v₁`, and the
     final state is a strict source (scaling). Hence step 4 returns `S₁`.
* **`kdDecide`.**
  - (⇒) By soundness, `S ~ B` and `S' ~ B'`, and `S ≅ S'`, so `B ~ B'` (symm/trans); also `B ∈ 𝒦`.
  - (⇐) 𝒦 is closed under `MutEquiv` (trans), so both inputs are accepted. By soundness their sources are
    strict sources with `KerDimOne`, mutation equivalent through `B ~ B'`. Theorem B (matrix level) gives
    `relabel π S' = S`.

**Termination and cost.** All loops are fuel-bounded by structural recursion, so the procedure is total.
Arithmetic cost:

* Step 2: `n²` determinants. Laplace expansion costs `n!` each; Bareiss would cost `O(n³)` each (optional K9).
* Step 3: `L ≤ Σw − Σv_S` steps of `O(n²)` operations. `F` is at most the Hadamard bound on the
  `(n−1)`-minors, so the procedure is at worst exponential in the input size.
* Comparison: `n!·n²`.

Better bounds on `L` are open. In random samples (sanity only, `lean/scratch-K/exp3.py`), even the slowest
ascents grow `Σw` by a factor of at least `2^0.18` per step, which suggests `L = O(log Σw)`.

**Corollary (finiteness per degree; rank-n analogue of Booker-Price Thm 4.3.16).** For a strict source `s₀`
and `N`, only finitely many states `s₀·w` have `Σv ≤ N`: they are endpoints of strict paths of length
`≤ N − Σv(s₀)`, of which there are at most `n^N`.

**Remarks.**

1. Evenness is used only in Lemma 1, to get `|b_kj| ≥ 2` for nonzero entries. Any mutation-invariant guarantee
   works, for example "all active entries divisible by a fixed `d ≥ 2`" (`corr(x, y)` is divisible by `x`,
   `dvd_corr`). Optional K10.
2. Theorem A is a confluence statement, in the style of Newman's lemma, with the stronger conclusion that all
   normal-form paths have equal length. In rank 3 every pair of vertices is adjacent, so Lemma 1 makes the
   descent deterministic.
3. Kernel dimension ≥ 2: (A) and (B, state level) still hold, so *graded-seed* equivalence is decidable
   (optional K8). Matrix-level uniqueness fails (§2.3). Whether matrix-level equivalence is decidable on the
   strict class with `dim ker ≥ 2` is open. Tang's undecidable instances have a multi-dimensional active kernel
   and frozen rows.

---------------------------------------------------------------------------------------------------------

## 3. Numerical sanity checks (not justification)

Files in `lean/scratch-K/`, run with `python3 -I`:

* **`exp1.py`**
  - For 399 random odd skew matrices of rank `n−1`, `adj B` is symmetric of rank one and its columns lie in the
    kernel.
  - 300 runs from 150 strict sources (`n = 3,5,7`, scale `g ∈ {1,3}`): `w = g·prim(T)`; random greedy orders
    give the same `(endpoint, L)`; `kdSource` recovers the source after a random relabelling.
  - Random even skew matrices with a positive kernel: 117 accepted, 186 rejected.
* **`exp2.py`**: matrix-level (B) fails in kernel dimension 2 in 41 of 60 sampled classes. The first example is
  the one in §2.3.
* **`exp3.py`**: growth rate (remark above).
* **`exp4.py`**: cross-check of a Lean `#eval`.

---------------------------------------------------------------------------------------------------------

## 4. Literature

Downloaded to `docs/papers/` (new directories; `README.md` and `fetch.sh` were not edited, so the coordinator
may add rows):

| directory | paper | relevance |
|---|---|---|
| `beineke-bruestle-hille-math0612213/` | A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov equation* (with an appendix by O. Kerner), arXiv:math/0612213v2 | rank-3 case (see below) |
| `grabowski-graded-1309.6170/` | J. E. Grabowski, *Graded cluster algebras*, arXiv:1309.6170v3 | the transported vector is a grading |
| `booker-price-thesis-2017/` | T. Booker-Price, *Applications of graded methods to cluster variables in arbitrary types*, PhD thesis, Lancaster 2017, arXiv:1803.02341 (the eprints.lancs.ac.uk copy is unreachable from this machine) | rank 3, degrees |

**Rank 3 (known).** Let vertices 1→2, 2→3, 3→1 carry weights `2a, 2c, 2b`. The kernel vector is `(c, b, a)`:
each coordinate is half the weight of the opposite edge. Transport at vertex 2 is `b ↦ 2ac − b`, which is
BBH's `μ₂: z ↦ xy − z` on `(x,y,z) = (2a, 2c, 2b)`, halved. "Strict source" is the strict form of BBH's
condition (M1), `xy ≥ 2z` and cyclic permutations. BBH Lemma 2.1(a) (attributed to Markov and to
Assem–Blais–Brüstle–Samson, "[1]") says:

> if `(x,y,z) ≠ 0` satisfies (M1) then `x,y,z ≥ 2`, the triple is cluster-cyclic, it is the unique (M1)
> triple in its orbit, and all others satisfy (M2)

that is, exactly one decreasing direction. BBH Thm 1.2(5) gives the unique minimal element
`f(x,y,z)`, with `x′≥y′≥z′` and `y′z′ − x′ ≥ x′`. Their uniqueness argument (a triple with two smaller
neighbours satisfies (M3), contradicting 2.1(c)) is the rank-3 critical pair. So in rank 3, (A) and (B) with
even weights are special cases of BBH and Markov, which cover all integer weights and the non-strict case.

Booker-Price §4.3:

* Algorithm 4.3.3 computes a "minimal mutation representative" `m(A)` of a 3×3 matrix and decides
  equivalence of 3×3 matrices (Remark 4.3.5; Prop. 4.3.15 shows it detects mutation-cyclicity).
* Remark 4.1.5: the degree vector of `[[0,a,−c],[−a,0,b],[c,−b,0]]` is `(b,c,a)`, unique up to scaling.
* Thm 4.3.16: for mutation-cyclic `A` with `m(A)` not singular (`c > 2`), there are finitely many cluster
  variables per degree. The proof uses `deg > path length`, which is our bound `L ≤ Σw`. All degrees are
  positive (abstract; "not balanced").

**Gradings (known).** Grabowski Def. 3.1: a graded seed is `(x, B, G)` with `BᵀG = 0`, and mutation acts by
`G′ = EᵀG`, i.e. `G′_k = −G_k + Σ_i [−b_ik]₊ G_i`. For skew `B` this is exactly our transport, so a transported
kernel vector is the degree vector of the cluster variables of a seed. Lemma 3.7: standard gradings stay
standard, `B′ = EBEᵀ`, and `dim ker` is mutation-invariant. So the descent lowers the degree of one cluster
variable at a time, and a strict source is a seed at which every exchange raises the degree.

**Higher rank.** None of the three sources states (A), (B) or (C) in rank ≥ 4. For more than three vertices, BBH §2
say they "see no way" to make their Markov-equation approach compatible with mutation. Web searches found no higher-rank "unique minimal degree
seed" or greedy-descent decision result. Unchecked: L. Hindmarch, *Degree Growth in Graded Cluster Algebras*,
PhD thesis, Lancaster 2026 (eprints.lancs.ac.uk/id/eprint/235220; connection refused from this machine, no
arXiv version found). It studies degree growth and a partial order on cluster variables via gradings, and
**must be read before any novelty claim.** The ingredients of our proof are Tang's Lemma 4.1 normalization
(`docs/papers/tang-2611.00158v2`, §4, already formalized as `Tang/Normalize.lean`) plus the exchange and
pull-last argument.

---------------------------------------------------------------------------------------------------------

## 5. Lean design

### 5.1 Files (new, under `lean/QuiverMutation/KDesc/`, namespace `KDesc`)

| file | milestone | content |
|---|---|---|
| `Descent.lean` | K1 | Theorem A, B (state level), general `act`; Fin-n API, scaling, reversal, Σ bound, positivity, relabel invariance |
| `Kernel.lean` | K2 | Lemma K, adjugate invariance, bridge, proportionality |
| `Compute.lean` | K3 | computable definitions and their specification lemmas |
| `Main.lean` | K4 | class 𝒦, Theorem B (matrix level), soundness, completeness, `kdMem_iff`, `kdDecide_iff` |
| `Examples.lean` | K5 | `not_unique_dim2`, rank-3 examples, `#eval` regression tests |

Imports: `QuiverMutation.Tang.Normalize` (brings `GMat`, `ReflClass`, `Basic`),
`Mathlib.LinearAlgebra.Matrix.Adjugate`, `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`, and
`Mathlib.LinearAlgebra.Matrix.ToLin`. All three Mathlib modules are already used successfully by the kit.

### 5.2 Definitions (exact; all in the kit, verified to compile)

```lean
namespace KDesc
open QuiverMutation Matrix Tang

-- general index type ι, active set act
def IsDesc (s : St ι) (k : ι) : Prop := budget s.B s.v k < 2 * s.v k
def DescPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True
  | k :: ks, s => act k ∧ IsDesc s k ∧ DescPath act ks (s.mut k)
def NoDesc (act : ι → Prop) (s : St ι) : Prop := ∀ k, act k → ¬ IsDesc s k

variable {n : ℕ}
def AllEven (B : Mat n) : Prop := ∀ i j, Even (B i j)                -- + Decidable instance
structure IsStrictSource (B : Mat n) (v : Vec n) : Prop where        -- + Decidable instance
  skew : IsSkew B
  even : AllEven B
  ker : B *ᵥ v = 0
  pos : ∀ i, 0 < v i
  strict : ∀ k, 2 * v k < budget B v k
def KerDimOne (B : Mat n) : Prop :=
  Module.finrank ℚ (LinearMap.ker (B.map (Int.cast : ℤ → ℚ)).mulVecLin) = 1
def InKD (B : Mat n) : Prop := ∃ S v, IsStrictSource S v ∧ KerDimOne S ∧ MutEquiv S B   -- K4
abbrev allAct : Fin n → Prop := fun _ => True                                          -- K1
def St.smul (c : ℤ) (s : St ι) : St ι := ⟨s.B, c • s.v⟩                               -- K1
```

Add the `Decidable` instances as in the kit, via `decidable_of_iff` for the structure. In the
`IsStrictSource → Good allAct ⟨B, v⟩` bridge, `IsSkew` and `GIsSkew` have the same body, so `hS.skew` works
as is.

### 5.3 Computable layer (exact; in the kit)

```lean
instance (s : St (Fin n)) (k : Fin n) : Decidable (IsDesc s k) := by unfold IsDesc; infer_instance
def firstDesc (s : St (Fin n)) : Option (Fin n) := (List.finRange n).find? (fun k => decide (IsDesc s k))
def descend : ℕ → St (Fin n) → St (Fin n)                      -- specification-level loop
  | 0, s => s
  | f + 1, s => match firstDesc s with | none => s | some k => descend f (s.mut k)

structure CSt (n : ℕ) where                                     -- materialized state (data)
  B : Vector (Vector ℤ n) n
  v : Vector ℤ n
def CSt.toSt (c : CSt n) : St (Fin n) := ⟨fun i j => (c.B.get i).get j, fun i => c.v.get i⟩
def CSt.ofSt (s : St (Fin n)) : CSt n := ⟨Vector.ofFn fun i => Vector.ofFn fun j => s.B i j, Vector.ofFn s.v⟩
@[simp] theorem CSt.toSt_ofSt (s : St (Fin n)) : (CSt.ofSt s).toSt = s
def cdescend : ℕ → CSt n → CSt n                                -- the loop actually run
  | 0, c => c
  | f + 1, c => match firstDesc c.toSt with | none => c | some k => cdescend f (CSt.ofSt (c.toSt.mut k))
theorem toSt_cdescend (f : ℕ) (c : CSt n) : (cdescend f c).toSt = descend f c.toSt

def detN : (m : ℕ) → Mat m → ℤ                                  -- Laplace along row 0
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)
theorem detN_eq (m : ℕ) (A : Mat m) : detN m A = A.det          -- from Matrix.det_succ_row_zero
def adjEntry (B : Mat n) (j i : Fin n) : ℤ := detN n (B.updateRow i (Pi.single j 1))
theorem adjEntry_eq (B : Mat n) (j i : Fin n) : adjEntry B j i = adjugate B j i   -- Matrix.adjugate_apply
def kerCol (B : Mat n) : Option (Vector ℤ n) :=                 -- first nonzero column of adj B
  (List.finRange n).findSome? fun i =>
    if ∃ j, adjEntry B j i ≠ 0 then some (Vector.ofFn fun j => adjEntry B j i) else none
def posKer (B : Mat n) : Option (Vec n) :=
  match kerCol B with
  | none => none
  | some c =>
    if (∀ i, 0 < c.get i) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => c.get i)
    else if (∀ i, c.get i < 0) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => -c.get i) else none

def matOf (B : Mat n) : Vector (Vector ℤ n) n := Vector.ofFn fun i => Vector.ofFn fun j => B i j
def ofVec (a : Vector (Vector ℤ n) n) : Mat n := fun i j => (a.get i).get j
@[simp] theorem ofVec_matOf (B : Mat n) : ofVec (matOf B) = B
def kdSourceV (a : Vector (Vector ℤ n) n) : Option (Mat n) :=
  let B := ofVec a
  if IsSkew B ∧ AllEven B then
    match posKer B with
    | none => none
    | some p =>
      let c := cdescend (∑ i, p i).toNat (CSt.ofSt ⟨B, p⟩)
      if IsStrictSource c.toSt.B c.toSt.v then some c.toSt.B else none
  else none
def kdSource (B : Mat n) : Option (Mat n) := kdSourceV (matOf B)
def kdMem (B : Mat n) : Bool := (kdSource B).isSome
def kdDecide (B B' : Mat n) : Bool :=
  match kdSource B, kdSource B' with
  | some S, some S' => decide (∃ π : Equiv.Perm (Fin n), relabel π S' = S)
  | _, _ => false
```

There is no `Classical.choose` or `Fintype.equivFin` in the data. The `Decidable (∃ π : Equiv.Perm (Fin n), _)`
instance comes from the computable `Fintype (Equiv.Perm (Fin n))`, and `#eval` works.

### 5.4 Main theorem statements

```lean
-- K1 (Descent.lean). Kit versions are stated for general ι/act with Good-hypotheses; add these wrappers.
theorem IsStrictSource.good (h : IsStrictSource B v) : Good allAct (⟨B, v⟩ : St (Fin n))
theorem descent_theorem {S : Mat n} {v : Vec n} (hS : IsStrictSource S v) (ws : List (Fin n)) :
    ∃ L : ℕ,
      (∀ ds, DescPath allAct ds ((⟨S, v⟩ : St (Fin n)).run ws) → ds.length ≤ L) ∧
      (∀ ds, DescPath allAct ds ((⟨S, v⟩ : St (Fin n)).run ws) →
        NoDesc allAct (((⟨S, v⟩ : St (Fin n)).run ws).run ds) →
        ds.length = L ∧ ((⟨S, v⟩ : St (Fin n)).run ws).run ds = ⟨S, v⟩) ∧
      (∃ ds, DescPath allAct ds ((⟨S, v⟩ : St (Fin n)).run ws) ∧
        NoDesc allAct (((⟨S, v⟩ : St (Fin n)).run ws).run ds)) ∧
      ((L : ℤ) + ∑ i, v i ≤ ∑ i, ((⟨S, v⟩ : St (Fin n)).run ws).v i)            -- A(5)
theorem run_ge {S : Mat n} {v : Vec n} (hS : IsStrictSource S v) (ws : List (Fin n)) (i : Fin n) :
    v i ≤ ((⟨S, v⟩ : St (Fin n)).run ws).v i                                    -- A(1), positivity
theorem strictSource_unique_state' {S : Mat n} {v : Vec n} (hS : IsStrictSource S v) (ws : List (Fin n))
    (h : IsStrictSource ((⟨S, v⟩ : St (Fin n)).run ws).B ((⟨S, v⟩ : St (Fin n)).run ws).v) :
    (⟨S, v⟩ : St (Fin n)).run ws = ⟨S, v⟩

-- K4 (Main.lean)
theorem strictSource_unique {S S' : Mat n} {v v' : Vec n} (hS : IsStrictSource S v) (hk : KerDimOne S)
    (hS' : IsStrictSource S' v') (h : MutEquiv S S') : ∃ π : Equiv.Perm (Fin n), relabel π S' = S
theorem kdSource_sound {B S : Mat n} (h : kdSource B = some S) :
    ∃ v, IsStrictSource S v ∧ KerDimOne S ∧ MutEquiv S B
theorem kdSource_complete {B : Mat n} (h : InKD B) : ∃ S, kdSource B = some S
theorem kdMem_iff (B : Mat n) : kdMem B = true ↔ InKD B
theorem kdDecide_iff (B B' : Mat n) : kdDecide B B' = true ↔ InKD B ∧ MutEquiv B B'
theorem kdDecide_iff_of_mem {B B' : Mat n} (hB : InKD B) : kdDecide B B' = true ↔ MutEquiv B B'
theorem inKD_iff (B : Mat n) :
    InKD B ↔ (∃ S v, IsStrictSource S v ∧ MutEquiv S B) ∧ KerDimOne B
-- K5 (Examples.lean; in the kit)
theorem not_unique_dim2 : IsStrictSource S4 ![5, 6, 6, 3] ∧ IsStrictSource T4 ![7, 6, 6, 3] ∧
    mutate 3 S4 = T4 ∧ ¬ ∃ π : Equiv.Perm (Fin 4), relabel π T4 = S4
```

Final check: `#print axioms KDesc.kdDecide_iff` must show at most `[propext, Classical.choice, Quot.sound]`.
None of these theorems takes a hypothesis beyond the data (unconditional statements).

### 5.5 What is already proved (kit) and what each milestone adds

Kit, Part 1 (general `ι`, `act`; about 100 lines). These are `KDesc.desc_exchange`, `noDesc_iff`,
`exists_maximal`, `kd_descent` and `strictSource_unique_state`, with hypotheses
`(hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i) (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k)`
`(hws : ∀ k ∈ ws, act k)`. They rest on `pull_last`, `normalize_strict`, `St.mut_mut`, `St.excess_mut`,
`Good.run` and `StrictPath.append_iff`.

Kit, Part 2 (about 140 lines):

* `mulVec_updateRow_single`, `eq_zero_of_adjugate_ne_zero` and `ker_line` (generic `[CommRing R] [IsDomain R]`).
* `adjugate_of_involutive`, and `adjugate_gmutate : adjugate (gmutate k B) = Fmat k B * adjugate B * (Fmat k B)ᵀ`.
* `map_mulVec_cast`, `adjugate_map_cast` (via `RingHom.map_adjugate`), `kerDimOne_of_adjugate`, and
  `adjugate_ne_zero_of_kerDimOne` (gives `∃ i, adjugate B i i ≠ 0`; uses `Matrix.exists_mulVec_eq_zero_iff`,
  `finrank_eq_one_iff_of_nonzero'`, `LinearMap.finrank_le_finrank_of_injective` and
  `Submodule.one_le_finrank_iff`).

Kit, Part 3 (about 90 lines): all of §5.3 with `CSt.toSt_ofSt`, `toSt_cdescend`, `detN_eq`, `adjEntry_eq` and
`ofVec_matOf`.

---------------------------------------------------------------------------------------------------------

## 6. Milestones

Run at most two at a time. The dependencies are K1 ∥ K2, then K3 (needs K1), then K4 (needs K1–K3). K5 can run
any time after K3.

### K1 — `KDesc/Descent.lean` (about 400 lines; low risk)
Goal: §5.4 K1 statements plus the support lemmas used by K4. Steps:

1. Move kit Part 1 here.
2. Add `IsStrictSource.good`, `.nonneg`, `.sinc`, the `allAct` wrappers, `descent_theorem` and `run_ge`
   (`NonDecPath.v_le_run` on the strict normal form) and `strictSource_unique_state'`.
3. **Scaling:** `budget_smul`, `transport_smul`, `St.mut_smul`, `St.run_smul`, `isDesc_smul_iff (hc : 0 < c)`,
   `descPath_smul_iff`, `noDesc_smul_iff`, `firstDesc_smul`, `isStrictSource_smul_iff (hc : 0 < c)`,
   `St.smul_injective_v (hc : c ≠ 0)`.
4. **Reversal:** `St.run_reverse : Good act s → (∀ k ∈ ks, act k) → (s.run ks).run ks.reverse = s`.
5. **Σ-bound:** `sum_mut : ∑ i, (s.mut k).v i = ∑ i, s.v i + (budget s.B s.v k − 2 * s.v k)` (via
   `Finset.sum_update_of_mem`), then `DescPath.length_add_sum_le : DescPath act ds s →
   (ds.length : ℤ) + ∑ i, (s.run ds).v i ≤ ∑ i, s.v i`, and `StrictPath.length_add_sum_le` (the reverse
   inequality, for A(5)).
6. **Relabelling:** `budget_relabel`, `mulVec_relabel`, `isStrictSource_relabel_iff`, `isSkew_relabel`,
   `allEven_relabel`.

Barriers: none known. `Finset.sum_update_of_mem` and `Equiv.sum_comp` exist in the pinned Mathlib.

### K2 — `KDesc/Kernel.lean` (about 280 lines; low risk)
Goal: kernel facts over ℤ. Steps:

1. Move kit Part 2 here.
2. Add `det_eq_zero_of_mulVec (hv : B *ᵥ v = 0) (hv0 : v ≠ 0) : B.det = 0` (`exists_mulVec_eq_zero_iff`,
   ℤ is a domain).
3. Add `adjugate_gmutate_ne_zero_iff (hB : IsSkew B) : adjugate (mutate k B) ≠ 0 ↔ adjugate B ≠ 0` (multiply
   by `Fmat`, using `Fmat_mul_self` and its transpose), and
   `adjugate_mutateSeq_ne_zero_iff (hB : IsSkew B) (ks)` by induction with `mutate_isSkew`.
4. Add `adjugate_relabel` (from `adjugate_submatrix_equiv_self`) and `adjugate_relabel_ne_zero_iff`.
5. Add `kerDimOne_iff (hB : IsSkew B) (hv : B *ᵥ v = 0) (hv0 : v ≠ 0) : KerDimOne B ↔ adjugate B ≠ 0`.
6. Add `kerDimOne_mutateSeq_iff` and `kerDimOne_relabel_iff`, valid for skew `B` with a nonzero kernel vector
   (via the iff and the adjugate invariance).
7. Add `pos_ker_proportional`: for `adjugate A ≠ 0`, `A *ᵥ u = 0`, `A *ᵥ u' = 0` and `u, u'` positive, there
   exist `a b : ℤ` with `0 < a`, `0 < b` and `a • u = b • u'` (from `ker_line` twice, cancelling `c_j`).

### K3 — `KDesc/Compute.lean` (about 300 lines; low–medium risk)
Goal: the computable layer of §5.3 and its specification. Steps:

1. Move kit Part 3 here.
2. `firstDesc_spec`: `firstDesc s = some k → IsDesc s k` (`List.find?_some`), and
   `firstDesc s = none → NoDesc allAct s` (`List.find?_eq_none`, `List.mem_finRange`).
3. `descend_spec : ∃ ds, DescPath allAct ds s ∧ s.run ds = descend f s ∧ ds.length ≤ f ∧
   (ds.length < f → NoDesc allAct (descend f s))`.
4. `kerCol_spec`:
   - `kerCol B = some c → ∃ i j, adjugate B j i ≠ 0 ∧ ∀ r, c.get r = adjugate B r i`;
   - `kerCol B = none → adjugate B = 0` (core `List.exists_of_findSome?_eq_some`, `List.findSome?_eq_none_iff`).
5. `posKer_sound : posKer B = some p → B *ᵥ p = 0 ∧ (∀ i, 0 < p i) ∧ adjugate B ≠ 0`.
6. `posKer_complete : adjugate B ≠ 0 → B *ᵥ w = 0 → (∀ i, 0 < w i) →
   ∃ p a b, posKer B = some p ∧ 0 < a ∧ 0 < b ∧ a • p = b • w`. Use `det_eq_zero_of_mulVec`, then `ker_line`
   to get `c_j • w = w_j • c`, then sign-coherence by cases on the sign of `c_j`.
7. `kdSource_eq` (unfold through `matOf`/`ofVec_matOf` and `toSt_cdescend`), which reduces `kdSource B` to
   `descend`.

Barrier: the `Option`/`match` unfolding; use `split` and `simp only [kdSourceV, ofVec_matOf]`.

### K4 — `KDesc/Main.lean` (about 450 lines; medium risk: most of the new glue)
Goal: §5.4 K4 statements, following §2.3 (matrix level) and §2.6 (soundness and completeness) step by step.

1. `inKD_normal_form` (§2.5).
2. `strictSource_unique`.
3. `kdSource_sound`, using `descend_spec`, `St.run_reverse`, `run_mulVec` and `run_B`, plus
   `adjugate_mutateSeq_ne_zero_iff` and `kerDimOne_of_adjugate`.
4. `kdSource_complete`, also proving that the returned matrix is the normal-form source.
5. `kdMem_iff`, `kdDecide_iff`, `kdDecide_iff_of_mem`, `inKD_iff`, and `InKD.of_mutEquiv` (closure).

Barriers to watch:

* `n = 0`. `KerDimOne (B : Mat 0)` is false, since the finrank of `Fin 0 → ℚ` is 0; handle it first.
* The fuel inequality `ds.length < (∑ p).toNat`, which uses `Int.toNat` lemmas.
* Bookkeeping between `mutateSeq` and `St.run` (`St.run_B`).

### K5 — `KDesc/Examples.lean` and `Tests/` (about 100 lines; low risk)
Contents:

* `not_unique_dim2` (kit).
* A rank-3 example: `(2a,2c,2b) = (4,4,4)` is a strict source, checked against BBH.
* `#eval` regression tests that must stay under a few seconds, so that nobody reintroduces closure blowup
  (§8): `kdSource T7 == some B7`, `kdDecide (relabel (Equiv.swap 0 3) T7) B7`,
  `kdSource (mutateSeq [0,3,1,5,2,6,4,0,2] B7) == some B7`, and `kdMem S4 = false`.
* The `#print axioms` lines.

**Total core: about 1.5k lines**, of which about 330 already exist in the kit.

### Optional extensions (each one agent)

* **K6 (C1) gcd form**, about 250 lines.
  - Define `vgcd v` (a fold of `Int.gcd`) and `primKer B` (`posKer B` divided by its gcd).
  - Prove `transport_dvd_iff` (`d ∣` all coordinates is invariant) and hence `vgcd_run`.
  - Prove `transported_eq : IsStrictSource S v → KerDimOne S → ((⟨S,v⟩ : St _).run ws).v = (vgcd v : ℤ) • p`,
    where `primKer (...).B = some p`.
  - Worth it: (C) as stated in the NOTE.
* **K7 frozen rows**, about 500 lines. Index type `Fin n ⊕ Fin m`, or `Fin (n+m)` with `act i := i < n`.
  - Part 1 already handles general `act`.
  - The class: the active block is a strict source with `KerDimOne` of the active principal submatrix, and
    the frozen rows are arbitrary.
  - Equivalence: active words, and permutations preserving `act`.
  - Kernel of the active block via `submatrix` and `gmutate_submatrix` (T7 in GMat).
  - This gives the decidable counterpart of Tang's setting (one-dimensional active kernel). **Recommended:**
    it is the most interesting extension.
* **K8 graded-seed equivalence for any kernel dimension**, about 250 lines. Decide
  `∃ ws π, (B,v)·ws = π·(B',v')` when `(B,v)` lies in a strict-source orbit: descend both states and compare up
  to relabelling. This uses only Part 1, scaling and relabelling.
* **K9 performance**, 150–600 lines.
  - (a) Replace `detN` (`n!`) by a fraction-free Bareiss determinant, with `bareiss_eq : = det`. This is
    risky, about 500 lines.
  - (b) Cheaper: find a candidate kernel vector by unverified Gaussian elimination, accept it only after the
    exact checks `B *ᵥ p = 0` and `p > 0`, and fall back to `posKer` otherwise. For `KerDimOne` at the source,
    use a single cofactor `adj(B)_{ii}` with `p_i ≠ 0` (bridge, §2.4). Completeness is unaffected.
  - (c) Faster permutation comparison via canonical forms (unverified search + verified check
    `relabel π S' = S`).
* **K10** "even" → "all entries divisible by a fixed `d ≥ 2`", about 100 lines (only `crit_pair` and
  `Good.even` change).

---------------------------------------------------------------------------------------------------------

## 7. Risks

1. **Performance pitfalls (real, found while probing).**
   - Mathlib's `Matrix.det` under `#eval` is unusable at `n = 7`: it enumerates permutations and signs.
     Use `detN`.
   - A matrix or vector built by `gmutate`/`transport` is a closure over its predecessor. After `L` steps,
     one entry costs about `3^L` evaluations, and the adjugate multiplies this further.
   - "Memo" helpers returning `Mat n` do not help: Lean eta-expands function-typed definitions, so the
     array is rebuilt on every access. Verified: a memoized Laplace was *slower*.
   - Fix: keep the loop state as `Vector` data (`CSt`), re-materialize after every step (`CSt.ofSt` is a
     strict argument), and materialize the input (`kdSource B := kdSourceV (matOf B)`).
   - Measured: `kdSource` on the 7×7 `T7` with 10-digit entries (`L = 9`) and the full `kdDecide` run in
     about 1 s in the interpreter.
   - Agents must not "simplify" these definitions. The K5 regression tests guard this.
2. **Index conventions.** `Matrix.adjugate_apply : adjugate A i j = det (A.updateRow j (Pi.single i 1))`, so the
   `i`-th column is `fun r => adjugate B r i`, and `adjugate B j i` is the cofactor with row `i` replaced by
   `e_j`. Keep `ker_line`'s orientation.
3. **`KerDimOne` sits on the source in `InKD`.** The bridge plus adjugate invariance give `inKD_iff`, so the
   choice is harmless. If the ℚ-finrank API fights back, the fallback is to state the class with
   `adjugate S ≠ 0` and keep the bridge as a separate theorem (both directions are already proved).
4. **`decide` in proofs.** `∃ π : Perm (Fin n)` by `decide` is fine at `n = 4` (`not_unique_dim2` about 10 s);
   do not use it in general proofs.
5. **Mathlib names.** All names in this document were checked on the pinned Mathlib (`2f9133ab…`, Lean
   v4.30.0-rc2), including `push_neg`, which is deprecated in favour of `push Not`.
6. **Novelty.** Hindmarch 2026 is unchecked (§4).

---------------------------------------------------------------------------------------------------------

## 8. Probe and experiment index (`lean/scratch-K/`)

* `KDescKit.lean` — the starter kit (compiles; std axioms; tests at the end).
* `Probe2.lean` — early statement check (definitions and theorem statements typecheck with `sorry`).
* `Probe20.lean`, `Probe21.lean` — timing and the final-form computable layer.
* `Probe22.lean`, `Probe23.lean` — Lemma K, `adjugate_gmutate`, the bridge.
* `Probe24.lean` — Theorem A and B (state level).
* `Probe3–19` — performance diagnosis (closure blowup, Mathlib `det`, eta-expanded memo).
* `exp1.py` – `exp4.py` — numerics (§3). `gen7.py` — the 7×7 test instance.

---------------------------------------------------------------------------------------------------------

## K7. Frozen rows (design, 2026-11-30; implemented in `lean/QuiverMutation/KDesc/Frozen.lean`)

**Setting.** `XMat n m := Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ`, with `n` mutable indices `Sum.inl i`
and `m` frozen indices `Sum.inr f`. This is a full square matrix, as in Tang (`Tang/MainComp.lean`,
`I6 = Act ⊕ Fr`).

* The frozen rows/columns (`b_{f,i}`, `b_{i,f}`) and the frozen–frozen block (`b_{f,g}`) are part of the
  data.
* Only active mutations `gmutate (Sum.inl k)` are allowed. They change every block, including the
  frozen–frozen entries, by `corr(b_{f,k}, b_{k,g})`.
* `actBlock B := B.submatrix Sum.inl Sum.inl : Mat n`. By `gmutate_submatrix` (GMat T7),
  `actBlock (gmutate (inl k) B) = mutate k (actBlock B)`, so the active block evolves on its own and the
  frozen rows ride along.

**Equivalence.** The main notion is Tang's `MutEquivFix`, with frozen indices fixed pointwise:
```lean
def MutEquivFr (B B' : XMat n m) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
    gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'
```
The variant `MutEquivFrS` allows the frozen indices to be permuted among themselves: it uses `π.sumCongr σ`
with `σ : Equiv.Perm (Fin m)`. Both notions compare the **whole** matrix: active block, frozen rows and
frozen–frozen block.

**Class.** `InKDFr B :⇔ ∃ S v, GIsSkew S ∧ IsStrictSource (actBlock S) v ∧ KerDimOne (actBlock S) ∧
MutEquivFr S B`. In words: the active block of the source is a strict source with a one-dimensional kernel,
and the frozen rows and the frozen–frozen block are arbitrary integers (skew overall).

The vector lives on the active indices only. On the extended state it is `Sum.elim v 0`, which is Tang's
`frz` convention, and it is transported by the active block alone.

**Procedure.**
```lean
def kdSourceFr (B : XMat n m) : Option (XMat n m)
```
1. Store `B` as data (via `finSumFinEquiv`).
2. Check `GIsSkew B`, `IsSkew (actBlock B)` and `AllEven (actBlock B)`.
3. Compute `p := posKer (actBlock B)`.
4. Run the greedy descent on the active block, applying the same active mutation to the whole stored
   matrix at each step (`xdescend`, fuel `Σp`).
5. Accept iff the final active block with its vector is a strict source; return the whole final matrix.

`kdDecideFr B B'` compares the two sources with `∃ π, grelabel (π.sumCongr 1) S' = S` (brute force over
`n!`). `kdDecideFrS` compares with `∃ π σ, grelabel (π.sumCongr σ) S' = S` (brute force over `n!·m!`).

**Theorems** (all unconditional):
```lean
theorem kdMemFr_iff (B : XMat n m) : kdMemFr B = true ↔ InKDFr B
theorem kdDecideFr_iff (B B' : XMat n m) : kdDecideFr B B' = true ↔ InKDFr B ∧ MutEquivFr B B'
theorem kdDecideFrS_iff (B B' : XMat n m) : kdDecideFrS B B' = true ↔ InKDFr B ∧ MutEquivFrS B B'
theorem strictSourceFr_unique (hS : GIsSkew S) (hv : IsStrictSource (actBlock S) v)
    (hk : KerDimOne (actBlock S)) (hS' : GIsSkew S') (hv' : IsStrictSource (actBlock S') v')
    (h : MutEquivFr S S') : ∃ π : Equiv.Perm (Fin n), grelabel (π.sumCongr 1) S' = S
```

**Proof plan.**

* **Matrix part of soundness.** Mutation is an involution on every matrix (`gmutate_gmutate`), so
  `gmutateSeq (ds.map inl).reverse S = B`, and `MutEquivFr S B` holds with `π = 1`.
* **Active part.** `kdSourceFr B = some S` implies `kdSource (actBlock B) = some (actBlock S)`, with
  `S = gmutateSeq ((descWord f ⟨actBlock B, p⟩).map inl) B`. So K4's soundness and completeness apply to the
  active block.
* **Uniqueness needs the full extended state.** K4's matrix-level theorem only identifies the active blocks.
  1. As in K4, get positive integers `a, b` with `a • w = b • (v' ∘ π)` on the active block.
  2. Apply the general-`act` Theorem B (`strictSource_unique_state`, active set `Sum.isLeft`) to the extended
     state `⟨S, Sum.elim (a • v) 0⟩`.
  3. Its run along `ws.map inl` is `⟨T, Sum.elim (b • (v' ∘ π)) 0⟩`, a strict extended state. Hence it equals
     the source, so `T = S` **including frozen rows and the frozen–frozen block**.
* **Bridge lemmas** (extended ↔ active): budget, kernel rows, transport, `St.mut`, `St.run`, `Good`, `SInc`
  for `⟨B, Sum.elim v 0⟩`.
* **Variant `σ`.** Put `S'' := grelabel (1.sumCongr σ) S'`. Its active block is that of `S'`, and
  `(π.sumCongr 1).trans (1.sumCongr σ) = π.sumCongr σ`. So `MutEquivFrS S S'` reduces to `MutEquivFr S S''`.

**Consequence.** Mutation equivalence of ice quivers (frozen vertices fixed, or permuted among themselves)
is decidable when the mutable part lies in 𝒦, i.e. is in the class of a strict source with a one-dimensional
kernel. This is the decidable counterpart of Tang's construction: there, the active kernel is
multi-dimensional, and the transported vector is not determined by the matrix.

**Implementation notes (K7 done, 2026-11-30).**

* `Frozen.lean` (550 lines) and `FrozenTests.lean` (69 lines) build with standard axioms only.
* The pair "`GIsSkew S` and the active block is a strict source" is packaged as
  `structure IsStrictSourceFr S v`. `strictSourceFr_unique` takes this structure, not the separate
  hypotheses shown above.
* Extra exports:
  - `MutEquivFr.refl/symm/trans`, `InKDFr.of_mutEquivFr`, `inKDFr_normal_form`;
  - the `σ` machinery (`frz σ`, `mutEquivFrS_iff : MutEquivFrS B B' ↔ ∃ σ, MutEquivFr B (frz σ B')`);
  - the specifications `xdescend_spec` and `kdSourceFr_eq_some`.
* Tests (`#guard`):
  - an `X : XMat 3 2` with frozen rows and a frozen–frozen entry;
  - a variant `X'` that differs only in the frozen–frozen entry and is correctly rejected as inequivalent;
  - a frozen-swapped variant `X''` that is `MutEquivFrS`- but not `MutEquivFr`-equivalent;
  - a Markov active block, rejected;
  - a 7+2 example.
* Measured times: about 6.4 s for `kdSourceFr` on the 7+2 example (including materializing a 9-letter
  closure input) and 8.4 s for `kdDecideFr`.
