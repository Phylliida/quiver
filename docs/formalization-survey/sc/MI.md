# SC: precise statements and proofs for the algebraic route (reference for the Lean files)

Notation. `N = ℤⁿ`, skew form `ω`. A *seed* is a basis `s = (e_1..e_n)`; `N⁺_s = ℕ`-span minus 0; `deg_s` = sum of
`s`-coordinates; `B_s = (ω(e_i,e_j))`. `μ_k s = s'`: `e'_k = −e_k`, `e'_i = e_i + [α_i]_+ e_k`, `α(n) := ω(e_k,n)`,
`α_i := α(e_i)`; then `B_{s'} = μ_k(B_s)` (FZ rule; checked by cases on the sign of `b_ik`).

## A. The group (Lean model, seed coordinates)
In `s`-coordinates everything depends only on `B = B_s`: `A := ℚ[[y_1..y_n]]`, Euler derivations `δ_i(y^a) = a_i y^a`,
`{F,G} = Σ_{ij} B_ij δ_iF δ_jG`, `E_m F = Σ_i m_i δ_i F` (`m ∈ ℤⁿ`, the `x`-weights). An element of `G(B)` is a family
`Φ = (Φ_m)_{m∈ℤⁿ}` of ℚ-linear maps `A → A` ("`φ` on `x^m A`") with
1. unipotent: `Φ_m − 1` raises degree (hence is coefficientwise continuous);
2. multiplicative: `Φ_{m+m'}(FG) = Φ_m(F) Φ_{m'}(G)`;
3. `t`-fixing: `Φ_m(y^b F) = y^b Φ_{m+Bb}(F)` (`t^b = y^b x^{−Bb}` is fixed);
4. Poisson (P): with `U_m := Φ_m(1)`: `{U_m,U_{m'}} + E_{m'}(U_m) U_{m'} − U_m E_m(U_{m'}) = 0`.
Group law = pointwise composition (`φ∘φ'` on weight `m` is `Φ_m∘Φ'_m`), so associativity is free; inverse by the
Neumann series. `G_Σ` (Σ ⊆ ℕⁿ∖0 additively closed): all `U_m − 1` supported in `Σ`. Hamiltonian `h` (no constant
term): `D_{h,m}(F) = {h,F} + E_m(h) F`; `exp D_h ∈ G`.
**Leading parts.** If all `U_m − 1` have degree `≥ d` then `U_m ≡ 1 + w_m`, `w_m = Σ m_i w_i` (2.), and (P) at degree
`d` gives `δ_j w_i = δ_i w_j`, so `w_i = δ_i h_d` for a unique `h_d` homogeneous of degree `d` (`(h_d)_a = (w_i)_a / a_i`
for any `i` with `a_i ≠ 0`). `κ_d(Φ) := h_d`. Then `κ_d` is additive on `G^{≥d}`, `ker κ_d = G^{≥d+1}`,
`[G, G^{≥d}] ⊆ G^{≥d+1}`, `κ_d(exp D_h) = h` (h homogeneous of degree d). Every `Φ ∈ G_Σ` is `exp D_h` for a unique
`h` supported in `Σ` (`log Φ := h`). Same with any additive grading `f ≥ 1` on `Σ` in place of `deg`.

## B. Decompositions, ψ, CSD
* For `z : ℤⁿ → Γ` additive (Γ linearly ordered abelian group), `Σ^{>0}, Σ^{=0}, Σ^{<0}`: every `g ∈ G_Σ` is uniquely
  `g_+ g_0 g_-`. (Order by order with `κ_d`; components of a central element split by index set.)
* `n` primitive: `G_0^{(n)} := G_{Σ^{=0}}` for `z = ω(·,n)`; `G^∥_n := G_{Σ∩ℕn}` central in it.
  `∥(Φ) := (log Φ_m(1))|_{ℚn}` is additive in `Φ ∈ G_0^{(n)}` since `Φ_0(F)|_{ℚn} = F|_{ℚn}` for `F` supported in
  `Σ^{=0} ∪ 0` (iterate `D_h`: the outermost factor `ω(c_1, jn − c_1) = 0`; t-fixing for `y^{jn}`); `G^⊥ := ker ∥`,
  `G_0^{(n)} = G^∥ × G^⊥`. `ψ_n(g) := ∥`-part of `g_0` (decomposition at `ω(·,n)`).
* `ψ : G_Σ → ∏_n G^∥_n` bijective (order by order: `ψ_n(g c) = ψ_n(g)·c|_{ℕn}` for central `c`).
* `Ψ[n]`: `Φ_m(y^a) = y^a (1+y^n)^{ω(n,a)+n·m}`. `g_s := ψ^{-1}(e_i ↦ Ψ[e_i], else 1)`. `W_s(z) := (g_s)_0^z`.
* CT: `I_k := ⊕_{n ∉ ℕe_k}` ideal ⇒ `π_k : G → G^∥_{e_k}` homomorphism; `π_k(g_s) = ψ_{e_k}(g_s) = Ψ[e_k]`;
  `z(e_k) = 0 ⇒ π_k(W_s(z)) = Ψ[e_k]`.

## C. Mutation invariance
Let `Ψ = Ψ[e_k]`, `Ψ' = Ψ[e'_k]`, `S n = n + α(n) e_k` (ω-automorphism, `S e_k = e_k`, `S e_i = e'_i` if `α_i ≥ 0`,
`= e_i` if `α_i ≤ 0`... precisely `e'_i = S e_i` when `α_i ≥ 0` and `e'_i = e_i` when `α_i ≤ 0`).
Levels: `lev(n) = Σ_{i≠k} n_i` (`s`-coordinates) `= Σ_{i≠k} n'_i` (`s'`-coordinates). Classes `n + ℤe_k` have constant
level and constant `α`. `u := y^{e_k}`.

**C1** (`z_0(e_k)=0`, `z_0(e_i)=1`): `g_s = A_s Ψ`, `A_s ∈ G^{(k)}_s := G_{N⁺_s∖ℕe_k}`; `A := Ψ⁻¹ g_s = Ψ⁻¹ A_s Ψ`.
**C2** `ψ_n(A) = ψ_n(g_s)` if `α(n) ≥ 0`; `ψ_n(A_s) = ψ_n(g_s)` if `α(n) ≤ 0` (n primitive, `n ∉ ℕe_k`).
Proof: `g_s = g_+ g_0 g_-` at `ω(·,n)`. `α>0`: `Ψ ∈ G_+`, `A = (Ψ⁻¹g_+) g_0 g_-`. `α=0`: `Ψ ∈ G_0`, normalizes `G_±`,
`A = (Ψ⁻¹g_+Ψ)(Ψ⁻¹g_0) g_-`, and `∥(Ψ⁻¹g_0) = ∥(g_0)` (`e_k ∉ ℚn`). `α<0`: `A_s = g_+ g_0 (g_- Ψ⁻¹)`; `α=0` for `A_s`:
`A_s = g_+ (g_0Ψ⁻¹)(Ψ g_- Ψ⁻¹)`. All factors lie in `G^{(k)}_s` (they avoid `ℕe_k` or equal `A`-quotients).
**C3 (finiteness)** `log A` and `log A_s` have finitely many monomials in each level. Induction on the level `d`:
assume true below `d`. Write `x = log A`. The level-`d` part of `ψ_n(exp x)` equals `x_d|_{ℕn}` plus an expression in
`x_{<d}` that is finite (finite sums/brackets/projections of finite sums). `α ≥ 0` classes: `x_d|_{class}` finite
by C2. `α < 0` classes: `log A_s = Ad_Ψ x`, and `Ad_Ψ` acts levelwise by `y^n ↦ y^n (1+u)^{α(n)}` (Ψ is Poisson and
fixes `u`), so `(Ad_Ψ x)_{<d}` finite by induction and `(Ad_Ψ x)_d|_{class} =: P` finite by C2; then
`x_d|_{class} = P (1+u)^{|α|}` finite. Finally `(Ad_Ψ x)_d` is finite on `α ≥ 0` classes (polynomial factor).
**C4** Same for `s'` (power series in `u⁻¹ = y^{e'_k}`): `Y := Ψ'⁻¹ g_{s'}`, `Y' := g_{s'} Ψ'⁻¹ = Ψ' Y Ψ'⁻¹`, with
`ψ_n(Y) = ψ'_n(g_{s'})` for `α(n) ≤ 0` and `ψ_n(Y') = ψ'_n(g_{s'})` for `α(n) ≥ 0`.
**C5 (U)** `log A_s = log Y` (equal functions on `N`, finite per level, so supported in `N⁺_s ∩ N⁺_{s'}`).
Induction on levels; assume equality below `d`, so the lower parts lie in the common subgroup `G_∩`
(`N⁺_s ∩ N⁺_{s'}` is finite per level), where decompositions/ψ agree for `G_s` and `G_{s'}` (relabeling to
`s'`-coordinates is a ring isomorphism on series supported in the common cone, compatible with brackets and weights).
* `α ≤ 0` classes: `ψ_n(A_s) = ψ_n(g_s) = [n = e_i]Ψ[e_i]`, `ψ_n(Y) = [n = e'_i]Ψ[e'_i]`, equal since `e'_i = e_i`
  when `α_i ≤ 0`; so `(log A_s)_d = (log Y)_d` there.
* `α > 0` classes: `X' := Ŝ A` (`log X' = Ŝ Ad_{Ψ⁻¹} log A_s`), `Y' = Ad_{Ψ'} Y`. `ψ_n(X') = Ŝ ψ_{S⁻¹n}(g_s)` and
  `ψ_n(Y') = ψ'_n(g_{s'})` agree for `α(n) ≥ 0` (`S e_i = e'_i` when `α_i ≥ 0`). Lower parts: `(log X')_{<d}` and
  `(log Y')_{<d}` are the `u`- and `u⁻¹`-expansions of the same rational function and both finite (C3, C4), hence
  equal. So `(log X')_d = (log Y')_d` on `α>0` classes; on a class, `Ŝ Ad_{Ψ⁻¹}` and `Ad_{Ψ'}` multiply by
  `u^α (1+u)^{−α}` (expanded in `u`, resp. `u⁻¹`): with `P` the common finite value, `(log A_s)_d u^α = P (1+u)^α =
  (log Y)_d u^α` as Laurent polynomials.
**C6 (W-transport)** `z(e_k) < 0`: `W_s(z) = (A_s)_0^z` (Ψ in the − factor) and `W_{s'}(z) = Y_0^z` (Ψ' in the +
factor), so `log W_s(z) = log W_{s'}(z)`. `z(e_k) > 0`: `W_s(z) = A_0^z`, `W_{s'}(z) = Y'_0{}^z`, `Y' = Ŝ A` (C5 + the
expansion argument), so `W_{s'}(z) = Ŝ W_s(z∘S)`. With `T_k z := z` (`z(e_k) ≤ 0`), `z∘S⁻¹` (`z(e_k) ≥ 0`):
`W_{s'}(T_k z) ≠ 1 ⇔ W_s(z) ≠ 1` and `T_k` maps `z` general in `c^⊥` to `T_k z` general in `(L^{-T}c)^⊥` (L the
linear branch).

## D. Facet induction
`H(d)`: sign-coherence of `C^{R}_q` for all skew `R` and `|q| ≤ d`. `Q(R,q)`: for each `i`,
`z_i := Σ_{j≠i} γ_j g_j` (`g_j` = column `j` of `G^R_q`, `γ_j` = the standard basis of `Γ = Lex(Fin n → ℤ)`, all
positive and ℤ-independent) satisfies: `z_i(c) = 0 ⇒ c ∈ ℚ c_i` for `c ∈ ℤⁿ`, and `W_R(z_i) ≠ 1`.
* `Q(R,q) ⇒` column `i` of `C^R_q` is in `±ℕⁿ`: `W_R(z_i) ∈ G_{Σ^{=0}}` with `Σ^{=0} ⊆ ℚc_i ∩ ℕⁿ∖0`, nonempty.
* `Q(R,[])`: `z_i = Σ_{j≠i} γ_j e_j^*`, CT.
* `Q(R,q) ∧ H(d) ⇒ Q(μ_k R, k::q)` (`|q| = d`): row `k` of `G^R_q` has a sign `ε` (FZ IV 6.13 at length `d`), so
  `T_k = L_ε` on all `g_j`, `G^{μ_kR}_{k::q} = L_ε G^R_q` (NZ initial-seed mutation, length `d`), duality
  `Gᵀ C = I` at length `d+1` identifies the new `c_i` with `L_ε^{-T} c_i`; C6 transports `W ≠ 1`.
