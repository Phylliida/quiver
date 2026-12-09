# POS: written proof of CSD positivity (GHKK Thm 1.13, skew case), algebraic form — reference for the Lean files

Setting of SignCoh (seed coordinates). `B ∈ Mat k` skew, `S = ℕᵏ∖0`, `G = G B S`. Degrees `tdeg`. "mod `d`" =
modulo `G^{>d}` / ignoring exponents of `tdeg > d`. Functionals `z : Fin k → ℝ`, `z(a) = Σ a_i z_i`.
`Li_v := Σ_{j≥1} (-1)^{j+1} y^{jv}/j²`, `Ψ[v]^c := expG(c·Li_v)` (any `v ∈ S`, `c ∈ ℚ`).
**Pos(W, n)** (`n` primitive): `W = ∏_{t≥1} Ψ[tn]^{c_t/t}` with all `c_t ∈ ℕ` (mod `d`: for `tdeg(tn) ≤ d`).
**Positive data** `Θ = Σ_a Σ_t (c_{a,t}/t)·Li_{t e_a}` (`c ∈ ℕ`), `g(B,Θ) := ThetaD⁻¹(Θ)`; `csd hB = g(B, Σ_a Li_{e_a})`.
`p_n := zfun B n` (`p_n(a) = ω(a,n)`). `z` **generic on `n^⊥`**: `z(n) = 0` and `z(c) = 0 ⇒ c ∈ ℚn` (`c ∈ ℤᵏ`).
`W(z) := g_0^z`. If `z` generic on `n^⊥` then `W(z) ∈ G_{ray n}`.

## A. Lemmas
**A1 (sign patterns).** If `z, z'` have the same sign on every `a ∈ S`, `tdeg a ≤ d`, then `g_•^z ≡ g_•^{z'}` mod `d`
(`• ∈ {+,0,−}`); `decomp_unique_mod`.
**A2 (lex).** For `z, q` there is `ε₀ > 0` with: for `0 < ε < ε₀`, the decomposition of `g` at `z + εq` is mod `d`
the iterated one: `g_±^{z+εq} = g_±^z (g_0^z)_±^q` resp. `(g_0^z)_±^q g_±^z` (order as in the product
`g = g_+ g_0 g_-`), `g_0^{z+εq} ≡ (g_0^z)_0^q`. Proof: sign of `(z+εq)(a)` = lex sign of `(z(a), q(a))` for the
finitely many `a`; uniqueness of decomposition.
**A3 (ψ at infinity).** `z` generic on `n^⊥` ⇒ for `t ≫ 0`, `W(z + t p_n) ≡ ψ_n(g)`. Proof: A2 with roles swapped
(`z + t p_n = t(p_n + z/t)`), `(g_0^{p_n})_0^z ∈ G_{ray}`, the `±` parts have `∥ = 0` (`parT_eq_zero`), so the zero
part equals the `∥`-component, i.e. `psiR`.
**A4 (joints).** `z` generic on `n^⊥`, `z_t := z + t p_n`. Critical `t` (some `a ∈ S`, `tdeg a ≤ d`, `a ∉ ℚn`,
`z_t(a) = 0`) are finitely many; for such `t_c`, `L := {c ∈ ℤᵏ : z_{t_c}(c) = 0}` has rank 2, contains `n` and some `a`
with `ω(a,n) ≠ 0` (so `ω|_L` is nondegenerate). Proof: `c, c'` in `L` with `n, c, c'` independent give
`z(ω(c',n)c − ω(c,n)c') = 0`. The set of `t` for which `z_t` is not generic on `n^⊥` is countable.
`J := g_0^{z_{t_c}} ∈ G_{S∩L}`; by A2 `W(z_{t_c ± ε}) ≡ J_0^{±p_n}`, and `J_0^{p_n} = psiR_n(J)` (rank 2).
**A5 (incoming walls of J).** For `v ∈ S∩L` primitive, `ψ_v(J) ≡ W(z_{t_c} + ε p_v)` with `z_{t_c} + εp_v` generic on
`v^⊥` (A2 + A3-argument inside `J`; genericity: `ω(·,v)|_L` vanishes exactly on `ℚv`). For `v ∉ L`, `ψ_v(J) = 1`.
**A6 (truncation).** If `ψ`-data of `g, g'` agree mod `d` at `n` and mod `d−1` elsewhere, then `g_0^{−p_n} ≡ g'_0^{−p_n}`
on `ray n` mod `d`. (`c := g'^{-1}g ∈ G^{≥d}` central mod `d`, its `ray n`-part is trivial, `c_0^{−p_n} = 1`.)
**A7 (change of monoid).** `π : ℕʲ → ℕᵏ`, `u_a ↦ v_a ≠ 0`, `B''_{ab} := ω(v_a, v_b)`. `π_*F := subst (y_a ↦ y^{v_a}) F`
(ring hom), `π_*(φ) := expG_B(π_*(logG φ))`. (i) `ham_B(π_*h, m) ∘ π_* = π_* ∘ ham_{B''}(h, m∘π)`; (ii) hence
`expG_B(π_*h)_m ∘ π_* = π_* ∘ expG_{B''}(h)_{m∘π}`; (iii) `π_*` is a homomorphism (`IsGElt.ext`, `U_m = Φ_m(π_* 1)`);
(iv) `π_*(G_{T}) ⊆ G_{πT}`, so `π_*(g_•^{z∘π}) = (π_* g)_•^z`; (v) `π_* Ψ''[x]^c = Ψ[πx]^c`; Pos is preserved.
**A8 (abelian zero parts).** If `ω` vanishes on `T` (additively closed) and `h ∈ G_T`, then `h = ∏_{rays r ⊆ T}
exp(logG h|_r)` (commuting factors) and `exp(logG h|_r) = parallel part = (h)_0^q` for `q` generic on `r^⊥` inside
`span T`.
**A9 (CM of a joint).** In A4, let `v_1..v_j` be the primitive directions in `S∩L` with `ψ_{v_a}(J) ≠ 1` mod `d`
(finitely many), `ψ_{v_a}(J) = ∏_t Ψ[tv_a]^{c_{a,t}/t}`. With `Θ'' := Σ_a Σ_t (c_{a,t}/t) Li_{t u_a}`:
`J ≡ π_*(g(B'',Θ''))` mod `d`. Proof: `ψ_v(π_* g'') = ∥_v(π_*(g''_0^{ω(π·,v)}))`; the zero set is `π⁻¹(ℚv)` on which
`B''` vanishes; A8 and `ψ''_{n''} = ∥_{n''}(g''_0^{ω(π·,v)})` (same zero set, same sign) give `∏_{πu_a ∈ ℚv}
π_*(ψ''_{u_a}) = ψ_v(J)`; ThetaD-injectivity.
Then `J_0^{−p_n} = π_*(g''^{−p_n∘π}_0) = π_*(∏_{n'' ⊆ π⁻¹(ℚn)} W''(q_{n''}))` (A7(iv), A8, A2), `q_{n''}` generic on
`n''^⊥`.
**A10 (CT for GCSD).** `W(z) = ψ_{e_a}(g)` for `z` generic on `e_a^⊥` (proof of `Wz_eq_PsiK`: `I_a` ideal).
**A11 (restriction).** For `I ⊆ Fin k`, the walls of `g(B,Θ)` at directions in `ℕ^I` equal those of `g(B_I, Θ_I)`
(quotient by the ideal of exponents with support `⊄ I`).

## B. The induction
`Q(d)`: Pos(`W(z)`, n) mod `d` for all `(B, Θ)` positive, `n`, `z` generic on `n^⊥`.
`Q(0)` trivial. Step: fix `(B,Θ,n)`; strong induction on the number `N(z)` of critical `t > 0` of `z`.
`N = 0`: A1+A3: `W(z) ≡ ψ_n(g)` = data or `1`. `N > 0`: `t_c` the smallest critical `t > 0`; `W(z) ≡ J_0^{−p_n}`
(A1, A4). Incoming walls of `J` (A5): at `n`: `W(z_{t_c+ε})` (choose `ε` with `z_{t_c+ε}` generic; `N` smaller) Pos mod `d`;
at `v ≠ n`: Pos mod `d−1` (`Q(d−1)`). Truncate (A6), apply A9: `J_0^{−p_n}` is `π_*` of a product of walls of
`g(B'',Θ'')`. A wall at `n'' = Σ x_a u_a` has `k`-degree `deg(πn'') ≥ Σ x_a = j`-degree, with equality iff every used
`v_a` is a basis vector; since `L` contains at most two basis vectors and `n''` is not a single `u_a` unless it is the
incoming direction, either the `j`-degree is `< d` for all relevant multiples (use `Q(d−1)`), or `n'' ∈
span(u_i, u_j)` with `v_i = e_i, v_j = e_j` (use A11 and `R2(d)`), or `n'' = u_a` (A10: incoming data, Pos).
`R2(d)`: Pos mod `d` for rank-2 `g(B,Θ)` (`B = [[0,b],[−b,0]]`), `Θ` positive on both axes.
* Split (A7, generator `u_{a,t,r}` ↦ `e_a` per factor, data `Li_{t u}/t`): walls of `g` = `π_*` of products of walls
  (A8) of the split `g(B_s, Θ_s)`; for it the degree-1 pairs have single-factor data → `SF`; others `Q(d−1)`.
`SF(t,t',b)`: rank 2, data `Li_{te₁}/t`, `Li_{t'e₂}/t'`, form `b`.
* `ι : f₁ ↦ te₁, f₂ ↦ t'e₂` (A7 with `B_ι = tt'b·B₁`), scaling `σ : G(tt'b B₁) ≅ G(B₁)` (`h ↦ tt'b·h`; faithful on
  weight 0 since `B₁` is nondegenerate), data become `t'b·Li_{f₁}`, `tb·Li_{f₂}` (integers); split again (A7) to
  `K_{t'b,tb}` (all entries `0, ±1`, standard data) whose degree-1 joints are pentagons (PENT): `Q₁(d)`.
* Exponents of `SF`-walls are `≥ 0` rationals; integrality: `E := g(SF)` is the anti-ordered product of its two incoming
  factors (ψ-check), acts on `ℤ[[y]]x^m`; by the line lemma along a segment from `C⁻` to `C⁺` on the outgoing side
  `E` is the ordered product of its walls; peel by degree (INT).
Order: `Q₁(d)` ⇐ `Q(d−1)`+PENT; `SF(d)` ⇐ `Q₁(d)`; `R2(d)` ⇐ `Q(d−1)`+`SF(d)`; `Q(d)` ⇐ `Q(d−1)`+`R2(d)`.

## C. Refinements found while formalizing (2026-12-08)
* **A9 is unconditional**: `ThetaD_B(π_* g) = π_*(ThetaD_{B''} g)` for every `g ∈ G(pullB B v, T)` (Lean
  `ThetaD_pushU`), because `zfun (pullB B v) x = pullZ v (zfun B (π x))` exactly. So `J = π_*(g(B'',Θ''))` follows from
  `ThetaD(J) = π_*(Θ'')` and ThetaD-injectivity; no rank-2 or perpendicularity input is needed for this step.
* **Walk without real analysis**: use the lex functionals `w_t := lex(z + t p_v, p_v) : Fin k → Lex(ℝ × ℤ)`. They are
  truly generic on `v^⊥` for every `t` (zero set `= ker z ∩ ker p_v = ℚv`); their sign pattern is constant on the
  intervals between consecutive critical values and at a critical value `t_c` equals the pattern just above `t_c`.
  `W(z) = W(w_0)` exactly (z generic), `W(w_t) = psiR_v(g)` for `t ≥ max crit` (sign pattern of `lex(p_v, z)`), and
  for `t` just below `t_c`: `W(w_t) = (g_0^{z_{t_c}})_0^{−p_v} = J_0^{−p_v}`, while `W(w_{t_c}) = J_0^{p_v} = ψ_v(J)`.
  Descending induction over the finite list of critical values. Real perturbation (avoid a countable set) is used
  only for the incoming walls of `J` in directions `w ≠ v`: `z_{t_c} + ε p_w` generic on `w^⊥`, same low-degree sign
  pattern as `lex(z_{t_c}, p_w)`.
* A3 is `psiR_eq_of` + `parT_mul`/`parT_eq_zero` (the ray part is central in `G_{Szero(zfun B v)}`).
