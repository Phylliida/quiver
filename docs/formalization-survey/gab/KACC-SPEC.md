# Kac's theorem, part (c): prior-art search and spec (coordinator, 2026-12-11)

## 1. The statement

Kac (Invent. Math. 56 (1980), Thm 1/2; Invent. Math. 1983), over an algebraically closed field K, Q loop-free,
α a positive **imaginary** root, q(α) = Σ α_i² − Σ_{arrows i→j} α_i α_j the Tits form:

> the isomorphism classes of indecomposable representations of dimension α depend on exactly **1 − q(α)**
> parameters.

"Number of parameters" (Kac; Reineke arXiv:0802.2147 §; Losev, Lecture 16): Rep_α = K^R, R = Σ_{a:i→j} α_i α_j,
G_α = ∏ GL_{α_i}, Ind_α ⊆ Rep_α the (constructible) set of indecomposables, Ind_α^{(s)} = points whose orbit has
dimension s, and p(α) = max_s (dim Ind_α^{(s)} − s).

Simplification for quivers: Stab(V) = Aut(V) is open dense in the vector space End(V), so the orbit dimension is
Σα_i² − dim_K End(V). Hence

  p(α) = max_d ( dim {V ∈ Ind_α : dim End(V) = d} + d ) − Σ α_i².

The **only** genuinely geometric notion is the dimension of a constructible subset of affine space K^R.

Example (sanity check): 3-Kronecker, α = (1,1): q(α) = 1 + 1 − 3 = −1, so 1 − q(α) = 2. Indecomposables are
nonzero (a,b,c) up to scalars: a P², 2 parameters. Over F_q: q² + q + 1 classes.

## 2. Prior art (web search 2026-12-11; not exhaustive — private repos / Zulip DMs not searchable)

- **Kac's theorem (any part) and Gabriel's theorem: no formalization found** in Lean, Mathlib, Isabelle/AFP or
  Coq. Mathlib has only the combinatorial `Quiver`. Our `Kac.kac_theorem` (parts (a)+(b), every algebraically
  closed field) and `Gabriel.gabriel` appear to be the first.
- **Lang–Weil: not formalized anywhere found.** AxiomMath/Weil (github.com/AxiomMath/Weil; Lean v4.34.0-rc2,
  ~980 modules on Mathlib + their Stacks Project formalization, standard axioms) proves the Weil conjectures for
  smooth proper varieties; Lang–Weil for singular/affine varieties or constructible sets is not stated there. Its
  toolchain is far ahead of ours (4.30.0-rc2).
- **Mathlib infrastructure that helps:** `MvPolynomial.ringKrullDim_of_isNoetherianRing` (dim K[x₁..x_n] = n),
  Chevalley's theorem (constructible images; ring version `RingTheory/Spectrum/Prime/Chevalley`, scheme version
  `Scheme.Hom.isConstructible_image`). No fibre-dimension theorem for constructible sets was found.
- Related but different: Kac's conjecture on the constant term of a_α(q) (Hausel; Hausel–Letellier–Rodriguez-
  Villegas) — not part (c).

## 3. What we already have (lean/QuiverMutation/Kac/, ~5.9k lines)

Counting over F_q is already the engine of our (a)+(b):
- `card_indCl_eq`, `fixCount_orientation` (Count.lean): counts of Frobenius-fixed indecomposable classes over
  \bar F_p, orientation independence;
- `phiN_reflect` (Reflect.lean): invariance under admissible reflections;
- `card_nonbrick_le` (BrickCount.lean): non-bricks in Rep_β(F_q) ≤ C(β) q^{R−1} for primitive β in the
  fundamental set K;
- `lang`, `descent` (Lang.lean), Noether–Deuring (`iso_of_ext`), first-order transfer (`Transfer.lean`).

## 4. Routes

**(A) Counting form — recommended first.** For α a positive imaginary root there is C ≥ 1 with

  C⁻¹ q^{1−q(α)} ≤ A_α(q) ≤ C q^{1−q(α)}  for all q = p^r (r ≥ r₀),

where A_α(q) = number of absolutely indecomposable iso classes over F_q (equivalently σ_q-fixed indecomposable
classes over \bar F_p of dimension α).
- Reduction to the fundamental set by reflections (counts and q(α) are W-invariant).
- Lower bound on K: bricks have stabilizer = scalars, so #brick classes = #bricks·(q−1)/|GL_α(F_q)|, and
  `card_nonbrick_le` shows bricks are almost all of Rep_β.
- Upper bound: needs Kac's stratification of indecomposables by endomorphism type (Kac 1983 §1; Crawley-Boevey
  lectures; Kirillov, *Quiver Representations and Quiver Varieties*, App. A) — the part not yet written for us,
  including non-primitive α ∈ K and affine (isotropic) support where (γ, α−γ) ≤ −1 fails.
- Name it honestly: "Kac (c), counting form". Estimate **5–10k lines** on top of Kac/.
- Extension (A+): polynomiality a_α(q) ∈ ℤ[q] of degree 1 − q(α) (Kac 1983) — another **10–20k**, via counting by
  types (or Hua's formula).

**(B) Geometric form (faithful (c)).** (A) plus a bridge "dim X = d ⇔ #X(F_q) ≍ q^d" for constructible X ⊆ affine
space over \bar F_p, plus transfer to every algebraically closed K.
- Upper half: Noether normalization / Schwartz–Zippel-type degree counting (elementary).
- Lower half: a weak Lang–Weil — an absolutely irreducible component defined over F_q has ≥ c q^d points for large
  q. Lang–Weil's own proof reduces to curves + Weil's RH for curves (Stepanov–Bombieri is elementary).
- Transfer: dimension of constructible sets is uniformly definable in ACF; reuse the Lefschetz transfer of
  `Kac/Transfer.lean`.
- Needs a dimension theory of constructible subsets of K^R (Krull dim of the closure, behaviour under
  projections/fibres), mostly absent from Mathlib.
- Estimate **20–50k lines**, weeks; largest risk is the dimension/fibre theory and weak Lang–Weil.

**(C) Characteristic 0 via Crawley-Boevey's moment map** — symplectic reduction and quiver varieties; not easier.

## 5. Proposed first step (if approved)

A proof agent writes `docs/formalization-survey/gab/KACC-PROOF.md`: a complete, self-contained proof of (A)
(both bounds, all imaginary α including non-primitive and isotropic ones) matched to the existing Kac/ lemmas,
plus a counting script over F_2, F_3, F_4 for small quivers (Kronecker m = 3, 4; 3-subspace; small wild trees)
checking the exponent 1 − q(α). Then the Lean formalization of (A) in `lean/QuiverMutation/KacC/`. Decide on (B)
after (A).
