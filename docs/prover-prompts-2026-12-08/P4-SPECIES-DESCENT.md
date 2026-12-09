# P4 — Descent for noncrossing families of species (connectivity in Speyer–Thomas, valued case)

## Goal (one statement)
Let `B⁰` be an acyclic, upper-labelled, skew-symmetrizable integer matrix with symmetrizer `d` (`d_i b_ij = −d_j b_ji`,
`d_i ≥ 1`), and let `S` be a k-species realizing it (vertex division rings `F_i` with `[F_i:k] = d_i`, bimodules of the
right dimensions). Prove:

> **Theorem (descent).** Let `V = (V_1,…,V_n)` be a noncrossing family of `S`-representations (each `V_a = (X_a, 0)` or
> `(X_a, −1)`, `X_a` exceptional: `End(X_a)` a division ring, `Ext¹(X_a,X_a) = 0`) whose classes `c_a = ±dim X_a` are real
> roots of the Cartan matrix `A = (2δ_ij − |b⁰_ij|)`. If `V` is not signed-simple (some `c_a ≠ ±e_i`), then there is
> `k ∈ H(V)` with `size(μ_k V) < size(V)`, where `size(V) = Σ_a ‖c_a‖₁` and `μ_k` is noncrossing mutation.

(Any other well-founded potential that strictly decreases at some `k ∈ H` is equally good — the goal is a proved
size-decreasing choice; state the potential used.) This gives connectivity of noncrossing families, the only missing
step of Speyer–Thomas Thm 1.4 ("if" direction) for skew-symmetrizable `B⁰` in our Lean port.

## Definitions (as in the skew-symmetric proof `docs/st-formalization/descent.md` §2, with species changes)
* Euler form `χ(x,y) = xᵀ U y`, `U` upper unitriangular-up-to-diagonal: `U_ii = d_i`, `U_ab = −d_a b⁰_ab` (a < b). So
  `hom_k − ext_k = χ(dim X, dim Y)`. Symmetric form `(x,y) = χ(x,y) + χ(y,x) = xᵀ D A y`; real roots have `(v,v) = 2d(v)`
  with `d(v) ∈ {d_i}`; coroot pairing `⟨v^∨, w⟩ = 2(v,w)/(v,v) ∈ ℤ`; reflection `s_v w = w − ⟨v^∨,w⟩ v`.
* Noncrossing (ST): (NC1) `hom(X,X') = 0` for positive terms; (NC2) `hom(N,N') = 0` for negative terms; (NC3)
  `hom(N,X) = ext(N,X) = 0` for negative `N[−1]`, positive `X`; (EX) the modules form an exceptional sequence in some
  order; (LI) classes form a ℤ-basis.
* Hom-pair: positive `X`, negative `N[−1]`, `hom(X,N) ≠ 0`. `H(V)` = terms in some Hom-pair. Mutation `μ_k` changes
  `c_j ↦ s_{c_k}(c_j)` for `j` in the pass set `J(k)` (descent.md §2 table), negates `c_k`, fixes the rest.

## What is known / barriers
* **Skew-symmetric case (all `d_i = 1`): proved** (descent.md, formalized in Lean `ST/`): the element of `H` of minimal
  total dimension works. Ingredients: Lemma 0 (Hom-pair facts), Lemma 2 (minimal element has no same-sign partner, via
  Happel–Ringel mono-or-epi), Lemma 4 ("no local minimum": no real roots `x ≠ n ≥ 0` with `(x,n) = h ≥ 1`, `x ≤ n`,
  `x ≤ hn − x`, …), Lemma 5, Lemma 6 (no Hom-pair ⇒ signed-simple). In species the Lean port has Lemmas 0/2/6-type
  facts available (Happel–Ringel and Riedtmann–Schofield hold with `End(X)` a division ring).
* **Barrier: Lemma 4 and the min-dimension rule fail for species.** `G₂`: `d = (1,3)`, `B⁰ = [[0,3],[−1,0]]`, `DA =
  [[2,−3],[−3,6]]`. Noncrossing `V = {X = (2,1) positive, N = (3,1) negative}`; `x` short (`(x,x) = 2`), `n` long
  (`(n,n) = 6`), `(x,n) = 3`, `⟨x^∨,n⟩ = 3`, `⟨n^∨,x⟩ = 1`; `H = {X, N}`. Min-dimension picks `X`: `N ↦ s_x(−n) =
  (3,2)`, size 7 → 8. Mutating at `N`: `X ↦ s_{−n}(x) = (−1,0)`, size 7 → 5. Brute force: Lemma-4 counterexamples occur
  only for local coroot pairings `(p,q) = (⟨x^∨,n⟩, ⟨n^∨,x⟩) ∈ {(3,1),(1,3)}` (rank ≤ 3, |b| ≤ 4, d ≤ 3).
* **Numerics** (`docs/formalization-survey/skew/scripts/descent-experiments/`, seeds of rank 2 depth 7, rank 3 depth 5,
  d ∈ {1,2,3}): "some `k ∈ H` decreases size" holds everywhere; neither "min total dimension" nor "min coheight"
  (`Σ_i d_i|c_i| / d(c)`, i.e. length over `End`) works alone (`descent3.py` lists failures of each, e.g. `d = (3,3,1)`);
  their disjunction worked on the data.
* Speyer–Thomas's own proof of connectivity uses Hubery's connectivity of completed tilting complexes and the
  Igusa–Schiffler / ART bijection — too heavy for the port; a descent proof is wanted.
EOF
