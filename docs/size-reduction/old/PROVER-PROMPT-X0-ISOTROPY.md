# Prover prompt: the x₀-isotropy inequality for Coxeter-type row reflections

## Goal
Prove the following theorem (stated in §2) for every m ≥ 3 and every admissible family of normals:

> **Theorem (x₀-isotropy).** For every h ∈ W, write h(x₀) = s_h + f(z_h) with s_h ∈ Sym and z_h ∈ ℚ⁴. Then
> bil(z_h, z_h) ≥ 0, with equality if and only if h ∈ C.

## Why it matters
This is the only missing step in a two-data-row version of our verified quiver reduction. That would save 2 vertices
in every instance: 4m + 2 instead of 4m + 4, so the Collatz quiver goes from 56 to 54 vertices. Membership, adjugate
exclusion, self-freezing and gcd identification for two rows are already checked; only rigidity is open, and it
follows from the theorem above (§4).

## 1. Setting
- **The form.** V = ℤ^{2×2} (four coordinates), with bil(x, y) = x₀₀y₁₁ − x₀₁y₁₀ − x₁₀y₀₁ + x₁₁y₀₀. So
  bil(x, x) = 2 det x, a split form of signature (2, 2).
- **Admissible normals.** v₁, …, v_m ∈ V with:
  - det v_i = 1 and v_i ≡ I (mod 4) entrywise, hence A_ij := bil(v_i, v_j) ≡ 2 (mod 4) and A_ii = 2;
  - v₁, …, v_m span V ⊗ ℚ.

  Typical instances: v_i = ρ(g_i) for distinct words g_i in a free subgroup of Γ(4) ⊂ SL₂(ℤ), so the A_ij are large.
- **The matrix D.** Index set K = {1..m} × {0, 1}; call (i,0) and (i,1) *mates*. D is the symmetric K × K integer
  matrix with:
  - D_{(i,b),(i,b)} = 2 and D_{(i,0),(i,1)} = 0;
  - for i ≠ j, D_{(i,b),(j,c)} = −L_ij + A_ij/2 if b = c, and −L_ij − A_ij/2 if b ≠ c, where
    L_ij = |A_ij|/2 + 4 + 2κ(i,j) and κ(i,j) = m·min(i,j) + max(i,j).

  So every off-block entry is ≤ −4, and the two magnitudes of a block pair differ by |A_ij|.
- **Row reflections** on ℤ^K: r_s(x)_t = x_t − x_s·D_{s,t}, for s ∈ K. W = ⟨r_s : s ∈ K⟩ is abstractly
  ∗_i (ℤ/2)², since mates commute and off-block entries are ≤ −4.
- **Mates and syllables.** τ swaps mates. Sym = {x : x_{(i,0)} = x_{(i,1)} for all i}. The full syllables are
  π_i = r_{(i,0)} r_{(i,1)}, and C = ⟨π₁, …, π_m⟩. C is the centralizer of τ in W, by free-product normal form.
- **Antisymmetric part.** f : V → ℤ^K, f(z)_{(i,b)} = (−1)^b bil(z, v_i). Its image consists of mate-antisymmetric
  vectors.
- **The starting vector.** x₀ := −Σ_s D_{s,·}. Its entries x₀_{(j,c)} = −2 + Σ_{i≠j} 2L_ij don't depend on c, so
  x₀ ∈ Sym.

## 2. Known facts (verified, may be used)
- U := Sym ⊕ f(V ⊗ ℚ) (dimension m + 4) is W-invariant: the antisymmetric part of each row D_{(i,b),·} is
  ±f(v_i)/2.
- W preserves the form B := Λ⁻¹ ⊕ 2·bil on U, where Λ is the m × m matrix of symmetric parts (Λ_ii = 2,
  Λ_ij = −2L_ij). Hence Λ⁻¹(s_h, s_h) + 2·bil(z_h, z_h) = Λ⁻¹(x₀, x₀). So the theorem is equivalent to
  **Λ⁻¹(s_h, s_h) ≤ Λ⁻¹(x₀, x₀), with equality iff h ∈ C.**
- Every h ∈ C preserves Sym, so z_h = 0 for h ∈ C.
- Tang's positivity invariant (a reduced word applied to x₀ keeps a sign pattern with growing entries) gives
  z_h ≠ 0 for h ∉ C, but not the sign of bil(z_h, z_h).
- **Numerics** (actual normals, m = 4 and m = 12): bil(z_h, z_h) > 0 for all 37k random words h ∉ C tested, and
  z_h ∈ ℚ⁴ always exists (consistent with invariance of U).

## 3. Known barriers (please do not repeat these)
1. **The flag argument fails.** "0 ⊂ L ⊂ L^⊥ ⊂ V makes h⁻¹τhτ unipotent" works only in dimension 4. In U, L^⊥/L has
   dimension m.
   - In general position, h⁻¹τhτ acts on (f(V) + h⁻¹f(V))/L by [[−1,2],[2,−5]] ⊗ I₂, with eigenvalues −3 ± 2√2.
     So it is not unipotent, and "no nontrivial unipotents" proves nothing.
2. **D is singular for m > 4.** On the τ = −1 part it acts through the rank-4 Gram matrix A. So W preserves no
   nondegenerate form on all of ℤ^K; only B on U.
3. **Λ is indefinite in general.** The off-diagonal entries are large and negative. Arguments that treat Λ⁻¹ as
   definite don't apply directly.

## 4. How the theorem is used (for context)
Two data rows encode the isotropic plane L₀ = {[[a,0],[b,0]]} through the rows f(X₁), f(X₂). Rigidity requires:

  (R′) if h(f(L₀)) ⊆ f(V), then some c ∈ C agrees with h on f(L₀).

By D-adjointness (⟨h(yD), u⟩ = ⟨y, h⁻¹(uD)⟩) and invariance of U, the two-row hypothesis gives
anti(h x₀) = f(z_h) with z_h ∈ w·L₀ isotropic. So the theorem's equality case forces h ∈ C, which gives (R′).

## Deliverable
A complete proof of the theorem, valid for all m ≥ 3 and all admissible normals. Elementary arguments are preferred:
induction on reduced word length in W, explicit inequalities using L_ij ≥ |A_ij|/2 + 4. Include a computer check of
any intermediate inequality on random words for m = 4 and m = 12.
