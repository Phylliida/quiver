# Prover prompt: a direct algebraic proof of mutation invariance of cluster scattering for skew-symmetrizable seeds

This prompt is self-contained.
* **[cited]** marks a published theorem you may use as stated.
* **[proved]** marks a statement whose proof is complete (machine-checked); use it freely.

## 0. The task

**Prove Theorem MI (§2) for every skew-symmetrizable seed.**

**Only a complete proof is wanted**, for all n, all symmetrizers d and all seeds, by the algebraic route of §3: no
walls, joints, consistency around loops, rank-2 factorizations of scattering diagrams, perturbation arguments,
folding/unfolding to the skew-symmetric case, or broken lines.

**Not wanted:** the skew-symmetric case (it is proved, §3); special ranks; numerical checks; reformulations;
descriptions of where an argument stops. If a case stays open, keep working on it.

**Why it matters.** Part (i) for skew-symmetrizable seeds is a direct proof of Nakanishi's *admissible region*
property (Nakanishi, *Cluster algebras and scattering diagrams*, Part III, Cor. 6.21), for which he writes that no
direct proof is known; (ii)–(iii) then give mutation invariance (GHKK Thm 1.24) and, with the facet induction,
sign-coherence of c-vectors for all skew-symmetrizable exchange matrices, all in an algebraic form suitable for
machine checking.

## 1. Setting

* N = ℤⁿ. A skew-symmetric bilinear form ω : N × N → ℤ and positive integers d_1, …, d_n.
* A **seed** is a basis s = (e_1, …, e_n) of N with ω(e_i, e_j) ∈ d_i ℤ for all i, j; its exchange matrix is
  b_ij := ω(e_i, e_j)/d_i ∈ ℤ (so d_i b_ij = −d_j b_ji: B is skew-symmetrizable). N⁺_s = (ℕ-span of s) ∖ {0}.
* **Mutation** (k ∈ [n]): μ_k^+ s = (e′_i) with e′_k = −e_k and e′_i = e_i + [b_ki]₊ e_k (i ≠ k); μ_k^− s uses
  [−b_ki]₊. The d_i are unchanged. Then B(μ_k^± s) = μ_k(B(s)) (Fomin–Zelevinsky mutation; a direct computation using
  d_k[b_ki]₊ = d_i[−b_ik]₊).
  N⁺_s ∩ N⁺_{μ_k^+ s} = {Σ a_i e_i ∈ N⁺_s : a_k ≤ Σ_{i≠k} [b_ki]₊ a_i} and similarly with [−b_ki]₊ for μ_k^−.
* **Lie algebra and group.** For a seed s let 𝔤_s = ∏_{a ∈ N⁺_s} ℚ z^a with [z^a, z^b] = ω(a, b) z^{a+b}
  (pronilpotent, graded by deg_s = sum of s-coordinates; together with the commutative product z^a·z^b = z^{a+b} it is
  a Poisson algebra); G_s = exp 𝔤_s with the Baker–Campbell–Hausdorff product, acting on 𝔤_s by Ad = exp(ad).
  For an additively closed Σ ⊆ N⁺_s, 𝔤_Σ and G_Σ are the subobjects supported in Σ. For g ∈ G_s, log g ∈ 𝔤_s.
* **Decomposition.** For an additive map z : N → Γ (Γ a linearly ordered abelian group), Σ^{>0}, Σ^{=0}, Σ^{<0}
  split N⁺_s, and every g ∈ G_s factors uniquely as g = g₊ g₀ g₋ [proved for every integer skew form ω]. For primitive n ∈ N⁺_s, taking
  z = ω(·, n), the subgroup G^∥_n := G_{ℕn ∖ 0} is central in G_{Σ^{=0}}, G_{Σ^{=0}} = G^∥_n × G^⊥, and
  ψ_n(g) := the G^∥_n-component of g₀.
* **[cited/proved] ψ-bijection** (GHKK Prop 1.20; Nakanishi III Thm 3.5): g ↦ (ψ_n(g))_n is a bijection
  G_s → ∏_{n primitive} G^∥_n.
* **Dilogarithm elements.** Ψ_s[e_k] := exp( (1/d_k) Σ_{j≥1} (−1)^{j+1} z^{j e_k} / j² ) ∈ G^∥_{e_k}.
  (Its adjoint action multiplies the "class" of z^a by (1 + z^{e_k})^{ω(e_k, a)/d_k}, an integer exponent.)
* **Scattering element.** g_s := ψ⁻¹(e_i ↦ Ψ_s[e_i], every other primitive n ↦ 1) (GHKK Thm 1.21).
  W_s(z) := (g_s)₀ for the decomposition at z.

## 2. Theorem MI

Let s be a seed, k ∈ [n], s′ = μ_k^+ s, Ψ = Ψ_s[e_k], Ψ′ = Ψ_{s′}[e′_k] (note e′_k = −e_k, d unchanged).
* **(i) Cone lemma.** log(g_s Ψ⁻¹) is supported in N⁺_s ∩ N⁺_{μ_k^+ s}, and log(Ψ⁻¹ g_s) is supported in
  N⁺_s ∩ N⁺_{μ_k^− s}. (In particular both have finitely many terms in each level lev(a) := Σ_{i≠k} a_i.)
* **(ii) Mutation invariance.** log(g_s Ψ⁻¹) = log(Ψ′⁻¹ g_{s′}) as elements of 𝔤 supported in the common cone
  N⁺_s ∩ N⁺_{s′} (where 𝔤_s and 𝔤_{s′} agree).
* **(iii) Wall transport.** Let S(a) := a + (ω(e_k, a)/d_k) e_k. If z(e_k) < 0 then log W_s(z) = log W_{s′}(z); if
  z(e_k) > 0 then W_{s′}(z ∘ S⁻¹) = Ŝ(W_s(z)), where Ŝ(z^a) = z^{S a}.

## 3. The skew-symmetric case [proved] (all d_i = 1), as a template

Write α(a) := ω(e_k, a) (in general α(a) := ω(e_k, a)/d_k ∈ ℤ), u := z^{e_k}.
* **C1.** g_s = A_s Ψ with A_s supported off ℕe_k; A := Ψ⁻¹ g_s = Ψ⁻¹ A_s Ψ.
* **C2.** ψ_n(A) = ψ_n(g_s) if α(n) ≥ 0, ψ_n(A_s) = ψ_n(g_s) if α(n) ≤ 0 (n primitive, n ∉ ℕe_k): decompose g_s at
  ω(·, n); Ψ lies in the +, 0 or − factor according to the sign of α(n).
* **C3 (cone/finiteness), level induction.** The level-d part of ψ_n(exp x) is x_d|_{ℕn} plus a finite expression in
  x_{<d}. On classes a + ℤe_k with α ≥ 0, (log A)_d is fixed by C2; on classes with α < 0, log A_s = Ad_Ψ(log A) and
  Ad_Ψ acts on each class by multiplication by (1+u)^{α}, so (log A)_d|_{class} = P·(1+u)^{|α|} with P finite. This
  yields log A_s supported in {a_k ≤ Σ_{i≠k}[b_ki]₊ a_i} and log A in {a_k ≤ Σ_{i≠k}[−b_ki]₊ a_i}; the shift |α| turns
  one bound into the other.
* **C4.** The same for s′, expanded in u⁻¹ = z^{e′_k}.
* **C5 (uniqueness), level induction.** On α ≤ 0 classes the ψ-data of A_s and of Y := Ψ′⁻¹ g_{s′} agree
  (e′_i = e_i there); on α > 0 classes compare Ŝ A and Y′ = g_{s′}Ψ′⁻¹: lower levels are the u- and u⁻¹-expansions of
  the same rational function, both finite by C3/C4, hence equal (equivalently: reversing a polynomial commutes with
  multiplication by (1+u)^c, which is injective); then (log A_s)_d u^α = P(1+u)^α = (log Y)_d u^α.
* **C6** follows: z(e_k) < 0 puts Ψ in the − factor and Ψ′ in the + factor, etc.
**Where the general case may differ:** the factor 1/d_k in Ψ_s[e_k]; ω(e_k, a) is divisible by d_k only because the
seed condition makes it so (check this is preserved by mutation and by Ŝ); the class-multiplier (1+u)^{α(a)} with
α(a) = ω(e_k, a)/d_k; and whether C2's sign trichotomy and C5's comparison go through with these exponents.
