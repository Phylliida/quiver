import QuiverMutation.Seeds
import QuiverMutation.Roots

/-!
# Axioms: results from the literature

Each axiom is a published theorem, stated about the concrete objects of `Basic`, `Seeds` and
`Roots` (integer matrices, matrix mutation, the orbit of the simple vectors under simple
reflections). No opaque types are introduced, so every axiom is an ordinary statement about
integer matrices and can be compared with the source line by line. See `AXIOMS.md`.

The conventions were checked in two ways:
* against the LaTeX source of [ST] (arXiv:1203.0277, §1.3 "The combinatorial characterization of
  c-vectors", §2.1 "Definition of the category S", §3 mutation rule and Example 3.1);
* numerically: `Tests/Sanity.lean` checks the NZ formula and the "only if" half of [ST, Thm 1.4]
  (including `realRoot_nonneg_or_nonpos`) on 1750 random seeds of 9 quivers of ranks 2–5.
-/

namespace QuiverMutation

open Matrix

/-- **Speyer–Thomas, Theorem 1.4** (D. Speyer, H. Thomas, *Acyclic cluster algebras revisited*,
Abel Symp. 8 (2013); arXiv:1203.0277, theorem `characterize`).

Let `B⁰` be skew-symmetric with `b⁰_ij ≥ 0` for `i < j`. A family of `n` vectors is, up to
reordering, the family of `c`-vectors of some seed of the cluster pattern with initial extended
matrix `(B⁰; I)` if and only if
1. every vector is a real root of the symmetric form `cartan B⁰`;
2. two vectors that are both positive or both negative have `(v_i, v_j) ≤ 0`;
3. the vectors can be ordered so that the positive ones precede the negative ones and the product
   of the corresponding reflections, in this order, is `s_1 ⋯ s_n`.

In [ST] the form is `([A],[B]) = Σ(-1)ʲ dim Extʲ(A,B) + Σ(-1)ʲ dim Extʲ(B,A)` on `K₀(mod kQ₀)`,
where `Q₀` has `b⁰_ij` arrows `i → j`; in the basis of simples this is `cartan B⁰`. -/
axiom speyerThomas {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) ↔
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0))

/-- **Exchange matrices from `c`-vectors**: `B^t = C_tᵀ B⁰ C_t`.

For acyclic `B⁰` this is [ST, Thm 7.2] (`GoodStuffRepThry`), rewritten with the Euler form as in
the proof of writeup Theorem 2.2(b). For any skew-symmetric `B⁰` it is Nakanishi–Zelevinsky
[*On tropical dualities in cluster algebras*, Contemp. Math. 565 (2012), with `D = I`], given
sign-coherence of `c`-vectors (Derksen–Weyman–Zelevinsky, JAMS 23 (2010)). We only assume it for
upper labelled `B⁰`. -/
axiom exchange_eq_cT_mul_mul_c {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    (seedOf B0 ks).B = (seedOf B0 ks).Cᵀ * B0 * (seedOf B0 ks).C

/-- **Real roots are positive or negative** (Kac, *Infinite dimensional Lie algebras*, 3rd ed.,
§1.3 and §5.1: real roots are roots of the Kac–Moody algebra, and every root is positive or
negative. Alternatively Humphreys, *Reflection groups and Coxeter groups*, §5.4, whose proof works
verbatim when `B(e_i, e_j) = -|b_ij|/2 ≤ -1` for `|b_ij| ≥ 2`).

Every element of `W · {e_i}` for a symmetric generalized Cartan matrix has all coordinates `≥ 0`
or all `≤ 0`. Used only for the completeness half of the decision procedure (`Decide.lean`). -/
axiom realRoot_nonneg_or_nonpos {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) {v : Vec n}
    (hv : IsRealRoot (cartan B0) v) : Nonneg v ∨ Nonpos v

end QuiverMutation
