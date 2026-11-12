import QuiverMutation.Seeds

/-!
# Axioms: claims of the writeup that are not yet formalized

Unlike `Axioms/Literature.lean`, the axiom here is **our own, unrefereed** claim. It is a
consequence of writeup Theorem D (decidability) together with Lemma `caps` (§6.5) and Theorem A,
and it inherits their dependencies, in particular **Theorem M**. The plan is to replace it, step
by step, by proofs from finer axioms (see `ROADMAP.md`).

## Derivation from the writeup

Let `B` be skew-symmetric and mutation-acyclic, `n` its rank and `β = max |b_ij|`.
* `B` acyclic (this includes `n ≤ 2`): take `B⁰` a topological relabelling of `B`, `ks = []`,
  `C = I`.
* `B` disconnected: treat the components separately and take block-diagonal data. The bound below
  is monotone in `n` and `β`.
* `B` connected, `n ≥ 3`, of finite mutation type (the acyclic quivers in the class are Dynkin or
  affine): the labelled class has entries in `{-2, …, 2}` [FST], so at most `5^(n(n-1)/2)`
  elements, and some acyclic member is reached along a path of at most that length. Along such a
  path every entry of `C` grows by a factor at most `3` per step. So the entries are at most
  `3^(5^(n²))`.
* `B` connected, `n ≥ 3`, wild class: Algorithm 4′ (Theorem `explicit runtime`) answers YES with a
  certificate `(Q_Γ, σ, Γ, m, C)`, `|m| ≤ m_*`. By the proof of Theorem A, the rows of `C` are the
  `c`-vectors of a seed `t` of the cluster pattern of `Q_Γ` (topologically relabelled) with
  `B^t ≅ B`. The weights of `Q_Γ` are at most `2√Λ` (Lemma `sizes`(c)). The rows of `C` are the
  `Γ`-coordinates of `c^m e_k`, so their entries are at most `n Λ^{m_*} R₁` (Lemma `sizes`(a),
  Lemma `caps`(b)). With `log m_* ≤ 4n⁴L` and `log R₁ ≤ 6n⁴L`, `L = log(n(1+β))`, this is far
  below `certBound n β`.
-/

namespace QuiverMutation

variable {n : ℕ}

/-- `max |b_ij|`. -/
def maxAbs (B : Mat n) : ℕ := Finset.univ.sup fun p : Fin n × Fin n => (B p.1 p.2).natAbs

/-- A (very generous) bound on the entries of a certificate: `2^((n(1+β))^(8n⁵))`. -/
def certBound (n β : ℕ) : ℕ := 2 ^ ((n * (β + 1)) ^ (8 * n ^ 5))

/-- **Claim (small seeds; consequence of writeup Theorem D, Lemma caps and Theorem A; depends on
Theorem M; unrefereed).** A mutation-acyclic quiver `B` is, up to relabelling, the exchange matrix
of a seed of the cluster pattern of an upper labelled acyclic quiver `B⁰`, such that the entries of
`B⁰` and of the `C`-matrix of the seed are bounded by `certBound n (maxAbs B)`. -/
axiom smallSeed (B : Mat n) (hskew : IsSkew B) (h : MutationAcyclic B) :
    ∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
      IsSkew B0 ∧ UpperLabelled B0 ∧ (∀ i j, |B0 i j| ≤ certBound n (maxAbs B)) ∧
      mutateSeq ks B0 = relabel π B ∧
      ∀ i j, |(seedOf B0 ks).C i j| ≤ certBound n (maxAbs B)

end QuiverMutation
