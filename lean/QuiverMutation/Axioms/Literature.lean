import QuiverMutation.Seeds
import QuiverMutation.Roots
import QuiverMutation.Kac
import QuiverMutation.ST.Main

/-!
# Axioms: results from the literature

**This file no longer contains axioms**, and since 2026-11-20 neither does the library. Its former
literature axiom `speyerThomas` is now a theorem, proved in `ST/Main.lean`. The project's last two
literature axioms, `fuKeller_gvec_mutation` and `clusterModel_exists`, were removed on 2026-11-20;
their files are archived, not built, in `lean/old/` (`AXIOMS.md`).

Each former axiom was a published theorem, stated about the concrete objects of `Basic`, `Seeds` and
`Roots` (integer matrices, matrix mutation, the orbit of the simple vectors under simple
reflections). No opaque types are introduced, so every axiom is an ordinary statement about
integer matrices and can be compared with the source line by line. See `AXIOMS.md`.

The conventions were checked in two ways:
* against the LaTeX source of [ST] (arXiv:1203.0277, §1.3 "The combinatorial characterization of
  c-vectors", §2.1 "Definition of the category S", §3 mutation rule and Example 3.1);
* numerically: `Tests/Sanity.lean` checks the "only if" half of [ST, Thm 1.4] (and
  `realRoot_nonneg_or_nonpos` on the `c`-vectors) on 1750 random seeds of 9 quivers of ranks 2–5.

The exchange-matrix formula `B^t = C_tᵀ B⁰ C_t` ([ST, Thm 7.2]; Nakanishi–Zelevinsky) was never
assumed either: it is derived in `NZ.lean` from `speyerThomas` below.
-/

namespace QuiverMutation

open Matrix

/-- **Speyer–Thomas, Theorem 1.4** (D. Speyer, H. Thomas, *Acyclic cluster algebras revisited*,
Abel Symp. 8 (2013); arXiv:1203.0277, theorem `characterize`).

**No longer an axiom** (2026-11-20): proved as `speyerThomas'` in `ST/Main.lean`, using only Lean's
standard axioms (`docs/st-formalization/`). The statement is unchanged.

Let `B⁰` be skew-symmetric with `b⁰_ij ≥ 0` for `i < j`. A family of `n` vectors is, up to
reordering, the family of `c`-vectors of some seed of the cluster pattern with initial extended
matrix `(B⁰; I)` if and only if
1. every vector is a real root of the symmetric form `cartan B⁰`;
2. two vectors that are both positive or both negative have `(v_i, v_j) ≤ 0`;
3. the vectors can be ordered so that the positive ones precede the negative ones and the product
   of the corresponding reflections, in this order, is `s_1 ⋯ s_n`.

In [ST] the form is `([A],[B]) = Σ(-1)ʲ dim Extʲ(A,B) + Σ(-1)ʲ dim Extʲ(B,A)` on `K₀(mod kQ₀)`,
where `Q₀` has `b⁰_ij` arrows `i → j`; in the basis of simples this is `cartan B⁰`. -/
theorem speyerThomas {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) ↔
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)) :=
  speyerThomas' B0 hskew hup v

/-- **Real roots are positive or negative** (Kac, *Infinite dimensional Lie algebras*, 3rd ed.,
§1.3 and §5.1; Humphreys, *Reflection groups and Coxeter groups*, §5.4).

Every element of `W · {e_i}` for a symmetric generalized Cartan matrix has all coordinates `≥ 0`
or all `≤ 0`. Used for sign-coherence of `c`-vectors (`NZ.lean`) and for the completeness of the
root test (`Checker.lean`).

**No longer an axiom**: proved in `Kac.lean` (`Kac.realRoot_sign`) by Humphreys's length argument,
carried out in the matrix group. -/
theorem realRoot_nonneg_or_nonpos {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) {v : Vec n}
    (hv : IsRealRoot (cartan B0) v) : Nonneg v ∨ Nonpos v :=
  Kac.realRoot_sign (isCartanLike_cartan hskew)
    (fun i j hij => by simp only [cartan, if_neg hij]; exact neg_nonpos.2 (abs_nonneg _)) hv


/- **Igusa–Schiffler** (K. Igusa, R. Schiffler, *Exceptional sequences and clusters*, J. Algebra
323 (2010), Thm 4.1) was an axiom here (2026-11-11 to 2026-11-13). Only its consequence for
`c`-vectors is used, and that is now the theorem `seedGram` (`SeedOrder.lean`): linear algebra when
`cartan B⁰` is nondegenerate (`igusaSchiffler_nondeg`, `IgusaSchiffler.lean`), and in general by
embedding `B⁰` in the nondegenerate `bigQ B⁰ w = [[B⁰, wI], [-wI, 0]]`. -/

/- **Baumeister–Dyer–Stump–Wegener** (Hurwitz transitivity) was an axiom here. Only its consequence
for `c`-vectors is used (the reflections in the `c`-vectors of a seed generate `W`), and that is now
the theorem `cvec_generate` (`SeedOrder.lean`), proved by induction along mutations. -/

end QuiverMutation
