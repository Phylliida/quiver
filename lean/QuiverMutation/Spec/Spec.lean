import Mathlib

/-!
# Specification of the `QuiverMutation` library (reviewer-facing)

This file imports **only Mathlib**. It defines, from scratch and for readability, the objects the library is
about, and states its headline theorems as propositions `specX : Prop`. It proves nothing except a few sanity
examples at the end. The companion file `QuiverMutation/Spec/Check.lean` proves every headline from the library
(`theorem checkX : Spec.specX`) and prints the axioms used; `scripts/spec_gate.sh` builds it, checks the axioms and
pins the SHA-256 of this file. A reviewer who trusts Mathlib and the Lean kernel needs to read only this file,
with one exception: the complexity statements of §8 are predicates on a named algorithm of the library, whose
step counter must be audited separately (see `docs/SPEC.md`).

Conventions. A quiver without loops and 2-cycles on the vertices `0, …, n-1` is its *exchange matrix*
`B : Matrix (Fin n) (Fin n) ℤ`, `B i j = #(arrows i → j) − #(arrows j → i)`. Mutation sequences are lists of
vertices, applied from left to right.

References.
* [FZ I] S. Fomin, A. Zelevinsky, *Cluster algebras I: Foundations*, J. AMS 15 (2002).
* [FZ II] S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math. 154 (2003).
* [FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007).
* [CK] P. Caldero, B. Keller, *From triangulated categories to cluster algebras II*, Ann. Sci. ENS 39 (2006).
* [BMR] A. Buan, R. Marsh, I. Reiten, *Cluster mutation via quiver representations*, Comment. Math. Helv. 83 (2008).
* [BBH] A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov equation*,
  Algebr. Represent. Theory 14 (2011).
* [GHKK] M. Gross, P. Hacking, S. Keel, M. Kontsevich, *Canonical bases for cluster algebras*, J. AMS 31 (2018).
* [LS] K. Lee, R. Schiffler, *Positivity for cluster algebras*, Ann. Math. 182 (2015).
* [DWZ II] H. Derksen, J. Weyman, A. Zelevinsky, *Quivers with potentials and their representations II*,
  J. AMS 23 (2010).
* [FN] S. Fomin, S. Neville, *Long mutation cycles* / *cyclically ordered quivers* (arXiv 2406.03604).
* [McM] C. McMullen, *Coxeter groups, Salem numbers and the Hilbert metric*, Publ. IHÉS 95 (2002).
* [Tang] Tang, *Undecidability of quiver mutation equivalence* (hexagonmath.org, hexagon:2611.00163).
-/

namespace Spec

open Matrix

variable {n : ℕ}

/-! ## 1. Quivers, mutation, mutation equivalence -/

/-- Exchange matrices on `n` vertices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Skew-symmetry `B j i = -B i j`. -/
def IsSkew (B : Mat n) : Prop := ∀ i j, B j i = -B i j

/-- **Matrix mutation** at `k` [FZ IV, (2.4)]: `b'_ij = -b_ij` if `i = k` or `j = k`, and otherwise
`b'_ij = b_ij + sgn(b_ik) · [b_ik b_kj]₊`. -/
def mutate (k : Fin n) (B : Mat n) : Mat n := fun i j =>
  if i = k ∨ j = k then -B i j else B i j + Int.sign (B i k) * max (B i k * B k j) 0

/-- Mutation along a sequence of vertices, applied from left to right. -/
def mutateSeq (ks : List (Fin n)) (B : Mat n) : Mat n := ks.foldl (fun B k => mutate k B) B

/-- Relabelling the vertices by a permutation `σ`: vertex `a` of the result is vertex `σ a` of `B`. -/
def relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : Mat n := fun i j => B (σ i) (σ j)

/-- **Mutation equivalence** (up to relabelling): some mutation sequence takes `B` to a relabelling of `B'`. -/
def MutEquiv (B B' : Mat n) : Prop :=
  ∃ (ks : List (Fin n)) (σ : Equiv.Perm (Fin n)), mutateSeq ks B = relabel σ B'

/-- **Acyclic**: the vertices can be ordered so that every arrow goes from an earlier to a later vertex
(for skew `B` this is "no oriented cycle"). -/
def IsAcyclic (B : Mat n) : Prop := ∃ σ : Equiv.Perm (Fin n), ∀ i j, i < j → 0 ≤ B (σ i) (σ j)

/-- **Mutation-acyclic**: mutation equivalent to an acyclic quiver. -/
def MutationAcyclic (B : Mat n) : Prop := ∃ ks : List (Fin n), IsAcyclic (mutateSeq ks B)

/-- The underlying graph is connected. -/
def IsConnected (B : Mat n) : Prop := ∀ i j, Relation.ReflTransGen (fun a b => B a b ≠ 0) i j

/-- `k` is a sink or a source. At such a vertex, mutation just reverses the arrows at `k` (a reflection). -/
def IsSinkOrSource (B : Mat n) (k : Fin n) : Prop := (∀ j, 0 ≤ B k j) ∨ (∀ j, B k j ≤ 0)

/-- **Reflection equivalence**: a sequence of mutations at sinks or sources takes `B` to a relabelling of `B'`. -/
def ReflEquiv (B B' : Mat n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    Relation.ReflTransGen (fun C C' => ∃ k, IsSinkOrSource C k ∧ C' = mutate k C) B (relabel σ B')

/-! ## 2. Structure of mutation classes of acyclic quivers -/

/-- **Caldero–Keller** [CK, Thm 4]: mutation-equivalent acyclic quivers are reflection equivalent. -/
def specCalderoKeller : Prop :=
  ∀ (n : ℕ) (Q Q' : Mat n), IsSkew Q → IsAcyclic Q → IsAcyclic Q' → MutEquiv Q Q' → ReflEquiv Q Q'

/-- **Buan–Marsh–Reiten** [BMR, Cor 5.3]: every full subquiver of a mutation-acyclic quiver is
mutation-acyclic. (The full subquiver on the vertices `e 0, …, e (m-1)`.) -/
def specBuanMarshReiten : Prop :=
  ∀ (n m : ℕ) (B : Mat n) (e : Fin m ↪ Fin n), IsSkew B → MutationAcyclic B →
    MutationAcyclic (fun i j : Fin m => B (e i) (e j))

/-- **Beineke–Brüstle–Hille** [BBH, Thm 1.1/1.2]: a quiver on 3 vertices is *not* mutation-acyclic iff it is an
oriented 3-cycle with at least two arrows on each side and Markov constant `x² + y² + z² − xyz ≤ 4`. -/
def specBBH : Prop :=
  ∀ B : Mat 3, IsSkew B →
    (¬ MutationAcyclic B ↔
      ((0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) ∨ (B 0 1 < 0 ∧ B 1 2 < 0 ∧ B 2 0 < 0)) ∧
      2 ≤ |B 0 1| ∧ 2 ≤ |B 1 2| ∧ 2 ≤ |B 2 0| ∧
      |B 0 1| ^ 2 + |B 1 2| ^ 2 + |B 2 0| ^ 2 - |B 0 1| * |B 1 2| * |B 2 0| ≤ 4)

/-- The unipotent companion of `B` for the order `0 < 1 < ⋯ < n-1`: `1` on the diagonal, `-b_ab` above it,
`0` below it. -/
def companion (B : Mat n) : Mat n := fun a b => if a = b then 1 else if a < b then -B a b else 0

/-- **Congruence of companions is not a complete invariant** (answer to a question of Fomin–Neville [FN]): two
quivers on 4 vertices with integrally congruent unipotent companions that are not mutation equivalent. -/
def specCongruenceNotComplete : Prop :=
  ∃ Q Q' : Mat 4, IsSkew Q ∧ IsSkew Q' ∧
    (∃ g : Mat 4, IsUnit g.det ∧ gᵀ * companion Q * g = companion Q') ∧ ¬ MutEquiv Q Q'

/-! ## 3. Coxeter transformations: McMullen's Lehmer bound -/

/-- The symmetric generalized Cartan matrix `2I − |B|` of the underlying graph. -/
def cartan (B : Mat n) : Mat n := fun i j => if i = j then 2 else -|B i j|

/-- The simple reflection `s_i(v) = v − (A v)_i e_i`, as a matrix. -/
def simpleReflection (A : Mat n) (i : Fin n) : Mat n := fun a b =>
  (if a = b then 1 else 0) - (if a = i then A i b else 0)

/-- The Coxeter element `s_0 s_1 ⋯ s_{n-1}`. -/
def coxeterElement (A : Mat n) : Mat n := ((List.finRange n).map (simpleReflection A)).prod

/-- The Coxeter polynomial of `B`: the characteristic polynomial of the Coxeter element of `2I − |B|`. -/
noncomputable def coxeterPolynomial (B : Mat n) : Polynomial ℝ :=
  (coxeterElement (cartan B)).charpoly.map (Int.castRingHom ℝ)

/-- Lehmer's polynomial `L(x) = x¹⁰ + x⁹ − x⁷ − x⁶ − x⁵ − x⁴ − x³ + x + 1`. -/
def lehmerPolynomial (x : ℝ) : ℝ := x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1

/-- **McMullen's bound** [McM, Thm 1.1] for quivers: Lehmer's polynomial has a real root `λ > 1` (Lehmer's
number `≈ 1.17628`), and for every quiver whose Cartan form `2I − |B|` is not positive semidefinite, the
Coxeter polynomial has a real root `r ≥ λ` (any orientation, multiple arrows allowed, not necessarily connected). -/
def specMcMullen : Prop :=
  (∃ lam : ℝ, 1 < lam ∧ lehmerPolynomial lam = 0) ∧
  ∀ (n : ℕ) (B : Mat n), IsSkew B → (∃ v : Fin n → ℤ, v ⬝ᵥ (cartan B *ᵥ v) < 0) →
    ∀ lam : ℝ, 1 < lam → lehmerPolynomial lam = 0 → ∃ r : ℝ, lam ≤ r ∧ (coxeterPolynomial B).IsRoot r

/-! ## 4. Finite type -/

/-- The simply-laced Dynkin families. -/
inductive Dynkin
  | A
  | D
  | E

/-- The edges `i — j` (`i < j`) of the Dynkin diagram `X_n`: `A_n` is the path `0 — 1 — ⋯ — n-1`; `D_n` is the path
`0 — ⋯ — n-2` plus the edge `n-3 — n-1`; `E_n` is the path `0 — ⋯ — n-2` plus the edge `n-4 — n-1`. -/
def Dynkin.edge : Dynkin → ℕ → ℕ → ℕ → Prop
  | A, _, i, j => i + 1 = j
  | D, n, i, j => (i + 1 = j ∧ j + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n)
  | E, n, i, j => (i + 1 = j ∧ j + 2 ≤ n) ∨ (i + 4 = n ∧ j + 1 = n)

instance (X : Dynkin) (n i j : ℕ) : Decidable (X.edge n i j) := by
  cases X <;> unfold Dynkin.edge <;> infer_instance

/-- The Dynkin diagrams `A_n (n ≥ 1)`, `D_n (n ≥ 4)`, `E_6, E_7, E_8`. -/
def Dynkin.Valid : Dynkin → ℕ → Prop
  | A, n => 1 ≤ n
  | D, n => 4 ≤ n
  | E, n => n = 6 ∨ n = 7 ∨ n = 8

/-- `Q` is an orientation of the Dynkin diagram `X_n`: a skew matrix whose underlying graph is, after
relabelling, `X_n` (entries `±1` on edges, `0` elsewhere). -/
def Dynkin.IsOrientation (X : Dynkin) (Q : Mat n) : Prop :=
  IsSkew Q ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n,
    |Q (σ i) (σ j)| = if X.edge n i j ∨ X.edge n j i then 1 else 0

/-! ## 5. Cluster algebras with principal coefficients -/

/-- Extended exchange matrices `B̃ = (B; C)` with `2n` rows: row `inl i` is the mutable row `i`, row `inr j` is
the frozen row `j` (the coefficient `y_j`). -/
abbrev ExtMat (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n) ℤ

/-- Mutation of an extended exchange matrix at `k` [FZ IV, (2.4)], same rule as `mutate`. -/
def mutateExt (k : Fin n) (B : ExtMat n) : ExtMat n := fun i j =>
  if i = Sum.inl k ∨ j = k then -B i j
  else B i j + Int.sign (B i k) * max (B i k * B (Sum.inl k) j) 0

/-- The principal extended matrix `(B⁰; I)`. -/
def principal (B0 : Mat n) : ExtMat n := Matrix.fromRows B0 1

/-- The **c-vector** `j` at the seed reached by `ks` [FZ IV, NZ]: column `j` of the bottom half `C` of the
extended matrix obtained from `(B⁰; I)` by mutating along `ks`. -/
def cVector (B0 : Mat n) (ks : List (Fin n)) (j : Fin n) : Fin n → ℤ := fun i =>
  (ks.foldl (fun B k => mutateExt k B) (principal B0)) (Sum.inr i) j

/-- Laurent polynomials in `x_1, …, x_n, y_1, …, y_n` over `ℚ` (Mathlib's monoid algebra on the exponent
pairs `(a, h) ∈ ℤⁿ × ℤⁿ`). -/
abbrev LaurentQ (n : ℕ) := AddMonoidAlgebra ℚ ((Fin n → ℤ) × (Fin n → ℤ))

/-- The ambient field `ℚ(x_1, …, x_n, y_1, …, y_n)`. -/
abbrev Ambient (n : ℕ) := FractionRing (LaurentQ n)

/-- The Laurent monomial `x^a y^h = ∏ x_i^{a_i} ∏ y_j^{h_j}` in the ambient field. -/
noncomputable def monomial (a h : Fin n → ℤ) : Ambient n :=
  algebraMap (LaurentQ n) (Ambient n) (AddMonoidAlgebra.single (a, h) 1)

/-- The initial cluster variable `x_i`. -/
noncomputable def xVar (i : Fin n) : Ambient n := monomial (Pi.single i 1) 0

/-- The coefficient `y_j`. -/
noncomputable def yVar (j : Fin n) : Ambient n := monomial 0 (Pi.single j 1)

/-- A seed: an extended exchange matrix and a cluster. -/
structure Seed (n : ℕ) where
  /-- the extended exchange matrix `(B; C)` -/
  ext : ExtMat n
  /-- the cluster `(x_1, …, x_n)` -/
  x : Fin n → Ambient n

/-- **Seed mutation** at `k` [FZ I, FZ IV (2.15)]: `B̃ ↦ μ_k(B̃)` and the exchange relation
`x_k x_k' = y^{[c_k]₊} ∏ x_i^{[b_ik]₊} + y^{[-c_k]₊} ∏ x_i^{[-b_ik]₊}` (`c_k` the `k`-th column of `C`). -/
noncomputable def Seed.mutate (k : Fin n) (t : Seed n) : Seed n where
  ext := mutateExt k t.ext
  x := Function.update t.x k
    ((monomial 0 (fun j => max (t.ext (Sum.inr j) k) 0) * ∏ i, t.x i ^ max (t.ext (Sum.inl i) k) 0 +
      monomial 0 (fun j => max (-t.ext (Sum.inr j) k) 0) * ∏ i, t.x i ^ max (-t.ext (Sum.inl i) k) 0) / t.x k)

/-- The seed reached from the initial seed `((B⁰; I), (x_1, …, x_n))` by mutating along `ks`. -/
noncomputable def seed (B0 : Mat n) (ks : List (Fin n)) : Seed n :=
  ks.foldl (fun t k => t.mutate k) ⟨principal B0, xVar⟩

/-- The cluster variables of the cluster algebra with principal coefficients at `B⁰`. -/
def IsClusterVariable (B0 : Mat n) (z : Ambient n) : Prop := ∃ (ks : List (Fin n)) (l : Fin n), z = (seed B0 ks).x l

/-- **Laurent phenomenon** [FZ I, Thm 3.1; FZ IV, Prop 3.6]: every cluster variable is a Laurent polynomial in
`x_1, …, x_n` with coefficients in `ℤ[y_1, …, y_n]`. -/
def specLaurent : Prop :=
  ∀ (n : ℕ) (B0 : Mat n), IsSkew B0 → ∀ (ks : List (Fin n)) (l : Fin n),
    ∃ f : AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℕ)),
      (seed B0 ks).x l = f.sum fun e c => (c : Ambient n) * ((∏ i, xVar i ^ e.1 i) * ∏ j, yVar j ^ e.2 j)

/-- **Positivity** [LS, GHKK Cor 0.4], in the initial cluster: the coefficients in `specLaurent` can be taken
nonnegative (equivalently, F-polynomials have nonnegative coefficients). -/
def specPositivityInitial : Prop :=
  ∀ (n : ℕ) (B0 : Mat n), IsSkew B0 → ∀ (ks : List (Fin n)) (l : Fin n),
    ∃ f : AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℕ)), (∀ e, 0 ≤ f e) ∧
      (seed B0 ks).x l = f.sum fun e c => (c : Ambient n) * ((∏ i, xVar i ^ e.1 i) * ∏ j, yVar j ^ e.2 j)

/-- **Positivity in every cluster** [LS, GHKK Cor 0.4]: every cluster variable is a Laurent polynomial in the
cluster of any seed, with nonnegative integer coefficients times Laurent monomials `y^h` in the coefficients. -/
def specPositivity : Prop :=
  ∀ (n : ℕ) (B0 : Mat n), IsSkew B0 → ∀ (ks ks' : List (Fin n)) (l : Fin n),
    ∃ f : AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ)), (∀ e, 0 ≤ f e) ∧
      (seed B0 ks').x l = f.sum fun e c => (c : Ambient n) * (∏ i, (seed B0 ks).x i ^ e.1 i) * monomial 0 e.2

/-- **Sign-coherence of c-vectors** [DWZ II, Thm 1.7; GHKK Cor 5.5] for every skew-symmetric `B⁰`: every
c-vector has all entries `≥ 0` or all entries `≤ 0`. -/
def specSignCoherence : Prop :=
  ∀ (n : ℕ) (B0 : Mat n), IsSkew B0 → ∀ (ks : List (Fin n)) (j : Fin n),
    (∀ i, 0 ≤ cVector B0 ks j i) ∨ (∀ i, cVector B0 ks j i ≤ 0)

/-- **Finite type classification** [FZ II, Thms 1.4, 1.8] for skew-symmetric `B`: a connected quiver has finitely
many cluster variables iff it is mutation equivalent to an orientation of a Dynkin diagram, iff every quiver in
its mutation class has `|b_ij b_ji| ≤ 3` ("2-finite"). -/
def specFiniteType : Prop :=
  ∀ (n : ℕ) (B : Mat n), IsSkew B → IsConnected B → 0 < n →
    ({z | IsClusterVariable B z}.Finite ↔
        ∃ X : Dynkin, X.Valid n ∧ ∃ Q : Mat n, X.IsOrientation Q ∧ MutEquiv B Q) ∧
    ((∀ B' : Mat n, MutEquiv B B' → ∀ i j, |B' i j * B' j i| ≤ 3) ↔
        ∃ X : Dynkin, X.Valid n ∧ ∃ Q : Mat n, X.IsOrientation Q ∧ MutEquiv B Q)

/-! ## 6. A counterexample to eventual sign-coherence -/

/-- **Counterexample to (eventual) asymptotic sign-coherence** (Gekhtman–Nakanishi, Burcroff–Neville): a quiver
with 16 mutable vertices `0, …, 15` and 2 frozen vertices `16, 17`, mutated along the periodic sequence
`0, 1, …, 15, 0, 1, …` (`B t` = after `t` steps), such that
* the walk is monotone on the mutable part: every mutation sequence from the mutable part of `B 0` to that of
  `B t` has length `≥ t`;
* at every time `t = 16N + 4r` (`r < 4`) some mutable column has a positive entry in frozen row 16 and a negative
  one in frozen row 17, and the two frozen rows are exact negatives of each other. -/
def specEventualSignCoherenceFails : Prop :=
  ∃ B : Mat 18, IsSkew B ∧
    let emb : Fin 16 → Fin 18 := Fin.castLE (by norm_num)
    let Bt : ℕ → Mat 18 := fun t => mutateSeq ((List.range t).map fun s => emb ⟨s % 16, Nat.mod_lt _ (by norm_num)⟩) B
    let mutablePart : Mat 18 → Mat 16 := fun M i j => M (emb i) (emb j)
    (∀ (t : ℕ) (w : List (Fin 16)), mutateSeq w (mutablePart B) = mutablePart (Bt t) → t ≤ w.length) ∧
    (∀ N r : ℕ, r < 4 → ∃ i : Fin 16, 0 < Bt (16 * N + 4 * r) 16 (emb i) ∧ Bt (16 * N + 4 * r) 17 (emb i) < 0) ∧
    (∀ (N r : ℕ) (x : Fin 18), r < 4 → Bt (16 * N + 4 * r) 17 x = -Bt (16 * N + 4 * r) 16 x)

/-! ## 7. Undecidability -/

/-- Exchange matrices are encoded as functions `Fin N → Fin N → ℤ` (Mathlib's `Primcodable.finArrow`). -/
instance instPrimcodableMat (N : ℕ) : Primcodable (Mat N) := Primcodable.finArrow

/-- **Tang's theorem** [Tang]: mutation equivalence is undecidable: there is a quiver `B₀` whose mutation class
is not a computable set (Mathlib's `ComputablePred`, i.e. partial recursive functions). -/
def specMutEquivUndecidable : Prop :=
  ∃ (N : ℕ) (B0 : Mat N), IsSkew B0 ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B0 B)

/-- **An undecidable mutation class on 62 vertices** (the library's witness is an explicit matrix). -/
def specUndecidable62 : Prop :=
  ∃ B0 : Mat 62, IsSkew B0 ∧ ¬ ComputablePred (fun B : Mat 62 => MutEquiv B0 B)

/-- **An undecidable mutation class on 38 vertices** (the witness comes from Ren's universal group). -/
def specUndecidable38 : Prop :=
  ∃ B0 : Mat 38, IsSkew B0 ∧ ¬ ComputablePred (fun B : Mat 38 => MutEquiv B0 B)

/-- The Collatz map. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- **The Collatz conjecture as a mutation problem on 38 vertices**: a fixed quiver `src` and a *computable*
family `tgt` with: the Collatz orbit of `m` reaches `1` iff `src` and `tgt m` are mutation equivalent.
(Computability of `tgt` is what makes this non-trivial.) -/
def specCollatzQuiver38 : Prop :=
  ∃ (src : Mat 38) (tgt : ℕ → Mat 38), IsSkew src ∧ Computable tgt ∧
    ∀ m : ℕ, (∃ k, collatz^[k] m = 1) ↔ MutEquiv src (tgt m)

/-! ## 8. Complexity

**Cost model.** A `Costed` value is a result together with a step count. The library's algorithms are ordinary
Lean functions that count their steps by explicit `tick`s (unit-cost integer RAM: one step per arithmetic
operation or comparison of integers of any size). Since such a count is attached by hand, an existential
statement "some function with small cost decides P" would be vacuous; so each statement below is a predicate on
the algorithm, and `Check.lean` instantiates it with a named, compiled (non-`noncomputable`) library function. The
reviewer audits the step counting of that function (listed in `docs/SPEC.md`). -/

/-- A value together with the number of steps spent computing it. -/
structure Costed (α : Type) where
  val : α
  cost : ℕ

/-- A value, the number of steps spent outside an oracle, and the list of oracle queries made. -/
structure OCosted (α : Type) where
  val : α
  cost : ℕ
  queries : List (Σ m : ℕ, Mat m × Mat m)

/-- The largest absolute value of an entry. -/
def maxAbs (B : Mat n) : ℕ := Finset.univ.sup fun p : Fin n × Fin n => (B p.1 p.2).natAbs

/-- **Mutation-acyclicity is decidable in polynomial time**: `alg` answers correctly on every skew `B`, in at
most `(n + s + 3)^65` and at most `1.89168·10²⁸ · (n + s + 3)^28` steps, `s` the bit size of the largest entry. -/
def specMutationAcyclicInP (alg : ∀ {n : ℕ}, Mat n → Costed Bool) : Prop :=
  ∀ (n : ℕ) (B : Mat n), IsSkew B →
    ((alg B).val = true ↔ MutationAcyclic B) ∧
    (alg B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 65 ∧
    (alg B).cost ≤ 189168 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 28

/-- An instance of **Exact Cover by 3-Sets** (Garey–Johnson SP2): universe `Fin (3q)`, a list of 3-subsets. -/
structure X3C where
  q : ℕ
  sets : List (Finset (Fin (3 * q)))
  card_sets : ∀ s ∈ sets, s.card = 3

/-- Some sub-list of the triples covers every element exactly once. -/
def X3C.HasExactCover (I : X3C) : Prop :=
  ∃ C : Finset (Fin I.sets.length), ∀ e : Fin (3 * I.q), (C.filter fun i => e ∈ I.sets.get i).card = 1

/-- The rows of a matrix, as lists. -/
def toRows {N : ℕ} (A : Mat N) : List (List ℤ) :=
  (List.finRange N).map fun i => (List.finRange N).map fun j => A i j

/-- The size of a matrix written with entries in unary. -/
def unarySize (L : List (List ℤ)) : ℕ := (L.map fun r => (r.map fun x => x.natAbs + 1).sum).sum

/-- **Mutation equivalence is strongly NP-hard** [Tang, §9]: `reduce` maps X3C instances to pairs of
skew-symmetric quivers with even entries such that exact covers exist iff the quivers are mutation equivalent;
the order is linear and the entries are `O(N³)`; `reduceC` writes the output in `O((#sets + q + 1)³)` steps, and
the output has polynomial size with entries in unary. -/
def specStrongNPHard (reduce : X3C → Σ N : ℕ, Mat N × Mat N)
    (reduceC : X3C → Costed (List (List ℤ) × List (List ℤ))) : Prop :=
  (∀ I : X3C, I.HasExactCover ↔ MutEquiv (reduce I).2.1 (reduce I).2.2) ∧
  (∀ I : X3C, IsSkew (reduce I).2.1 ∧ IsSkew (reduce I).2.2) ∧
  (∀ I : X3C, (∀ i j, Even ((reduce I).2.1 i j)) ∧ ∀ i j, Even ((reduce I).2.2 i j)) ∧
  (∀ I : X3C, (reduce I).1 ≤ I.sets.length + 23 * I.q + 20) ∧
  (∀ (I : X3C) (i j : Fin (reduce I).1),
    |(reduce I).2.1 i j| ≤ 400 * ((reduce I).1 : ℤ) ^ 3 ∧ |(reduce I).2.2 i j| ≤ 400 * ((reduce I).1 : ℤ) ^ 3) ∧
  (∀ I : X3C, (reduceC I).val = (toRows (reduce I).2.1, toRows (reduce I).2.2) ∧
    (reduceC I).cost ≤ 100000 * (I.sets.length + I.q + 1) ^ 3) ∧
  (∀ I : X3C, unarySize (toRows (reduce I).2.1) ≤ 1000000 * (I.sets.length + I.q + 1) ^ 5 ∧
    unarySize (toRows (reduce I).2.2) ≤ 1000000 * (I.sets.length + I.q + 1) ^ 5)

/-- An adjacency matrix: symmetric, entries `0`/`1`, zero diagonal. -/
def IsAdjMat {m : ℕ} (A : Mat m) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 0

/-- The simple graph with an edge `i — j` (`i ≠ j`) when `A i j ≠ 0` or `A j i ≠ 0`. -/
def graphOf {m : ℕ} (A : Mat m) : SimpleGraph (Fin m) := SimpleGraph.fromRel fun i j => A i j ≠ 0

/-- A correct graph-isomorphism oracle. -/
def GIOracle (gi : (m : ℕ) → Mat m → Mat m → Bool) : Prop :=
  ∀ (m : ℕ) (A A' : Mat m), IsAdjMat A → IsAdjMat A' → (gi m A A' = true ↔ Nonempty (graphOf A ≃g graphOf A'))

/-- **Mutation equivalence with a mutation-acyclic side is polynomial-time equivalent to graph isomorphism.**
(1) With any correct GI oracle `gi`, `alg gi` decides "`B` is mutation-acyclic and `B ~ B'`" in
`≤ (n + s + 3)^275` steps outside the oracle, with `≤ n²` oracle calls on adjacency matrices of size
`≤ (n + s + 3)^22`. (2) `red` maps two graphs on `p` vertices (as matrices) to two skew quivers, the first acyclic,
on `≤ p + 4 + (p + 4)²` vertices with entries `≤ 3`, in `≤ (p + 5)^9` steps, such that the graphs are isomorphic
iff the quivers are mutation equivalent. -/
def specMutEquivGI (alg : ((m : ℕ) → Mat m → Mat m → Bool) → ∀ {n : ℕ}, Mat n → Mat n → OCosted Bool)
    (red : ∀ {p : ℕ}, Mat p → Mat p → Costed (Σ N : ℕ, Mat N × Mat N)) : Prop :=
  (∀ gi : (m : ℕ) → Mat m → Mat m → Bool, GIOracle gi → ∀ (n : ℕ) (B B' : Mat n), IsSkew B → IsSkew B' →
    ((alg gi B B').val = true ↔ MutationAcyclic B ∧ MutEquiv B B') ∧
    (alg gi B B').cost ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 275 ∧
    (alg gi B B').queries.length ≤ n ^ 2 ∧
    ∀ g ∈ (alg gi B B').queries, g.1 ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 22 ∧
      IsAdjMat g.2.1 ∧ IsAdjMat g.2.2) ∧
  (∀ (p : ℕ) (A A' : Mat p),
    (Nonempty (graphOf A ≃g graphOf A') ↔ MutEquiv (red A A').val.2.1 (red A A').val.2.2) ∧
    IsSkew (red A A').val.2.1 ∧ IsSkew (red A A').val.2.2 ∧ IsAcyclic (red A A').val.2.1 ∧
    (red A A').val.1 ≤ p + 4 + (p + 4) * (p + 4) ∧
    (∀ i j, |(red A A').val.2.1 i j| ≤ 3) ∧ (∀ i j, |(red A A').val.2.2 i j| ≤ 3) ∧
    (red A A').cost ≤ (p + 5) ^ 9)

/-! ## 9. Sanity examples -/

/-- The linear quiver `A₃`: `0 → 1 → 2`. -/
def linearA3 : Mat 3 := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

/-- Mutating `A₃` at the middle vertex gives the oriented 3-cycle `0 → 2 → 1 → 0`. -/
example : mutate 1 linearA3 = !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by decide

/-- The Markov quiver (two arrows on each side of a 3-cycle) is mutated to a relabelled copy of itself. -/
example : mutate 0 !![0, 2, -2; -2, 0, 2; 2, -2, 0] = !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by decide

/-- Mutation is an involution (on an example). -/
example : mutate 2 (mutate 2 !![0, 3, -1; -3, 0, 2; 1, -2, 0]) = !![0, 3, -1; -3, 0, 2; 1, -2, 0] := by decide

example : IsSkew linearA3 := by unfold IsSkew; decide

example : IsAcyclic linearA3 := ⟨1, by decide⟩

example : MutationAcyclic (!![0, -1, 1; 1, 0, -1; -1, 1, 0] : Mat 3) := ⟨[1], 1, by decide⟩

/-- `A₃` is an orientation of the Dynkin diagram `A₃`. -/
example : Dynkin.A.IsOrientation linearA3 := ⟨by unfold IsSkew; decide, 1, by decide⟩

end Spec
