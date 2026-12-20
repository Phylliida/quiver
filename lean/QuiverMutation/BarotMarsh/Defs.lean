import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Coxeter.Basic
import QuiverMutation.FiniteType.Theorem1

/-!
# Barot–Marsh: the group `W(B)` of a quiver (definitions)

M. Barot, R. J. Marsh, *Reflection group presentations arising from cluster algebras*, Trans. Amer. Math.
Soc. 367 (2015), 1945–1967, arXiv:1112.2300 (`docs/papers/barot-marsh-1112.2300/weyl130301.tex`).

For a skew-symmetric (quiver) exchange matrix `B` the diagram `Γ(B)` has an arrow `i → j` iff `b_ij > 0`, of
weight `b_ij²` [BM, §1]. In finite type all weights are `1` (`|b_ij| ≤ 1`), so [BM, §3] defines `W_Γ` by
generators `s_i` and relations
* (R1) `s_i² = e`;
* (R2) `(s_i s_j)^{m_ij} = e` for `i ≠ j`, with `m_ij = 2` if `i, j` are not joined, `3` if joined by an edge of
  weight `1` (`mB`);
* (R3)(a) for every chordless cycle `i_0 → i_1 → ⋯ → i_{d-1} → i_0` with all weights `1` and every `a`,
  `r(i_a, i_{a+1})² = e`, where `r(i_0, i_1) = s_{i_0} s_{i_1} ⋯ s_{i_{d-2}} s_{i_{d-1}} s_{i_{d-2}} ⋯ s_{i_1}`
  (`cycleWord`). A cycle is a map `w : Fin ℓ → Fin n`; its rotations are again such maps, so quantifying over
  all `w` gives the relation for every `a`.

The weight-2 relations (R3)(b) and `m_ij ∈ {4, 6}` only occur for non-skew-symmetric matrices. For
`|b_ij| ≥ 2` (never in finite type) no (R2) relation is imposed (`mB = 0`, Coxeter's convention `m = ∞`).

`coxMat Q` is the Coxeter matrix of the underlying graph of a quiver `Q` (`m_ii = 1`, `m_ij = mB Q i j`); for
an orientation of a Dynkin diagram `Δ` its Coxeter group (Mathlib's `CoxeterMatrix.Group`) is the Weyl group
`W(Δ)`.
-/

namespace QuiverMutation

namespace BarotMarsh

open Matrix

variable {n : ℕ}

/-- `m_ij` [BM, §3] for a quiver: `2` if `b_ij = 0`, `3` if `|b_ij| = 1` (and `0`, i.e. no relation, if
`|b_ij| ≥ 2`, which never happens in finite type). -/
def mB (B : Mat n) (i j : Fin n) : ℕ := if B i j = 0 then 2 else if |B i j| = 1 then 3 else 0

/-- The cycle element `r(i_0, i_1) = x_{i_0} x_{i_1} ⋯ x_{i_{d-2}} x_{i_{d-1}} x_{i_{d-2}} ⋯ x_{i_1}` of the cycle
`w = (i_0, …, i_{d-1})` [BM, §3]. -/
def cycleWord {G : Type*} [Monoid G] (x : Fin n → G) {ℓ : ℕ} (w : Fin ℓ → Fin n) : G :=
  ((List.ofFn w).map x).prod * ((List.ofFn w).tail.dropLast.reverse.map x).prod

/-- Sanity check: for the cycle `(a, b, c, d)`, `r(a, b) = x_a x_b x_c x_d x_c x_b` (cf. [BM, Example 3.4]). -/
example {G : Type*} [Monoid G] (x : Fin n → G) (a b c d : Fin n) :
    cycleWord x ![a, b, c, d] = x a * x b * x c * x d * x c * x b := by
  simp [cycleWord, List.ofFn_succ, mul_assoc]

/-- `w 0 → w 1 → ⋯ → w (ℓ-1) → w 0` is a chordless cycle of `B` all of whose arrows have weight `1`. -/
def IsCycle1 (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop :=
  IsChordlessCycle B w ∧ ∀ i, B (w i) (w (finRotate ℓ i)) = 1

/-- The defining relations (R1), (R2), (R3)(a) of `W(B)` [BM, §3]. -/
def rels (B : Mat n) : Set (FreeGroup (Fin n)) :=
  {r | ∃ i, r = FreeGroup.of i * FreeGroup.of i} ∪
  {r | ∃ i j, i ≠ j ∧ r = (FreeGroup.of i * FreeGroup.of j) ^ mB B i j} ∪
  {r | ∃ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsCycle1 B w ∧ r = cycleWord FreeGroup.of w ^ 2}

/-- **The group `W(B)`** [BM, §3, `W_Γ`]: generators `s_i`, relations (R1), (R2), (R3)(a). -/
abbrev W (B : Mat n) : Type := PresentedGroup (rels B)

/-- The generator `s_i` of `W(B)`. -/
def W.s (B : Mat n) (i : Fin n) : W B := PresentedGroup.of i

/-- `x : Fin n → G` satisfies the defining relations of `W(B)`. -/
structure IsRep {G : Type*} [Group G] (B : Mat n) (x : Fin n → G) : Prop where
  r1 : ∀ i, x i * x i = 1
  r2 : ∀ i j, i ≠ j → (x i * x j) ^ mB B i j = 1
  r3 : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsCycle1 B w → cycleWord x w ^ 2 = 1

section Lift

variable {G : Type*} [Group G]

lemma lift_cycleWord (x : Fin n → G) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    FreeGroup.lift x (cycleWord FreeGroup.of w) = cycleWord x w := by
  simp [cycleWord, map_list_prod, Function.comp_def]

lemma IsRep.lift_rels {B : Mat n} {x : Fin n → G} (h : IsRep B x) :
    ∀ r ∈ rels B, FreeGroup.lift x r = 1 := by
  rintro r ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨ℓ, w, hw, rfl⟩)
  · simpa using h.r1 i
  · simpa using h.r2 i j hij
  · rw [map_pow, lift_cycleWord]; exact h.r3 ℓ w hw

/-- The homomorphism `W(B) → G`, `s_i ↦ x_i`, for `x` satisfying the relations. -/
def IsRep.lift {B : Mat n} {x : Fin n → G} (h : IsRep B x) : W B →* G :=
  PresentedGroup.toGroup h.lift_rels

@[simp] lemma IsRep.lift_s {B : Mat n} {x : Fin n → G} (h : IsRep B x) (i : Fin n) :
    h.lift (W.s B i) = x i :=
  PresentedGroup.toGroup.of h.lift_rels

lemma W.hom_ext {B : Mat n} {φ ψ : W B →* G} (h : ∀ i, φ (W.s B i) = ψ (W.s B i)) : φ = ψ :=
  PresentedGroup.ext h

/-- The generators of `W(B)` satisfy its relations. -/
lemma W.isRep (B : Mat n) : IsRep B (W.s B) := by
  have key : ∀ r ∈ rels B, (PresentedGroup.mk (rels B) r : W B) = 1 := fun r hr =>
    PresentedGroup.one_of_mem hr
  have hof : ∀ r : FreeGroup (Fin n), (PresentedGroup.mk (rels B) r : W B) = FreeGroup.lift (W.s B) r :=
    fun r => by
      induction r using FreeGroup.induction_on with
      | C1 => simp
      | of i => rfl
      | inv_of i ih => simp [ih]
      | mul a b ha hb => simp [ha, hb]
  refine ⟨fun i => ?_, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · have := key _ (Or.inl (Or.inl ⟨i, rfl⟩)); rw [hof] at this; simpa using this
  · have := key _ (Or.inl (Or.inr ⟨i, j, hij, rfl⟩)); rw [hof] at this; simpa using this
  · have := key _ (Or.inr ⟨ℓ, w, hw, rfl⟩); rw [hof, map_pow, lift_cycleWord] at this; exact this

end Lift

/-! ### The Coxeter matrix of a quiver -/

lemma mB_symm {B : Mat n} (hB : IsSkew B) (i j : Fin n) : mB B i j = mB B j i := by
  unfold mB; rw [hB i j]; simp [abs_neg]

lemma mB_ne_one (B : Mat n) (i j : Fin n) : mB B i j ≠ 1 := by
  unfold mB; split_ifs <;> omega

/-- The Coxeter matrix of the underlying graph of the quiver `Q`: `m_ii = 1`, `m_ij = 2` if `q_ij = 0`, `3` if
`|q_ij| = 1`. -/
def coxMat (Q : Mat n) (hQ : IsSkew Q) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j => if i = j then 1 else mB Q i j
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), mB_symm hQ]
  diagonal i := by simp
  off_diagonal i j h := by simp only [Matrix.of_apply, if_neg h]; exact mB_ne_one Q i j

/-- The Weyl group of a simply-laced Dynkin diagram `X_n`, as the Coxeter group of the standard orientation
`X.quiver n` (`m_ij = 3` on the edges of `X_n`, `2` otherwise). -/
abbrev weylGroup (X : FiniteType.DynkinFamily) (n : ℕ) : Type :=
  (coxMat (X.quiver n) (X.quiver_isSkew n)).Group

end BarotMarsh

end QuiverMutation
