import QuiverMutation.FPSTData.Dynkin
import QuiverMutation.CKFin.BGP
import QuiverMutation.CKFin.Atilde

/-!
# 2-finite quivers and Dynkin types (FZFT, milestone M1)

[FZII] S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math. 154
(2003), arXiv:math/0208229, §8 (`docs/papers/fomin-zelevinsky-II-math0208229/caII.tex`).

* `TwoFiniteFZ B`: the definition of [FZII, §8] — every matrix `B'` mutation equivalent to `B` satisfies
  `|b'_ij b'_ji| ≤ 3`. For a skew-symmetric integer matrix this is `|b'_ij| ≤ 1`, our working form
  `TwoFinite B` (`twoFiniteFZ_iff`).
* invariance under mutation equivalence (`TwoFinite.of_mutEquiv`) and passage to full subquivers
  (`TwoFinite.submatrix`): mutation at vertices of an injection `f` commutes with `submatrix f f`
  (`submatrix_mutateSeq`).
* `DynkinFamily` (`A`, `D`, `E`), the standard orientations `DynkinFamily.quiver X n`
  (`FPSTData.dynA/dynD/dynE`: a path `0 → 1 → ⋯`, for `D` and `E` with one extra arrow), the valid ranks
  (`A_n`, `n ≥ 1`; `D_n`, `n ≥ 4`; `E_6, E_7, E_8`), and `IsOrientationOf X Q`: `Q` is an orientation of the
  Dynkin diagram `X_n` (same underlying graph up to relabelling).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-! ### 2-finiteness -/

/-- **2-finite** [FZII, §8]: every matrix mutation equivalent to `B` (mutations followed by a simultaneous
permutation of rows and columns) satisfies `|b'_ij b'_ji| ≤ 3`. -/
def TwoFiniteFZ (B : Mat n) : Prop := ∀ B' : Mat n, MutEquiv B B' → ∀ i j, |B' i j * B' j i| ≤ 3

/-- Working form of 2-finiteness for skew-symmetric matrices: all entries of all mutations are in `[-1, 1]`. -/
def TwoFinite (B : Mat n) : Prop := ∀ (ks : List (Fin n)) (i j : Fin n), |mutateSeq ks B i j| ≤ 1

lemma mutEquiv_mutateSeq (B : Mat n) (ks : List (Fin n)) : MutEquiv B (mutateSeq ks B) :=
  ⟨ks, 1, by rw [relabel_one]⟩

lemma mutEquiv_refl (B : Mat n) : MutEquiv B B := mutEquiv_mutateSeq B []

lemma mutEquiv_relabel (B : Mat n) (σ : Equiv.Perm (Fin n)) : MutEquiv (relabel σ B) B :=
  ⟨[], σ, rfl⟩

lemma abs_le_one_of_sq {x : ℤ} (h : |x * x| ≤ 3) : |x| ≤ 1 := by
  rw [abs_mul] at h
  by_contra hc
  push Not at hc
  nlinarith [abs_nonneg x]

/-- For skew-symmetric matrices the two definitions agree. -/
theorem twoFiniteFZ_iff {B : Mat n} (hB : IsSkew B) : TwoFiniteFZ B ↔ TwoFinite B := by
  constructor
  · intro h ks i j
    have hs := mutateSeq_isSkew ks hB
    have := h _ (mutEquiv_mutateSeq B ks) i j
    rw [hs i j, mul_neg, abs_neg] at this
    exact abs_le_one_of_sq this
  · rintro h B' ⟨ks, π, hks⟩ i j
    have e : ∀ a b, B' a b = mutateSeq ks B (π.symm a) (π.symm b) := fun a b => by
      rw [hks]; simp
    rw [e, e, abs_mul]
    have h1 := h ks (π.symm i) (π.symm j)
    have h2 := h ks (π.symm j) (π.symm i)
    nlinarith [abs_nonneg (mutateSeq ks B (π.symm i) (π.symm j)),
      abs_nonneg (mutateSeq ks B (π.symm j) (π.symm i))]

lemma TwoFinite.abs_le {B : Mat n} (h : TwoFinite B) (i j : Fin n) : |B i j| ≤ 1 := h [] i j

lemma TwoFinite.mutateSeq {B : Mat n} (h : TwoFinite B) (ks : List (Fin n)) :
    TwoFinite (QuiverMutation.mutateSeq ks B) := fun ls i j => by
  rw [← mutateSeq_append]; exact h _ i j

lemma TwoFinite.mutate {B : Mat n} (h : TwoFinite B) (k : Fin n) : TwoFinite (QuiverMutation.mutate k B) :=
  h.mutateSeq [k]

lemma TwoFinite.relabel {B : Mat n} (h : TwoFinite B) (σ : Equiv.Perm (Fin n)) :
    TwoFinite (QuiverMutation.relabel σ B) := fun ks i j => by
  have e := relabel_mutateSeq σ ks B
  rw [← e, relabel_apply]
  exact h _ _ _

lemma TwoFinite.of_relabel {B : Mat n} {σ : Equiv.Perm (Fin n)}
    (h : TwoFinite (QuiverMutation.relabel σ B)) : TwoFinite B := by
  have := h.relabel σ.symm
  rwa [relabel_symm] at this

/-- **2-finiteness is a property of the mutation class.** -/
theorem TwoFinite.of_mutEquiv {B B' : Mat n} (h : TwoFinite B) (hm : MutEquiv B B') : TwoFinite B' := by
  obtain ⟨ks, π, hks⟩ := hm
  have h1 : TwoFinite (QuiverMutation.relabel π B') := hks ▸ h.mutateSeq ks
  exact h1.of_relabel

lemma TwoFinite.entry {B : Mat n} (h : TwoFinite B) (i j : Fin n) :
    B i j = -1 ∨ B i j = 0 ∨ B i j = 1 := by
  have := h.abs_le i j
  rw [_root_.abs_le] at this
  omega

/-! ### Full subquivers -/

section Submatrix

variable {m : ℕ}

/-- Mutation at a vertex of an injection `f` commutes with taking the full subquiver on `f`. -/
lemma submatrix_mutate {f : Fin m → Fin n} (hf : Function.Injective f) (k : Fin m) (B : Mat n) :
    (QuiverMutation.mutate (f k) B).submatrix f f = QuiverMutation.mutate k (B.submatrix f f) := by
  ext a b
  simp only [submatrix_apply, QuiverMutation.mutate, hf.eq_iff]

lemma submatrix_mutateSeq {f : Fin m → Fin n} (hf : Function.Injective f) (ks : List (Fin m)) (B : Mat n) :
    (QuiverMutation.mutateSeq (ks.map f) B).submatrix f f = QuiverMutation.mutateSeq ks (B.submatrix f f) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, mutateSeq_cons]
    rw [ih, submatrix_mutate hf]

lemma isSkew_submatrix {B : Mat n} (hB : IsSkew B) (f : Fin m → Fin n) : IsSkew (B.submatrix f f) :=
  fun a b => hB (f a) (f b)

/-- **Full subquivers of 2-finite quivers are 2-finite** [FZII, §9]. -/
theorem TwoFinite.submatrix {B : Mat n} (h : TwoFinite B) {f : Fin m → Fin n} (hf : Function.Injective f) :
    TwoFinite (B.submatrix f f) := fun ks i j => by
  rw [← submatrix_mutateSeq hf]
  exact h _ _ _

end Submatrix

/-! ### Dynkin families -/

/-- The simply-laced Dynkin families. -/
inductive DynkinFamily where
  | A
  | D
  | E
  deriving DecidableEq

namespace DynkinFamily

/-- The standard orientation of the Dynkin diagram `X_n`: `A_n` is the path `0 → 1 → ⋯ → n-1`; `D_n` the path
`0 → ⋯ → n-2` and the arrow `n-3 → n-1`; `E_n` the path `0 → ⋯ → n-2` and the arrow `n-4 → n-1`. -/
def quiver : DynkinFamily → (n : ℕ) → Mat n
  | A, n => FPSTData.dynA n
  | D, n => FPSTData.dynD n
  | E, n => FPSTData.dynE n

/-- The Dynkin diagrams `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E_6`, `E_7`, `E_8`. -/
def Valid : DynkinFamily → ℕ → Prop
  | A, n => 1 ≤ n
  | D, n => 4 ≤ n
  | E, n => n = 6 ∨ n = 7 ∨ n = 8

lemma quiver_isSkew (X : DynkinFamily) (n : ℕ) : IsSkew (X.quiver n) := by
  cases X
  · exact FPSTData.dynA_isSkew n
  · exact FPSTData.dynD_isSkew n
  · exact FPSTData.dynE_isSkew n

lemma quiver_upper (X : DynkinFamily) (n : ℕ) : UpperLabelled (X.quiver n) := by
  cases X
  · exact FPSTData.dynA_upper n
  · exact FPSTData.dynD_upper n
  · exact FPSTData.dynE_upper n

end DynkinFamily

/-- `Q` is an orientation of the Dynkin diagram `X_n`: it is skew-symmetric and, after a relabelling, has
the same underlying weighted graph as the standard orientation `X.quiver n`. -/
def IsOrientationOf (X : DynkinFamily) (Q : Mat n) : Prop :=
  IsSkew Q ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j, |Q (σ i) (σ j)| = |X.quiver n i j|

lemma isOrientationOf_quiver (X : DynkinFamily) (n : ℕ) : IsOrientationOf X (X.quiver n) :=
  ⟨X.quiver_isSkew n, 1, fun _ _ => rfl⟩

end FiniteType

end QuiverMutation
