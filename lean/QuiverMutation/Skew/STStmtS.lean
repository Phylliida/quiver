import QuiverMutation.Skew.CompanionS
import QuiverMutation.Seeds

/-!
# Reflection products and the statement of Speyer–Thomas for skew-symmetrizable `B⁰` (SKEW, M0 → M1 interface)

* `reflProdS d B r = s_{r 0} ⋯ s_{r (n-1)}` (reflections in real roots, `reflMatS`); `reflProdS_simple`: for the
  simple roots this is the library's `coxeter B` (the product of the simple reflections of `cartan B`).
* `SpeyerThomasS d B⁰`: the statement of [ST, Thm 1.4] for an upper labelled skew-symmetrizable `B⁰` (D. Speyer,
  H. Thomas, *Acyclic cluster algebras revisited*, Abel Symp. 8 (2013), arXiv:1203.0277; the paper treats valued
  quivers throughout). For `d ≡ 1` the conditions are those of the library's `speyerThomas` (`symz 1 B = cartan B`
  for skew `B`, and `reflMatS` is the reflection in a norm-2 vector). Milestone M1 proves
  `∀ d B⁰, IsSymz d B⁰ → UpperLabelled B⁰ → SpeyerThomasS d B⁰`.
  This file only fixes the statement (a `def`, not an assumption).
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The product `s_{r 0} s_{r 1} ⋯ s_{r (n-1)}` of the reflections in the vectors `r a`. -/
def reflProdS (d : Fin n → ℤ) (B : Mat n) (r : Fin n → Vec n) : Mat n :=
  ((List.finRange n).map fun a => reflMatS d B (r a)).prod

/-- For the simple roots, `reflProdS` is the Coxeter element `coxeter B = s_1 ⋯ s_n` of `cartan B`. -/
lemma reflProdS_simple (h : IsSymz d B) : reflProdS d B simple = coxeter B := by
  unfold reflProdS coxeter reflProd
  congr 1
  exact List.map_congr_left fun a _ => reflMatS_simple h a

/-- **Statement of Speyer–Thomas, Theorem 1.4, for skew-symmetrizable `B⁰`**: `n` vectors are the `c`-vectors of a
seed (in some order) iff (1) they are real roots of `cartan B⁰`, (2) same-sign pairs are obtuse for the
symmetrized form, and (3) in some order with the positive vectors first, the product of their reflections is the
Coxeter element. -/
def SpeyerThomasS (d : Fin n → ℤ) (B0 : Mat n) : Prop :=
  ∀ v : Fin n → Vec n,
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) ↔
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (symz d B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProdS d B0 (v ∘ τ) = coxeter B0))

end QuiverMutation.Skew
