import Mathlib

/-!
# Computable polynomials as coefficient lists

Mathlib's `Polynomial` is not computable. For the exact oracle we compute with coefficient lists
(`a₀ :: a₁ :: …`) over a commutative ring `R` (`ℤ` or `ℚ`), and relate them to Mathlib polynomials by
`toPoly (a :: l) = C a + X · toPoly l`.

* `add`, `scale`, `mul`, `eval` (Horner), `shift b` (the Taylor shift `f(b + X)`), with
  `toPoly_add`, `toPoly_scale`, `toPoly_mul`, `eval_eq`, `toPoly_shift`.
* `coeffs_pos`: all coefficients positive, matching `CoeffPos`-style statements through `coeff_toPoly`.
-/

namespace QuiverMutation

namespace LP

open Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial of a coefficient list. -/
noncomputable def toPoly : List R → R[X]
  | [] => 0
  | a :: l => C a + X * toPoly l

def add : List R → List R → List R
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: add l m

def scale (c : R) (l : List R) : List R := l.map (c * ·)

def mul : List R → List R → List R
  | [], _ => []
  | a :: l, m => add (scale a m) (0 :: mul l m)

/-- Horner evaluation in an `R`-algebra. -/
def eval {S : Type*} [CommRing S] [Algebra R S] (x : S) : List R → S
  | [] => 0
  | a :: l => algebraMap R S a + x * eval x l

/-- The Taylor shift: the coefficients of `f(b + X)`. -/
def shift (b : R) : List R → List R
  | [] => []
  | a :: l => add [a] (mul [b, 1] (shift b l))

@[simp] lemma toPoly_nil : toPoly ([] : List R) = 0 := rfl
@[simp] lemma toPoly_cons (a : R) (l : List R) : toPoly (a :: l) = C a + X * toPoly l := rfl

lemma toPoly_add : ∀ l m : List R, toPoly (add l m) = toPoly l + toPoly m
  | [], m => by simp [add]
  | a :: l, [] => by simp [add]
  | a :: l, b :: m => by
    simp only [add, toPoly_cons, toPoly_add l m, map_add]; ring

lemma toPoly_scale (c : R) : ∀ l : List R, toPoly (scale c l) = C c * toPoly l
  | [] => by simp [scale]
  | a :: l => by
    have := toPoly_scale c l
    simp only [scale, List.map_cons, toPoly_cons, map_mul] at this ⊢
    rw [this]; ring

lemma toPoly_mul : ∀ l m : List R, toPoly (mul l m) = toPoly l * toPoly m
  | [], m => by simp [mul]
  | a :: l, m => by
    simp only [mul, toPoly_add, toPoly_scale, toPoly_cons, map_zero, zero_add, toPoly_mul l m]; ring

lemma eval_eq {S : Type*} [CommRing S] [Algebra R S] (x : S) :
    ∀ l : List R, eval x l = aeval x (toPoly l)
  | [] => by simp [eval]
  | a :: l => by simp [eval, eval_eq x l]

lemma toPoly_shift (b : R) : ∀ l : List R, toPoly (shift b l) = (toPoly l).comp (C b + X)
  | [] => by simp [shift]
  | a :: l => by
    simp only [shift, toPoly_add, toPoly_mul, toPoly_shift b l, toPoly_cons, toPoly_nil, mul_zero,
      add_zero, map_one, add_comp, C_comp, mul_comp, X_comp]
    ring

/-- The `k`-th coefficient of a list (`0` past the end). -/
lemma coeff_toPoly : ∀ (l : List R) (k : ℕ), (toPoly l).coeff k = l.getD k 0
  | [], k => by simp
  | a :: l, 0 => by simp
  | a :: l, k + 1 => by
    simp [coeff_toPoly l k]

/-- Mapping the coefficients along a ring hom. -/
lemma toPoly_map {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ l : List R, toPoly (l.map f) = (toPoly l).map f
  | [] => by simp
  | a :: l => by simp [toPoly_map f l]

end LP

end QuiverMutation
