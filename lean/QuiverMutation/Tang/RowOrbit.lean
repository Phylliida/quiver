import QuiverMutation.Basic

/-!
# Row orbits and shared definitions for Tang's reduction (Track Q, milestone Q0)

This file is the interface between the quiver side of Tang's reduction (*Undecidability of quiver
mutation equivalence*, arXiv 2611.00158v2, §§4–8) and its group side (§§2–3). See
`docs/tang-undecidability/BLUEPRINT-Q.md`, §2.6 and §3 (Q0).

* `rowRefl D s` is Tang's row reflection (3.2): `x'_t = x_t − D_st x_s` (with `D_ss = 2` this negates `x_s`).
* `rowAct D ks` applies the letters of `ks` from left to right; `RowOrbit D X Y` says that one word carries
  every row `X a` to `Y a` simultaneously.
* `Dof E` is the matrix `D` attached to a skew matrix `E` (`D_ss = 2`, `D_st = −|E_st|`).
* `EHyp E` bundles the hypotheses on `E` used by the quiver side (§§2.3–2.5 of the blueprint).
* `V4 = Fin 2 × Fin 2` indexes `2 × 2` matrices in Tang's order `(a, b, c, d)`; `bil` is the bilinear form
  with matrix `J` (Tang §2), `refl v` the reflection `z ↦ z − bil v z • v`, `FrameHyp` the hypotheses on the
  reflection normals (§2.7), and `fRow` Tang's row map `f` (§3).

All definitions are computable.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Row reflections and row orbits -/

section RowOrbit

variable {K R : Type*}

/-- The sign `(−1)^b`, with `false ↦ 1`, `true ↦ −1`. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma sgn_false : sgn false = 1 := rfl
@[simp] lemma sgn_true : sgn true = -1 := rfl

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp

/-- Tang's row reflection (3.2) at `s`: `x'_t = x_t − D_st x_s`. -/
def rowRefl (D : Matrix K K ℤ) (s : K) (x : K → ℤ) : K → ℤ := fun t => x t - D s t * x s

/-- The row action of a word, letters applied from left to right. -/
def rowAct (D : Matrix K K ℤ) (ks : List K) (x : K → ℤ) : K → ℤ :=
  ks.foldl (fun x s => rowRefl D s x) x

/-- One word carries every row `X a` to `Y a` (simultaneous orbit). -/
def RowOrbit (D : Matrix K K ℤ) (X Y : R → K → ℤ) : Prop :=
  ∃ ks : List K, ∀ a, rowAct D ks (X a) = Y a

/-- The matrix `D` of a skew matrix `E`: diagonal `2`, off-diagonal `−|E_st|`. -/
def Dof [DecidableEq K] (E : Matrix K K ℤ) : Matrix K K ℤ := fun s t => if s = t then 2 else -|E s t|

@[simp] lemma Dof_self [DecidableEq K] (E : Matrix K K ℤ) (s : K) : Dof E s s = 2 := by simp [Dof]

lemma Dof_of_ne [DecidableEq K] (E : Matrix K K ℤ) {s t : K} (h : s ≠ t) : Dof E s t = -|E s t| := by
  simp [Dof, h]

/-- Hypotheses on `E` used by the quiver side (blueprint §2.3). -/
structure EHyp [Fintype K] (E : Matrix K K ℤ) : Prop where
  skew : ∀ s t, E t s = -E s t
  even : ∀ s t, Even (E s t)
  budget : ∀ s, 2 < ∑ t, |E s t|
  conn : ∀ s t, E s t ≠ 0 ∨ ∃ u, E s u ≠ 0 ∧ E u t ≠ 0
  card : 3 ≤ Fintype.card K

variable (D : Matrix K K ℤ)

@[simp] lemma rowRefl_apply (s : K) (x : K → ℤ) (t : K) : rowRefl D s x t = x t - D s t * x s := rfl

@[simp] lemma rowAct_nil (x : K → ℤ) : rowAct D [] x = x := rfl

@[simp] lemma rowAct_cons (s : K) (ks : List K) (x : K → ℤ) :
    rowAct D (s :: ks) x = rowAct D ks (rowRefl D s x) := rfl

lemma rowAct_append (ks ls : List K) (x : K → ℤ) :
    rowAct D (ks ++ ls) x = rowAct D ls (rowAct D ks x) := by
  simp [rowAct, List.foldl_append]

@[simp] lemma rowAct_singleton (s : K) (x : K → ℤ) : rowAct D [s] x = rowRefl D s x := rfl

lemma rowAct_concat (ks : List K) (s : K) (x : K → ℤ) :
    rowAct D (ks ++ [s]) x = rowRefl D s (rowAct D ks x) := by
  rw [rowAct_append]; rfl

variable {D}

/-- With `D s s = 2`, the row reflection at `s` is an involution. -/
lemma rowRefl_rowRefl {s : K} (h : D s s = 2) (x : K → ℤ) : rowRefl D s (rowRefl D s x) = x := by
  funext t
  simp only [rowRefl_apply, h]
  ring

lemma rowAct_reverse_rowAct (h : ∀ s, D s s = 2) (ks : List K) (x : K → ℤ) :
    rowAct D ks.reverse (rowAct D ks x) = x := by
  induction ks generalizing x with
  | nil => rfl
  | cons s ks ih =>
    rw [List.reverse_cons, rowAct_concat, rowAct_cons, ih, rowRefl_rowRefl (h s)]

lemma rowAct_rowAct_reverse (h : ∀ s, D s s = 2) (ks : List K) (x : K → ℤ) :
    rowAct D ks (rowAct D ks.reverse x) = x := by
  simpa using rowAct_reverse_rowAct h ks.reverse x

/-- Row reflections at two indices with zero mutual entries commute. -/
lemma rowRefl_comm {s s' : K} (h1 : D s s' = 0) (h2 : D s' s = 0) (x : K → ℤ) :
    rowRefl D s (rowRefl D s' x) = rowRefl D s' (rowRefl D s x) := by
  funext t
  simp only [rowRefl_apply, h1, h2]
  ring

variable (D)

lemma rowRefl_add (s : K) (x y : K → ℤ) : rowRefl D s (x + y) = rowRefl D s x + rowRefl D s y := by
  funext t; simp only [rowRefl_apply, Pi.add_apply]; ring

lemma rowRefl_smul (s : K) (c : ℤ) (x : K → ℤ) : rowRefl D s (c • x) = c • rowRefl D s x := by
  funext t; simp only [rowRefl_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma rowRefl_zero (s : K) : rowRefl D s 0 = 0 := by
  funext t; simp

lemma rowAct_add (ks : List K) (x y : K → ℤ) :
    rowAct D ks (x + y) = rowAct D ks x + rowAct D ks y := by
  induction ks generalizing x y with
  | nil => rfl
  | cons s ks ih => simp only [rowAct_cons, rowRefl_add, ih]

lemma rowAct_smul (ks : List K) (c : ℤ) (x : K → ℤ) : rowAct D ks (c • x) = c • rowAct D ks x := by
  induction ks generalizing x with
  | nil => rfl
  | cons s ks ih => simp only [rowAct_cons, rowRefl_smul, ih]

lemma rowAct_zero (ks : List K) : rowAct D ks 0 = 0 := by
  simpa using rowAct_smul D ks 0 0

lemma rowAct_neg (ks : List K) (x : K → ℤ) : rowAct D ks (-x) = -rowAct D ks x := by
  simpa using rowAct_smul D ks (-1) x

lemma rowAct_sum {ι : Type*} (s : Finset ι) (ks : List K) (f : ι → K → ℤ) :
    rowAct D ks (∑ i ∈ s, f i) = ∑ i ∈ s, rowAct D ks (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rowAct_zero D ks
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rowAct_add, ih]

end RowOrbit

/-! ### `2 × 2` matrices as vectors, the form `J`, reflections, and the row map `f` -/

section Frame

/-- Index type of the entries of a `2 × 2` matrix, in Tang's order `(a, b, c, d)`. -/
abbrev V4 := Fin 2 × Fin 2

/-- The bilinear form with matrix `J` (Tang §2): `bil (vec g) (vec X) = tr (adj g · X)`. -/
def bil (x y : V4 → ℤ) : ℤ := x (0,0) * y (1,1) - x (0,1) * y (1,0) - x (1,0) * y (0,1) + x (1,1) * y (0,0)

/-- `J x`, so that `bil x y = ∑ q, jvec x q * y q`. -/
def jvec (x : V4 → ℤ) : V4 → ℤ := fun q => ![![x (1,1), -x (1,0)], ![-x (0,1), x (0,0)]] q.1 q.2

/-- The reflection `z ↦ z − bil v z • v` as a matrix. -/
def refl (v : V4 → ℤ) : Matrix V4 V4 ℤ := fun a b => (if a = b then 1 else 0) - v a * jvec v b

/-- Hypotheses on the reflection normals (blueprint §2.7). -/
structure FrameHyp (m : ℕ) (v : Fin m → V4 → ℤ) : Prop where
  two : 2 ≤ m
  norm : ∀ i, bil (v i) (v i) = 2
  mod4 : ∀ i j, bil (v i) (v j) % 4 = 2
  span : ∀ z, (∀ i, bil z (v i) = 0) → z = 0

/-- Tang's row map `f`: `f(z)_{(i,b)} = (−1)^b · bil z (v i)`. -/
def fRow {m : ℕ} (v : Fin m → V4 → ℤ) (z : V4 → ℤ) : Fin m × Bool → ℤ :=
  fun t => sgn t.2 * bil z (v t.1)

lemma sum_V4 (f : V4 → ℤ) : ∑ q, f q = f (0,0) + f (0,1) + f (1,0) + f (1,1) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]
  ring

lemma bil_eq_sum (x y : V4 → ℤ) : bil x y = ∑ q, jvec x q * y q := by
  rw [sum_V4]
  simp [bil, jvec]
  ring

lemma bil_comm (x y : V4 → ℤ) : bil x y = bil y x := by
  simp only [bil]; ring

lemma bil_add_left (x x' y : V4 → ℤ) : bil (x + x') y = bil x y + bil x' y := by
  simp only [bil, Pi.add_apply]; ring

lemma bil_add_right (x y y' : V4 → ℤ) : bil x (y + y') = bil x y + bil x y' := by
  simp only [bil, Pi.add_apply]; ring

lemma bil_smul_left (c : ℤ) (x y : V4 → ℤ) : bil (c • x) y = c * bil x y := by
  simp only [bil, Pi.smul_apply, smul_eq_mul]; ring

lemma bil_smul_right (c : ℤ) (x y : V4 → ℤ) : bil x (c • y) = c * bil x y := by
  simp only [bil, Pi.smul_apply, smul_eq_mul]; ring

lemma bil_sub_right (x y y' : V4 → ℤ) : bil x (y - y') = bil x y - bil x y' := by
  simp only [bil, Pi.sub_apply]; ring

lemma refl_mulVec (v z : V4 → ℤ) : refl v *ᵥ z = z - bil v z • v := by
  funext a
  have h1 : ∑ b, (if a = b then (1 : ℤ) else 0) * z b = z a := by
    simp [ite_mul]
  have h2 : ∑ b, v a * jvec v b * z b = v a * bil v z := by
    rw [bil_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [mulVec, dotProduct, refl, sub_mul, Finset.sum_sub_distrib, h1, h2, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma fRow_add {m : ℕ} (v : Fin m → V4 → ℤ) (z z' : V4 → ℤ) :
    fRow v (z + z') = fRow v z + fRow v z' := by
  funext t; simp only [fRow, bil_add_left, Pi.add_apply]; ring

lemma fRow_smul {m : ℕ} (v : Fin m → V4 → ℤ) (c : ℤ) (z : V4 → ℤ) :
    fRow v (c • z) = c • fRow v z := by
  funext t; simp only [fRow, bil_smul_left, Pi.smul_apply, smul_eq_mul]; ring

lemma fRow_zero {m : ℕ} (v : Fin m → V4 → ℤ) : fRow v 0 = 0 := by
  simpa using fRow_smul v 0 0

lemma fRow_sum {m : ℕ} (v : Fin m → V4 → ℤ) {ι : Type*} (s : Finset ι) (f : ι → V4 → ℤ) :
    fRow v (∑ i ∈ s, f i) = ∑ i ∈ s, fRow v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fRow_zero v
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fRow_add, ih]

end Frame

end Tang
