import QuiverMutation.Tang.GMat
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Int

/-!
# The Lipschitz obstruction for frozen rows (survey §1.5)

`docs/wiki/OBSTRUCTIONS.md`, rows "Lipschitz obstruction" and "variable multiplication".

An ice quiver is a matrix `X` on `Fin n ⊕ β` (mutable vertices `inl i`, frozen vertices `inr f`); only
mutable vertices are mutated. A **frozen row** of `X` is the vector `q = (X (inr f) (inl j))_j ∈ ℤⁿ` of
arrows between the frozen vertex `f` and the mutable vertices. Mutation at the mutable vertex `k` changes
it by `frozenStep`:
`q'_k = -q_k` and `q'_j = q_j + corr(q_k, b_kj)` for `j ≠ k`, where `B` is the principal (mutable) part.
So, along a fixed word `ks` from a fixed principal part `B`, each frozen row evolves by a map
`frozenMap ks B : ℤⁿ → ℤⁿ` that depends only on that row (`frozenRow_gmutateSeq`).

* `frozenMap_smul`: `frozenMap ks B` is positively homogeneous;
* `frozenMap_lipschitz`, `frozenMap_lipschitzWith`: it is Lipschitz for the sup norm, with the explicit
  constant `lipConst ks B = ∏_t (1 + max_j |(B_t)_{k_t j}|)` along the word;
* `no_frozen_multiplication`, `no_frozen_multiplication_unbounded`: no fixed word, applied to ice
  quivers with fixed principal part whose frozen rows hold an affine encoding `D + x•A + y•C` of two
  integers, can produce `x * y` in a fixed frozen-row entry for all `x, y` (nor `x * x` for an unbounded
  set of `x`).

The obstruction concerns frozen *rows* (frozen × mutable entries). Frozen–frozen entries are not
Lipschitz in the data and *can* multiply: `frozenFrozen_mul` (one mutable vertex, two frozen rows `x`
and `-y`, one mutation gives the frozen–frozen entry `x * y` for `x, y ≥ 0`).
-/

namespace QuiverMutation.Inv

open Matrix Tang

variable {n : ℕ}

/-! ### The induced map on a frozen row -/

/-- Mutation at the mutable vertex `k` acting on a frozen row `q`, for principal part `B`. -/
def frozenStep (B : Mat n) (k : Fin n) (q : Fin n → ℤ) : Fin n → ℤ :=
  fun j => if j = k then -q j else q j + corr (q k) (B k j)

/-- The map induced on a frozen row by the word `ks` (letters applied left to right), starting from
principal part `B`. -/
def frozenMap : List (Fin n) → Mat n → (Fin n → ℤ) → (Fin n → ℤ)
  | [], _, q => q
  | k :: ks, B, q => frozenMap ks (mutate k B) (frozenStep B k q)

section IceQuiver

variable {β : Type*} [DecidableEq β]

/-- The principal part of an ice quiver. -/
def principal (X : Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ) : Mat n := X.submatrix Sum.inl Sum.inl

/-- The frozen row of the frozen vertex `f`. -/
def frozenRow (X : Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ) (f : β) : Fin n → ℤ :=
  fun j => X (Sum.inr f) (Sum.inl j)

theorem principal_gmutate (X : Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ) (k : Fin n) :
    principal (gmutate (Sum.inl k) X) = mutate k (principal X) :=
  gmutate_submatrix ⟨Sum.inl, Sum.inl_injective⟩ X k

theorem frozenRow_gmutate (X : Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ) (k : Fin n) (f : β) :
    frozenRow (gmutate (Sum.inl k) X) f = frozenStep (principal X) k (frozenRow X f) := by
  funext j
  simp only [frozenRow, frozenStep, gmutate_apply, principal, submatrix_apply, Sum.inl.injEq,
    reduceCtorEq, false_or]

/-- **Faithfulness.** Mutating an ice quiver along `ks` (at mutable vertices only) changes each frozen
row by `frozenMap ks B`, where `B` is the initial principal part. -/
theorem frozenRow_gmutateSeq (ks : List (Fin n)) (X : Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ) (f : β) :
    frozenRow (gmutateSeq (ks.map Sum.inl) X) f = frozenMap ks (principal X) (frozenRow X f) := by
  induction ks generalizing X with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, gmutateSeq_cons, ih, frozenRow_gmutate, principal_gmutate]
    rfl

end IceQuiver

/-! ### Positive homogeneity -/

theorem frozenStep_smul (B : Mat n) (k : Fin n) {t : ℤ} (ht : 0 ≤ t) (q : Fin n → ℤ) :
    frozenStep B k (t • q) = t • frozenStep B k q := by
  funext j
  simp only [frozenStep, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · have := corr_mul_mul ht zero_le_one (q k) (B k j)
    rw [one_mul, mul_one] at this
    rw [this]; ring

/-- **Positive homogeneity.** `q ↦ q'` commutes with `q ↦ t • q` for `t ≥ 0`. -/
theorem frozenMap_smul (ks : List (Fin n)) (B : Mat n) {t : ℤ} (ht : 0 ≤ t) (q : Fin n → ℤ) :
    frozenMap ks B (t • q) = t • frozenMap ks B q := by
  induction ks generalizing B q with
  | nil => rfl
  | cons k ks ih => simp only [frozenMap, frozenStep_smul B k ht, ih]

theorem frozenMap_zero (ks : List (Fin n)) (B : Mat n) : frozenMap ks B 0 = 0 := by
  have := frozenMap_smul ks B (le_refl (0 : ℤ)) 0
  simpa using this

/-! ### The Lipschitz bound -/

/-- `max_j |b_kj|`. -/
def rowBound (B : Mat n) (k : Fin n) : ℕ := Finset.univ.sup fun j => (B k j).natAbs

/-- The explicit Lipschitz constant of `frozenMap ks B`: `∏_t (1 + max_j |(B_t)_{k_t j}|)`, where
`B_t` is the principal part before the `t`-th letter `k_t`. -/
def lipConst : List (Fin n) → Mat n → ℕ
  | [], _ => 1
  | k :: ks, B => (1 + rowBound B k) * lipConst ks (mutate k B)

lemma abs_le_rowBound (B : Mat n) (k j : Fin n) : |B k j| ≤ (rowBound B k : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun j => (B k j).natAbs) (Finset.mem_univ j)

lemma abs_pos_sub_pos_le (a b : ℤ) : |pos a - pos b| ≤ |a - b| := abs_max_sub_max_le_abs a b 0

/-- `corr(·, b)` is `|b|`-Lipschitz. -/
lemma abs_corr_sub_le (x x' b : ℤ) : |corr x b - corr x' b| ≤ |b| * |x - x'| := by
  rcases le_total 0 b with hb | hb
  · have e : ∀ z, corr z b = pos z * b := fun z => by
      rw [corr_eq, pos_of_nonpos (neg_nonpos.mpr hb)]; ring
    rw [e, e, ← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_pos_sub_pos_le x x') (abs_nonneg b)
  · have e : ∀ z, corr z b = pos (-z) * b := fun z => by
      rw [corr_eq', pos_of_nonpos hb]; ring
    rw [e, e, ← sub_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
    calc |pos (-x) - pos (-x')| ≤ |-x - -x'| := abs_pos_sub_pos_le _ _
      _ = |x - x'| := by rw [show -x - -x' = -(x - x') by ring, abs_neg]

lemma abs_corr_sub_le_real (x x' b : ℤ) :
    |((corr x b : ℤ) : ℝ) - corr x' b| ≤ |(b : ℝ)| * |(x : ℝ) - x'| := by
  have := abs_corr_sub_le x x' b
  exact_mod_cast this

theorem frozenStep_lipschitz (B : Mat n) (k : Fin n) {q q' : Fin n → ℤ} {d : ℝ}
    (h : ∀ i, |(q i : ℝ) - q' i| ≤ d) (j : Fin n) :
    |(frozenStep B k q j : ℝ) - frozenStep B k q' j| ≤ (1 + rowBound B k) * d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (h k)
  have hR : (0 : ℝ) ≤ rowBound B k := Nat.cast_nonneg _
  simp only [frozenStep]
  split_ifs
  · push_cast
    rw [show -(q j : ℝ) - -(q' j : ℝ) = -((q j : ℝ) - q' j) by ring, abs_neg]
    nlinarith [h j]
  · push_cast
    have hb : |((B k j : ℤ) : ℝ)| ≤ rowBound B k := by exact_mod_cast abs_le_rowBound B k j
    have h1 := abs_corr_sub_le_real (q k) (q' k) (B k j)
    have h2 : |((corr (q k) (B k j) : ℤ) : ℝ) - corr (q' k) (B k j)| ≤ rowBound B k * d :=
      h1.trans (mul_le_mul hb (h k) (abs_nonneg _) hR)
    calc |(q j : ℝ) + corr (q k) (B k j) - (q' j + corr (q' k) (B k j))|
        = |((q j : ℝ) - q' j) + ((corr (q k) (B k j) : ℝ) - corr (q' k) (B k j))| := by ring_nf
      _ ≤ |(q j : ℝ) - q' j| + |((corr (q k) (B k j) : ℤ) : ℝ) - corr (q' k) (B k j)| :=
          abs_add_le _ _
      _ ≤ d + rowBound B k * d := add_le_add (h j) h2
      _ = (1 + rowBound B k) * d := by ring

/-- **Lipschitz bound (real form).** If `|q_i - q'_i| ≤ d` for all `i`, then
`|q̃_j - q̃'_j| ≤ lipConst ks B * d` for all `j`, where `q̃ = frozenMap ks B q`. -/
theorem frozenMap_lipschitz_real (ks : List (Fin n)) (B : Mat n) {q q' : Fin n → ℤ} {d : ℝ}
    (h : ∀ i, |(q i : ℝ) - q' i| ≤ d) (j : Fin n) :
    |(frozenMap ks B q j : ℝ) - frozenMap ks B q' j| ≤ lipConst ks B * d := by
  induction ks generalizing B q q' d with
  | nil => simpa [frozenMap, lipConst] using h j
  | cons k ks ih =>
    have := ih (mutate k B) (frozenStep_lipschitz B k h)
    simp only [frozenMap, lipConst]
    push_cast
    calc _ ≤ _ := this
      _ = _ := by ring

/-- **Lipschitz bound (integer form).** -/
theorem frozenMap_lipschitz (ks : List (Fin n)) (B : Mat n) {q q' : Fin n → ℤ} {d : ℤ}
    (h : ∀ i, |q i - q' i| ≤ d) (j : Fin n) :
    |frozenMap ks B q j - frozenMap ks B q' j| ≤ lipConst ks B * d := by
  have h' : ∀ i, |(q i : ℝ) - q' i| ≤ (d : ℝ) := fun i => by exact_mod_cast h i
  have := frozenMap_lipschitz_real ks B h' j
  exact_mod_cast this

/-- **The Lipschitz obstruction** (OBSTRUCTIONS, "Lipschitz obstruction"). For fixed principal part
`B` and fixed word `ks`, the induced map on frozen rows is Lipschitz for the sup metric on `ℤⁿ`, with
constant `lipConst ks B`. -/
theorem frozenMap_lipschitzWith (ks : List (Fin n)) (B : Mat n) :
    LipschitzWith (lipConst ks B) (frozenMap ks B) := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  rw [NNReal.coe_natCast]
  have hnn : 0 ≤ (lipConst ks B : ℝ) * dist q q' := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
  refine (dist_pi_le_iff hnn).mpr fun j => ?_
  rw [Int.dist_eq]
  refine frozenMap_lipschitz_real ks B (fun i => ?_) j
  rw [← Int.dist_eq]
  exact dist_le_pi_dist q q' i

/-! ### No variable multiplication -/

/-- `max_i |v_i|` for an integer vector. -/
def supAbs (v : Fin n → ℤ) : ℕ := Finset.univ.sup fun i => (v i).natAbs

lemma abs_le_supAbs (v : Fin n → ℤ) (i : Fin n) : |v i| ≤ (supAbs v : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)

/-- On a plane `d + x • a + y • c`, a fixed frozen-row entry grows at most linearly in `|x|, |y|`. -/
theorem frozenMap_plane_bound (ks : List (Fin n)) (B : Mat n) (d a c : Fin n → ℤ) (j : Fin n)
    (x y : ℤ) :
    |frozenMap ks B (d + x • a + y • c) j| ≤
      |frozenMap ks B d j| + lipConst ks B * (supAbs a * |x| + supAbs c * |y|) := by
  have h : ∀ i, |(d + x • a + y • c) i - d i| ≤ supAbs a * |x| + supAbs c * |y| := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show d i + x * a i + y * c i - d i = x * a i + y * c i by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, mul_comm]
    · exact mul_le_mul_of_nonneg_right (abs_le_supAbs a i) (abs_nonneg x)
    · exact mul_le_mul_of_nonneg_right (abs_le_supAbs c i) (abs_nonneg y)
  have := frozenMap_lipschitz ks B h j
  have tri := abs_sub_abs_le_abs_sub (frozenMap ks B (d + x • a + y • c) j) (frozenMap ks B d j)
  linarith

/-- **No multiplication by a frozen-row map.** For fixed `B`, `ks`, an affine encoding
`d + x • a + y • c` and an output coordinate `j`, the identity `q̃_j = x * y` (where
`q̃ = frozenMap ks B (d + x • a + y • c)`) fails on every set `T` of pairs `(x, y)` on which
`min(|x|, |y|)` is unbounded. -/
theorem frozenMap_no_mul (ks : List (Fin n)) (B : Mat n) (d a c : Fin n → ℤ) (j : Fin n)
    (T : Set (ℤ × ℤ)) (hT : ∀ N : ℤ, ∃ z ∈ T, N < |z.1| ∧ N < |z.2|) :
    ¬ ∀ z ∈ T, frozenMap ks B (d + z.1 • a + z.2 • c) j = z.1 * z.2 := by
  intro hmul
  set c0 : ℤ := |frozenMap ks B d j|
  set L : ℤ := (lipConst ks B : ℤ)
  set α : ℤ := (supAbs a : ℤ)
  set γ : ℤ := (supAbs c : ℤ)
  have hc0 : 0 ≤ c0 := abs_nonneg _
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hα : 0 ≤ α := Nat.cast_nonneg _
  have hγ : 0 ≤ γ := Nat.cast_nonneg _
  obtain ⟨⟨x, y⟩, hz, hx, hy⟩ := hT (c0 + L * (α + γ) + 1)
  simp only at hx hy
  have hb := frozenMap_plane_bound ks B d a c j x y
  rw [hmul _ hz, abs_mul] at hb
  -- `hb : |x| |y| ≤ c0 + L (α |x| + γ |y|)`
  have hLα : 0 ≤ L * α := mul_nonneg hL hα
  have hLγ : 0 ≤ L * γ := mul_nonneg hL hγ
  rcases le_total |x| |y| with hxy | hxy
  · have h1 : L * (α * |x| + γ * |y|) ≤ L * (α + γ) * |y| := by
      nlinarith [mul_le_mul_of_nonneg_left hxy hLα]
    have h2 : c0 ≤ c0 * |y| := le_mul_of_one_le_right hc0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hx.le (abs_nonneg y)]
  · have h1 : L * (α * |x| + γ * |y|) ≤ L * (α + γ) * |x| := by
      nlinarith [mul_le_mul_of_nonneg_left hxy hLγ]
    have h2 : c0 ≤ c0 * |x| := le_mul_of_one_le_right hc0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hy.le (abs_nonneg x)]

/-- **The literal form.** No fixed word maps a frozen row `(x, y, 0, …)` (the integers `x, y` in the
fixed mutable columns `a ≠ b`, zeros elsewhere) to a row with `x * y` in a fixed column `c`, for all
integers `x, y`. -/
theorem frozenMap_no_mul_single (ks : List (Fin n)) (B : Mat n) (a b c : Fin n) :
    ¬ ∀ x y : ℤ, frozenMap ks B (Pi.single a x + Pi.single b y) c = x * y := by
  intro h
  refine frozenMap_no_mul ks B 0 (Pi.single a 1) (Pi.single b 1) c Set.univ
    (fun N => ⟨(|N| + 1, |N| + 1), Set.mem_univ _, ?_, ?_⟩) (fun z _ => ?_)
  · simp only; rw [abs_of_pos (by positivity)]; linarith [le_abs_self N]
  · simp only; rw [abs_of_pos (by positivity)]; linarith [le_abs_self N]
  · have e : (0 : Fin n → ℤ) + z.1 • Pi.single a 1 + z.2 • Pi.single b 1 =
        Pi.single a z.1 + Pi.single b z.2 := by
      rw [zero_add, ← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, smul_eq_mul, mul_one,
        mul_one]
    rw [e]; exact h z.1 z.2

/-- **No variable multiplication on frozen rows, unbounded form** (OBSTRUCTIONS, "variable
multiplication"). Fix a principal part `B`, a word `ks`, a frozen vertex `f`, a mutable column `j`,
and an affine encoding `D + x•A + y•C` of two integers `x, y` in the frozen rows (`D, A, C` give one
row per frozen vertex). Let `X x y` be any ice quivers with principal part `B` whose frozen rows are
`D + x•A + y•C` (the frozen–frozen block is arbitrary and may depend on `x, y`). If `T` is a set of
pairs on which `min(|x|, |y|)` is unbounded (e.g. an unbounded set of diagonal pairs `(x, x)`), then
it is not the case that mutating `X x y` along `ks` yields `x * y` in entry `(f, j)` for all
`(x, y) ∈ T`. -/
theorem no_frozen_multiplication_unbounded {β : Type*} [DecidableEq β] (B : Mat n)
    (ks : List (Fin n)) (D A C : β → Fin n → ℤ) (f : β) (j : Fin n)
    (X : ℤ → ℤ → Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ)
    (hX : ∀ x y, principal (X x y) = B) (hXf : ∀ x y g, frozenRow (X x y) g = D g + x • A g + y • C g)
    (T : Set (ℤ × ℤ)) (hT : ∀ N : ℤ, ∃ z ∈ T, N < |z.1| ∧ N < |z.2|) :
    ¬ ∀ z ∈ T, gmutateSeq (ks.map Sum.inl) (X z.1 z.2) (Sum.inr f) (Sum.inl j) = z.1 * z.2 := by
  intro hmul
  refine frozenMap_no_mul ks B (D f) (A f) (C f) j T hT fun z hz => ?_
  have := congrFun (frozenRow_gmutateSeq ks (X z.1 z.2) f) j
  simp only [frozenRow] at this
  rw [← hX z.1 z.2, ← hXf z.1 z.2 f, ← this]
  exact hmul z hz

/-- **No variable multiplication on frozen rows** (OBSTRUCTIONS, "variable multiplication"). With the
notation of `no_frozen_multiplication_unbounded`: no fixed word maps the frozen data encoded as
`D + x•A + y•C` to data with `x * y` in a fixed frozen-row entry, for all integers `x, y`. -/
theorem no_frozen_multiplication {β : Type*} [DecidableEq β] (B : Mat n) (ks : List (Fin n))
    (D A C : β → Fin n → ℤ) (f : β) (j : Fin n) (X : ℤ → ℤ → Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ)
    (hX : ∀ x y, principal (X x y) = B)
    (hXf : ∀ x y g, frozenRow (X x y) g = D g + x • A g + y • C g) :
    ¬ ∀ x y, gmutateSeq (ks.map Sum.inl) (X x y) (Sum.inr f) (Sum.inl j) = x * y := by
  intro h
  refine no_frozen_multiplication_unbounded B ks D A C f j X hX hXf Set.univ
    (fun N => ⟨(|N| + 1, |N| + 1), Set.mem_univ _, ?_, ?_⟩) (fun z _ => h z.1 z.2)
  · simp only; rw [abs_of_pos (by positivity)]; linarith [le_abs_self N]
  · simp only; rw [abs_of_pos (by positivity)]; linarith [le_abs_self N]

/-- **No finite set of words multiplies** (OBSTRUCTIONS, "variable multiplication": "no fixed finite
set of mutation words"). For a finite set `W` of words, an affine encoding `d + x • a + y • c` of a
frozen row and an output column `j`, it is not the case that for all integers `x, y` some word of `W`
produces `x * y` in column `j`. (Pigeonhole: one word would have to work on an unbounded diagonal.) -/
theorem frozenMap_no_mul_finite (B : Mat n) (W : Finset (List (Fin n))) (d a c : Fin n → ℤ)
    (j : Fin n) :
    ¬ ∀ x y : ℤ, ∃ ks ∈ W, frozenMap ks B (d + x • a + y • c) j = x * y := by
  intro h
  have hb : ∀ ks ∈ W, ∃ N : ℤ, ∀ x : ℤ,
      frozenMap ks B (d + x • a + x • c) j = x * x → |x| ≤ N := by
    intro ks _
    by_contra hcon
    push Not at hcon
    refine frozenMap_no_mul ks B d a c j
      {z | frozenMap ks B (d + z.1 • a + z.2 • c) j = z.1 * z.2} (fun N => ?_) (fun z hz => hz)
    obtain ⟨x, hx, hN⟩ := hcon N
    exact ⟨(x, x), hx, hN, hN⟩
  choose! Nf hNf using hb
  set N : ℤ := ∑ ks ∈ W, |Nf ks|
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun ks _ => abs_nonneg (Nf ks)
  obtain ⟨ks, hks, heq⟩ := h (N + 1) (N + 1)
  have h1 := hNf ks hks (N + 1) heq
  have h2 : |Nf ks| ≤ N := Finset.single_le_sum (fun i _ => abs_nonneg (Nf i)) hks
  rw [abs_of_pos (by linarith)] at h1
  linarith [le_abs_self (Nf ks)]

/-- The ice-quiver form of `frozenMap_no_mul_finite`, with the notation of
`no_frozen_multiplication`. -/
theorem no_frozen_multiplication_finite {β : Type*} [DecidableEq β] (B : Mat n)
    (W : Finset (List (Fin n))) (D A C : β → Fin n → ℤ) (f : β) (j : Fin n)
    (X : ℤ → ℤ → Matrix (Fin n ⊕ β) (Fin n ⊕ β) ℤ) (hX : ∀ x y, principal (X x y) = B)
    (hXf : ∀ x y g, frozenRow (X x y) g = D g + x • A g + y • C g) :
    ¬ ∀ x y, ∃ ks ∈ W, gmutateSeq (ks.map Sum.inl) (X x y) (Sum.inr f) (Sum.inl j) = x * y := by
  intro h
  refine frozenMap_no_mul_finite B W (D f) (A f) (C f) j fun x y => ?_
  obtain ⟨ks, hks, heq⟩ := h x y
  refine ⟨ks, hks, ?_⟩
  have := congrFun (frozenRow_gmutateSeq ks (X x y) f) j
  simp only [frozenRow] at this
  rw [← hX x y, ← hXf x y f, ← this]
  exact heq

/-- **Frozen–frozen entries can multiply** (why the obstruction is stated for frozen rows). One mutable
vertex (`B = 0`), two frozen vertices with frozen rows `x` and `-y`; after mutating at the mutable
vertex, the frozen–frozen entry is `x * y` for all `x, y ≥ 0`. -/
theorem frozenFrozen_mul (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let X : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℤ := fun a b =>
      match a, b with
      | Sum.inr 0, Sum.inl 0 => x
      | Sum.inl 0, Sum.inr 0 => -x
      | Sum.inr 1, Sum.inl 0 => -y
      | Sum.inl 0, Sum.inr 1 => y
      | _, _ => 0
    gmutate (Sum.inl 0) X (Sum.inr 0) (Sum.inr 1) = x * y := by
  intro X
  rw [gmutate_apply_of_ne (by simp) (by simp)]
  show 0 + corr x y = x * y
  rw [zero_add, corr, pos_of_nonneg hx, pos_of_nonneg hy]
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  · rw [pos_of_nonpos (by linarith : -x ≤ 0)]; ring

end QuiverMutation.Inv
