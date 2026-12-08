import QuiverMutation.Basic

/-!
# Beineke–Brüstle–Hille, basic layer: cyclic triangles and their mutations

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), §1–§2.

The paper's quiver `Q(x, y, z)` has `x` arrows `1 → 2`, `y` arrows `2 → 3` and `z` arrows `3 → 1`.
With vertices `0, 1, 2` this is `cycQ x y z` (`B 0 1 = x`, `B 1 2 = y`, `B 2 0 = z`). Every skew
`B : Mat 3` is `cycQ (B 0 1) (B 1 2) (B 2 0)` (`eq_cycQ_of_isSkew`); negative entries reverse arrows.

* `SignedTri a b c B`: `B` is `cycQ a b c` or the reversed quiver `cycQ (-a) (-b) (-c)`.
* Mutation rule (paper §1, the picture of `μ₂ Q`): if the two edges at vertex `k` carry positive
  weights, mutation at `k` replaces the weight of the opposite edge by (product of the other two) minus
  itself and reverses the orientation (`SignedTri.mutate0/1/2`). No relabelling is needed.
* `isAcyclic_cycQ_iff`: `cycQ a b c` is acyclic iff it is not cyclically oriented.
* `markovC x y z = x² + y² + z² − xyz`, the Markov constant.
-/

namespace QuiverMutation.BBH

open QuiverMutation Matrix

/-- The quiver `Q(x, y, z)` of the paper: `x` arrows `0 → 1`, `y` arrows `1 → 2`, `z` arrows `2 → 0`. -/
def cycQ (x y z : ℤ) : Mat 3 := !![0, x, -z; -x, 0, y; z, -y, 0]

/-- The Markov constant `C(x, y, z) = x² + y² + z² − xyz` (BBH §1). -/
def markovC (x y z : ℤ) : ℤ := x ^ 2 + y ^ 2 + z ^ 2 - x * y * z

lemma markovC_comm12 (x y z : ℤ) : markovC y x z = markovC x y z := by unfold markovC; ring
lemma markovC_comm23 (x y z : ℤ) : markovC x z y = markovC x y z := by unfold markovC; ring
lemma markovC_rot (x y z : ℤ) : markovC y z x = markovC x y z := by unfold markovC; ring

@[simp] lemma cycQ_01 (x y z : ℤ) : cycQ x y z 0 1 = x := rfl
@[simp] lemma cycQ_12 (x y z : ℤ) : cycQ x y z 1 2 = y := rfl
@[simp] lemma cycQ_20 (x y z : ℤ) : cycQ x y z 2 0 = z := rfl

lemma cycQ_isSkew (x y z : ℤ) : IsSkew (cycQ x y z) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [cycQ]

lemma eq_cycQ_of_isSkew {B : Mat 3} (hB : IsSkew B) : B = cycQ (B 0 1) (B 1 2) (B 2 0) := by
  have h00 := hB 0 0; have h11 := hB 1 1; have h22 := hB 2 2
  have h10 := hB 0 1; have h21 := hB 1 2; have h02 := hB 2 0
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycQ] <;> omega

lemma neg_cycQ (x y z : ℤ) : -cycQ x y z = cycQ (-x) (-y) (-z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycQ]

/-! ### Mutation of `cycQ` -/

lemma mutate_zero_cycQ (x y z : ℤ) :
    mutate 0 (cycQ x y z) = cycQ (-x) (y + pos (-x) * pos (-z) - pos x * pos z) (-z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mutate, cycQ] <;> ring

lemma mutate_one_cycQ (x y z : ℤ) :
    mutate 1 (cycQ x y z) = cycQ (-x) (-y) (z + pos (-x) * pos (-y) - pos x * pos y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mutate, cycQ] <;> ring

lemma mutate_two_cycQ (x y z : ℤ) :
    mutate 2 (cycQ x y z) = cycQ (x + pos (-y) * pos (-z) - pos y * pos z) (-y) (-z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mutate, cycQ] <;> ring

lemma pos_of_nonneg {x : ℤ} (h : 0 ≤ x) : pos x = x := max_eq_left h
lemma pos_of_nonpos {x : ℤ} (h : x ≤ 0) : pos x = 0 := max_eq_right h

/-- `B` is the cyclic triangle with weights `(a, b, c)` in one of the two orientations. -/
def SignedTri (a b c : ℤ) (B : Mat 3) : Prop := B = cycQ a b c ∨ B = cycQ (-a) (-b) (-c)

lemma signedTri_cycQ (a b c : ℤ) : SignedTri a b c (cycQ a b c) := Or.inl rfl

lemma SignedTri.isSkew {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) : IsSkew B := by
  rcases h with rfl | rfl <;> exact cycQ_isSkew _ _ _

/-- Mutation at vertex `0` (opposite the edge `1 — 2`): `b ↦ ac − b`. -/
lemma SignedTri.mutate0 {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) (ha : 0 < a) (hc : 0 < c) :
    SignedTri a (a * c - b) c (mutate 0 B) := by
  rcases h with rfl | rfl
  · right
    rw [mutate_zero_cycQ, pos_of_nonpos (by omega : -a ≤ 0), pos_of_nonneg ha.le,
      pos_of_nonneg hc.le]
    congr 1; ring
  · left
    rw [mutate_zero_cycQ]; simp only [neg_neg]
    rw [pos_of_nonneg ha.le, pos_of_nonneg hc.le, pos_of_nonpos (by omega : -a ≤ 0),
      pos_of_nonpos (by omega : -c ≤ 0)]
    congr 1; ring

/-- Mutation at vertex `1` (opposite the edge `2 — 0`): `c ↦ ab − c`. -/
lemma SignedTri.mutate1 {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) (ha : 0 < a) (hb : 0 < b) :
    SignedTri a b (a * b - c) (mutate 1 B) := by
  rcases h with rfl | rfl
  · right
    rw [mutate_one_cycQ, pos_of_nonpos (by omega : -a ≤ 0), pos_of_nonneg ha.le,
      pos_of_nonneg hb.le]
    congr 1; ring
  · left
    rw [mutate_one_cycQ]; simp only [neg_neg]
    rw [pos_of_nonneg ha.le, pos_of_nonneg hb.le, pos_of_nonpos (by omega : -a ≤ 0),
      pos_of_nonpos (by omega : -b ≤ 0)]
    congr 1; ring

/-- Mutation at vertex `2` (opposite the edge `0 — 1`): `a ↦ bc − a`. -/
lemma SignedTri.mutate2 {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) (hb : 0 < b) (hc : 0 < c) :
    SignedTri (b * c - a) b c (mutate 2 B) := by
  rcases h with rfl | rfl
  · right
    rw [mutate_two_cycQ, pos_of_nonpos (by omega : -b ≤ 0), pos_of_nonneg hb.le,
      pos_of_nonneg hc.le]
    congr 1; ring
  · left
    rw [mutate_two_cycQ]; simp only [neg_neg]
    rw [pos_of_nonneg hb.le, pos_of_nonneg hc.le, pos_of_nonpos (by omega : -b ≤ 0),
      pos_of_nonpos (by omega : -c ≤ 0)]
    congr 1; ring

/-! ### Relabelling and negation -/

/-- The rotation `0 ↦ 1 ↦ 2 ↦ 0`. -/
def rot : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

lemma relabel_rot_cycQ (a b c : ℤ) : relabel rot (cycQ a b c) = cycQ b c a := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma relabel_swap02_cycQ (a b c : ℤ) :
    relabel (Equiv.swap 0 2) (cycQ a b c) = cycQ (-b) (-a) (-c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycQ, Equiv.swap_apply_def]

lemma SignedTri.rot {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) :
    SignedTri b c a (relabel rot B) := by
  rcases h with rfl | rfl
  · left; exact relabel_rot_cycQ _ _ _
  · right; exact relabel_rot_cycQ _ _ _

lemma SignedTri.swap {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) :
    SignedTri b a c (relabel (Equiv.swap 0 2) B) := by
  rcases h with rfl | rfl
  · right; exact relabel_swap02_cycQ _ _ _
  · left; rw [relabel_swap02_cycQ]; simp only [neg_neg]

/-- Mutation-acyclicity is invariant under relabelling (local copy of `SmallSeed`'s lemma). -/
lemma mutationAcyclic_relabel {n : ℕ} {B : Mat n} (h : MutationAcyclic B) (π : Equiv.Perm (Fin n)) :
    MutationAcyclic (relabel π B) := by
  obtain ⟨ks, hks⟩ := h
  refine ⟨ks.map π.symm, ?_⟩
  have := relabel_mutateSeq π (ks.map π.symm) B
  rw [List.map_map, show (π ∘ π.symm) = id from funext fun x => by simp, List.map_id] at this
  rw [← this]
  exact (isAcyclic_relabel_iff π _).2 hks

lemma mutationAcyclic_relabel_iff {n : ℕ} (B : Mat n) (π : Equiv.Perm (Fin n)) :
    MutationAcyclic (relabel π B) ↔ MutationAcyclic B := by
  refine ⟨fun h => ?_, fun h => mutationAcyclic_relabel h π⟩
  have := mutationAcyclic_relabel h π.symm
  rwa [relabel_relabel, show π.symm.trans π = 1 from by ext; simp, relabel_one] at this

lemma mutationAcyclic_of_mutate {n : ℕ} {B : Mat n} (k : Fin n) (h : MutationAcyclic (mutate k B)) :
    MutationAcyclic B := by
  obtain ⟨ks, hks⟩ := h; exact ⟨k :: ks, hks⟩

/-! ### Acyclicity of `cycQ` -/

/-- A cyclically oriented triangle is not acyclic. -/
lemma not_isAcyclic_cycQ {a b c : ℤ} (h : (0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0)) :
    ¬ IsAcyclic (cycQ a b c) := by
  rintro ⟨σ, hσ⟩
  have h01 := hσ 0 1 (by decide)
  have h12 := hσ 1 2 (by decide)
  have h02 := hσ 0 2 (by decide)
  have i01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have i12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have i02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  simp only [relabel_apply] at h01 h12 h02
  generalize σ 0 = p at *
  generalize σ 1 = q at *
  generalize σ 2 = r at *
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp_all [cycQ] <;> omega

lemma isAcyclic_cycQ_std {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 0) :
    IsAcyclic (cycQ a b c) := by
  refine ⟨1, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [cycQ] <;> omega

lemma isAcyclic_cycQ_of_rot {a b c : ℤ} (h : IsAcyclic (cycQ b c a)) : IsAcyclic (cycQ a b c) := by
  rw [← relabel_rot_cycQ] at h; exact (isAcyclic_relabel_iff _ _).1 h

lemma isAcyclic_cycQ_of_swap {a b c : ℤ} (h : IsAcyclic (cycQ (-b) (-a) (-c))) :
    IsAcyclic (cycQ a b c) := by
  rw [← relabel_swap02_cycQ] at h; exact (isAcyclic_relabel_iff _ _).1 h

/-- A triangle that is not cyclically oriented is acyclic. -/
lemma isAcyclic_cycQ {a b c : ℤ} (h : ¬ ((0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0))) :
    IsAcyclic (cycQ a b c) := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;>
  rcases lt_trichotomy b 0 with hb | hb | hb <;>
  rcases lt_trichotomy c 0 with hc | hc | hc <;>
  first
  | (exfalso; apply h; omega)
  | exact isAcyclic_cycQ_std (by omega) (by omega) (by omega)
  | exact isAcyclic_cycQ_of_rot (isAcyclic_cycQ_std (by omega) (by omega) (by omega))
  | exact isAcyclic_cycQ_of_rot (isAcyclic_cycQ_of_rot
      (isAcyclic_cycQ_std (by omega) (by omega) (by omega)))
  | exact isAcyclic_cycQ_of_swap (isAcyclic_cycQ_std (by omega) (by omega) (by omega))
  | exact isAcyclic_cycQ_of_swap (isAcyclic_cycQ_of_rot
      (isAcyclic_cycQ_std (by omega) (by omega) (by omega)))
  | exact isAcyclic_cycQ_of_swap (isAcyclic_cycQ_of_rot (isAcyclic_cycQ_of_rot
      (isAcyclic_cycQ_std (by omega) (by omega) (by omega))))

/-- **Acyclicity of a three-vertex quiver**: `cycQ a b c` is acyclic iff it is not cyclically
oriented. -/
theorem isAcyclic_cycQ_iff (a b c : ℤ) :
    IsAcyclic (cycQ a b c) ↔ ¬ ((0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0)) :=
  ⟨fun h hc => not_isAcyclic_cycQ hc h, isAcyclic_cycQ⟩

lemma SignedTri.not_isAcyclic {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : ¬ IsAcyclic B := by
  rcases h with rfl | rfl
  · exact not_isAcyclic_cycQ (Or.inl ⟨ha, hb, hc⟩)
  · exact not_isAcyclic_cycQ (Or.inr ⟨by omega, by omega, by omega⟩)

lemma SignedTri.isAcyclic {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B)
    (hn : ¬ ((0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0))) : IsAcyclic B := by
  rcases h with rfl | rfl
  · exact isAcyclic_cycQ hn
  · exact isAcyclic_cycQ (by omega)

end QuiverMutation.BBH
