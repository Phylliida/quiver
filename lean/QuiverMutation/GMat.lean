import QuiverMutation.NZ
import QuiverMutation.TheoremA

/-!
# `G`-matrices and tropical duality (Nakanishi–Zelevinsky)

For principal coefficients at an acyclic (upper labelled) `B⁰`, the `g`-vectors of the seeds are
defined here by the recursion of [NZ, Prop 1.3]:
`G' = G (J_k + [-ε_k(C) B]_+^{•k})`, where `ε_k(C)` is the common sign of the `k`-th column of `C`
(sign-coherence, `cvec_signCoherent`). For skew-symmetric `B` the factor is `Fᵀ` with
`F = J_k + [ε B]_+^{k•} = 1 + rowE ε k B`, the factor of the `C`-recursion (`mutate_C_eq_mul`).
[NZ, Prop 1.3] shows that this recursion is satisfied by the `g`-vectors of Fomin–Zelevinsky
[FZ IV, Prop 6.6] whenever the `C`-matrices are sign-coherent, so `gmat` is the `G`-matrix of the
literature.

**[NZ, Thm 1.2]** (skew-symmetric case, `gmat_transpose_mul_cmat`): `G_tᵀ C_t = I`. Proof: `F² = 1`.

Consequently the vectors `d_k = U₀^{-T} g_k` form the right `χ₀`-dual basis of the `c`-vectors:
`Dᵀ U₀ C = I` (`dualBasis_spec`); this is the first step of Lemma D (`lem:dual`).

[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The common sign of column `k` (`1` if it is nonnegative, `-1` otherwise). -/
def sgnCol (C : Mat n) (k : Fin n) : ℤ := if ∀ i, 0 ≤ C i k then 1 else -1

/-- A seed with its `G`-matrix. -/
structure SeedG (n : ℕ) extends Seed n where
  /-- The `G`-matrix; its columns are the `g`-vectors. -/
  G : Mat n

/-- Mutation, with the `G`-recursion of [NZ, Prop 1.3]. -/
def SeedG.mutate (k : Fin n) (t : SeedG n) : SeedG n where
  toSeed := t.toSeed.mutate k
  G := t.G * (1 + rowE (sgnCol t.C k) k t.B)ᵀ

/-- The seed with `G`-matrix reached from `(B⁰; I; I)` along `ks`. -/
def seedGOf (B0 : Mat n) (ks : List (Fin n)) : SeedG n :=
  ks.foldl (fun t k => t.mutate k) ⟨⟨B0, 1⟩, 1⟩

/-- The `G`-matrix of the seed `seedOf B0 ks`. -/
def gmat (B0 : Mat n) (ks : List (Fin n)) : Mat n := (seedGOf B0 ks).G

lemma foldl_seedG_toSeed (ks : List (Fin n)) (t : SeedG n) :
    (ks.foldl (fun t k => t.mutate k) t).toSeed = ks.foldl (fun t k => t.mutate k) t.toSeed := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => exact ih (t.mutate k)

@[simp] lemma seedGOf_toSeed (B0 : Mat n) (ks : List (Fin n)) :
    (seedGOf B0 ks).toSeed = seedOf B0 ks := foldl_seedG_toSeed ks _

lemma seedGOf_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    seedGOf B0 (ks ++ [k]) = (seedGOf B0 ks).mutate k := by
  simp [seedGOf, List.foldl_append]

@[simp] lemma gmat_nil (B0 : Mat n) : gmat B0 [] = 1 := rfl

lemma gmat_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    gmat B0 (ks ++ [k]) = gmat B0 ks *
      (1 + rowE (sgnCol (seedOf B0 ks).C k) k (seedOf B0 ks).B)ᵀ := by
  simp only [gmat, seedGOf_append_singleton, SeedG.mutate]
  rw [show (seedGOf B0 ks).C = (seedOf B0 ks).C from congrArg Seed.C (seedGOf_toSeed B0 ks),
    show (seedGOf B0 ks).B = (seedOf B0 ks).B from congrArg Seed.B (seedGOf_toSeed B0 ks)]

/-- `(1 + E)² = 1` for the row perturbation `E = rowE s k B`. -/
lemma one_add_rowE_sq (B : Mat n) (s : ℤ) (k : Fin n) :
    (1 + rowE s k B) * (1 + rowE s k B) = 1 := by
  have hE2 : rowE s k B * rowE s k B = -2 • rowE s k B := by
    ext i j
    rw [mul_rowE_apply]
    simp only [rowE, smul_apply, smul_eq_mul]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  simp only [mul_add, add_mul, mul_one, one_mul, hE2]
  ext i j; simp [two_smul]

/-- The sign of a sign-coherent column. -/
lemma sgnCol_spec {C : Mat n} {k : Fin n} (h : (∀ i, 0 ≤ C i k) ∨ ∀ i, C i k ≤ 0) :
    (sgnCol C k = 1 ∨ sgnCol C k = -1) ∧ ∀ i, 0 ≤ sgnCol C k * C i k := by
  unfold sgnCol
  split_ifs with hn
  · exact ⟨Or.inl rfl, fun i => by simpa using hn i⟩
  · rcases h with h | h
    · exact absurd h hn
    · exact ⟨Or.inr rfl, fun i => by have := h i; linarith⟩

/-- **[NZ, Thm 1.2]** (skew-symmetric case): `G_tᵀ C_t = I`. -/
theorem gmat_transpose_mul_cmat {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : (gmat B0 ks)ᵀ * (seedOf B0 ks).C = 1 := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    set t := seedOf B0 ks
    obtain ⟨hs, hsign⟩ := sgnCol_spec (C := t.C) (k := k) (by
      rcases cvec_signCoherent hskew hup ks k with h | h
      · exact Or.inl h
      · exact Or.inr h)
    rw [gmat_append_singleton, seedOf_append_singleton, mutate_C_eq_mul t k hs hsign,
      transpose_mul, transpose_transpose]
    rw [show (1 + rowE (sgnCol t.C k) k t.B) * (gmat B0 ks)ᵀ * (t.C * (1 + rowE (sgnCol t.C k) k t.B)) =
        (1 + rowE (sgnCol t.C k) k t.B) * ((gmat B0 ks)ᵀ * t.C) * (1 + rowE (sgnCol t.C k) k t.B) by
      simp only [Matrix.mul_assoc]]
    rw [ih, Matrix.mul_one, one_add_rowE_sq]

/-- `C_t` is invertible with inverse `G_tᵀ`. -/
theorem cmat_mul_gmat_transpose {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : (seedOf B0 ks).C * (gmat B0 ks)ᵀ = 1 :=
  mul_eq_one_comm.1 (gmat_transpose_mul_cmat hskew hup ks)

/-- The right `χ₀`-dual basis of the `c`-vectors: `D = U₀^{-T} G`. -/
noncomputable def dualBasis (B0 : Mat n) (ks : List (Fin n)) : Mat n :=
  ((companion B0)ᵀ)⁻¹ * gmat B0 ks

/-- `χ₀(d_k, c_j) = δ_kj`: `Dᵀ U₀ C = I`. -/
theorem dualBasis_spec {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    (dualBasis B0 ks)ᵀ * companion B0 * (seedOf B0 ks).C = 1 := by
  have hU : IsUnit (companion B0).det := by
    rw [det_eq_one_of_unitri (companion_isUnitri B0)]; exact isUnit_one
  unfold dualBasis
  rw [transpose_mul, transpose_nonsing_inv, transpose_transpose,
    Matrix.mul_assoc (gmat B0 ks)ᵀ, nonsing_inv_mul _ hU, Matrix.mul_one,
    gmat_transpose_mul_cmat hskew hup ks]

/-- `U₀ᵀ D = G`. -/
theorem companion_transpose_mul_dualBasis (B0 : Mat n) (ks : List (Fin n)) :
    (companion B0)ᵀ * dualBasis B0 ks = gmat B0 ks := by
  have hU : IsUnit ((companion B0)ᵀ).det := by
    rw [det_transpose, det_eq_one_of_unitri (companion_isUnitri B0)]; exact isUnit_one
  unfold dualBasis
  rw [← Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.one_mul]

end QuiverMutation
