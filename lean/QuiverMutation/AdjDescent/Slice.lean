import QuiverMutation.DescentT

/-!
# Slice coordinates (PROOF.md, proof of the Theorem: `P_φ = Δ⁺_Σ`)

`docs/adjacent-descent/PROOF.md`. For a generic `u > 0`, Theorem 2 (`axis_chamber`) gives a section
`k` and a frame `w` with `P_φ = w Δ⁺` (`φ = φ_u`), and `SecFrame.sliceChamber` says that, in the
topological order `σ` of the reflected quiver `Q_k`, the Euler Gram matrix
`G_Σ = Mᵀ U₀ M` of the frame basis `Π_a = w e_{σ a}` (`M = colMat Π`) is upper unitriangular with
nonpositive off-diagonal entries and `quiverOfGram G_Σ = relabel σ (secQ B k)` (the slice quiver
`B_Σ`).

Main result:
* `exists_slice_coords`: there are a skew, upper labelled `B_Σ` and coordinates `T` (here
  `T v = (w⁻¹ v) ∘ σ`, the `Π`-coordinates of `v`) such that `χ_{U(B_Σ)}(T v, T v') = χ_0(v, v')`
  for all `v, v'`, and `T` maps `P_φ` into the positive real roots of `cartan B_Σ`.

The real roots transfer because `cartan B_Σ` is the relabelling of `cartan B` by `σ`
(`cartan_relabel_secQ`: `|secQ B k| = |B|`) and real roots relabel (`isRealRoot_reindex`); the
Gram identity is `M (T v) = w (w⁻¹ v) = v` (`colMat_frame_mulVec`).
-/

namespace QuiverMutation.AdjDescent

open Matrix

variable {n : ℕ}

/-- Real roots under relabelling: if `x` is a real root of `S`, then `x ∘ σ` is a real root of
`S.submatrix σ σ`. -/
lemma isRealRoot_reindex {S : Mat n} {x : Vec n} (hx : IsRealRoot S x) (σ : Equiv.Perm (Fin n)) :
    IsRealRoot (S.submatrix σ σ) (x ∘ σ) := by
  induction hx with
  | simple i =>
    have : (simple i : Vec n) ∘ σ = simple (σ.symm i) := by
      ext a; simp [simple, Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply]
    rw [this]; exact .simple _
  | @reflect i v _ ih =>
    have hb : bil (S.submatrix σ σ) (simple (σ.symm i)) (v ∘ σ) = bil S (simple i) v := by
      rw [bil_simple_left, bil_simple_left]
      simp only [mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply, Function.comp_apply]
      exact Equiv.sum_comp σ (fun c => S i c * v c)
    have : (reflMat S (simple i) *ᵥ v) ∘ σ =
        reflMat (S.submatrix σ σ) (simple (σ.symm i)) *ᵥ (v ∘ σ) := by
      rw [reflMat_mulVec, reflMat_mulVec, hb]
      ext a; simp [simple, Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply]
    rw [this]; exact .reflect _ ih

/-- The frame matrix `M = colMat (w e_{σ a})_a` applied to the reindexed coordinates `x ∘ σ`. -/
lemma colMat_frame_mulVec (w : Mat n) (σ : Equiv.Perm (Fin n)) (x : Vec n) :
    (colMat fun a => w *ᵥ simple (σ a)) *ᵥ (x ∘ σ) = w *ᵥ x := by
  ext i
  have h : ∀ c, (w *ᵥ simple c) i = w i c := fun c => by
    simp [mulVec, dotProduct, simple, Pi.single_apply]
  simp only [mulVec, dotProduct, colMat, of_apply, Function.comp_apply] at h ⊢
  simp only [h]
  exact Equiv.sum_comp σ (fun c => w i c * x c)

/-- `cartan` sees only `|b_ab|`, and the reflected quiver `secQ B k` has the same `|b_ab|` as `B`. -/
lemma cartan_relabel_secQ (B : Mat n) (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    cartan (relabel σ (QuiverMutation.secQ B k)) = (cartan B).submatrix σ σ := by
  ext a b
  simp only [cartan, relabel, submatrix_apply, QuiverMutation.secQ, σ.injective.eq_iff]
  split_ifs <;> simp [abs_neg]

/-- **Slice coordinates** (PROOF.md: "in the coordinates of the basis `Π`, the elements of `P` are
positive real roots of the slice quiver `Q_Σ`, and `χ_0` becomes the Euler form `χ_Σ`"). For a
generic `u > 0` there are a skew, upper labelled `B_Σ` (the slice quiver in its topological order)
and a map `T` with `χ_{U(B_Σ)}(T v, T v') = χ_{U(B)}(v, v')` for all `v, v'`, sending every
`v ∈ P_{φ_u}` to a positive real root of `cartan B_Σ`. -/
theorem exists_slice_coords {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {u : ℝ} (hu : 0 < u)
    (hugen : ∀ x, tu sd x ≠ u) :
    ∃ (Bs : Mat n) (T : Vec n → Vec n), IsSkew Bs ∧ UpperLabelled Bs ∧
      (∀ v v', bil (companion Bs) (T v) (T v') = bil (companion B) v v') ∧
      ∀ v ∈ PosSys B (phiU sd u), IsRealRoot (cartan Bs) (T v) ∧ Nonneg (T v) := by
  obtain ⟨k, w, hk, -, hwf, -, hP, -⟩ := axis_chamber hskew hup hconn hwild sd hu hugen
  obtain ⟨⟨hw, hG1, hG2, -⟩, hq⟩ := hwf.sliceChamber hskew hup hk
  set σ := Tuple.sort (secKey k)
  set M := colMat fun a => w *ᵥ simple (σ a) with hM
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv (isCartanLike_cartan hskew)
  have hMT : ∀ v, M *ᵥ ((N *ᵥ v) ∘ σ) = v := fun v => by
    rw [hM, colMat_frame_mulVec, mulVec_mulVec, hwN, one_mulVec]
  refine ⟨quiverOfGram (Mᵀ * companion B * M), fun v => (N *ᵥ v) ∘ σ,
    quiverOfGram_isSkew _, quiverOfGram_upper hG2, fun v v' => ?_, fun v hv => ?_⟩
  · rw [companion_quiverOfGram hG1, ← bil_mulVec_mulVec, hMT, hMT]
  · rw [hP] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hx' : N *ᵥ (w *ᵥ x) = x := by rw [mulVec_mulVec, hNw, one_mulVec]
    simp only [hx']
    refine ⟨?_, fun i => hx.2 (σ i)⟩
    rw [hq, cartan_relabel_secQ]
    exact isRealRoot_reindex hx.1 σ

end QuiverMutation.AdjDescent
