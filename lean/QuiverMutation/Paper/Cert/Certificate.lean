import QuiverMutation.Paper.Cert.Coxeter
import QuiverMutation.SeedOrder

/-!
# Paper §2.2: frames, Speyer–Thomas (Theorem 2.7) and the certificate (Proposition 2.6)

* `realRoot_sign`: every real root of an Euler matrix is positive or negative, not both ([Kac], library).
* `frame_cox` (eq. (2.6)): `c_U = L⁻¹ Φ L`; `frame_reflProd`: the reflections in the columns of `L`
  multiply, in order, to `Φ`; `frame_coxPow`: `±Φ^k L` is again a frame.
* `thm_2_7`: Speyer–Thomas [ST, Thm 1.4] in the paper's form, derived from the library `speyerThomas'`.
* `prop_2_6`: the certificate (an iff).
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- §2.2 (from [Kac, Prop 5.1]): every real root of an Euler matrix `E` is positive or negative, and not
both. -/
theorem realRoot_sign {E : Mat n} (hE : IsEuler E) {v : Vec n} (hv : IsRealRoot (E + Eᵀ) v) :
    (Nonneg v ∨ Nonpos v) ∧ ¬ (Nonneg v ∧ Nonpos v) := by
  rw [← hE.cartan_eq] at hv
  exact realRoot_nonneg_xor hE.skew hv

lemma IsEuler.cartanLike {E : Mat n} (hE : IsEuler E) : IsCartanLike (E + Eᵀ) := isCartanLike_G hE.1

/-! ### Consequences of the frame equation (2.5) -/

lemma IsFrame.det_unit {U E L : Mat n} (hU : IsUnitri U) (h : IsFrame U E L) : IsUnit L.det := by
  obtain ⟨hE, hUL, -⟩ := h
  have h1 := det_eq_one_of_unitri hU
  rw [hUL, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hE.1, mul_one] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-- Equation (2.6): for a frame `(E, L)` of `U`, `c_U = L⁻¹ Φ L` with `Φ = c_E`. -/
theorem frame_cox {U E L : Mat n} (hU : IsUnitri U) (h : IsFrame U E L) :
    cox U = L⁻¹ * cox E * L := by
  have hL := h.det_unit hU
  obtain ⟨hE, hUL, -⟩ := h
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hL
  have hLiL : L⁻¹ * L = 1 := nonsing_inv_mul L hL
  -- `U (L⁻¹ Φ L) = -Uᵀ`, then cancel `U`.
  have key : U * (L⁻¹ * cox E * L) = -Uᵀ := by
    rw [hUL]
    calc Lᵀ * E * L * (L⁻¹ * cox E * L) = Lᵀ * (E * cox E) * L := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc L L⁻¹, hLL, Matrix.one_mul]
      _ = -(Lᵀ * E * L)ᵀ := by
          rw [mul_cox hE.1]; simp [transpose_mul, Matrix.mul_assoc]
  calc cox U = U⁻¹ * (U * cox U) := by
        rw [← Matrix.mul_assoc, inv_mul_self_of_unitri hU, Matrix.one_mul]
    _ = U⁻¹ * (U * (L⁻¹ * cox E * L)) := by rw [mul_cox hU, key]
    _ = L⁻¹ * cox E * L := by rw [← Matrix.mul_assoc, inv_mul_self_of_unitri hU, Matrix.one_mul]

lemma frame_iso {U E L : Mat n} (h : IsFrame U E L) : Lᵀ * (E + Eᵀ) * L = U + Uᵀ := by
  obtain ⟨-, hUL, -⟩ := h
  rw [hUL]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- After (2.6): the reflections in the columns of `L` multiply, in order, to `L c_U L⁻¹ = Φ`. -/
theorem frame_reflProd {U E L : Mat n} (hU : IsUnitri U) (h : IsFrame U E L) :
    reflProd (E + Eᵀ) (col L) = cox E := by
  have hL := h.det_unit hU
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hL
  have hcol : col L = fun a => L *ᵥ simple a := funext fun a => col_eq_mulVec L a
  rw [hcol, reflProd_gram (frame_iso h) hLL, ← cox_eq_reflProd hU, frame_cox hU h]
  simp only [← Matrix.mul_assoc]
  rw [hLL, Matrix.one_mul, Matrix.mul_assoc, hLL, Matrix.mul_one]

lemma coxPow_one_eq {E : Mat n} (hE : IsUnitri E) : coxPow hE 1 = cox E := by
  rw [cox_eq_reflProd hE]; simp [coxPow, coxUnit]

lemma col_smul_mul (ε : ℤ) (C L : Mat n) (i : Fin n) : col (ε • (C * L)) i = ε • (C *ᵥ col L i) := by
  rw [col_eq_mulVec, col_eq_mulVec, smul_mulVec, mulVec_mulVec]

/-- After (2.6): `±Φ^k L` is again a frame, for every `k ∈ ℤ` (`coxPow hE k = Φ^k`). -/
theorem frame_coxPow {U E L : Mat n} (h : IsFrame U E L) (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsFrame U E (ε • (coxPow h.1.1 k * L)) := by
  obtain ⟨hE, hUL, hroot⟩ := h
  refine ⟨hE, ?_, fun i => ?_⟩
  · have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have key : ∀ M : Mat n, (ε • M)ᵀ * E * (ε • M) = Mᵀ * E * M := by
      intro M
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hεε, one_smul]
    rw [key, transpose_mul]
    calc U = Lᵀ * ((coxPow hE.1 k)ᵀ * E * coxPow hE.1 k) * L := by rw [coxPow_preserves, hUL]
      _ = Lᵀ * (coxPow hE.1 k)ᵀ * E * (coxPow hE.1 k * L) := by simp only [Matrix.mul_assoc]
  · rw [col_smul_mul]
    exact smul_pm_isRealRoot hE.cartanLike hε ((isW_coxPow hE.1 k).isRealRoot (hroot i))

/-! ### Theorem 2.7 (Speyer–Thomas) -/

/-- **Theorem 2.7** (`thm:ST`, [ST, Thm 1.4]). Let `E` be an Euler matrix, `Φ = c_E`, and start the seeds
with `(Eᵀ - E; I)`. A collection of `n` vectors is the collection of `c`-vectors of some seed, up to the
order of the columns, if and only if (i) they are real roots of `E`; (ii) two distinct ones of the same
sign have `(v, w)_E ≤ 0`; (iii) they can be ordered with the positive ones first so that the product of
their reflections in this order is `Φ`. Derived from the library theorem `speyerThomas'`. -/
theorem thm_2_7 {E : Mat n} (hE : IsEuler E) (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf (Eᵀ - E) ks).cvec (ℓ a) = v a) ↔
    ((∀ a, IsRealRoot (E + Eᵀ) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → pair E (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (E + Eᵀ) (v ∘ τ) = cox E)) := by
  have h := speyerThomas' (Eᵀ - E) hE.skew hE.upper v
  rw [hE.cartan_eq, hE.coxeter_eq] at h
  exact h

/-! ### Proposition 2.6 -/

lemma signCond_of_stOk {U L : Mat n} {E : Mat n} (hE : IsEuler E)
    (hroot : ∀ i, IsRealRoot (E + Eᵀ) (col L i))
    (h : StOk U (fun a => if Nonneg (col L a) then 1 else -1)) : SignCond U L := by
  intro i j hij
  obtain ⟨h1, h2⟩ := h i j hij
  have si := realRoot_sign hE (hroot i)
  have sj := realRoot_sign hE (hroot j)
  refine ⟨fun hs => h1 ?_, fun ⟨hi, hj⟩ => h2 ?_ ?_⟩
  · rcases hs with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simp [hi, hj]
    · have hi' : ¬ Nonneg (col L i) := fun h => si.2 ⟨h, hi⟩
      have hj' : ¬ Nonneg (col L j) := fun h => sj.2 ⟨h, hj⟩
      simp [hi', hj']
  · have hi' : ¬ Nonneg (col L i) := fun h => si.2 ⟨h, hi⟩
    simp [hi']
  · simp [hj]

lemma stOk_of_signCond {U L : Mat n} {E : Mat n} (hE : IsEuler E)
    (hroot : ∀ i, IsRealRoot (E + Eᵀ) (col L i)) (h : SignCond U L) :
    StOk U (fun a => if Nonneg (col L a) then 1 else -1) := by
  intro i j hij
  obtain ⟨h1, h2⟩ := h i j hij
  have si := realRoot_sign hE (hroot i)
  have sj := realRoot_sign hE (hroot j)
  refine ⟨fun he => h1 ?_, fun hi hj => h2 ⟨?_, ?_⟩⟩
  · by_cases hi : Nonneg (col L i)
    · by_cases hj : Nonneg (col L j)
      · exact Or.inl ⟨hi, hj⟩
      · simp [hi, hj] at he
    · by_cases hj : Nonneg (col L j)
      · simp [hi, hj] at he
      · exact Or.inr ⟨si.1.resolve_left hi, sj.1.resolve_left hj⟩
  · by_cases hi' : Nonneg (col L i)
    · simp [hi'] at hi
    · exact si.1.resolve_left hi'
  · by_cases hj' : Nonneg (col L j)
    · exact hj'
    · simp [hj'] at hj

/-- **Proposition 2.6** (`prop:cert`, the certificate). Let `E` be an Euler matrix. A quiver with exchange
matrix `B` is mutation equivalent, up to relabelling of the vertices, to the acyclic quiver `Eᵀ - E` with
Euler matrix `E` if and only if, for some order `σ` of the vertices of `B` (position `a` holds vertex `σ a`),
its companion `U = companionAt B σ` has a frame `(E, L)` satisfying the sign condition (2.5).

"Only if": the seed-order theorem `seedOrder` (proved from Speyer–Thomas and Igusa–Schiffler);
"if": `theoremA_core` (Theorem 2.7 after moving the positive columns to the front, and (2.6)). -/
theorem prop_2_6 {B : Mat n} (hB : IsSkew B) {E : Mat n} (hE : IsEuler E) :
    MutEquiv B (Eᵀ - E) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (L : Mat n), IsFrame (companionAt B σ) E L ∧
        SignCond (companionAt B σ) L := by
  constructor
  · intro hme
    obtain ⟨ks, π, hks⟩ := hme.symm
    obtain ⟨σ, hgram, hst, -, -, hroot⟩ := seedOrder hE.skew hE.upper ks
    have hBks : (seedOf (Eᵀ - E) ks).B = relabel π B := by rw [seedOf_B, hks]
    have hcomp : companionAt (seedOf (Eᵀ - E) ks).B σ = companionAt B (σ.trans π) := by
      rw [hBks, companionAt, companionAt, relabel_relabel]
    set L := colMat fun a => (seedOf (Eᵀ - E) ks).cvec (σ a)
    have hcolL : ∀ a, col L a = (seedOf (Eᵀ - E) ks).cvec (σ a) := fun a => by
      rw [col_colMat]
    have hroot' : ∀ a, IsRealRoot (E + Eᵀ) (col L a) := fun a => by
      rw [hcolL, ← hE.cartan_eq]; exact hroot a
    refine ⟨σ.trans π, L, ⟨hE, ?_, hroot'⟩, ?_⟩
    · ext a b
      rw [← hcomp, ← hgram a b, transpose_colMat_mul_mul_apply, hE.companion_eq]
    · rw [← hcomp]
      refine signCond_of_stOk hE hroot' ?_
      simpa [hcolL] using hst
  · rintro ⟨σ, L, hfr, hsc⟩
    set U := companionAt B σ
    have hU : IsUnitri U := companion_isUnitri _
    have hL := hfr.det_unit hU
    obtain ⟨-, hUL, hroot⟩ := hfr
    set P := L⁻¹
    have hLP : L * P = 1 := mul_nonsing_inv L hL
    have hPL : P * L = 1 := nonsing_inv_mul L hL
    set γ : Fin n → Vec n := col P
    have hPcol : colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = P := by
      simp only [Equiv.Perm.coe_one, Function.comp_id, γ, colMat_col]
    have hG : (colMat (γ ∘ (1 : Equiv.Perm (Fin n))))ᵀ * companionAt B σ *
        colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = E := by
      rw [hPcol]
      show Pᵀ * U * P = E
      have : Pᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLP, transpose_one]
      rw [hUL]
      calc Pᵀ * (Lᵀ * E * L) * P = (Pᵀ * Lᵀ) * E * (L * P) := by simp only [Matrix.mul_assoc]
        _ = E := by rw [this, hLP, Matrix.one_mul, Matrix.mul_one]
    have hcox0 : coxPow (companion_isUnitri (relabel σ B)) 0 = 1 := by simp [coxPow]
    have hcolS : ∀ k, IsRealRoot (E + Eᵀ) (col L k) := hroot
    have hsgn := fun k => realRoot_sign hE (hcolS k)
    obtain ⟨τ, hv⟩ := theoremA_core hB σ (γ := γ) 1 (by rw [hG]; exact hE.1)
      (by rw [hG]; exact hE.2) 0 1 (Or.inl rfl) (col L)
      (by
        intro k
        rw [hPcol, hcox0, one_mulVec, one_smul, col_eq_mulVec, mulVec_mulVec, hPL, one_mulVec])
      (fun k h0 => by
        have := (hcolS k).bil_self hE.cartanLike
        rw [h0] at this; simp [bil] at this)
      (fun k => (hsgn k).1)
      (stOk_of_signCond hE hcolS hsc)
      (by
        intro k
        rw [hG, quiverOfGram_eq hE.1, hE.cartan_eq]; exact hcolS k)
    obtain ⟨ks, π', hks⟩ := hv.exists_seed
    rw [hG, quiverOfGram_eq hE.1] at hks
    exact (show MutEquiv (Eᵀ - E) B from ⟨ks, π', hks⟩).symm

end QuiverMutation.Paper
