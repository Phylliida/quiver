import QuiverMutation.Seeds
import QuiverMutation.Coxeter
import QuiverMutation.Kac

/-!
# Preliminaries for the Speyer–Thomas formalization

The `ST/` development must not import `Axioms/Literature.lean`, directly or transitively
(`docs/st-formalization/BLUEPRINT.md`, §3). Several axiom-free lemmas of the repository live in
files whose import closure contains it (`Weyl`, `NZ`, `TheoremA`, `IgusaSchiffler`). This file
copies the ones the `ST/` development needs, under the namespace `QuiverMutation.ST`:

* change of basis for products of reflections (`colMat`, `reflProd_mul_colMat`; from `TheoremA`
  and `IgusaSchiffler`);
* the Weyl group `IsW` and conjugation of reflections (from `Weyl`), with the positivity facts
  derived from `Kac.realRoot_sign` instead of the `Literature` wrapper;
* the Nakanishi–Zelevinsky algebra `rowE`, `mutate_eq_transpose_mul_mul`, `mutate_C_eq_mul`
  (from `NZ`);
* the **Gram lemma** `reflProd_eq_coxeter_of_gram` (BLUEPRINT Appendix A): an upper unitriangular
  Euler Gram matrix forces `s_{v_1} ⋯ s_{v_n} = s_1 ⋯ s_n`.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ}

/-! ### Change of basis (copied from `TheoremA`, `IgusaSchiffler`) -/

/-- The matrix whose `a`-th column is `w a`. -/
def colMat (w : Fin n → Vec n) : Mat n := Matrix.of fun i a => w a i

lemma colMat_mulVec_simple (w : Fin n → Vec n) (a : Fin n) : colMat w *ᵥ simple a = w a := by
  ext i; simp [colMat, simple, mulVec, dotProduct, Pi.single_apply]

lemma bil_mulVec_mulVec (S P : Mat n) (x y : Vec n) :
    bil S (P *ᵥ x) (P *ᵥ y) = bil (Pᵀ * S * P) x y := by
  simp only [bil]
  conv_rhs => rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma transpose_colMat_mul_mul_apply (U : Mat n) (w : Fin n → Vec n) (a b : Fin n) :
    ((colMat w)ᵀ * U * colMat w) a b = bil U (w a) (w b) := by
  rw [← colMat_mulVec_simple w a, ← colMat_mulVec_simple w b, bil_mulVec_mulVec]
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

lemma reflMat_mul_transport (S P : Mat n) (x : Vec n) :
    reflMat S (P *ᵥ x) * P = P * reflMat (Pᵀ * S * P) x := by
  ext i j
  have e1 : (reflMat S (P *ᵥ x) * P) *ᵥ simple j =
      P *ᵥ simple j - bil S (P *ᵥ x) (P *ᵥ simple j) • (P *ᵥ x) := by
    rw [← mulVec_mulVec, reflMat_mulVec]
  have e2 : (P * reflMat (Pᵀ * S * P) x) *ᵥ simple j =
      P *ᵥ simple j - bil (Pᵀ * S * P) x (simple j) • (P *ᵥ x) := by
    rw [← mulVec_mulVec, reflMat_mulVec, mulVec_sub, mulVec_smul]
  have hcol : ∀ M : Mat n, (M *ᵥ simple j) i = M i j := fun M => by
    simp [mulVec, dotProduct, simple, Pi.single_apply]
  rw [← hcol (reflMat S (P *ᵥ x) * P), ← hcol (P * reflMat (Pᵀ * S * P) x), e1, e2,
    bil_mulVec_mulVec]

lemma list_prod_mul_comm {P : Mat n} {f g : Fin n → Mat n} (h : ∀ a, f a * P = P * g a)
    (l : List (Fin n)) : (l.map f).prod * P = P * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- `s_{v_1} ⋯ s_{v_n} V = V c_G` with `V = colMat v` and `G = Vᵀ S V`. -/
lemma reflProd_mul_colMat (S : Mat n) (v : Fin n → Vec n) :
    reflProd S v * colMat v = colMat v * reflProd ((colMat v)ᵀ * S * colMat v) simple := by
  unfold reflProd
  apply list_prod_mul_comm
  intro a
  have := reflMat_mul_transport S (colMat v) (simple a)
  rwa [colMat_mulVec_simple] at this

/-! ### The Weyl group (copied from `Weyl`) -/

/-- `M` is a product of simple reflections of `S` (an element of the Weyl group `W`). -/
inductive IsW (S : Mat n) : Mat n → Prop
  | one : IsW S 1
  | mul (i : Fin n) {M : Mat n} : IsW S M → IsW S (reflMat S (simple i) * M)

section CartanLike

variable {S : Mat n} (hS : IsCartanLike S)
include hS

lemma reflSimple_mul_self (i : Fin n) : reflMat S (simple i) * reflMat S (simple i) = 1 := by
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, reflSimple_reflSimple hS, one_mulVec]

omit hS in
lemma IsW.comp {M N : Mat n} (hM : IsW S M) (hN : IsW S N) : IsW S (M * N) := by
  induction hM with
  | one => simpa using hN
  | mul i _ ih => rw [Matrix.mul_assoc]; exact .mul i ih

omit hS in
lemma isW_simple (i : Fin n) : IsW S (reflMat S (simple i)) := by
  simpa using IsW.mul i IsW.one

/-- Elements of `W` are invertible, with inverse in `W`. -/
lemma IsW.exists_inv {M : Mat n} (hM : IsW S M) : ∃ N, IsW S N ∧ N * M = 1 ∧ M * N = 1 := by
  induction hM with
  | one => exact ⟨1, .one, by simp, by simp⟩
  | @mul i M _ ih =>
    obtain ⟨N, hN, h1, h2⟩ := ih
    refine ⟨N * reflMat S (simple i), hN.comp (isW_simple i), ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat S (simple i)), reflSimple_mul_self hS,
        Matrix.one_mul, h1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.one_mul, reflSimple_mul_self hS]

/-- Elements of `W` preserve the form. -/
lemma IsW.bil_mulVec {M : Mat n} (hM : IsW S M) (x y : Vec n) :
    bil S (M *ᵥ x) (M *ᵥ y) = bil S x y := by
  induction hM with
  | one => simp
  | mul i _ ih => rw [← mulVec_mulVec, ← mulVec_mulVec, bil_reflSimple hS, ih]

omit hS in
lemma IsW.isRealRoot {M : Mat n} (hM : IsW S M) {v : Vec n} (hv : IsRealRoot S v) :
    IsRealRoot S (M *ᵥ v) := by
  induction hM with
  | one => simpa using hv
  | mul i _ ih => rw [← mulVec_mulVec]; exact .reflect i ih

omit hS in
/-- Real roots are the `W`-images of the simple vectors. -/
lemma isRealRoot_iff_exists {v : Vec n} :
    IsRealRoot S v ↔ ∃ M i, IsW S M ∧ v = M *ᵥ simple i := by
  constructor
  · intro h
    induction h with
    | simple i => exact ⟨1, i, .one, by simp⟩
    | reflect j _ ih =>
      obtain ⟨M, i, hM, rfl⟩ := ih
      exact ⟨_, i, .mul j hM, by rw [mulVec_mulVec]⟩
  · rintro ⟨M, i, hM, rfl⟩; exact hM.isRealRoot (.simple i)

lemma bil_mulVec_of_inv {M N : Mat n} (hM : IsW S M) (hMN : M * N = 1)
    (v x : Vec n) : bil S (M *ᵥ v) x = bil S v (N *ᵥ x) := by
  conv_lhs => rw [← one_mulVec x, ← hMN, ← mulVec_mulVec]
  exact hM.bil_mulVec hS v (N *ᵥ x)

/-- Conjugation: `s_{M v} = M s_v M⁻¹`. -/
lemma reflMat_mulVec_conj {M N : Mat n} (hM : IsW S M) (_hNM : N * M = 1) (hMN : M * N = 1)
    (v : Vec n) : reflMat S (M *ᵥ v) = M * reflMat S v * N := by
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, mulVec_sub,
      mulVec_smul, mulVec_mulVec, hMN, one_mulVec, bil_mulVec_of_inv hS hM hMN]

omit hS in
lemma reflMat_neg (v : Vec n) : reflMat S (-v) = reflMat S v := by
  simp [reflMat, neg_vecMul, vecMulVec_neg, neg_vecMulVec]

omit hS in
lemma reflMat_mulVec_self {v : Vec n} (hv : bil S v v = 2) : reflMat S v *ᵥ v = -v := by
  rw [reflMat_mulVec, hv]; ext; simp; ring

omit hS in
lemma reflMat_mul_self {v : Vec n} (hv : bil S v v = 2) : reflMat S v * reflMat S v = 1 := by
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, bil_sub_smul_right, hv, one_mulVec]
  ext; simp; ring

/-- The reflection in a real root lies in `W`. -/
lemma IsRealRoot.reflMat_isW {v : Vec n} (hv : IsRealRoot S v) : IsW S (reflMat S v) := by
  obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
  obtain ⟨N, hN, hNM, hMN⟩ := hM.exists_inv hS
  rw [reflMat_mulVec_conj hS hM hNM hMN]
  exact (hM.comp (isW_simple i)).comp hN

end CartanLike

/-! ### Positivity (from `Kac.realRoot_sign`; copied from `Weyl`) -/

section Positivity

variable {B : Mat n} (hB : IsSkew B)
include hB

/-- Kac's theorem for `cartan B`: a real root is positive or negative. -/
lemma realRoot_nonneg_or_nonpos {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    Nonneg v ∨ Nonpos v :=
  Kac.realRoot_sign (isCartanLike_cartan hB)
    (fun i j hij => by simp only [cartan, if_neg hij]; exact neg_nonpos.2 (abs_nonneg _)) hv

/-- A positive real root other than `e_i` stays positive under `s_i`. -/
lemma reflSimple_nonneg_of_ne {i : Fin n} {v : Vec n} (hr : IsRealRoot (cartan B) v)
    (hv : Nonneg v) (hne : v ≠ simple i) : Nonneg (reflMat (cartan B) (simple i) *ᵥ v) := by
  have hS := isCartanLike_cartan hB
  have hcoord : ∀ j, (reflMat (cartan B) (simple i) *ᵥ v) j =
      v j - bil (cartan B) (simple i) v * simple i j := by
    intro j; rw [reflMat_mulVec]; simp
  rcases realRoot_nonneg_or_nonpos hB (hr.reflect i) with h | h
  · exact h
  · exfalso
    have hz : ∀ j, j ≠ i → v j = 0 := fun j hj => by
      have := h j; rw [hcoord j] at this; simp [simple, hj] at this
      exact le_antisymm this (hv j)
    have hvi : v = v i • simple i := by
      ext j; by_cases hj : j = i
      · subst hj; simp [simple]
      · simp [simple, hj, hz j hj]
    have h2 := hr.bil_self hS
    rw [hvi] at h2
    simp only [bil, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
    have h22 := bil_simple_simple hS i
    unfold bil at h22
    rw [h22] at h2
    have h1 : v i = 1 := by nlinarith [hv i]
    exact hne (by rw [hvi, h1, one_smul])

/-- Every real root is positive or negative, and not both. -/
lemma realRoot_nonneg_xor {v : Vec n} (hr : IsRealRoot (cartan B) v) :
    (Nonneg v ∨ Nonpos v) ∧ ¬ (Nonneg v ∧ Nonpos v) := by
  refine ⟨realRoot_nonneg_or_nonpos hB hr, fun ⟨h1, h2⟩ => ?_⟩
  have h0 : v = 0 := funext fun i => le_antisymm (h2 i) (h1 i)
  have := hr.bil_self (isCartanLike_cartan hB)
  simp [h0, bil] at this

end Positivity

/-! ### Exchange matrices from `c`-vectors (copied from `NZ`) -/

/-- The row-`k` perturbation `E`: zero outside row `k`, `E k k = -2`, `E k j = [s b_kj]₊`. -/
def rowE (s : ℤ) (k : Fin n) (B : Mat n) : Mat n := fun a j =>
  if a = k then (if j = k then -2 else pos (s * B k j)) else 0

lemma transpose_rowE_mul_apply (s : ℤ) (k : Fin n) (B M : Mat n) (i j : Fin n) :
    ((rowE s k B)ᵀ * M) i j = rowE s k B k i * M k j := by
  rw [mul_apply, Finset.sum_eq_single k]
  · rfl
  · intro a _ ha; simp [rowE, ha]
  · simp

lemma mul_rowE_apply (s : ℤ) (k : Fin n) (B M : Mat n) (i j : Fin n) :
    (M * rowE s k B) i j = M i k * rowE s k B k j := by
  rw [mul_apply, Finset.sum_eq_single k]
  · intro a _ ha; simp [rowE, ha]
  · simp

lemma pos_identity (s x y : ℤ) (hs : s = 1 ∨ s = -1) :
    x * pos (s * y) + pos (-(s * x)) * y = pos x * pos y - pos (-x) * pos (-y) := by
  unfold pos
  rcases hs with rfl | rfl <;>
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
  simp [hx, hy]

/-- `μ_k(B) = Fᵀ B F` for skew `B`, with `F = 1 + rowE s k B`. -/
lemma mutate_eq_transpose_mul_mul {B : Mat n} (hB : IsSkew B) (k : Fin n) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    mutate k B = (1 + rowE s k B)ᵀ * B * (1 + rowE s k B) := by
  have hkk : B k k = 0 := by have := hB k k; omega
  have expand : (1 + rowE s k B)ᵀ * B * (1 + rowE s k B) =
      B + (rowE s k B)ᵀ * B + B * rowE s k B + (rowE s k B)ᵀ * B * rowE s k B := by
    simp only [transpose_add, transpose_one, add_mul, mul_add, one_mul, mul_one]
    abel
  rw [expand]
  ext i j
  simp only [add_apply, transpose_rowE_mul_apply, mul_rowE_apply, mul_assoc]
  rw [hkk]
  simp only [rowE, if_true, mul_zero, zero_mul, add_zero, mutate]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hkk]
  · subst hi; simp [hj, hkk]; ring
  · subst hj; simp [hi, hkk]; ring
  · have h1 : ¬ (i = k ∨ j = k) := by tauto
    rw [if_neg h1, if_neg hi, if_neg hj, hB i k, mul_neg]
    linarith [pos_identity s (B i k) (B k j) hs]

/-- If column `k` of `C` has sign `s`, the mutated `C`-matrix is `C F`. -/
lemma mutate_C_eq_mul (t : Seed n) (k : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsign : ∀ i, 0 ≤ s * t.C i k) :
    (t.mutate k).C = t.C * (1 + rowE s k t.B) := by
  ext i j
  simp only [Seed.mutate, mul_add, mul_one, add_apply, mul_rowE_apply, rowE, if_true]
  have h := hsign i
  by_cases hj : j = k
  · subst hj; simp; ring
  · rw [if_neg hj, if_neg hj]
    unfold pos
    rcases hs with rfl | rfl
    · have : 0 ≤ t.C i k := by simpa using h
      rw [max_eq_left this, max_eq_right (by linarith : -t.C i k ≤ 0)]; simp
    · have : t.C i k ≤ 0 := by simpa using h
      rw [max_eq_right this, max_eq_left (by linarith : 0 ≤ -t.C i k)]; simp

lemma seedOf_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    seedOf B0 (ks ++ [k]) = (seedOf B0 ks).mutate k := by
  simp [seedOf, List.foldl_append]

/-! ### The Gram lemma (BLUEPRINT Appendix A) -/

lemma det_of_isUnitri {W : Mat n} (hW : IsUnitri W) : W.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j (h : j < i) => hW.lower i j h)]
  simp [hW.diag]

lemma eq_zero_of_det_mul {A Y : Mat n} (hA : A.det ≠ 0) (h : A * Y = 0) : Y = 0 := by
  have h2 : (A.det • (1 : Mat n)) * Y = 0 := by
    rw [← Matrix.adjugate_mul, Matrix.mul_assoc, h, Matrix.mul_zero]
  rw [Matrix.smul_mul, Matrix.one_mul] at h2
  exact (smul_eq_zero.mp h2).resolve_left hA

/-- **Gram ⇒ Coxeter factorization.** If the Euler Gram matrix `(χ₀(v_a, v_b))_{a,b}` is upper
unitriangular, then `s_{v_1} ⋯ s_{v_n} = s_1 ⋯ s_n`. -/
theorem reflProd_eq_coxeter_of_gram {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) (hW : IsUnitri ((colMat v)ᵀ * companion B0 * colMat v)) :
    reflProd (cartan B0) v = coxeter B0 := by
  set U := companion B0
  set V := colMat v
  set W := Vᵀ * U * V with hWdef
  have hS : cartan B0 = U + Uᵀ := cartan_eq_companion_add hskew hup
  have hG : Vᵀ * cartan B0 * V = W + Wᵀ := by
    rw [hS, hWdef, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hWc : W * reflProd (W + Wᵀ) simple = -Wᵀ := mul_reflProd_simple hW
  have hRV : reflProd (cartan B0) v * V = V * reflProd (Vᵀ * cartan B0 * V) simple :=
    reflProd_mul_colMat _ v
  have hUc : U * coxeter B0 = -Uᵀ := companion_mul_coxeter hskew hup
  have key : Vᵀ * U * (reflProd (cartan B0) v - coxeter B0) * V = 0 := by
    have h1 : Vᵀ * U * reflProd (cartan B0) v * V = -Wᵀ := by
      rw [Matrix.mul_assoc, hRV, hG, ← Matrix.mul_assoc, hWc]
    have h2 : Vᵀ * U * coxeter B0 * V = -Wᵀ := by
      rw [Matrix.mul_assoc Vᵀ, hUc, hWdef, transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_self]
  have hdetW : W.det = 1 := det_of_isUnitri hW
  have hdetU : U.det = 1 := det_of_isUnitri (companion_isUnitri B0)
  have hdetV : V.det ≠ 0 := by
    intro h0; rw [hWdef, det_mul, det_mul, h0, mul_zero] at hdetW; exact zero_ne_one hdetW
  have hA : (Vᵀ * U).det ≠ 0 := by rw [det_mul, det_transpose, hdetU, mul_one]; exact hdetV
  have hY : (reflProd (cartan B0) v - coxeter B0) * V = 0 :=
    eq_zero_of_det_mul hA (by rw [← Matrix.mul_assoc]; exact key)
  have hY' : Vᵀ * (reflProd (cartan B0) v - coxeter B0)ᵀ = 0 := by
    rw [← transpose_mul, hY, transpose_zero]
  have := eq_zero_of_det_mul (by rwa [det_transpose]) hY'
  rw [transpose_eq_zero, sub_eq_zero] at this
  exact this

end QuiverMutation.ST
