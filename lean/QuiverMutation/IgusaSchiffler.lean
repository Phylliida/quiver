import QuiverMutation.TheoremA

/-!
# Igusa–Schiffler for a nondegenerate form, and a nondegenerate enlargement

**Igusa–Schiffler** ([IS, Thm 4.1]): if `s_{v_1} ⋯ s_{v_n} = Φ` for real roots `v_a`, then
`χ₀(v_b, v_a) = 0` for `a < b`. When `cartan B⁰` is nondegenerate this is linear algebra
(`igusaSchiffler_nondeg`). With `V = (v_1 ⋯ v_n)` and `G = Vᵀ S V`, conjugation gives
`Φ V = V c_G` (`reflProd_mul_colMat`). Both `W = Vᵀ U₀ V` and the upper unitriangular part `T` of `G`
satisfy `X c_G = -Xᵀ`, so the skew matrix `W - T` is killed by `c_G - 1 = -T⁻¹ G`. This matrix is
invertible: `Φ - 1 = V K` (`reflProd_sub_one`) and `det(Φ - 1) = ± det S ≠ 0` give `det V ≠ 0`.
Hence `W = T`.

The general case reduces to this one (`SeedOrder.lean`): `B⁰` sits inside
`bigQ B⁰ w = [[B⁰, wI], [-wI, 0]]`, whose Cartan matrix is nondegenerate for `w > 4 Σ|S_ab|`
(`cartan_bigQ_det_ne`). Mutating at old vertices only, the seeds of `B⁰` are blocks of the seeds of
`bigQ` (`bigQ_seed`).

[IS] K. Igusa, R. Schiffler, *Exceptional sequences and clusters*, J. Algebra 323 (2010).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Products of reflections and a change of basis -/

lemma reflMat_mul_transport (S P : Mat n) (x : Vec n) :
    reflMat S (P *ᵥ x) * P = P * reflMat (Pᵀ * S * P) x := by
  ext i j
  have h := congrFun (congrArg (fun M => M *ᵥ simple j) (show reflMat S (P *ᵥ x) * P =
      reflMat S (P *ᵥ x) * P from rfl)) i
  have e1 : (reflMat S (P *ᵥ x) * P) *ᵥ simple j = P *ᵥ simple j - bil S (P *ᵥ x) (P *ᵥ simple j) • (P *ᵥ x) := by
    rw [← mulVec_mulVec, reflMat_mulVec]
  have e2 : (P * reflMat (Pᵀ * S * P) x) *ᵥ simple j = P *ᵥ simple j - bil (Pᵀ * S * P) x (simple j) • (P *ᵥ x) := by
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

/-- `s_{v_1} ⋯ s_{v_n} V = V c_G` with `G = Vᵀ S V`. -/
lemma reflProd_mul_colMat (S : Mat n) (v : Fin n → Vec n) :
    reflProd S v * colMat v = colMat v * reflProd ((colMat v)ᵀ * S * colMat v) simple := by
  unfold reflProd
  apply list_prod_mul_comm
  intro a
  have := reflMat_mul_transport S (colMat v) (simple a)
  rwa [colMat_mulVec_simple] at this

/-- `s_{v_1} ⋯ s_{v_n} - 1 = V K`. -/
lemma reflProd_sub_one (S : Mat n) (v : Fin n → Vec n) :
    ∃ K : Mat n, reflProd S v - 1 = colMat v * K := by
  unfold reflProd
  suffices h : ∀ l : List (Fin n), ∃ K : Mat n,
      (l.map fun a => reflMat S (v a)).prod - 1 = colMat v * K from h _
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K - vecMulVec (simple a) (v a ᵥ* S) * (l.map fun a => reflMat S (v a)).prod, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    have hv : vecMulVec (v a) (v a ᵥ* S) = colMat v * vecMulVec (simple a) (v a ᵥ* S) := by
      ext i j; simp [vecMulVec, colMat, mul_apply, simple, Pi.single_apply]
    rw [reflMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← hK, hv, Matrix.mul_assoc]
    abel

/-- **Igusa–Schiffler, nondegenerate case.** -/
theorem igusaSchiffler_nondeg (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) (hroot : ∀ a, IsRealRoot (cartan B0) (v a))
    (hprod : reflProd (cartan B0) v = coxeter B0) (hdet : (cartan B0).det ≠ 0) :
    ∀ a b, a < b → bil (companion B0) (v b) (v a) = 0 := by
  set U := companion B0 with hUdef
  set S := cartan B0 with hSdef
  have hU : IsUnitri U := companion_isUnitri B0
  have hS : S = U + Uᵀ := cartan_eq_companion_add hskew hup
  have hSt : Sᵀ = S := by rw [hS, transpose_add, transpose_transpose, add_comm]
  set V := colMat v with hVdef
  set G := Vᵀ * S * V with hGdef
  have hGt : Gᵀ = G := by
    rw [hGdef, transpose_mul, transpose_mul, transpose_transpose, hSt, Matrix.mul_assoc]
  have hGdiag : ∀ a, G a a = 2 := fun a => by
    have h := (hroot a).bil_self (isCartanLike_cartan hskew)
    rw [← colMat_mulVec_simple v a, bil_mulVec_mulVec] at h
    refine (show G a a = bil G (simple a) (simple a) by
      simp [bil, simple, mulVec, dotProduct, Pi.single_apply]).trans h
  set T : Mat n := fun a b => if a = b then 1 else if a < b then G a b else 0 with hTdef
  have hT : IsUnitri T :=
    ⟨fun a => by simp [T], fun a b h => by simp [T, ne_of_gt h, not_lt_of_gt h]⟩
  have hTG : T + Tᵀ = G := by
    ext a b
    simp only [T, add_apply, transpose_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h]
    · simp [hGdiag a]
    · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h]
      have := congrFun (congrFun hGt a) b
      simpa [transpose_apply] using this
  set cG := reflProd G simple with hcG
  have hTc : T * cG = -Tᵀ := by have := mul_reflProd_simple hT; rwa [hTG] at this
  have hc : U * coxeter B0 = -Uᵀ := by
    have := mul_reflProd_simple hU; rw [← hS] at this; exact this
  have hcV : coxeter B0 * V = V * cG := by rw [← hprod]; exact reflProd_mul_colMat S v
  set W := Vᵀ * U * V with hWdef
  have hWc : W * cG = -Wᵀ := by
    calc W * cG = Vᵀ * U * (V * cG) := by rw [hWdef]; simp only [Matrix.mul_assoc]
      _ = Vᵀ * (U * coxeter B0) * V := by rw [← hcV]; simp only [Matrix.mul_assoc]
      _ = -Wᵀ := by
          rw [hc, hWdef, transpose_mul, transpose_mul, transpose_transpose]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hWsym : W + Wᵀ = G := by
    rw [hWdef, hGdef, hS, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  set Z := W - T with hZdef
  have hZskew : Zᵀ = -Z := by
    have h1 : W + Wᵀ = T + Tᵀ := by rw [hWsym, hTG]
    rw [hZdef, transpose_sub]
    calc Wᵀ - Tᵀ = (W + Wᵀ) - W - Tᵀ := by abel
      _ = (T + Tᵀ) - W - Tᵀ := by rw [h1]
      _ = -(W - T) := by abel
  have hZc : Z * (cG - 1) = 0 := by
    have h1 : Z * cG = -Zᵀ := by rw [hZdef, Matrix.sub_mul, hWc, hTc, transpose_sub]; abel
    rw [Matrix.mul_sub, Matrix.mul_one, h1, hZskew, neg_neg, sub_self]
  have hTc1 : T * (cG - 1) = -G := by
    rw [Matrix.mul_sub, hTc, Matrix.mul_one, ← hTG]; abel
  obtain ⟨K, hK⟩ := reflProd_sub_one S v
  have hc1 : U * (coxeter B0 - 1) = -S := by
    rw [Matrix.mul_sub, hc, Matrix.mul_one, hS]; abel
  have hdetc1 : (coxeter B0 - 1).det ≠ 0 := by
    intro h
    have := congrArg det hc1
    rw [det_mul, h, mul_zero, det_neg] at this
    exact hdet (by
      rcases neg_one_pow_eq_or ℤ (Fintype.card (Fin n)) with h' | h' <;> rw [h'] at this <;> linarith)
  have hdetV : V.det ≠ 0 := by
    intro h
    rw [← hprod, hK, det_mul, h, zero_mul] at hdetc1
    exact hdetc1 rfl
  have hdetG : G.det ≠ 0 := by
    rw [hGdef, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hdetV hdet) hdetV
  have hdetM : (cG - 1).det ≠ 0 := by
    intro h
    have := congrArg det hTc1
    rw [det_mul, h, mul_zero, det_neg] at this
    exact hdetG (by
      rcases neg_one_pow_eq_or ℤ (Fintype.card (Fin n)) with h' | h' <;> rw [h'] at this <;> linarith)
  have hZ0 : Z = 0 := by
    ext i j
    by_contra hne
    apply hdetM
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Z i, fun h => hne (by simpa using congrFun h j), ?_⟩
    funext k
    have := congrFun (congrFun hZc i) k
    simpa [mul_apply, vecMul, dotProduct] using this
  have hW : W = T := by rw [hZdef, sub_eq_zero] at hZ0; exact hZ0
  intro a b hab
  have h1 : W b a = 0 := by rw [hW]; simp [T, ne_of_gt hab, not_lt_of_gt hab]
  rw [← h1, ← colMat_mulVec_simple v b, ← colMat_mulVec_simple v a, bil_mulVec_mulVec]
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply, W, V]

/-! ### The enlargement `[[B⁰, wI], [-wI, 0]]` -/

/-- `B⁰` with one new vertex `i'` and `w` arrows `i → i'` for every vertex `i`. -/
def bigQ (B : Mat n) (w : ℤ) : Mat (n + n) := fun i j =>
  Fin.addCases (fun a => Fin.addCases (fun b => B a b) (fun b => if b = a then w else 0) j)
    (fun a => Fin.addCases (fun b => if a = b then -w else 0) (fun _ => 0) j) i

section Big

variable {B0 : Mat n} {w : ℤ}

@[simp] lemma bigQ_cc (a b : Fin n) : bigQ B0 w (Fin.castAdd n a) (Fin.castAdd n b) = B0 a b := by
  simp [bigQ]

lemma bigQ_cn (a b : Fin n) :
    bigQ B0 w (Fin.castAdd n a) (Fin.natAdd n b) = if b = a then w else 0 := by
  simp only [bigQ, Fin.addCases_left, Fin.addCases_right]

lemma bigQ_nc (a b : Fin n) :
    bigQ B0 w (Fin.natAdd n a) (Fin.castAdd n b) = if a = b then -w else 0 := by
  simp only [bigQ, Fin.addCases_left, Fin.addCases_right]

lemma bigQ_nn (a b : Fin n) : bigQ B0 w (Fin.natAdd n a) (Fin.natAdd n b) = 0 := by
  simp only [bigQ, Fin.addCases_right]

lemma bigQ_skew (hskew : IsSkew B0) : IsSkew (bigQ B0 w) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rw [bigQ_cc, bigQ_cc, hskew]
  · rename_i a b; rw [bigQ_cn, bigQ_nc]; split_ifs <;> simp_all
  · rename_i a b; rw [bigQ_cn, bigQ_nc]; split_ifs <;> simp_all
  · rw [bigQ_nn, bigQ_nn, neg_zero]

lemma bigQ_upper (hup : UpperLabelled B0) (hw : 0 ≤ w) : UpperLabelled (bigQ B0 w) := by
  intro i j hij
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rename_i a b
    have h1 := Fin.lt_def.1 hij
    simp only [Fin.coe_castAdd] at h1
    rw [bigQ_cc]; exact hup a b (Fin.lt_def.2 h1)
  · rw [bigQ_cn]; split_ifs
    · exact hw
    · exact le_rfl
  · rename_i a b
    exfalso; simp only [Fin.lt_def, Fin.coe_natAdd, Fin.coe_castAdd] at hij; omega
  · rw [bigQ_nn]

lemma cartan_bigQ_det_ne (hskew : IsSkew B0)
    (hw : 4 * ∑ a, ∑ b, |cartan B0 a b| < w) : (cartan (bigQ B0 w)).det ≠ 0 := by
  set N := ∑ a, ∑ b, |cartan B0 a b| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have hw1 : 1 ≤ w := by linarith
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set xo : Fin n → ℤ := fun a => x (Fin.castAdd n a) with hxo
  set xn : Fin n → ℤ := fun a => x (Fin.natAdd n a) with hxn
  have hca : ∀ a b : Fin n, cartan (bigQ B0 w) (Fin.castAdd n a) (Fin.castAdd n b) = cartan B0 a b :=
    fun a b => by simp [cartan, (Fin.castAdd_injective n n).eq_iff]
  have hcn : ∀ a b : Fin n, cartan (bigQ B0 w) (Fin.castAdd n a) (Fin.natAdd n b) =
      if b = a then -w else 0 := fun a b => by
    have hne : Fin.castAdd n a ≠ Fin.natAdd n b := by
      simp [Fin.ext_iff]; omega
    simp only [cartan, if_neg hne, bigQ_cn]
    split_ifs <;> simp [abs_of_nonneg (by linarith : (0 : ℤ) ≤ w)]
  have hnc : ∀ a b : Fin n, cartan (bigQ B0 w) (Fin.natAdd n a) (Fin.castAdd n b) =
      if a = b then -w else 0 := fun a b => by
    have hne : Fin.natAdd n a ≠ Fin.castAdd n b := by
      simp [Fin.ext_iff]; omega
    simp only [cartan, if_neg hne, bigQ_nc]
    split_ifs <;> simp [abs_of_nonneg (by linarith : (0 : ℤ) ≤ w)]
  have hnn : ∀ a b : Fin n, cartan (bigQ B0 w) (Fin.natAdd n a) (Fin.natAdd n b) =
      if a = b then 2 else 0 := fun a b => by
    simp only [cartan, (Fin.natAdd_injective n n).eq_iff, bigQ_nn, abs_zero, neg_zero]
  -- the rows
  have hold : ∀ a, (cartan B0 *ᵥ xo) a = w * xn a := by
    intro a
    have h := congrFun hx (Fin.castAdd n a)
    simp only [mulVec, dotProduct, Fin.sum_univ_add, hca, hcn, Pi.zero_apply] at h
    simp only [ite_mul, zero_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simp only [mulVec, dotProduct, hxo, hxn]
    linarith
  have hnew : ∀ a, 2 * xn a = w * xo a := by
    intro a
    have h := congrFun hx (Fin.natAdd n a)
    simp only [mulVec, dotProduct, Fin.sum_univ_add, hnc, hnn, Pi.zero_apply] at h
    simp only [ite_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    simp only [hxo, hxn]
    linarith
  have key : ∀ a, 2 * (cartan B0 *ᵥ xo) a = w * w * xo a := fun a => by
    rw [hold a]; linear_combination w * hnew a
  set Q := ∑ a, xo a * xo a with hQ
  have hQeq : 2 * ∑ a, xo a * (cartan B0 *ᵥ xo) a = w * w * Q := by
    rw [hQ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination xo a * key a
  have hbound : ∑ a, xo a * (cartan B0 *ᵥ xo) a ≤ 2 * N * Q := by
    have hterm : ∀ a b, xo a * (cartan B0 a b * xo b) ≤ |cartan B0 a b| * (2 * Q) := by
      intro a b
      have hsq : xo a * xo a + xo b * xo b ≤ 2 * Q := by
        have ha : xo a * xo a ≤ Q :=
          Finset.single_le_sum (f := fun c => xo c * xo c) (fun c _ => mul_self_nonneg _)
            (Finset.mem_univ a)
        have hb : xo b * xo b ≤ Q :=
          Finset.single_le_sum (f := fun c => xo c * xo c) (fun c _ => mul_self_nonneg _)
            (Finset.mem_univ b)
        linarith
      have h1 : xo a * (cartan B0 a b * xo b) ≤ |cartan B0 a b| * |xo a * xo b| := by
        rw [show xo a * (cartan B0 a b * xo b) = cartan B0 a b * (xo a * xo b) by ring]
        calc cartan B0 a b * (xo a * xo b) ≤ |cartan B0 a b * (xo a * xo b)| := le_abs_self _
          _ = |cartan B0 a b| * |xo a * xo b| := abs_mul _ _
      have h2 : |xo a * xo b| ≤ xo a * xo a + xo b * xo b := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (xo a + xo b), sq_nonneg (xo a - xo b)]
      calc xo a * (cartan B0 a b * xo b) ≤ |cartan B0 a b| * |xo a * xo b| := h1
        _ ≤ |cartan B0 a b| * (2 * Q) :=
          mul_le_mul_of_nonneg_left (h2.trans hsq) (abs_nonneg _)
    calc ∑ a, xo a * (cartan B0 *ᵥ xo) a = ∑ a, ∑ b, xo a * (cartan B0 a b * xo b) := by
          simp [mulVec, dotProduct, Finset.mul_sum]
      _ ≤ ∑ a, ∑ b, |cartan B0 a b| * (2 * Q) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      _ = 2 * N * Q := by rw [hN]; simp only [← Finset.sum_mul]; ring
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hQz : Q = 0 := by
    by_contra hne
    have hQp : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hne)
    have : w * w * Q ≤ 4 * N * Q := by linarith
    have : w * w ≤ 4 * N := le_of_mul_le_mul_right this hQp
    nlinarith
  have hxo0 : ∀ a, xo a = 0 := by
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_self_nonneg (xo c))).1 hQz a
      (Finset.mem_univ a)
    exact mul_self_eq_zero.1 this
  have hxn0 : ∀ a, xn a = 0 := fun a => by have := hnew a; rw [hxo0 a, mul_zero] at this; omega
  apply hx0
  funext i
  induction i using Fin.addCases with
  | left a => exact hxo0 a
  | right a => exact hxn0 a

/-- Seeds of `B⁰` are blocks of seeds of `bigQ B⁰ w`. -/
lemma bigQ_seed (ks : List (Fin n)) :
    (∀ a b : Fin n, (seedOf (bigQ B0 w) (ks.map (Fin.castAdd n))).B (Fin.castAdd n a)
      (Fin.castAdd n b) = (seedOf B0 ks).B a b) ∧
    (∀ i p : Fin n, (seedOf (bigQ B0 w) (ks.map (Fin.castAdd n))).C (Fin.castAdd n i)
      (Fin.castAdd n p) = (seedOf B0 ks).C i p) ∧
    (∀ i p : Fin n, (seedOf (bigQ B0 w) (ks.map (Fin.castAdd n))).C (Fin.natAdd n i)
      (Fin.castAdd n p) = 0) := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨fun a b => by simp, fun i p => ?_, fun i p => ?_⟩
    · simp [one_apply, (Fin.castAdd_injective n n).eq_iff]
    · have hne : Fin.natAdd n i ≠ Fin.castAdd n p := by simp [Fin.ext_iff]; omega
      show (1 : Mat (n + n)) _ _ = 0
      rw [one_apply, if_neg hne]
  | append_singleton ks k ih =>
    obtain ⟨hB, hC, hC0⟩ := ih
    rw [List.map_append, List.map_singleton, seedOf_append_singleton, seedOf_append_singleton]
    refine ⟨fun a b => ?_, fun i p => ?_, fun i p => ?_⟩
    · simp only [Seed.mutate, mutate, (Fin.castAdd_injective n n).eq_iff, hB]
    · simp only [Seed.mutate, (Fin.castAdd_injective n n).eq_iff, hC, hB]
    · simp only [Seed.mutate, (Fin.castAdd_injective n n).eq_iff, hC0, hB]
      simp [pos]

end Big

end QuiverMutation
