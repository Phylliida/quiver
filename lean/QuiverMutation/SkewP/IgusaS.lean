import QuiverMutation.SeedOrder
import QuiverMutation.Skew.STStmtS
import QuiverMutation.Skew.UnfoldS
import QuiverMutation.Skew.ST.OnlyIfS

/-!
# Igusa–Schiffler for skew-symmetrizable `B⁰` (SKEWP, M3)

Symmetrizable version of `IgusaSchiffler.lean` and of `seedGram` (`SeedOrder.lean`).

* `igusaSchiffler_nondegS`: if `s_{v_1} ⋯ s_{v_n} = Φ` for real roots `v_a` of `cartan B⁰` (reflections `reflMatS`
  in the `symz d B⁰` form) and `cartan B⁰` is nondegenerate, then `χ₀(v_b, v_a) = 0` for `a < b`, where
  `χ₀ = bil (companionS d B⁰)` ([IS, Thm 4.1]; K. Igusa, R. Schiffler, *Exceptional sequences and clusters*,
  J. Algebra 323 (2010), for valued quivers). The library's argument goes through with the Gram matrix
  `G = Vᵀ (D A) V`, the triangular part `T` with diagonal `d(v_a)`, and `c_G = ∏ (x ↦ x − (G x)_a / d(v_a) e_a)`.
* `bigQ B⁰ w` is skew-symmetrizable with symmetrizer `(d, d)` (`isSymz_bigQ`) and has nondegenerate Cartan matrix
  for large `w` (`cartan_bigQ_det_neS`, the library proof without skewness).
* `seedGramS_st`: the `c`-vectors of any seed have an order with the positive ones first and
  `χ₀(c_{τ b}, c_{τ a}) = 0` for `a < b`.

**Speyer–Thomas input.** `STAllS` is the "only if" half of Speyer–Thomas for every upper labelled
skew-symmetrizable matrix (needed for `bigQ B⁰ w`, not only for `B⁰`). It is proved by M1
(`Skew.speyerThomasS_onlyIf`), see `stAllS`; statements with suffix `_st` take it as an argument and are
instantiated with `stAllS` in `Final.lean`.
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The "only if" half of [ST, Thm 1.4] for every upper labelled skew-symmetrizable matrix: the `c`-vectors of a
seed are real roots, same-sign pairs are obtuse, and in some order (positive ones first) the product of their
reflections is the Coxeter element. This is all of Speyer–Thomas that M3 uses; it is **proved** by M1
(`Skew.speyerThomasS_onlyIf`, SKEW2), see `stAllS`. Statements with suffix `_st` take it as an argument. -/
def STAllS : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℤ) (B : Mat m), IsSymz d B → UpperLabelled B → ∀ v : Fin m → Vec m,
    (∃ (ks : List (Fin m)) (ℓ : Equiv.Perm (Fin m)), ∀ a, (seedOf B ks).cvec (ℓ a) = v a) →
    ((∀ a, IsRealRoot (cartan B) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (symz d B) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin m),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProdS d B (v ∘ τ) = coxeter B))

/-- **`STAllS` holds**: the "only if" half of Speyer–Thomas for valued quivers (M1, SKEW2). -/
theorem stAllS : STAllS := fun _ _ _ h hup v => speyerThomasS_onlyIf h hup v

/-! ### Products of reflections `1 - v ⊗ f` -/

/-- `∏ (1 - v_a ⊗ f_a) - 1 = V K`. -/
lemma prod_refl_sub_one (v f : Fin n → Vec n) (l : List (Fin n)) :
    ∃ K : Mat n, (l.map fun a => (1 - vecMulVec (v a) (f a) : Mat n)).prod - 1 = colMat v * K := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K - vecMulVec (simple a) (f a) * (l.map fun a => (1 - vecMulVec (v a) (f a) : Mat n)).prod, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    have hv : vecMulVec (v a) (f a) = colMat v * vecMulVec (simple a) (f a) := by
      ext i j; simp [vecMulVec, colMat, mul_apply, simple, Pi.single_apply]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← hK, hv, Matrix.mul_assoc]
    abel

lemma reflProdS_sub_one (d : Fin n → ℤ) (B : Mat n) (v : Fin n → Vec n) :
    ∃ K : Mat n, reflProdS d B v - 1 = colMat v * K :=
  prod_refl_sub_one v (fun a => corow d B (v a)) _

lemma symz_eq_diagonal_mul (d : Fin n → ℤ) (B : Mat n) : symz d B = diagonal d * cartan B := by
  ext i j; simp [symz, diagonal, mul_apply]

lemma det_symz_ne (h : IsSymz d B) (hdet : (cartan B).det ≠ 0) : (symz d B).det ≠ 0 := by
  rw [symz_eq_diagonal_mul, det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (h.pos i).ne') hdet

/-! ### Igusa–Schiffler, nondegenerate case -/

/-- `s_{v_a} V = V r_a` where `r_a x = x - (G' x)_a e_a`, `G'_{ab} = (v_a, v_b)/d(v_a)`. -/
lemma reflMatS_mul_colMat (h : IsSymz d B) (v : Fin n → Vec n) (hroot : ∀ a, IsRealRoot (cartan B) (v a))
    (a : Fin n) :
    reflMatS d B (v a) * colMat v =
      colMat v * reflMat (fun a b => bil (symz d B) (v a) (v b) / rootLen d B (v a)) (simple a) := by
  ext i j
  have hcol : ∀ M : Mat n, (M *ᵥ simple j) i = M i j := fun M => by
    simp [mulVec, dotProduct, simple, Pi.single_apply]
  rw [← hcol (reflMatS d B (v a) * colMat v), ← hcol (colMat v * _), ← mulVec_mulVec, ← mulVec_mulVec, colMat_mulVec_simple, reflMatS_mulVec h (hroot a),
    reflMat_mulVec, mulVec_sub, mulVec_smul, colMat_mulVec_simple, colMat_mulVec_simple]
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- **Igusa–Schiffler, nondegenerate case, for skew-symmetrizable `B⁰`.** -/
theorem igusaSchiffler_nondegS {d : Fin n → ℤ} {B0 : Mat n} (h : IsSymz d B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) (hroot : ∀ a, IsRealRoot (cartan B0) (v a))
    (hprod : reflProdS d B0 v = coxeter B0) (hdet : (cartan B0).det ≠ 0) :
    ∀ a b, a < b → bil (companionS d B0) (v b) (v a) = 0 := by
  set U := companionS d B0 with hUdef
  set S := symz d B0 with hSdef
  have hS : S = U + Uᵀ := symz_eq_companionS_add h hup
  have hSt : Sᵀ = S := symz_transpose h
  set V := colMat v with hVdef
  set G := Vᵀ * S * V with hGdef
  have hGab : ∀ a b, G a b = bil S (v a) (v b) := fun a b => transpose_colMat_mul_mul_apply S v a b
  set ℓ : Fin n → ℤ := fun a => rootLen d B0 (v a) with hℓ
  have hℓpos : ∀ a, 0 < ℓ a := fun a => realRoot_rootLen_pos h (hroot a)
  have hGdiag : ∀ a, G a a = 2 * ℓ a := fun a => by rw [hGab]; exact realRoot_bil_self h (hroot a)
  have hGsym : ∀ a b, G b a = G a b := fun a b => by rw [hGab, hGab]; exact bil_symz_comm h _ _
  have hGdvd : ∀ a b, ℓ a ∣ G a b := fun a b => by rw [hGab]; exact realRoot_rootLen_dvd h (hroot a) _
  set T : Mat n := fun a b => if a = b then ℓ a else if a < b then G a b else 0 with hTdef
  have hTlow : ∀ a b, b < a → T a b = 0 := fun a b hab => by
    simp [T, ne_of_gt hab, not_lt_of_gt hab]
  have hTG : T + Tᵀ = G := by
    ext a b
    simp only [T, add_apply, transpose_apply]
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [ne_of_lt hab, ne_of_gt hab, hab, not_lt_of_gt hab]
    · simp [hGdiag a]; ring
    · simp [ne_of_lt hab, ne_of_gt hab, hab, not_lt_of_gt hab, hGsym]
  set G' : Mat n := fun a b => bil S (v a) (v b) / ℓ a with hG'def
  set cG := reflProd G' simple with hcG
  have hTc : T * cG = -Tᵀ := by
    refine mul_reflProd_simple_gen hTlow fun a j => ?_
    have h1 : T a a = ℓ a := by simp [T]
    have h2 : T a j + T j a = G a j := by
      have := congrFun (congrFun hTG a) j; simpa [add_apply, transpose_apply] using this
    rw [h1, h2, hG'def]
    simp only
    rw [← hGab]
    exact Int.mul_ediv_cancel' (hGdvd a j)
  have hc : U * coxeter B0 = -Uᵀ := companionS_mul_coxeter h hup
  have hcV : coxeter B0 * V = V * cG := by
    rw [← hprod]
    unfold reflProdS
    exact list_prod_mul_comm (fun a => reflMatS_mul_colMat h v hroot a) _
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
  obtain ⟨K, hK⟩ := reflProdS_sub_one d B0 v
  have hc1 : U * (coxeter B0 - 1) = -S := by
    rw [Matrix.mul_sub, hc, Matrix.mul_one, hS]; abel
  have hdetS : S.det ≠ 0 := det_symz_ne h hdet
  have hdetc1 : (coxeter B0 - 1).det ≠ 0 := by
    intro h0
    have := congrArg det hc1
    rw [det_mul, h0, mul_zero, det_neg] at this
    exact hdetS (by
      rcases neg_one_pow_eq_or ℤ (Fintype.card (Fin n)) with h' | h' <;> rw [h'] at this <;> linarith)
  have hdetV : V.det ≠ 0 := by
    intro h0
    rw [← hprod, hK, det_mul, h0, zero_mul] at hdetc1
    exact hdetc1 rfl
  have hdetG : G.det ≠ 0 := by
    rw [hGdef, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hdetV hdetS) hdetV
  have hdetM : (cG - 1).det ≠ 0 := by
    intro h0
    have := congrArg det hTc1
    rw [det_mul, h0, mul_zero, det_neg] at this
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
  have h1 : W b a = 0 := by rw [hW]; exact hTlow b a hab
  rw [← h1, hWdef, transpose_colMat_mul_mul_apply]

/-! ### The enlargement `bigQ` -/

/-- The symmetrizer `(d, d)` of `bigQ B⁰ w`. -/
def dd (d : Fin n → ℤ) : Fin (n + n) → ℤ := Fin.append d d

@[simp] lemma dd_castAdd (d : Fin n → ℤ) (a : Fin n) : dd d (Fin.castAdd n a) = d a := by
  simp [dd]

@[simp] lemma dd_natAdd (d : Fin n → ℤ) (a : Fin n) : dd d (Fin.natAdd n a) = d a :=
  Fin.append_right d d a

lemma isSymz_bigQ {d : Fin n → ℤ} {B0 : Mat n} (h : IsSymz d B0) (w : ℤ) : IsSymz (dd d) (bigQ B0 w) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · induction i using Fin.addCases
    · rw [dd_castAdd]; exact h.pos _
    · rw [dd_natAdd]; exact h.pos _
  · induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [dd_castAdd, dd_castAdd, bigQ_cc, bigQ_cc, h.2]
    · rename_i a b; rw [dd_castAdd, dd_natAdd, bigQ_cn, bigQ_nc]; split_ifs <;> simp_all
    · rename_i a b; rw [dd_castAdd, dd_natAdd, bigQ_cn, bigQ_nc]; split_ifs <;> simp_all
    · rw [bigQ_nn, bigQ_nn]; simp

/-- The library's `cartan_bigQ_det_ne` without skewness (the proof never uses it). -/
lemma cartan_bigQ_det_neS {B0 : Mat n} {w : ℤ}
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

lemma companionS_bigQ_cc {d : Fin n → ℤ} {B0 : Mat n} {w : ℤ} (a b : Fin n) :
    companionS (dd d) (bigQ B0 w) (Fin.castAdd n a) (Fin.castAdd n b) = companionS d B0 a b := by
  simp only [companionS, (Fin.castAdd_injective n n).eq_iff, castAdd_lt_iff, bigQ_cc, dd_castAdd]

/-- **Igusa–Schiffler for seeds, skew-symmetrizable** (staged on `STAllS`): the `c`-vectors of a seed can be
ordered with the positive ones first so that `χ₀(c_{τ b}, c_{τ a}) = 0` for `a < b`. -/
theorem seedGramS_st (hST : STAllS) {d : Fin n → ℤ} {B0 : Mat n} (h : IsSymz d B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ a b, a < b →
        bil (companionS d B0) ((seedOf B0 ks).cvec (τ b)) ((seedOf B0 ks).cvec (τ a)) = 0) ∧
      (∀ a b, a < b → ¬ (Nonpos ((seedOf B0 ks).cvec (τ a)) ∧
        Nonneg ((seedOf B0 ks).cvec (τ b)))) := by
  set N := ∑ a, ∑ b, |cartan B0 a b| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  set w : ℤ := 4 * N + 1 with hw
  have hBs : IsSymz (dd d) (bigQ B0 w) := isSymz_bigQ h w
  have hBu : UpperLabelled (bigQ B0 w) := bigQ_upper hup (by omega)
  have hBd := cartan_bigQ_det_neS (B0 := B0) (w := w) (by omega)
  set t := seedOf B0 ks with ht
  set t' := seedOf (bigQ B0 w) (ks.map (Fin.castAdd n)) with ht'
  obtain ⟨hroots', -, τ', hpos', hcox'⟩ :=
    (hST _ (dd d) (bigQ B0 w) hBs hBu t'.cvec) ⟨ks.map (Fin.castAdd n), 1, fun _ => rfl⟩
  have hIS' := igusaSchiffler_nondegS hBs hBu (fun a => t'.cvec (τ' a))
    (fun a => hroots' (τ' a)) hcox' hBd
  obtain ⟨-, hC, hC0⟩ := bigQ_seed (B0 := B0) (w := w) ks
  have e1 : ∀ p i, t'.cvec (Fin.castAdd n p) (Fin.castAdd n i) = t.cvec p i := fun p i => hC i p
  have e0 : ∀ p i, t'.cvec (Fin.castAdd n p) (Fin.natAdd n i) = 0 := fun p i => hC0 i p
  have hnn : ∀ p, Nonneg (t'.cvec (Fin.castAdd n p)) ↔ Nonneg (t.cvec p) := fun p => by
    constructor
    · intro h i
      have := h (Fin.castAdd n i)
      rwa [e1] at this
    · intro h i
      induction i using Fin.addCases with
      | left i => rw [e1]; exact h i
      | right i => rw [e0]
  have hnp : ∀ p, Nonpos (t'.cvec (Fin.castAdd n p)) ↔ Nonpos (t.cvec p) := fun p => by
    constructor
    · intro h i
      have := h (Fin.castAdd n i)
      rwa [e1] at this
    · intro h i
      induction i using Fin.addCases with
      | left i => rw [e1]; exact h i
      | right i => rw [e0]
  have hbil : ∀ p q, bil (companionS (dd d) (bigQ B0 w)) (t'.cvec (Fin.castAdd n p))
      (t'.cvec (Fin.castAdd n q)) = bil (companionS d B0) (t.cvec p) (t.cvec q) := fun p q => by
    simp only [bil, dotProduct, mulVec, Fin.sum_univ_add, e1, e0, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, companionS_bigQ_cc]
  set f : Fin n → ℕ := fun v => (τ'.symm (Fin.castAdd n v) : ℕ) with hf
  have hfi : Function.Injective f := fun v v' h =>
    Fin.castAdd_injective n n (τ'.symm.injective (Fin.ext h))
  set σ := Tuple.sort f with hσ
  set ps : Fin n → Fin (n + n) := fun a => τ'.symm (Fin.castAdd n (σ a)) with hps
  have hpsσ : ∀ a, τ' (ps a) = Fin.castAdd n (σ a) := fun a => by simp [hps]
  have hpslt : ∀ a b, a < b → ps a < ps b := by
    intro a b h
    have h1 := Tuple.monotone_sort f h.le
    simp only [Function.comp, hf] at h1
    have hne : f (σ a) ≠ f (σ b) := fun e => h.ne (σ.injective (hfi e))
    exact Fin.lt_def.2 (lt_of_le_of_ne h1 hne)
  refine ⟨σ, fun a b hab => ?_, fun a b hab => ?_⟩
  · have := hIS' (ps a) (ps b) (hpslt a b hab)
    simp only [hpsσ] at this
    rw [hbil] at this
    exact this
  · have := hpos' (ps a) (ps b) (hpslt a b hab)
    simpa only [hpsσ, hnn, hnp] using this

end QuiverMutation.SkewP
