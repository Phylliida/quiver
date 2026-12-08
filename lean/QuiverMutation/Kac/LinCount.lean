import Mathlib

/-!
# Counting matrices over finite fields (KAC-PROOF.md §5.2, Lemma 5.3)

* `card_GL_ge`: `q^{r²} ≤ 2^r · |GL_r(F)|`.
* `exists_rank_factor`: a matrix of rank `r` is `P * Q` with `P` (`m × r`) of rank `r`.
* `card_sq_le`: `#{N ∈ Mat_m(F) : N * N = c • N, rank N = r} · |GL_r(F)| ≤ q^{m r} · q^{r (m − r)}`
  (rank factorization; fibres of `(P, Q) ↦ P Q` contain `(P g, g⁻¹ Q)`).
-/

namespace QuiverMutation.KacThm

open Matrix Module

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

/-- `q^{r²} ≤ 2^r · |GL_r(F)|`. -/
theorem card_GL_ge (r : ℕ) : q ^ (r * r) ≤ 2 ^ r * Nat.card (GL (Fin r) F) := by
  rw [Matrix.card_GL_field]
  have hq : 2 ≤ q := Fintype.one_lt_card
  have h : ∀ i : Fin r, q ^ r ≤ 2 * (q ^ r - q ^ (i : ℕ)) := by
    intro i
    have h1 : q ^ ((i : ℕ) + 1) ≤ q ^ r := Nat.pow_le_pow_right (by omega) i.2
    have h2 : 2 * q ^ (i : ℕ) ≤ q ^ ((i : ℕ) + 1) := by rw [pow_succ]; nlinarith [pow_pos (show 0 < q by omega) (i : ℕ)]
    omega
  calc q ^ (r * r) = ∏ _i : Fin r, q ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    _ ≤ ∏ i : Fin r, 2 * (q ^ r - q ^ (i : ℕ)) := Finset.prod_le_prod' fun i _ => h i
    _ = 2 ^ r * ∏ i : Fin r, (q ^ r - q ^ (i : ℕ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {m r : ℕ}

/-- **Rank factorization.** -/
theorem exists_rank_factor (N : Matrix (Fin m) (Fin m) F) (hN : N.rank = r) :
    ∃ (P : Matrix (Fin m) (Fin r) F) (Q : Matrix (Fin r) (Fin m) F), P.rank = r ∧ N = P * Q := by
  classical
  set U := LinearMap.range N.mulVecLin
  have hU : finrank F U = r := hN
  let b := Module.finBasisOfFinrankEq F U hU
  set P : Matrix (Fin m) (Fin r) F := Matrix.of fun x j => (b j : Fin m → F) x
  set Q : Matrix (Fin r) (Fin m) F := Matrix.of fun j y =>
    b.repr ⟨N *ᵥ Pi.single y 1, LinearMap.mem_range.2 ⟨_, rfl⟩⟩ j
  refine ⟨P, Q, ?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_cols]
    have hcols : Set.range P.col = Set.range (fun j => ((b j : U) : Fin m → F)) := by
      ext v
      constructor <;> rintro ⟨y, rfl⟩ <;> exact ⟨y, rfl⟩
    rw [hcols, finrank_span_eq_card]
    · simp
    · exact b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  · ext x y
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply]
    have := congrArg (fun w : U => (w : Fin m → F) x)
      (b.sum_repr ⟨N *ᵥ Pi.single y 1, LinearMap.mem_range.2 ⟨_, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Finset.sum_congr rfl fun j _ => mul_comm ((b j : Fin m → F) x) _, this]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A matrix with independent columns has a left inverse. -/
lemma exists_left_inv {P : Matrix (Fin m) (Fin r) F} (hP : P.rank = r) :
    ∃ L : Matrix (Fin r) (Fin m) F, L * P = 1 := by
  have hker : LinearMap.ker P.mulVecLin = ⊥ := by
    have := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [show finrank F (LinearMap.range P.mulVecLin) = r from hP, Module.finrank_fin_fun] at this
    exact Submodule.finrank_eq_zero.1 (by omega)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

/-- A matrix with independent rows has a right inverse. -/
lemma exists_right_inv {Q : Matrix (Fin r) (Fin m) F} (hQ : Q.rank = r) :
    ∃ R : Matrix (Fin m) (Fin r) F, Q * R = 1 := by
  have hrange : LinearMap.range Q.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [show finrank F (LinearMap.range Q.mulVecLin) = r from hQ, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ hrange
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

set_option maxHeartbeats 800000 in
/-- For fixed `P` of rank `r`, `#{Q : Q P = C} ≤ q^{r (m − r)}`. -/
lemma card_fiber_le (P : Matrix (Fin m) (Fin r) F) (hP : P.rank = r) (C : Matrix (Fin r) (Fin r) F) :
    (Finset.univ.filter fun Q : Matrix (Fin r) (Fin m) F => Q * P = C).card ≤ q ^ (r * (m - r)) := by
  classical
  obtain ⟨L, hL⟩ := exists_left_inv hP
  let φ : Matrix (Fin r) (Fin m) F →ₗ[F] Matrix (Fin r) (Fin r) F :=
    { toFun := fun Q => Q * P
      map_add' := fun A B => Matrix.add_mul A B P
      map_smul' := fun c A => Matrix.smul_mul c A P }
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro D; exact ⟨D * L, by simp [φ, Matrix.mul_assoc, hL]⟩
  have hker : finrank F (LinearMap.ker φ) = r * (m - r) := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_matrix, Module.finrank_matrix] at this
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at this
    have hle : r ≤ m := hP ▸ Matrix.rank_le_card_height P |>.trans (by simp)
    rw [Nat.mul_sub]; omega
  by_cases hne : ∃ Q0 : Matrix (Fin r) (Fin m) F, Q0 * P = C
  · obtain ⟨Q0, hQ0⟩ := hne
    have hcard : Fintype.card (LinearMap.ker φ) = q ^ (r * (m - r)) := by
      rw [Module.card_eq_pow_finrank (K := F), hker]
    calc (Finset.univ.filter fun Q : Matrix (Fin r) (Fin m) F => Q * P = C).card
        ≤ ((Finset.univ : Finset (LinearMap.ker φ)).image
            (fun z : LinearMap.ker φ => (z : Matrix (Fin r) (Fin m) F) + Q0)).card := by
          apply Finset.card_le_card
          intro Q hQ
          rw [Finset.mem_image]
          have hmem : Q - Q0 ∈ LinearMap.ker φ := by
            rw [LinearMap.mem_ker]
            change (Q - Q0) * P = 0
            rw [Matrix.sub_mul, (Finset.mem_filter.1 hQ).2, hQ0, sub_self]
          exact ⟨⟨Q - Q0, hmem⟩, Finset.mem_univ _, sub_add_cancel Q Q0⟩
      _ ≤ Fintype.card (LinearMap.ker φ) := Finset.card_image_le.trans (by simp)
      _ = q ^ (r * (m - r)) := hcard
  · push Not at hne
    have : (Finset.univ.filter fun Q : Matrix (Fin r) (Fin m) F => Q * P = C) = ∅ := by
      ext Q; simp [hne Q]
    rw [this]; simp


/-- `N = P Q` with `N * N = c • N` and `P`, `Q` of rank `r = rank N` forces `Q P = c • 1`. -/
lemma QP_eq {N : Matrix (Fin m) (Fin m) F} {P : Matrix (Fin m) (Fin r) F} {Q : Matrix (Fin r) (Fin m) F}
    (hP : P.rank = r) (hN : N.rank = r) (hNPQ : N = P * Q) {c : F} (hsq : N * N = c • N) :
    Q * P = c • 1 := by
  obtain ⟨L, hL⟩ := exists_left_inv hP
  have hQ : Q.rank = r := by
    have h1 : N.rank ≤ Q.rank := by rw [hNPQ]; exact Matrix.rank_mul_le_right P Q
    have h2 : Q.rank ≤ r := (Matrix.rank_le_card_height Q).trans (by simp)
    omega
  obtain ⟨R, hR⟩ := exists_right_inv hQ
  have := congrArg (fun X => L * X * R) hsq
  simp only [hNPQ] at this
  calc Q * P = (L * P) * (Q * P) * (Q * R) := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    _ = L * (P * Q * (P * Q)) * R := by simp only [Matrix.mul_assoc]
    _ = L * (c • (P * Q)) * R := this
    _ = c • ((L * P) * (Q * R)) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = c • 1 := by rw [hL, hR, Matrix.one_mul]

/-- **Counting matrices with `N² = c N` of rank `r`.** -/
theorem card_sq_le (c : F) (r : ℕ) :
    (Finset.univ.filter fun N : Matrix (Fin m) (Fin m) F => N * N = c • N ∧ N.rank = r).card *
      Nat.card (GL (Fin r) F) ≤ q ^ (m * r) * q ^ (r * (m - r)) := by
  classical
  set S := Finset.univ.filter fun N : Matrix (Fin m) (Fin m) F => N * N = c • N ∧ N.rank = r
  have hfac : ∀ N : Matrix (Fin m) (Fin m) F, ∃ PQ : Matrix (Fin m) (Fin r) F × Matrix (Fin r) (Fin m) F,
      N ∈ S → PQ.1.rank = r ∧ N = PQ.1 * PQ.2 := by
    intro N
    by_cases hN : N ∈ S
    · obtain ⟨P, Q, h1, h2⟩ := exists_rank_factor N (Finset.mem_filter.1 hN).2.2
      exact ⟨(P, Q), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hN⟩
  choose PQ hPQ using hfac
  set D := Finset.univ.filter fun PQ : Matrix (Fin m) (Fin r) F × Matrix (Fin r) (Fin m) F =>
    PQ.1.rank = r ∧ PQ.2 * PQ.1 = c • 1
  have hD : ∀ N ∈ S, (PQ N).2 * (PQ N).1 = c • 1 := fun N hN =>
    QP_eq (hPQ N hN).1 (Finset.mem_filter.1 hN).2.2 (hPQ N hN).2 (Finset.mem_filter.1 hN).2.1
  have hinj : (S ×ˢ (Finset.univ : Finset (GL (Fin r) F))).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun x => ((PQ x.1).1 * (x.2 : Matrix (Fin r) (Fin r) F),
      ((x.2⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) * (PQ x.1).2))
    · intro x hx
      have hx1 : x.1 ∈ S := (Finset.mem_product.1 hx).1
      simp only [D, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_invertible _)]
        · exact (hPQ x.1 hx1).1
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (PQ x.1).2, hD x.1 hx1, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · intro x hx y hy hxy
      have hx1 : x.1 ∈ S := (Finset.mem_product.1 hx).1
      have hy1 : y.1 ∈ S := (Finset.mem_product.1 hy).1
      simp only [Prod.mk.injEq] at hxy
      have hN : x.1 = y.1 := by
        rw [(hPQ x.1 hx1).2, (hPQ y.1 hy1).2]
        calc (PQ x.1).1 * (PQ x.1).2 = ((PQ x.1).1 * (x.2 : Matrix (Fin r) (Fin r) F)) *
              (((x.2⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) * (PQ x.1).2) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc (x.2 : Matrix (Fin r) (Fin r) F),
                ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
          _ = ((PQ y.1).1 * (y.2 : Matrix (Fin r) (Fin r) F)) *
              (((y.2⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) * (PQ y.1).2) := by rw [hxy.1, hxy.2]
          _ = (PQ y.1).1 * (PQ y.1).2 := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc (y.2 : Matrix (Fin r) (Fin r) F),
                ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      have hg : x.2 = y.2 := by
        obtain ⟨L, hL⟩ := exists_left_inv (hPQ x.1 hx1).1
        have h1 := hxy.1
        rw [hN] at h1
        have := congrArg (fun X => L * X) h1
        simp only [← Matrix.mul_assoc] at this
        rw [show (PQ y.1).1 = (PQ x.1).1 by rw [hN], hL, Matrix.one_mul, Matrix.one_mul] at this
        exact Units.ext this
      exact Prod.ext hN hg
  have hDcard : D.card ≤ q ^ (m * r) * q ^ (r * (m - r)) := by
    have : D.card = ∑ P : Matrix (Fin m) (Fin r) F,
        (Finset.univ.filter fun Q : Matrix (Fin r) (Fin m) F => P.rank = r ∧ Q * P = c • 1).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.card_filter]
    rw [this]
    calc ∑ P : Matrix (Fin m) (Fin r) F,
        (Finset.univ.filter fun Q : Matrix (Fin r) (Fin m) F => P.rank = r ∧ Q * P = c • 1).card
        ≤ ∑ _P : Matrix (Fin m) (Fin r) F, q ^ (r * (m - r)) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hP : P.rank = r
          · simpa [hP] using card_fiber_le P hP (c • 1)
          · simp [hP]
      _ = q ^ (m * r) * q ^ (r * (m - r)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          congr 1
          change Fintype.card (Fin m → Fin r → F) = _
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [← pow_mul, mul_comm]
  rw [Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card] at hinj
  exact hinj.trans hDcard

/-! ### Intertwiners of idempotents -/

section Idem

variable {m' r' : ℕ}

lemma rank_one_sub_idem {A : Matrix (Fin m) (Fin m) F} (hA : A * A = A) (hr : A.rank = r) :
    (1 - A).rank = m - r := by
  have hker : LinearMap.ker A.mulVecLin = LinearMap.range (1 - A).mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro h; exact ⟨x, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_zero]⟩
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hA, sub_self, Matrix.zero_mulVec]
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker, Module.finrank_fin_fun] at this
  change finrank F (LinearMap.range (1 - A).mulVecLin) = m - r
  have h2 : finrank F (LinearMap.range A.mulVecLin) = r := hr
  omega

/-- **Intertwiners of idempotents**: `|{M : B M = M A}| ≤ q^{r r' + (m − r)(m' − r')}`. -/
theorem card_inter_idem {A : Matrix (Fin m) (Fin m) F} {B : Matrix (Fin m') (Fin m') F}
    (hA : A * A = A) (hB : B * B = B) (hrA : A.rank = r) (hrB : B.rank = r') :
    (Finset.univ.filter fun M : Matrix (Fin m') (Fin m) F => B * M = M * A).card ≤
      q ^ (r' * r) * q ^ ((m' - r') * (m - r)) := by
  classical
  obtain ⟨P, Q, hP, hPQ⟩ := exists_rank_factor A hrA
  obtain ⟨P', Q', hP', hPQ'⟩ := exists_rank_factor B hrB
  have hA1 : (1 - A) * (1 - A) = (1 : F) • (1 - A) := by
    rw [one_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA]; simp
  have hB1 : (1 - B) * (1 - B) = (1 : F) • (1 - B) := by
    rw [one_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hB]; simp
  obtain ⟨Pb, Qb, hPb, hPQb⟩ := exists_rank_factor (1 - A) (rank_one_sub_idem hA hrA)
  obtain ⟨Pb', Qb', hPb', hPQb'⟩ := exists_rank_factor (1 - B) (rank_one_sub_idem hB hrB)
  let φ : Matrix (Fin m') (Fin m) F → Matrix (Fin r') (Fin r) F × Matrix (Fin (m' - r')) (Fin (m - r)) F :=
    fun M => (Q' * M * P, Qb' * M * Pb)
  have hrec : ∀ M : Matrix (Fin m') (Fin m) F, B * M = M * A →
      M = P' * (φ M).1 * Q + Pb' * (φ M).2 * Qb := by
    intro M hM
    have e1 : P' * (Q' * M * P) * Q = B * M * A := by rw [hPQ', hPQ]; simp only [Matrix.mul_assoc]
    have e2 : Pb' * (Qb' * M * Pb) * Qb = (1 - B) * M * (1 - A) := by
      rw [hPQb', hPQb]; simp only [Matrix.mul_assoc]
    have h1 : B * M * A = M * A := by rw [hM, Matrix.mul_assoc, hA]
    have h2 : (1 - B) * M * (1 - A) = M - M * A := by
      rw [Matrix.sub_mul, Matrix.one_mul, hM, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        Matrix.mul_assoc, hA, sub_self, sub_zero]
    simp only [φ, e1, e2, h1, h2]
    abel
  calc (Finset.univ.filter fun M : Matrix (Fin m') (Fin m) F => B * M = M * A).card
      ≤ (Finset.univ : Finset (Matrix (Fin r') (Fin r) F × Matrix (Fin (m' - r')) (Fin (m - r)) F)).card := by
        apply Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _)
        intro M hM N hN h
        rw [hrec M (Finset.mem_filter.1 hM).2, hrec N (Finset.mem_filter.1 hN).2, h]
    _ = q ^ (r' * r) * q ^ ((m' - r') * (m - r)) := by
        rw [Finset.card_univ, Fintype.card_prod]
        congr 1
        · change Fintype.card (Fin r' → Fin r → F) = _
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [← pow_mul, mul_comm]
        · change Fintype.card (Fin (m' - r') → Fin (m - r) → F) = _
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [← pow_mul, mul_comm]

end Idem

/-! ### Intertwiners of square-zero matrices -/

section SqZero

variable {m' r' : ℕ}

/-- `M ↦ B M − M A`. -/
def interMap (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    Matrix (Fin m') (Fin m) F →ₗ[F] Matrix (Fin m') (Fin m) F where
  toFun M := B * M - M * A
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c M := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

lemma card_filter_inter (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    (Finset.univ.filter fun M : Matrix (Fin m') (Fin m) F => B * M = M * A).card =
      q ^ finrank F (LinearMap.ker (interMap A B)) := by
  classical
  rw [← Module.card_eq_pow_finrank (K := F), Fintype.card_subtype]
  congr 1
  ext M
  simp [interMap, sub_eq_zero]

lemma finrank_range_mulVecLin {A : Matrix (Fin m) (Fin m) F} {r : ℕ} (h : A.rank = r) :
    finrank F (LinearMap.range A.mulVecLin) = r := h

lemma finrank_ker_mulVecLin {A : Matrix (Fin m) (Fin m) F} {r : ℕ} (h : A.rank = r) :
    finrank F (LinearMap.ker A.mulVecLin) = m - r := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_range_mulVecLin h, Module.finrank_fin_fun] at this
  omega

set_option maxHeartbeats 1600000 in
/-- **Intertwiners of square-zero matrices**: `|{M : B M = M A}| ≤ q^{(m − r)(m' − r') + r r'}`. -/
theorem card_inter_sqzero {A : Matrix (Fin m) (Fin m) F} {B : Matrix (Fin m') (Fin m') F}
    (hA : A * A = 0) (hB : B * B = 0) (hrA : A.rank = r) (hrB : B.rank = r') :
    (Finset.univ.filter fun M : Matrix (Fin m') (Fin m) F => B * M = M * A).card ≤
      q ^ ((m - r) * (m' - r') + r * r') := by
  classical
  rw [card_filter_inter]
  apply Nat.pow_le_pow_right Fintype.card_pos
  set a := A.mulVecLin
  set b := B.mulVecLin
  set U := LinearMap.ker a
  set U' := LinearMap.ker b
  set W0 := LinearMap.range a
  set W0' := LinearMap.range b
  have hW0 : W0 ≤ U := by
    rintro _ ⟨x, rfl⟩
    simp only [U, LinearMap.mem_ker, a, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hA,
      Matrix.zero_mulVec]
  have hW0' : W0' ≤ U' := by
    rintro _ ⟨x, rfl⟩
    simp only [U', LinearMap.mem_ker, b, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hB,
      Matrix.zero_mulVec]
  have fU : finrank F U = m - r := finrank_ker_mulVecLin hrA
  have fU' : finrank F U' = m' - r' := finrank_ker_mulVecLin hrB
  have fW0 : finrank F W0 = r := hrA
  have fW0' : finrank F W0' = r' := hrB
  have h2r : r ≤ m - r := by
    have := Submodule.finrank_mono hW0; rw [fW0, fU] at this; exact this
  -- intertwining
  have hcomm : ∀ M ∈ LinearMap.ker (interMap A B), ∀ x, M *ᵥ (A *ᵥ x) = B *ᵥ (M *ᵥ x) := by
    intro M hM x
    have : B * M = M * A := sub_eq_zero.1 hM
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this]
  have hmapU : ∀ M ∈ LinearMap.ker (interMap A B), ∀ x ∈ U, M *ᵥ x ∈ U' := by
    intro M hM x hx
    simp only [U', LinearMap.mem_ker, b, Matrix.mulVecLin_apply]
    rw [← hcomm M hM x]
    have : A *ᵥ x = 0 := hx
    rw [this, Matrix.mulVec_zero]
  -- `Φ`: restriction to `U`
  let Φ : LinearMap.ker (interMap A B) →ₗ[F] (U →ₗ[F] U') :=
    { toFun := fun M => (M.1.mulVecLin).restrict (fun x hx => hmapU M.1 M.2 x hx)
      map_add' := fun M N => LinearMap.ext fun x => Subtype.ext (by
        simp [LinearMap.restrict_apply, Matrix.add_mulVec])
      map_smul' := fun c M => LinearMap.ext fun x => Subtype.ext (by
        simp [LinearMap.restrict_apply, Matrix.smul_mulVec]) }
  -- the range of `Φ` preserves `W0 → W0'`
  let S : Submodule F (U →ₗ[F] U') :=
    { carrier := {f | ∀ x : U, (x : Fin m → F) ∈ W0 → ((f x : U') : Fin m' → F) ∈ W0'}
      add_mem' := fun hf hg x hx => by simpa using W0'.add_mem (hf x hx) (hg x hx)
      zero_mem' := fun x _ => by simp
      smul_mem' := fun c f hf x hx => by simpa using W0'.smul_mem c (hf x hx) }
  have hrangeS : LinearMap.range Φ ≤ S := by
    rintro _ ⟨M, rfl⟩ x hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨M.1 *ᵥ y, ?_⟩
    change B *ᵥ (M.1 *ᵥ y) = M.1 *ᵥ (x : Fin m → F)
    rw [← hcomm M.1 M.2 y]
    congr 1
  -- `finrank S ≤ r r' + (m − 2r)(m' − r')`: a complement `W` of `W0` inside `U`
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (W0.comap U.subtype)
  set W : Submodule F (Fin m → F) := W'.map U.subtype
  have hWU : W ≤ U := Submodule.map_subtype_le U W'
  have fW0U : finrank F (W0.comap U.subtype) = r := by
    rw [← fW0]
    exact (Submodule.comapSubtypeEquivOfLe hW0).finrank_eq
  have fW : finrank F W = m - r - r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW'
    have h2 : finrank F W = finrank F W' :=
      (Submodule.equivMapOfInjective U.subtype Subtype.val_injective W').finrank_eq.symm
    omega
  have hdec : ∀ x : U, ∃ y ∈ W0, ∃ z ∈ W, (x : Fin m → F) = y + z := by
    intro x
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hW'.sup_eq_top ▸ Submodule.mem_top :
      x ∈ W0.comap U.subtype ⊔ W')
    exact ⟨y, hy, z, ⟨z, hz, rfl⟩, by rw [← hyz]; rfl⟩
  let θ : S →ₗ[F] (W0 →ₗ[F] W0') × (W →ₗ[F] U') :=
    { toFun := fun f => (LinearMap.codRestrict W0' (U'.subtype ∘ₗ f.1 ∘ₗ Submodule.inclusion hW0)
          (fun x => f.2 _ x.2), f.1 ∘ₗ Submodule.inclusion hWU)
      map_add' := fun f g => by ext <;> simp
      map_smul' := fun c f => by ext <;> simp }
  have hθ : Function.Injective θ := by
    intro f g hfg
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h1 := congrArg Prod.fst hfg
    have h2 := congrArg Prod.snd hfg
    obtain ⟨y, hy, z, hz, hx⟩ := hdec x
    have hxe : x = ⟨y, hW0 hy⟩ + ⟨z, hWU hz⟩ := Subtype.ext hx
    rw [hxe, map_add, map_add]
    congr 1
    · have := LinearMap.congr_fun h1 ⟨y, hy⟩
      apply Subtype.ext
      exact congrArg (fun w : W0' => (w : Fin m' → F)) this
    · exact LinearMap.congr_fun h2 ⟨z, hz⟩
  have fS : finrank F S ≤ r * r' + (m - r - r) * (m' - r') := by
    have := LinearMap.finrank_le_finrank_of_injective hθ
    rwa [Module.finrank_prod, Module.finrank_linearMap, Module.finrank_linearMap, fW0, fW0', fW, fU']
      at this
  -- `finrank (ker Φ) ≤ r (m' − r')`
  obtain ⟨V1, hV1⟩ := Submodule.exists_isCompl U
  have fV1 : finrank F V1 = r := by
    have := Submodule.finrank_add_eq_of_isCompl hV1
    rw [fU, Module.finrank_fin_fun] at this
    have hle : r ≤ m := by
      have := Matrix.rank_le_card_height A; rw [hrA] at this; simpa using this
    omega
  have hmapV : ∀ M : LinearMap.ker Φ, ∀ x ∈ V1, M.1.1 *ᵥ x ∈ U' := by
    intro M x _
    simp only [U', LinearMap.mem_ker, b, Matrix.mulVecLin_apply]
    rw [← hcomm M.1.1 M.1.2 x]
    have h0 := LinearMap.congr_fun (LinearMap.mem_ker.1 M.2) ⟨A *ᵥ x, hW0 ⟨x, rfl⟩⟩
    exact congrArg Subtype.val h0
  let κ : LinearMap.ker Φ →ₗ[F] (V1 →ₗ[F] U') :=
    { toFun := fun M => (M.1.1.mulVecLin).restrict (fun x hx => hmapV M x hx)
      map_add' := fun M N => LinearMap.ext fun x => Subtype.ext (by
        simp [LinearMap.restrict_apply, Matrix.add_mulVec])
      map_smul' := fun c M => LinearMap.ext fun x => Subtype.ext (by
        simp [LinearMap.restrict_apply, Matrix.smul_mulVec]) }
  have hκ : Function.Injective κ := by
    intro M N hMN
    have hall : ∀ x, M.1.1 *ᵥ x = N.1.1 *ᵥ x := by
      intro x
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hV1.sup_eq_top ▸ Submodule.mem_top :
        x ∈ U ⊔ V1)
      have h1 : M.1.1 *ᵥ y = 0 := by
        have h0 := LinearMap.congr_fun (LinearMap.mem_ker.1 M.2) ⟨y, hy⟩
        exact congrArg Subtype.val h0
      have h1' : N.1.1 *ᵥ y = 0 := by
        have h0 := LinearMap.congr_fun (LinearMap.mem_ker.1 N.2) ⟨y, hy⟩
        exact congrArg Subtype.val h0
      have h2 : M.1.1 *ᵥ z = N.1.1 *ᵥ z := by
        have h0 := LinearMap.congr_fun hMN ⟨z, hz⟩
        exact congrArg Subtype.val h0
      rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h1', h2]
    apply Subtype.ext; apply Subtype.ext
    ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have fK : finrank F (LinearMap.ker Φ) ≤ r * (m' - r') := by
    have := LinearMap.finrank_le_finrank_of_injective hκ
    rwa [Module.finrank_linearMap, fV1, fU'] at this
  have hrn := LinearMap.finrank_range_add_finrank_ker (K := F) (V := LinearMap.ker (interMap A B))
    (V₂ := U →ₗ[F] U') Φ
  have fR : finrank F (LinearMap.range Φ) ≤ finrank F S := Submodule.finrank_mono hrangeS
  -- arithmetic
  have key : r * r' + (m - r - r) * (m' - r') + r * (m' - r') = (m - r) * (m' - r') + r * r' := by
    have : m - r = (m - r - r) + r := by omega
    conv_rhs => rw [this, add_mul]
    ring
  omega

end SqZero

end QuiverMutation.KacThm
