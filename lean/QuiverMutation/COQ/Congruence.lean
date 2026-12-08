import QuiverMutation.COQ.TotallyProper
import QuiverMutation.FPST.Proper

/-!
# Integral congruence of unipotent companions ([FN, §4, §7, §8])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

The unipotent companion of the linearly ordered quiver `(B, o)` is `companionAt B o`
(`= companion (relabel o B)`: `1` on the diagonal, `-b` above, `0` below, rows and columns in the
order `o`) [FN, Def 4.2].

* `IntCongr` [FN, Def 4.1]: `U' = G U Gᵀ` for some `G ∈ GL_n(ℤ)`; an equivalence relation.
* **`fn_prop_4_4`** ([FN, Prop 4.4]): cyclic shifts preserve the congruence class (from `rot_gram`).
* **`fn_prop_4_5`** ([FN, Prop 4.5]): wiggles preserve it (`U' = s U s`).
* **`fn_thm_7_1`** ([FN, Thm 7.1]): proper mutations and wiggles preserve the integral congruence
  class of a unipotent companion; i.e. it is constant on the proper mutation class. The single
  proper mutation is `FPST.proper_companion_congr` (`U' = Fᵀ U F` with Tang's `F`, `F² = 1`).
* `fn_lemma_4_8`, **`fn_cor_7_5`** ([FN, Lemma 4.8, Cor 7.5]): the `GL_n(ℤ)` conjugacy class of the
  cosquare `U^{-T} U` is preserved.
* `alexPoly U = det(t U - Uᵀ)`; **`fn_cor_8_5`** ([FN, Cor 8.5]): invariant under cyclic shifts,
  wiggles and proper mutations; `alexPoly_eq_charpoly` ([FN, (8.1)]): it is the characteristic
  polynomial of the cosquare; **`fn_prop_8_10`** ([FN, Prop 8.10]): `Δ(t) = (-t)ⁿ Δ(t⁻¹)`;
  **`fn_prop_8_11`** ([FN, Prop 8.11]): `det B = (-1)ⁿ Δ(1)`.
* **`fn_cor_14_2`** ([FN, Cor 14.2]): for totally proper COQs `(B, o)` and `(μ_{ks} B, o')`, the
  unipotent companions are congruent (hence cosquares conjugate, equal Alexander polynomials).
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-! ### Integral congruence -/

/-- **[FN, Def 4.1]** `U'` is integrally congruent to `U`: `U' = G U Gᵀ` with `G ∈ GL_n(ℤ)`. -/
def IntCongr (U U' : Mat n) : Prop := ∃ G : (Mat n)ˣ, U' = (G : Mat n) * U * (G : Mat n)ᵀ

lemma IntCongr.refl (U : Mat n) : IntCongr U U := ⟨1, by simp⟩

lemma units_transpose_mul (G : (Mat n)ˣ) : ((G : Mat n)ᵀ * (↑G⁻¹ : Mat n)ᵀ) = 1 := by
  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

lemma IntCongr.symm {U U' : Mat n} (h : IntCongr U U') : IntCongr U' U := by
  obtain ⟨G, rfl⟩ := h
  refine ⟨G⁻¹, ?_⟩
  calc U = (↑G⁻¹ * ↑G) * U * ((G : Mat n)ᵀ * (↑G⁻¹ : Mat n)ᵀ) := by
        rw [Units.inv_mul, units_transpose_mul]; simp
    _ = _ := by simp only [Matrix.mul_assoc]

lemma IntCongr.trans {U U' U'' : Mat n} (h1 : IntCongr U U') (h2 : IntCongr U' U'') :
    IntCongr U U'' := by
  obtain ⟨G, rfl⟩ := h1; obtain ⟨H, rfl⟩ := h2
  exact ⟨H * G, by simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]⟩

lemma intCongr_of_mul {U U' P Q : Mat n} (hPQ : P * Q = 1) (h : U' = Pᵀ * U * P) :
    IntCongr U U' := by
  have hQP : Q * P = 1 := Matrix.mul_eq_one_comm.1 hPQ
  refine ⟨⟨Pᵀ, Qᵀ, ?_, ?_⟩, by simp [h]⟩
  · rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]

/-- The permutation matrix whose column `j` is `e_{σ j}`. -/
def permMat (σ : Equiv.Perm (Fin n)) : Mat n := fun i j => if i = σ j then 1 else 0

lemma permMat_conj (σ : Equiv.Perm (Fin n)) (M : Mat n) :
    (permMat σ)ᵀ * M * permMat σ = M.submatrix σ σ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, submatrix_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

lemma permMat_mul_symm (σ : Equiv.Perm (Fin n)) : permMat σ * permMat σ.symm = 1 := by
  ext i j
  simp only [Matrix.mul_apply, permMat, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma intCongr_submatrix (M : Mat n) (σ : Equiv.Perm (Fin n)) : IntCongr M (M.submatrix σ σ) :=
  intCongr_of_mul (permMat_mul_symm σ) (permMat_conj σ M).symm

/-! ### Cyclic shifts and wiggles -/

lemma mulVec_simple_eq (M : Mat n) (j i : Fin n) : (M *ᵥ simple j) i = M i j := by
  simp [simple, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma eq_of_mulVec_simple {M N : Mat n} (h : ∀ j, M *ᵥ simple j = N *ᵥ simple j) : M = N := by
  ext i j; have := congrFun (h j) i; rwa [mulVec_simple_eq, mulVec_simple_eq] at this

lemma rot_congr {m : ℕ} {C : Mat (m + 1)} (hC : IsSkew C) :
    IntCongr (companion C) (companion (relabel (finRotate (m + 1)) C)) := by
  set r := finRotate (m + 1)
  set P := colMat fun a => simple (r a) + C 0 (r a) • simple 0
  set Q := colMat fun j => simple (r.symm j) - C 0 j • simple (Fin.last m)
  have hC0 : C 0 0 = 0 := by have := hC 0 0; omega
  have hPQ : P * Q = 1 := by
    apply eq_of_mulVec_simple
    intro j
    rw [← Matrix.mulVec_mulVec, colMat_mulVec_simple, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, colMat_mulVec_simple, colMat_mulVec_simple, Equiv.apply_symm_apply,
      finRotate_last, hC0, zero_smul, add_zero]
    abel
  exact intCongr_of_mul hPQ (rot_gram hC).symm

/-- **[FN, Prop 4.4]** The integral congruence class of a unipotent companion is invariant under
cyclic shifts of the linear order. -/
theorem fn_prop_4_4 {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    IntCongr (companionAt B o) (companionAt B (rot o)) := by
  rcases n with _ | m
  · rw [perm_fin_zero_eq (rot o) o]; exact IntCongr.refl _
  · have h := rot_congr (C := relabel o B) (fun i j => hB (o i) (o j))
    simpa [companionAt, relabel_relabel, rot] using h

/-- **[FN, Prop 4.5]** The integral congruence class of a unipotent companion is invariant under
wiggles: exchanging adjacent positions `a`, `a+1` holding vertices not joined by an arrow conjugates
the companion by the transposition. -/
theorem fn_prop_4_5 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : b.val = a.val + 1) (h0 : B (o a) (o b) = 0) :
    companionAt B (swapO o a b) = (companionAt B o).submatrix (Equiv.swap a b) (Equiv.swap a b) := by
  ext x y
  simp only [companionAt, companion, relabel_apply, submatrix_apply, swapO, Equiv.trans_apply]
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  have h0' : B (o b) (o a) = 0 := by rw [hB, h0, neg_zero]
  by_cases hxy : x = y
  · subst hxy; simp
  rw [if_neg hxy, if_neg (fun e => hxy ((Equiv.swap a b).injective e))]
  -- the swap preserves the order of all pairs except `{a, b}`
  by_cases hp : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h0', neg_zero, ite_self]
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h0, neg_zero, ite_self]
  · push Not at hp
    have key : Equiv.swap a b x < Equiv.swap a b y ↔ x < y :=
      swap_lt_iff hab (fun h => hp.1 h.1 h.2) (fun h => hp.2 h.1 h.2)
    by_cases hlt : x < y
    · rw [if_pos hlt, if_pos (key.2 hlt)]
    · rw [if_neg hlt, if_neg (fun h => hlt (key.1 h))]

lemma intCongr_swap {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : b.val = a.val + 1) (h0 : B (o a) (o b) = 0) :
    IntCongr (companionAt B o) (companionAt B (swapO o a b)) := by
  rw [fn_prop_4_5 hB hab h0]; exact intCongr_submatrix _ _

lemma intCongr_of_wMove {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : WMove B o o') : IntCongr (companionAt B o) (companionAt B o') := by
  rcases h with rfl | ⟨a, b, hab, h0, rfl⟩
  · exact fn_prop_4_4 hB o
  · exact intCongr_swap hB hab h0

lemma intCongr_of_wEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : WEquiv B o o') : IntCongr (companionAt B o) (companionAt B o') := by
  induction h with
  | refl => exact IntCongr.refl _
  | tail _ hs ih => exact ih.trans (intCongr_of_wMove hB hs)

/-! ### One proper mutation -/

lemma companionAt_eq_submatrix (B : Mat n) (o : Equiv.Perm (Fin n)) :
    companionAt B o = (FPST.companionBy B fun v => (opos o v : ℤ)).submatrix o o := by
  ext a b
  simp only [companionAt, companion, relabel_apply, submatrix_apply, FPST.companionBy, opos,
    Equiv.symm_apply_apply, o.injective.eq_iff, Nat.cast_lt, Fin.lt_def]

lemma companionBy_congr {B : Mat n} {ρ ρ' : Fin n → ℤ}
    (h : ∀ v w, ρ v < ρ w ↔ ρ' v < ρ' w) : FPST.companionBy B ρ = FPST.companionBy B ρ' := by
  ext v w; simp only [FPST.companionBy, h]

lemma intCongr_mutation {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : IsLinProperAt B o k) :
    IntCongr (companionAt B o) (companionAt (mutate k B) (moveLast o k)) := by
  have hρ : Function.Injective (fun v => (opos o v : ℤ)) := fun v w h =>
    opos_injective o (by exact_mod_cast (show (opos o v : ℤ) = opos o w from h))
  have hkF : FPST.IsProperAt B (fun v => (opos o v : ℤ)) k :=
    ⟨fun i hi => show (opos o i : ℤ) < opos o k by exact_mod_cast hk.1 i hi,
      fun j hj => show (opos o k : ℤ) < opos o j by exact_mod_cast hk.2 j hj⟩
  have hF := FPST.proper_companion_congr hB hρ hkF
  have hcmp : ∀ v w, FPST.moveLast (fun v => (opos o v : ℤ)) k v <
      FPST.moveLast (fun v => (opos o v : ℤ)) k w ↔
      (opos (moveLast o k) v : ℤ) < opos (moveLast o k) w := by
    intro v w
    by_cases hv : v = k <;> by_cases hw : w = k
    · subst hv; subst hw; simp
    · subst hv
      have h1 := FPST.moveLast_lt (fun v => (opos o v : ℤ)) hw
      have h2 := moveLast_lt_k o hw
      constructor <;> intro h <;> exfalso
      · linarith
      · exact absurd h (by exact_mod_cast not_lt.2 h2.le)
    · subst hw
      have h1 := FPST.moveLast_lt (fun v => (opos o v : ℤ)) hv
      have h2 := moveLast_lt_k o hv
      exact ⟨fun _ => by exact_mod_cast h2, fun _ => h1⟩
    · rw [FPST.moveLast_of_ne _ hv, FPST.moveLast_of_ne _ hw]
      simp only [Nat.cast_lt]
      exact (moveLast_lt_iff_of_ne o hv hw).symm
  rw [companionBy_congr hcmp] at hF
  have hFF : Tang.Fmat k B * Tang.Fmat k B = 1 := Tang.Fmat_mul_self k B
  have e1 : FPST.companionBy B (fun v => (opos o v : ℤ)) =
      (companionAt B o).submatrix o.symm o.symm := by
    rw [companionAt_eq_submatrix]; ext a b; simp
  have h1 : IntCongr (companionAt B o) (FPST.companionBy B fun v => (opos o v : ℤ)) := by
    rw [e1]; exact intCongr_submatrix _ _
  have h2 : IntCongr (FPST.companionBy B fun v => (opos o v : ℤ))
      (FPST.companionBy (mutate k B) fun v => (opos (moveLast o k) v : ℤ)) :=
    intCongr_of_mul hFF hF
  have h3 := intCongr_submatrix
    (FPST.companionBy (mutate k B) fun v => (opos (moveLast o k) v : ℤ)) (moveLast o k)
  rw [← companionAt_eq_submatrix] at h3
  exact (h1.trans h2).trans h3

/-- **[FN, Thm 7.1]** Proper mutations and wiggles preserve the integral congruence class of a
unipotent companion of a cyclically ordered quiver: the class is constant on the proper mutation
class. -/
theorem fn_thm_7_1 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {q : Mat n × Equiv.Perm (Fin n)} (h : PMClass (B, o) q) :
    IntCongr (companionAt B o) (companionAt q.1 q.2) := by
  induction h with
  | refl => exact IntCongr.refl _
  | tail hpq hs ih =>
    have hsk := PMClass.isSkew (p := (B, o)) hB hpq
    refine ih.trans ?_
    cases hs with
    | mutation B' o' k hk => exact intCongr_mutation hsk hk
    | wig B' o1 o2 hm => exact intCongr_of_wMove hsk hm

/-! ### Cosquares -/

/-- The cosquare `M^{-T} M` [FN, Def 4.7]. -/
noncomputable def cosquare (M : Mat n) : Mat n := (M⁻¹)ᵀ * M

/-- `GL_n(ℤ)`-conjugacy. -/
def IntConj (X Y : Mat n) : Prop := ∃ H : (Mat n)ˣ, Y = (H : Mat n) * X * (↑H⁻¹ : Mat n)

/-- **[FN, Lemma 4.8]** Congruent matrices in `GL_n(ℤ)` have `GL_n(ℤ)`-conjugate cosquares. -/
theorem fn_lemma_4_8 {U U' : Mat n} (h : IntCongr U U') : IntConj (cosquare U) (cosquare U') := by
  obtain ⟨G, rfl⟩ := h
  set g : Mat n := (G : Mat n) with hg
  set gi : Mat n := ((G⁻¹ : (Mat n)ˣ) : Mat n) with hgi
  have hgig : gi * g = 1 := Units.inv_mul G
  have hggi : g * gi = 1 := Units.mul_inv G
  have h1 : giᵀ * gᵀ = 1 := by rw [← Matrix.transpose_mul, hggi, Matrix.transpose_one]
  have h2 : gᵀ * giᵀ = 1 := by rw [← Matrix.transpose_mul, hgig, Matrix.transpose_one]
  refine ⟨⟨giᵀ, gᵀ, h1, h2⟩, ?_⟩
  have e2 : (gᵀ)⁻¹ = giᵀ := by
    rw [← Matrix.transpose_nonsing_inv, hgi, Matrix.coe_units_inv]
  have e3 : g⁻¹ = gi := by rw [hgi, Matrix.coe_units_inv]
  show ((g * U * gᵀ)⁻¹)ᵀ * (g * U * gᵀ) = giᵀ * ((U⁻¹)ᵀ * U) * gᵀ
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, e2, e3]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc gi g, hgig, Matrix.one_mul]

/-- **[FN, Cor 7.5]** Proper mutations and wiggles preserve the `GL_n(ℤ)` conjugacy class of the
cosquare of the unipotent companion. -/
theorem fn_cor_7_5 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {q : Mat n × Equiv.Perm (Fin n)} (h : PMClass (B, o) q) :
    IntConj (cosquare (companionAt B o)) (cosquare (companionAt q.1 q.2)) :=
  fn_lemma_4_8 (fn_thm_7_1 hB h)

/-! ### Alexander polynomials -/

open Polynomial in
/-- **[FN, Def 8.1]** The Alexander polynomial `Δ(t) = det(t U - Uᵀ)` of a unipotent companion. -/
noncomputable def alexPoly (U : Mat n) : Polynomial ℤ :=
  ((X : ℤ[X]) • U.map (C : ℤ →+* ℤ[X]) - Uᵀ.map (C : ℤ →+* ℤ[X])).det

open Polynomial in
lemma alexPoly_congr {U U' : Mat n} (h : IntCongr U U') : alexPoly U' = alexPoly U := by
  obtain ⟨G, rfl⟩ := h
  set G' : Matrix (Fin n) (Fin n) ℤ[X] := (G : Mat n).map C
  have hmap : ((G : Mat n) * U * (G : Mat n)ᵀ).map C = G' * U.map C * G'ᵀ := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have hmapT : (((G : Mat n) * U * (G : Mat n)ᵀ)ᵀ).map C = G' * (Uᵀ).map C * G'ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.map_mul, Matrix.map_mul]
    simp only [G', Matrix.transpose_map]
  have hdet : G'.det * G'ᵀ.det = 1 := by
    rw [Matrix.det_transpose]
    have hu : IsUnit (G : Mat n).det := (Matrix.isUnit_iff_isUnit_det _).1 G.isUnit
    have : (G : Mat n).det * (G : Mat n).det = 1 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> norm_num
    have e : G'.det = C (G : Mat n).det := by
      rw [RingHom.map_det]; rfl
    rw [e, ← C_mul, this, C_1]
  unfold alexPoly
  rw [hmap, hmapT]
  have : (X : ℤ[X]) • (G' * U.map C * G'ᵀ) - G' * (Uᵀ).map C * G'ᵀ =
      G' * ((X : ℤ[X]) • U.map C - (Uᵀ).map C) * G'ᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [this, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, mul_comm G'ᵀ.det, hdet, one_mul]

/-- **[FN, Cor 8.5]** The Alexander polynomial is invariant under cyclic shifts, wiggles and proper
mutations: it is constant on the proper mutation class. -/
theorem fn_cor_8_5 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {q : Mat n × Equiv.Perm (Fin n)} (h : PMClass (B, o) q) :
    alexPoly (companionAt q.1 q.2) = alexPoly (companionAt B o) :=
  alexPoly_congr (fn_thm_7_1 hB h)

@[deprecated fn_cor_8_5 (since := "2026-12-08")] alias fn_cor_8_6 := fn_cor_8_5

open Polynomial in
/-- **[FN, (8.1)]** For a unipotent upper-triangular `U`, `det(t U - Uᵀ) = det(t I - U^{-T} U)`: the
Alexander polynomial is the characteristic polynomial of the cosquare. -/
theorem alexPoly_eq_charpoly {U : Mat n} (hU : IsUnitri U) : (cosquare U).charpoly = alexPoly U := by
  have hdet : U.det = 1 := ST.det_of_isUnitri hU
  have hu : IsUnit U.det := by rw [hdet]; exact isUnit_one
  set V := (U⁻¹)ᵀ
  have hVU : V * Uᵀ = 1 := by
    simp only [V]; rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
  have hVdet : V.det = 1 := by
    simp only [V]; rw [Matrix.det_transpose, Matrix.det_nonsing_inv, hdet]; simp
  have hchar : Matrix.charmatrix (cosquare U) = V.map C * ((X : ℤ[X]) • (Uᵀ).map C - U.map C) := by
    have e0 : Matrix.charmatrix (cosquare U) = (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X]) -
        (V * U).map C := by
      unfold Matrix.charmatrix cosquare
      rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]; rfl
    rw [e0, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.map_mul, hVU,
      Matrix.map_one _ (map_zero C) (map_one C), ← Matrix.map_mul]
  unfold Matrix.charpoly alexPoly
  rw [hchar, Matrix.det_mul, ← Matrix.det_transpose ((X : ℤ[X]) • (Uᵀ).map C - U.map C)]
  have e : V.map C = (C : ℤ →+* ℤ[X]).mapMatrix V := rfl
  rw [e, ← RingHom.map_det, hVdet, C_1, one_mul]
  congr 1

open Polynomial in
/-- **[FN, Prop 8.10]** The Alexander polynomial is palindromic up to sign:
`Δ(t) = (-t)ⁿ Δ(t⁻¹)` (as rational functions; stated at every nonzero rational `t`). -/
theorem fn_prop_8_10 (U : Mat n) (t : ℚ) (ht : t ≠ 0) :
    ((alexPoly U).map (Int.castRingHom ℚ)).eval t =
      (-t) ^ n * ((alexPoly U).map (Int.castRingHom ℚ)).eval t⁻¹ := by
  have hev : ∀ s : ℚ, ((alexPoly U).map (Int.castRingHom ℚ)).eval s =
      (s • U.map (Int.castRingHom ℚ) - (U.map (Int.castRingHom ℚ))ᵀ).det := by
    intro s
    unfold alexPoly
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom, ← RingHom.comp_apply,
      RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]
  rw [hev, hev]
  set W := U.map (Int.castRingHom ℚ)
  rw [← Matrix.det_transpose (t • W - Wᵀ)]
  have : (-t) ^ n * (t⁻¹ • W - Wᵀ).det = ((-t) • (t⁻¹ • W - Wᵀ)).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [this]
  congr 1
  rw [smul_sub, smul_smul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [show -t * t⁻¹ = -1 by field_simp]
  ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring

lemma companion_sub_transpose {C : Mat n} (hC : IsSkew C) :
    companion C - (companion C)ᵀ = -C := by
  ext i j
  simp only [companion, Matrix.sub_apply, Matrix.transpose_apply, Matrix.neg_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.2 h.le)]; ring
  · simp; have := hC i i; omega
  · rw [if_neg h.ne', if_neg (not_lt.2 h.le), if_neg h.ne, if_pos h, hC]; ring

open Polynomial in
/-- **[FN, Prop 8.11]** `det(B_Q) = (-1)ⁿ Δ_Q(1)`. -/
theorem fn_prop_8_11 {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    B.det = (-1) ^ n * (alexPoly (companionAt B o)).eval 1 := by
  have hev : (alexPoly (companionAt B o)).eval 1 =
      (companionAt B o - (companionAt B o)ᵀ).det := by
    unfold alexPoly
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]
  rw [hev, companionAt, companion_sub_transpose (C := relabel o B) (fun i j => hB (o i) (o j)),
    Matrix.det_neg, Fintype.card_fin]
  have : (relabel o B).det = B.det := Matrix.det_submatrix_equiv_self o B
  rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-! The old name `fn_prop_8_11` (formerly [FN, Prop 8.10], numbers counted with hidden environments
of the source) now denotes [FN, Prop 8.11]; use `fn_prop_8_10` for Prop 8.10. -/

@[deprecated fn_prop_8_11 (since := "2026-12-08")] alias fn_prop_8_12 := fn_prop_8_11

/-! ### Totally proper COQs -/

/-- **[FN, Cor 14.2]** If `(B, o)` is totally proper and `(μ_{ks} B, o')` is totally proper (the
mutated quiver with its totally proper ordering, unique up to wiggles), the unipotent companions are
integrally congruent; hence the cosquares are `GL_n(ℤ)`-conjugate and the Alexander polynomials
agree. -/
theorem fn_cor_14_2 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : TotallyProper B o)
    (ks : List (Fin n)) {o' : Equiv.Perm (Fin n)} (h' : TotallyProper (mutateSeq ks B) o') :
    IntCongr (companionAt B o) (companionAt (mutateSeq ks B) o') ∧
      IntConj (cosquare (companionAt B o)) (cosquare (companionAt (mutateSeq ks B) o')) ∧
      alexPoly (companionAt (mutateSeq ks B) o') = alexPoly (companionAt B o) := by
  obtain ⟨o1, h1, h1tp⟩ := h.exists_mutateSeq hB ks
  have hsk : IsSkew (mutateSeq ks B) := mutateSeq_isSkew ks hB
  have hw := fn_thm_14_3 hsk h1tp h'
  have hc : IntCongr (companionAt B o) (companionAt (mutateSeq ks B) o') :=
    (fn_thm_7_1 hB h1).trans (intCongr_of_wEquiv hsk hw)
  exact ⟨hc, fn_lemma_4_8 hc, alexPoly_congr hc⟩

end QuiverMutation.COQ
