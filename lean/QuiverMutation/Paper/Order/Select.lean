import QuiverMutation.Paper.Order.SignTest
import QuiverMutation.DyadicDecide.SelectComplete

/-!
# Paper §4.3: Proposition 4.7 (formula (4.3)) and the paragraph after it

For a nonzero `z` with `M(ρ)z = 0` and no zero entry, `J_z = diag(sgn z_i)` and
`U_* = ½(J_z S J_z - B)` (`Ustar`, an integer matrix).

* `prop_4_7`: if a compatible order passes the sign test, then `z` has no zero entries and the
  companion in this order (indexed by labels) is `U_*`. The proof is the paper's: no frame is used.
* `text_4_7`: for `b_ij ≠ 0` exactly one of `(U_*)_ij`, `(U_*)_ji` is nonzero, for `b_ij = 0` both
  vanish; every linear order extending the relation "`i` before `j` when `(U_*)_ij ≠ 0`" makes `U_*`
  the companion of `B`; two such orders have the same orientation on joined pairs and differ by
  exchanges of adjacent unjoined vertices; such reorderings preserve frames, compatibility and the
  sign test.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- Positivity from the sign condition (proof of Proposition 4.7): if `Uᵀz = λ`, `Uz = -ρλ` with
`ρ > 0`, `λ` without zero entries and `StOk U (sgn λ)`, then `z > 0`. -/
lemma pos_of_stOk {U : Mat n} (hU : IsUnitri U) {lam z : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hnz : ∀ i, lam i ≠ 0) (hst : StOk U (fun i => sgnZ (lam i)))
    (h1 : ∀ i, ∑ j, (U j i : ℝ) * z j = lam i) (h2 : ∀ i, ∑ j, (U i j : ℝ) * z j = -(ρ * lam i)) :
    ∀ i, 0 < z i := by
  have sP : ∀ {x : ℝ}, 0 < x → sgnZ x = 1 := fun hx => by simp [sgnZ, hx]
  have sN : ∀ {x : ℝ}, x < 0 → sgnZ x = -1 := fun hx => by simp [sgnZ, not_lt.2 hx.le]
  -- vertices with `λ_i > 0`, by induction upwards
  have hA : ∀ k : ℕ, ∀ i : Fin n, i.val = k → 0 < lam i → 0 < z i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik hpos
      have hterm : ∀ j ∈ Finset.univ.erase i, (U j i : ℝ) * z j ≤ 0 := by
        intro j hj
        have hji := Finset.ne_of_mem_erase hj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rcases lt_or_gt_of_ne (hnz j) with hneg | hpos'
          · rw [(hst j i hlt).2 (sN hneg) (sP hpos)]; simp
          · have hle := (hst j i hlt).1 (by show sgnZ (lam j) = sgnZ (lam i); rw [sP hpos, sP hpos'])
            have hz := ih j.val (by rw [← hik]; exact hlt) j rfl hpos'
            exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) hz.le
        · rw [hU.lower j i hgt]; simp
      have hsum := h1 i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hU.diag] at hsum
      have := Finset.sum_nonpos hterm
      push_cast at hsum
      linarith
  -- vertices with `λ_i < 0`, by induction downwards
  have hB : ∀ k : ℕ, ∀ i : Fin n, n - i.val = k → lam i < 0 → 0 < z i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik hneg
      have hterm : ∀ j ∈ Finset.univ.erase i, (U i j : ℝ) * z j ≤ 0 := by
        intro j hj
        have hji := Finset.ne_of_mem_erase hj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hU.lower i j hlt]; simp
        · rcases lt_or_gt_of_ne (hnz j) with hneg' | hpos'
          · have hle := (hst i j hgt).1 (by show sgnZ (lam i) = sgnZ (lam j); rw [sN hneg, sN hneg'])
            have hz := ih (n - j.val) (by have := j.isLt; have := i.isLt; rw [← hik]; omega) j rfl
              hneg'
            exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) hz.le
          · rw [(hst i j hgt).2 (sN hneg) (sP hpos')]; simp
      have hsum := h2 i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hU.diag] at hsum
      have := Finset.sum_nonpos hterm
      push_cast at hsum
      nlinarith
  intro i
  rcases lt_or_gt_of_ne (hnz i) with h | h
  · exact hB _ i rfl h
  · exact hA _ i rfl h

section Star

variable {m : ℕ}

open Plane.Laurent

/-- `U_* = ½(J_z S J_z - B)` (4.3), with `J_z = diag(sgn z_i)`. -/
noncomputable def Ustar (B : Mat (m + 1)) (z : Fin (m + 1) → ℝ) : Mat (m + 1) :=
  fun i j => (sgnZ (z i) * Smat B i j * sgnZ (z j) - B i j) / 2

lemma ulab_eq_compV (B : Mat n) (o : Equiv.Perm (Fin n)) (i j : Fin n) :
    ulab B o i j = compV B o i j := by
  rw [ulab, submatrix_apply, compV_eq_companionAt]

lemma sgnZ_sq (x : ℝ) : sgnZ x * sgnZ x = 1 := by
  rcases sgnZ_pm x with h | h <;> rw [h] <;> norm_num

lemma sgnZ_of_pos {x : ℝ} (h : 0 < x) : sgnZ x = 1 := by simp [sgnZ, h]

/-- **Proposition 4.7 (prop:select).** If a compatible order passes the sign test, then every nonzero
`z` with `M(ρ)z = 0` has no zero entries, and the companion in this order (as a matrix indexed by
labels) is `U_* = ½(J_z S J_z - B)`. Here `ρ` is the largest real root of `f_U` (= that of `f`,
`text_4_f`). -/
theorem prop_4_7 {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    {o : Equiv.Perm (Fin (m + 1))} (ho : Compatible B o) (hpass : PassesSignTest (companionAt B o))
    {ρ : ℝ} (hρ : PerronRoot (companionAt B o) ρ) {z : Fin (m + 1) → ℝ} (hz0 : z ≠ 0)
    (hz : pencilM B (coeff B) ρ *ᵥ z = 0) :
    (∀ i, z i ≠ 0) ∧ ulab B o = Ustar B z := by
  set U := companionAt B o
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hΛ := (def_4_1 hB o).1 ho
  obtain ⟨ρ', hρ', lam, hlam0, hlamE, hnz, η, hη, hst⟩ := hpass
  obtain rfl := hρ'.unique hρ
  have hρ0 : 0 < ρ' := by linarith [hρ.2.1]
  -- normalise the sign of `λ`
  have hηsq : (η : ℝ) * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hη0 : (η : ℝ) ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  set lam1 : Fin (m + 1) → ℝ := (η : ℝ) • lam
  have hnz1 : ∀ i, lam1 i ≠ 0 := fun i => by
    simp only [lam1, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hη0 (hnz i)
  have hsgnη : sgnZ (η : ℝ) = η := by rcases hη with rfl | rfl <;> simp [sgnZ]
  have hst1 : StOk U (fun i => sgnZ (lam1 i)) := by
    convert hst using 2 with i
    simp only [lam1, Pi.smul_apply, smul_eq_mul]
    rw [sgnZ_mul hη0 (hnz i), hsgnη]
  have hE1 : lam1 ᵥ* toReal (cU U) = ρ' • lam1 := by
    simp only [lam1, smul_vecMul, hlamE, smul_comm (η : ℝ) ρ']
  -- `z₀ = U⁻ᵀλ`
  set z0 : Fin (m + 1) → ℝ := lam1 ᵥ* toReal U⁻¹
  have hVU : toReal U⁻¹ * toReal U = 1 := by rw [← toReal_mul, inv_mul_unitri hU, toReal_one]
  have hz0a : z0 ᵥ* toReal U = lam1 := by
    simp only [z0, vecMul_vecMul, hVU, vecMul_one]
  have hz0b : z0 ᵥ* (toReal U)ᵀ = -(ρ' • lam1) := by
    have : toReal U⁻¹ * (toReal U)ᵀ = -toReal (cU U) := by
      rw [cU, toReal_neg, neg_neg, toReal_mul, toReal_transpose]
    simp only [z0, vecMul_vecMul, this, vecMul_neg, hE1]
  have h1 : ∀ i, ∑ j, (U j i : ℝ) * z0 j = lam1 i := fun i => by
    rw [← hz0a]; simp [vecMul, dotProduct, toReal, mul_comm]
  have h2 : ∀ i, ∑ j, (U i j : ℝ) * z0 j = -(ρ' * lam1 i) := fun i => by
    have := congrFun hz0b i
    simp only [vecMul, dotProduct, transpose_apply, toReal, map_apply, Int.coe_castRingHom,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hpos : ∀ i, 0 < z0 i := pos_of_stOk hU hρ0 hnz1 hst1 h1 h2
  have hpen0 : pen U ρ' *ᵥ z0 = 0 := by
    rw [pen, add_mulVec, smul_mulVec, ← vecMul_transpose, ← vecMul_transpose, transpose_transpose,
      hz0a, hz0b]
    simp
  have hz0ne : z0 ≠ 0 := fun h => by have := hpos 0; rw [h] at this; simp at this
  -- the gauge
  have hg := gauge_eq hB hconn hΛ (t := ρ') hρ0.ne'
  rw [pencilM_coeff hB, hg] at hz
  set dd := Plane.Laurent.d B o ρ'
  have hdd : ∀ i, dd i ≠ 0 := fun i => dn hρ0.ne' i
  set y : Fin (m + 1) → ℝ := fun a => (dd (o a))⁻¹ * z (o a)
  have hy : pen U ρ' *ᵥ y = 0 := by
    have hdz : (diagonal fun i => (dd i)⁻¹) *ᵥ z = fun i => (dd i)⁻¹ * z i := by
      funext i; exact mulVec_diagonal _ _ _
    have e2 : (tri U ρ').submatrix o.symm o.symm *ᵥ (fun i => (dd i)⁻¹ * z i) = 0 := by
      funext i
      have := congrFun hz i
      rw [← mulVec_mulVec, ← mulVec_mulVec, hdz, mulVec_diagonal] at this
      exact (mul_eq_zero.1 this).resolve_left (hdd i)
    rw [submatrix_mulVec_equiv] at e2
    funext a
    have := congrFun e2 (o a)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply,
      Equiv.symm_symm] at this
    exact this
  obtain ⟨c, hc⟩ := pen_ker_line hU hρ0.ne' hρ.2.2 hpen0 hz0ne hy
  have hzi : ∀ i, z i = dd i * (c * z0 (o.symm i)) := by
    intro i
    have := congrFun hc (o.symm i)
    simp only [y, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, mul_inv_cancel_left₀ (hdd i)]
  have hc0 : c ≠ 0 := by
    rintro rfl; apply hz0; funext i; rw [hzi]; simp
  have hzne : ∀ i, z i ≠ 0 := fun i => by
    rw [hzi]; exact mul_ne_zero (hdd i) (mul_ne_zero hc0 (hpos _).ne')
  have hsg : ∀ i, sgnZ (z i) = phase B o i * sgnZ c := by
    intro i
    rw [hzi, sgnZ_mul (hdd i) (mul_ne_zero hc0 (hpos _).ne'), sgnZ_mul hc0 (hpos _).ne',
      sgnZ_of_pos (hpos _), d_sign hρ0, mul_one]
  refine ⟨hzne, ?_⟩
  ext i j
  rw [ulab_eq_compV, Ustar, hsg, hsg, Smat, sym_gauge hB hconn hΛ i j]
  have hBij : B i j = compV B o j i - compV B o i j := by
    rw [compV_eq_companionAt, compV_eq_companionAt]; exact label_skew hB o i j
  have hpi := phase_sq B o i
  have hpj := phase_sq B o j
  have hcc := sgnZ_sq c
  have key : phase B o i * sgnZ c * (phase B o i * (compV B o i j + compV B o j i) * phase B o j) *
      (phase B o j * sgnZ c) - B i j = 2 * compV B o i j := by
    rw [hBij]
    calc phase B o i * sgnZ c * (phase B o i * (compV B o i j + compV B o j i) * phase B o j) *
          (phase B o j * sgnZ c) - (compV B o j i - compV B o i j)
        = (phase B o i * phase B o i) * (phase B o j * phase B o j) * (sgnZ c * sgnZ c) *
            (compV B o i j + compV B o j i) - (compV B o j i - compV B o i j) := by ring
      _ = 2 * compV B o i j := by rw [hpi, hpj, hcc]; ring
  rw [key]; omega

/-! ### The paragraph after Proposition 4.7 -/

/-- The relation of `U_*`: `i` before `j` whenever `i ≠ j` and `(U_*)_ij ≠ 0`. -/
def UstarRel (B : Mat (m + 1)) (z : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) : Prop :=
  i ≠ j ∧ Ustar B z i j ≠ 0

/-- `ε_i ε_j S_ij = ±b_ij`, hence `(U_*)_ij ∈ {0, -b_ij}` and `(U_*)_ij + (U_*)_ji = 0`-pattern. -/
lemma Ustar_cases {B : Mat (m + 1)} (hB : IsSkew B) (z : Fin (m + 1) → ℝ) {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    (Ustar B z i j = 0 ∧ Ustar B z j i = B i j) ∨ (Ustar B z i j = -B i j ∧ Ustar B z j i = 0) := by
  obtain ⟨-, hsym, -, habs⟩ := text_4_S hB
  have hS : Smat B j i = Smat B i j := by
    have := congrFun (congrFun hsym i) j; simpa using this
  have hBji : B j i = -B i j := hB i j
  have ha := habs i j hij
  set s := sgnZ (z i) * Smat B i j * sgnZ (z j) with hs
  have hss : s = B i j ∨ s = -B i j := by
    have h1 : |s| = |B i j| := by
      rw [hs, abs_mul, abs_mul, ha]
      rcases sgnZ_pm (z i) with h | h <;> rcases sgnZ_pm (z j) with h' | h' <;> rw [h, h'] <;> simp
    rcases abs_eq_abs.1 h1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hji : sgnZ (z j) * Smat B j i * sgnZ (z i) = s := by rw [hS, hs]; ring
  simp only [Ustar, hji, hBji, ← hs]
  rcases hss with h | h <;> rw [h]
  · left; constructor <;> omega
  · right; constructor <;> omega

/-- **Paper §4.3, after Proposition 4.7.** Let `z` have no zero entries.
1. For each pair `i ≠ j` with `b_ij ≠ 0` exactly one of `(U_*)_ij`, `(U_*)_ji` is nonzero; for
   `b_ij = 0` both vanish.
2. Every linear order extending the relation of `U_*` makes `U_*` the companion of `B` in that order
   (as a matrix indexed by labels).
3. Two such orders induce the same orientation on joined pairs, and are related by exchanges of
   adjacent vertices not joined by an arrow.
4. Such reorderings preserve frames (the columns are permuted), compatibility, and the sign test. -/
theorem text_4_7 {B : Mat (m + 1)} (hB : IsSkew B) {z : Fin (m + 1) → ℝ} :
    (∀ i j, i ≠ j → B i j ≠ 0 → (Ustar B z i j ≠ 0 ↔ Ustar B z j i = 0)) ∧
    (∀ i j, i ≠ j → B i j = 0 → Ustar B z i j = 0 ∧ Ustar B z j i = 0) ∧
    (∀ o : Equiv.Perm (Fin (m + 1)), (∀ i j, UstarRel B z i j → opos o i < opos o j) →
      ulab B o = Ustar B z) ∧
    (∀ o o' : Equiv.Perm (Fin (m + 1)), (∀ i j, UstarRel B z i j → opos o i < opos o j) →
      (∀ i j, UstarRel B z i j → opos o' i < opos o' j) →
      SameOr B o o' ∧ Relation.ReflTransGen (SwapStep B) o o') ∧
    (∀ o σ : Equiv.Perm (Fin (m + 1)), SameOr B o σ →
      (∀ Q L : Mat (m + 1), Frames.IsFrame (companionAt B o) Q L →
        Frames.IsFrame (companionAt B σ) Q (L * permP o σ)) ∧
      (Compatible B o ↔ Compatible B σ) ∧
      (PassesSignTest (companionAt B o) ↔ PassesSignTest (companionAt B σ))) := by
  have hone : ∀ i j, i ≠ j → B i j ≠ 0 → (Ustar B z i j ≠ 0 ↔ Ustar B z j i = 0) := by
    intro i j hij h0
    rcases Ustar_cases hB z hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp [h0]
    · rw [h1, h2]; simp [h0]
  have hzero : ∀ i j, i ≠ j → B i j = 0 → Ustar B z i j = 0 ∧ Ustar B z j i = 0 := by
    intro i j hij h0
    rcases Ustar_cases hB z hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, h0]; simp
    · rw [h1, h2, h0]; simp
  have hdiag : ∀ i, Ustar B z i i = 1 := by
    intro i
    obtain ⟨-, -, hd, -⟩ := text_4_S hB
    have : B i i = 0 := by have := hB i i; omega
    simp only [Ustar, hd, this]
    rcases sgnZ_pm (z i) with h | h <;> rw [h] <;> norm_num
  have hext : ∀ o : Equiv.Perm (Fin (m + 1)), (∀ i j, UstarRel B z i j → opos o i < opos o j) →
      ulab B o = Ustar B z := by
    intro o ho
    ext i j
    rw [ulab_apply]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, hdiag]
    rw [if_neg hij]
    by_cases h0 : B i j = 0
    · rw [(hzero i j hij h0).1]; simp [h0]
    rcases Ustar_cases hB z hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hji : opos o j < opos o i := ho j i ⟨Ne.symm hij, by rw [h2]; exact h0⟩
      rw [if_neg (not_lt_of_gt hji), h1]
    · have hlt : opos o i < opos o j := ho i j ⟨hij, by rw [h1]; exact neg_ne_zero.2 h0⟩
      rw [if_pos hlt, h1]
  have hsame : ∀ o o' : Equiv.Perm (Fin (m + 1)), (∀ i j, UstarRel B z i j → opos o i < opos o j) →
      (∀ i j, UstarRel B z i j → opos o' i < opos o' j) → SameOr B o o' := by
    intro o o' ho ho' v w hvw
    have hne : v ≠ w := ne_of_joined hB hvw
    rcases Ustar_cases hB z hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := ho w v ⟨Ne.symm hne, by rw [h2]; exact hvw⟩
      have b := ho' w v ⟨Ne.symm hne, by rw [h2]; exact hvw⟩
      constructor <;> intro h <;> omega
    · have a := ho v w ⟨hne, by rw [h1]; exact neg_ne_zero.2 hvw⟩
      have b := ho' v w ⟨hne, by rw [h1]; exact neg_ne_zero.2 hvw⟩
      constructor <;> intro _ <;> assumption
  refine ⟨hone, hzero, hext, fun o o' ho ho' => ⟨hsame o o' ho ho',
    swaps_of_sameOr hB (hsame o o' ho ho')⟩, fun o σ h => ⟨fun Q L hL => frame_sameOr h hL, ?_, ?_⟩⟩
  · rw [def_4_1 hB, def_4_1 hB]
    exact ⟨Dyadic.inLambda_sameOr hB h, Dyadic.inLambda_sameOr hB (SameOr.symm' h)⟩
  · exact ⟨passes_sameOr h, passes_sameOr (SameOr.symm' h)⟩

end Star

end QuiverMutation.Paper
