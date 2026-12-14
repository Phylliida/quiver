import QuiverMutation.DyadicDescent.TwoSweep
import QuiverMutation.Comb.DualSign
import QuiverMutation.ConnMut

/-!
# Completeness of the dyadic descent (`DESCENT-PROOF.md` Theorems 5.7, 5.8)

* `reduceLoop_valid`: on a valid state with the two-sweep invariant, the loop of `reduce()` never raises
  `Obstruction`, never raises `MorePrecision` when all errors are `0`, and ends in a valid state with
  `next_pair() = None`;
* `endpoint_perm`: a valid terminal state is the simple system of `Q0` up to a permutation: `outV = relabel σ
  (companion Q0)` (page 3 of the note: `A⁻¹ = R V⁻¹ Rᵀ` with `R ≥ 0` and unit diagonals);
* **`reduceD_complete : CompleteStmt`**.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ} {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}

/-- The radical hypothesis. -/
def RadHyp (U : Mat n) (φ : Fin n → ℝ) : Prop := ∀ v : Vec n, (U + Uᵀ) *ᵥ v = 0 → ev φ v = 0

theorem reduceLoop_valid (hU : IsUnitri U) :
    ∀ (fuel : ℕ) (st : FState n) (T : Fin n → Vec n) (comp : List (Fin n × Fin n)), VInv w C st T →
      TwoInv st comp → ((∀ l, st.e l = 0) ∨ RadHyp U φ) →
      reduceLoop fuel st comp ≠ some (.error .obstruct) ∧
      ((∀ l, st.e l = 0) → reduceLoop fuel st comp ≠ some (.error .more)) ∧
      ∀ st', reduceLoop fuel st comp = some (.ok st') → ∃ T', VInv w C st' T' ∧ nextPairD st' = none := by
  intro fuel
  induction fuel with
  | zero => intro st T comp _ _ _; simp [reduceLoop]
  | succ f ih =>
    intro st T comp hV hTI hor
    have hrad0 : (∃ l, st.e l ≠ 0) → RadHyp U φ := by
      rintro ⟨l, hl⟩
      rcases hor with h | h
      · exact absurd (h l) hl
      · exact h
    simp only [reduceLoop]
    cases hp : nextPairD st with
    | none =>
      refine ⟨by simp, fun _ => by simp, fun st' h => ?_⟩
      simp only [Option.some.injEq, Except.ok.injEq] at h
      subst h; exact ⟨T, hV, hp⟩
    | some xy =>
      obtain ⟨x, y⟩ := xy
      simp only
      obtain ⟨s1, s2, s3⟩ := sweepD_valid hU hV hrad0 hp
      cases hs : sweepD st x y with
      | error ex =>
        refine ⟨fun h => ?_, fun h0 h => ?_, fun st' h => by cases h⟩
        · simp only [Option.some.injEq, Except.error.injEq] at h; subst h; exact s1 hs
        · simp only [Option.some.injEq, Except.error.injEq] at h; subst h; exact s2 h0 hs
      | ok res =>
        obtain ⟨b, st2⟩ := res
        obtain ⟨T2, hV2, hez2, hcomp⟩ := s3 b st2 hs
        have hor2 : (∀ l, st2.e l = 0) ∨ RadHyp U φ := by
          rcases hor with h | h
          · exact Or.inl (hez2 h)
          · exact Or.inr h
        cases b with
        | true =>
          simp only
          obtain ⟨i1, i2, i3⟩ := ih st2 T2 [] hV2 (Or.inl rfl) hor2
          exact ⟨i1, fun h0 => i2 (hez2 h0), i3⟩
        | false =>
          simp only
          have hC := hcomp rfl
          have hnm := guard_valid hU hV hp hV2 hC hTI
          rw [if_neg hnm]
          obtain ⟨i1, i2, i3⟩ := ih st2 T2 _ hV2 (twoinv_step hU hV hp hV2 hC hTI hnm) hor2
          exact ⟨i1, fun h0 => i2 (hez2 h0), i3⟩

/-! ### The endpoint -/

lemma companion_transpose_sub {Q : Mat n} (hskew : IsSkew Q) : (companion Q)ᵀ - companion Q = Q := by
  ext a b
  simp only [Matrix.sub_apply, transpose_apply, companion]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_lt h), if_pos h]; ring
  · simp only [if_true, sub_self]; have := hskew a a; omega
  · rw [if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), hskew]; ring

/-- **The endpoint is a permutation of the simple system** (page 3 of the note). -/
theorem endpoint_perm (hU : IsUnitri U) {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T)
    (hnone : nextPairD st = none) : ∃ σ : Equiv.Perm (Fin n), outV st = relabel σ (companion C.Q0) := by
  set P := ST.colMat (slotF st T)
  set R := C.L0 * P
  set A := companion C.Q0
  set V := outV st
  have hVeq : V = Pᵀ * U * P := by show outV st = _; rw [outV_eq hV.g, gramM_eq]
  have hVR : V = Rᵀ * A * R := by
    rw [hVeq, ← C.gram]; simp only [R, A, transpose_mul, Matrix.mul_assoc]
  have hVu : IsUnitri V := by show IsUnitri (outV st); rw [outV_eq hV.g]; exact hV.g.tri
  have hVob : ∀ a b, a < b → V a b ≤ 0 := by
    intro a b hab
    have hne : st.order a ≠ st.order b := fun h => (ne_of_lt hab) (st.order.injective h)
    have hle : st.G (st.order a) (st.order b) ≤ 0 := by
      rcases lt_or_gt_of_ne (fun h => hne (prio_injective st h)) with h1 | h1
      · exact nextPairD_none hnone _ _ h1
      · rw [hV.g.G_symm]; exact nextPairD_none hnone _ _ h1
    simp only [V, outV, if_pos hab]; exact hle
  have hAu : IsUnitri A := companion_isUnitri _
  -- inverses
  have hdV : IsUnit V.det := by rw [det_of_isUnitri hVu]; exact isUnit_one
  have hdA : IsUnit A.det := by rw [det_of_isUnitri hAu]; exact isUnit_one
  set X := V⁻¹
  have hVX : V * X = 1 := mul_nonsing_inv V hdV
  have hX0 : ∀ a b, 0 ≤ X a b := fun a b => unitri_block_inv_nonneg hVu hVX a b
    (fun c d _ hcd _ => hVob c d hcd)
  have hXd : ∀ a, X a a = 1 := unitri_inv_diag hVu hVX
  have hdP : IsUnit P.det := by
    obtain ⟨Lm, hLm, -⟩ := hV.g.frame
    exact isUnit_of_mul_eq_one _ (by rw [← det_mul, hLm, det_one])
  have hdR : IsUnit R.det := by rw [det_mul]; exact (C.det_unit hU).mul hdP
  have hRXR : A * (R * X * Rᵀ) = 1 := by
    have h1 : Rᵀ * (A * (R * X * Rᵀ)) = Rᵀ := by
      calc Rᵀ * (A * (R * X * Rᵀ)) = (Rᵀ * A * R) * X * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = Rᵀ := by rw [← hVR, hVX, Matrix.one_mul]
    have hdRt : IsUnit Rᵀ.det := by rw [det_transpose]; exact hdR
    calc A * (R * X * Rᵀ) = (Rᵀ)⁻¹ * (Rᵀ * (A * (R * X * Rᵀ))) := by
          rw [← Matrix.mul_assoc (Rᵀ)⁻¹ Rᵀ, nonsing_inv_mul _ hdRt, Matrix.one_mul]
      _ = 1 := by rw [h1, nonsing_inv_mul _ hdRt]
  have hYd : ∀ i, (R * X * Rᵀ) i i = 1 := fun i => unitri_inv_diag hAu hRXR i
  -- `R ≥ 0`
  have hR0 : ∀ i a, 0 ≤ R i a := by
    intro i a
    have h := hV.pos (st.order a) i
    have e : (R *ᵥ simple a) i = R i a := by simp [mulVec, dotProduct, simple, Pi.single_apply]
    rw [← e, show R *ᵥ simple a = C.L0 *ᵥ T (st.order a) by
      rw [← mulVec_mulVec, ST.colMat_mulVec_simple]; rfl]
    exact h
  -- each row has squared norm `≤ 1`
  have hrow : ∀ i, ∑ k, R i k * R i k ≤ 1 := by
    intro i
    have := hYd i
    rw [mul_apply] at this
    simp only [mul_apply, transpose_apply] at this
    rw [← this]
    calc ∑ k, R i k * R i k = ∑ k, R i k * X k k * R i k := by
          refine Finset.sum_congr rfl fun k _ => ?_; rw [hXd]; ring
      _ ≤ ∑ l, (∑ k, R i k * X k l) * R i l := by
          apply Finset.sum_le_sum
          intro l _
          rw [Finset.sum_mul]
          have : R i l * X l l * R i l = (fun k => R i k * X k l * R i l) l := rfl
          rw [this]
          exact Finset.single_le_sum (f := fun k => R i k * X k l * R i l)
            (fun k _ => mul_nonneg (mul_nonneg (hR0 i k) (hX0 k l)) (hR0 i l)) (Finset.mem_univ l)
  -- each row is a unit vector
  have hrow1 : ∀ i, ∃ k, R i k = 1 ∧ ∀ k', k' ≠ k → R i k' = 0 := by
    intro i
    have hnz : ∃ k, R i k ≠ 0 := by
      by_contra h; push Not at h
      exact hdR.ne_zero (det_eq_zero_of_row_eq_zero i h)
    obtain ⟨k, hk⟩ := hnz
    have hsq : ∀ k', R i k' * R i k' ≤ ∑ j, R i j * R i j := fun k' =>
      Finset.single_le_sum (f := fun j => R i j * R i j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ k')
    have hk1 : R i k = 1 := by
      have h1 := hsq k; have h2 := hrow i; have h3 := hR0 i k
      have h4 : 1 ≤ R i k := by omega
      nlinarith
    refine ⟨k, hk1, fun k' hk' => ?_⟩
    by_contra hne
    have h2 : R i k * R i k + R i k' * R i k' ≤ ∑ j, R i j * R i j := by
      rw [← Finset.sum_pair (f := fun j => R i j * R i j) (Ne.symm hk')]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun j _ _ => mul_self_nonneg _)
    have := hrow i
    have h3 : 0 < R i k' * R i k' := mul_self_pos.2 hne
    nlinarith
  choose π hπ1 hπ0 using hrow1
  have hπinj : Function.Injective π := by
    intro i j hij
    by_contra hne
    apply hdR.ne_zero
    apply det_zero_of_row_eq hne
    funext k
    by_cases hk : k = π i
    · rw [hk, hπ1 i, hij, hπ1 j]
    · rw [hπ0 i k hk, hπ0 j k (by rw [← hij]; exact hk)]
  set σ := (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj)).symm
  have hπσ : ∀ a, π (σ a) = a := fun a => (Equiv.ofBijective π _).apply_symm_apply a
  have hσπ : ∀ i, σ (π i) = i := fun i => (Equiv.ofBijective π _).symm_apply_apply i
  have hRσ : ∀ i a, R i a = if i = σ a then 1 else 0 := by
    intro i a
    split_ifs with h
    · rw [h]; have := hπ1 (σ a); rwa [hπσ] at this
    · apply hπ0
      intro ha; apply h; rw [ha, hσπ]
  refine ⟨σ, ?_⟩
  rw [hVR]
  ext a b
  simp only [relabel, Matrix.submatrix_apply, mul_apply, transpose_apply, hRσ]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite]

/-- **Completeness** (`DESCENT-PROOF.md` Theorem 5.7 and 5.8). -/
theorem reduceD_complete : CompleteStmt := by
  intro n U φ w err hU C hw hrad
  -- the initial state
  have hinit : ∀ ex, initD U w err = .error ex → ex = .more := by
    intro ex h; unfold initD at h; split_ifs at h
    all_goals first | (injection h with h'; exact h'.symm) | cases h
  have hinit0 : err = 0 → ∃ st, initD U w err = .ok st := by
    intro h0
    unfold initD
    rw [if_neg]
    · exact ⟨_, rfl⟩
    · by_cases hn : n = 0
      · rw [if_pos hn, h0]; simp
      · rw [if_neg hn]
        push Not
        intro i
        have hwi : (w i : ℝ) = φ i := by
          have := hw i; rw [h0] at this; simp at this; linarith [abs_nonneg ((w i : ℝ) - φ i)]
        have hne : ev φ (simple i) ≠ 0 := by
          apply C.ev_ne_zero hU; exact C.roots i
        rw [ev_simple, ← hwi] at hne
        rw [h0]; simp only [Nat.cast_zero, abs_pos]
        exact_mod_cast hne
  unfold reduceD
  cases hi : initD U w err with
  | error ex =>
    have := hinit ex hi; subst this
    refine ⟨by simp, fun h0 => ?_, fun V h => by cases h⟩
    obtain ⟨st, hst⟩ := hinit0 h0; rw [hst] at hi; cases hi
  | ok st =>
    simp only
    have hV0 := vinv_init (C := C) hU hw hi
    have he0 : ∀ l, st.e l = err := by obtain ⟨-, -, he, -, -⟩ := initD_ok hi; rw [he]; exact fun _ => rfl
    have hor : (∀ l, st.e l = 0) ∨ RadHyp U φ := by
      by_cases h0 : err = 0
      · left; intro l; rw [he0, h0]; rfl
      · right; exact hrad h0
    obtain ⟨r1, r2, r3⟩ := reduceLoop_valid (C := C) hU (fuelD w) st _ [] hV0 (Or.inl rfl) hor
    have hnn := reduceD_terminates U w err st hi
    cases hl : reduceLoop (fuelD w) st [] with
    | none => exact absurd hl hnn
    | some res =>
      cases res with
      | error ex =>
        cases ex
        · refine ⟨by simp, fun h0 => ?_, fun V h => by cases h⟩
          exact absurd hl (r2 (fun l => by rw [he0, h0]; rfl))
        · exact absurd hl r1
      | ok st' =>
        refine ⟨by simp, fun _ => by simp, fun V h => ?_⟩
        simp only [Outcome.ok.injEq] at h
        subst h
        obtain ⟨T', hV', hnone⟩ := r3 st' hl
        obtain ⟨σ, hσ⟩ := endpoint_perm hU hV' hnone
        rw [hσ]
        have e : (relabel σ (companion C.Q0))ᵀ - relabel σ (companion C.Q0) =
            relabel σ ((companion C.Q0)ᵀ - companion C.Q0) := by
          ext a b; simp [relabel]
        rw [e, companion_transpose_sub C.skew]
        exact isConnected_relabel C.conn σ

end QuiverMutation.DyadicDescent
