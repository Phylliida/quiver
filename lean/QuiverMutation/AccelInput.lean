import QuiverMutation.AccelTransport
import QuiverMutation.AccelEntry
import QuiverMutation.AccelGood

/-!
# ACCEL-R in the input frame

The computable loop runs in the input frame: the pairing `U + Uᵀ` of the companion and an oracle for `ψ`. Through
the frame change `T` (`AccelTransport.accelC_tr`) it follows the loop in the frame of the acyclic seed, which
`accel_impl_poly` analyses.
* `Oracle.ofSpec`: the exact oracle of a functional (noncomputable). It is used only as the seed-frame image of a
  computable input-frame oracle.
* `frame_of`: the frame change from `Tᵀ C T = U` (`C = companion B`) and `ψ = η · φ ∘ T`.
* `accel_input_run`: the input-frame loop with any budget `≥ c` returns `T⁻¹ Π_φ`, with the polynomial bound on
  `c`. It needs the entry cap in input coordinates.
* `hcap_in`: that entry cap, `(H₀/h)·n!·max(1, H'/h)ⁿ` (`entry_bound_in`, through the input-frame chamber basis
  `T⁻¹ w₀ = ±adj(w₀⁻¹ T)`).
* `accel_input_good` (its `∃ w₀` is unconstrained; see `accel_input_good_at` in `CertStage.lean` for the
  chamber-frame version): at a good value of the axis parameter, the input-frame loop from `normPos ψ e_a` returns
  `T⁻¹ Π_φ` within `n·log₂ B + n·(ubd(n, B) + 1)·(n·log₂ B + 1)` charged steps, for the cap
  `E ≥ B·n!·max(1, B)ⁿ`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

/-- The exact oracle of a functional, at no cost. -/
noncomputable def Oracle.ofSpec (φ : Fin n → ℝ) : Oracle φ where
  lin v := pure (SignType.sign (ev φ v))
  quad x y a b := pure (SignType.sign (ev φ x * ev φ y - 2 * (ev φ a * ev φ b)))
  lin_spec _ := rfl
  quad_spec _ _ _ _ := rfl

/-- **The frame change** from the transport data `Tᵀ C T = U` and `ψ = η · φ ∘ T`. -/
lemma frame_of {B T U : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hgram : Tᵀ * companion B * T = U)
    {φ ψ : Fin n → ℝ} {η : ℝ} (hη : 0 < η) (hψ : ∀ v, ev ψ v = η * ev φ (T *ᵥ v)) :
    FrameChange (cartan B) (U + Uᵀ) T φ ψ η where
  gram := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  pos := hη
  fn := hψ

lemma tr_tr {T Tinv : Mat n} (h : Tinv * T = 1) (Γ : Fin n → Vec n) : tr Tinv (tr T Γ) = Γ := by
  funext i; simp [tr, mulVec_mulVec, h]

/-! ### The entry cap in input coordinates

The input-frame chamber basis is `W = T⁻¹ w₀`. Its inverse `N T` (`N = w₀⁻¹`) has as columns the chamber
coordinates of the real roots `T e_a`, which are at most `|φ(T e_a)|/h`. So `W = ±adj(N T)` has entries
`≤ n!·max(1, H'/h)ⁿ`, and the input coordinates of positive roots of height `≤ H₀` are `≤ (H₀/h)·n!·max(1, H'/h)ⁿ`.
-/

/-- **An integer matrix with an inverse of entries `≤ K`** (`K ≥ 1`) has entries `≤ n!·Kⁿ`. -/
lemma inv_entry_le {N W : Mat n} (hNW : N * W = 1) {K : ℝ} (hK : 1 ≤ K) (hN : ∀ a b, |(N a b : ℝ)| ≤ K)
    (i j : Fin n) : |(W i j : ℝ)| ≤ n.factorial * K ^ n := by
  have hWN : W * N = 1 := mul_eq_one_comm.1 hNW
  have hadj : N.adjugate = N.det • W := by
    have h1 : N * N.adjugate = N.det • (1 : Mat n) := Matrix.mul_adjugate N
    calc N.adjugate = (W * N) * N.adjugate := by rw [hWN, Matrix.one_mul]
      _ = W * (N.det • (1 : Mat n)) := by rw [Matrix.mul_assoc, h1]
      _ = N.det • W := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet : N.det * W.det = 1 := by rw [← Matrix.det_mul, hNW, Matrix.det_one]
  have hdetabs : |N.det| = 1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hdet) with h | h <;> simp [h]
  have hw : (W i j : ℝ) = (N.det : ℝ) * (N.adjugate i j : ℝ) := by
    have : N.det * N.adjugate i j = W i j := by
      rw [hadj, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hdet) with h | h <;> simp [h]
    rw [← this]; push_cast; ring
  rw [hw, abs_mul, show |(N.det : ℝ)| = 1 by exact_mod_cast hdetabs, one_mul]
  set NC : Matrix (Fin n) (Fin n) ℂ := N.map (Int.castRingHom ℂ)
  have hNC : ∀ a b, ‖NC a b‖ ≤ K := fun a b => by
    simp only [NC, Matrix.map_apply, eq_intCast, Complex.norm_intCast]
    exact hN a b
  have hb := norm_adjugate_le hK hNC i j
  have hmap : NC.adjugate i j = ((N.adjugate i j : ℤ) : ℂ) := by
    have := RingHom.map_adjugate (Int.castRingHom ℂ) N
    have h2 := congrFun (congrFun this i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at h2
    rw [← h2]
  rw [hmap, Complex.norm_intCast] at hb
  exact hb

section Caps

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n}
variable (hB : IsSkew B) (hgen : Generic B φ) (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)
include hB hgen hP

/-- The chamber coordinates of a real root `x` are at most `|φ(x)|/h`. -/
lemma coord_root_le {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {N : Mat n}
    (hN : N * w0 = 1) {x : Vec n} (hr : IsRealRoot (cartan B) x) {H' : ℝ} (hx : |ev φ x| ≤ H') (i : Fin n) :
    |((N *ᵥ x) i : ℝ)| ≤ H' / h := by
  have hSc := isCartanLike_cartan hB
  have hne := hgen _ hr
  obtain ⟨v, hv, hNv, hev⟩ : ∃ v : Vec n, (∀ i, 0 ≤ v i) ∧
      (N *ᵥ x = v ∨ N *ᵥ x = -v) ∧ ev φ (w0 *ᵥ v) = |ev φ x| := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmem : -x ∈ PosSys B φ := ⟨hr.neg hSc, by rw [ev_neg]; linarith⟩
      rw [hP] at hmem
      obtain ⟨v, ⟨-, hv⟩, hveq⟩ := hmem
      refine ⟨v, hv, Or.inr ?_, ?_⟩
      · rw [show x = -(w0 *ᵥ v) by rw [← hveq, neg_neg], mulVec_neg, mulVec_mulVec, hN, one_mulVec]
      · rw [← hveq, ev_neg, abs_of_neg hneg]
    · have hmem : x ∈ PosSys B φ := ⟨hr, hpos⟩
      rw [hP] at hmem
      obtain ⟨v, ⟨-, hv⟩, hveq⟩ := hmem
      refine ⟨v, hv, Or.inl ?_, ?_⟩
      · rw [hveq, mulVec_mulVec, hN, one_mulVec]
      · rw [← hveq, abs_of_pos hpos]
  have hvi : (0 : ℝ) ≤ v i := by exact_mod_cast hv i
  have habs : |((N *ᵥ x) i : ℝ)| = v i := by
    rcases hNv with h1 | h1
    · rw [h1, abs_of_nonneg hvi]
    · rw [h1, Pi.neg_apply, Int.cast_neg, abs_neg, abs_of_nonneg hvi]
  rw [habs]
  have := coord_abs_le hh hsimple hv i
  rw [hev] at this
  exact this.trans (div_le_div_of_nonneg_right hx hh.le)

include hw0 in
/-- **The entry cap in input coordinates**: for `T` with real-root columns of heights `|φ(T e_a)| ≤ H'`, every
positive root of height `≤ H₀` has input coordinates `T⁻¹ β` of size `≤ (H₀/h)·n!·max(1, H'/h)ⁿ`. -/
theorem entry_bound_in {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {T Tinv : Mat n}
    (hTinv : Tinv * T = 1) (hroots : ∀ a, IsRealRoot (cartan B) (T *ᵥ simple a)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (T *ᵥ simple a)| ≤ H') {H0 : ℝ} {β : Vec n} (hβ : β ∈ PosSys B φ)
    (hβH : ev φ β ≤ H0) (i : Fin n) :
    |((Tinv *ᵥ β) i : ℝ)| ≤ H0 / h * (n.factorial * (max 1 (H' / h)) ^ n) := by
  obtain ⟨N, -, hNw, -⟩ := hw0.exists_inv (isCartanLike_cartan hB)
  have hTT : T * Tinv = 1 := mul_eq_one_comm.1 hTinv
  have hNW : (N * T) * (Tinv * w0) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, hTT, Matrix.one_mul, hNw]
  have hent : ∀ a b, |((N * T) a b : ℝ)| ≤ max 1 (H' / h) := fun a b => by
    have : (N * T) a b = (N *ᵥ (T *ᵥ simple b)) a := by
      rw [mulVec_mulVec]; simp [mulVec, dotProduct, simple, Pi.single_apply]
    rw [this]
    exact (coord_root_le hB hgen hP hh hsimple hNw (hroots b) (hH' b) a).trans (le_max_right _ _)
  have hW := inv_entry_le hNW (le_max_left _ _) hent
  have hβ' := hβ
  rw [hP] at hβ'
  obtain ⟨v, ⟨-, hv⟩, rfl⟩ := hβ'
  set W := (n.factorial : ℝ) * (max 1 (H' / h)) ^ n
  have hW0 : 0 ≤ W := by positivity
  have hsum := sum_le_of_simple hsimple hv
  have hsum' : ∑ k, (v k : ℝ) ≤ H0 / h := by
    rw [le_div_iff₀ hh]; linarith
  have hexp : ((Tinv *ᵥ (w0 *ᵥ v)) i : ℝ) = ∑ k, ((Tinv * w0) i k : ℝ) * v k := by
    rw [mulVec_mulVec]; simp [mulVec, dotProduct]
  rw [hexp]
  calc |∑ k, ((Tinv * w0) i k : ℝ) * v k| ≤ ∑ k, |((Tinv * w0) i k : ℝ)| * v k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ v k by exact_mod_cast hv k)]
    _ ≤ ∑ k, W * v k := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hW i k) (by exact_mod_cast hv k)
    _ = W * ∑ k, (v k : ℝ) := by rw [Finset.mul_sum]
    _ ≤ W * (H0 / h) := mul_le_mul_of_nonneg_left hsum' hW0
    _ = H0 / h * W := by ring

omit hP in
/-- **The quotients are in range** once all positive roots of height `≤ H₀` have input coordinates `≤ E`. -/
lemma divOK_of_entries_in {Tinv : Mat n} (hinj : ∀ v, Tinv *ᵥ v = 0 → v = 0) {H0 : ℝ} {E : ℕ}
    (hent : ∀ v ∈ PosSys B φ, ev φ v ≤ H0 → ∀ l, |(Tinv *ᵥ v) l| ≤ (E : ℤ)) (Γ : St B φ)
    (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) : DivOK B φ E Γ.1 := by
  intro i j hpp hd
  obtain ⟨hmem, hle, hk0⟩ := euclid_root hB hgen Γ hpp hd
  refine ⟨hk0, ?_⟩
  set k := divK φ (Γ.1 i) (Γ.1 j)
  have hij := hpp.1
  have hne : Tinv *ᵥ (Γ.1 j - Γ.1 i) ≠ 0 := fun h =>
    ne_of_unimod Γ.2.unimod hij (sub_eq_zero.1 (hinj _ h)).symm
  obtain ⟨l, hl⟩ : ∃ l, (Tinv *ᵥ (Γ.1 j - Γ.1 i)) l ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have h1 := hent _ hmem (hle.trans (hH i)) l
  have h2 := hent _ (Γ.2.pos i) (hH i) l
  have hkl : |k * (Tinv *ᵥ (Γ.1 j - Γ.1 i)) l| ≤ 2 * E := by
    have : k * (Tinv *ᵥ (Γ.1 j - Γ.1 i)) l =
        (Tinv *ᵥ Γ.1 i) l - (Tinv *ᵥ (Γ.1 i - k • (Γ.1 j - Γ.1 i))) l := by
      rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    calc |(Tinv *ᵥ Γ.1 i) l - (Tinv *ᵥ (Γ.1 i - k • (Γ.1 j - Γ.1 i))) l|
        ≤ |(Tinv *ᵥ Γ.1 i) l| + |(Tinv *ᵥ (Γ.1 i - k • (Γ.1 j - Γ.1 i))) l| := abs_sub _ _
      _ ≤ E + E := add_le_add h2 h1
      _ = 2 * E := by ring
  have hl1 : 1 ≤ |(Tinv *ᵥ (Γ.1 j - Γ.1 i)) l| := Int.one_le_abs hl
  rw [abs_mul, abs_of_nonneg hk0] at hkl
  nlinarith

include hw0 in
/-- **The caps hold at the good run, in input coordinates**: for `E ≥ (H₀/h)·n!·max(1, H'/h)ⁿ`, every valid
state with heights `≤ H₀` passes the input-frame entry check and has its Euclidean quotients in range (the
hypothesis `hcap` of `accel_input_run`). -/
theorem hcap_in {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {T Tinv : Mat n}
    (hTinv : Tinv * T = 1) (hroots : ∀ a, IsRealRoot (cartan B) (T *ᵥ simple a)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (T *ᵥ simple a)| ≤ H') {H0 : ℝ} (E : ℕ)
    (hE : H0 / h * (n.factorial * (max 1 (H' / h)) ^ n) ≤ E) :
    ∀ Γ : St B φ, (∀ i, ev φ (Γ.1 i) ≤ H0) → capOK E (tr Tinv Γ.1) = true ∧ DivOK B φ E Γ.1 := by
  have hent : ∀ v ∈ PosSys B φ, ev φ v ≤ H0 → ∀ l, |(Tinv *ᵥ v) l| ≤ (E : ℤ) := by
    intro v hv hvH l
    have := (entry_bound_in hB hgen hw0 hP hh hsimple hTinv hroots hH' hv hvH l).trans hE
    exact_mod_cast this
  have hinj : ∀ v, Tinv *ᵥ v = 0 → v = 0 := fun v hv => by
    have hTT : T * Tinv = 1 := mul_eq_one_comm.1 hTinv
    rw [← one_mulVec v, ← hTT, ← mulVec_mulVec, hv, mulVec_zero]
  intro Γ hH
  refine ⟨?_, divOK_of_entries_in hB hgen hinj hent Γ hH⟩
  unfold capOK
  exact decide_eq_true fun i j => hent _ (Γ.2.pos i) (hH i) j

end Caps

section Input

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn)
  {A' T Tinv : Mat n} {ψ : Fin n → ℝ} {η : ℝ} (hF : FrameChange (cartan B) A' T φ ψ η) (hTinv : Tinv * T = 1)
  (O' : Oracle ψ) {affM affM' : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)}
  (haff : ∀ S y Γ P, (affM S y (tr T Γ) P).val = tr T (affM' S y Γ P).val) (E Ub : ℕ)
  (hcap : ∀ Γ : St B φ, (∀ i, ev φ (Γ.1 i) ≤ H0) → capOK E (tr Tinv Γ.1) = true ∧ DivOK B φ E Γ.1)
  (hAff : ∀ (Γ0 : St B φ) (S : Finset (Fin n)) (y : Fin n), y ∉ S →
    (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) → (∀ i, ev φ (Γ0.1 i) ≤ H0) →
    AffSpecH S y Γ0 (ev φ (Γ0.1 y)) (affM S y))
  (hUb : ∀ r < n, ubd r Bn ≤ Ub)

include hB hgen hw0 hP hm hmle hBn hF hTinv haff hcap hAff hUb

/-- **The computable ACCEL-R in the input frame.** Started from input vectors `Γ₀'` whose images `T Γ₀'` form a
valid seed-frame state with heights `≤ H₀`, the input-frame loop with any budget `≥ c` returns vectors `Γ''` with
`T Γ''` the simple system `Π_φ`, where `c ≤ nX + Σ_{r=1}^{n-1} (ubd(r, B) + 1)·(nX + 1)`, `X = log₂(H₀/h_min)`. -/
theorem accel_input_run (Γ0 : St B φ) (hH : ∀ i, ev φ (Γ0.1 i) ≤ H0) (Γ0' : Fin n → Vec n)
    (h0 : tr T Γ0' = Γ0.1) :
    ∃ (Γ'' : Fin n → Vec n) (c : ℕ), (∃ π : Equiv.Perm (Fin n), ∀ i, T *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * L hmin H0 + usum (fun r => ubd r Bn + 1) n * (n * L hmin H0 + 1) ∧
      ∀ budget, c ≤ budget →
        (accelC O' A' affM' (capOK E) E Ub budget Finset.univ Γ0').val.map Subtype.val =
          some (Γ'', budget - c) := by
  obtain ⟨Γ', c, ⟨π, hπ⟩, hc, himpl⟩ := accel_impl_poly hB hgen hw0 hP hm hmle H0 hBn (Oracle.ofSpec φ) affM
    (fun Γ => capOK E (tr Tinv Γ)) E Ub hcap hAff hUb Γ0 hH
  have hcap' : ∀ Γ, (fun Γ => capOK E (tr Tinv Γ)) (tr T Γ) = capOK E Γ := fun Γ => by
    simp only [tr_tr hTinv]
  -- the input-frame run, read off from the seed-frame run
  have hrun : ∀ budget, c ≤ budget → ∃ p : Fin n → Vec n, tr T p = Γ'.1 ∧
      (accelC O' A' affM' (capOK E) E Ub budget Finset.univ Γ0').val.map Subtype.val = some (p, budget - c) := by
    intro budget hb
    have h := himpl budget hb
    unfold accelV at h
    rw [← h0, accelC_tr (Oracle.ofSpec φ) O' hF hcap' haff] at h
    obtain ⟨p, hp, hp'⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hp'
    refine ⟨p.1.1, hp'.1, ?_⟩
    rw [hp]
    simp only [Option.map_some, ← hp'.2]
  obtain ⟨p, hp, -⟩ := hrun c le_rfl
  refine ⟨tr Tinv Γ'.1, c, ⟨π, fun i => ?_⟩, hc, fun budget hb => ?_⟩
  · rw [← hp, tr_tr hTinv, ← tr_apply, hp, hπ]
  · obtain ⟨q, hq, hrun'⟩ := hrun budget hb
    rw [hrun', ← hq, tr_tr hTinv]

end Input

/-! ### At a good value of the axis parameter -/

lemma usum_ubd_succ_le (m Bn : ℕ) : usum (fun r => ubd r Bn + 1) m ≤ m * (ubd m Bn + 1) := by
  unfold usum
  calc ∑ r ∈ Finset.Ico 1 m, (ubd r Bn + 1) ≤ ∑ _r ∈ Finset.Ico 1 m, (ubd m Bn + 1) :=
        Finset.sum_le_sum fun r hr => by have := ubd_mono (Finset.mem_Ico.1 hr).2.le Bn; omega
    _ = (m - 1) * (ubd m Bn + 1) := by simp
    _ ≤ m * (ubd m Bn + 1) := Nat.mul_le_mul_right _ (Nat.sub_le m 1)

/-- **The computable ACCEL-R in the input frame, at a good value.** Let `u` be `δ`-good and
`ψ = η · φ_u ∘ T` for transport data `Tᵀ C T = U`. With `max_a |ψ(e_a)| ≤ η·h_*·B`, entry cap
`E ≥ B·n!·max(1, B)ⁿ` and macro budget `Ub ≥ ubd(r, B)`, the input-frame loop started at `normPos ψ e_a` with any
budget `≥ c` returns vectors `Γ''` with `T Γ''` the simple system `w₀ Δ`, where
`c ≤ n·log₂ B + n·(ubd(n, B) + 1)·(n·log₂ B + 1)`. The affine macro enters through `haff` (it commutes with `T`)
and `hAff` (its seed-frame specification). -/
theorem accel_input_good {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {T U : Mat n} (hgram : Tᵀ * companion B * T = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (T *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => T *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (T *ᵥ v))
    {H : ℝ} (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ}
    (hBn : H ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn)
    (O' : Oracle ψ) {affM affM' : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)}
    (haff : ∀ S y Γ P, (affM S y (tr T Γ) P).val = tr T (affM' S y Γ P).val)
    (hAff : ∀ hmin : ℝ, 0 < hmin → (∀ β ∈ PosSys B (phiU sd u), hmin ≤ ev (phiU sd u) β) →
      ∀ (Γ0 : St B (phiU sd u)) (S : Finset (Fin n)) (y : Fin n), y ∉ S →
      (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) →
      (∀ i, ev (phiU sd u) (Γ0.1 i) ≤ hmin * Bn) → AffSpecH S y Γ0 (ev (phiU sd u) (Γ0.1 y)) (affM S y))
    {E Ub : ℕ} (hE : Bn * (n.factorial * (max 1 Bn) ^ n) ≤ E) (hUb : ∀ r < n, ubd r Bn ≤ Ub) :
    ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
      (∃ π : Equiv.Perm (Fin n), ∀ i, T *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * Real.logb 2 Bn + 1) ∧
      ∀ budget, c ≤ budget →
        (accelC O' (U + Uᵀ) affM' (capOK E) E Ub budget Finset.univ
          (fun a => normPos ψ (simple a))).val.map Subtype.val = some (Γ'', budget - c) := by
  have hugen : ∀ x, tu sd x ≠ u := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  obtain ⟨w, hw, hP, hsimple⟩ := gstar hskew hup hconn hwild sd i0 hβ hu hδ hgood
  set g := min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|) with hgdef
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hnu : 0 < nuLow n (wT n β) := by
    unfold nuLow
    have h1 : (0 : ℝ) < cBound n (wT n β) := by unfold cBound; positivity
    have h2 : (0 : ℝ) < max 1 (n * (1 + (wT n β : ℝ)) * (n.factorial * cBound n (wT n β) ^ n)) :=
      lt_max_of_lt_left one_pos
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact absurd i0.2 (by omega)
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
  have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hg : 0 < g := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
  set h := Real.sqrt u * g with hhdef
  have hh : 0 < h := mul_pos hsu hg
  have hsimple' : ∀ i, h ≤ ev (phiU sd u) (w *ᵥ simple i) := fun i => by
    have := hsimple i
    rw [le_div_iff₀ hsu] at this
    rw [hhdef]; linarith [mul_comm g (Real.sqrt u)]
  have hgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hmle : ∀ β ∈ PosSys B (phiU sd u), h ≤ ev (phiU sd u) β := by
    rw [hP]; exact height_ge_of_simple hskew hh.le hsimple'
  set Γ0 : St B (phiU sd u) := ⟨fun a => T *ᵥ normPos ψ (simple a),
    TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgenL hη hu hugen hψ⟩
  have hH0 : ∀ a, ev (phiU sd u) (Γ0.1 a) ≤ H / η := fun a => by
    show ev (phiU sd u) (T *ᵥ normPos ψ (simple a)) ≤ H / η
    rw [le_div_iff₀ hη, mul_comm, ← hψ, ev_normPos]
    exact hH a
  have hBn' : H / η ≤ h * Bn := by
    rw [div_le_iff₀ hη]
    calc H ≤ η * h * Bn := hBn
      _ = h * Bn * η := by ring
  -- the frame change and the inverse of `T`
  have hF := frame_of hskew hup hgram hη hψ
  have hdetT : IsUnit T.det := by
    have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hTinv : T⁻¹ * T = 1 := nonsing_inv_mul T hdetT
  -- the caps
  have hH' : ∀ a, |ev (phiU sd u) (T *ᵥ simple a)| ≤ H / η := fun a => by
    rw [le_div_iff₀ hη, ← abs_of_pos hη, ← abs_mul, mul_comm, ← hψ]
    exact hH a
  have hq : H / η / h ≤ Bn := by
    rw [div_le_iff₀ hh]; linarith [mul_comm h (Bn : ℝ)]
  have hE' : H / η / h * (n.factorial * (max 1 (H / η / h)) ^ n) ≤ E := by
    calc H / η / h * (n.factorial * (max 1 (H / η / h)) ^ n)
        ≤ (Bn : ℝ) * (n.factorial * (max 1 (Bn : ℝ)) ^ n) := by
          have h0 : 0 ≤ H / η / h := div_nonneg (div_nonneg hHpos.le hη.le) hh.le
          gcongr
      _ ≤ E := by exact_mod_cast hE
  have hcap := hcap_in hskew hgen hw hP hh hsimple' hTinv hroots hH' E hE'
  obtain ⟨Γ'', c, hπ, hc, hrun⟩ := accel_input_run hskew hgen hw hP hh hmle (H / η) hBn' hF hTinv O' haff E Ub
    hcap (fun Γ S y hy hS hH => hAff h hh hmle Γ S y hy hS fun i => (hH i).trans hBn') hUb Γ0 hH0
    (fun a => normPos ψ (simple a)) rfl
  refine ⟨w, Γ'', c, hπ, hc.trans ?_, hrun⟩
  -- the bound in terms of `B`
  have hL : L h (H / η) ≤ Real.logb 2 Bn := by
    unfold L
    have hq0 : 0 < H / η / h := div_pos (div_pos hHpos hη) hh
    exact Real.logb_le_logb_of_le (by norm_num) hq0 hq
  have hUs : (usum (fun r => ubd r Bn + 1) n : ℝ) ≤ n * (ubd n Bn + 1) := by
    exact_mod_cast usum_ubd_succ_le n Bn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLnn : 0 ≤ (n : ℝ) * L h (H / η) + 1 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · simp [hn0]
    · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      have hγ := hmle _ (Γ0.2.pos i)
      have : 0 ≤ L h (H / η) := L_nonneg hh (hγ.trans (hH0 i))
      positivity
  have h1 : (n : ℝ) * L h (H / η) ≤ n * Real.logb 2 Bn := mul_le_mul_of_nonneg_left hL hn
  calc (n : ℝ) * L h (H / η) + usum (fun r => ubd r Bn + 1) n * (n * L h (H / η) + 1)
      ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * L h (H / η) + 1) := by
        gcongr
    _ ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * Real.logb 2 Bn + 1) := by
        gcongr

end Accel

end QuiverMutation
