import QuiverMutation.DyadicDescent.Fuel
import QuiverMutation.DyadicDescent.Gap
import QuiverMutation.DyadicDescent.Route

/-!
# The valid-frame invariant (`DESCENT-PROOF.md` §5.1–5.2)

In the chamber setting `Chamber U φ` (with `U` upper unitriangular):
* `Chamber.ψ`: the heights of the simple roots of `Q0` (positive); `Chamber.ev_eq`: `φ(v) = ψ(L0 v)`;
  `Chamber.bilS`: `(x, y)_{U+Uᵀ} = (L0 x, L0 y)_{cartan Q0}`;
* `kron_string`: for real roots `u, v` with `(u, v) = 2`, every `u - m (v - u)` (`m ≥ 0`) is a real root;
* `VInv`: the ghost invariant, plus every ghost vector is a positive real root of `cartan Q0` (in `Q0`
  coordinates) and `|h - φ(T)| ≤ e`; `vinv_init`, `vinv_cross_core`, `vinv_swap0`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

/-! ### The chamber -/

section ChamberFacts

variable {U : Mat n} {φ : Fin n → ℝ}

/-- The heights of the simple roots `g_k = L0⁻¹ e_k`. -/
noncomputable def Chamber.ψ (C : Chamber U φ) : Fin n → ℝ := fun k => ev φ (C.L0⁻¹ *ᵥ simple k)

lemma Chamber.ψ_pos (C : Chamber U φ) (k : Fin n) : 0 < C.ψ k := C.pos k

lemma Chamber.det_unit (hU : IsUnitri U) (C : Chamber U φ) : IsUnit C.L0.det := by
  have h := congrArg Matrix.det C.gram
  rw [det_mul, det_mul, det_transpose, det_of_isUnitri (companion_isUnitri _), det_of_isUnitri hU,
    mul_one] at h
  exact isUnit_of_mul_eq_one _ h

lemma Chamber.ev_eq (hU : IsUnitri U) (C : Chamber U φ) (v : Vec n) : ev φ v = ev C.ψ (C.L0 *ᵥ v) := by
  have hinv : C.L0⁻¹ * C.L0 = 1 := nonsing_inv_mul _ (C.det_unit hU)
  conv_lhs => rw [show v = C.L0⁻¹ *ᵥ (C.L0 *ᵥ v) by rw [mulVec_mulVec, hinv, one_mulVec]]
  rw [mulVec_eq_sum_simple, ev_sum_smul, ev_eq_sum_simple]
  rfl

lemma Chamber.bilU (C : Chamber U φ) (x y : Vec n) :
    bil U x y = bil (companion C.Q0) (C.L0 *ᵥ x) (C.L0 *ᵥ y) := by
  rw [bil_mulVec_mulVec, C.gram]

lemma Chamber.bilS (C : Chamber U φ) (x y : Vec n) :
    bil (U + Uᵀ) x y = bil (cartan C.Q0) (C.L0 *ᵥ x) (C.L0 *ᵥ y) := by
  rw [cartan_eq_companion_add C.skew C.up, bil_add_symm, bil_add_symm, C.bilU, C.bilU]

lemma Chamber.ev_pos_iff (hU : IsUnitri U) (C : Chamber U φ) {v : Vec n}
    (hv : IsRealRoot (cartan C.Q0) (C.L0 *ᵥ v)) (h : 0 < ev φ v) : Nonneg (C.L0 *ᵥ v) := by
  rw [C.ev_eq hU] at h
  exact nonneg_of_ev_pos C.skew C.ψ_pos hv h

lemma Chamber.ev_ne_zero (hU : IsUnitri U) (C : Chamber U φ) {v : Vec n}
    (hv : IsRealRoot (cartan C.Q0) (C.L0 *ᵥ v)) : ev φ v ≠ 0 := by
  rw [C.ev_eq hU]
  intro h0
  have hne := realRoot_ne_zero C.skew hv
  rcases QuiverMutation.ST.realRoot_nonneg_or_nonpos C.skew hv with hn | hn
  · exact absurd h0 (ne_of_gt (ev_pos_of_nonneg C.ψ_pos hn hne))
  · have hn' : Nonneg (-(C.L0 *ᵥ v)) := fun i => by simp only [Pi.neg_apply]; linarith [hn i]
    have := ev_pos_of_nonneg C.ψ_pos hn' (neg_ne_zero.2 hne)
    rw [ev_neg, h0] at this; linarith

end ChamberFacts

/-! ### The Kronecker string -/

lemma kron_string {S : Mat n} (hS : IsCartanLike S) {u v : Vec n} (hu : IsRealRoot S u)
    (hv : IsRealRoot S v) (h2 : bil S u v = 2) :
    ∀ m : ℕ, IsRealRoot S (u - (m : ℤ) • (v - u)) ∧ IsRealRoot S (u - ((m : ℤ) + 1) • (v - u)) := by
  have huu := IsRealRoot.bil_self hS hu
  have hvv := IsRealRoot.bil_self hS hv
  have hvu : bil S v u = 2 := by rw [bil_comm hS]; exact h2
  intro m
  induction m with
  | zero =>
    refine ⟨by simpa using hu, ?_⟩
    have := (realRoot_reflect hS hu hv).neg hS
    rw [reflMat_mulVec, h2] at this
    convert this using 1; ext i; simp; ring
  | succ m ih =>
    refine ⟨by exact_mod_cast ih.2, ?_⟩
    -- `u - (m+2) δ = s_u (s_v (u - m δ))`
    have h1 := realRoot_reflect hS hv ih.1
    have e1 : bil S v (u - (m : ℤ) • (v - u)) = 2 := by
      rw [show u - (m : ℤ) • (v - u) = ((m : ℤ) + 1) • u + (-(m : ℤ)) • v by ext i; simp; ring,
        bil_lin2r, hvu, hvv]; ring
    rw [reflMat_mulVec, e1] at h1
    have h2' := realRoot_reflect hS hu h1
    have e2 : bil S u (u - (m : ℤ) • (v - u) - (2 : ℤ) • v) = -2 := by
      rw [show u - (m : ℤ) • (v - u) - (2 : ℤ) • v = ((m : ℤ) + 1) • u + (-(m : ℤ) - 2) • v by
          ext i; simp; ring, bil_lin2r, huu, h2]; ring
    rw [reflMat_mulVec, e2] at h2'
    convert h2' using 1; ext i; simp; ring

/-! ### The valid invariant -/

/-- **Invariant V**: the ghost invariant, positive real roots of `cartan Q0`, and the error bounds. -/
structure VInv {U : Mat n} {φ : Fin n → ℝ} (w : Fin n → ℤ) (C : Chamber U φ) (st : FState n)
    (T : Fin n → Vec n) : Prop where
  g : GInv U w st T
  root : ∀ l, IsRealRoot (cartan C.Q0) (C.L0 *ᵥ T l)
  pos : ∀ l, Nonneg (C.L0 *ᵥ T l)
  err : ∀ l, |(st.h l : ℝ) - ev φ (T l)| ≤ st.e l

section VInvSteps

variable {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}

lemma VInv.true_pos {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T) (l : Fin n) :
    (st.h l : ℝ) - st.e l ≤ ev φ (T l) ∧ ev φ (T l) ≤ st.h l + st.e l ∧ 0 < ev φ (T l) := by
  have h1 := hV.err l
  have h2 := (hV.g.e l).2
  have h2' : (st.e l : ℝ) < st.h l := by exact_mod_cast h2
  rw [abs_le] at h1
  refine ⟨by linarith [h1.2], by linarith [h1.1], by linarith [h1.2]⟩

theorem vinv_init (hU : IsUnitri U) {err : ℕ} (hw : ∀ k, |(w k : ℝ) - φ k| ≤ err) {st : FState n}
    (h : initD U w err = .ok st) : VInv w C st (fun i => sgnW (w i) • simple i) := by
  have hg := ginv_init hU h
  obtain ⟨-, hh, he, -, -⟩ := initD_ok h
  have hroot : ∀ l, IsRealRoot (cartan C.Q0) (C.L0 *ᵥ (sgnW (w l) • simple l)) := by
    intro l
    rw [mulVec_smul]
    unfold sgnW; split_ifs
    · rw [one_smul]; exact C.roots l
    · rw [neg_one_smul]; exact (C.roots l).neg (isCartanLike_cartan C.skew)
  have herr : ∀ l, |(st.h l : ℝ) - ev φ (sgnW (w l) • simple l)| ≤ st.e l := by
    intro l
    rw [hh, he, ev_smul, ev_simple]
    simp only
    unfold sgnW; split_ifs with hw0
    · rw [abs_of_pos hw0]; push_cast; simpa using hw l
    · rw [abs_of_nonpos (not_lt.1 hw0)]; push_cast
      rw [show -(w l : ℝ) - -1 * φ l = -((w l : ℝ) - φ l) by ring, abs_neg]; exact hw l
  refine ⟨hg, hroot, fun l => ?_, herr⟩
  apply C.ev_pos_iff hU (hroot l)
  have h1 := herr l
  have h2 : (st.e l : ℝ) < st.h l := by exact_mod_cast (hg.e l).2
  rw [abs_le] at h1
  linarith [h1.2]

end VInvSteps

end QuiverMutation.DyadicDescent
