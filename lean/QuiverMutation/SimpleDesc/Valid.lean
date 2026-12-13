import QuiverMutation.SimpleDesc.Sound
import QuiverMutation.SimpleDesc.Shift
import QuiverMutation.UserImpl.RulesPair
import QuiverMutation.Axioms.Dyer
import QuiverMutation.Axioms.Literature

/-!
# SDESC on valid inputs: Theorem 0.3, item 3

`SDESC-PROOF.md` Definition 2.3 and Lemmas 2.4–2.6. A valid input carries a simple system `Π` (the columns of `P`):
a frame with the move invariant (`Π` and the unit vectors have the same real roots and reflection group), pairwise
obtuse, with positive heights. In the coordinates of `Π` the form becomes the symmetric generalized Cartan matrix
`C = Pᵀ S P = cartan (gcmQuiver C)`, and:

* `Valid.height_ne`: real roots have nonzero height (Kac: real roots are positive or negative);
* `Valid.pair_pos` (**Lemma 2.4**): distinct positive real roots have `D(u, v) > 0` (the chain argument of
  `UserImpl.pair_pos_of_obtuse`, `Accel.chain_not_allpos`);
* `step_ne_reject` (**Lemma 2.5**), `output_simple` (**Lemma 2.6**, Deodhar–Dyer `dyer_simple_system`);
* `descend_valid`: **item 3**.
-/

namespace QuiverMutation.SimpleDesc

open Matrix

variable {n : ℕ} {κ : Cfg}

/-! ### Generalized Cartan matrices as Cartan matrices of quivers -/

/-- A skew matrix with `cartan (gcmQuiver C) = C` for a symmetric GCM `C`. -/
def gcmQuiver (C : Mat n) : Mat n := fun a b => if a < b then C a b else if b < a then -C a b else 0

lemma gcmQuiver_skew {C : Mat n} (hC : IsCartanLike C) : IsSkew (gcmQuiver C) := by
  intro a b
  unfold gcmQuiver
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt_of_gt h, hC.symm]
  · subst h; simp
  · simp [h, not_lt_of_gt h, hC.symm]

lemma cartan_gcmQuiver {C : Mat n} (hC : IsCartanLike C) (hoff : ∀ a b, a ≠ b → C a b ≤ 0) :
    cartan (gcmQuiver C) = C := by
  funext a b
  unfold cartan gcmQuiver
  by_cases hab : a = b
  · subst hab; simp [hC.diag]
  · rw [if_neg hab]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [if_pos h, abs_of_nonpos (hoff a b hab), neg_neg]
    · rw [if_neg (not_lt_of_gt h), if_pos h, abs_neg, abs_of_nonpos (hoff a b hab), neg_neg]

lemma bil_transport (S P : Mat n) (x y : Vec n) :
    bil S (P *ᵥ x) (P *ᵥ y) = bil (Pᵀ * S * P) x y := by
  simp only [bil]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (v := x) (A := Pᵀ), vecMul_transpose]

lemma bil_ev_ev (C : Mat n) (a b : Fin n) : bil C (ev a) (ev b) = C a b := by
  simp [bil, ev, mulVec, dotProduct, Pi.single_apply]

lemma dot_pos_of_nonneg {φ w : Vec n} (hφ : ∀ a, 0 < φ a) (hw : Nonneg w) (h0 : w ≠ 0) : 0 < φ ⬝ᵥ w := by
  obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
    by_contra hc; push_neg at hc; exact h0 (funext hc)
  exact Finset.sum_pos' (fun c _ => mul_nonneg (hφ c).le (hw c))
    ⟨a, Finset.mem_univ _, mul_pos (hφ a) (lt_of_le_of_ne (hw a) (Ne.symm ha))⟩

/-- **Lemma 2.4 in standard coordinates.** For a skew `B₀`, `φ > 0` on the simple roots and distinct real roots
`x, y` of `cartan B₀` with `φ(x), φ(y) > 0`: `φ(x)² + φ(y)² − (x, y) φ(x) φ(y) > 0`. -/
lemma pair_pos_std {B0 : Mat n} (hB : IsSkew B0) {φ : Vec n} (hφ : ∀ a, 0 < φ a) {x y : Vec n}
    (hx : IsRealRoot (cartan B0) x) (hy : IsRealRoot (cartan B0) y) (hne : x ≠ y)
    (hpx : 0 < φ ⬝ᵥ x) (hpy : 0 < φ ⬝ᵥ y) :
    0 < (φ ⬝ᵥ x) ^ 2 + (φ ⬝ᵥ y) ^ 2 - bil (cartan B0) x y * (φ ⬝ᵥ x) * (φ ⬝ᵥ y) := by
  have hS0 := isCartanLike_cartan hB
  by_cases hα : bil (cartan B0) x y ≤ 1
  · nlinarith [mul_pos hpx hpy, sq_nonneg (φ ⬝ᵥ x - φ ⬝ᵥ y)]
  push_neg at hα
  set φR : Fin n → ℝ := fun a => (φ a : ℝ) with hφRdef
  have hφR : ∀ a, 0 < φR a := fun a => by simp only [φR]; exact_mod_cast hφ a
  have hev : ∀ w : Vec n, QuiverMutation.ev φR w = ((φ ⬝ᵥ w : ℤ) : ℝ) := fun w => by
    simp [QuiverMutation.ev, φR, dotProduct]
  have hPos : PosSys B0 φR = WPos B0 1 := by
    ext v
    constructor
    · rintro ⟨hv, hφv⟩
      refine ⟨v, ⟨hv, ?_⟩, by rw [one_mulVec]⟩
      rcases realRoot_nonneg_or_nonpos B0 hB hv with h | h
      · exact h
      · exfalso
        have : QuiverMutation.ev φR v ≤ 0 := by
          simp only [QuiverMutation.ev]
          exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hφR i).le
            (by exact_mod_cast h i)
        linarith
    · rintro ⟨u, ⟨hu, hun⟩, rfl⟩
      rw [one_mulVec]
      exact ⟨hu, ev_pos_of_nonneg hφR hun (realRoot_ne_zero hB hu)⟩
  have hx' : x ∈ PosSys B0 φR := ⟨hx, by rw [hev]; exact_mod_cast hpx⟩
  have hy' : y ∈ PosSys B0 φR := ⟨hy, by rw [hev]; exact_mod_cast hpy⟩
  have hαc : bil (cartan B0) y x = bil (cartan B0) x y := bil_comm hS0 y x
  have hα2 : 2 ≤ bil (cartan B0) y x := by rw [hαc]; omega
  by_contra hD
  push_neg at hD
  have hDR : ((φ ⬝ᵥ y : ℤ) : ℝ) ^ 2 + ((φ ⬝ᵥ x : ℤ) : ℝ) ^ 2 -
      ((bil (cartan B0) y x : ℤ) : ℝ) * (φ ⬝ᵥ y : ℤ) * (φ ⬝ᵥ x : ℤ) ≤ 0 := by
    rw [hαc]
    have h2 : (((φ ⬝ᵥ x) ^ 2 + (φ ⬝ᵥ y) ^ 2 - bil (cartan B0) x y * (φ ⬝ᵥ x) * (φ ⬝ᵥ y) : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast hD
    push_cast at h2 ⊢; linarith
  set α := bil (cartan B0) y x with hαdef
  have hf : ∀ k, Accel.chain α y x k ∈ PosSys B0 φR := by
    have hroots := Accel.chain_props hB hx hy
    have hrec : ∀ k, QuiverMutation.ev φR (Accel.chain α y x (k + 2)) =
        (α : ℝ) * QuiverMutation.ev φR (Accel.chain α y x (k + 1)) -
          QuiverMutation.ev φR (Accel.chain α y x k) := Accel.chain_ev φR α y x
    have hpos' := UserImpl.rec_pos (α := (α : ℝ))
      (p := fun k => QuiverMutation.ev φR (Accel.chain α y x k)) hrec
      (by show 0 < QuiverMutation.ev φR y; exact hy'.2) (by show 0 < QuiverMutation.ev φR x; exact hx'.2)
      (by
        show QuiverMutation.ev φR y ^ 2 + QuiverMutation.ev φR x ^ 2 -
          (α : ℝ) * QuiverMutation.ev φR y * QuiverMutation.ev φR x ≤ 0
        rw [hev, hev]; exact hDR)
    exact fun k => ⟨(hroots k).1, hpos' k⟩
  have hg : ∀ k, Accel.chain α x y k ∈ PosSys B0 φR := by
    have hroots := Accel.chain_props hB hy hx
    have hαc' : bil (cartan B0) x y = α := by rw [hαdef]; exact bil_comm hS0 x y
    rw [hαc'] at hroots
    have hrec : ∀ k, QuiverMutation.ev φR (Accel.chain α x y (k + 2)) =
        (α : ℝ) * QuiverMutation.ev φR (Accel.chain α x y (k + 1)) -
          QuiverMutation.ev φR (Accel.chain α x y k) := Accel.chain_ev φR α x y
    have hpos' := UserImpl.rec_pos (α := (α : ℝ))
      (p := fun k => QuiverMutation.ev φR (Accel.chain α x y k)) hrec
      (by show 0 < QuiverMutation.ev φR x; exact hx'.2) (by show 0 < QuiverMutation.ev φR y; exact hy'.2)
      (by
        show QuiverMutation.ev φR x ^ 2 + QuiverMutation.ev φR y ^ 2 -
          (α : ℝ) * QuiverMutation.ev φR x * QuiverMutation.ev φR y ≤ 0
        rw [hev, hev]; linarith)
    exact fun k => ⟨(hroots k).1, hpos' k⟩
  exact Accel.chain_not_allpos hB IsW.one hPos hx' hy' hne hα2 hf hg

/-! ### Valid inputs -/

/-- **Definition 2.3 (valid input).** The columns `π_a` of `P` form a simple system for the input: they satisfy the
move invariant (they are real roots of `S = U + Uᵀ`, their reflections generate the Weyl group of `S`, and every unit
vector is `±w π_b` with `w` in their group), they are pairwise obtuse, and `h₀` is positive on them. (`P` is then
unimodular, `det_of_moveInv`.) -/
structure Valid (U : Mat n) (h₀ : Vec n) (P : Mat n) : Prop where
  mv : MoveInv (U + Uᵀ) (col P)
  obtuse : ∀ a b, a ≠ b → bil (U + Uᵀ) (col P a) (col P b) ≤ 0
  pos : ∀ a, 0 < h₀ ⬝ᵥ col P a

lemma isUnit_det_of_moveInv {S Mt : Mat n} (h : MoveInv S (col Mt)) : IsUnit Mt.det := by
  rcases det_of_moveInv h with h1 | h1 <;> rw [h1]
  · exact isUnit_one
  · exact isUnit_one.neg

lemma mulVec_inj_of_moveInv {S Mt : Mat n} (h : MoveInv S (col Mt)) {u v : Vec n}
    (huv : Mt *ᵥ u = Mt *ᵥ v) : u = v := by
  have hd := isUnit_det_of_moveInv h
  have := congrArg (Mt⁻¹ *ᵥ ·) huv
  simpa only [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec] using this

section Transport

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P)
include hU hV

lemma Valid.C_apply (a b : Fin n) :
    (Pᵀ * (U + Uᵀ) * P) a b = bil (U + Uᵀ) (col P a) (col P b) := by
  rw [← mulVec_ev P a, ← mulVec_ev P b, bil_transport, bil_ev_ev]

lemma Valid.C_cartanLike : IsCartanLike (Pᵀ * (U + Uᵀ) * P) where
  symm a b := by rw [hV.C_apply hU, hV.C_apply hU, bil_comm (isCartanLike_sym hU)]
  diag a := by rw [hV.C_apply hU]; exact (hV.mv.root a).bil_self (isCartanLike_sym hU)

lemma Valid.C_off (a b : Fin n) (hab : a ≠ b) : (Pᵀ * (U + Uᵀ) * P) a b ≤ 0 := by
  rw [hV.C_apply hU]; exact hV.obtuse a b hab

lemma Valid.cartan_eq : cartan (gcmQuiver (Pᵀ * (U + Uᵀ) * P)) = Pᵀ * (U + Uᵀ) * P :=
  cartan_gcmQuiver (hV.C_cartanLike hU) (hV.C_off hU)

lemma Valid.trW {N : Mat n} (hN : IsWgen (U + Uᵀ) (col P) N) :
    IsW (Pᵀ * (U + Uᵀ) * P) (P⁻¹ * N * P) := by
  have hd := isUnit_det_of_moveInv hV.mv
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hd
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hd
  refine hN.induction_mem (P := fun N => IsW (Pᵀ * (U + Uᵀ) * P) (P⁻¹ * N * P)) ?_ ?_ ?_
  · show IsW _ (P⁻¹ * 1 * P); rw [Matrix.mul_one, hPinvP]; exact .one
  · intro X Y hX hY
    simp only at hX hY ⊢
    have : P⁻¹ * (X * Y) * P = (P⁻¹ * X * P) * (P⁻¹ * Y * P) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P⁻¹, hPP, Matrix.one_mul]
    rw [this]; exact hX.comp hY
  · intro l
    show IsW _ (P⁻¹ * reflMat (U + Uᵀ) (col P l) * P)
    rw [← mulVec_ev P l, reflMat_transport rfl hPP]
    exact isW_simple l

lemma Valid.trRoot {v : Vec n} (hv : IsRealRoot (U + Uᵀ) v) :
    IsRealRoot (Pᵀ * (U + Uᵀ) * P) (P⁻¹ *ᵥ v) := by
  have hS := isCartanLike_sym hU
  obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
  obtain ⟨M', l, ε, hM', hε, hk⟩ := hV.mv.simple_eq i
  have hN : IsWgen (U + Uᵀ) (col P) (M * M') :=
    (MoveInv.isWgen_iff hS hV.mv).2 (hM.comp (hV.mv.gen_isW M' hM'))
  have : P⁻¹ *ᵥ (M *ᵥ simple i) = ε • ((P⁻¹ * (M * M') * P) *ᵥ simple l) := by
    rw [hk, ← mulVec_ev P l, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]; rfl
  rw [this]
  exact smul_pm_isRealRoot (hV.C_cartanLike hU) hε ((hV.trW hU hN).isRealRoot (.simple l))

lemma Valid.height_eq (v : Vec n) : h₀ ⬝ᵥ v = (h₀ ᵥ* P) ⬝ᵥ (P⁻¹ *ᵥ v) := by
  have hd := isUnit_det_of_moveInv hV.mv
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv P hd, one_mulVec]

lemma Valid.phi_pos (a : Fin n) : 0 < (h₀ ᵥ* P) a := by
  rw [vecMul_col]; exact hV.pos a

/-- Real roots are positive or negative (Kac, in the coordinates of `Π`). -/
lemma Valid.root_sign {v : Vec n} (hv : IsRealRoot (U + Uᵀ) v) :
    (0 < h₀ ⬝ᵥ v ∧ Nonneg (P⁻¹ *ᵥ v)) ∨ (h₀ ⬝ᵥ v < 0 ∧ Nonpos (P⁻¹ *ᵥ v)) := by
  have hC := hV.C_cartanLike hU
  have hw := hV.trRoot hU hv
  have h0 : P⁻¹ *ᵥ v ≠ 0 := by
    intro h0; have := hw.bil_self hC; rw [h0] at this; simp [bil] at this
  rw [hV.height_eq hU]
  rcases Kac.realRoot_sign hC (hV.C_off hU) hw with h | h
  · exact Or.inl ⟨dot_pos_of_nonneg (hV.phi_pos hU) h h0, h⟩
  · refine Or.inr ⟨?_, h⟩
    have := dot_pos_of_nonneg (hV.phi_pos hU) (w := -(P⁻¹ *ᵥ v)) (fun c => by simp; exact h c)
      (neg_ne_zero.2 h0)
    rw [dotProduct_neg] at this; linarith

/-- Real roots have nonzero height. -/
lemma Valid.height_ne {v : Vec n} (hv : IsRealRoot (U + Uᵀ) v) : h₀ ⬝ᵥ v ≠ 0 := by
  rcases hV.root_sign hU hv with h | h <;> omega

/-- **Lemma 2.4 (pair discriminant).** -/
lemma Valid.pair_pos {u v : Vec n} (hu : IsRealRoot (U + Uᵀ) u) (hv : IsRealRoot (U + Uᵀ) v) (hne : u ≠ v)
    (hpu : 0 < h₀ ⬝ᵥ u) (hpv : 0 < h₀ ⬝ᵥ v) :
    0 < (h₀ ⬝ᵥ u) ^ 2 + (h₀ ⬝ᵥ v) ^ 2 - bil (U + Uᵀ) u v * (h₀ ⬝ᵥ u) * (h₀ ⬝ᵥ v) := by
  have hd := isUnit_det_of_moveInv hV.mv
  have hB := gcmQuiver_skew (hV.C_cartanLike hU)
  have hce := hV.cartan_eq hU
  have hback : ∀ w : Vec n, P *ᵥ (P⁻¹ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, mul_nonsing_inv P hd, one_mulVec]
  have hu' : IsRealRoot (cartan (gcmQuiver (Pᵀ * (U + Uᵀ) * P))) (P⁻¹ *ᵥ u) := by
    rw [hce]; exact hV.trRoot hU hu
  have hv' : IsRealRoot (cartan (gcmQuiver (Pᵀ * (U + Uᵀ) * P))) (P⁻¹ *ᵥ v) := by
    rw [hce]; exact hV.trRoot hU hv
  have hne' : P⁻¹ *ᵥ u ≠ P⁻¹ *ᵥ v := fun h => hne (by rw [← hback u, ← hback v, h])
  have hbil : bil (cartan (gcmQuiver (Pᵀ * (U + Uᵀ) * P))) (P⁻¹ *ᵥ u) (P⁻¹ *ᵥ v) = bil (U + Uᵀ) u v := by
    rw [hce, ← bil_transport, hback, hback]
  have := pair_pos_std hB (hV.phi_pos hU) hu' hv' hne' (by rw [← hV.height_eq hU]; exact hpu)
    (by rw [← hV.height_eq hU]; exact hpv)
  rwa [hbil, ← hV.height_eq hU, ← hV.height_eq hU] at this

end Transport

end QuiverMutation.SimpleDesc
