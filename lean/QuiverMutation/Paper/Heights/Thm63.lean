import QuiverMutation.Paper.Heights.Frame

/-!
# Paper Theorem 6.3 (thm:heights)

* `rows_ev_explicit`: `(x - ty)(v) = κ h_{tq}(Lv)` with the explicit `κ = -α(bL)₁`, `q = |(aL)₁/(bL)₁|`.
* `KG_diag`: for a section frame `w` in topological order, `K(E')_aa = -α (a f_{τa})(b f_{τa})`.
* `exists_free`: one of the `n + 1` trial intervals contains no `t` with `tq` a wall.
* `hypH_of_free`: for such `j`, every integer row `w_j` within `1` of `𝓜(x - t_j y)` satisfies Hypothesis (H).
* `Paper.thm_6_3`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

lemma ev_hgt_eq (Q : Mat n) (η ξ : Fin n → ℝ) (u : ℝ) (v : Vec n) :
    ev (hgt Q η ξ u) v = ev (rowA Q η) v - u * ev (rowB Q ξ) v := by
  simp only [hgt, ev, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

lemma one_le_mul_pow_of_zpow_le {H γ : ℝ} (hH : 0 < H) {n : ℕ} (hn : 1 ≤ n)
    (h : H ^ (1 - (n : ℤ)) ≤ γ) : 1 ≤ γ * H ^ (n - 1) := by
  have hz : H ^ (1 - (n : ℤ)) = (H ^ (n - 1))⁻¹ := by
    rw [show (1 : ℤ) - n = -((n - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hn]; ring, _root_.zpow_neg,
      zpow_natCast]
  rw [hz, inv_le_iff_one_le_mul₀ (by positivity)] at h
  linarith [mul_comm γ (H ^ (n - 1))]

section Main

variable [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {ρ : ℝ} {η ξ : Fin n → ℝ}
  (hP : PerronData Q ρ η ξ)
include h6 hP

/-- `(x - ty)(v) = κ h_{tq}(Lv)` with `κ = -α(bL)₁`, `q = |(aL)₁/(bL)₁|`. -/
lemma rows_ev_explicit (t : ℝ) (v : Vec n) :
    ev (xRow U ρ - t • yRow U ρ) v =
      (-Plane.residue (hP.toSD h6.stand) * (rowB Q ξ ᵥ* toReal L) 0) *
        ev (hgt Q η ξ (t * |(rowA Q η ᵥ* toReal L) 0 / (rowB Q ξ ᵥ* toReal L) 0|)) (L *ᵥ v) := by
  obtain ⟨hx, hy⟩ := rows_explicit h6 hP
  set κ := -Plane.residue (hP.toSD h6.stand) * (rowB Q ξ ᵥ* toReal L) 0
  set q := |(rowA Q η ᵥ* toReal L) 0 / (rowB Q ξ ᵥ* toReal L) 0|
  have e : xRow U ρ - t • yRow U ρ = κ • (hgt Q η ξ (t * q) ᵥ* toReal L) := by
    rw [hx, hy, hgt, sub_vecMul, smul_vecMul, smul_sub, smul_smul, smul_smul]
    congr 2
    ring
  rw [e, ev_smul_row, ev_vecMul_toReal]

/-- `κ²q = α|K(U)₁₁|` and `|K(U)₁₁| = α|(aL)₁||(bL)₁|`. -/
lemma kappa_sq_q :
    (-Plane.residue (hP.toSD h6.stand) * (rowB Q ξ ᵥ* toReal L) 0) ^ 2 *
        |(rowA Q η ᵥ* toReal L) 0 / (rowB Q ξ ᵥ* toReal L) 0| =
      Plane.residue (hP.toSD h6.stand) * |KU U ρ 0 0| := by
  have hα := alpha_pos h6 hP
  have hB := bL_ne_zero h6 hP 0
  rw [KU_formula h6 hP, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hα]
  have hB' : 0 < |(rowB Q ξ ᵥ* toReal L) 0| := abs_pos.2 hB
  rw [show (-Plane.residue (hP.toSD h6.stand) * (rowB Q ξ ᵥ* toReal L) 0) ^ 2 =
    Plane.residue (hP.toSD h6.stand) ^ 2 * |(rowB Q ξ ᵥ* toReal L) 0| ^ 2 by rw [sq_abs]; ring]
  field_simp

/-- For a section frame `w` (vectors `f_b = w e_b`) and `E' = PᵀEP` in topological order:
`K(E')_aa = -α (a f_{τa})(b f_{τa})`. -/
lemma KG_diag {k : Fin n → ℤ} (hk : IsSection Q k) {w : Mat n} (hw : SecFrame Q k w) (a : Fin n) :
    KU ((secP k w)ᵀ * companion Q * secP k w) ρ a a =
      -Plane.residue (hP.toSD h6.stand) * ev (rowA Q η) (w *ᵥ simple (Tuple.sort (secKey k) a)) *
        ev (rowB Q ξ) (w *ᵥ simple (Tuple.sort (secKey k) a)) := by
  have hS := h6.stand
  obtain ⟨⟨-, hunit0, -, -⟩, -⟩ := SecFrame.sliceChamber hS.skew hS.up hk hw
  have hunit : IsUnitri ((secP k w)ᵀ * companion Q * secP k w) := hunit0
  have h := Plane.kernel_transport hS.skew hS.up hS.conn hS.wild (hP.toSD hS) (L := secP k w) rfl hunit a a
  rw [KU_eq_kernelAt hunit]
  rw [PerronData.toSD_ρ] at h
  have hp : pF (hP.toSD hS) = -rowA Q η := rfl
  have hq : qF (hP.toSD hS) = -rowB Q ξ := rfl
  have hcol : secP k w *ᵥ simple a = w *ᵥ simple (Tuple.sort (secKey k) a) := by
    rw [secP, colMat_mulVec_simple]
  rw [h, hp, hq, hcol, ev_neg_fun, ev_neg_fun]
  ring

end Main

/-- **Pigeonhole** (proof of Theorem 6.3): one of the `n + 1` trial intervals contains no `t` with `tq` a wall. -/
lemma exists_free {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) {ρh : ℚ} (hρh : (ρh : ℝ) ≤ ρ)
    (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β)) {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) {q : ℝ} (hq : 0 < q) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n + 1 ∧ ∀ t ∈ Set.Ioo ((tj n ρh j : ℝ) - dhat n ρh) ((tj n ρh j : ℝ) + dhat n ρh),
      ¬ IsWall Q η ξ (t * q) := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ a : Fin (n + 1), ∃ t ∈ Set.Ioo ((tj n ρh (a + 1) : ℝ) - dhat n ρh)
      ((tj n ρh (a + 1) : ℝ) + dhat n ρh), IsWall Q η ξ (t * q) :=
    fun a => hcon (a + 1) (by omega) (by omega)
  choose T hT hTw using hc
  have hinj : Set.InjOn (fun a => T a * q) Set.univ := by
    intro a _ b _ hab
    have hab' : T a = T b := mul_right_cancel₀ hq.ne' hab
    by_contra hne
    have hne' : (a : ℕ) + 1 ≠ (b : ℕ) + 1 := fun h => hne (Fin.ext (by omega))
    have hd := trial_disjoint h6 hβ hρ hρh hρh' _ _ hne'
    exact Set.disjoint_left.1 hd (hT a) (hab' ▸ hT b)
  have hsub : (fun a => T a * q) '' Set.univ ⊆ {u | IsWall Q η ξ u ∧ q < u ∧ u < ρ ^ 2 * q} := by
    rintro _ ⟨a, -, rfl⟩
    have h1 := trial_sub h6 hβ hρ hρh hρh' (a + 1) (by omega) (by omega) (hT a)
    exact ⟨hTw a, by nlinarith [h1.1], by nlinarith [h1.2]⟩
  have h1 := Set.encard_le_encard hsub
  rw [hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  have h2 := (thm_3_4_a h6.stand hP).2 q
  have := h1.trans h2
  norm_cast at this
  omega

end QuiverMutation.Paper
