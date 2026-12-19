import QuiverMutation.Paper.Descent.NegW
import QuiverMutation.Paper.Descent.Roots
import QuiverMutation.Paper.Cert.Certificate
import QuiverMutation.DyadicDescent.Gap
import QuiverMutation.DyadicDescent.Route
import QuiverMutation.Comb.DualSign

/-!
# Paper §5.3: success when the heights are positive on a frame

* `HypH`: Hypothesis (H): `U` has a frame `(E, L)` and `w = ψL` or `w = -ψL` with `ψ > 0` (real);
* `lemma_5_9` (gap), `lemma_5_10` (route), `lemma_5_10_b`, `lemma_5_10_c` (three-root lemma): in
  `Paper/Descent/Roots.lean`;
* the invariant (6) of a sweep (`Inv6`, `Ahead`): initialization `inv6_start` (route and gap lemmas, Lemma 5.6
  (a), (b)), preservation `inv6_step` (the decomposition (7) `trav_decomp`, (8), Lemma 5.10 (b), (c)),
  `inv6_of_reach`;
* `thm_5_11` (completeness), `prop_5_12` (endpoint).
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}


/-! ### The endpoint lemma (matrix part) -/

/-- If `V = Rᵀ A R` with `A`, `V` upper unitriangular, `V` obtuse, `R ≥ 0` invertible, then `R` is a
permutation matrix (the argument of Proposition 5.12: `A⁻¹ = R V⁻¹ Rᵀ`, `V⁻¹ ≥ 0` with unit diagonal). -/
theorem perm_of_nonneg {A V R : Mat n} (hAu : IsUnitri A) (hVu : IsUnitri V)
    (hVob : ∀ a b, a < b → V a b ≤ 0) (hVR : V = Rᵀ * A * R) (hdR : IsUnit R.det)
    (hR0 : ∀ i a, 0 ≤ R i a) : ∃ σ : Equiv.Perm (Fin n), ∀ i a, R i a = if i = σ a then 1 else 0 := by
  have hdV : IsUnit V.det := by rw [det_eq_one_of_unitri hVu]; exact isUnit_one
  set X := V⁻¹
  have hVX : V * X = 1 := mul_nonsing_inv V hdV
  have hX0 : ∀ a b, 0 ≤ X a b := fun a b => unitri_block_inv_nonneg hVu hVX a b
    (fun c d _ hcd _ => hVob c d hcd)
  have hXd : ∀ a, X a a = 1 := unitri_inv_diag hVu hVX
  have hRXR : A * (R * X * Rᵀ) = 1 := by
    have h1 : Rᵀ * (A * (R * X * Rᵀ)) = Rᵀ := by
      calc Rᵀ * (A * (R * X * Rᵀ)) = (Rᵀ * A * R) * X * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = Rᵀ := by rw [← hVR, hVX, Matrix.one_mul]
    have hdRt : IsUnit Rᵀ.det := by rw [det_transpose]; exact hdR
    calc A * (R * X * Rᵀ) = (Rᵀ)⁻¹ * (Rᵀ * (A * (R * X * Rᵀ))) := by
          rw [← Matrix.mul_assoc (Rᵀ)⁻¹ Rᵀ, nonsing_inv_mul _ hdRt, Matrix.one_mul]
      _ = 1 := by rw [h1, nonsing_inv_mul _ hdRt]
  have hYd : ∀ i, (R * X * Rᵀ) i i = 1 := fun i => unitri_inv_diag hAu hRXR i
  have hrow : ∀ i, ∑ k, R i k * R i k ≤ 1 := by
    intro i
    have := hYd i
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
  have hrow1 : ∀ i, ∃ k, R i k = 1 ∧ ∀ k', k' ≠ k → R i k' = 0 := by
    intro i
    have hnz : ∃ k, R i k ≠ 0 := by
      by_contra h; push Not at h
      exact hdR.ne_zero (det_eq_zero_of_row_eq_zero i h)
    obtain ⟨k, hk⟩ := hnz
    have hsq : ∀ k', R i k' * R i k' ≤ ∑ j, R i j * R i j := fun k' =>
      Finset.single_le_sum (f := fun j => R i j * R i j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ k')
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
  refine ⟨σ, fun i a => ?_⟩
  split_ifs with h
  · rw [h]; have := hπ1 (σ a); rwa [hπσ] at this
  · apply hπ0
    intro ha; apply h; rw [ha, hσπ]

/-! ### One move of a sweep: geometry and the decomposition (7) -/

section Move

variable {U : Mat n} {w : Vec n}

/-- `ℓ` is still to be passed by the traveller `t` on its way to the slot `g` (in the current slot order; the
label in slot `g` included). -/
def Ahead (st : DState n) (t g ℓ : Fin n) : Prop :=
  (st.pos t < st.pos ℓ ∧ st.pos ℓ ≤ g) ∨ (g ≤ st.pos ℓ ∧ st.pos ℓ < st.pos t)

/-- **The invariant (6)** of an uninterrupted sweep: every label still to be passed has contact `≥ 0` with the
traveller, and contact `≤ 2` if it is shorter than the traveller. -/
def Inv6 (U : Mat n) (w : Vec n) (st : DState n) (t g : Fin n) : Prop :=
  ∀ ℓ, Ahead st t g ℓ → 0 ≤ st.con U t ℓ ∧ (st.ht w ℓ < st.ht w t → st.con U t ℓ ≤ 2)

lemma nbSlot_cases {p g : Fin n} (hne : p ≠ g) :
    (p.val < g.val ∧ (nbSlot p g).val = p.val + 1) ∨ (g.val < p.val ∧ (nbSlot p g).val + 1 = p.val) := by
  have hne' : p.val ≠ g.val := fun e => hne (Fin.ext e)
  unfold nbSlot
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · right; refine ⟨h2, ?_⟩; show p.val - 1 + 1 = p.val; omega
  · omega

/-- The label met next is still to be passed. -/
lemma ahead_next {st : DState n} {t g : Fin n} (hne : st.pos t ≠ g) :
    Ahead st t g (st.slot (nbSlot (st.pos t) g)) := by
  have hz : st.pos (st.slot (nbSlot (st.pos t) g)) = nbSlot (st.pos t) g := by simp
  unfold Ahead
  rw [hz, Fin.lt_def, Fin.le_def, Fin.le_def, Fin.lt_def]
  rcases nbSlot_cases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- After a move (the slots of `t` and of the label `z` met are interchanged), the labels still to be passed
are those of before except `z`, they keep their slots, and the traveller lies between `z` and each of them. -/
lemma ahead_move {st st' : DState n} {t g : Fin n} (hne : st.pos t ≠ g)
    (hslot : st'.slot = (st.swapSlots t (st.slot (nbSlot (st.pos t) g))).slot) (ℓ : Fin n)
    (hℓ : Ahead st' t g ℓ) :
    ℓ ≠ t ∧ ℓ ≠ st.slot (nbSlot (st.pos t) g) ∧ Ahead st t g ℓ ∧ st'.pos ℓ = st.pos ℓ ∧
      ((st'.pos (st.slot (nbSlot (st.pos t) g)) < st'.pos t ∧ st'.pos t < st'.pos ℓ) ∨
        (st'.pos ℓ < st'.pos t ∧ st'.pos t < st'.pos (st.slot (nbSlot (st.pos t) g)))) := by
  set z := st.slot (nbSlot (st.pos t) g) with hzdef
  have hz : st.pos z = nbSlot (st.pos t) g := by simp [z]
  have htz : t ≠ z := nb_ne hne
  have hp' : ∀ a, st'.pos a = (st.swapSlots t z).pos a := fun a => by simp [DState.pos, hslot]
  have hPt : st'.pos t = st.pos z := by rw [hp', pos_swapSlots_left]
  have hPz : st'.pos z = st.pos t := by rw [hp', pos_swapSlots_right]
  have hnb := nbSlot_cases hne
  rw [← hz] at hnb
  unfold Ahead at hℓ ⊢
  rw [Fin.lt_def, Fin.le_def, Fin.le_def, Fin.lt_def] at hℓ
  rw [Fin.lt_def, Fin.le_def, Fin.le_def, Fin.lt_def, Fin.lt_def, Fin.lt_def, Fin.lt_def, Fin.lt_def,
    hPt, hPz]
  by_cases hℓt : ℓ = t
  · subst hℓt; rw [hPt] at hℓ; omega
  by_cases hℓz : ℓ = z
  · subst hℓz; rw [hPt, hPz] at hℓ; omega
  have hPo : st'.pos ℓ = st.pos ℓ := by rw [hp', pos_swapSlots_other st hℓt hℓz]
  rw [hPt, hPo] at hℓ
  rw [hPo]
  refine ⟨hℓt, hℓz, by omega, rfl, by omega⟩

/-- A crossing of `t` and `z` changes no other vector. -/
lemma crossing_other {st st' : DState n} {t z : Fin n} (htz : t ≠ z) (hcr : crossing U w st t z = some st')
    {ℓ : Fin n} (h1 : ℓ ≠ t) (h2 : ℓ ≠ z) : st'.v ℓ = st.v ℓ := by
  obtain ⟨-, rfl, -, -⟩ := crossing_some hcr
  obtain ⟨-, -, hO⟩ := crossVecs_heights (U := U) (w := w) (st := st) (crossU_ne_crossV w st htz)
  show crossVecs U w st _ _ ℓ = _
  rcases crossUV_cases w st (p := t) (q := z) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hO ℓ (by rw [hu]; exact h1) (by rw [hv]; exact h2)
  · exact hO ℓ (by rw [hu]; exact h2) (by rw [hv]; exact h1)

lemma pair_comb (x y q : Vec n) (α β : ℤ) : pair U (α • x + β • y) q = α * pair U x q + β * pair U y q := by
  rw [pair_comm, pair_add_right, pair_smul_right, pair_smul_right, pair_comm U q x, pair_comm U q y]

/-- **(7)**: if a crossing of the traveller `t` with the label `z` changes the vector of `t` (and the contact
`c(t, z)` is at most `2` when `z` is the shorter one), then the old vector of `t` is `α A + β T'` with
`α, β > 0`, where `A`, `T'` are the new vectors of `z` and `t`, `(A, T') ∈ {-1, -2}`, and the height of `t`
drops. -/
lemma trav_decomp {st st' : DState n} {t z : Fin n} (htz : t ≠ z)
    (hnorm : ∀ ℓ, pair U (st.v ℓ) (st.v ℓ) = 2) (hpos : ∀ ℓ, 0 < st.ht w ℓ)
    (hc : 0 < st.con U t z) (hcr : crossing U w st t z = some st')
    (hle2 : st.ht w z < st.ht w t → st.con U t z ≤ 2) (hch : st'.v t ≠ st.v t) :
    ∃ α β : ℤ, 0 < α ∧ 0 < β ∧ st.v t = α • st'.v z + β • st'.v t ∧
      (st'.con U z t = -1 ∨ st'.con U z t = -2) ∧ st'.ht w t < st.ht w t := by
  have h55 := lemma_5_5 htz hc hcr
  obtain ⟨hD, hRm, hRp, -, -⟩ := h55
  obtain ⟨hg, rfl, -, -⟩ := crossing_some hcr
  have hcv : (crossCand U w st t z).v = crossVecs U w st (crossU w st t z) (crossV w st t z) := rfl
  have hTT := hnorm t
  have hZZ := hnorm z
  have hTZ : pair U (st.v t) (st.v z) = st.con U t z := rfl
  have hZT : pair U (st.v z) (st.v t) = st.con U t z := by rw [pair_comm]; rfl
  have hzt : st.con U z t = st.con U t z := con_comm U st z t
  set T := st.v t
  set Z := st.v z
  rcases crossUV_cases w st (p := t) (q := z) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · -- `u = t`, `v = z`
    rw [hu, hv] at hD hRm hRp hcv hg
    by_cases hd : IsDiv (st.ht w t) (st.ht w z) (st.con U t z)
    · set k := st.ht w t / (st.ht w z - st.ht w t) with hk
      rw [crossVecs_div htz hd] at hcv
      have hvt : (crossCand U w st t z).v t = (k + 1) • T - k • Z := by
        rw [hcv, Function.update_of_ne htz, Function.update_self]
      have hvz : (crossCand U w st t z).v z = (k + 1) • Z - (k + 2) • T := by
        rw [hcv, Function.update_self]
      have hk1 : 1 ≤ k := by
        have hab := hg.1
        have hb2 := hd.2
        have e : (st.ht w z - st.ht w t) * k + st.ht w t % (st.ht w z - st.ht w t) = st.ht w t :=
          Int.mul_ediv_add_emod _ _
        have h1 := Int.emod_lt_of_pos (st.ht w t) (show 0 < st.ht w z - st.ht w t by omega)
        by_contra hk0
        push Not at hk0
        have : (st.ht w z - st.ht w t) * k ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      obtain ⟨-, ha', -, -, -⟩ := hD hd
      refine ⟨k, k + 1, by omega, by omega, ?_, Or.inr ?_, ha'⟩
      · rw [hvt, hvz]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      · unfold DState.con
        rw [hvt, hvz]
        simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, hTT, hZZ, hTZ, hZT, hd.1]
        ring
    · exfalso; apply hch
      rw [hcv, crossVecs_refl hd, Function.update_of_ne htz]
  · -- `u = z`, `v = t`
    rw [hu, hv, hzt] at hD hRm hRp
    rw [hu, hv] at hcv hg
    rw [hzt] at hg
    have hzt' : z ≠ t := Ne.symm htz
    by_cases hd : IsDiv (st.ht w z) (st.ht w t) (st.con U t z)
    · set k := st.ht w z / (st.ht w t - st.ht w z) with hk
      rw [crossVecs_div hzt' (by rw [hzt]; exact hd)] at hcv
      have hvt : (crossCand U w st t z).v t = (k + 1) • T - (k + 2) • Z := by
        rw [hcv, Function.update_self]
      have hvz : (crossCand U w st t z).v z = (k + 1) • Z - k • T := by
        rw [hcv, Function.update_of_ne hzt', Function.update_self]
      have hk0 : 0 ≤ k := Int.ediv_nonneg (hpos z).le (by have := hg.1; omega)
      obtain ⟨-, -, hb', hb2, -⟩ := hD hd
      refine ⟨k + 2, k + 1, by omega, by omega, ?_, Or.inr ?_, by have := hpos z; omega⟩
      · rw [hvt, hvz]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      · unfold DState.con
        rw [hvt, hvz]
        simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, hTT, hZZ, hTZ, hZT, hd.1]
        ring
    · have hc2 : st.con U t z ≤ 2 := hle2 hg.1
      have heta : eta (st.ht w z) (st.ht w t) (st.con U t z) = 1 := by
        unfold eta; split_ifs with h
        · rfl
        · exfalso
          have := (hRm hd (by unfold eta; rw [if_neg h])).1
          omega
      obtain ⟨-, hb', hlt, -⟩ := hRp hd heta
      rw [crossVecs_refl (by rw [hzt]; exact hd), hzt, heta, one_smul] at hcv
      have hvt : (crossCand U w st t z).v t = T - st.con U t z • Z := by
        rw [hcv, Function.update_self]
      have hvz : (crossCand U w st t z).v z = Z := by
        rw [hcv, Function.update_of_ne hzt']
      refine ⟨st.con U t z, 1, hc, one_pos, ?_, ?_, hlt⟩
      · rw [hvt, hvz, one_smul]; abel
      · unfold DState.con
        rw [hvt, hvz, pair_sub_right, pair_smul_right, hZT, hZZ]
        omega

end Move

/-! ### Hypothesis (H) -/

/-- **Hypothesis (H)**: `U` has a frame `(E, L)`, and `w = ψL` or `w = -ψL` for a real row `ψ` all of whose
entries are positive. -/
def HypH (U : Mat n) (w : Vec n) : Prop :=
  ∃ (E L : Mat n) (ψ : Fin n → ℝ), IsFrame U E L ∧ (∀ i, 0 < ψ i) ∧
    ((∀ j, (w j : ℝ) = ev ψ (col L j)) ∨ (∀ j, (w j : ℝ) = -ev ψ (col L j)))

section H

variable {U E L : Mat n} {w : Vec n} {ψ : Fin n → ℝ} (hU : IsUnitri U) (hfr : IsFrame U E L)
  (hψ : ∀ i, 0 < ψ i) (hwψ : ∀ j, (w j : ℝ) = ev ψ (col L j))

include hwψ in
/-- `h(v) = w v = ψ(ι v)` with `ι v = L v`. -/
lemma ht_eq_ev (v : Vec n) : ((w ⬝ᵥ v : ℤ) : ℝ) = ev ψ (L *ᵥ v) := by
  rw [← ev_precomp]
  simp only [ev, precomp, dotProduct, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hwψ j, col_eq_mulVec]; rfl

include hfr hψ hwψ in
lemma w_ne_zero : ∀ ℓ, w ℓ ≠ 0 := by
  intro ℓ h
  have := ev_ne_zero_of_root hfr.1 hψ (hfr.2.2 ℓ)
  rw [← hwψ ℓ, h] at this; simp at this

include hfr in
lemma pair_L (x y : Vec n) : pair E (L *ᵥ x) (L *ᵥ y) = pair U x y := by
  have hiso := frame_iso hfr
  show bil (E + Eᵀ) (L *ᵥ x) (L *ᵥ y) = bil (U + Uᵀ) x y
  rw [bil_mulVec_mulVec, hiso]

include hfr in
lemma chi_L (x y : Vec n) : chi E (L *ᵥ x) (L *ᵥ y) = chi U x y := by
  obtain ⟨-, hUL, -⟩ := hfr
  show bil E (L *ᵥ x) (L *ᵥ y) = bil U x y
  rw [bil_mulVec_mulVec, ← hUL]

include hfr in
/-- `L` maps real roots of `U` to real roots of `E`. -/
lemma root_L {x : Vec n} (hx : IsRealRoot (U + Uᵀ) x) : IsRealRoot (E + Eᵀ) (L *ᵥ x) := by
  have hiso := frame_iso hfr
  have hS := hfr.1.cartanLike
  induction hx with
  | simple i => rw [← col_eq_mulVec]; exact hfr.2.2 i
  | @reflect i x hx ih =>
    have e : L *ᵥ (reflMat (U + Uᵀ) (simple i) *ᵥ x) =
        reflMat (E + Eᵀ) (L *ᵥ simple i) *ᵥ (L *ᵥ x) := by
      rw [reflMat_mulVec, reflMat_mulVec, mulVec_sub, mulVec_smul, ← hiso, ← bil_mulVec_mulVec]
    rw [e]
    have hr : IsRealRoot (E + Eᵀ) (L *ᵥ simple i) := by rw [← col_eq_mulVec]; exact hfr.2.2 i
    exact (hr.reflMat_isW hS).isRealRoot ih

include hU hfr in
lemma L_injective {x : Vec n} (h : L *ᵥ x = 0) : x = 0 := by
  have hd := hfr.det_unit hU
  have : L⁻¹ *ᵥ (L *ᵥ x) = x := by rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  rw [← this, h, mulVec_zero]

include hU hfr hψ hwψ in
/-- **Validity (5.2)** along the run: every `ι(v_ℓ) = L v_ℓ` is a positive real root of `E`. -/
theorem valid_of_reach {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) :
    ∀ ℓ, IsRealRoot (E + Eᵀ) (L *ᵥ st.v ℓ) ∧ Nonneg (L *ᵥ st.v ℓ) := by
  have hw := w_ne_zero hfr hψ hwψ
  have hF : Relation.ReflTransGen (DStep U) simple (famOf st) := by
    have := reach_dstep hw hc
    cases c with
    | choose st0 => cases hst; exact this
    | sweep st0 t g => cases hst; exact this
    | done => cases hst
    | fail => cases hst
  have hI := (descent_inv hU hF).2
  have hpos := (reach_inv hU hw hc hst).1
  intro ℓ
  have hr : IsRealRoot (U + Uᵀ) (st.v ℓ) := by rw [← famOf_pos]; exact hI.root _
  have hrE := root_L hfr hr
  refine ⟨hrE, nonneg_of_ev_pos' hfr.1 hψ hrE ?_⟩
  rw [← ht_eq_ev hwψ]; exact_mod_cast hpos ℓ

include hU hfr hψ hwψ in
/-- On a reached state, two distinct labels with positive contact pass the test (5.1) and have different
heights (Lemma 5.9). -/
theorem gap_of_reach {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st)
    {a b : Fin n} (hab : a ≠ b) (hcon : 0 < st.con U a b) :
    st.ht w a ≠ st.ht w b ∧ st.con U a b * st.ht w a * st.ht w b < st.ht w a ^ 2 + st.ht w b ^ 2 := by
  have hw := w_ne_zero hfr hψ hwψ
  have hval := valid_of_reach hU hfr hψ hwψ hc hst
  have hF : Relation.ReflTransGen (DStep U) simple (famOf st) := by
    have := reach_dstep hw hc
    cases c with
    | choose st0 => cases hst; exact this
    | sweep st0 t g => cases hst; exact this
    | done => cases hst
    | fail => cases hst
  have hgram := (descent_inv hU hF).1
  have hpab : st.pos a ≠ st.pos b := fun e => hab (st.slot.symm.injective e)
  have hli := linIndep_of_gram hgram hpab
  rw [famOf_pos, famOf_pos] at hli
  have hliL : LinearIndependent ℤ ![L *ᵥ st.v a, L *ᵥ st.v b] := by
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro s t hst'
    apply hli s t
    apply L_injective hU hfr
    rw [mulVec_add, mulVec_smul, mulVec_smul]; exact hst'
  have hpairL : pair E (L *ᵥ st.v a) (L *ᵥ st.v b) = st.con U a b := pair_L hfr _ _
  obtain ⟨h1, h2⟩ := lemma_5_9 hfr.1 (hval a).1 (hval b).1 (hval a).2 (hval b).2 hliL hψ
    (by rw [hpairL]; exact hcon)
  rw [hpairL] at h1
  rw [← ht_eq_ev hwψ, ← ht_eq_ev hwψ] at h1 h2
  refine ⟨fun e => h2 (by unfold DState.ht at e; rw [e]), ?_⟩
  have : ((st.con U a b * st.ht w a * st.ht w b : ℤ) : ℝ) < ((st.ht w a ^ 2 + st.ht w b ^ 2 : ℤ) : ℝ) := by
    push_cast; exact h1
  exact_mod_cast this

lemma famOf_reach {c : Cfg n} (hw : ∀ ℓ, w ℓ ≠ 0) (hc : Reach U w c) {st : DState n}
    (hst : c.state = some st) : Relation.ReflTransGen (DStep U) simple (famOf st) := by
  have := reach_dstep hw hc
  cases c with
  | choose st0 => cases hst; exact this
  | sweep st0 t g => cases hst; exact this
  | done => cases hst
  | fail => cases hst

lemma posZ_lt_iff (st : DState n) (a b : Fin n) : posZ st a < posZ st b ↔ st.pos a < st.pos b := by
  unfold posZ; rw [Fin.lt_def]; exact Int.ofNat_lt

include hU hfr hψ hwψ in
/-- The route lemma at the start of a sweep: the traveller has contact `≥ 0` with every label strictly between
it and the goal. -/
theorem route_start {st0 : DState n} (hr : Reach U w (.choose st0)) {x y : Fin n}
    (hch : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y) {z : Fin n}
    (hb : Between st0 (trav w st0 x y) (goalL w st0 x y) z) :
    0 ≤ st0.con U (trav w st0 x y) z := by
  have hw := w_ne_zero hfr hψ hwψ
  have hval := valid_of_reach hU hfr hψ hwψ hr rfl
  have hgramU := (descent_inv hU (famOf_reach hw hr rfl)).1
  set γ : Fin n → Vec n := fun a => L *ᵥ famOf st0 a
  have hγ : ∀ ℓ, γ (st0.pos ℓ) = L *ᵥ st0.v ℓ := fun ℓ => by simp [γ, famOf_pos]
  have hroot : ∀ a, IsRealRoot (E + Eᵀ) (γ a) := fun a => by
    simp only [γ, famOf]; exact (hval _).1
  have hpos : ∀ a, Nonneg (γ a) := fun a => by simp only [γ, famOf]; exact (hval _).2
  have hgram : IsUnitri (gram E γ) := by
    have : gram E γ = gram U (famOf st0) := by ext a b; simp only [gram_apply, γ, chi_L hfr]
    rw [this]; exact hgramU
  have hev : ∀ ℓ, ev ψ (γ (st0.pos ℓ)) = st0.ht w ℓ := fun ℓ => by rw [hγ, ← ht_eq_ev hwψ]; rfl
  have hcxy : 0 < st0.con U (trav w st0 x y) (goalL w st0 x y) := by
    rcases trav_cases (w := w) st0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hch.1.2
    · rw [con_comm]; exact hch.1.2
  have hlt := ht_trav_lt hxy
  set t := trav w st0 x y
  set g := goalL w st0 x y
  have hpg : ∀ a b : Fin n, st0.pos a < st0.pos b →
      chi E (γ (st0.pos a)) (γ (st0.pos b)) = st0.con U a b := by
    intro a b hab
    rw [hγ, hγ, chi_L hfr]
    unfold DState.con
    rw [pair_eq_chi_add]
    have := hgramU.lower (st0.pos b) (st0.pos a) hab
    simp only [gram_apply, famOf_pos] at this
    rw [this]; ring
  have hpz : ∀ a, pair E (γ (st0.pos a)) (γ (st0.pos z)) = st0.con U a z := by
    intro a; rw [hγ, hγ, pair_L hfr]; rfl
  unfold Between at hb
  rw [posZ_lt_iff, posZ_lt_iff, posZ_lt_iff, posZ_lt_iff] at hb
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨-, r1, -⟩ := lemma_5_10 hfr.1 hroot hpos hgram hψ h1 h2 (by rw [hpg t g (lt_trans h1 h2)]; exact hcxy)
    have := r1 (by rw [hev, hev]; exact_mod_cast hlt)
    rwa [hpz] at this
  · obtain ⟨-, -, r2⟩ := lemma_5_10 hfr.1 hroot hpos hgram hψ h1 h2
      (by rw [hpg g t (lt_trans h1 h2), con_comm]; exact hcxy)
    have := r2 (by rw [hev, hev]; exact_mod_cast hlt)
    rwa [hpz] at this

omit hU hfr hψ hwψ in
lemma cand_nonneg {a b c : ℤ} (ha : 0 < a) (hg : gapOK a b c) :
    (IsDiv a b c → 0 ≤ (a / (b - a) + 1) * a - a / (b - a) * b ∧
      0 ≤ (a / (b - a) + 1) * b - (a / (b - a) + 2) * a) ∧
    (¬ IsDiv a b c → 0 ≤ eta a b c * (b - c * a)) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have hab := hg.1
    have h := Int.ediv_add_emod a (b - a)
    have hm0 : 0 ≤ a % (b - a) := Int.emod_nonneg _ (by omega)
    have hm1 : a % (b - a) < b - a := Int.emod_lt_of_pos _ (by omega)
    constructor <;> nlinarith
  · unfold eta; split_ifs with h
    · omega
    · push Not at h; nlinarith

include hU hfr hψ hwψ in
/-- On a reached state, a crossing of two neighbours with positive contact never fails. -/
theorem crossing_ok {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st)
    {t z : Fin n} (htz : t ≠ z)
    (hadj : (st.pos z).val = (st.pos t).val + 1 ∨ (st.pos t).val = (st.pos z).val + 1)
    (hcon : 0 < st.con U t z) : crossing U w st t z = some (crossCand U w st t z) := by
  have hw := w_ne_zero hfr hψ hwψ
  have hposst := (reach_inv hU hw hc hst).1
  have huv : crossU w st t z ≠ crossV w st t z := crossU_ne_crossV w st htz
  have hcuv : 0 < st.con U (crossU w st t z) (crossV w st t z) := by rw [con_crossUV]; exact hcon
  obtain ⟨hne, hgap⟩ := gap_of_reach hU hfr hψ hwψ hc hst huv hcuv
  have hle := ht_crossU_le w st (p := t) (q := z)
  have hg : gapOK (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z)) := ⟨lt_of_le_of_ne hle hne, hgap⟩
  -- the candidate vectors are real roots, so their heights are not `0`
  have hF := (famOf_reach hw hc hst).trans (dstep_crossCand st htz hadj hg)
  have hI := (descent_inv hU hF).2
  have hne0 : ∀ ℓ, (crossCand U w st t z).ht w ℓ ≠ 0 := by
    intro ℓ h0
    have hr : IsRealRoot (U + Uᵀ) ((crossCand U w st t z).v ℓ) := by rw [← famOf_pos]; exact hI.root _
    have := ev_ne_zero_of_root hfr.1 hψ (root_L hfr hr)
    rw [← ht_eq_ev hwψ] at this
    exact this (by unfold DState.ht at h0; rw [h0]; simp)
  obtain ⟨hD, hR, -⟩ := crossVecs_heights (U := U) (w := w) (st := st) huv
  obtain ⟨N1, N2⟩ := cand_nonneg (hposst _) hg
  have hu0 : 0 ≤ (crossCand U w st t z).ht w (crossU w st t z) := by
    show 0 ≤ w ⬝ᵥ crossVecs U w st _ _ _
    by_cases hd : IsDiv (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z))
    · rw [(hD hd).1]; exact (N1 hd).1
    · rw [(hR hd).1]; exact le_of_lt (hposst _)
  have hv0 : 0 ≤ (crossCand U w st t z).ht w (crossV w st t z) := by
    show 0 ≤ w ⬝ᵥ crossVecs U w st _ _ _
    by_cases hd : IsDiv (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z))
    · rw [(hD hd).2]; exact (N1 hd).2
    · rw [(hR hd).2]; exact N2 hd
  unfold crossing
  rw [if_pos hg, if_pos ⟨lt_of_le_of_ne hu0 (Ne.symm (hne0 _)), lt_of_le_of_ne hv0 (Ne.symm (hne0 _))⟩]

include hU hfr hψ hwψ in
/-- The vectors of a reached state, in slot order and in the coordinates of the frame, form a positive basis
(positive real roots of `E` with upper unitriangular `χ_E`-matrix); pairings are contacts, `ψ`-values are
heights. -/
lemma posBasis_of_reach {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) :
    ∃ γ : Fin n → Vec n, PosBasis E γ ∧
      (∀ ℓ ℓ', pair E (γ (st.pos ℓ)) (γ (st.pos ℓ')) = st.con U ℓ ℓ') ∧
      (∀ ℓ, ev ψ (γ (st.pos ℓ)) = st.ht w ℓ) := by
  have hw := w_ne_zero hfr hψ hwψ
  have hval := valid_of_reach hU hfr hψ hwψ hc hst
  have hgramU := (descent_inv hU (famOf_reach hw hc hst)).1
  refine ⟨fun a => L *ᵥ famOf st a, ⟨fun a => (hval _).1, fun a => (hval _).2, ?_⟩, fun ℓ ℓ' => ?_,
    fun ℓ => ?_⟩
  · have : gram E (fun a => L *ᵥ famOf st a) = gram U (famOf st) := by
      ext a b; simp only [gram_apply, chi_L hfr]
    rw [this]; exact hgramU
  · simp only [famOf_pos]; exact pair_L hfr _ _
  · simp only [famOf_pos]; rw [← ht_eq_ev hwψ]; rfl

include hU hfr hψ hwψ in
/-- Lemma 5.10 (b) on a reached state. -/
lemma con_nonpos_of_reach {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st)
    {i k j : Fin n}
    (hbet : (st.pos i < st.pos k ∧ st.pos k < st.pos j) ∨ (st.pos j < st.pos k ∧ st.pos k < st.pos i))
    (hik : st.con U i k < 0) (hkj : st.con U k j < 0) : st.con U i j ≤ 0 := by
  obtain ⟨γ, ⟨hroot, hpos, hgram⟩, hpair, -⟩ := posBasis_of_reach hU hfr hψ hwψ hc hst
  have := lemma_5_10_b hfr.1 hψ hroot hpos hgram hbet (by rw [hpair]; exact hik) (by rw [hpair]; exact hkj)
  rwa [hpair] at this

include hU hfr hψ hwψ in
/-- Lemma 5.10 (c) on a reached state, in the form (5): `(A, P) ∈ {-1, -2}`, `(A, Q) < 0`, `P` between `A`
and `Q`, `h(P) > h(Q)` give `(P, Q) ≤ 2`. -/
lemma con_le_two_of_reach {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st)
    {a p q : Fin n}
    (hbet : (st.pos a < st.pos p ∧ st.pos p < st.pos q) ∨ (st.pos q < st.pos p ∧ st.pos p < st.pos a))
    (hap : st.con U a p = -1 ∨ st.con U a p = -2) (haq : st.con U a q < 0)
    (hpq : st.ht w q < st.ht w p) : st.con U p q ≤ 2 := by
  obtain ⟨γ, ⟨hroot, hpos, hgram⟩, hpair, hev⟩ := posBasis_of_reach hU hfr hψ hwψ hc hst
  have := lemma_5_10_c hfr.1 hψ hroot hpos hgram hbet (d := -st.con U a p) (e := -st.con U a q)
    (by rw [hpair]; ring) (by rw [hpair]; ring) (by omega) (by omega)
    (by rw [hev, hev]; exact_mod_cast hpq)
  rwa [hpair] at this

include hU hfr hψ hwψ in
/-- **Initialization of (6)**: at the start of a sweep. -/
theorem inv6_start {st0 : DState n} (hr : Reach U w (.choose st0)) {x y : Fin n}
    (hch : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y) :
    Inv6 U w st0 (trav w st0 x y) (st0.pos (goalL w st0 x y)) := by
  have hw := w_ne_zero hfr hψ hwψ
  obtain ⟨hpos, -⟩ := reach_inv hU hw hr rfl
  have hlt := ht_trav_lt hxy
  have hcxy : 0 < st0.con U (trav w st0 x y) (goalL w st0 x y) := by
    rcases trav_cases (w := w) st0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hch.1.2
    · rw [con_comm]; exact hch.1.2
  have hbt := hch.bitLen_trav
  have hty : trav w st0 x y = y ∨ goalL w st0 x y = y := by
    rcases trav_cases (w := w) st0 x y with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inr h2
    · exact Or.inl h1
  intro ℓ hℓ
  by_cases hℓg : ℓ = goalL w st0 x y
  · rw [hℓg]; exact ⟨hcxy.le, fun h => absurd h (not_lt.2 hlt.le)⟩
  have hpg : st0.pos ℓ ≠ st0.pos (goalL w st0 x y) := fun e => hℓg (st0.slot.symm.injective e)
  have hb : Between st0 (trav w st0 x y) (goalL w st0 x y) ℓ := by
    unfold Between
    rw [posZ_lt_iff, posZ_lt_iff, posZ_lt_iff, posZ_lt_iff]
    rcases hℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, lt_of_le_of_ne h2 hpg⟩
    · exact Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm hpg), h2⟩
  have h0 := route_start hU hfr hψ hwψ hr hch hxy hb
  refine ⟨h0, fun hlt' => ?_⟩
  by_contra h3
  push Not at h3
  have hℓt : ℓ ≠ trav w st0 x y := by
    intro e; rw [e] at hlt'; exact lt_irrefl _ hlt'
  have hℓy : ℓ ≠ y := by
    rcases hty with h | h
    · rw [← h]; exact hℓt
    · rw [← h]; exact hℓg
  rcases lowerPrio_total w st0 hℓy with hlow | hhigh
  · have := anat_b hch hlow hb; omega
  · have hbl : bitLen (st0.ht w (trav w st0 x y)) ≤ bitLen (st0.ht w ℓ) :=
      hbt.trans (lowerPrio_bitLen_le hhigh)
    have h2 : st0.ht w (trav w st0 x y) < 2 * st0.ht w ℓ := by
      by_contra hh
      push Not at hh
      have := QuiverMutation.DyadicDescent.bitLen_lt_of_two_mul_le (hpos ℓ) hh
      omega
    have hgap := (gap_of_reach hU hfr hψ hwψ hr rfl (Ne.symm hℓt) (by omega)).2
    nlinarith [mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ st0.con U (trav w st0 x y) ℓ - 3)
      (hpos ℓ).le) (hpos (trav w st0 x y)).le,
      mul_pos (by omega : (0 : ℤ) < st0.ht w (trav w st0 x y) - st0.ht w ℓ)
        (by omega : (0 : ℤ) < 2 * st0.ht w ℓ - st0.ht w (trav w st0 x y))]

include hU hfr hψ hwψ in
/-- **Preservation of (6)** by one move of a sweep (any number of bit losses). -/
theorem inv6_step {st st' : DState n} {t g : Fin n} (hr : Reach U w (.sweep st t g))
    (hI : Inv6 U w st t g) (hm : moveRes U w t g st = .next st') : Inv6 U w st' t g := by
  have hw := w_ne_zero hfr hψ hwψ
  obtain ⟨hne, hslot⟩ := moveRes_next_slot hm
  have hzA := ahead_next (t := t) hne
  have hA := ahead_move hne hslot
  set z := st.slot (nbSlot (st.pos t) g) with hz
  have htz : t ≠ z := nb_ne hne
  have hr' : Reach U w (.sweep st' t g) := hr.tail ⟨_, Step.moveNext _ _ _ _ hm⟩
  obtain ⟨hpos, hnorm⟩ := reach_inv hU hw hr rfl
  rcases moveRes_cases hm with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact absurd h1 hne
  rcases h1 with ⟨-, h2⟩ | ⟨h0, h2⟩ | ⟨hc, ⟨-, h2⟩ | ⟨st'', hcr, h2⟩⟩
  · cases h2
  · -- an interchange: no vector changes
    cases h2
    intro ℓ hℓ
    obtain ⟨-, -, hℓA, -, -⟩ := hA ℓ hℓ
    exact hI ℓ hℓA
  · cases h2
  · cases h2
    intro ℓ hℓ
    obtain ⟨hℓt, hℓz, hℓA, -, hbet⟩ := hA ℓ hℓ
    have hvl : st'.v ℓ = st.v ℓ := crossing_other htz hcr hℓt hℓz
    have hhl : st'.ht w ℓ = st.ht w ℓ := by unfold DState.ht; rw [hvl]
    obtain ⟨h6a, h6b⟩ := hI ℓ hℓA
    by_cases hvt : st'.v t = st.v t
    · -- the traveller keeps its vector
      have hht : st'.ht w t = st.ht w t := by unfold DState.ht; rw [hvt]
      have hcl : st'.con U t ℓ = st.con U t ℓ := by unfold DState.con; rw [hvt, hvl]
      rw [hcl, hhl, hht]
      exact ⟨h6a, h6b⟩
    · -- (7) and (8)
      obtain ⟨α, β, hα, hβ, hdec, hAT, hdrop⟩ :=
        trav_decomp htz hnorm hpos hc hcr (fun h => (hI z hzA).2 h) hvt
      have hcomb : st.con U t ℓ = α * st'.con U z ℓ + β * st'.con U t ℓ := by
        unfold DState.con
        rw [hdec, pair_comb, hvl]
      have hzt : st'.con U z t < 0 := by rcases hAT with h | h <;> omega
      constructor
      · by_contra hneg
        push Not at hneg
        have hzl : 0 < st'.con U z ℓ := by
          by_contra h'
          push Not at h'
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le h', mul_neg_of_pos_of_neg hβ hneg]
        have := con_nonpos_of_reach hU hfr hψ hwψ hr' rfl hbet hzt hneg
        omega
      · intro hlt
        have hlt0 : st.ht w ℓ < st.ht w t := by rw [← hhl]; exact lt_trans hlt hdrop
        have h2 := h6b hlt0
        by_contra h3
        push Not at h3
        have hzl : st'.con U z ℓ < 0 := by
          by_contra h'
          push Not at h'
          nlinarith [mul_nonneg hα.le h']
        have := con_le_two_of_reach hU hfr hψ hwψ hr' rfl hbet hAT hzl hlt
        omega

include hU hfr hψ hwψ in
/-- **The invariant (6)** holds at every configuration of the run in the middle of a sweep. -/
theorem inv6_of_reach {c : Cfg n} (hc : Reach U w c) :
    ∀ st t g, c = .sweep st t g → Inv6 U w st t g := by
  induction hc with
  | refl => intro st t g h; simp [initCfg] at h
  | @tail c c' hr hs ih =>
    intro st t g hc'
    obtain ⟨e, hs⟩ := hs
    cases hs with
    | stop => cases hc'
    | startFail => cases hc'
    | start st0 x y hch hne => cases hc'; exact inv6_start hU hfr hψ hwψ hr hch hne
    | complete => cases hc'
    | moveFail => cases hc'
    | moveNext st1 st2 t1 g1 hm => cases hc'; exact inv6_step hU hfr hψ hwψ hr (ih _ _ _ rfl) hm

include hU hfr hψ hwψ in
/-- Under (H) with `w = ψL`, no configuration of the run is `fail`. -/
theorem no_fail {c : Cfg n} (hc : Reach U w c) : c ≠ .fail := by
  induction hc with
  | refl => simp [initCfg]
  | @tail c c' hr hs ih =>
    obtain ⟨e, hs⟩ := hs
    cases hs with
    | stop => simp
    | start => simp
    | complete => simp
    | moveNext => simp
    | startFail st x y hch heq =>
      exact absurd heq (gap_of_reach hU hfr hψ hwψ hr rfl hch.x_ne hch.1.2).1
    | moveFail st t g hm =>
      exfalso
      have hI := inv6_of_reach hU hfr hψ hwψ hr st t g rfl
      rcases moveRes_cases hm with ⟨-, h1⟩ | ⟨hg, h1⟩
      · cases h1
      rcases h1 with ⟨hneg, -⟩ | ⟨-, h2⟩ | ⟨hc, ⟨hcr, -⟩ | ⟨st'', -, h2⟩⟩
      · -- a negative contact: impossible by (6)
        have := (hI _ (ahead_next hg)).1
        omega
      · cases h2
      · -- a failing crossing: impossible
        have hz : st.pos (st.slot (nbSlot (st.pos t) g)) = nbSlot (st.pos t) g := by simp
        have hadj := nbSlot_adj hg
        rw [← hz] at hadj
        rw [crossing_ok hU hfr hψ hwψ hr rfl (nb_ne hg) hadj hc] at hcr
        cases hcr
      · cases h2

include hU hfr hψ hwψ in
/-- The case `w = ψL` of Theorem 5.11. -/
theorem complete_pos : ¬ Fails U w ∧ ∃ W, Outputs U w W ∧ IsObtuse (Wᵀ * U * W) := by
  have hw := w_ne_zero hfr hψ hwψ
  have hnf : ¬ Fails U w := fun h => no_fail hU hfr hψ hwψ h rfl
  refine ⟨hnf, ?_⟩
  rcases terminates hU hw with ⟨W, hW⟩ | h
  · exact ⟨W, hW, (prop_5_4 hU hw hW).1⟩
  · exact absurd h hnf

include hU hfr hψ hwψ in
/-- **Proposition 5.12** (`prop:endpoint`), with `w = ψL` (the paper's normalization after (H)). The output
`W` satisfies `LW = P` for a permutation matrix `P` (`P_ia = [i = σ a]`), so `WᵀUW = PᵀEP` is the Euler
matrix of `E` with relabelled vertices. -/
theorem prop_5_12 {W : Mat n} (hW : Outputs U w W) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i a, (L * W) i a = if i = σ a then 1 else 0) ∧
      Wᵀ * U * W = relabel σ E := by
  have hw := w_ne_zero hfr hψ hwψ
  -- the last step is a stop from step 2
  obtain ⟨st, hrst, rfl⟩ : ∃ st, Reach U w (.choose st) ∧ W = outW st := by
    rcases Relation.ReflTransGen.cases_tail hW with h | ⟨c, hc, ⟨e, hs⟩⟩
    · cases h
    · cases hs with
      | stop st _ => exact ⟨st, hc, rfl⟩
  have hval := valid_of_reach hU hfr hψ hwψ hrst rfl
  have hF := famOf_reach hw hrst rfl
  have hgram := (descent_inv hU hF).1
  have hob := (prop_5_4 hU hw hW).1
  set P := colMat (famOf st)
  have hWP : outW st = P := outW_eq st
  rw [hWP] at hob ⊢
  set R := L * P
  have hVR : Pᵀ * U * P = Rᵀ * E * R := by
    obtain ⟨-, hUL, -⟩ := hfr
    rw [hUL]; simp only [R, transpose_mul, Matrix.mul_assoc]
  have hVu : IsUnitri (Pᵀ * U * P) := by rw [← gram_eq_mul]; exact hgram
  have hdP : IsUnit P.det := basis_of_unitri hU hgram
  have hdR : IsUnit R.det := by rw [det_mul]; exact (hfr.det_unit hU).mul hdP
  have hR0 : ∀ i a, 0 ≤ R i a := by
    intro i a
    have h := (hval (st.slot a)).2 i
    have e : R i a = (L *ᵥ st.v (st.slot a)) i := by
      simp only [R, P, mul_apply, mulVec, dotProduct, colMat, famOf, Matrix.of_apply]
    rw [e]; exact h
  obtain ⟨σ, hσ⟩ := perm_of_nonneg hfr.1.1 hVu hob hVR hdR hR0
  refine ⟨σ, hσ, ?_⟩
  rw [hVR]
  ext a b
  simp only [relabel, Matrix.submatrix_apply, mul_apply, transpose_apply, hσ]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite]

end H

/-- **Theorem 5.11** (`thm:complete`, completeness). Under (H) (and `U` upper unitriangular),
Algorithm 5.2 (the uninterrupted descent) does not fail; it outputs `W` with `WᵀUW` obtuse. Proof: the
invariant (6) (`inv6_of_reach`) excludes a negative contact at every move, the gap lemma and the nonvanishing
of heights of real roots exclude every other failure, and Theorem 5.8 gives termination. -/
theorem thm_5_11 {U : Mat n} {w : Vec n} (hU : IsUnitri U) (hH : HypH U w) :
    ¬ Fails U w ∧ ∃ W, Outputs U w W ∧ IsObtuse (Wᵀ * U * W) := by
  obtain ⟨E, L, ψ, hfr, hψ, hwψ | hwψ⟩ := hH
  · exact complete_pos hU hfr hψ hwψ
  · have hw' : ∀ j, (((-w) j : ℤ) : ℝ) = ev ψ (col L j) := fun j => by
      simp only [Pi.neg_apply, Int.cast_neg, hwψ j, neg_neg]
    obtain ⟨hnf, W, hW, hob⟩ := complete_pos hU hfr hψ hw'
    obtain ⟨-, -, -, hF, hO, hT⟩ := neg_w (U := U) (w := w)
    refine ⟨fun h => hnf (hF.2 h), -W, (hO (-W)).1 (by rw [neg_neg]; exact hW), ?_⟩
    rw [hT]; exact hob

/-- Proposition 5.12 for `w = -ψL`: then `LW = -P`, and still `WᵀUW = PᵀEP`. -/
theorem prop_5_12_neg {U E L : Mat n} {w : Vec n} {ψ : Fin n → ℝ} (hU : IsUnitri U)
    (hfr : IsFrame U E L) (hψ : ∀ i, 0 < ψ i) (hwψ : ∀ j, (w j : ℝ) = -ev ψ (col L j)) {W : Mat n}
    (hW : Outputs U w W) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i a, (L * W) i a = -(if i = σ a then 1 else 0)) ∧
      Wᵀ * U * W = relabel σ E := by
  have hw' : ∀ j, (((-w) j : ℤ) : ℝ) = ev ψ (col L j) := fun j => by
    simp only [Pi.neg_apply, Int.cast_neg, hwψ j, neg_neg]
  obtain ⟨-, -, -, -, hO, hT⟩ := neg_w (U := U) (w := w)
  have hW' : Outputs U (-w) (-W) := (hO W).2 hW
  obtain ⟨σ, hσ, hV⟩ := prop_5_12 hU hfr hψ hw' hW'
  refine ⟨σ, fun i a => ?_, by rw [← hT]; exact hV⟩
  have := hσ i a
  rw [Matrix.mul_neg, Matrix.neg_apply] at this
  rw [← this, neg_neg]

end QuiverMutation.Paper
