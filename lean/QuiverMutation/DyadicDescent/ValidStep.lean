import QuiverMutation.DyadicDescent.Valid

/-!
# One step on a valid frame (`DESCENT-PROOF.md` §5.2, Lemma 5.6)

* `vinv_swap0`, `vinv_cross_core`: the valid invariant survives a slot exchange and a crossing;
* `VInv.indep`, `VInv.gap` (strict gap for the true heights), `VInv.heights_ne`;
* `shorterD_valid`: on a valid frame `shorter` never raises `Obstruction` (the equal-rows branch needs the
  radical hypothesis, the gap branch the strict gap), and with all `e = 0` it never raises at all;
* `crossCore_valid0`: with all `e = 0` the crossing never raises `MorePrecision`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ} {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}

lemma vinv_swap0 {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T) {lo hi : Fin n}
    (hlh : hi.val = lo.val + 1) (h0 : st.G (st.order lo) (st.order hi) = 0) :
    VInv w C { st with order := (Equiv.swap lo hi).trans st.order } T :=
  ⟨ginv_swap0 hV.g hlh h0, hV.root, hV.pos, hV.err⟩

/-- The integer heights after a crossing are `≥ 0` (every input with `0 ≤ a < b`). -/
lemma cross_nonneg {a b c p q r s ct : ℤ} (ha : 0 ≤ a) (hab : a < b)
    (hco : crossCoeffs a b c = (p, q, r, s, ct)) : 0 ≤ p * a + q * b ∧ 0 ≤ r * a + s * b := by
  unfold crossCoeffs at hco
  split_ifs at hco with hd hη
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    obtain ⟨h1, h2⟩ := div_heights hab (a / (b - a)) rfl
    have hm0 : 0 ≤ a % (b - a) := Int.emod_nonneg _ (by omega)
    have hm1 : a % (b - a) < b - a := Int.emod_lt_of_pos _ (by omega)
    rw [h1, h2]; omega
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    constructor <;> nlinarith
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    constructor <;> nlinarith

/-- The new vectors of a crossing are real roots of `cartan Q0` (in `Q0` coordinates). -/
theorem cross_new_roots {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T) {x y : Fin n}
    (ha : 0 ≤ st.h x) (hab : st.h x < st.h y) {p q r s ct : ℤ}
    (hco : crossCoeffs (st.h x) (st.h y) (st.G x y) = (p, q, r, s, ct)) :
    IsRealRoot (cartan C.Q0) (C.L0 *ᵥ (p • T x + q • T y)) ∧
      IsRealRoot (cartan C.Q0) (C.L0 *ᵥ (r • T x + s • T y)) := by
  have hS := isCartanLike_cartan C.skew
  set u := C.L0 *ᵥ T x
  set v := C.L0 *ᵥ T y
  have hu : IsRealRoot (cartan C.Q0) u := hV.root x
  have hv : IsRealRoot (cartan C.Q0) v := hV.root y
  have hc : bil (cartan C.Q0) u v = st.G x y := by rw [hV.g.G, C.bilS]
  have e1 : ∀ α β : ℤ, C.L0 *ᵥ (α • T x + β • T y) = α • u + β • v := fun α β => by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [e1, e1]
  unfold crossCoeffs at hco
  split_ifs at hco with hd hη
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    have hk : 0 ≤ st.h x / (st.h y - st.h x) := Int.ediv_nonneg ha (by omega)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = st.h x / (st.h y - st.h x) :=
      ⟨_, Int.toNat_of_nonneg hk⟩
    rw [hd.1] at hc
    obtain ⟨r1, r2⟩ := kron_string hS hu hv hc m
    rw [← hm]
    constructor
    · convert r1 using 1; ext i; simp; ring
    · convert r2.neg hS using 1; ext i; simp; ring
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    constructor
    · convert hu using 1; ext i; simp
    · have := realRoot_reflect hS hu hv
      rw [reflMat_mulVec, hc] at this
      convert this using 1; ext i; simp; ring
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    constructor
    · convert hu using 1; ext i; simp
    · have := (realRoot_reflect hS hu hv).neg hS
      rw [reflMat_mulVec, hc] at this
      convert this using 1; ext i; simp; ring

/-- **One crossing keeps the valid invariant.** -/
theorem vinv_cross_core (hU : IsUnitri U) {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T)
    {lo hi : Fin n} (hlh : hi.val = lo.val + 1) {x y : Fin n}
    (hxy : (x = st.order lo ∧ y = st.order hi) ∨ (x = st.order hi ∧ y = st.order lo))
    (hab : st.h x < st.h y)
    {p q r s ct : ℤ} (hco : crossCoeffs (st.h x) (st.h y) (st.G x y) = (p, q, r, s, ct))
    (hx : |p| * st.e x + |q| * st.e y < p * st.h x + q * st.h y)
    (hy : |r| * st.e x + |s| * st.e y < r * st.h x + s * st.h y)
    {st2 : FState n} (ho : st2.order = (Equiv.swap lo hi).trans st.order)
    (hh : st2.h = Function.update (Function.update st.h x (p * st.h x + q * st.h y)) y
      (r * st.h x + s * st.h y))
    (he : st2.e = Function.update (Function.update st.e x (|p| * st.e x + |q| * st.e y)) y
      (|r| * st.e x + |s| * st.e y))
    (hG : st2.G = crossG st.G x y p q r s ct) :
    VInv w C st2 (crossT T x y p q r s) := by
  have hne : lo ≠ hi := fun h => by rw [h] at hlh; omega
  have hxy' : x ≠ y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hne (st.order.injective h)
    · exact fun h => hne (st.order.injective h).symm
  have hg := ginv_cross_core hV.g hlh hxy hab hco hx hy ho hh he hG
  have ha0 : 0 ≤ st.h x := le_of_lt (lt_of_le_of_lt (hV.g.e x).1 (hV.g.e x).2)
  obtain ⟨rx, ry⟩ := cross_new_roots hV ha0 hab hco
  have Tx := crossT_x (T := T) hxy' p q r s
  have Ty := crossT_y T x y p q r s
  have hroot : ∀ l, IsRealRoot (cartan C.Q0) (C.L0 *ᵥ crossT T x y p q r s l) := by
    intro l
    by_cases hly : l = y
    · subst hly; rw [Ty]; exact ry
    by_cases hlx : l = x
    · subst hlx; rw [Tx]; exact rx
    · rw [crossT_o T hlx hly]; exact hV.root l
  have hex := hV.err x
  have hey := hV.err y
  have hev : ∀ α β : ℤ, ev φ (α • T x + β • T y) = α * ev φ (T x) + β * ev φ (T y) := fun α β => by
    rw [ev_add, ev_smul, ev_smul]
  have herr : ∀ l, |(st2.h l : ℝ) - ev φ (crossT T x y p q r s l)| ≤ st2.e l := by
    intro l
    rw [hh, he]
    by_cases hly : l = y
    · subst hly
      simp only [Function.update_self]
      rw [Ty, hev]; push_cast
      calc |(r : ℝ) * st.h x + s * st.h l - (r * ev φ (T x) + s * ev φ (T l))|
          = |(r : ℝ) * (st.h x - ev φ (T x)) + s * (st.h l - ev φ (T l))| := by ring_nf
        _ ≤ |(r : ℝ)| * |(st.h x : ℝ) - ev φ (T x)| + |(s : ℝ)| * |(st.h l : ℝ) - ev φ (T l)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |(r : ℝ)| * st.e x + |(s : ℝ)| * st.e l := by gcongr
    by_cases hlx : l = x
    · subst hlx
      simp only [Function.update_of_ne hly, Function.update_self]
      rw [Tx, hev]; push_cast
      calc |(p : ℝ) * st.h l + q * st.h y - (p * ev φ (T l) + q * ev φ (T y))|
          = |(p : ℝ) * (st.h l - ev φ (T l)) + q * (st.h y - ev φ (T y))| := by ring_nf
        _ ≤ |(p : ℝ)| * |(st.h l : ℝ) - ev φ (T l)| + |(q : ℝ)| * |(st.h y : ℝ) - ev φ (T y)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |(p : ℝ)| * st.e l + |(q : ℝ)| * st.e y := by gcongr
    · simp only [Function.update_of_ne hly, Function.update_of_ne hlx]
      rw [crossT_o T hlx hly]; exact hV.err l
  refine ⟨hg, hroot, fun l => ?_, herr⟩
  apply C.ev_pos_iff hU (hroot l)
  have h1 := herr l
  have h2 : (st2.e l : ℝ) < st2.h l := by exact_mod_cast (hg.e l).2
  rw [abs_le] at h1
  linarith [h1.2]

/-! ### Gap, heights and rows on a valid frame -/

section Shorter

variable (hU : IsUnitri U) {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T)
include hU hV

lemma VInv.slot (l : Fin n) : ST.colMat (slotF st T) *ᵥ simple (st.order.symm l) = T l := by
  rw [ST.colMat_mulVec_simple]; simp [slotF]

lemma VInv.indep {x y : Fin n} (hxy : x ≠ y) :
    ∀ a b : ℤ, a • (C.L0 *ᵥ T y) + b • (C.L0 *ᵥ T x) = 0 → b = 0 := by
  intro a b h
  obtain ⟨Lm, hLm, -⟩ := hV.g.frame
  have hLm' : Lm * ST.colMat (slotF st T) = 1 := mul_eq_one_comm.1 hLm
  have hinv : C.L0⁻¹ * C.L0 = 1 := nonsing_inv_mul _ (C.det_unit hU)
  have h1 : a • T y + b • T x = 0 := by
    have : C.L0 *ᵥ (a • T y + b • T x) = 0 := by rw [mulVec_add, mulVec_smul, mulVec_smul]; exact h
    have := congrArg (C.L0⁻¹ *ᵥ ·) this
    simpa [mulVec_mulVec, hinv] using this
  rw [← hV.slot hU, ← hV.slot hU (l := x)] at h1
  have h2 := congrArg (Lm *ᵥ ·) h1
  simp only [mulVec_add, mulVec_smul, mulVec_mulVec, hLm', one_mulVec, mulVec_zero] at h2
  have h3 := congrFun h2 (st.order.symm x)
  have hne : st.order.symm y ≠ st.order.symm x := fun h => hxy (st.order.symm.injective h).symm
  simpa [simple, Pi.single_apply, hne] using h3

lemma VInv.gap {x y : Fin n} (hxy : x ≠ y) (hc : 0 < st.G x y) :
    (st.G x y : ℝ) * ev φ (T x) * ev φ (T y) < ev φ (T x) ^ 2 + ev φ (T y) ^ 2 := by
  have hb : bil (cartan C.Q0) (C.L0 *ᵥ T x) (C.L0 *ᵥ T y) = st.G x y := by rw [hV.g.G, C.bilS]
  have := strict_gap C.skew (hV.root x) (hV.root y) C.ψ_pos
    (by rw [← C.ev_eq hU]; exact (hV.true_pos x).2.2) (by rw [← C.ev_eq hU]; exact (hV.true_pos y).2.2)
    (by rw [hb]; exact hc) (hV.indep hU hxy)
  rw [hb, ← C.ev_eq hU, ← C.ev_eq hU] at this
  exact this

lemma VInv.heights_ne {x y : Fin n} (hxy : x ≠ y) (hc : 0 < st.G x y) : ev φ (T x) ≠ ev φ (T y) := by
  intro hAB
  by_cases h1 : st.G x y = 1
  · have hS := isCartanLike_cartan C.skew
    have hr := realRoot_reflect hS (hV.root x) (hV.root y)
    have hb : bil (cartan C.Q0) (C.L0 *ᵥ T x) (C.L0 *ᵥ T y) = 1 := by rw [hV.g.G, C.bilS] at h1; exact h1
    rw [reflMat_mulVec, hb, one_smul, ← mulVec_sub] at hr
    have := C.ev_ne_zero hU hr
    rw [sub_eq_add_neg, ev_add, ev_neg, hAB] at this
    exact this (by ring)
  · have hg := hV.gap hU hxy hc
    rw [hAB] at hg
    have hpos := (hV.true_pos y).2.2
    have hc2 : (2 : ℝ) ≤ st.G x y := by exact_mod_cast (show 2 ≤ st.G x y by omega)
    nlinarith [mul_pos hpos hpos]

lemma VInv.rows_ne (hrad : ∀ v : Vec n, (U + Uᵀ) *ᵥ v = 0 → ev φ v = 0) {x y : Fin n} (hxy : x ≠ y)
    (hc : 0 < st.G x y) : ¬ ∀ z, st.G x z = st.G y z := by
  intro hrows
  apply hV.heights_ne hU hxy hc
  obtain ⟨Lm, hLm, -⟩ := hV.g.frame
  set P := ST.colMat (slotF st T)
  have hd : (U + Uᵀ) *ᵥ (T x - T y) = 0 := by
    ext i
    have he : simple i = P *ᵥ (Lm *ᵥ simple i) := by rw [mulVec_mulVec, hLm, one_mulVec]
    rw [← bil_simple_left, he, ← hV.slot hU x, ← hV.slot hU y, ← mulVec_sub, bil_mulVec_mulVec]
    simp only [bil, Pi.zero_apply]
    rw [show (Pᵀ * (U + Uᵀ) * P) *ᵥ (simple (st.order.symm x) - simple (st.order.symm y)) = 0 by
      ext a
      rw [mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      simp only [mulVec, dotProduct, simple, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [ST.transpose_colMat_mul_mul_apply, ST.transpose_colMat_mul_mul_apply]
      simp only [slotF, Equiv.apply_symm_apply]
      rw [← hV.g.G, ← hV.g.G, hV.g.G_symm, hrows, hV.g.G_symm]]
    simp
  have := hrad _ hd
  rw [sub_eq_add_neg, ev_add, ev_neg] at this
  linarith

end Shorter

/-- With all error bounds `0`, the integer heights are the true heights. -/
lemma VInv.exact {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T) (h0 : ∀ l, st.e l = 0)
    (l : Fin n) : (st.h l : ℝ) = ev φ (T l) := by
  have := hV.err l
  rw [h0 l] at this
  simp only [Int.cast_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- **`shorter` on a valid frame** (Lemma 5.6). -/
theorem shorterD_valid (hU : IsUnitri U) {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T)
    (hrad : (∃ l, st.e l ≠ 0) → ∀ v : Vec n, (U + Uᵀ) *ᵥ v = 0 → ev φ v = 0) {i j : Fin n}
    (hij : i ≠ j) (hc : 0 < st.G i j) :
    shorterD st i j ≠ .error .obstruct ∧ ((∀ l, st.e l = 0) → ∃ x y, shorterD st i j = .ok (x, y)) := by
  -- the shorter/taller labels
  set x := if st.h j < st.h i then j else i with hxdef
  set y := if st.h j < st.h i then i else j with hydef
  have hxy : x ≠ y := by simp only [hxdef, hydef]; split_ifs <;> [exact hij.symm; exact hij]
  have hcxy : 0 < st.G x y := by
    simp only [hxdef, hydef]; split_ifs
    · rw [hV.g.G_symm]; exact hc
    · exact hc
  have hle : st.h x ≤ st.h y := by simp only [hxdef, hydef]; split_ifs with h <;> omega
  have hsh : shorterD st i j = if st.h y - st.h x ≤ st.e x + st.e y then
      (if st.e x ≠ 0 ∧ (∀ z, st.G x z = st.G y z) then .error .obstruct else .error .more)
      else if st.h x * st.h x + st.h y * st.h y ≤ st.G x y * st.h x * st.h y then
        (if (st.h x + st.e x) ^ 2 + (st.h y + st.e y) ^ 2 ≤
          st.G x y * (st.h x - st.e x) * (st.h y - st.e y) then .error .obstruct else .error .more)
      else .ok (x, y) := rfl
  have hgap := hV.gap hU hxy hcxy
  have hA := hV.true_pos x
  have hB := hV.true_pos y
  have hex := (hV.g.e x)
  have hey := (hV.g.e y)
  rw [hsh]
  constructor
  · split_ifs with h1 h2 h3 h4
    · exact fun _ => hV.rows_ne hU (hrad ⟨x, h2.1⟩) hxy hcxy h2.2
    · simp
    · intro _
      -- a certified violation contradicts the strict gap
      have hcR : (0 : ℝ) < st.G x y := by exact_mod_cast hcxy
      have h4' : ((st.h x : ℝ) + st.e x) ^ 2 + ((st.h y : ℝ) + st.e y) ^ 2 ≤
          (st.G x y : ℝ) * (st.h x - st.e x) * (st.h y - st.e y) := by exact_mod_cast h4
      set A := ev φ (T x)
      set B := ev φ (T y)
      have hxe : (0 : ℝ) < (st.h x : ℝ) - st.e x := by
        have : (st.e x : ℝ) < st.h x := by exact_mod_cast hex.2
        linarith
      have hye : (0 : ℝ) < (st.h y : ℝ) - st.e y := by
        have : (st.e y : ℝ) < st.h y := by exact_mod_cast hey.2
        linarith
      have hA2 : A ^ 2 ≤ ((st.h x : ℝ) + st.e x) ^ 2 := by nlinarith [hA.1, hA.2.1, hA.2.2]
      have hB2 : B ^ 2 ≤ ((st.h y : ℝ) + st.e y) ^ 2 := by nlinarith [hB.1, hB.2.1, hB.2.2]
      have hAB : ((st.h x : ℝ) - st.e x) * ((st.h y : ℝ) - st.e y) ≤ A * B :=
        mul_le_mul hA.1 hB.1 (le_of_lt hye) (le_of_lt hA.2.2)
      nlinarith [mul_le_mul_of_nonneg_left hAB (le_of_lt hcR)]
    · simp
    · simp
  · intro h0
    have hexact := hV.exact h0
    split_ifs with h1 h2 h3 h4
    · exact absurd h2.1 (by rw [h0 x]; simp)
    · exfalso
      rw [h0 x, h0 y] at h1
      have heq : st.h x = st.h y := by omega
      apply hV.heights_ne hU hxy hcxy
      rw [← hexact, ← hexact, heq]
    · exfalso
      rw [h0 x, h0 y] at h4
      simp only [add_zero, sub_zero] at h4
      have h4' : ((st.h x : ℝ)) ^ 2 + (st.h y : ℝ) ^ 2 ≤ (st.G x y : ℝ) * st.h x * st.h y := by
        exact_mod_cast h4
      rw [hexact, hexact] at h4'
      linarith
    · exfalso
      rw [h0 x, h0 y] at h4
      simp only [add_zero, sub_zero] at h4
      exact h4 (by nlinarith)
    · exact ⟨x, y, rfl⟩

/-- **The crossing on an exact valid frame never raises.** -/
theorem crossCore_valid0 (hU : IsUnitri U) {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T)
    (h0 : ∀ l, st.e l = 0) {x y : Fin n} (hab : st.h x < st.h y) :
    ∃ res, crossCore st x y = .ok res := by
  have hexact := hV.exact h0
  have ha0 : 0 ≤ st.h x := le_of_lt (lt_of_le_of_lt (hV.g.e x).1 (hV.g.e x).2)
  unfold crossCore
  generalize hco : crossCoeffs (st.h x) (st.h y) (st.G x y) = tup
  obtain ⟨p, q, r, s, ct⟩ := tup
  simp only
  obtain ⟨n1, n2⟩ := cross_nonneg ha0 hab hco
  obtain ⟨r1, r2⟩ := cross_new_roots hV ha0 hab hco
  have hne1 := C.ev_ne_zero hU r1
  have hne2 := C.ev_ne_zero hU r2
  rw [ev_add, ev_smul, ev_smul, ← hexact, ← hexact] at hne1 hne2
  have p1 : 0 < p * st.h x + q * st.h y := by
    rcases lt_or_eq_of_le n1 with h | h
    · exact h
    · exfalso; apply hne1; rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← h]; simp
  have p2 : 0 < r * st.h x + s * st.h y := by
    rcases lt_or_eq_of_le n2 with h | h
    · exact h
    · exfalso; apply hne2; rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← h]; simp
  rw [h0 x, h0 y]
  simp only [mul_zero, add_zero]
  rw [if_neg (by omega)]
  exact ⟨_, rfl⟩

end QuiverMutation.DyadicDescent
