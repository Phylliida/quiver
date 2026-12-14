import QuiverMutation.DyadicDescent.GhostInv

/-!
# The ghost invariant along one step of a sweep (`DESCENT-PROOF.md` §3)

* `crossG_ghost`: the contact update of `cross` is the Gram matrix of the new ghost vectors
  `x ↦ p T x + q T y`, `y ↦ r T x + s T y`;
* `ginv_swap0`: exchanging two adjacent slots at contact `0` keeps `GInv`;
* `ginv_cross_core`: exchanging two adjacent slots at positive contact and applying `crossCore` keeps `GInv`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

/-- The new ghost vectors of a crossing. -/
def crossT (T : Fin n → Vec n) (x y : Fin n) (p q r s : ℤ) : Fin n → Vec n :=
  Function.update (Function.update T x (p • T x + q • T y)) y (r • T x + s • T y)

lemma crossT_x {T : Fin n → Vec n} {x y : Fin n} (hxy : x ≠ y) (p q r s : ℤ) :
    crossT T x y p q r s x = p • T x + q • T y := by
  simp [crossT, Function.update_of_ne hxy]

lemma crossT_y (T : Fin n → Vec n) (x y : Fin n) (p q r s : ℤ) :
    crossT T x y p q r s y = r • T x + s • T y := by
  simp [crossT]

lemma crossT_o (T : Fin n → Vec n) {x y u : Fin n} (hx : u ≠ x) (hy : u ≠ y) (p q r s : ℤ) :
    crossT T x y p q r s u = T u := by
  simp [crossT, Function.update_of_ne hx, Function.update_of_ne hy]

/-- **The contact update is bilinearity.** -/
theorem crossG_ghost {U : Mat n} {G : Fin n → Fin n → ℤ} {T : Fin n → Vec n}
    (hG : ∀ i j, G i j = bil (U + Uᵀ) (T i) (T j)) (hd : ∀ l, bil (U + Uᵀ) (T l) (T l) = 2)
    {x y : Fin n} (hxy : x ≠ y) {p q r s ct a b : ℤ} (hco : crossCoeffs a b (G x y) = (p, q, r, s, ct)) :
    ∀ u v, crossG G x y p q r s ct u v =
      bil (U + Uᵀ) (crossT T x y p q r s u) (crossT T x y p q r s v) := by
  obtain ⟨E1, E2, E3, E5, -, -⟩ := cross_identities hco
  set c := G x y
  have hc : bil (U + Uᵀ) (T x) (T y) = c := (hG x y).symm
  have hc' : bil (U + Uᵀ) (T y) (T x) = c := by rw [bilS_comm]; exact hc
  have hxx := hd x
  have hyy := hd y
  have Tx := crossT_x (T := T) hxy p q r s
  have Ty := crossT_y T x y p q r s
  intro u v
  unfold crossG
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1
    by_cases hux : u = x
    · subst hux
      rw [Tx, bil_lin2l, bil_lin2r, bil_lin2r, hxx, hyy, hc, hc', hG, hxx]
      linear_combination (-2) * E3
    by_cases huy : u = y
    · subst huy
      rw [Ty, bil_lin2l, bil_lin2r, bil_lin2r, hxx, hyy, hc, hc', hG, hyy]
      linear_combination (-2) * E2
    · rw [crossT_o T hux huy, hG]
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Tx, Ty, bil_lin2l, bil_lin2r, bil_lin2r, hxx, hyy, hc, hc']
      linear_combination (-1) * E5
    · rw [Tx, Ty, bil_lin2l, bil_lin2r, bil_lin2r, hxx, hyy, hc, hc']
      linear_combination (-1) * E5
  · subst h3
    have hvy : v ≠ y := fun h => h2 (Or.inl ⟨rfl, h⟩)
    have hvx : v ≠ u := fun h => h1 h.symm
    rw [Tx, crossT_o T hvx hvy, bil_lin2l, hG, hG]
  · subst h4
    have hvx : v ≠ x := fun h => h2 (Or.inr ⟨rfl, h⟩)
    have hvy : v ≠ u := fun h => h1 h.symm
    rw [Ty, crossT_o T hvx hvy, bil_lin2l, hG, hG]
  · subst h5
    rw [Tx, crossT_o T h3 (fun h => h2 (Or.inr ⟨h, rfl⟩)), bil_lin2r, hG, hG, bilS_comm U (T v),
      bilS_comm U (T y)]
  · subst h6
    rw [Ty, crossT_o T h3 h4, bil_lin2r, hG, hG, bilS_comm U (T x), bilS_comm U (T v)]
  · rw [crossT_o T h3 h4, crossT_o T h5 h6, hG]

/-! ### Slot exchange at contact zero -/

lemma swap_slotF (st : FState n) (T : Fin n → Vec n) (lo hi : Fin n) (a : Fin n) :
    slotF { st with order := (Equiv.swap lo hi).trans st.order } T a = slotF st T (Equiv.swap lo hi a) := rfl

/-- The Euler form between the two slots of an adjacent pair: `χ(F lo, F hi) = G`, `χ(F hi, F lo) = 0`. -/
lemma GInv.pair_chi {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n} (hI : GInv U w st T)
    {lo hi : Fin n} (hlh : hi.val = lo.val + 1) :
    bil U (slotF st T hi) (slotF st T lo) = 0 ∧
      bil U (slotF st T lo) (slotF st T hi) = st.G (st.order lo) (st.order hi) := by
  have h0 : bil U (slotF st T hi) (slotF st T lo) = 0 := by
    have := hI.tri.lower hi lo (show lo.val < hi.val by omega)
    simpa [gramM] using this
  refine ⟨h0, ?_⟩
  rw [hI.G, bil_add_symm]
  simp only [slotF] at h0 ⊢
  rw [h0, add_zero]

theorem ginv_swap0 {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n} (hI : GInv U w st T)
    {lo hi : Fin n} (hlh : hi.val = lo.val + 1) (h0 : st.G (st.order lo) (st.order hi) = 0) :
    GInv U w { st with order := (Equiv.swap lo hi).trans st.order } T := by
  have hne : lo ≠ hi := fun h => by rw [h] at hlh; omega
  obtain ⟨hz, hc⟩ := hI.pair_chi hlh
  rw [h0] at hc
  have hd : ∀ a, bil U (slotF st T a) (slotF st T a) = 1 := fun a => hI.chi_self _
  set F := slotF st T
  set F' := slotF { st with order := (Equiv.swap lo hi).trans st.order } T
  have hF'lo : F' lo = F hi := by simp [F', F, swap_slotF]
  have hF'hi : F' hi = F lo := by simp [F', F, swap_slotF]
  have hout : ∀ a, a ≠ lo → a ≠ hi → F' a = F a := fun a h1 h2 => by
    simp [F', F, swap_slotF, Equiv.swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨htri, hframe⟩ := slot_pair_step hlh hI.tri hI.frame hout
    (m1 := 0) (m2 := 1) (m3 := 1) (m4 := 0) (by rw [hF'lo, zero_smul, one_smul, zero_add])
    (by rw [hF'hi, one_smul, zero_smul, add_zero])
    (by rw [hF'lo]; exact hd hi) (by rw [hF'hi]; exact hd lo) (by rw [hF'lo, hF'hi]; exact hc)
    (nlo := simple hi) (nhi := simple lo) (by rw [colMat_mulVec_simple, hF'hi])
    (by rw [colMat_mulVec_simple, hF'lo]) (.simple hi) (.simple lo)
  exact ⟨hI.G, hI.h, hI.e, htri, hframe⟩

/-! ### Slot exchange followed by a crossing -/

/-- **One crossing keeps the ghost invariant.** The slots `lo, hi = lo + 1` hold the labels `x, y` (the
shorter and the taller, in either order) before the exchange; afterwards `crossCore` has replaced their
vectors. -/
theorem ginv_cross_core {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n}
    (hI : GInv U w st T) {lo hi : Fin n} (hlh : hi.val = lo.val + 1) {x y : Fin n}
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
    GInv U w st2 (crossT T x y p q r s) := by
  have hne : lo ≠ hi := fun h => by rw [h] at hlh; omega
  have hxy' : x ≠ y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hne (st.order.injective h)
    · exact fun h => hne (st.order.injective h).symm
  obtain ⟨E1, E2, E3, -, ED, E6⟩ := cross_identities hco
  set T2 := crossT T x y p q r s
  have Tx : T2 x = p • T x + q • T y := crossT_x hxy' p q r s
  have Ty : T2 y = r • T x + s • T y := crossT_y T x y p q r s
  have To : ∀ u, u ≠ x → u ≠ y → T2 u = T u := fun u h1 h2 => crossT_o T h1 h2 p q r s
  -- label-level facts
  have hGl : ∀ u v, st2.G u v = bil (U + Uᵀ) (T2 u) (T2 v) := by
    rw [hG]; exact crossG_ghost hI.G hI.S_self hxy' hco
  have hhl : ∀ i, st2.h i = w ⬝ᵥ T2 i := by
    intro i; rw [hh]
    by_cases hiy : i = y
    · subst hiy; rw [Function.update_self, Ty, dotProduct_add, dotProduct_smul, dotProduct_smul,
        hI.h, hI.h]; rfl
    by_cases hix : i = x
    · subst hix; rw [Function.update_of_ne hiy, Function.update_self, Tx, dotProduct_add,
        dotProduct_smul, dotProduct_smul, hI.h, hI.h]; rfl
    · rw [Function.update_of_ne hiy, Function.update_of_ne hix, To i hix hiy, hI.h]
  have hel : ∀ i, 0 ≤ st2.e i ∧ st2.e i < st2.h i := by
    intro i; rw [he, hh]
    have h0x := (hI.e x).1
    have h0y := (hI.e y).1
    by_cases hiy : i = y
    · subst hiy; simp only [Function.update_self]; exact ⟨by positivity, hy⟩
    by_cases hix : i = x
    · subst hix; simp only [Function.update_of_ne hiy, Function.update_self]; exact ⟨by positivity, hx⟩
    · simp only [Function.update_of_ne hiy, Function.update_of_ne hix]; exact hI.e i
  -- slot-level facts
  set F := slotF st T
  set F' := slotF st2 T2
  have hF' : ∀ a, F' a = T2 (st.order (Equiv.swap lo hi a)) := fun a => by
    simp only [F', slotF, ho]; rfl
  obtain ⟨hz, hcF⟩ := hI.pair_chi hlh
  have hd : ∀ a, bil U (F a) (F a) = 1 := fun a => hI.chi_self _
  have hout : ∀ a, a ≠ lo → a ≠ hi → F' a = F a := by
    intro a h1 h2
    rw [hF', Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hax : st.order a ≠ x := by
      rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact fun h => by
        first | exact h1 (st.order.injective h) | exact h2 (st.order.injective h)
    have hay : st.order a ≠ y := by
      rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact fun h => by
        first | exact h1 (st.order.injective h) | exact h2 (st.order.injective h)
    exact To _ hax hay
  have hS' := fun h => cartanLike_slot (U := U) (F := F') h
  have hDD : (p * s - q * r) * (p * s - q * r) = 1 := ED
  have ha0 : 0 ≤ st.h x := le_of_lt (lt_of_le_of_lt (hI.e x).1 (hI.e x).2)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case A: the shorter label is on the left
    have hc : bil U (F lo) (F hi) = st.G (st.order lo) (st.order hi) := hcF
    have hlo : F' lo = r • F lo + s • F hi := by
      rw [hF', Equiv.swap_apply_left, Ty]; rfl
    have hhi : F' hi = p • F lo + q • F hi := by
      rw [hF', Equiv.swap_apply_right, Tx]; rfl
    have c11 : bil U (F' lo) (F' lo) = 1 := by
      rw [hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E2
    have c22 : bil U (F' hi) (F' hi) = 1 := by
      rw [hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E3
    have c21 : bil U (F' hi) (F' lo) = 0 := by
      rw [hhi, hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E1
    have c12 : bil U (F' lo) (F' hi) = ct := by
      rw [hlo, hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E6
    have htri' := pair_update_unitri hlh hI.tri hout hlo hhi c11 c22 c21
    have hSlh : ((colMat F')ᵀ * (U + Uᵀ) * colMat F') lo hi = ct := by
      rw [transpose_colMat_mul_mul_apply, bil_add_symm, c12, c21, add_zero]
    obtain ⟨r1, r2⟩ := pair_roots (hS' htri') hne ha0 hab hco hSlh
    obtain ⟨htri2, hframe2⟩ := slot_pair_step hlh hI.tri hI.frame hout hlo hhi c11 c22 c21
      (nlo := (p * s - q * r) • ((-q) • simple lo + s • simple hi))
      (nhi := (p * s - q * r) • (p • simple lo + (-r) • simple hi))
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F lo i) * hDD)
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F hi i) * hDD)
      r1 r2
    exact ⟨hGl, hhl, hel, htri2, hframe2⟩
  · -- Case B: the shorter label is on the right
    have hc : bil U (F lo) (F hi) = st.G (st.order hi) (st.order lo) := by
      rw [hcF, hI.G, hI.G, bilS_comm]
    have hlo : F' lo = q • F lo + p • F hi := by
      rw [hF', Equiv.swap_apply_left, Tx, add_comm]; rfl
    have hhi : F' hi = s • F lo + r • F hi := by
      rw [hF', Equiv.swap_apply_right, Ty, add_comm]; rfl
    have c11 : bil U (F' lo) (F' lo) = 1 := by
      rw [hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E3
    have c22 : bil U (F' hi) (F' hi) = 1 := by
      rw [hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E2
    have c21 : bil U (F' hi) (F' lo) = 0 := by
      rw [hhi, hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E1
    have c12 : bil U (F' lo) (F' hi) = ct := by
      rw [hlo, hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E6
    have htri' := pair_update_unitri hlh hI.tri hout hlo hhi c11 c22 c21
    have hShl : ((colMat F')ᵀ * (U + Uᵀ) * colMat F') hi lo = ct := by
      rw [transpose_colMat_mul_mul_apply, bil_add_symm, c12, c21, zero_add]
    obtain ⟨r1, r2⟩ := pair_roots (hS' htri') (Ne.symm hne) ha0 hab hco hShl
    obtain ⟨htri2, hframe2⟩ := slot_pair_step hlh hI.tri hI.frame hout hlo hhi c11 c22 c21
      (nlo := (p * s - q * r) • (p • simple hi + (-r) • simple lo))
      (nhi := (p * s - q * r) • ((-q) • simple hi + s • simple lo))
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F lo i) * hDD)
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F hi i) * hDD)
      r2 r1
    exact ⟨hGl, hhl, hel, htri2, hframe2⟩

end QuiverMutation.DyadicDescent
