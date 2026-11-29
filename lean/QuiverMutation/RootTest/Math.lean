import QuiverMutation.Checker
import QuiverMutation.UGPattern

/-!
# The mathematics of the fast real-root test

`A = cartan B` for a skew `B`, `(x, y) = bil A x y`, `ε = 1/1000`. For a nonnegative `x`, the *small set* is
`T = {i : x_i > 0, −1000 (A x)_i ≤ x_i}` (pairing at least `−ε x_i`).

* `psdOn_of_small` (**gap lemma**): `A` is positive semidefinite on every set of coordinates where `x > 0` and the
  pairing is at least `−x_i/1000` (pattern lemma, witnesses `≤ 231 < 1000`).
* `realRoot_of_psd_conn` (**terminal acceptance**): on a connected set `D` on which `A` is positive semidefinite,
  every nonnegative norm-`2` vector supported in `D` is a real root.
* `root_split`, `conn_of_root`: the support of a nonnegative real root is connected.
* `progress`: after a complete fold of `T` (pairings `≤ 0` on `T`), some coordinate drops by the factor
  `2000/2001`.
* `psi`, `Psi`: the potential `Σ ψ(x_i)`, `ψ(t) = min {k : t·2000^k < 2001^k} ≤ 2000·size t + 1`.
-/

namespace QuiverMutation

namespace RootTest

open Matrix

variable {n : ℕ}

/-! ### Basics -/

lemma Q_eq_bil (A : Mat n) (x y : Vec n) : UGFinite.Q A x y = bil A x y := by
  simp only [UGFinite.Q, bil, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma cartan_diag (B : Mat n) (i : Fin n) : cartan B i i = 2 := by simp [cartan]

lemma cartan_off_le (B : Mat n) {i j : Fin n} (h : i ≠ j) : cartan B i j ≤ 0 := by
  simp only [cartan, if_neg h]; exact neg_nonpos.2 (abs_nonneg _)

lemma cartan_off (B : Mat n) {i j : Fin n} (h : i ≠ j) : cartan B i j = -|B i j| := by
  simp only [cartan, if_neg h]

lemma gcm_cartan {B : Mat n} (hB : IsSkew B) : UGFinite.GCM (cartan B) :=
  ⟨cartan_diag B, fun _ _ h => cartan_off_le B h, fun i j => (isCartanLike_cartan hB).symm j i⟩

lemma mulVec_eq (A : Mat n) (x : Vec n) (i : Fin n) : (A *ᵥ x) i = ∑ j, A i j * x j := rfl

lemma bil_eq (A : Mat n) (x y : Vec n) : bil A x y = ∑ i, x i * (A *ᵥ y) i := rfl

lemma bil_simple_right {A : Mat n} (hS : IsCartanLike A) (x : Vec n) (i : Fin n) :
    bil A x (simple i) = (A *ᵥ x) i := by
  rw [bil_comm hS, bil_simple_left]

lemma reflSimple_apply (A : Mat n) (i : Fin n) (x : Vec n) (j : Fin n) :
    (reflMat A (simple i) *ᵥ x) j = x j - (A *ᵥ x) i * simple i j := by
  rw [reflMat_mulVec, bil_simple_left]; simp

lemma simple_apply_self (i : Fin n) : simple i i = (1 : ℤ) := by simp [simple]

lemma simple_apply_ne {i j : Fin n} (h : j ≠ i) : simple i j = (0 : ℤ) := by simp [simple, h]

/-- The pairing of a nonnegative vector with `e_i` is `≤ 0` where the vector vanishes. -/
lemma pair_nonpos_of_zero (B : Mat n) {x : Vec n} (hx : Nonneg x) {i : Fin n} (hi : x i = 0) :
    (cartan B *ᵥ x) i ≤ 0 := by
  rw [mulVec_eq]
  refine Finset.sum_nonpos fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [hi, mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (cartan_off_le B hij) (hx j)

lemma psd_bil {A : Mat n} {D : Finset (Fin n)} (h : UGStrategy.PSDon A D) {z : Vec n}
    (hz : ∀ i, i ∉ D → z i = 0) : 0 ≤ bil A z z := by
  rw [← Q_eq_bil]; exact h z hz

lemma bil_even {B : Mat n} (hB : IsSkew B) (z : Vec n) : ∃ k, bil (cartan B) z z = 2 * k := by
  rw [← Q_eq_bil]; exact UGFinite.Q_self_even (gcm_cartan hB) z

/-! ### The gap lemma -/

/-- **Gap lemma.** If `x ≥ 0`, `x > 0` on `T` and every pairing `(x, e_i)`, `i ∈ T`, is at least `−x_i/1000`, then
`A` is positive semidefinite on `T`. -/
theorem psdOn_of_small {B : Mat n} (hB : IsSkew B) {x : Vec n} (hx : Nonneg x) {T : Finset (Fin n)}
    (hT : ∀ i ∈ T, 0 < x i ∧ -1000 * (cartan B *ᵥ x) i ≤ x i) : UGStrategy.PSDon (cartan B) T := by
  classical
  by_contra hP
  obtain ⟨K, hKT, hKne, -, w, hw⟩ := UGPattern.pattern_lemma (gcm_cartan hB) T hP
  have hS := isCartanLike_cartan hB
  obtain ⟨j0, hj0K, hmin⟩ := K.exists_min_image (fun j => (x j : ℚ) / (w j : ℚ)) hKne
  have hw0 : 1 ≤ w j0 := hw.pos j0 hj0K
  have hw231 : w j0 ≤ 231 := hw.le j0 hj0K
  have hmin' : ∀ j ∈ K, x j0 * w j ≤ x j * w j0 := by
    intro j hj
    have h1 := hmin j hj
    have hwj : (0:ℚ) < w j := by exact_mod_cast (lt_of_lt_of_le one_pos (hw.pos j hj))
    have hwj0 : (0:ℚ) < w j0 := by exact_mod_cast (lt_of_lt_of_le one_pos hw0)
    rw [div_le_div_iff₀ hwj0 hwj] at h1
    exact_mod_cast h1
  have hj0T : j0 ∈ T := hKT hj0K
  obtain ⟨hxj0, hsm⟩ := hT j0 hj0T
  set A := cartan B with hAdef
  set w' : Vec n := fun j => if j ∈ K then w j else 0 with hw'
  set S : ℤ := ∑ j ∈ T, A j0 j * (w j0 * x j - x j0 * w' j) with hSdef
  have hS_le : S ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hjj : j = j0
    · subst hjj
      simp only [hw', if_pos hj0K]
      ring_nf; exact le_rfl
    · have hA : A j0 j ≤ 0 := cartan_off_le B (Ne.symm hjj)
      have hz : 0 ≤ w j0 * x j - x j0 * w' j := by
        by_cases hjK : j ∈ K
        · simp only [hw', if_pos hjK]; nlinarith [hmin' j hjK]
        · simp only [hw', if_neg hjK]; nlinarith [hx j]
      exact mul_nonpos_of_nonpos_of_nonneg hA hz
  set ST : ℤ := ∑ j ∈ T, A j0 j * x j with hST
  set SK : ℤ := ∑ j ∈ T, A j0 j * w' j with hSK
  have hSeq : S = w j0 * ST - x j0 * SK := by
    simp only [hSdef, hST, hSK, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hST_ge : (A *ᵥ x) j0 ≤ ST := by
    rw [mulVec_eq, ← Finset.sum_add_sum_compl T]
    have : ∑ j ∈ Tᶜ, A j0 j * x j ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hjT : j ∉ T := Finset.mem_compl.1 hj
      have hne : j0 ≠ j := fun h => hjT (h ▸ hj0T)
      exact mul_nonpos_of_nonpos_of_nonneg (cartan_off_le B hne) (hx j)
    linarith
  have hSK_le : SK ≤ -1 := by
    have e1 : SK = ∑ j ∈ K, w j * A j j0 := by
      rw [hSK, ← Finset.sum_subset hKT]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [hw', if_pos hj]
        rw [hS.symm j j0]; ring
      · intro j _ hjK
        simp only [hw', if_neg hjK, mul_zero]
    rw [e1]; exact hw.col j0 hj0K
  have hpos : 0 < S := by
    rw [hSeq]
    have h1 : 0 ≤ w j0 * (1000 * ST + x j0) := by
      apply mul_nonneg (by omega); linarith
    have h2 : 0 ≤ x j0 * (-1 - SK) := mul_nonneg hxj0.le (by linarith)
    nlinarith
  linarith

/-! ### Connectivity -/

/-- Adjacency inside `D`. -/
def Adj (A : Mat n) (D : Finset (Fin n)) (a b : Fin n) : Prop := a ∈ D ∧ b ∈ D ∧ A a b ≠ 0

/-- `D` is connected (every two nodes of `D` are joined by a path inside `D`). -/
def Conn (A : Mat n) (D : Finset (Fin n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, Relation.ReflTransGen (Adj A D) a b

/-- A path from a node with `P` to a node without `P` has an edge leaving `P`. -/
lemma exists_edge_out {α : Type*} {R : α → α → Prop} {P : α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) (ha : P a) (hb : ¬ P b) : ∃ u v, R u v ∧ P u ∧ ¬ P v := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c _ hbc ih =>
    by_cases hPb : P b
    · exact ⟨b, c, hbc, hPb, hb⟩
    · exact ih hPb

/-! ### Positive semidefinite connected sets -/

/-- On a set where the form is positive semidefinite, a null vector supported there is orthogonal to every
`e_j`, `j` in the set. -/
lemma pair_zero_of_null {B : Mat n} (hB : IsSkew B) {D : Finset (Fin n)}
    (hpsd : UGStrategy.PSDon (cartan B) D) {p : Vec n} (hp : ∀ i, i ∉ D → p i = 0)
    (h0 : bil (cartan B) p p = 0) {j : Fin n} (hj : j ∈ D) : (cartan B *ᵥ p) j = 0 := by
  have hS := isCartanLike_cartan hB
  set c := (cartan B *ᵥ p) j with hc
  set z : Vec n := (2 : ℤ) • p - c • simple j with hz
  have hzD : ∀ i, i ∉ D → z i = 0 := by
    intro i hi
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hz, hp i hi, simple, hij]
  have hq := psd_bil hpsd hzD
  have e : bil (cartan B) z z = 4 * bil (cartan B) p p - 4 * c * c + 2 * c * c := by
    simp only [hz, bil_sub_smul_left, bil_sub_smul_right]
    simp only [bil, smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul] at *
    have h1 : simple j ⬝ᵥ (cartan B *ᵥ p) = c := by
      have := bil_simple_left (cartan B) j p; simpa [bil] using this
    have h2 : p ⬝ᵥ (cartan B *ᵥ simple j) = c := by
      have := bil_simple_right hS p j; simpa [bil] using this
    have h3 : simple j ⬝ᵥ (cartan B *ᵥ simple j) = 2 := by
      have := bil_simple_simple hS j; simpa [bil] using this
    rw [h1, h2, h3]; ring
  rw [e, h0] at hq
  nlinarith

/-- **Proper supports have positive norm** on a connected set where the form is positive semidefinite. -/
lemma pos_of_proper {B : Mat n} (hB : IsSkew B) {D : Finset (Fin n)}
    (hpsd : UGStrategy.PSDon (cartan B) D) (hconn : Conn (cartan B) D) {p : Vec n} (hpn : Nonneg p)
    (hp : ∀ i, i ∉ D → p i = 0) (hne : p ≠ 0) {k : Fin n} (hk : k ∈ D) (hpk : p k = 0) :
    0 < bil (cartan B) p p := by
  have hS := isCartanLike_cartan hB
  by_contra hle
  have h0 : bil (cartan B) p p = 0 := le_antisymm (not_lt.1 hle) (psd_bil hpsd hp)
  obtain ⟨i0, hi0⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hi0pos : 0 < p i0 := lt_of_le_of_ne (hpn i0) (Ne.symm hi0)
  have hi0D : i0 ∈ D := by by_contra h; exact hi0 (hp i0 h)
  obtain ⟨u, v, ⟨huD, hvD, huv⟩, hu, hv⟩ :=
    exists_edge_out (P := fun i => 0 < p i) (hconn i0 hi0D k hk) hi0pos (by simp [hpk])
  have hv0 : p v = 0 := le_antisymm (not_lt.1 hv) (hpn v)
  have hz := pair_zero_of_null hB hpsd hp h0 hvD
  have huv' : u ≠ v := by rintro rfl; exact hv hu
  have hAvu : cartan B v u < 0 := by
    have h1 := cartan_off_le B (Ne.symm huv')
    have h2 : cartan B v u ≠ 0 := by rw [hS.symm u v]; exact huv
    exact lt_of_le_of_ne h1 h2
  have : (cartan B *ᵥ p) v < 0 := by
    rw [mulVec_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hrest : ∑ j ∈ Finset.univ.erase u, cartan B v j * p j ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hvj : v = j
      · subst hvj; rw [hv0, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (cartan_off_le B hvj) (hpn j)
    have : cartan B v u * p u < 0 := mul_neg_of_neg_of_pos hAvu hu
    linarith
  rw [hz] at this; exact lt_irrefl 0 this

/-! ### Terminal acceptance -/

/-- `x = e_i` when `x` is a multiple of `e_i` of norm `2` with `x_i ≥ 0`. -/
lemma eq_simple_of_single {B : Mat n} (hB : IsSkew B) {x : Vec n} {i : Fin n} (hx0 : 0 ≤ x i)
    (hz : ∀ j, j ≠ i → x j = 0) (h2 : bil (cartan B) x x = 2) : x = simple i := by
  have hS := isCartanLike_cartan hB
  have hxi : x = x i • simple i := by
    ext j; by_cases hj : j = i
    · subst hj; simp [simple]
    · simp [simple, hj, hz j hj]
  rw [hxi] at h2
  simp only [bil, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
  have h22 := bil_simple_simple hS i
  unfold bil at h22
  rw [h22] at h2
  have h1 : x i = 1 := by nlinarith
  rw [hxi, h1, one_smul]

lemma exists_pos_pair {B : Mat n} {x : Vec n} (hx : Nonneg x) (h2 : bil (cartan B) x x = 2) :
    ∃ i, 0 < x i ∧ 0 < (cartan B *ᵥ x) i := by
  by_contra hne
  push Not at hne
  have : bil (cartan B) x x ≤ 0 := by
    rw [bil_eq]
    refine Finset.sum_nonpos fun i _ => ?_
    rcases (hx i).lt_or_eq with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (hx i) (hne i h)
    · rw [← h, zero_mul]
  omega

/-- **Terminal acceptance.** On a connected set `D` where `cartan B` is positive semidefinite, every nonnegative
vector of norm `2` supported in `D` is a real root. -/
theorem realRoot_of_psd_conn {B : Mat n} (hB : IsSkew B) {D : Finset (Fin n)}
    (hpsd : UGStrategy.PSDon (cartan B) D) (hconn : Conn (cartan B) D) :
    ∀ (N : ℕ) (x : Vec n), (height x).toNat ≤ N → Nonneg x → (∀ i, i ∉ D → x i = 0) →
      bil (cartan B) x x = 2 → IsRealRoot (cartan B) x := by
  have hS := isCartanLike_cartan hB
  intro N
  induction N with
  | zero =>
    intro x hN hx _ h2
    exfalso
    obtain ⟨i, hi, -⟩ := exists_pos_pair hx h2
    have : 0 < height x := by
      unfold height
      exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))
    omega
  | succ N ih =>
    intro x hN hx hsupp h2
    by_cases hs : ∃ i, x = simple i
    · obtain ⟨i, rfl⟩ := hs; exact .simple i
    obtain ⟨i, hxi, hci⟩ := exists_pos_pair hx h2
    set c := (cartan B *ᵥ x) i with hc
    set x' := reflMat (cartan B) (simple i) *ᵥ x with hx'
    have hcoord : ∀ j, x' j = x j - c * simple i j := fun j => reflSimple_apply _ _ _ _
    have hiD : i ∈ D := by by_contra h; have := hsupp i h; omega
    have h2' : bil (cartan B) x' x' = 2 := by rw [hx', bil_reflSimple hS, h2]
    have hne : ∀ j, j ≠ i → x' j = x j := fun j hj => by rw [hcoord, simple_apply_ne hj]; ring
    have hx'i : x' i = x i - c := by rw [hcoord, simple_apply_self]; ring
    -- the reflected vector is nonnegative
    have hnn : Nonneg x' := by
      intro j
      by_cases hj : j = i
      · subst hj
        by_contra hneg
        push Not at hneg
        set m := c - x j with hm
        have hmpos : 0 < m := by rw [hx'i] at hneg; omega
        set p : Vec n := x - x j • simple j with hp
        have hpj : p j = 0 := by simp [hp, simple]
        have hpne : ∀ l, l ≠ j → p l = x l := fun l hl => by simp [hp, simple, hl]
        clear_value p
        have hpn : Nonneg p := fun l => by
          by_cases hl : l = j
          · rw [hl, hpj]
          · rw [hpne l hl]; exact hx l
        have hpD : ∀ l, l ∉ D → p l = 0 := fun l hl => by
          have hlj : l ≠ j := fun h => hl (h ▸ hiD)
          rw [hpne l hlj, hsupp l hl]
        have hdec : x' = p - m • simple j := by
          ext l
          by_cases hl : l = j
          · subst hl
            rw [hx'i]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpj, simple_apply_self, hm]
            ring
          · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hne l hl, hpne l hl,
              simple_apply_ne hl]
            ring
        have hpi : (cartan B *ᵥ p) j ≤ 0 := pair_nonpos_of_zero B hpn hpj
        have hnorm : bil (cartan B) x' x' =
            bil (cartan B) p p - 2 * m * (cartan B *ᵥ p) j + 2 * m * m := by
          rw [hdec, bil_sub_smul_left, bil_sub_smul_right, bil_sub_smul_right, bil_simple_simple hS,
            bil_simple_left, bil_simple_right hS]
          ring
        by_cases hp0 : p = 0
        · have hz : ∀ l, l ≠ j → x l = 0 := fun l hl => by
            rw [← hpne l hl, hp0]; rfl
          exact hs ⟨j, eq_simple_of_single hB (hx j) hz h2⟩
        · have hpos := pos_of_proper hB hpsd hconn hpn hpD hp0 hiD hpj
          obtain ⟨k, hk⟩ := bil_even hB p
          have : 2 ≤ bil (cartan B) p p := by omega
          nlinarith
      · rw [hne j hj]; exact hx j
    have hsupp' : ∀ l, l ∉ D → x' l = 0 := fun l hl => by
      have hli : l ≠ i := fun h => hl (h ▸ hiD)
      rw [hne l hli, hsupp l hl]
    have hheight : height x' = height x - c := by
      simp only [height, hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [simple]
    have hN' : (height x').toNat ≤ N := by omega
    exact (ih x' hN' hnn hsupp' h2').of_reflect hS

/-! ### Real roots have connected support -/

lemma nonneg_reflect {B : Mat n} (hB : IsSkew B) {x : Vec n} (hr : IsRealRoot (cartan B) x)
    (hx : Nonneg x) (hs : ¬ ∃ k, x = simple k) (i : Fin n) :
    Nonneg (reflMat (cartan B) (simple i) *ᵥ x) := by
  have hS := isCartanLike_cartan hB
  rcases realRoot_nonneg_or_nonpos B hB (hr.reflect i) with h | h
  · exact h
  · exfalso
    have hz : ∀ j, j ≠ i → x j = 0 := fun j hj => by
      have := h j
      rw [reflSimple_apply, simple_apply_ne hj, mul_zero, sub_zero] at this
      exact le_antisymm this (hx j)
    exact hs ⟨i, eq_simple_of_single hB (hx i) hz (hr.bil_self hS)⟩

/-- **The support of a nonnegative real root does not split**: if it is covered by two disjoint sets of
positive coordinates with no edges between them, one of the sets is empty. -/
theorem root_split {B : Mat n} (hB : IsSkew B) :
    ∀ (N : ℕ) (x : Vec n), (height x).toNat ≤ N → IsRealRoot (cartan B) x → Nonneg x →
      ∀ S1 S2 : Finset (Fin n), (∀ i, 0 < x i → i ∈ S1 ∨ i ∈ S2) → (∀ i ∈ S1, 0 < x i) →
        (∀ i ∈ S2, 0 < x i) → Disjoint S1 S2 → (∀ i ∈ S1, ∀ j ∈ S2, cartan B i j = 0) →
        S1 = ∅ ∨ S2 = ∅ := by
  classical
  have hS := isCartanLike_cartan hB
  intro N
  induction N with
  | zero =>
    intro x hN hr hx
    have := height_pos_of_root hS hr hx
    omega
  | succ N ih =>
    intro x hN hr hx
    by_cases hs : ∃ k, x = simple k
    · obtain ⟨k, rfl⟩ := hs
      intro S1 S2 _ h1 h2 hd _
      by_contra hne
      push Not at hne
      obtain ⟨a, ha⟩ := hne.1
      obtain ⟨b, hb⟩ := hne.2
      have hak : a = k := by
        by_contra h; have := h1 a ha; rw [simple_apply_ne h] at this; exact lt_irrefl 0 this
      have hbk : b = k := by
        by_contra h; have := h2 b hb; rw [simple_apply_ne h] at this; exact lt_irrefl 0 this
      exact Finset.disjoint_left.1 hd ha (hak ▸ hbk ▸ hb)
    obtain ⟨i, hi⟩ := exists_pos_pairing hS hr hx
    have hxi : 0 < x i := by
      by_contra h
      have h0 : x i = 0 := le_antisymm (not_lt.1 h) (hx i)
      have := pair_nonpos_of_zero B hx h0
      omega
    set x' := reflMat (cartan B) (simple i) *ᵥ x with hx'
    have hr' : IsRealRoot (cartan B) x' := hr.reflect i
    have hnn : Nonneg x' := nonneg_reflect hB hr hx hs i
    have hcoord : ∀ j, x' j = x j - (cartan B *ᵥ x) i * simple i j := fun j => reflSimple_apply _ _ _ _
    have hne : ∀ j, j ≠ i → x' j = x j := fun j hj => by rw [hcoord, simple_apply_ne hj]; ring
    have hx'i : x' i = x i - (cartan B *ᵥ x) i := by rw [hcoord, simple_apply_self]; ring
    have hheight : height x' = height x - (cartan B *ᵥ x) i := by
      simp only [height, hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [simple]
    have hN' : (height x').toNat ≤ N := by omega
    have key : ∀ S1 S2 : Finset (Fin n), (∀ j, 0 < x j → j ∈ S1 ∨ j ∈ S2) → (∀ j ∈ S1, 0 < x j) →
        (∀ j ∈ S2, 0 < x j) → Disjoint S1 S2 → (∀ a ∈ S1, ∀ b ∈ S2, cartan B a b = 0) → i ∈ S1 →
        S1 = ∅ ∨ S2 = ∅ := by
      intro S1 S2 hcov h1 h2 hd hno hiS1
      have hiS2 : i ∉ S2 := Finset.disjoint_left.1 hd hiS1
      set S1' := S1.filter fun j => 0 < x' j with hS1'
      have hcov' : ∀ j, 0 < x' j → j ∈ S1' ∨ j ∈ S2 := by
        intro j hj
        by_cases hji : j = i
        · subst hji; left; exact Finset.mem_filter.2 ⟨hiS1, hj⟩
        · rw [hne j hji] at hj
          rcases hcov j hj with h | h
          · left; exact Finset.mem_filter.2 ⟨h, by rw [hne j hji]; exact hj⟩
          · right; exact h
      have h1' : ∀ j ∈ S1', 0 < x' j := fun j hj => (Finset.mem_filter.1 hj).2
      have h2' : ∀ j ∈ S2, 0 < x' j := fun j hj => by
        have hji : j ≠ i := fun h => hiS2 (h ▸ hj)
        rw [hne j hji]; exact h2 j hj
      have hd' : Disjoint S1' S2 := Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hd
      have hno' : ∀ a ∈ S1', ∀ b ∈ S2, cartan B a b = 0 := fun a ha b hb =>
        hno a (Finset.mem_of_mem_filter a ha) b hb
      rcases ih x' hN' hr' hnn S1' S2 hcov' h1' h2' hd' hno' with h | h
      · exfalso
        have hsum : (cartan B *ᵥ x) i = 2 * x i := by
          rw [mulVec_eq, Finset.sum_eq_single i]
          · rw [cartan_diag]
          · intro l _ hli
            rcases (hx l).lt_or_eq with hl | hl
            · rcases hcov l hl with h3 | h3
              · exfalso
                have : l ∈ S1' := Finset.mem_filter.2 ⟨h3, by rw [hne l hli]; exact hl⟩
                rw [h] at this; exact Finset.notMem_empty l this
              · rw [hno i hiS1 l h3, zero_mul]
            · rw [← hl, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have := hnn i
        rw [hx'i, hsum] at this
        omega
      · exact Or.inr h
    intro S1 S2 hcov h1 h2 hd hno
    rcases hcov i hxi with h | h
    · exact key S1 S2 hcov h1 h2 hd hno h
    · refine (key S2 S1 (fun j hj => (hcov j hj).symm) h2 h1 hd.symm
        (fun a ha b hb => by rw [← hS.symm a b]; exact hno b hb a ha) h).symm

/-- **The support of a nonnegative real root is connected.** -/
theorem conn_of_root {B : Mat n} (hB : IsSkew B) {x : Vec n} (hr : IsRealRoot (cartan B) x)
    (hx : Nonneg x) : Conn (cartan B) (Finset.univ.filter fun i => 0 < x i) := by
  classical
  intro a ha b hb
  set D := Finset.univ.filter fun i => 0 < x i with hD
  have hmemD : ∀ i, i ∈ D ↔ 0 < x i := fun i => by simp [hD]
  set S1 := D.filter fun j => Relation.ReflTransGen (Adj (cartan B) D) a j with hS1
  set S2 := D.filter fun j => ¬ Relation.ReflTransGen (Adj (cartan B) D) a j with hS2
  have hcov : ∀ i, 0 < x i → i ∈ S1 ∨ i ∈ S2 := by
    intro i hi
    by_cases h : Relation.ReflTransGen (Adj (cartan B) D) a i
    · left; exact Finset.mem_filter.2 ⟨(hmemD i).2 hi, h⟩
    · right; exact Finset.mem_filter.2 ⟨(hmemD i).2 hi, h⟩
  have h1 : ∀ i ∈ S1, 0 < x i := fun i hi => (hmemD i).1 (Finset.mem_of_mem_filter i hi)
  have h2 : ∀ i ∈ S2, 0 < x i := fun i hi => (hmemD i).1 (Finset.mem_of_mem_filter i hi)
  have hd : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_filter.1 hi2).2 (Finset.mem_filter.1 hi1).2
  have hno : ∀ i ∈ S1, ∀ j ∈ S2, cartan B i j = 0 := by
    intro i hi j hj
    by_contra hne
    have hij : Adj (cartan B) D i j :=
      ⟨Finset.mem_of_mem_filter i hi, Finset.mem_of_mem_filter j hj, hne⟩
    exact (Finset.mem_filter.1 hj).2 ((Finset.mem_filter.1 hi).2.tail hij)
  rcases root_split hB _ x le_rfl hr hx S1 S2 hcov h1 h2 hd hno with h | h
  · exfalso
    have : a ∈ S1 := Finset.mem_filter.2 ⟨ha, Relation.ReflTransGen.refl⟩
    rw [h] at this; exact Finset.notMem_empty a this
  · by_contra hab
    have : b ∈ S2 := Finset.mem_filter.2 ⟨hb, hab⟩
    rw [h] at this; exact Finset.notMem_empty b this

/-! ### Progress -/

/-- **Progress.** Let `x ≥ 0`, `y` a positive coordinate outside the small set, and `x'` a nonnegative vector of
norm `2` with `x' ≤ x`, equal to `x` outside the small set, with nonpositive pairings on the small set. Then some
coordinate drops by the factor `2000/2001`. -/
theorem progress (B : Mat n) {x x' : Vec n} {y : Fin n} (hy0 : 0 < x y)
    (hy : x y < -1000 * (cartan B *ᵥ x) y) (hx'n : Nonneg x') (hle : ∀ j, x' j ≤ x j)
    (hout : ∀ j, ¬ (0 < x j ∧ -1000 * (cartan B *ᵥ x) j ≤ x j) → x' j = x j)
    (hend : ∀ σ, 0 < x σ ∧ -1000 * (cartan B *ᵥ x) σ ≤ x σ → (cartan B *ᵥ x') σ ≤ 0)
    (h2 : bil (cartan B) x' x' = 2) : ∃ j, 2001 * x' j < 2000 * x j := by
  by_contra hcon
  push Not at hcon
  have hneg : ∀ i, 0 < x i → x i < -1000 * (cartan B *ᵥ x) i → (cartan B *ᵥ x') i < 0 := by
    intro i hi hiT
    have hxi : x' i = x i := hout i (fun h => by linarith [h.2])
    have e1 : (cartan B *ᵥ x') i = 2 * x' i + ∑ l ∈ Finset.univ.erase i, cartan B i l * x' l := by
      rw [mulVec_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cartan_diag]
    have e2 : (cartan B *ᵥ x) i = 2 * x i + ∑ l ∈ Finset.univ.erase i, cartan B i l * x l := by
      rw [mulVec_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cartan_diag]
    have hle2 : ∑ l ∈ Finset.univ.erase i, cartan B i l * (2001 * x' l) ≤
        ∑ l ∈ Finset.univ.erase i, cartan B i l * (2000 * x l) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hli : i ≠ l := fun h => (Finset.mem_erase.1 hl).1 (h ▸ rfl)
      exact mul_le_mul_of_nonpos_left (hcon l) (cartan_off_le B hli)
    have e3 : ∑ l ∈ Finset.univ.erase i, cartan B i l * (2001 * x' l) =
        2001 * ∑ l ∈ Finset.univ.erase i, cartan B i l * x' l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    have e4 : ∑ l ∈ Finset.univ.erase i, cartan B i l * (2000 * x l) =
        2000 * ∑ l ∈ Finset.univ.erase i, cartan B i l * x l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [e3, e4] at hle2
    linarith
  have hterm : ∀ i, x' i * (cartan B *ᵥ x') i ≤ 0 := by
    intro i
    rcases (lt_or_ge 0 (x i)) with hi | hi
    · by_cases hT : -1000 * (cartan B *ᵥ x) i ≤ x i
      · exact mul_nonpos_of_nonneg_of_nonpos (hx'n i) (hend i ⟨hi, hT⟩)
      · have := hneg i hi (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (hx'n i) this.le
    · have : x' i = 0 := le_antisymm ((hle i).trans hi) (hx'n i)
      rw [this, zero_mul]
  have hy' : x' y * (cartan B *ᵥ x') y < 0 := by
    have hxy : x' y = x y := hout y (fun h => by linarith [h.2])
    rw [hxy]; exact mul_neg_of_pos_of_neg hy0 (hneg y hy0 hy)
  have : bil (cartan B) x' x' < 0 := by
    rw [bil_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have : ∑ i ∈ Finset.univ.erase y, x' i * (cartan B *ᵥ x') i ≤ 0 :=
      Finset.sum_nonpos fun i _ => hterm i
    linarith
  omega

/-- **No T-position stop.** If `x'` is a nonnegative real root with a positive coordinate `y ∉ T`, then for
`σ ∈ T` with positive pairing, `(x', e_σ) < Σ_{j∈T} x'_j + 1`. -/
lemma pair_lt_of_root {B : Mat n} (hB : IsSkew B) {x' : Vec n} (hr : IsRealRoot (cartan B) x')
    (hnn : Nonneg x') {T : Finset (Fin n)} {σ y : Fin n} (hσ : σ ∈ T) (hyT : y ∉ T) (hy : 0 < x' y) :
    (cartan B *ᵥ x') σ < ∑ j ∈ T, x' j + 1 := by
  have hyσ : y ≠ σ := fun h => hyT (h ▸ hσ)
  rcases realRoot_nonneg_or_nonpos B hB (hr.reflect σ) with h | h
  · have h1 := h σ
    rw [reflSimple_apply, simple_apply_self] at h1
    have h3 : x' σ ≤ ∑ j ∈ T, x' j := Finset.single_le_sum (fun j _ => hnn j) hσ
    linarith
  · have h1 := h y
    rw [reflSimple_apply, simple_apply_ne hyσ] at h1
    linarith

/-! ### The potential -/

/-- The denominator of the drop ratio `2000/2001`. -/
def Kd : ℕ := 2000

lemma one_le_Kd : 1 ≤ Kd := by unfold Kd; norm_num

/-- Bernoulli: `2 m^m ≤ (m+1)^m`. -/
lemma two_mul_pow_le (m : ℕ) (hm : 1 ≤ m) : 2 * m ^ m ≤ (m + 1) ^ m := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have h := one_add_mul_le_pow (show (-2:ℚ) ≤ 1 / m by
    have : (0:ℚ) ≤ 1 / m := by positivity
    linarith) m
  have e1 : (m:ℚ) * (1 / m) = 1 := by field_simp
  rw [e1] at h
  have e : ((m:ℚ) + 1) ^ m = (m:ℚ) ^ m * (1 + 1 / m) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  have hp : (0:ℚ) < (m:ℚ) ^ m := by positivity
  have : (2:ℚ) * (m:ℚ) ^ m ≤ ((m:ℚ) + 1) ^ m := by
    rw [e]; nlinarith
  exact_mod_cast this

lemma psi_bound (t : ℕ) : t * Kd ^ (Kd * Nat.size t + 1) < (Kd + 1) ^ (Kd * Nat.size t + 1) := by
  have hK := one_le_Kd
  set s := Nat.size t
  have ht : t < 2 ^ s := Nat.lt_size_self t
  have h1 : 2 ^ s * Kd ^ (Kd * s) ≤ (Kd + 1) ^ (Kd * s) := by
    have := Nat.pow_le_pow_left (two_mul_pow_le Kd hK) s
    rw [mul_pow, ← pow_mul, ← pow_mul] at this
    exact this
  have hpos : 0 < Kd ^ (Kd * s) := Nat.pos_of_ne_zero (by positivity)
  calc t * Kd ^ (Kd * s + 1) = t * Kd ^ (Kd * s) * Kd := by rw [pow_succ]; ring
    _ < 2 ^ s * Kd ^ (Kd * s) * Kd :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ht hpos) (by omega)
    _ ≤ (Kd + 1) ^ (Kd * s) * Kd := Nat.mul_le_mul_right _ h1
    _ < (Kd + 1) ^ (Kd * s) * (Kd + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = (Kd + 1) ^ (Kd * s + 1) := by rw [pow_succ]

lemma psi_exists (t : ℕ) : ∃ k, t * Kd ^ k < (Kd + 1) ^ k := ⟨_, psi_bound t⟩

/-- `ψ(t) = min {k : t · 2000^k < 2001^k}`. -/
noncomputable def psi (t : ℕ) : ℕ := Nat.find (psi_exists t)

lemma psi_le (t : ℕ) : psi t ≤ Kd * Nat.size t + 1 := Nat.find_min' _ (psi_bound t)

lemma psi_mono {t t' : ℕ} (h : t' ≤ t) : psi t' ≤ psi t :=
  Nat.find_mono fun _ hk => lt_of_le_of_lt (Nat.mul_le_mul_right _ h) hk

lemma psi_lt {t t' : ℕ} (h : (Kd + 1) * t' < Kd * t) : psi t' < psi t := by
  have hk := Nat.find_spec (psi_exists t)
  unfold psi
  generalize Nat.find (psi_exists t) = k at hk ⊢
  have hK := one_le_Kd
  rcases k with _ | k'
  · exfalso
    simp at hk
    rw [hk] at h; simp at h
  have h1 : (Kd + 1) * (t' * Kd ^ k') < (Kd + 1) * (Kd + 1) ^ k' := by
    calc (Kd + 1) * (t' * Kd ^ k') = ((Kd + 1) * t') * Kd ^ k' := by ring
      _ < (Kd * t) * Kd ^ k' := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = t * Kd ^ (k' + 1) := by rw [pow_succ]; ring
      _ < (Kd + 1) ^ (k' + 1) := hk
      _ = (Kd + 1) * (Kd + 1) ^ k' := by rw [pow_succ]; ring
  have h2 : t' * Kd ^ k' < (Kd + 1) ^ k' := Nat.lt_of_mul_lt_mul_left h1
  exact lt_of_le_of_lt (Nat.find_min' (psi_exists t') h2) (Nat.lt_succ_self k')

/-- The potential `Ψ(x) = Σ ψ(x_i)`. -/
noncomputable def Psi (x : Vec n) : ℕ := ∑ i, psi (x i).toNat

lemma Psi_lt {x x' : Vec n} (hnn : Nonneg x') (hle : ∀ j, x' j ≤ x j)
    (hdrop : ∃ j, 2001 * x' j < 2000 * x j) : Psi x' < Psi x := by
  obtain ⟨j, hj⟩ := hdrop
  refine Finset.sum_lt_sum (fun i _ => psi_mono (Int.toNat_le_toNat (hle i))) ⟨j, Finset.mem_univ _, ?_⟩
  apply psi_lt
  have h1 := hnn j
  have hxj : 0 ≤ x j := by linarith
  have e1 : ((x' j).toNat : ℤ) = x' j := Int.toNat_of_nonneg h1
  have e2 : ((x j).toNat : ℤ) = x j := Int.toNat_of_nonneg hxj
  have hK : (Kd : ℤ) = 2000 := rfl
  zify
  rw [e1, e2, hK]
  linarith

lemma Psi_le {x : Vec n} {h : ℕ} (hb : ∀ i, x i ≤ h) : Psi x ≤ n * (Kd * Nat.size h + 1) := by
  unfold Psi
  calc ∑ i, psi (x i).toNat ≤ ∑ _i : Fin n, (Kd * Nat.size h + 1) := by
        refine Finset.sum_le_sum fun i _ => (psi_le _).trans ?_
        have : (x i).toNat ≤ h := by have := hb i; omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size this)) 1
    _ = n * (Kd * Nat.size h + 1) := by simp

end RootTest

end QuiverMutation
