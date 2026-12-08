import QuiverMutation.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Warkentin's forks

M. Warkentin, *Exchange graphs via quiver mutation*, Dissertation, TU Chemnitz (2014)
(`docs/papers/warkentin-thesis/`), Chapter 2.

* `Abundant`, `AcyclicOn`, `IsForkAt` (**Definition 2.1**): an abundant quiver (any two distinct
  vertices are joined by at least two arrows) is a *fork with point of return `r`* if it is not
  acyclic and
  (F1) `b_ji > b_ir` and `b_ji > b_rj` whenever `i → r → j`;
  (F2) the full subquivers on the in-neighbours `Q⁻(r)` and on the out-neighbours `Q⁺(r)` of `r`
  are acyclic.
* `warkentin_lemma_2_5` (**Lemma 2.5**, fork case): if `B` is a fork with point of return `r` and
  `k ≠ r`, then `μ_k(B)` is a fork with point of return `k`, and the number of arrows strictly grows.

Conventions: `B i j > 0` means `B i j` arrows `i → j` (as in Warkentin, `q_ij`), mutation is
`QuiverMutation.mutate`.
-/

namespace QuiverMutation

namespace FNPair

variable {n : ℕ}

/-- Abundant quiver [Warkentin, Ch. 1]: any two distinct vertices are joined by at least two
arrows. -/
def Abundant (B : Mat n) : Prop := ∀ i j, i ≠ j → 2 ≤ |B i j|

/-- The full subquiver on the vertices satisfying `p` has no oriented cycle, witnessed by an integer
height function that strictly increases along its arrows. -/
def AcyclicOn (B : Mat n) (p : Fin n → Prop) : Prop :=
  ∃ h : Fin n → ℤ, ∀ i j, p i → p j → 0 < B i j → h i < h j

/-- **Warkentin, Definition 2.1.** `B` is a fork with point of return `r`. -/
structure IsForkAt (B : Mat n) (r : Fin n) : Prop where
  abundant : Abundant B
  not_acyclic : ¬ IsAcyclic B
  F1 : ∀ i j, 0 < B i r → 0 < B r j → B i r < B j i ∧ B r j < B j i
  F2_in : AcyclicOn B (fun i => 0 < B i r)
  F2_out : AcyclicOn B (fun j => 0 < B r j)

/-- `B` is a fork (for some point of return). -/
def IsFork (B : Mat n) : Prop := ∃ r, IsForkAt B r

/-- Twice the number of arrows, `∑_{i,j} |b_ij| = 2 |Q₁|`. -/
def arrowCount (B : Mat n) : ℤ := ∑ i, ∑ j, |B i j|

/-! ### Acyclicity -/

lemma diag_eq_zero {B : Mat n} (hs : IsSkew B) (i : Fin n) : B i i = 0 := by
  have := hs i i; omega

/-- A skew quiver with an oriented `3`-cycle is not acyclic. -/
lemma not_isAcyclic_of_cycle3 {B : Mat n} (hs : IsSkew B) {a b c : Fin n} (hab : 0 < B a b)
    (hbc : 0 < B b c) (hca : 0 < B c a) : ¬ IsAcyclic B := by
  rintro ⟨σ, h⟩
  have key : ∀ x y, 0 < B x y → σ.symm x < σ.symm y := by
    intro x y hxy
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := h _ _ hlt
      simp only [relabel_apply, Equiv.apply_symm_apply] at this
      have := hs x y; omega
    · have hxy' : y = x := σ.symm.injective heq
      subst hxy'
      have := diag_eq_zero hs y; omega
  have h1 := key _ _ hab
  have h2 := key _ _ hbc
  have h3 := key _ _ hca
  exact lt_irrefl _ (h1.trans (h2.trans h3))

/-- A height function strictly increasing along all arrows makes a skew quiver acyclic. -/
lemma isAcyclic_of_height {B : Mat n} (hs : IsSkew B) (h : Fin n → ℤ)
    (hh : ∀ i j, 0 < B i j → h i < h j) : IsAcyclic B := by
  refine ⟨Tuple.sort h, fun a b hab => ?_⟩
  have hle : h (Tuple.sort h a) ≤ h (Tuple.sort h b) := Tuple.monotone_sort h hab.le
  simp only [relabel_apply]
  by_contra hneg
  push Not at hneg
  have hpos : 0 < B (Tuple.sort h b) (Tuple.sort h a) := by rw [hs]; omega
  have := hh _ _ hpos
  omega

/-- A uniform lower bound for an integer function on `Fin n`. -/
lemma neg_sum_abs_le (h : Fin n → ℤ) (i : Fin n) : -(∑ x, |h x|) ≤ h i := by
  have : |h i| ≤ ∑ x, |h x| :=
    Finset.single_le_sum (f := fun x => |h x|) (fun x _ => abs_nonneg (h x)) (Finset.mem_univ i)
  have := neg_abs_le (h i)
  omega

/-- A uniform upper bound for an integer function on `Fin n`. -/
lemma le_sum_abs (h : Fin n → ℤ) (i : Fin n) : h i ≤ ∑ x, |h x| := by
  have : |h i| ≤ ∑ x, |h x| :=
    Finset.single_le_sum (f := fun x => |h x|) (fun x _ => abs_nonneg (h x)) (Finset.mem_univ i)
  have := le_abs_self (h i)
  omega

/-! ### The working form of a fork -/

/-- Forks with "not acyclic" replaced by "`r` has an in-neighbour and an out-neighbour"
(equivalent for skew `B`, `isForkAt_iff`). -/
structure IsForkAt' (B : Mat n) (r : Fin n) : Prop where
  abundant : Abundant B
  has_in : ∃ i, 0 < B i r
  has_out : ∃ j, 0 < B r j
  F1 : ∀ i j, 0 < B i r → 0 < B r j → B i r < B j i ∧ B r j < B j i
  F2_in : AcyclicOn B (fun i => 0 < B i r)
  F2_out : AcyclicOn B (fun j => 0 < B r j)

/-- In an abundant skew quiver every vertex `x ≠ r` is an in- or an out-neighbour of `r`. -/
lemma in_or_out {B : Mat n} (hs : IsSkew B) (ha : Abundant B) {r x : Fin n} (hx : x ≠ r) :
    0 < B x r ∨ 0 < B r x := by
  have h1 := ha x r hx
  have h2 := hs x r
  rcases lt_trichotomy (B x r) 0 with h | h | h
  · right; omega
  · rw [h] at h1; simp at h1
  · left; exact h

lemma isForkAt_iff {B : Mat n} (hs : IsSkew B) (r : Fin n) : IsForkAt B r ↔ IsForkAt' B r := by
  constructor
  · intro hF
    obtain ⟨ha, hna, hF1, ⟨hi, hhi⟩, ⟨ho, hho⟩⟩ := hF
    refine ⟨ha, ?_, ?_, hF1, ⟨hi, hhi⟩, ⟨ho, hho⟩⟩
    · -- otherwise `r` is a source and `B` is acyclic
      by_contra hno
      push Not at hno
      apply hna
      refine isAcyclic_of_height hs (fun x => if x = r then -(∑ y, |ho y|) - 1 else ho x) ?_
      intro i j hij
      have hout : ∀ x, x ≠ r → 0 < B r x := fun x hx =>
        (in_or_out hs ha hx).resolve_left (by have := hno x; omega)
      by_cases hir : i = r
      · have hjr : j ≠ r := by
          intro hjr'; rw [hir, hjr'] at hij; have := diag_eq_zero hs r; omega
        dsimp only
        rw [if_pos hir, if_neg hjr]
        have := neg_sum_abs_le ho j; omega
      · have hjr : j ≠ r := by rintro rfl; have := hno i; omega
        simp only [if_neg hir, if_neg hjr]
        exact hho i j (hout i hir) (hout j hjr) hij
    · -- otherwise `r` is a sink and `B` is acyclic
      by_contra hno
      push Not at hno
      apply hna
      refine isAcyclic_of_height hs (fun x => if x = r then (∑ y, |hi y|) + 1 else hi x) ?_
      intro i j hij
      have hin : ∀ x, x ≠ r → 0 < B x r := fun x hx =>
        (in_or_out hs ha hx).resolve_right (by have := hno x; omega)
      by_cases hjr : j = r
      · have hij' : i ≠ r := by
          intro hir'; rw [hjr, hir'] at hij; have := diag_eq_zero hs r; omega
        dsimp only
        rw [if_pos hjr, if_neg hij']
        have := le_sum_abs hi i; omega
      · have hir : i ≠ r := by rintro rfl; have := hno j; omega
        simp only [if_neg hir, if_neg hjr]
        exact hhi i j (hin i hir) (hin j hjr) hij
  · intro hF
    obtain ⟨ha, ⟨i, hi⟩, ⟨j, hj⟩, hF1, h2, h3⟩ := hF
    refine ⟨ha, ?_, hF1, h2, h3⟩
    have := hF1 i j hi hj
    exact not_isAcyclic_of_cycle3 hs hi hj (by omega)

/-- A fork is not acyclic: it contains the oriented `3`-cycle `i → r → j → i`
[Warkentin, Lemma 2.3(c)]. -/
lemma IsFork.not_isAcyclic {B : Mat n} (h : IsFork B) : ¬ IsAcyclic B := by
  obtain ⟨r, hr⟩ := h
  exact hr.not_acyclic

/-! ### The opposite quiver -/

lemma mutate_neg (k : Fin n) (B : Mat n) : mutate k (-B) = -mutate k B := by
  ext i j
  simp only [mutate, Matrix.neg_apply, neg_neg]
  split_ifs <;> ring

lemma isSkew_neg {B : Mat n} (hs : IsSkew B) : IsSkew (-B) := by
  intro i j; simp only [Matrix.neg_apply, hs i j]

lemma arrowCount_neg (B : Mat n) : arrowCount (-B) = arrowCount B := by
  simp [arrowCount, abs_neg]

/-- The opposite of a fork is a fork with the same point of return (`Q⁻` and `Q⁺` swap). -/
lemma IsForkAt'.neg {B : Mat n} (hs : IsSkew B) {r : Fin n} (hF : IsForkAt' B r) :
    IsForkAt' (-B) r := by
  obtain ⟨ha, ⟨i0, hi0⟩, ⟨j0, hj0⟩, hF1, ⟨hi, hhi⟩, ⟨ho, hho⟩⟩ := hF
  have e : ∀ a b, (-B) a b = B b a := fun a b => by simp [hs a b]
  refine ⟨fun a b hab => by simpa [abs_neg] using ha a b hab, ⟨j0, by rw [e]; exact hj0⟩,
    ⟨i0, by rw [e]; exact hi0⟩, ?_, ⟨fun x => -ho x, ?_⟩, ⟨fun x => -hi x, ?_⟩⟩
  · intro a b ha' hb'
    simp only [e] at ha' hb' ⊢
    have := hF1 b a hb' ha'
    constructor <;> omega
  · intro a b ha' hb' hab
    simp only [e] at ha' hb' hab
    have := hho b a hb' ha' hab
    dsimp only
    omega
  · intro a b ha' hb' hab
    simp only [e] at ha' hb' hab
    have := hhi b a hb' ha' hab
    dsimp only
    omega

/-! ### Mutation formulas -/

lemma pos_of_pos' {x : ℤ} (h : 0 < x) : pos x = x := max_eq_left h.le

lemma pos_of_nonpos' {x : ℤ} (h : x ≤ 0) : pos x = 0 := max_eq_right h

lemma mutate_off (k : Fin n) (B : Mat n) {i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    mutate k B i j = B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j) := by
  simp [mutate, hi, hj]

lemma mutate_at_left (k : Fin n) (B : Mat n) (j : Fin n) : mutate k B k j = -B k j := by
  simp [mutate]

lemma mutate_at_right (k : Fin n) (B : Mat n) (i : Fin n) : mutate k B i k = -B i k := by
  simp [mutate]

lemma ne_of_pos {B : Mat n} (hs : IsSkew B) {x y : Fin n} (h : 0 < B x y) : x ≠ y := by
  rintro rfl; have := diag_eq_zero hs x; omega

section Core

variable {B : Mat n} {r k : Fin n} (hs : IsSkew B) (hF : IsForkAt' B r) (hkr : 0 < B k r)
include hs hF hkr


/-- Out-neighbours of `k` other than `r` are in-neighbours of `r`. -/
lemma in_of_out_k {x : Fin n} (hxr : x ≠ r) (hx : 0 < B k x) : 0 < B x r := by
  rcases in_or_out hs hF.abundant hxr with h | h
  · exact h
  · have := (hF.F1 k x hkr h).1
    have := hs k x
    omega

omit hs in
/-- Out-neighbours of `r` are in-neighbours of `k`. -/
lemma in_k_of_out_r {j : Fin n} (hj : 0 < B r j) : 0 < B j k := by
  have := (hF.F1 k j hkr hj).1; omega

/-- The key inequalities of Warkentin's Lemma 2.5: for `y → k → x` the new entry
`b'_{yx} = b_{yx} + b_{yk} b_{kx}` exceeds `b_{kx}`, `b_{yk}` and `|b_{yx}|`. -/
lemma core {x y : Fin n} (hx : 0 < B k x) (hy : 0 < B y k) :
    B k x < B y x + B y k * B k x ∧ B y k < B y x + B y k * B k x ∧
      |B y x| < B y x + B y k * B k x := by
  have hkx2 : 2 ≤ B k x := by
    have := hF.abundant k x (ne_of_pos hs hx); rw [abs_of_pos hx] at this; exact this
  have hyk2 : 2 ≤ B y k := by
    have := hF.abundant y k (ne_of_pos hs hy); rw [abs_of_pos hy] at this; exact this
  have hxy : x ≠ y := by
    rintro rfl; have := hs k x; omega
  have hyr : y ≠ r := by
    rintro rfl; have := hs k y; omega
  have hprod1 : 2 * B y k ≤ B y k * B k x := by nlinarith
  have hprod2 : 2 * B k x ≤ B y k * B k x := by nlinarith
  by_cases hxr : x = r
  · subst hxr
    rcases in_or_out hs hF.abundant hyr with h | h
    · rw [abs_of_pos h]
      refine ⟨by omega, by omega, by omega⟩
    · have hF1 := hF.F1 k y hkr h
      have hyx : B y x = -B x y := hs x y
      rw [hyx, abs_neg, abs_of_pos h]
      refine ⟨by omega, by omega, by omega⟩
  · have hxin := in_of_out_k hs hF hkr hxr hx
    have hyx : 0 < B y x := by
      rcases in_or_out hs hF.abundant hyr with h | h
      · obtain ⟨hh, hhh⟩ := hF.F2_in
        have h1 := hhh y k h hkr hy
        have h2 := hhh k x hkr hxin hx
        have hab := hF.abundant y x (Ne.symm hxy)
        rcases lt_trichotomy (B y x) 0 with h3 | h3 | h3
        · have h4 : 0 < B x y := by have := hs x y; omega
          have := hhh x y hxin h h4
          omega
        · rw [h3] at hab; simp at hab
        · exact h3
      · have := (hF.F1 x y hxin h).1; omega
    rw [abs_of_pos hyx]
    refine ⟨by omega, by omega, by omega⟩

omit hF hkr in
/-- `b'_{yx}` for `y → k → x`. -/
lemma mutate_yx {x y : Fin n} (hx : 0 < B k x) (hy : 0 < B y k) :
    mutate k B y x = B y x + B y k * B k x := by
  have hxk : x ≠ k := (ne_of_pos hs hx).symm
  have hyk : y ≠ k := ne_of_pos hs hy
  rw [mutate_off k B hyk hxk, pos_of_pos' hy, pos_of_pos' hx,
    pos_of_nonpos' (by omega : -B y k ≤ 0)]
  ring

omit hF hkr in
/-- Entries between two out-neighbours of `k` do not change. -/
lemma mutate_out_out {x₁ x₂ : Fin n} (h1 : 0 < B k x₁) (h2 : 0 < B k x₂) :
    mutate k B x₁ x₂ = B x₁ x₂ := by
  have h1k : x₁ ≠ k := (ne_of_pos hs h1).symm
  have h2k : x₂ ≠ k := (ne_of_pos hs h2).symm
  have e := hs k x₁
  rw [mutate_off k B h1k h2k, pos_of_nonpos' (by omega : B x₁ k ≤ 0),
    pos_of_nonpos' (by omega : -B k x₂ ≤ 0)]
  ring

omit hF hkr in
/-- Entries between two in-neighbours of `k` do not change. -/
lemma mutate_in_in {y₁ y₂ : Fin n} (h1 : 0 < B y₁ k) (h2 : 0 < B y₂ k) :
    mutate k B y₁ y₂ = B y₁ y₂ := by
  have h1k : y₁ ≠ k := ne_of_pos hs h1
  have h2k : y₂ ≠ k := ne_of_pos hs h2
  have e := hs y₂ k
  rw [mutate_off k B h1k h2k, pos_of_nonpos' (by omega : B k y₂ ≤ 0),
    pos_of_nonpos' (by omega : -B y₁ k ≤ 0)]
  ring

/-- Entrywise growth `|b_ij| ≤ |b'_ij|`. -/
lemma abs_le_abs_mutate (i j : Fin n) : |B i j| ≤ |mutate k B i j| := by
  have hs' := mutate_isSkew (k := k) hs
  by_cases hik : i = k
  · subst hik; rw [mutate_at_left, abs_neg]
  by_cases hjk : j = k
  · subst hjk; rw [mutate_at_right, abs_neg]
  have hi0 : B i k ≠ 0 := fun h => by have := hF.abundant i k hik; rw [h] at this; simp at this
  have hj0 : B k j ≠ 0 := fun h => by
    have := hF.abundant k j (Ne.symm hjk); rw [h] at this; simp at this
  rcases lt_or_gt_of_ne hi0 with hi | hi <;> rcases lt_or_gt_of_ne hj0 with hj | hj
  · -- `j → k → i`
    have hj' : 0 < B j k := by have := hs k j; omega
    have hi' : 0 < B k i := by have := hs i k; omega
    have hc := (core hs hF hkr hi' hj').2.2
    rw [← mutate_yx hs hi' hj'] at hc
    have e1 : B i j = -B j i := hs j i
    have e2 : mutate k B i j = -mutate k B j i := hs' j i
    rw [e1, e2, abs_neg, abs_neg]
    exact hc.le.trans (le_abs_self _)
  · rw [mutate_off k B hik hjk, pos_of_nonpos' hi.le, pos_of_nonpos' (by omega : -B k j ≤ 0)]
    simp
  · rw [mutate_off k B hik hjk, pos_of_nonpos' hj.le, pos_of_nonpos' (by omega : -B i k ≤ 0)]
    simp
  · have hc := (core hs hF hkr hj hi).2.2
    rw [← mutate_yx hs hj hi] at hc
    exact hc.le.trans (le_abs_self _)

/-- **Warkentin, Lemma 2.5**, the case `k ∈ Q⁻(r)`. -/
lemma mutate_isForkAt'_of_pos : IsForkAt' (mutate k B) k := by
  have hs' := mutate_isSkew (k := k) hs
  obtain ⟨j0, hj0⟩ := hF.has_out
  refine ⟨?_, ⟨r, ?_⟩, ⟨j0, ?_⟩, ?_, ?_, ?_⟩
  · -- abundance
    intro i j hij
    have h := abs_le_abs_mutate hs hF hkr i j
    have := hF.abundant i j hij
    omega
  · rw [mutate_at_right]; have := hs k r; omega
  · rw [mutate_at_left]; have := in_k_of_out_r hF hkr hj0; have := hs j0 k; omega
  · intro x y hx hy
    rw [mutate_at_right] at hx ⊢
    rw [mutate_at_left] at hy ⊢
    have hx' : 0 < B k x := by have := hs x k; omega
    have hy' : 0 < B y k := by have := hs k y; omega
    rw [mutate_yx hs hx' hy']
    have := core hs hF hkr hx' hy'
    have e1 := hs x k
    have e2 := hs k y
    constructor <;> omega
  · -- `Q'⁻(k) = Q⁺(k) = {r} ∪ (Q⁻(r) ∩ Q⁺(k))`; `r` is a sink there
    obtain ⟨hi, hhi⟩ := hF.F2_in
    refine ⟨fun x => if x = r then (∑ y, |hi y|) + 1 else hi x, ?_⟩
    intro x₁ x₂ h1 h2 h12
    rw [mutate_at_right] at h1 h2
    have h1' : 0 < B k x₁ := by have := hs x₁ k; omega
    have h2' : 0 < B k x₂ := by have := hs x₂ k; omega
    rw [mutate_out_out hs h1' h2'] at h12
    have hx1r : x₁ ≠ r := by
      rintro rfl
      by_cases hx2r : x₂ = x₁
      · subst hx2r; have := diag_eq_zero hs x₂; omega
      · have := in_of_out_k hs hF hkr hx2r h2'; have := hs x₂ x₁; omega
    simp only [if_neg hx1r]
    by_cases hx2r : x₂ = r
    · simp only [if_pos hx2r]; have := le_sum_abs hi x₁; omega
    · simp only [if_neg hx2r]
      exact hhi _ _ (in_of_out_k hs hF hkr hx1r h1') (in_of_out_k hs hF hkr hx2r h2') h12
  · -- `Q'⁺(k) = Q⁻(k) = Q⁺(r) ∪ (Q⁻(r) ∩ Q⁻(k))`, all arrows from `Q⁺(r)` to `Q⁻(r)`
    obtain ⟨hi, hhi⟩ := hF.F2_in
    obtain ⟨ho, hho⟩ := hF.F2_out
    refine ⟨fun y => if 0 < B r y then ho y else (∑ z, |ho z|) + (∑ z, |hi z|) + 1 + hi y, ?_⟩
    intro y₁ y₂ h1 h2 h12
    rw [mutate_at_left] at h1 h2
    have h1' : 0 < B y₁ k := by have := hs k y₁; omega
    have h2' : 0 < B y₂ k := by have := hs k y₂; omega
    rw [mutate_in_in hs h1' h2'] at h12
    have hy1r : y₁ ≠ r := by rintro rfl; have := hs k y₁; omega
    have hy2r : y₂ ≠ r := by rintro rfl; have := hs k y₂; omega
    by_cases hr1 : 0 < B r y₁ <;> by_cases hr2 : 0 < B r y₂
    · simp only [if_pos hr1, if_pos hr2]; exact hho _ _ hr1 hr2 h12
    · simp only [if_pos hr1, if_neg hr2]
      have := le_sum_abs ho y₁; have := neg_sum_abs_le hi y₂; omega
    · have hin1 := (in_or_out hs hF.abundant hy1r).resolve_right hr1
      have := (hF.F1 y₁ y₂ hin1 hr2).1
      have := hs y₁ y₂
      omega
    · simp only [if_neg hr1, if_neg hr2]
      have hin1 := (in_or_out hs hF.abundant hy1r).resolve_right hr1
      have hin2 := (in_or_out hs hF.abundant hy2r).resolve_right hr2
      have := hhi _ _ hin1 hin2 h12
      omega

/-- The number of arrows strictly grows, case `k ∈ Q⁻(r)`. -/
lemma arrowCount_lt_of_pos : arrowCount B < arrowCount (mutate k B) := by
  obtain ⟨j0, hj0⟩ := hF.has_out
  have hj0k := in_k_of_out_r hF hkr hj0
  have hc := (core hs hF hkr hkr hj0k).2.2
  rw [← mutate_yx hs hkr hj0k] at hc
  unfold arrowCount
  apply Finset.sum_lt_sum
  · intro i _
    exact Finset.sum_le_sum fun j _ => abs_le_abs_mutate hs hF hkr i j
  · refine ⟨j0, Finset.mem_univ _, Finset.sum_lt_sum
      (fun j _ => abs_le_abs_mutate hs hF hkr j0 j) ⟨r, Finset.mem_univ _, ?_⟩⟩
    exact hc.trans_le (le_abs_self _)

end Core

/-- **Warkentin, Lemma 2.5** (fork case), working form. -/
lemma IsForkAt'.mutate {B : Mat n} (hs : IsSkew B) {r k : Fin n} (hF : IsForkAt' B r)
    (hk : k ≠ r) : IsForkAt' (mutate k B) k ∧ arrowCount B < arrowCount (mutate k B) := by
  rcases in_or_out hs hF.abundant hk with h | h
  · exact ⟨mutate_isForkAt'_of_pos hs hF h, arrowCount_lt_of_pos hs hF h⟩
  · have hs' := isSkew_neg hs
    have hF' := hF.neg hs
    have h' : 0 < (-B) k r := by have := hs k r; simp only [Matrix.neg_apply]; omega
    have h1 := mutate_isForkAt'_of_pos hs' hF' h'
    have h2 := arrowCount_lt_of_pos hs' hF' h'
    rw [mutate_neg] at h1 h2
    have h3 := h1.neg (isSkew_neg (mutate_isSkew hs))
    rw [neg_neg] at h3
    rw [arrowCount_neg, arrowCount_neg] at h2
    exact ⟨h3, h2⟩

/-- **Warkentin, *Exchange graphs via quiver mutation*, Lemma 2.5** (fork case): if the skew quiver
`B` is a fork with point of return `r` and `k ≠ r`, then `μ_k(B)` is a fork with point of return
`k`, and it has strictly more arrows. -/
theorem warkentin_lemma_2_5 {B : Mat n} (hs : IsSkew B) {r k : Fin n} (hF : IsForkAt B r)
    (hk : k ≠ r) : IsForkAt (mutate k B) k ∧ arrowCount B < arrowCount (mutate k B) := by
  rw [isForkAt_iff hs] at hF
  have h := hF.mutate hs hk
  exact ⟨(isForkAt_iff (mutate_isSkew hs) k).2 h.1, h.2⟩

end FNPair

end QuiverMutation
