import QuiverMutation.AccelCount
import QuiverMutation.AccelRoots
import QuiverMutation.Descent

/-!
# ACCEL-R on descent states (writeup §8.7: Lemma `consecutive`, Theorem `accelr`)

States satisfy the invariant `DInv` of the descent (roots of `P = P_φ`, a basis, reflections
generating `W`). For a positive pair `x, y`
with `h(x) < h(y)` and `α = (x, y)`, the *macro-move* is the Euclidean division
`(x, y) ↦ (β₁, β₂)`, `β₁ = x - kδ`, `β₂ = δ - β₁`, `δ = y - x`, `k = ⌊h(x)/h(δ)⌋`, if `α = 2` and
`h(y) < 2h(x)`, and `y ↦ ±(y - αx)` otherwise; it is *thick* if it at least halves the product of
the moved heights. A *firing* of `y` at `σ` replaces `y` by `y - pσ` (`p = (y, σ) > 0`) when the
height stays positive; a reduction is a sequence of macro-firings (nonempty compositions of firings)
ending at a *T-position*.

* `thick_of_case2` (F2) and `f3`: a move that changes sign is thick; a move that is not thick has
  `α h(x) < h(y)/2`.
* `consecutive` (Lemma `consecutive`): an episode directly followed by another one at least halves
  the height of its top vector.
* `accelr`: every run of ACCEL-R from a state with heights `≤ H₀`, whose reductions modulo `r`
  vectors use at most `U_r` macro-firings, has at most `nX + Σ_{r=1}^{n-1} U_r (nX + 1)`
  macro-steps, `X = log₂ (H₀/h_min)`.

Runs pass through valid states by definition; that the steps of ACCEL-R preserve validity, and
that runs exist and end at `Π_φ`, is proved in `AccelRun.lean`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

/-- `k`-step chains of a relation. -/
inductive Steps {σ : Type*} (R : σ → σ → Prop) : ℕ → σ → σ → Prop
  | zero (a : σ) : Steps R 0 a a
  | succ {k : ℕ} {a b c : σ} : R a b → Steps R k b c → Steps R (k + 1) a c

section Defs

variable (B : Mat n) (φ : Fin n → ℝ)

/-- Valid states: the invariant of the descent (roots of `P`, a basis, reflections generating
`W`). -/
abbrev Valid (Γ : Fin n → Vec n) : Prop := DInv B φ Γ

/-- The states. -/
abbrev St := {Γ : Fin n → Vec n // Valid B φ Γ}

/-- The quotient of the division of a positive pair with `α = 2`. -/
noncomputable def divK (x y : Vec n) : ℤ := ⌊ev φ x / ev φ (y - x)⌋

/-- The macro-move of a positive pair `x, y` (`h(x) < h(y)`): the new pair. -/
noncomputable def macroNew (x y : Vec n) : Vec n × Vec n :=
  if bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x then
    (x - divK φ x y • (y - x), (y - x) - (x - divK φ x y • (y - x)))
  else (x, normPos φ (y - bil (cartan B) y x • x))

/-- Thick: the product of the moved heights at least halves. -/
def IsThick (x y : Vec n) : Prop :=
  ev φ (macroNew B φ x y).1 * ev φ (macroNew B φ x y).2 ≤ ev φ x * ev φ y / 2

/-- An ordered positive pair. -/
def PosPair (Γ : Fin n → Vec n) (i j : Fin n) : Prop :=
  i ≠ j ∧ 0 < bil (cartan B) (Γ i) (Γ j) ∧ ev φ (Γ i) < ev φ (Γ j)

/-- One firing of `y` at some `σ ∈ S`. -/
def Fire (S : Finset (Fin n)) (y : Fin n) (Γ Γ' : St B φ) : Prop :=
  ∃ σ ∈ S, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) ∧
    (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y) ∧
    Γ'.1 = Function.update Γ.1 y (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ)

/-- T-positions. -/
def TPos (S : Finset (Fin n)) (y : Fin n) (Γ : St B φ) : Prop :=
  (∀ σ ∈ S, bil (cartan B) (Γ.1 y) (Γ.1 σ) ≤ 0) ∨
    ∃ σ ∈ S, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) ∧
      ev φ (Γ.1 y) ≤ (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ)

/-- ACCEL-R on descent states. -/
noncomputable def sys : Sys (St B φ) (Fin n) where
  pos I Γ := ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (cartan B) (Γ.1 i) (Γ.1 j)
  hasThick I Γ := ∃ i ∈ I, ∃ j ∈ I, PosPair B φ Γ.1 i j ∧ IsThick B φ (Γ.1 i) (Γ.1 j)
  thick I Γ Γ' := ∃ i ∈ I, ∃ j ∈ I, PosPair B φ Γ.1 i j ∧ IsThick B φ (Γ.1 i) (Γ.1 j) ∧
    Γ'.1 = Function.update (Function.update Γ.1 i (macroNew B φ (Γ.1 i) (Γ.1 j)).1) j
      (macroNew B φ (Γ.1 i) (Γ.1 j)).2
  top I Γ y := ∀ j ∈ I, ev φ (Γ.1 j) ≤ ev φ (Γ.1 y)
  red S y Γ Γ' k := Steps (Relation.TransGen (Fire B φ S y)) k Γ Γ' ∧ TPos B φ S y Γ'

end Defs

/-! ### Logarithmic heights -/

section Log

variable {hmin : ℝ}

/-- `log₂ (t / h_min)`. -/
noncomputable def L (hmin t : ℝ) : ℝ := Real.logb 2 (t / hmin)

lemma L_mono (hm : 0 < hmin) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : L hmin a ≤ L hmin b :=
  (Real.logb_le_logb (by norm_num) (div_pos ha hm) (div_pos (ha.trans_le hab) hm)).2
    (div_le_div_of_nonneg_right hab hm.le)

lemma L_half (hm : 0 < hmin) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b / 2) :
    L hmin a ≤ L hmin b - 1 := by
  have hb : 0 < b := by linarith
  have h1 := L_mono hm ha hab
  have h2 : L hmin (b / 2) = L hmin b - 1 := by
    unfold L
    rw [show b / 2 / hmin = (b / hmin) / 2 by ring, Real.logb_div (div_pos hb hm).ne' (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  linarith

lemma L_pair (hm : 0 < hmin) {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (h : a' * b' ≤ a * b / 2) :
    L hmin a' + L hmin b' ≤ L hmin a + L hmin b - 1 := by
  have hm0 := hm.ne'
  have e : ∀ u v : ℝ, 0 < u → 0 < v → L hmin u + L hmin v = Real.logb 2 (u * v / (hmin * hmin)) :=
    fun u v hu hv => by
      unfold L
      rw [← Real.logb_mul (div_pos hu hm).ne' (div_pos hv hm).ne']; congr 1; field_simp
  rw [e a' b' ha' hb', e a b ha hb]
  have hpos : 0 < a' * b' / (hmin * hmin) := by positivity
  have h1 : Real.logb 2 (a' * b' / (hmin * hmin)) ≤ Real.logb 2 (a * b / (hmin * hmin) / 2) :=
    (Real.logb_le_logb (by norm_num) hpos (by positivity)).2 (by
      rw [show a * b / (hmin * hmin) / 2 = (a * b / 2) / (hmin * hmin) by ring]
      exact div_le_div_of_nonneg_right h (by positivity))
  have h2 : Real.logb 2 (a * b / (hmin * hmin) / 2) = Real.logb 2 (a * b / (hmin * hmin)) - 1 := by
    rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  linarith

lemma L_nonneg (hm : 0 < hmin) {a : ℝ} (ha : hmin ≤ a) : 0 ≤ L hmin a :=
  Real.logb_nonneg (by norm_num) ((one_le_div hm).2 ha)

end Log

/-! ### The arithmetic of the division -/

lemma division_thick {hx hy : ℝ} (h0 : 0 < hx) (h1 : hx < hy) (h2 : hy < 2 * hx) :
    (hx - ⌊hx / (hy - hx)⌋ * (hy - hx)) *
      ((hy - hx) - (hx - ⌊hx / (hy - hx)⌋ * (hy - hx))) ≤ hx * hy / 2 := by
  have hδ0 : 0 < hy - hx := by linarith
  have hk0 : (0 : ℝ) ≤ ⌊hx / (hy - hx)⌋ := by exact_mod_cast Int.floor_nonneg.2 (div_pos h0 hδ0).le
  have hfl : (⌊hx / (hy - hx)⌋ : ℝ) ≤ hx / (hy - hx) := Int.floor_le _
  have hfl2 : hx / (hy - hx) < ⌊hx / (hy - hx)⌋ + 1 := Int.lt_floor_add_one _
  have hA : (⌊hx / (hy - hx)⌋ : ℝ) * (hy - hx) ≤ hx := by rw [le_div_iff₀ hδ0] at hfl; linarith
  have hB : hx < (⌊hx / (hy - hx)⌋ + 1) * (hy - hx) := by rw [div_lt_iff₀ hδ0] at hfl2; linarith
  set k : ℝ := ((⌊hx / (hy - hx)⌋ : ℤ) : ℝ)
  have ha : 0 ≤ hx - k * (hy - hx) := by linarith
  have hb : 0 ≤ (hy - hx) - (hx - k * (hy - hx)) := by nlinarith
  have hb2 : (hy - hx) - (hx - k * (hy - hx)) ≤ hx := by nlinarith
  have ha2 : hx - k * (hy - hx) ≤ hy / 2 := by nlinarith
  calc (hx - k * (hy - hx)) * ((hy - hx) - (hx - k * (hy - hx))) ≤ (hy / 2) * hx :=
        mul_le_mul ha2 hb2 hb (by linarith)
    _ = hx * hy / 2 := by ring

section Facts

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)
include hB hgen hw0 hP

omit hB hgen hw0 hP in
lemma ev_sub' (x y : Vec n) : ev φ (y - x) = ev φ y - ev φ x := by
  simp only [sub_eq_add_neg, ev_add, ev_neg]

omit hB hgen hw0 hP in
lemma ev_macro_div {x y : Vec n} :
    ev φ (x - divK φ x y • (y - x)) = ev φ x - divK φ x y * (ev φ y - ev φ x) ∧
    ev φ ((y - x) - (x - divK φ x y • (y - x))) =
      (ev φ y - ev φ x) - (ev φ x - divK φ x y * (ev φ y - ev φ x)) := by
  simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; constructor <;> push_cast <;> ring

/-- **(F2)**: a positive pair whose move changes sign has a thick macro-move. -/
theorem thick_of_case2 {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hα : 0 < bil (cartan B) y x) (hxy : ev φ x < ev φ y)
    (hneg : ev φ y - bil (cartan B) y x * ev φ x < 0) : IsThick B φ x y := by
  have hS := isCartanLike_cartan hB
  have hx0 := hx.2
  unfold IsThick macroNew
  by_cases hd : bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x
  · rw [if_pos hd]
    obtain ⟨e1, e2⟩ := ev_macro_div (φ := φ) (x := x) (y := y)
    rw [e1, e2]; unfold divK; rw [ev_sub']
    exact division_thick hx0 hxy hd.2
  · rw [if_neg hd]
    have hα3 : 3 ≤ bil (cartan B) y x := by
      by_contra h
      have : bil (cartan B) y x = 1 ∨ bil (cartan B) y x = 2 := by omega
      rcases this with h1 | h2
      · rw [h1] at hneg; push_cast at hneg; linarith
      · rw [h2] at hneg; push_cast at hneg
        exact hd ⟨h2, by linarith⟩
    have hev : ev φ (y - bil (cartan B) y x • x) = ev φ y - bil (cartan B) y x * ev φ x := by
      simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
    have hn : normPos φ (y - bil (cartan B) y x • x) = bil (cartan B) y x • x - y := by
      unfold normPos; rw [if_pos (by rw [hev]; exact hneg)]; abel
    have hzroot : IsRealRoot (cartan B) (bil (cartan B) y x • x - y) := by
      have h := ((hx.1.reflMat_isW hS).isRealRoot hy.1).neg hS
      rw [reflMat_mulVec, bil_comm hS] at h
      rwa [show -(y - bil (cartan B) y x • x) = bil (cartan B) y x • x - y by abel] at h
    have hzev : ev φ (bil (cartan B) y x • x - y) = bil (cartan B) y x * ev φ x - ev φ y := by
      simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
    have hz : bil (cartan B) y x • x - y ∈ PosSys B φ := ⟨hzroot, by rw [hzev]; linarith⟩
    have hb := f2_bound hB hw0 hP hgen hx hy hne hα3 hxy hz
    simp only
    rw [hn]
    have hz2 : ev φ (bil (cartan B) y x • x - y) ≤ ev φ y / 2 := by linarith [hz.2, hy.2]
    calc ev φ x * ev φ (bil (cartan B) y x • x - y) ≤ ev φ x * (ev φ y / 2) :=
          mul_le_mul_of_nonneg_left hz2 hx0.le
      _ = ev φ x * ev φ y / 2 := by ring

/-- **(F3)**: a positive pair whose macro-move is not thick has `α h(x) < h(y)/2`. -/
theorem f3 {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hα : 0 < bil (cartan B) y x) (hxy : ev φ x < ev φ y) (hnt : ¬ IsThick B φ x y) :
    bil (cartan B) y x * ev φ x < ev φ y / 2 := by
  have hx0 := hx.2
  by_cases hneg : ev φ y - bil (cartan B) y x * ev φ x < 0
  · exact absurd (thick_of_case2 hB hgen hw0 hP hx hy hne hα hxy hneg) hnt
  push Not at hneg
  have hd : ¬ (bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x) := by
    rintro ⟨h2, h3⟩
    apply hnt
    unfold IsThick macroNew
    rw [if_pos ⟨h2, h3⟩]
    obtain ⟨e1, e2⟩ := ev_macro_div (φ := φ) (x := x) (y := y)
    rw [e1, e2]; unfold divK; rw [ev_sub']
    exact division_thick hx0 hxy h3
  have hev : ev φ (y - bil (cartan B) y x • x) = ev φ y - bil (cartan B) y x * ev φ x := by
    simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
  have hn : ev φ (normPos φ (y - bil (cartan B) y x • x)) = ev φ y - bil (cartan B) y x * ev φ x := by
    rw [ev_normPos, hev, abs_of_nonneg hneg]
  unfold IsThick macroNew at hnt
  rw [if_neg hd] at hnt
  simp only at hnt
  rw [hn] at hnt
  push Not at hnt
  nlinarith

/-- Macro-moves never raise heights. -/
lemma macro_le {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hα : 0 < bil (cartan B) y x) (hxy : ev φ x < ev φ y) :
    ev φ (macroNew B φ x y).1 ≤ ev φ x ∧ ev φ (macroNew B φ x y).2 ≤ ev φ y := by
  have hx0 := hx.2
  unfold macroNew
  by_cases hd : bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x
  · rw [if_pos hd]
    obtain ⟨e1, e2⟩ := ev_macro_div (φ := φ) (x := x) (y := y)
    simp only
    rw [e1, e2]
    unfold divK
    rw [ev_sub']
    set δ := ev φ y - ev φ x
    have hδ0 : 0 < δ := by simp only [δ]; linarith
    have hk0 : (0 : ℝ) ≤ ⌊ev φ x / δ⌋ := by exact_mod_cast Int.floor_nonneg.2 (div_pos hx0 hδ0).le
    have hfl : (⌊ev φ x / δ⌋ : ℝ) ≤ ev φ x / δ := Int.floor_le _
    have hA : (⌊ev φ x / δ⌋ : ℝ) * δ ≤ ev φ x := by rw [le_div_iff₀ hδ0] at hfl; linarith
    constructor
    · nlinarith
    · simp only [δ] at hA ⊢; nlinarith
  · rw [if_neg hd]
    refine ⟨le_rfl, ?_⟩
    simp only
    have hev : ev φ (y - bil (cartan B) y x • x) = ev φ y - bil (cartan B) y x * ev φ x := by
      simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
    rw [ev_normPos, hev]
    have hαR : (0 : ℝ) < bil (cartan B) y x := by exact_mod_cast hα
    rcases le_or_gt 0 (ev φ y - bil (cartan B) y x * ev φ x) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · -- the move changes sign: `α ≥ 3` and (F2)
      have ht := thick_of_case2 hB hgen hw0 hP hx hy hne hα hxy h
      unfold IsThick macroNew at ht
      rw [if_neg hd] at ht
      simp only at ht
      rw [ev_normPos, hev] at ht
      rw [abs_of_neg h] at ht ⊢
      nlinarith

end Facts

/-! ### Runs: frames, heights and the potential -/

/-- The potential `Ψ = Σ_i log₂ (h(γ_i)/h_min)`. -/
noncomputable def Psi (B : Mat n) (φ : Fin n → ℝ) (hmin : ℝ) (Γ : St B φ) : ℝ :=
  ∑ i, L hmin (ev φ (Γ.1 i))

section Run

variable {B : Mat n} {φ : Fin n → ℝ} {hmin : ℝ}

lemma psi_sub_single {Γ Γ' : St B φ} {y : Fin n} (hfr : ∀ k, k ≠ y → Γ'.1 k = Γ.1 k) :
    Psi B φ hmin Γ' - Psi B φ hmin Γ = L hmin (ev φ (Γ'.1 y)) - L hmin (ev φ (Γ.1 y)) := by
  unfold Psi
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y]
  · intro k _ hk; rw [hfr k hk, sub_self]
  · intro h; exact absurd (Finset.mem_univ y) h

lemma psi_sub_pair {Γ Γ' : St B φ} {i j : Fin n} (hij : i ≠ j)
    (hfr : ∀ k, k ≠ i → k ≠ j → Γ'.1 k = Γ.1 k) :
    Psi B φ hmin Γ' - Psi B φ hmin Γ = (L hmin (ev φ (Γ'.1 i)) - L hmin (ev φ (Γ.1 i))) +
      (L hmin (ev φ (Γ'.1 j)) - L hmin (ev φ (Γ.1 j))) := by
  unfold Psi
  rw [← Finset.sum_sub_distrib]
  have hsub : ∑ k, (L hmin (ev φ (Γ'.1 k)) - L hmin (ev φ (Γ.1 k))) =
      ∑ k ∈ ({i, j} : Finset (Fin n)), (L hmin (ev φ (Γ'.1 k)) - L hmin (ev φ (Γ.1 k))) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hfr k hk.1 hk.2, sub_self]
  rw [hsub, Finset.sum_pair hij]

lemma fire_frame {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} (h : Fire B φ S y Γ Γ') :
    (∀ k, k ≠ y → Γ'.1 k = Γ.1 k) ∧ ev φ (Γ'.1 y) ≤ ev φ (Γ.1 y) := by
  obtain ⟨σ, -, hp, -, he⟩ := h
  refine ⟨fun k hk => by rw [he, Function.update_of_ne hk], ?_⟩
  rw [he, Function.update_self]
  simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
  have h1 := (Γ.2.pos σ).2
  have h2 : (0 : ℝ) < bil (cartan B) (Γ.1 y) (Γ.1 σ) := by exact_mod_cast hp
  nlinarith

lemma tg_frame {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ}
    (h : Relation.TransGen (Fire B φ S y) Γ Γ') :
    (∀ k, k ≠ y → Γ'.1 k = Γ.1 k) ∧ ev φ (Γ'.1 y) ≤ ev φ (Γ.1 y) := by
  induction h with
  | single h => exact fire_frame h
  | tail _ hbc ih =>
    obtain ⟨h1, h2⟩ := fire_frame hbc
    exact ⟨fun k hk => (h1 k hk).trans (ih.1 k hk), h2.trans ih.2⟩

lemma steps_frame {S : Finset (Fin n)} {y : Fin n} {k : ℕ} {Γ Γ' : St B φ}
    (h : Steps (Relation.TransGen (Fire B φ S y)) k Γ Γ') :
    (∀ k, k ≠ y → Γ'.1 k = Γ.1 k) ∧ ev φ (Γ'.1 y) ≤ ev φ (Γ.1 y) := by
  induction h with
  | zero => exact ⟨fun _ _ => rfl, le_rfl⟩
  | succ hab _ ih =>
    obtain ⟨h1, h2⟩ := tg_frame hab
    exact ⟨fun k hk => (ih.1 k hk).trans (h1 k hk), ih.2.trans h2⟩

variable (hB : IsSkew B) (hgen : Generic B φ) {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0)
include hB hgen hw0 hP

/-- Runs change only the indices of their call and never raise heights. -/
lemma call_frame {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ' : St B φ} {c t d : ℕ} {s : Bool}
    (h : Call (sys B φ) U I Γ Γ' c t d s) :
    (∀ k, k ∉ I → Γ'.1 k = Γ.1 k) ∧ ∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k) := by
  induction h with
  | done _ => exact ⟨fun _ _ => rfl, fun _ => le_rfl⟩
  | @thick I Γ Γ1 Γ2 c t d s hth _ ih =>
    obtain ⟨i, hi, j, hj, ⟨hij, hα, hlt⟩, -, he⟩ := hth
    have hne : Γ.1 i ≠ Γ.1 j := ne_of_unimod Γ.2.unimod hij
    have hα' : 0 < bil (cartan B) (Γ.1 j) (Γ.1 i) := by
      rw [bil_comm (isCartanLike_cartan hB)]; exact hα
    obtain ⟨m1, m2⟩ := macro_le hB hgen hw0 hP (Γ.2.pos i) (Γ.2.pos j) hne hα' hlt
    refine ⟨fun k hk => ?_, fun k => (ih.2 k).trans ?_⟩
    · rw [ih.1 k hk, he, Function.update_of_ne (fun e => hk (by rw [e]; exact hj)),
        Function.update_of_ne (fun e => hk (by rw [e]; exact hi))]
    · rw [he]
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact m2
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki; rw [Function.update_self]; exact m1
        · rw [Function.update_of_ne hki]
  | @episode I Γ Γ1 Γ2 Γ3 y c1 t1 d1 k c2 t2 d2 s1 s2 _ _ _ hy _ _ hr _ _ ih1 ih2 =>
    obtain ⟨hs, -⟩ := hr
    obtain ⟨f2, m2⟩ := steps_frame hs
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · have hky : k ≠ y := fun e => hk (by rw [e]; exact hy)
      rw [ih2.1 k hk, f2 k hky, ih1.1 k (fun h => hk (Finset.mem_of_mem_erase h))]
    · refine (ih2.2 k).trans ?_
      by_cases hky : k = y
      · subst hky; exact m2.trans (ih1.2 k)
      · rw [f2 k hky]; exact ih1.2 k

omit hB hgen hw0 hP in
/-- Thick steps lower the potential by `1`. -/
lemma psi_thick (hm : 0 < hmin) {I : Finset (Fin n)} {Γ Γ' : St B φ}
    (h : (sys B φ).thick I Γ Γ') : Psi B φ hmin Γ' ≤ Psi B φ hmin Γ - 1 := by
  obtain ⟨i, -, j, -, ⟨hij, -, -⟩, hthick, he⟩ := h
  have hi' : Γ'.1 i = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by
    rw [he, Function.update_of_ne hij, Function.update_self]
  have hj' : Γ'.1 j = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by
    rw [he, Function.update_self]
  have hfr : ∀ k, k ≠ i → k ≠ j → Γ'.1 k = Γ.1 k := fun k hki hkj => by
    rw [he, Function.update_of_ne hkj, Function.update_of_ne hki]
  have hd := psi_sub_pair (hmin := hmin) hij hfr
  have hp := L_pair hm (Γ.2.pos i).2 (Γ.2.pos j).2 (Γ'.2.pos i).2 (Γ'.2.pos j).2
    (by rw [hi', hj']; exact hthick)
  linarith

omit hB hgen hw0 hP in
/-- Reductions do not raise the potential. -/
lemma psi_red (hm : 0 < hmin) {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} {k : ℕ}
    (h : (sys B φ).red S y Γ Γ' k) : Psi B φ hmin Γ' ≤ Psi B φ hmin Γ := by
  obtain ⟨f, m⟩ := steps_frame h.1
  have hd := psi_sub_single (hmin := hmin) f
  have := L_mono hm (Γ'.2.pos y).2 m
  linarith

/-- **Lemma `consecutive`.** -/
theorem consecutive (hm : 0 < hmin) {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ1 Γ2 : St B φ}
    {y : Fin n} {k c1 t1 d1 : ℕ} {s1 : Bool} (htop : (sys B φ).top I Γ y) (hy : y ∈ I)
    (hsub : Call (sys B φ) U (I.erase y) Γ Γ1 c1 t1 d1 s1) (hr : (sys B φ).red (I.erase y) y Γ1 Γ2 k)
    (hpos : (sys B φ).pos I Γ2) (hnt : ¬ (sys B φ).hasThick I Γ2) :
    Psi B φ hmin Γ2 ≤ Psi B φ hmin Γ1 - 1 := by
  have hS := isCartanLike_cartan hB
  obtain ⟨hfr1, hmono1⟩ := call_frame hB hgen hw0 hP hsub
  have hdone := hsub.end_done
  obtain ⟨hsteps, hT⟩ := hr
  have hfr2 := (steps_frame hsteps).1
  -- a positive pair at `Γ₂` involves `y`
  obtain ⟨σ, hσ, hpσ⟩ : ∃ σ ∈ I.erase y, 0 < bil (cartan B) (Γ2.1 y) (Γ2.1 σ) := by
    obtain ⟨i, hi, j, hj, hij, hp⟩ := hpos
    by_cases hiy : i = y
    · subst hiy; exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, hp⟩
    by_cases hjy : j = y
    · subst hjy; exact ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, by rw [bil_comm hS]; exact hp⟩
    exfalso; apply hdone
    refine ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, j, Finset.mem_erase.2 ⟨hjy, hj⟩, hij, ?_⟩
    rw [← hfr2 i hiy, ← hfr2 j hjy]; exact hp
  rcases hT with hall | ⟨σ', hσ', hp, hle⟩
  · exact absurd (hall σ hσ) (not_le.2 hpσ)
  have hσy : σ' ≠ y := (Finset.mem_erase.1 hσ').1
  have hσI : σ' ∈ I := (Finset.mem_erase.1 hσ').2
  set x := Γ2.1 y
  set z := Γ2.1 σ'
  have hx := Γ2.2.pos y
  have hz := Γ2.2.pos σ'
  have hxz : x ≠ z := ne_of_unimod Γ2.2.unimod (Ne.symm hσy)
  have hp' : 0 < bil (cartan B) z x := by rw [bil_comm hS]; exact hp
  have hne := heights_ne hB hw0 hP hgen hz hx (Ne.symm hxz) hp
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- `h(σ') < h(y_e)`: the move changes sign, hence is thick
    exfalso
    have hroot : IsRealRoot (cartan B) (x - bil (cartan B) x z • z) := by
      have := (hz.1.reflMat_isW hS).isRealRoot hx.1
      rwa [reflMat_mulVec, bil_comm hS] at this
    have hev : ev φ (x - bil (cartan B) x z • z) = ev φ x - bil (cartan B) x z * ev φ z := by
      simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
    have hneg : ev φ x - bil (cartan B) x z * ev φ z < 0 := by
      have h0 := hgen _ hroot
      rw [hev] at h0
      exact lt_of_le_of_ne (by linarith) h0
    exact hnt ⟨σ', hσI, y, hy, ⟨hσy, hp', hlt⟩,
      thick_of_case2 hB hgen hw0 hP hz hx (Ne.symm hxz) hp hlt hneg⟩
  · -- `h(y_e) < h(σ')`: (F3)
    have hnt' : ¬ IsThick B φ x z := fun ht => hnt ⟨y, hy, σ', hσI, ⟨Ne.symm hσy, hp, hlt⟩, ht⟩
    have h3 := f3 hB hgen hw0 hP hx hz hxz hp' hlt hnt'
    have hp1 : (1 : ℝ) ≤ bil (cartan B) z x := by exact_mod_cast hp'
    have hx0 := hx.2
    have hhalf : ev φ x < ev φ z / 2 := by nlinarith
    have hz1 : ev φ z ≤ ev φ (Γ.1 y) := by
      rw [show z = Γ1.1 σ' from hfr2 σ' hσy]
      exact (hmono1 σ').trans (htop σ' hσI)
    have hy1 : Γ1.1 y = Γ.1 y := hfr1 y (Finset.notMem_erase y I)
    have hd := psi_sub_single (hmin := hmin) hfr2
    have hL := L_half hm hx0 (show ev φ x ≤ ev φ (Γ1.1 y) / 2 by rw [hy1]; linarith)
    linarith

/-- **Theorem `accelr`** (count): every run of ACCEL-R from a state with heights `≤ H₀` uses at
most `nX + Σ_{r=1}^{|I|-1} U_r · (nX + 1)` macro-steps, `X = log₂ (H₀/h_min)`. -/
theorem accelr (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {U : ℕ → ℕ}
    {I : Finset (Fin n)} {Γ Γ' : St B φ} {c t d : ℕ} {s : Bool}
    (h : Call (sys B φ) U I Γ Γ' c t d s) {H0 : ℝ} (hH0 : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    (c : ℝ) ≤ n * L hmin H0 + usum U I.card * (n * L hmin H0 + 1) := by
  refine accel_count (Psi B φ hmin) (fun I Γ Γ1 h => psi_thick hm h)
    (fun S y Γ Γ1 k h => psi_red hm h)
    (fun I Γ y Γ1 Γ2 k c1 t1 d1 s1 htop hy hsub hr hp hnt =>
      consecutive hB hgen hw0 hP hm htop hy hsub hr hp hnt)
    (fun Γ => Finset.sum_nonneg fun i _ => L_nonneg hm (hmle _ (Γ.2.pos i))) ?_ h
  unfold Psi
  calc ∑ i, L hmin (ev φ (Γ.1 i)) ≤ ∑ _i : Fin n, L hmin H0 :=
        Finset.sum_le_sum fun i _ => L_mono hm (Γ.2.pos i).2 (hH0 i)
    _ = n * L hmin H0 := by simp

end Run

end Accel

end QuiverMutation
