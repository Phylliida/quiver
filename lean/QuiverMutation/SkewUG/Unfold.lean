import QuiverMutation.UGPattern
import Mathlib.Data.Int.CardIntervalMod

/-!
# Symmetrizable generalized Cartan matrices and their unfolding (SKEWUG, M4)

Setting of milestone M4 (`docs/formalization-survey/skew/BLUEPRINT.md` §8.4): `A : Matrix ι ι ℤ` with
`A i i = 2`, `A i j ≤ 0` (`i ≠ j`), and a symmetrizer `d > 0` with `d i * A i j = d j * A j i` (`SGCM A d`).
The symmetric matrix `DA A d = D·A` carries the form `Q_D x y = xᵀ (D A) y` (`UGFinite.Q (DA A d)`).

The **unfolding** (as in `Skew/UnfoldS.lean`, there for `cartan B`; here for a general symmetrizable GCM
over any finite index type) has vertex set `UV d = Σ i, Fin d_i` and the symmetric GCM `Atil A d`:

* `2` on the diagonal and `0` between distinct vertices of one orbit `O_i = {i} × Fin d_i`;
* between `(i, x)` and `(j, y)`, `i ≠ j`: `-m_ij` if `x ≡ y (mod gcd(d_i, d_j))`, else `0`, where
  `m_ij = |d_i a_ij| / lcm(d_i, d_j)`.

* `rowSum_Atil`: every vertex of `O_i` has `Σ_{w ∈ O_j} Ã_{vw} = a_ij`.
* `Q_lift`: for `x̃ = x ∘ π`, `Q_Ã(x̃, x̃) = Q_D(x, x)`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetrizable generalized Cartan matrix `A` with (positive integer) symmetrizer `d`. -/
structure SGCM (A : Matrix ι ι ℤ) (d : ι → ℤ) : Prop where
  diag : ∀ i, A i i = 2
  off : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ i, 0 < d i
  sym : ∀ i j, d i * A i j = d j * A j i

/-- The symmetrized matrix `D·A` (`(DA)_ij = d_i a_ij`). -/
def DA (A : Matrix ι ι ℤ) (d : ι → ℤ) : Matrix ι ι ℤ := fun i j => d i * A i j

variable {A : Matrix ι ι ℤ} {d : ι → ℤ}

lemma SGCM.DA_symm (h : SGCM A d) (i j : ι) : DA A d i j = DA A d j i := h.sym i j

lemma SGCM.offNonpos (h : SGCM A d) : UGCharge.OffNonpos A := h.off

lemma SGCM.DA_diag (h : SGCM A d) (i : ι) : DA A d i i = 2 * d i := by
  simp only [DA, h.diag]; ring

lemma SGCM.DA_off (h : SGCM A d) (i j : ι) (hij : i ≠ j) : DA A d i j ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (h.pos i).le (h.off i j hij)

lemma SGCM.zero_iff (h : SGCM A d) (i j : ι) : A i j = 0 ↔ A j i = 0 := by
  have h1 := h.sym i j
  have hi := h.pos i
  have hj := h.pos j
  constructor
  · intro e; rw [e, mul_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · omega
    · exact h2
  · intro e; rw [e, mul_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · omega
    · exact h2

/-! ### The unfolding -/

section Unfold

variable (A d)

/-- `d_i` as a natural number. -/
abbrev dn (i : ι) : ℕ := (d i).toNat

/-- The vertex set of the unfolding. -/
abbrev UV := Σ i : ι, Fin (dn d i)

/-- `gcd(d_i, d_j)`. -/
def gc (i j : ι) : ℕ := Nat.gcd (dn d i) (dn d j)

/-- The multiplicity `m_ij = |d_i a_ij| / lcm(d_i, d_j)`. -/
def mlt (i j : ι) : ℤ := |d i * A i j| / (Nat.lcm (dn d i) (dn d j) : ℤ)

/-- The unfolded symmetric generalized Cartan matrix. -/
def Atil : Matrix (UV d) (UV d) ℤ := fun v w =>
  if v = w then 2 else if v.1 = w.1 then 0
  else if (v.2 : ℕ) ≡ (w.2 : ℕ) [MOD gc d v.1 w.1] then -mlt A d v.1 w.1 else 0

/-- The projection `π : UV d → ι`. -/
def lift (x : ι → ℤ) : UV d → ℤ := fun a => x a.1

end Unfold

lemma dn_pos (h : SGCM A d) (i : ι) : 0 < dn d i := by
  have := h.pos i; simp only [dn]; omega

lemma dn_cast (h : SGCM A d) (i : ι) : (dn d i : ℤ) = d i := by
  have := h.pos i; simp only [dn]; omega

lemma gc_comm (i j : ι) : gc d i j = gc d j i := Nat.gcd_comm _ _

lemma abs_d_mul (h : SGCM A d) (i j : ι) : |d i * A i j| = |d j * A j i| := by
  rw [h.sym i j]

lemma mlt_comm (h : SGCM A d) (i j : ι) : mlt A d i j = mlt A d j i := by
  rw [mlt, mlt, abs_d_mul h, Nat.lcm_comm]

lemma mlt_nonneg (i j : ι) : 0 ≤ mlt A d i j := Int.ediv_nonneg (abs_nonneg _) (by positivity)

/-- `m_ij · (d_j / gcd(d_i, d_j)) = |a_ij|`. -/
lemma mlt_mul (h : SGCM A d) (i j : ι) :
    mlt A d i j * ((dn d j / gc d i j : ℕ) : ℤ) = |A i j| := by
  have hi := dn_pos h i
  have hj := dn_pos h j
  set g := gc d i j with hg
  set l := Nat.lcm (dn d i) (dn d j) with hl
  have hgl : g * l = dn d i * dn d j := Nat.gcd_mul_lcm _ _
  have hgj : g ∣ dn d j := Nat.gcd_dvd_right _ _
  have hM : ((l : ℕ) : ℤ) ∣ |d i * A i j| := by
    have h1 : ((dn d i : ℕ) : ℤ) ∣ |d i * A i j| := by
      rw [dn_cast h, abs_mul, abs_of_pos (h.pos i)]; exact Dvd.intro _ rfl
    have h2 : ((dn d j : ℕ) : ℤ) ∣ |d i * A i j| := by
      rw [abs_d_mul h, dn_cast h, abs_mul, abs_of_pos (h.pos j)]; exact Dvd.intro _ rfl
    rw [Int.natCast_dvd] at h1 h2 ⊢
    exact Nat.lcm_dvd h1 h2
  obtain ⟨m, hm⟩ := hM
  have hmlt : mlt A d i j = m := by
    rw [mlt, ← hl, hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.lcm_pos hi hj).ne')]
  obtain ⟨q, hq⟩ := hgj
  have hqd : dn d j / g = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (Nat.gcd_pos_of_pos_left _ hi)
  rw [hmlt, hqd]
  have key : (m * q) * ((dn d i : ℤ) * (dn d j : ℤ)) = |A i j| * ((dn d i : ℤ) * (dn d j : ℤ)) := by
    have e1 : ((dn d i : ℤ) * (dn d j : ℤ)) = (g : ℤ) * (l : ℤ) := by exact_mod_cast hgl.symm
    have e2 : (dn d j : ℤ) = (g : ℤ) * q := by exact_mod_cast hq
    have e3 : (l : ℤ) * m = (dn d i : ℤ) * |A i j| := by
      rw [← hm, dn_cast h, abs_mul, abs_of_pos (h.pos i)]
    calc (m * q) * ((dn d i : ℤ) * (dn d j : ℤ)) = (l * m) * ((g : ℤ) * q) := by rw [e1]; ring
      _ = |A i j| * ((dn d i : ℤ) * (dn d j : ℤ)) := by rw [e3, ← e2]; ring
  have hpos : (0 : ℤ) < (dn d i : ℤ) * (dn d j : ℤ) := by positivity
  exact mul_right_cancel₀ hpos.ne' key

lemma Atil_symm (h : SGCM A d) (v w : UV d) : Atil A d w v = Atil A d v w := by
  unfold Atil
  by_cases hvw : v = w
  · subst hvw; rfl
  · rw [if_neg (Ne.symm hvw), if_neg hvw]
    by_cases h1 : v.1 = w.1
    · rw [if_pos h1.symm, if_pos h1]
    · rw [if_neg (Ne.symm h1), if_neg h1]
      have hg : gc d w.1 v.1 = gc d v.1 w.1 := gc_comm _ _
      have hm : mlt A d w.1 v.1 = mlt A d v.1 w.1 := mlt_comm h _ _
      rw [hg, hm]
      exact if_congr ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩ rfl rfl

lemma Atil_diag (v : UV d) : Atil A d v v = 2 := by simp [Atil]

lemma Atil_off_nonpos (v w : UV d) (hvw : v ≠ w) : Atil A d v w ≤ 0 := by
  unfold Atil
  rw [if_neg hvw]
  split_ifs
  · exact le_rfl
  · exact neg_nonpos.mpr (mlt_nonneg _ _)
  · exact le_rfl

lemma Atil_orbit (v w : UV d) (hvw : v ≠ w) (h1 : v.1 = w.1) : Atil A d v w = 0 := by
  simp [Atil, hvw, h1]

/-- The unfolding is a symmetric generalized Cartan matrix. -/
lemma gcm_Atil (h : SGCM A d) : UGFinite.GCM (Atil A d) where
  diag := Atil_diag
  off := Atil_off_nonpos
  symm v w := (Atil_symm h v w).symm

/-- Row sums over an orbit: `Σ_{y} Ã_{(i,x),(j,y)} = a_ij`. -/
lemma rowSum_Atil (h : SGCM A d) (v : UV d) (j : ι) :
    ∑ y : Fin (dn d j), Atil A d v ⟨j, y⟩ = A v.1 j := by
  obtain ⟨i, x⟩ := v
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single x]
    · simp [Atil, h.diag]
    · intro y _ hyx
      have hne : (⟨i, x⟩ : UV d) ≠ ⟨i, y⟩ := fun h' => hyx (by cases h'; rfl)
      exact Atil_orbit _ _ hne rfl
    · simp
  · have hne : ∀ y : Fin (dn d j), (⟨i, x⟩ : UV d) ≠ ⟨j, y⟩ := fun y h' => hij (congrArg Sigma.fst h')
    simp only [Atil, hne, if_false, hij]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hg : 0 < gc d i j := Nat.gcd_pos_of_pos_left _ (dn_pos h i)
    have hcard : (Finset.univ.filter fun y : Fin (dn d j) => (x : ℕ) ≡ (y : ℕ) [MOD gc d i j]).card =
        dn d j / gc d i j := by
      have hc := Nat.count_modEq_card (b := dn d j) hg (x : ℕ)
      have hmod : dn d j % gc d i j = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
      rw [hmod] at hc
      simp only [Nat.not_lt_zero, if_false, add_zero] at hc
      rw [← hc, Nat.count_eq_card_filter_range]
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
      congr 1
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy.symm⟩
      · rintro ⟨hm, hm'⟩; exact ⟨⟨m, hm⟩, hm'.symm, rfl⟩
    rw [hcard, mul_neg, mul_comm (((dn d j / gc d i j : ℕ) : ℤ)), mlt_mul h i j,
      abs_of_nonpos (h.off i j hij), neg_neg]

/-- Sums over the unfolded vertex set. -/
lemma sum_UV (f : UV d → ℤ) : ∑ a, f a = ∑ i, ∑ y : Fin (dn d i), f ⟨i, y⟩ := Fintype.sum_sigma f

/-- `(Ã x̃)_a = (A x)_{π a}`. -/
lemma Atil_mulVec_lift (h : SGCM A d) (x : ι → ℤ) (a : UV d) :
    ∑ b, Atil A d a b * lift d x b = ∑ j, A a.1 j * x j := by
  rw [sum_UV]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lift]
  rw [← Finset.sum_mul, rowSum_Atil h]

/-- **The unfolded form restricts to `Q_D`**: `Q_Ã(x∘π, x∘π) = Q_D(x, x)`. -/
lemma Q_lift (h : SGCM A d) (x y : ι → ℤ) :
    UGFinite.Q (Atil A d) (lift d x) (lift d y) = UGFinite.Q (DA A d) x y := by
  unfold UGFinite.Q
  have e : ∀ a : UV d, ∑ b, lift d x a * Atil A d a b * lift d y b = ∑ j, x a.1 * A a.1 j * y j := by
    intro a
    have := Atil_mulVec_lift h y a
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [this]; rfl
  rw [Finset.sum_congr rfl fun a _ => e a, sum_UV]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ _z : Fin (dn d i), ∑ j, x i * A i j * y j = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dn_cast h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [DA]; ring

/-- Non-PSD transfers to the unfolding. -/
lemma not_psd_lift (h : SGCM A d) {P : Finset ι} (hP : ¬ UGStrategy.PSDon (DA A d) P) :
    ¬ UGStrategy.PSDon (Atil A d) (Finset.univ.filter fun a : UV d => a.1 ∈ P) := by
  intro hpsd
  apply hP
  intro x hx
  rw [← Q_lift h]
  refine hpsd _ fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact hx _ ha

end SkewUG

end QuiverMutation
