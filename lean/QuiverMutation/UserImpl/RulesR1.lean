import QuiverMutation.UserImpl.RulesRoots
import QuiverMutation.SevenCycles

/-!
# Rule R1 (isotropic pair) and its soundness

`TERMINATION-PROOF.md` §6. Two vectors `x, y` of a state with `|A(x,y)| ≥ 3` (`A = U + Uᵀ`) and
`D(x,y) = ψ(x)² + ψ(y)² − A(x,y) ψ(x) ψ(y) = 0` (equivalently `ψ(x − μy) = 0` for a root `μ` of
`μ² − A(x,y)μ + 1`) fire the rule.

Soundness (`not_psiFinite_of_r1`): then `PsiFinite (U + Uᵀ) ψ` fails, so by Lemma 6.1(a) the run never reaches an
obtuse state with positive heights. Proof: with `a = A(x,y)` and `T = s_x s_y`,
`T(αx + βy) = ((a²−1)α + aβ) x + (−aα − β) y` (`refl_pair_apply`), and `D = 0` gives `ψ(T w) = ν ψ(w)` on the span
with `ν = (aψ(x) − ψ(y))/ψ(y)`. The swapped ratio `ν' = (aψ(y) − ψ(x))/ψ(x)` satisfies `ν ν' = 1`, and `|ν| ≠ 1`
because `|a| ≥ 3`. So for the pair ordered with `|ν| < 1`, the real roots `T^k x` have `|ψ| = |ν|^k |ψ(x)| ≤ |ψ(x)|`
and are pairwise distinct: `R_{|ψ(x)|}` is infinite.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **Rule R1** at the family `C`. -/
def R1Fires (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ i j, i ≠ j ∧ 3 ≤ |bil (U + Uᵀ) (C i) (C j)| ∧
    ev ψ (C i) ^ 2 + ev ψ (C j) ^ 2 - bil (U + Uᵀ) (C i) (C j) * ev ψ (C i) * ev ψ (C j) = 0

section Orbit

variable {S : Mat n} (hS : IsCartanLike S) {ψ : Fin n → ℝ}

omit hS in
lemma refl_comb (v w : Vec n) (c d : ℤ) :
    reflMat S v *ᵥ (c • v + d • w) = (c - (c * bil S v v + d * bil S v w)) • v + d • w := by
  rw [reflMat_mulVec, bil_comb_right]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

include hS in
/-- `s_x s_y (αx + βy) = ((a²−1)α + aβ) x + (−aα − β) y`, `a = A(x,y)`. -/
lemma refl_pair_apply {x y : Vec n} (hx : bil S x x = 2) (hy : bil S y y = 2) (α β : ℤ) :
    reflMat S x *ᵥ (reflMat S y *ᵥ (α • x + β • y)) =
      ((bil S x y ^ 2 - 1) * α + bil S x y * β) • x + (-(bil S x y) * α - β) • y := by
  rw [add_comm (α • x), refl_comb, hy, bil_comm hS y x, add_comm _ (α • x), refl_comb, hx]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit hS in
lemma ev_comb (x y : Vec n) (α β : ℤ) : ev ψ (α • x + β • y) = α * ev ψ x + β * ev ψ y := by
  rw [ev_add, ev_smul, ev_smul]

include hS in
/-- **The core of R1**: for the pair ordered with `|ν| < 1`, `R_{|ψ(x)|}` is infinite. -/
theorem not_psiFinite_of_r1_core {x y : Vec n} (hx : IsRealRoot S x) (hy : IsRealRoot S y)
    (hD : ev ψ x ^ 2 + ev ψ y ^ 2 - bil S x y * ev ψ x * ev ψ y = 0) (hpy : ev ψ y ≠ 0)
    (hν : |(bil S x y * ev ψ x - ev ψ y) / ev ψ y| < 1) : ¬ PsiFinite S ψ := by
  intro hPF
  set a := bil S x y with ha
  set px := ev ψ x with hpxdef
  set py := ev ψ y with hpydef
  set ν := (a * px - py) / py with hνdef
  have hxx := hx.bil_self hS
  have hyy := hy.bil_self hS
  have hpx : px ≠ 0 := hPF.1 x hx
  set T := reflMat S x * reflMat S y with hTdef
  have hT : IsW S T := (hx.reflMat_isW hS).comp (hy.reflMat_isW hS)
  have hTk : ∀ k : ℕ, IsW S (T ^ k) := by
    intro k
    induction k with
    | zero => simpa using (IsW.one : IsW S 1)
    | succ k ih => rw [pow_succ']; exact hT.comp ih
  -- the orbit stays in the span and `ψ` scales by `ν`
  have horbit : ∀ k : ℕ, ∃ α β : ℤ, T ^ k *ᵥ x = α • x + β • y ∧ ev ψ (T ^ k *ᵥ x) = ν ^ k * px := by
    intro k
    induction k with
    | zero => exact ⟨1, 0, by simp, by simp [hpxdef]⟩
    | succ k ih =>
      obtain ⟨α, β, hab, hev⟩ := ih
      have hvec : T ^ (k + 1) *ᵥ x = ((a ^ 2 - 1) * α + a * β) • x + (-a * α - β) • y := by
        rw [pow_succ', ← mulVec_mulVec, hab, hTdef, ← mulVec_mulVec, refl_pair_apply hS hxx hyy]
      refine ⟨_, _, hvec, ?_⟩
      rw [hvec, ev_comb]
      rw [hab, ev_comb] at hev
      have hpow : ν ^ (k + 1) * px = ν * (ν ^ k * px) := by ring
      rw [hpow, ← hev, hνdef]
      field_simp
      push_cast
      linear_combination (-(α : ℝ) * a) * hD
  choose αs βs hspan hev using horbit
  have hroot : ∀ k : ℕ, IsRealRoot S (T ^ k *ᵥ x) := fun k => (hTk k).isRealRoot hx
  have hν0 : ν ≠ 0 := by
    intro h0
    apply hPF.1 _ (hroot 1)
    rw [hev 1, h0]; simp
  have habs0 : 0 < |ν| := abs_pos.2 hν0
  -- the orbit is injective
  have hinj : Function.Injective fun k : ℕ => T ^ k *ᵥ x := by
    intro k m hkm
    have h1 : ν ^ k * px = ν ^ m * px := by rw [← hev k, ← hev m]; exact congrArg (ev ψ) hkm
    have h2 : |ν| ^ k = |ν| ^ m := by
      rw [← abs_pow, ← abs_pow, mul_right_cancel₀ hpx h1]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := pow_lt_pow_right_of_lt_one₀ habs0 hν h; linarith
    · have := pow_lt_pow_right_of_lt_one₀ habs0 hν h; linarith
  have hinf := Set.infinite_range_of_injective hinj
  apply hinf
  refine (hPF.2 |px|).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨hroot k, ?_⟩
  rw [hev k, abs_mul, abs_pow]
  have : |ν| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hν.le
  nlinarith [abs_nonneg px]

include hS in
/-- **Soundness of R1**: an isotropic pair of real roots with `|A(x,y)| ≥ 3` and `D(x,y) = 0` makes `PsiFinite`
fail. -/
theorem not_psiFinite_of_r1 {x y : Vec n} (hx : IsRealRoot S x) (hy : IsRealRoot S y)
    (h3 : 3 ≤ |bil S x y|) (hD : ev ψ x ^ 2 + ev ψ y ^ 2 - bil S x y * ev ψ x * ev ψ y = 0) :
    ¬ PsiFinite S ψ := by
  intro hPF
  have hpx := hPF.1 x hx
  have hpy := hPF.1 y hy
  set a := bil S x y with ha
  set px := ev ψ x
  set py := ev ψ y
  set ν := (a * px - py) / py with hνdef
  set ν' := (a * py - px) / px with hν'def
  have ha2 : (9 : ℝ) ≤ (a : ℝ) ^ 2 := by
    have h : (9 : ℤ) ≤ a ^ 2 := by
      have := abs_mul_abs_self a
      nlinarith [abs_nonneg a]
    exact_mod_cast h
  have hνν' : ν * ν' = 1 := by
    rw [hνdef, hν'def, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hpy hpx)]
    linear_combination (-(a : ℝ)) * hD
  have hν1 : |ν| ≠ 1 := by
    intro h1
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h
    · rw [hνdef, div_eq_one_iff_eq hpy] at h
      have e1 : (a : ℝ) * px = 2 * py := by linarith
      have e2 : px ^ 2 = py ^ 2 := by
        have h' : (a : ℝ) * px * py = 2 * py ^ 2 := by rw [e1]; ring
        linarith
      have e3 : ((a : ℝ) ^ 2 - 4) * px ^ 2 = 0 := by
        have h' : ((a : ℝ) * px) ^ 2 = (2 * py) ^ 2 := by rw [e1]
        linear_combination h' - 4 * e2
      rcases mul_eq_zero.1 e3 with h4 | h4
      · nlinarith
      · exact hpx (pow_eq_zero_iff (by norm_num) |>.1 h4)
    · rw [hνdef, div_eq_iff hpy] at h
      have : (a : ℝ) * px = 0 := by linarith
      rcases mul_eq_zero.1 this with h4 | h4
      · rw [h4] at ha2; norm_num at ha2
      · exact hpx h4
  rcases lt_or_gt_of_ne hν1 with hlt | hgt
  · exact not_psiFinite_of_r1_core hS hx hy hD hpy hlt hPF
  · have hlt' : |ν'| < 1 := by
      have h := congrArg abs hνν'
      rw [abs_mul, abs_one] at h
      nlinarith [abs_nonneg ν']
    refine not_psiFinite_of_r1_core hS hy hx ?_ hpx ?_ hPF
    · rw [bil_comm hS y x]; linear_combination hD
    · rw [bil_comm hS y x]; exact hlt'

end Orbit

/-- **R1 at a state of the adjacent descent**: if R1 fires at a state reached by `AStep`s, `PsiFinite` fails. -/
theorem not_psiFinite_of_r1Fires {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (AStep U ψ) (initFamily ψ) C) (h : R1Fires U ψ C) :
    ¬ PsiFinite (U + Uᵀ) ψ := by
  obtain ⟨i, j, hij, h3, hD⟩ := h
  have hn : 2 ≤ n := by
    by_contra hn
    push Not at hn
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  exact not_psiFinite_of_r1 (isCartanLike_symm_of_unitri hU) (isRealRoot_of_astep hU hn hreach i)
    (isRealRoot_of_astep hU hn hreach j) h3 hD

end QuiverMutation.UserImpl
