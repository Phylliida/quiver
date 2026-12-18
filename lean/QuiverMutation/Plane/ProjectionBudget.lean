import QuiverMutation.Plane.Budget

/-!
# Small heights and the existing sweep bound

This is the local-to-global counting step for the projected variant, not a
verification of a solver. The hypotheses concern *tested* data, so this step
needs neither a valid frame nor algebraicity. We assume the within-epoch
barrier bound, just as `SweepCount` does. Only a label charged for a restart
needs a lower scale. Its other heights may be arbitrarily close to zero.
-/
namespace QuiverMutation.Plane.Projected
variable {n : ℕ} {r μ : ℝ}

/-- The two coordinates are the *scaled* A and F of the supplement. -/
structure Point where
  a : ℝ
  f : ℝ

def Point.h (x : Point) : ℝ := x.a + x.f

def Point.checked (x : Point) (μ : ℝ) : Prop := μ^2 ≤ |x.a * x.f|

/-- The half-open period `1/r ≤ -a/f < r`, without division. -/
def Point.central (x : Point) (r : ℝ) : Prop :=
  x.a * x.f < 0 ∧ |x.f| ≤ r * |x.a| ∧ |x.a| < r * |x.f|

noncomputable def scale (r μ : ℝ) := (r - 1) * μ / r

lemma scale_pos (hr : 1 < r) (hm : 0 < μ) : 0 < scale r μ := by
  unfold scale
  exact div_pos (mul_pos (by linarith) hm) (by linarith)

private lemma close_ratio {a b : ℝ} (hr : 1 < r) (hb : 0 ≤ b)
    (large : μ ≤ a ∨ μ ≤ b) (small : a - b < scale r μ) : a < r*b := by
  by_contra! bad
  have hba : b ≤ a := le_trans (by nlinarith : b ≤ r*b) bad
  have ha : μ ≤ a := large.elim id (fun h => h.trans hba)
  unfold scale at small
  rw [lt_div_iff₀ (by linarith : 0 < r)] at small
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.le)]

theorem central_of_small (hr : 1 < r) (hm : 0 < μ) {x : Point}
    (ok : x.checked μ) (pos : 0 ≤ x.h) (small : x.h < scale r μ) : x.central r := by
  unfold Point.checked at ok
  have mag : μ ≤ |x.a| ∨ μ ≤ |x.f| := by
    rw [abs_mul] at ok
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_right bad.2 hm,
      mul_le_mul_of_nonneg_right bad.1.le (abs_nonneg x.f)]
  have s : |x.a + x.f| < scale r μ := (abs_of_nonneg pos).trans_lt small
  have sign : x.a * x.f < 0 := by
    by_contra! nn
    rw [abs_of_nonneg nn] at ok
    have lt : x.h < μ := small.trans (by
      unfold scale
      rw [div_lt_iff₀ (by linarith : 0 < r)]
      nlinarith)
    unfold Point.h at pos lt
    nlinarith [sq_nonneg (x.a - x.f)]
  have d : |x.a| - |x.f| < scale r μ := by
    have z := abs_add_le (x.a+x.f) (-x.f)
    rw [add_neg_cancel_right, abs_neg] at z
    linarith
  have e : |x.f| - |x.a| < scale r μ := by
    have z := abs_add_le (x.a+x.f) (-x.a)
    rw [add_comm x.a, add_neg_cancel_right, abs_neg] at z
    linarith [show |x.f+x.a| < scale r μ by rwa [add_comm]]
  exact ⟨sign,(close_ratio hr (abs_nonneg _) mag.symm e).le,
    close_ratio hr (abs_nonneg _) mag d⟩

/-- Local evidence at an exchange changing the charged label. Its height
at that exchange is at most its earlier reference `H`. For an ordinary move
all three heights are bounded by H. For a division the positive height of
`d = w-v` lies below BOTH inputs, even before any quotient is computed. -/
inductive Charge (r μ H : ℝ) : Prop where
  | ordinary (x y z : Point)
      (hx : x.checked μ ∧ 0 ≤ x.h ∧ x.h ≤ H)
      (hy : y.checked μ ∧ 0 ≤ y.h ∧ y.h ≤ H)
      (hz : z.checked μ ∧ 0 ≤ z.h ∧ z.h ≤ H)
      (rule : ¬(x.central r ∧ y.central r ∧ z.central r))
  | division (d : Point) (gap : μ^2 ≤ d.a * d.f) (pos : 0 < d.h) (le : d.h ≤ H)

theorem Charge.lower (hr : 1 < r) (hm : 0 < μ) {H : ℝ} (ch : Charge r μ H) :
    scale r μ ≤ H := by
  by_contra! small
  have aux (x : Point) (h : x.checked μ ∧ 0 ≤ x.h ∧ x.h ≤ H) :=
    central_of_small hr hm h.1 h.2.1 (h.2.2.trans_lt small)
  cases ch with
  | ordinary x y z hx hy hz rule => exact rule ⟨aux x hx, aux y hy, aux z hz⟩
  | division d gap pos le =>
    have ok : d.checked μ := gap.trans (le_abs_self _)
    exact (not_lt.mpr (le_trans (sq_nonneg μ) gap)) (aux d ⟨ok,pos.le,le⟩).1

/-- The proof-only account. Never use this for move selection or comparisons. -/
noncomputable def account (δ x : ℝ) : ℝ := if δ ≤ x then x else 0

lemma account_mono {δ : ℝ} (hd : 0 < δ) : Monotone (account δ) := by
  intro a b hab
  unfold account
  split_ifs <;> linarith

/-- An abstract sequence of epoch starts, including a possible final rejection.
The initial upper size is imposed only at the theorem, not at every restart. -/
inductive Epochs (r μ : ℝ) : (Fin n → ℝ) → ℕ → Prop where
  | last {h t} (cap : t ≤ n*(n-1)/2+1) : Epochs r μ h t
  | more {h h' : Fin n → ℝ} {i : Fin n} {t u : ℕ}
      (le : ∀ j, h' j ≤ h j) (half : 2*h' i ≤ h i) (ch : Charge r μ (h i))
      (cap : t ≤ n*(n-1)/2+1) (rest : Epochs r μ h' u) : Epochs r μ h (t+u)

theorem Epochs.toSweepCount (hr : 1 < r) (hm : 0 < μ) {h : Fin n → ℝ} {t k : ℕ}
    (run : Epochs r μ h t) (hi : ∀ i, h i ≤ 2^k * scale r μ) :
    SweepCount (scale r μ) k (account (scale r μ) ∘ h) t := by
  have hd := scale_pos hr hm
  induction run with
  | last cap => exact .last cap
  | @more h h' i t u le half ch cap rest ih =>
    refine .more (h' := account (scale r μ) ∘ h') ?_ ?_ cap (ih fun j => (le j).trans (hi j))
    · intro j
      simp only [Function.comp_apply, account]
      split
      · exact Or.inr ⟨by assumption, hi j⟩
      · exact Or.inl rfl
    · refine ⟨fun j => account_mono hd (le j), i, ?_⟩
      have large := ch.lower hr hm
      simp only [Function.comp_apply, account, if_pos large]
      refine ⟨hd.trans_le large, ?_⟩
      split <;> linarith

theorem Epochs.bound (hr : 1 < r) (hm : 0 < μ) {h : Fin n → ℝ} {t k : ℕ}
    (run : Epochs r μ h t) (hi : ∀ i, h i ≤ 2^k * scale r μ) :
    t ≤ (1+n*(k+1)) * (n*(n-1)/2+1) :=
  (run.toSweepCount hr hm hi).bound

end QuiverMutation.Plane.Projected
