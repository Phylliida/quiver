import QuiverMutation.SkewUG.R2MathS
import QuiverMutation.SkewUG.MPlayS

/-!
# The fast rank-2 macro, computable (SKEWAFF4)

The thick macro of the symmetrizable ACCEL-R is the rank-2 descent of a positive pair `(Γ i, Γ j)` to an obtuse
pair (`R2`, `ThickMove`). Its computable version `r2C` (pairing matrix `G`, in applications `symz d B`; all
height comparisons through the exact oracle):

* if the pair is obtuse it does nothing;
* **affine pairs** (`c(x,y)·c(y,x) = 4`): the double moves act by the translations `x ↦ x + w`, `y ↦ y + v`
  (`w = 2x − c(y,x) y`, `v = c(x,y) x − 2y` in the radical); `affC` finds the number of double moves by a binary
  search (`affSearchC`, on `[0, R]`) and finishes with at most two explicit moves;
* **other pairs**: the generic loop `loopR2C` (a lowering move while the pair is positive; entry cap test at every
  iteration; fuel `F`).

`thickR2C` tests whether the end halves the product of the heights. The value semantics: `val_lowC`, `val_mvC`,
`val_loopR2C` (the loop is the `F`-fold iterate of the value step `stepV`).
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ}

section Defs

variable (G : Mat n) (O : RawO n)

/-- The lowering test of the move on `b` using `a`: `0 < c h(Γ a) < 2 h(Γ b)`. -/
def lowC (Γ : Fin n → Vec n) (a b : Fin n) : Costed Bool := do
  tick (4 * n * n)
  let c := copG G (Γ a) (Γ b)
  let s1 ← O.lin (c • Γ a)
  let s2 ← O.lin ((2 : ℤ) • Γ b - c • Γ a)
  tick (4 * n)
  pure (decide (s1 = SignType.pos ∧ s2 = SignType.pos))

/-- The move on `b` using `a`: `Γ b ↦ normPos (Γ b − c Γ a)`. -/
def mvC (Γ : Fin n → Vec n) (a b : Fin n) : Costed (Fin n → Vec n) := do
  tick (4 * n * n + 2 * n)
  let v ← normPosC O (Γ b - copG G (Γ a) (Γ b) • Γ a)
  pure (Function.update Γ b v)

/-- The generic rank-2 loop on the pair `(i, j)`: a lowering move while the pair is positive and capped. -/
def loopR2C (cap : (Fin n → Vec n) → Bool) (i j : Fin n) : ℕ → (Fin n → Vec n) → Costed (Fin n → Vec n)
  | 0, Γ => pure Γ
  | f + 1, Γ =>
    if bil G (Γ i) (Γ j) ≤ 0 ∨ cap Γ = false then pure Γ
    else do
      tick (2 * n * n)
      let l1 ← lowC G O Γ i j
      if l1 then do
        let Γ' ← mvC G O Γ i j
        loopR2C cap i j f Γ'
      else do
        let l2 ← lowC G O Γ j i
        if l2 then do
          let Γ' ← mvC G O Γ j i
          loopR2C cap i j f Γ'
        else pure Γ

/-- The fuel of the binary search on `[0, R]`. -/
def sFuel (R : ℕ) : ℕ := Nat.log 2 R + 1

/-- The number of affine double moves: the largest `m ∈ [0, R]` with `h(x + m w) ≥ 0` and `h(y + m v) ≥ 0`. -/
def affSearchC (R : ℕ) (x y w v : Vec n) : Costed ℤ :=
  floorSearchC (fun m => do
    let s1 ← O.lin (x + m • w)
    let s2 ← O.lin (y + m • v)
    tick (4 * n)
    pure (decide (s1 ≠ SignType.neg ∧ s2 ≠ SignType.neg))) 0 R (sFuel R)

/-- **The affine jump** on `(a, b)` (first move on `b`): `m` double moves at once, then at most two moves. -/
def affC (R : ℕ) (Γ : Fin n → Vec n) (a b : Fin n) : Costed (Fin n → Vec n) := do
  tick (8 * n * n + 8 * n)
  let x := Γ a
  let y := Γ b
  let p := copG G x y
  let q := copG G y x
  let w := (2 : ℤ) • x - q • y
  let v := p • x - (2 : ℤ) • y
  let m ← affSearchC O R x y w v
  tick (8 * n)
  let X := x + m • w
  let Y := y + m • v
  let s ← O.lin (Y - p • X)
  if s = SignType.pos then pure (Function.update (Function.update Γ a X) b (Y - p • X))
  else do
    tick (4 * n)
    let X' ← normPosC O (X - q • (p • X - Y))
    pure (Function.update (Function.update Γ a X') b (p • X - Y))

/-- **The fast rank-2 macro**: the descent of the pair `(i, j)` to an obtuse pair. -/
def r2C (cap : (Fin n → Vec n) → Bool) (R F : ℕ) (Γ : Fin n → Vec n) (i j : Fin n) :
    Costed (Fin n → Vec n) :=
  if bil G (Γ i) (Γ j) ≤ 0 then pure Γ
  else if copG G (Γ i) (Γ j) * copG G (Γ j) (Γ i) = 4 then do
    tick (6 * n * n)
    let s ← O.lin ((2 : ℤ) • Γ i - copG G (Γ j) (Γ i) • Γ j)
    if s = SignType.neg then affC G O R Γ i j
    else if s = SignType.pos then affC G O R Γ j i
    else pure Γ
  else loopR2C G O cap i j F Γ

/-- The thick test of the pair `(i, j)`: `h(Γ' i) h(Γ' j) ≤ h(Γ i) h(Γ j)/2` at the end `Γ'` of `r2C`. -/
def thickR2C (cap : (Fin n → Vec n) → Bool) (R F : ℕ) (Γ : Fin n → Vec n) (i j : Fin n) : Costed Bool := do
  let Γ' ← r2C G O cap R F Γ i j
  let s ← O.quad (Γ i) (Γ j) (Γ' i) (Γ' j)
  pure (decide (s ≠ SignType.neg))

end Defs

/-! ### Value semantics -/

section Val

variable (G : Mat n) {φ : Fin n → ℝ} (O : Oracle φ)

lemma val_lowC (Γ : Fin n → Vec n) (a b : Fin n) :
    (lowC G O Γ a b).val = decide (0 < copG G (Γ a) (Γ b) * ev φ (Γ a) ∧
      copG G (Γ a) (Γ b) * ev φ (Γ a) < 2 * ev φ (Γ b)) := by
  simp only [lowC, Costed.val_bind, Costed.val_pure, O.lin_spec, sign_eq_pos_iff', ev_smul,
    ev_sub'', Int.cast_ofNat, sub_pos]

lemma val_mvC (Γ : Fin n → Vec n) (a b : Fin n) :
    (mvC G O Γ a b).val = Function.update Γ b (normPos φ (Γ b - copG G (Γ a) (Γ b) • Γ a)) := by
  simp only [mvC, Costed.val_bind, Costed.val_pure, val_normPosC]

variable (φ) in
/-- One step of the loop, value level. -/
noncomputable def stepV (i j : Fin n) (Γ : Fin n → Vec n) : Fin n → Vec n :=
  if bil G (Γ i) (Γ j) ≤ 0 then Γ
  else if 0 < copG G (Γ i) (Γ j) * ev φ (Γ i) ∧ copG G (Γ i) (Γ j) * ev φ (Γ i) < 2 * ev φ (Γ j) then
    Function.update Γ j (normPos φ (Γ j - copG G (Γ i) (Γ j) • Γ i))
  else if 0 < copG G (Γ j) (Γ i) * ev φ (Γ j) ∧ copG G (Γ j) (Γ i) * ev φ (Γ j) < 2 * ev φ (Γ i) then
    Function.update Γ i (normPos φ (Γ i - copG G (Γ j) (Γ i) • Γ j))
  else Γ

lemma iterate_fix {α : Type*} {f : α → α} {x : α} (hx : f x = x) : ∀ k, f^[k] x = x := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, hx, ih]

/-- **The loop computes the iterate of `stepV`** while the cap test passes. -/
theorem val_loopR2C (cap : (Fin n → Vec n) → Bool) (i j : Fin n) :
    ∀ f Γ, (∀ t < f, cap ((stepV G φ i j)^[t] Γ) = true) →
      (loopR2C G O cap i j f Γ).val = (stepV G φ i j)^[f] Γ := by
  intro f
  induction f with
  | zero => intro Γ _; rfl
  | succ f ih =>
    intro Γ hcap
    have hc0 : cap Γ = true := hcap 0 (Nat.succ_pos f)
    have hsh : ∀ t < f, cap ((stepV G φ i j)^[t] (stepV G φ i j Γ)) = true := fun t ht => by
      rw [← Function.iterate_succ_apply]; exact hcap (t + 1) (by omega)
    rw [Function.iterate_succ_apply]
    by_cases hb : bil G (Γ i) (Γ j) ≤ 0
    · have hs : stepV G φ i j Γ = Γ := by unfold stepV; rw [if_pos hb]
      simp only [loopR2C, hb, true_or, if_true, Costed.val_pure]
      rw [hs, iterate_fix hs]
    · have hnc : ¬ (bil G (Γ i) (Γ j) ≤ 0 ∨ cap Γ = false) := by simp [hb, hc0]
      simp only [loopR2C, if_neg hnc, Costed.val_bind, val_lowC]
      by_cases h1 : 0 < copG G (Γ i) (Γ j) * ev φ (Γ i) ∧ copG G (Γ i) (Γ j) * ev φ (Γ i) < 2 * ev φ (Γ j)
      · have hs : stepV G φ i j Γ = Function.update Γ j (normPos φ (Γ j - copG G (Γ i) (Γ j) • Γ i)) := by
          unfold stepV; rw [if_neg hb, if_pos h1]
        rw [decide_eq_true h1, if_pos rfl, Costed.val_bind, val_mvC, ← hs]
        exact ih _ hsh
      · rw [decide_eq_false h1, if_neg (by simp)]
        simp only [Costed.val_bind, val_lowC]
        by_cases h2 : 0 < copG G (Γ j) (Γ i) * ev φ (Γ j) ∧ copG G (Γ j) (Γ i) * ev φ (Γ j) < 2 * ev φ (Γ i)
        · have hs : stepV G φ i j Γ = Function.update Γ i (normPos φ (Γ i - copG G (Γ j) (Γ i) • Γ j)) := by
            unfold stepV; rw [if_neg hb, if_neg h1, if_pos h2]
          rw [decide_eq_true h2, if_pos rfl, Costed.val_bind, val_mvC, ← hs]
          exact ih _ hsh
        · have hs : stepV G φ i j Γ = Γ := by unfold stepV; rw [if_neg hb, if_neg h1, if_neg h2]
          rw [decide_eq_false h2, if_neg (by simp), Costed.val_pure, hs, iterate_fix hs]

end Val

end QuiverMutation.SkewUG.AccS
