import QuiverMutation.Tang.FrameG

/-!
# Stage 3: the `x₀`-isotropy theorem

`docs/size-reduction/SELF-CANCEL.md`, "Stage 3: the x₀-isotropy conjecture is PROVED". This is the rigidity input for
two data rows (`N = 4m + 2`).

Write a row as `x = sym + f(z)`, and track `Z = 2z` through the invariant
`RepA v x Z : x (i, false) − x (i, true) = bil Z (v i)`. A single row reflection `r_{(j,ε)}` sends
`Z ↦ Z − (sgn ε · x_{(j,ε)}) v_j` and changes `bil Z Z` by exactly `2 · x_{(j,false)} · x_{(j,true)}`, whichever mate
it is (`bil_rowRefl`). A full syllable changes it by `0`. By Tang's positivity invariant (`FrameG.inv_stackG`), both
mate coordinates are positive before every syllable of a reduced stack started at `x₀`, so every single syllable adds a
positive amount.

* `RepA`, `repA_rowRefl`, `bil_rowRefl`, `zAct`, `repA_rowAct`, `repA_x0`, `zStack`, `repA_zStack`;
* **`x0_isotropy`**: for a reduced stack `st` and any `Z` representing the antisymmetric part of `stackActG D st x₀`,
  `0 ≤ bil Z Z`, and `bil Z Z = 0` forces every syllable to be full. This generalizes `FrameG.full_of_symG`, which is
  the case `Z = 0`.
-/

namespace Tang

open QuiverMutation Matrix Frame FrameG

variable {m : ℕ} {v : Fin m → V4 → ℤ} {D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

/-- The two-row frame proof uses just the norms and the spanning condition. -/
structure FrameCore (m : ℕ) (v : Fin m → V4 → ℤ) : Prop where
  norm : ∀ i, bil (v i) (v i) = 2
  span : ∀ z, (∀ i, bil z (v i) = 0) → z = 0

theorem FrameHyp.core (hv : FrameHyp m v) : FrameCore m v := ⟨hv.norm, hv.span⟩

/-- `Z` represents (twice) the antisymmetric part of the row `x`. -/
def RepA (v : Fin m → V4 → ℤ) (x : Fin m × Bool → ℤ) (Z : V4 → ℤ) : Prop :=
  ∀ i, x (i, false) - x (i, true) = bil Z (v i)

/-- The representing vector after one row reflection. -/
def zStep (v : Fin m → V4 → ℤ) (x : Fin m × Bool → ℤ) (Z : V4 → ℤ) (s : Fin m × Bool) : V4 → ℤ :=
  Z - (sgn s.2 * x s) • v s.1

lemma repA_rowRefl (hD : DHyp v D) {x : Fin m × Bool → ℤ} {Z : V4 → ℤ} (h : RepA v x Z)
    (s : Fin m × Bool) : RepA v (rowRefl D s x) (zStep v x Z s) := by
  intro i
  have hd := hD.diff i s
  have h1 := h i
  simp only [rowRefl, zStep]
  rw [hD.symm s (i, false), hD.symm s (i, true)]
  unfold Amat at hd
  simp only [bil, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd h1 ⊢
  linear_combination h1 - x s * hd

/-- **The increment identity**: one row reflection changes `bil Z Z` by `2 x_{(j,0)} x_{(j,1)}`. -/
lemma bil_rowRefl_core (hv : FrameCore m v) {x : Fin m × Bool → ℤ} {Z : V4 → ℤ} (h : RepA v x Z)
    (s : Fin m × Bool) :
    bil (zStep v x Z s) (zStep v x Z s) = bil Z Z + 2 * x (s.1, false) * x (s.1, true) := by
  obtain ⟨j, e⟩ := s
  have h1 := h j
  have h2 := hv.norm j
  simp only [zStep, bil, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  cases e
  · simp only [sgn_false, one_mul]
    linear_combination (2 * x (j, false)) * h1 + x (j, false) ^ 2 * h2
  · simp only [sgn_true, neg_one_mul]
    linear_combination (-2 * x (j, true)) * h1 + x (j, true) ^ 2 * h2

/-- The representing vector along a word (letters applied from left to right, as in `rowAct`). -/
def zAct (v : Fin m → V4 → ℤ) (D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) :
    List (Fin m × Bool) → (Fin m × Bool → ℤ) → (V4 → ℤ) → V4 → ℤ
  | [], _, Z => Z
  | s :: ks, x, Z => zAct v D ks (rowRefl D s x) (zStep v x Z s)

lemma repA_rowAct (hD : DHyp v D) :
    ∀ (ks : List (Fin m × Bool)) (x : Fin m × Bool → ℤ) (Z : V4 → ℤ), RepA v x Z →
      RepA v (rowAct D ks x) (zAct v D ks x Z)
  | [], _, _, h => h
  | s :: ks, x, Z, h => by
    show RepA v (rowAct D ks (rowRefl D s x)) (zAct v D ks (rowRefl D s x) (zStep v x Z s))
    exact repA_rowAct hD ks _ _ (repA_rowRefl hD h s)

/-- `x₀` is mate-symmetric. -/
lemma repA_x0 (hD : DHyp v D) : RepA v (x0G D) 0 := by
  intro i
  have e : ∀ b, x0G D (i, b) = -∑ u, D u (i, b) := fun b => by
    simp only [x0G, vecMul, dotProduct, neg_one_mul, Finset.sum_neg_distrib]
  have hsum : ∑ u, D u (i, false) - ∑ u, D u (i, true) = 0 := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ u, D u (i, false) - D u (i, true) = sgn u.2 * Amat v i u.1 := fun u => by
      rw [hD.symm u (i, false), hD.symm u (i, true)]; exact hD.diff i u
    simp only [this, Fintype.sum_prod_type, Fintype.sum_bool, sgn_true, sgn_false]
    simp
  rw [e, e]
  simp only [bil, Pi.zero_apply, zero_mul, sub_zero, add_zero]
  linarith

/-- The representing vector of `stackActG D st x₀` (head = last syllable). -/
def zStack (v : Fin m → V4 → ℤ) (D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) :
    List (Fin m × Bool × Bool) → V4 → ℤ
  | [] => 0
  | q :: st => zAct v D (sylLetters q) (stackActG D st (x0G D)) (zStack v D st)

lemma repA_zStack (hD : DHyp v D) :
    ∀ st : List (Fin m × Bool × Bool), RepA v (stackActG D st (x0G D)) (zStack v D st)
  | [] => repA_x0 hD
  | q :: st => by
    rw [stackAct_consG]
    exact repA_rowAct hD (sylLetters q) _ _ (repA_zStack hD st)

/-- The representing vector is unique (the normals span). -/
lemma repA_unique_core (hv : FrameCore m v) {x : Fin m × Bool → ℤ} {Z Z' : V4 → ℤ} (h : RepA v x Z)
    (h' : RepA v x Z') : Z = Z' := by
  have : Z - Z' = 0 := hv.span _ fun i => by
    have a := h i; have b := h' i
    simp only [bil, Pi.sub_apply] at a b ⊢
    linarith
  exact sub_eq_zero.1 this

/-- One syllable applied to a row whose block-`i` coordinates are positive: `bil Z Z` grows by a positive amount for a
single syllable and is unchanged for a full one. -/
lemma bil_syllable_core (hv : FrameCore m v) (hD : DHyp v D) {x : Fin m × Bool → ℤ} {Z : V4 → ℤ}
    (h : RepA v x Z) (i : Fin m) (p : Bool × Bool) (hp : p ≠ (false, false))
    (hpos : ∀ b, 0 < x (i, b)) :
    bil Z Z ≤ bil (zAct v D (sylLetters (i, p)) x Z) (zAct v D (sylLetters (i, p)) x Z) ∧
      (bil (zAct v D (sylLetters (i, p)) x Z) (zAct v D (sylLetters (i, p)) x Z) = bil Z Z →
        p = (true, true)) := by
  have h0 := hpos false
  have h1 := hpos true
  have hprod : 0 < x (i, false) * x (i, true) := mul_pos h0 h1
  rcases p with ⟨_ | _, _ | _⟩
  · exact absurd rfl hp
  · -- `(false, true)`: the letter `(i, true)`
    have e := bil_rowRefl_core hv h (i, true)
    simp only [sylLetters, if_false, if_true, List.nil_append, zAct, Bool.false_eq_true] at e ⊢
    refine ⟨by rw [e]; linarith, fun h' => ?_⟩
    rw [e] at h'; linarith
  · -- `(true, false)`: the letter `(i, false)`
    have e := bil_rowRefl_core hv h (i, false)
    simp only [sylLetters, if_false, if_true, List.append_nil, zAct, Bool.false_eq_true] at e ⊢
    refine ⟨by rw [e]; linarith, fun h' => ?_⟩
    rw [e] at h'; linarith
  · -- `(true, true)`: both letters; the second step cancels the first
    have e1 := bil_rowRefl_core hv h (i, false)
    have h1' := repA_rowRefl hD h (i, false)
    have e2 := bil_rowRefl_core hv h1' (i, true)
    have hx1 : rowRefl D (i, false) x (i, false) = -x (i, false) := by
      simp only [rowRefl, hD.self]; ring
    have hx2 : rowRefl D (i, false) x (i, true) = x (i, true) := by
      simp only [rowRefl, hD.mate]; ring
    simp only [hx1, hx2] at e2
    simp only [sylLetters, if_true, List.singleton_append, zAct]
    rw [e2, e1]
    exact ⟨by linarith, fun _ => trivial⟩

/-- **The `x₀`-isotropy theorem** (stage-3 rigidity): along a reduced syllable stack started at `x₀`, the
antisymmetric part `f(Z/2)` of the final row has `bil Z Z ≥ 0`, with equality only if every syllable is full. -/
theorem x0_isotropy_core (hv : FrameCore m v) (hD : DHyp v D) :
    ∀ st : List (Fin m × Bool × Bool), SylReduced st →
      0 ≤ bil (zStack v D st) (zStack v D st) ∧
        (bil (zStack v D st) (zStack v D st) = 0 → ∀ q ∈ st, q.2 = (true, true))
  | [], _ => ⟨by simp [zStack, bil], fun _ q hq => by simp at hq⟩
  | q :: st, hred => by
    obtain ⟨ih0, ih1⟩ := x0_isotropy_core hv hD st hred.tail
    -- positivity of the block-`q.1` coordinates before the last syllable
    have hpos : ∀ b, 0 < stackActG D st (x0G D) (q.1, b) := by
      intro b
      cases st with
      | nil => exact x0_posG hD _
      | cons q' st' =>
        have hne : q.1 ≠ q'.1 := (List.isChain_cons_cons.1 hred.1).1
        exact ((inv_stackG hD (x0_posG hD) st' q' hred.tail).1 (q.1, b) hne).1
    obtain ⟨i, p⟩ := q
    obtain ⟨hle, heq⟩ := bil_syllable_core hv hD (repA_zStack hD st) i p (hred.2 _ List.mem_cons_self) hpos
    have e : zStack v D ((i, p) :: st) =
        zAct v D (sylLetters (i, p)) (stackActG D st (x0G D)) (zStack v D st) := rfl
    rw [e]
    refine ⟨le_trans ih0 hle, fun h0 => ?_⟩
    have hz : bil (zStack v D st) (zStack v D st) = 0 := le_antisymm (by linarith) ih0
    have hp := heq (by rw [h0, hz])
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hp
    · exact ih1 hz r hr

/-- The same for any representing vector. -/
theorem x0_isotropy_rep_core (hv : FrameCore m v) (hD : DHyp v D) (st : List (Fin m × Bool × Bool))
    (hst : SylReduced st) {Z : V4 → ℤ} (hZ : RepA v (stackActG D st (x0G D)) Z) :
    0 ≤ bil Z Z ∧ (bil Z Z = 0 → ∀ q ∈ st, q.2 = (true, true)) := by
  rw [repA_unique_core hv hZ (repA_zStack hD st)]
  exact x0_isotropy_core hv hD st hst

lemma bil_rowRefl (hv : FrameHyp m v) {x : Fin m × Bool → ℤ} {Z : V4 → ℤ} (h : RepA v x Z)
    (s : Fin m × Bool) :
    bil (zStep v x Z s) (zStep v x Z s) = bil Z Z + 2 * x (s.1, false) * x (s.1, true) :=
  bil_rowRefl_core hv.core h s

lemma repA_unique (hv : FrameHyp m v) {x : Fin m × Bool → ℤ} {Z Z' : V4 → ℤ} (h : RepA v x Z)
    (h' : RepA v x Z') : Z = Z' :=
  repA_unique_core hv.core h h'

lemma bil_syllable (hv : FrameHyp m v) (hD : DHyp v D) {x : Fin m × Bool → ℤ} {Z : V4 → ℤ}
    (h : RepA v x Z) (i : Fin m) (p : Bool × Bool) (hp : p ≠ (false, false))
    (hpos : ∀ b, 0 < x (i, b)) :
    bil Z Z ≤ bil (zAct v D (sylLetters (i, p)) x Z) (zAct v D (sylLetters (i, p)) x Z) ∧
      (bil (zAct v D (sylLetters (i, p)) x Z) (zAct v D (sylLetters (i, p)) x Z) = bil Z Z →
        p = (true, true)) :=
  bil_syllable_core hv.core hD h i p hp hpos

theorem x0_isotropy (hv : FrameHyp m v) (hD : DHyp v D) :
    ∀ st : List (Fin m × Bool × Bool), SylReduced st →
      0 ≤ bil (zStack v D st) (zStack v D st) ∧
        (bil (zStack v D st) (zStack v D st) = 0 → ∀ q ∈ st, q.2 = (true, true)) :=
  x0_isotropy_core hv.core hD

theorem x0_isotropy' (hv : FrameHyp m v) (hD : DHyp v D) (st : List (Fin m × Bool × Bool))
    (hst : SylReduced st) {Z : V4 → ℤ} (hZ : RepA v (stackActG D st (x0G D)) Z) :
    0 ≤ bil Z Z ∧ (bil Z Z = 0 → ∀ q ∈ st, q.2 = (true, true)) :=
  x0_isotropy_rep_core hv.core hD st hst hZ

end Tang
