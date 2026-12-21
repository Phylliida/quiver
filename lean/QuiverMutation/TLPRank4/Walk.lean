import QuiverMutation.TLPRank4.Jump

/-!
# Walking along a line with affine jumps (TLP4, milestone M4)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank": "From a current pair
`(x_{t-1}, x_t) = (p, x)` with both entries positive, the number of further steps staying positive is
infinite for `x ≥ p` and `⌊(x-1)/(p-x)⌋` otherwise. Use the minimum over all exterior neighbors. To
skip `l` steps add `l(x-p)` to both members of every pair."]

A walk state `WSt` carries a matrix, formal degrees, the two centres and the position. The walk
(`lwalk`) moves forwards (or backwards) by single steps, or — for central weight two — by an affine
jump over a stretch where both exterior rows stay positive (`jumpK`), and stops when both rows are
stable (`stabP`: zero, or positive nondecreasing in the walking direction).

* `IsLine.lwalk_fwd`, `IsLine.lwalk_bwd`: the visited states are positions of the line, and every
  position beyond the start which is not visited is positive for both rows together with its
  predecessor (`GoodAt`).
* `IsLine.window_good`: the tests at the positions of a finite set `W ∋ 0` decide the tests at all
  positions as soon as every position outside `W` and its predecessor are positive.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Numeric data of a row -/

/-- A pair `(previous, current)` of a row is stable: zero, or positive nondecreasing. -/
def stabP (p q : ℤ) : Prop := (p = 0 ∧ q = 0) ∨ (0 < p ∧ p ≤ q)

instance (p q : ℤ) : Decidable (stabP p q) := by unfold stabP; infer_instance

/-- For weight two: the number of further steps a positive descending pair stays positive
(`none`: the pair is stable; `some 0` in all remaining cases). -/
def sfe (p q : ℤ) : Option ℕ :=
  if stabP p q then none else if 0 < q ∧ q < p then some ((q - 1) / (p - q)).toNat else some 0

/-- Half the smaller safe length of two rows. -/
def jumpK (a b : ℤ × ℤ) : ℕ :=
  match sfe a.1 a.2, sfe b.1 b.2 with
  | none, none => 0
  | some s, none => s / 2
  | none, some s => s / 2
  | some s, some s' => min s s' / 2

/-- A jump of `2k` steps fits the safe length `o`. -/
def Fits (o : Option ℕ) (k : ℕ) : Prop := ∀ s, o = some s → 2 * k ≤ s

lemma jumpK_fits (a b : ℤ × ℤ) :
    Fits (sfe a.1 a.2) (jumpK a b) ∧ Fits (sfe b.1 b.2) (jumpK a b) := by
  unfold Fits jumpK
  cases sfe a.1 a.2 <;> cases sfe b.1 b.2 <;> simp <;> omega

namespace RecSeq

variable {f : ℤ → ℤ}

/-- **The affine run** (weight two). -/
lemma aff2 (h : RecSeq 2 f) (t : ℤ) : ∀ j : ℕ, (∀ i : ℕ, i < j → 0 ≤ f (t + i)) →
    f (t + j) = f t - j * (f (t - 1) - f t) ∧ f (t + j - 1) = f t - (j - 1) * (f (t - 1) - f t)
  | 0, _ => by simp
  | j + 1, hj => by
    obtain ⟨e1, e2⟩ := aff2 h t j (fun i hi => hj i (by omega))
    have e := h (t + j)
    rw [pos_of_nonneg (hj j (by omega))] at e
    push_cast
    constructor
    · rw [← add_assoc, e, e1, e2]; ring
    · rw [show t + (j + 1) - 1 = t + j by ring, e1]; ring

/-- A fitting jump keeps a row zero or positive (forwards). -/
lemma rowpos_fwd (h : RecSeq 2 f) {t : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hfit : Fits (sfe (f (t - 1)) (f t)) k) :
    (∀ j, f j = 0) ∨ (∀ j, t - 1 ≤ j → j ≤ t + 2 * k → 0 < f j) := by
  unfold sfe at hfit
  by_cases hs : stabP (f (t - 1)) (f t)
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (h.eq_zero h1 h2)
    · right
      intro j hj1 _
      have := h.posAt_of_stab (by norm_num)
        (h.stab_ge (by norm_num) (T := t) (Or.inr ⟨h1, h2⟩) (j + 1) (by omega))
      rcases this with hz | ⟨a, -, -⟩
      · have := hz (t - 1); omega
      · rwa [add_sub_cancel_right] at a
  rw [if_neg hs] at hfit
  by_cases hd : 0 < f t ∧ f t < f (t - 1)
  · rw [if_pos hd] at hfit
    have h2k := hfit _ rfl
    right
    set d := f (t - 1) - f t with hd'
    have dpos : 0 < d := by omega
    set s := (f t - 1) / d with hs'
    have sd : s * d ≤ f t - 1 := Int.ediv_mul_le _ dpos.ne'
    have s0 : 0 ≤ s := Int.ediv_nonneg (by omega) dpos.le
    have ks : (2 * k : ℤ) ≤ s := by
      have : ((2 * k : ℕ) : ℤ) ≤ (s.toNat : ℤ) := by exact_mod_cast h2k
      rw [Int.toNat_of_nonneg s0] at this; push_cast at this; exact this
    have val : ∀ j : ℕ, j ≤ 2 * k → 1 ≤ f t - j * d := by
      intro j hj
      have hj1 : (j : ℤ) ≤ 2 * k := by exact_mod_cast hj
      have hj2 : (j : ℤ) ≤ s := le_trans hj1 ks
      have : (j : ℤ) * d ≤ s * d := mul_le_mul_of_nonneg_right hj2 dpos.le
      linarith
    have P : ∀ j : ℕ, j ≤ 2 * k + 1 → ∀ i : ℕ, i < j → 0 ≤ f (t + i) := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ j ih =>
        intro hj i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact ih (by omega) i hi
        · have e1 := (h.aff2 t i (ih (by omega))).1
          rw [← hd'] at e1
          have := val i (by omega)
          omega
    intro j hj1 hj2
    rcases eq_or_lt_of_le hj1 with e | e
    · rw [← e]; omega
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - t by omega)
      have e1 := (h.aff2 t i (P i (by omega))).1
      rw [← hd'] at e1
      have := val i (by omega)
      rw [show j = t + i by omega, e1]; omega
  · rw [if_neg hd] at hfit
    have := hfit 0 rfl; omega

/-- A fitting jump keeps a row zero or positive (backwards). -/
lemma rowpos_bwd (h : RecSeq 2 f) {t : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hfit : Fits (sfe (f t) (f (t - 1))) k) :
    (∀ j, f j = 0) ∨ (∀ j, t - 2 * k - 1 ≤ j → j ≤ t → 0 < f j) := by
  have hg := h.reflect
  have := hg.rowpos_fwd (t := 1 - t) hk (by
    simp only [show -(1 - t - 1) = t by ring, show -(1 - t) = t - 1 by ring]; exact hfit)
  rcases this with hz | hp
  · exact Or.inl (fun j => by simpa using hz (-j))
  · exact Or.inr (fun j hj1 hj2 => by
      have := hp (-j) (by omega) (by omega); simpa using this)

/-- Stable forwards: positive (or zero) at all later positions. -/
lemma posAt_fwd {r : ℤ} (h : RecSeq r f) (hr : 2 ≤ r) {t : ℤ} (hs : stabP (f (t - 1)) (f t)) :
    ∀ j, t ≤ j → PosAt f j := fun j hj => h.posAt_of_stab hr (h.stab_ge hr hs j hj)

/-- Stable backwards: positive (or zero) at all earlier positions. -/
lemma posAt_bwd {r : ℤ} (h : RecSeq r f) (hr : 2 ≤ r) {t : ℤ} (hs : stabP (f t) (f (t - 1))) :
    ∀ j, j ≤ t - 1 → PosAt f j := by
  intro j hj
  have hg := h.reflect
  have := hg.posAt_fwd hr (t := 1 - t) (by
    simp only [show -(1 - t - 1) = t by ring, show -(1 - t) = t - 1 by ring]; exact hs) (-j)
    (by omega)
  rcases this with hz | ⟨a, b, c⟩
  · exact Or.inl (fun s => by simpa using hz (-s))
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · have := c; simp only [show -(-j + 1) = j - 1 by ring] at this; exact this
    · simpa using b
    · have := a; simp only [show -(-j - 1) = j + 1 by ring] at this; exact this

end RecSeq

/-! ### Walk states -/

/-- A state of the walk: matrix, formal degrees, current centre `c`, next centre `c'`, position. -/
structure WSt (n : ℕ) where
  M : Mat n
  G : Fin n → Fin n → ℤ
  c : Fin n
  c' : Fin n
  t : ℤ

namespace WSt

/-- One formal plus step forwards. -/
def fwd1 (S : WSt n) : WSt n := ⟨mutate S.c S.M, fstep S.M S.c S.G, S.c', S.c, S.t + 1⟩

/-- One step backwards (in the minus gauge). -/
def bwd1 (S : WSt n) : WSt n :=
  ⟨mutate S.c' S.M, cob (fstep S.M S.c' S.G) (ind S.c' 1), S.c', S.c, S.t - 1⟩

/-- The jump of `2k` steps. -/
def jmp (S : WSt n) (k : ℤ) : WSt n := ⟨jumpM S.M S.c S.c' k, S.G, S.c, S.c', S.t + 2 * k⟩

end WSt

/-- The pair `(previous, current)` of the row of `u` in the walking direction. -/
def pairOf (fwd : Bool) (S : WSt n) (u : Fin n) : ℤ × ℤ :=
  if fwd then (S.M S.c' u, S.M u S.c) else (S.M u S.c, S.M S.c' u)

/-- Both rows stable. -/
def stabS (fwd : Bool) (x y : Fin n) (S : WSt n) : Prop :=
  stabP (pairOf fwd S x).1 (pairOf fwd S x).2 ∧ stabP (pairOf fwd S y).1 (pairOf fwd S y).2

instance (fwd : Bool) (x y : Fin n) (S : WSt n) : Decidable (stabS fwd x y S) := by
  unfold stabS; infer_instance

/-- The next state: a jump (weight two, `two = true`) if it covers at least two steps, else one
step. -/
def nextS (two fwd : Bool) (x y : Fin n) (S : WSt n) : WSt n :=
  if two = true ∧ 1 ≤ jumpK (pairOf fwd S x) (pairOf fwd S y) then
    S.jmp (if fwd then (jumpK (pairOf fwd S x) (pairOf fwd S y) : ℤ)
      else -(jumpK (pairOf fwd S x) (pairOf fwd S y) : ℤ))
  else if fwd then S.fwd1 else S.bwd1

/-- **The walk** with at most `F` states: the list of visited states, if both rows become stable. -/
def lwalk (two fwd : Bool) (x y : Fin n) : ℕ → WSt n → Option (List (WSt n))
  | 0, _ => none
  | F + 1, S => if stabS fwd x y S then some [S]
      else (lwalk two fwd x y F (nextS two fwd x y S)).map (S :: ·)

/-- The state is the position `S.t` of the line. -/
def WRel (Bt : ℤ → Mat n) (Gt : ℤ → Fin n → Fin n → ℤ) (c : ℤ → Fin n) (S : WSt n) : Prop :=
  S.M = Bt S.t ∧ EqOnArr S.M (Gt S.t) S.G ∧ S.c = c S.t ∧ S.c' = c (S.t + 1)

/-- Both rows positive around `t`. -/
def GoodAt (Bt : ℤ → Mat n) (c : ℤ → Fin n) (x y : Fin n) (t : ℤ) : Prop :=
  PosAt (xs Bt c x) t ∧ PosAt (xs Bt c y) t

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

lemma wrel_fwd1 {S : WSt n} (hS : WRel Bt Gt c S) : WRel Bt Gt c S.fwd1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨?_, ?_, h4, ?_⟩
  · show mutate S.c S.M = Bt (S.t + 1); rw [h1, h3, L.step]
  · show EqOnArr (mutate S.c S.M) (Gt (S.t + 1)) (fstep S.M S.c S.G)
    rw [h1] at h2 ⊢; rw [h3]
    have e := h2.fstep (L.skew S.t) (c S.t)
    rw [← L.step] at e ⊢
    exact (L.gstep S.t).trans e
  · show S.c = c (S.t + 1 + 1); rw [L.c_succ_succ]; exact h3

lemma wrel_bwd1 {S : WSt n} (hS : WRel Bt Gt c S) : WRel Bt Gt c S.bwd1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have e4 : S.c' = c (S.t - 1) := by rw [h4, L.c_succ_eq]
  have hm : mutate (c (S.t - 1)) (Bt S.t) = Bt (S.t - 1) := by rw [L.step' S.t, mutate_mutate]
  refine ⟨?_, ?_, e4, ?_⟩
  · show mutate S.c' S.M = Bt (S.t - 1); rw [h1, e4, hm]
  · show EqOnArr (mutate S.c' S.M) (Gt (S.t - 1)) (cob (fstep S.M S.c' S.G) (ind S.c' 1))
    rw [h1] at h2 ⊢; rw [e4, hm]
    have g := L.gstep (S.t - 1)
    rw [sub_add_cancel] at g
    have e1 := (h2.symm.trans g).fstep (L.skew S.t) (c (S.t - 1))
    rw [hm] at e1
    have e2 := fstep_fstep (L.skew (S.t - 1)) (L.ref (S.t - 1)) (c (S.t - 1))
    rw [← L.step' S.t] at e2
    have e3 := (e1.trans e2).cob (ind (c (S.t - 1)) 1)
    rw [cob_ind_cancel] at e3
    exact e3.symm
  · show S.c = c (S.t - 1 + 1); rw [sub_add_cancel]; exact h3

variable (hR2 : ∀ t, Bt t (c t) (c (t + 1)) = 2) (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0)

include hR2 hG0 in
lemma wrel_jmp {S : WSt n} (hS : WRel Bt Gt c S) (k : ℕ) (hrow : ∀ u, u ≠ c S.t → u ≠ c (S.t + 1) →
    (∀ j, xs Bt c u j = 0) ∨ (∀ j, S.t - 1 ≤ j → j ≤ S.t + 2 * k → 0 < xs Bt c u j)) :
    WRel Bt Gt c (S.jmp k) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  obtain ⟨j1, j2, j3⟩ := L.jump hR2 hG0 k hrow
  refine ⟨?_, ?_, ?_, ?_⟩
  · show jumpM S.M S.c S.c' k = Bt (S.t + 2 * k); rw [j1, h1, h3, h4]
  · show EqOnArr (jumpM S.M S.c S.c' k) (Gt (S.t + 2 * k)) S.G
    rw [h1, h3, h4, ← j1]
    intro i j hij
    rw [j3 i j ((j2 i j).1 hij)]; exact h2 i j (by rw [h1]; exact (j2 i j).1 hij)
  · show S.c = c (S.t + 2 * k); rw [L.c_add_two_mul]; exact h3
  · show S.c' = c (S.t + 2 * k + 1)
    have := L.c_add_two_mul (S.t + 1) k
    rw [show S.t + 2 * (k : ℤ) + 1 = S.t + 1 + 2 * k by ring, this]; exact h4

include hR2 hG0 in
lemma wrel_jmp_back {S : WSt n} (hS : WRel Bt Gt c S) (k : ℕ) (hrow : ∀ u, u ≠ c S.t →
    u ≠ c (S.t + 1) →
    (∀ j, xs Bt c u j = 0) ∨ (∀ j, S.t - 2 * k - 1 ≤ j → j ≤ S.t → 0 < xs Bt c u j)) :
    WRel Bt Gt c (S.jmp (-k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  obtain ⟨j1, j2, j3⟩ := L.jump_back hR2 hG0 k hrow
  have et : S.t + 2 * (-(k : ℤ)) = S.t - 2 * k := by ring
  have ec : c (S.t - 2 * k) = c S.t := by
    have := L.c_add_two_mul (S.t - 2 * k) k; rw [sub_add_cancel] at this; exact this.symm
  have ec' : c (S.t - 2 * k + 1) = c (S.t + 1) := by
    have := L.c_add_two_mul (S.t - 2 * k + 1) k
    rw [show S.t - 2 * (k : ℤ) + 1 + 2 * k = S.t + 1 by ring] at this; exact this.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · show jumpM S.M S.c S.c' (-k) = Bt (S.t + 2 * (-k)); rw [et, j1, h1, h3, h4]
  · show EqOnArr (jumpM S.M S.c S.c' (-k)) (Gt (S.t + 2 * (-k))) S.G
    rw [et, h1, h3, h4, ← j1]
    intro i j hij
    rw [j3 i j ((j2 i j).1 hij)]; exact h2 i j (by rw [h1]; exact (j2 i j).1 hij)
  · show S.c = c (S.t + 2 * (-k)); rw [et, ec]; exact h3
  · show S.c' = c (S.t + 2 * (-k) + 1); rw [et, ec']; exact h4

omit hR2 hG0

variable {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr2 : 2 ≤ r)
  (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0) {two : Bool} (htwo : two = true → r = 2)
  {x y : Fin n} (hx : ∀ t, x ≠ c t) (hy : ∀ t, y ≠ c t)
  (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1))
include hR hr2 hG0 htwo hx hy hall

omit hR hr2 hG0 htwo hx hy hall in
lemma pair_fwd {S : WSt n} (hS : WRel Bt Gt c S) (u : Fin n) :
    pairOf true S u = (xs Bt c u (S.t - 1), xs Bt c u S.t) := by
  obtain ⟨h1, -, h3, h4⟩ := hS
  simp only [pairOf, if_true, h1, h3, h4, L.second]; rfl

omit hR hr2 hG0 htwo hx hy hall in
lemma pair_bwd {S : WSt n} (hS : WRel Bt Gt c S) (u : Fin n) :
    pairOf false S u = (xs Bt c u S.t, xs Bt c u (S.t - 1)) := by
  obtain ⟨h1, -, h3, h4⟩ := hS
  simp only [pairOf, Bool.false_eq_true, if_false, h1, h3, h4, L.second]; rfl

omit hR hr2 hG0 htwo hx hy in
lemma ext_xy {t : ℤ} {u : Fin n} (h1 : u ≠ c t) (h2 : u ≠ c (t + 1)) : u = x ∨ u = y := by
  by_contra h; push Not at h
  rcases hall t u h.1 h.2 with e | e
  · exact h1 e
  · exact h2 e

lemma nextS_fwd {S : WSt n} (hS : WRel Bt Gt c S) :
    WRel Bt Gt c (nextS two true x y S) ∧ ((nextS two true x y S).t = S.t + 1 ∨
      ∃ k : ℕ, 1 ≤ k ∧ (nextS two true x y S).t = S.t + 2 * k ∧
        ∀ t, S.t < t → t < S.t + 2 * k → GoodAt Bt c x y t ∧ GoodAt Bt c x y (t - 1)) := by
  by_cases hj : two = true ∧ 1 ≤ jumpK (pairOf true S x) (pairOf true S y)
  · have e : nextS two true x y S = S.jmp (jumpK (pairOf true S x) (pairOf true S y) : ℤ) := by
      unfold nextS; rw [if_pos hj]; simp
    rw [e]
    obtain ⟨ht, hk⟩ := hj
    have hR2 : ∀ t, Bt t (c t) (c (t + 1)) = 2 := fun t => by rw [hR, htwo ht]
    obtain ⟨fx, fy⟩ := jumpK_fits (pairOf true S x) (pairOf true S y)
    set k := jumpK (pairOf true S x) (pairOf true S y) with hkdef
    rw [L.pair_fwd hS] at fx fy
    simp only at fx fy
    have rsx := L.recSeq hR2 hx (by norm_num)
    have rsy := L.recSeq hR2 hy (by norm_num)
    have px := rsx.rowpos_fwd hk fx
    have py := rsy.rowpos_fwd hk fy
    have pos : ∀ f : ℤ → ℤ, ((∀ j, f j = 0) ∨ (∀ j, S.t - 1 ≤ j → j ≤ S.t + 2 * k → 0 < f j)) →
        ∀ t, S.t ≤ t → t < S.t + 2 * k → PosAt f t := by
      intro f hf t h1 h2
      rcases hf with hz | hp
      · exact Or.inl hz
      · exact Or.inr ⟨hp _ (by omega) (by omega), hp _ (by omega) (by omega),
          hp _ (by omega) (by omega)⟩
    have hw : WRel Bt Gt c (S.jmp k) := L.wrel_jmp hR2 hG0 hS k (fun u h1 h2 => by
      rcases L.ext_xy hall h1 h2 with rfl | rfl
      · exact px
      · exact py)
    refine ⟨hw, Or.inr ⟨k, hk, rfl, fun t h1 h2 =>
      ⟨⟨pos _ px t (by omega) h2, pos _ py t (by omega) h2⟩,
        ⟨pos _ px (t - 1) (by omega) (by omega), pos _ py (t - 1) (by omega) (by omega)⟩⟩⟩⟩
  · have e : nextS two true x y S = S.fwd1 := by unfold nextS; rw [if_neg hj]; simp
    rw [e]
    exact ⟨L.wrel_fwd1 hS, Or.inl rfl⟩

lemma nextS_bwd {S : WSt n} (hS : WRel Bt Gt c S) :
    WRel Bt Gt c (nextS two false x y S) ∧ ((nextS two false x y S).t = S.t - 1 ∨
      ∃ k : ℕ, 1 ≤ k ∧ (nextS two false x y S).t = S.t - 2 * k ∧
        ∀ t, S.t - 2 * k < t → t < S.t → GoodAt Bt c x y t ∧ GoodAt Bt c x y (t - 1)) := by
  by_cases hj : two = true ∧ 1 ≤ jumpK (pairOf false S x) (pairOf false S y)
  · have e : nextS two false x y S = S.jmp (-(jumpK (pairOf false S x) (pairOf false S y) : ℤ)) := by
      unfold nextS; rw [if_pos hj]; simp
    rw [e]
    obtain ⟨ht, hk⟩ := hj
    have hR2 : ∀ t, Bt t (c t) (c (t + 1)) = 2 := fun t => by rw [hR, htwo ht]
    obtain ⟨fx, fy⟩ := jumpK_fits (pairOf false S x) (pairOf false S y)
    set k := jumpK (pairOf false S x) (pairOf false S y) with hkdef
    rw [L.pair_bwd hS] at fx fy
    simp only at fx fy
    have rsx := L.recSeq hR2 hx (by norm_num)
    have rsy := L.recSeq hR2 hy (by norm_num)
    have px := rsx.rowpos_bwd hk fx
    have py := rsy.rowpos_bwd hk fy
    have pos : ∀ f : ℤ → ℤ, ((∀ j, f j = 0) ∨ (∀ j, S.t - 2 * k - 1 ≤ j → j ≤ S.t → 0 < f j)) →
        ∀ t, S.t - 2 * k ≤ t → t < S.t → PosAt f t := by
      intro f hf t h1 h2
      rcases hf with hz | hp
      · exact Or.inl hz
      · exact Or.inr ⟨hp _ (by omega) (by omega), hp _ (by omega) (by omega),
          hp _ (by omega) (by omega)⟩
    have hw : WRel Bt Gt c (S.jmp (-k)) := L.wrel_jmp_back hR2 hG0 hS k (fun u h1 h2 => by
      rcases L.ext_xy hall h1 h2 with rfl | rfl
      · exact px
      · exact py)
    refine ⟨hw, Or.inr ⟨k, hk, ?_, fun t h1 h2 =>
      ⟨⟨pos _ px t (by omega) h2, pos _ py t (by omega) h2⟩,
        ⟨pos _ px (t - 1) (by omega) (by omega), pos _ py (t - 1) (by omega) (by omega)⟩⟩⟩⟩
    show S.t + 2 * (-(k : ℤ)) = S.t - 2 * k; ring
  · have e : nextS two false x y S = S.bwd1 := by unfold nextS; rw [if_neg hj]; simp
    rw [e]
    exact ⟨L.wrel_bwd1 hS, Or.inl rfl⟩

/-- **The forward walk**: its states are positions of the line, and every later position which is
not visited is positive together with its predecessor. -/
theorem lwalk_fwd : ∀ (F : ℕ) (S : WSt n) (l : List (WSt n)), lwalk two true x y F S = some l →
    WRel Bt Gt c S → (∀ S' ∈ l, WRel Bt Gt c S') ∧ S ∈ l ∧
      ∀ t, S.t < t → (∀ S' ∈ l, S'.t ≠ t) → GoodAt Bt c x y t ∧ GoodAt Bt c x y (t - 1) := by
  intro F
  induction F with
  | zero => intro S l h; simp [lwalk] at h
  | succ F ih =>
    intro S l h hS
    simp only [lwalk] at h
    split_ifs at h with hst
    · cases h
      refine ⟨by simpa using hS, by simp, fun t ht _ => ?_⟩
      obtain ⟨sx, sy⟩ := hst
      rw [L.pair_fwd hS] at sx
      rw [L.pair_fwd hS] at sy
      have qx := (L.recSeq hR hx (by omega)).posAt_fwd hr2 sx
      have qy := (L.recSeq hR hy (by omega)).posAt_fwd hr2 sy
      exact ⟨⟨qx t (by omega), qy t (by omega)⟩, ⟨qx (t - 1) (by omega), qy (t - 1) (by omega)⟩⟩
    · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hN1, hN2⟩ := L.nextS_fwd hG0 hR hr2 htwo hx hy hall hS
      obtain ⟨i1, i2, i3⟩ := ih _ _ hl' hN1
      refine ⟨fun S' hS' => ?_, by simp, fun t ht hnot => ?_⟩
      · rcases List.mem_cons.1 hS' with rfl | h'
        · exact hS
        · exact i1 _ h'
      · have hnot' : ∀ S' ∈ l', S'.t ≠ t := fun S' h' => hnot S' (List.mem_cons_of_mem _ h')
        have hne := hnot' _ i2
        by_cases hlt : (nextS two true x y S).t < t
        · exact i3 t hlt hnot'
        · rcases hN2 with e | ⟨k, -, e, hg⟩
          · omega
          · exact hg t ht (by omega)

/-- **The backward walk**: its states are positions of the line, and every earlier position which is
not visited is positive together with its predecessor. -/
theorem lwalk_bwd : ∀ (F : ℕ) (S : WSt n) (l : List (WSt n)), lwalk two false x y F S = some l →
    WRel Bt Gt c S → (∀ S' ∈ l, WRel Bt Gt c S') ∧ S ∈ l ∧
      ∀ t, t < S.t → (∀ S' ∈ l, S'.t ≠ t) → GoodAt Bt c x y t ∧ GoodAt Bt c x y (t - 1) := by
  intro F
  induction F with
  | zero => intro S l h; simp [lwalk] at h
  | succ F ih =>
    intro S l h hS
    simp only [lwalk] at h
    split_ifs at h with hst
    · cases h
      refine ⟨by simpa using hS, by simp, fun t ht _ => ?_⟩
      obtain ⟨sx, sy⟩ := hst
      rw [L.pair_bwd hS] at sx
      rw [L.pair_bwd hS] at sy
      have qx := (L.recSeq hR hx (by omega)).posAt_bwd hr2 sx
      have qy := (L.recSeq hR hy (by omega)).posAt_bwd hr2 sy
      exact ⟨⟨qx t (by omega), qy t (by omega)⟩, ⟨qx (t - 1) (by omega), qy (t - 1) (by omega)⟩⟩
    · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hN1, hN2⟩ := L.nextS_bwd hG0 hR hr2 htwo hx hy hall hS
      obtain ⟨i1, i2, i3⟩ := ih _ _ hl' hN1
      refine ⟨fun S' hS' => ?_, by simp, fun t ht hnot => ?_⟩
      · rcases List.mem_cons.1 hS' with rfl | h'
        · exact hS
        · exact i1 _ h'
      · have hnot' : ∀ S' ∈ l', S'.t ≠ t := fun S' h' => hnot S' (List.mem_cons_of_mem _ h')
        have hne := hnot' _ i2
        by_cases hlt : t < (nextS two false x y S).t
        · exact i3 t hlt hnot'
        · rcases hN2 with e | ⟨k, -, e, hg⟩
          · omega
          · exact hg t (by omega) ht

omit hr2 htwo in
/-- **A window with positive gaps suffices.** -/
theorem window_good (hr : 0 < r) (W : Finset ℤ) (h0 : (0 : ℤ) ∈ W)
    (hW : ∀ t, t ∉ W → GoodAt Bt c x y t ∧ GoodAt Bt c x y (t - 1)) (δ : ℤ) :
    (∀ t, PTest (Bt t) (Gt t) x y δ) ↔ ∀ t ∈ W, PTest (Bt t) (Gt t) x y δ := by
  have step : ∀ s δ, GoodAt Bt c x y s → (CFs Bt Gt c x y (s + 1) δ ↔ CFs Bt Gt c x y s δ) :=
    fun s δ hs => L.cfs_step hR hr hG0 hx hy hs.1 hs.2 δ
  refine L.window hR hr hG0 hx hy hall W h0 (fun t => ?_) (fun t hd => ⟨t, ?_, hd⟩) δ
  · by_cases ht : t ∈ W
    · exact ⟨t, ht, fun _ => Iff.rfl⟩
    by_cases hb : ∃ w ∈ W, w < t
    · have hA : (W.filter (· < t)).Nonempty := by
        obtain ⟨w, hw, hwt⟩ := hb; exact ⟨w, Finset.mem_filter.2 ⟨hw, hwt⟩⟩
      set t' := (W.filter (· < t)).max' hA with ht'
      have m1 := Finset.max'_mem _ hA
      rw [← ht', Finset.mem_filter] at m1
      have m2 : ∀ w ∈ W, w < t → w ≤ t' := fun w hw hwt =>
        Finset.le_max' _ w (Finset.mem_filter.2 ⟨hw, hwt⟩)
      refine ⟨t', m1.1, fun δ => ?_⟩
      have chain : ∀ m : ℕ, t' + m ≤ t → (CFs Bt Gt c x y (t' + m) δ ↔ CFs Bt Gt c x y t' δ) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          push_cast at hm ⊢
          have hnot : t' + m + 1 ∉ W := by
            intro hw
            rcases eq_or_lt_of_le (show t' + m + 1 ≤ t by omega) with e | e
            · exact ht (e ▸ hw)
            · have := m2 _ hw e; omega
          have := step (t' + m) δ (by have := (hW _ hnot).2; rwa [add_sub_cancel_right] at this)
          rw [← add_assoc]; exact this.trans (ih (by omega))
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t - t' by omega)
      have := chain m (by omega)
      rwa [show t' + m = t by omega] at this
    · push Not at hb
      have hA : (W.filter (t < ·)).Nonempty := by
        refine ⟨0, Finset.mem_filter.2 ⟨h0, ?_⟩⟩
        rcases eq_or_lt_of_le (hb 0 h0) with e | e
        · exact absurd (e ▸ h0) ht
        · exact e
      set t' := (W.filter (t < ·)).min' hA with ht'
      have m1 := Finset.min'_mem _ hA
      rw [← ht', Finset.mem_filter] at m1
      have m2 : ∀ w ∈ W, t < w → t' ≤ w := fun w hw hwt =>
        Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, hwt⟩)
      refine ⟨t', m1.1, fun δ => ?_⟩
      have chain : ∀ m : ℕ, t + m ≤ t' → (CFs Bt Gt c x y (t + m) δ ↔ CFs Bt Gt c x y t δ) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          push_cast at hm ⊢
          have hnot : t + m ∉ W := by
            intro hw
            rcases eq_or_lt_of_le (show t ≤ t + m by omega) with e | e
            · exact ht (e ▸ hw)
            · have := m2 _ hw e; omega
          have := step (t + m) δ (hW _ hnot).1
          rw [← add_assoc]; exact this.trans (ih (by omega))
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t' - t by omega)
      have := chain m (by omega)
      rw [show t + m = t' by omega] at this
      exact this.symm
  · by_contra h
    exact L.not_dirF_of_pos hR hr hG0 hx hy (hW t h).1.1 (hW t h).1.2 hd

end IsLine

end QuiverMutation.TLP
