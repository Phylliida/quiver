import QuiverMutation.CollatzCycle.Arith
import QuiverMutation.WordProblem.AffineReach

/-!
# A six-rule affine graph for nontrivial Collatz cycles

The coordinates are the candidate `m`, the current value `x`,
and an integer clock `h`. Seeds are `(m, m, 1)` for `m ≥ 3`. An odd shortcut step
multiplies the clock by two and an even step divides it by two. At the minimum of
any nontrivial cycle, this clock stays integral and finishes even. The ordinary
`1 ↔ 2` cycle leaves the clock unchanged, which is also essential for the converse
since the graph is traversed in either direction.

The cyclic-shift construction uses `powerRules`, which scales the accepting clock
by two and marks clock 2. `powerConnected_iff_cycle` verifies the same criterion.
-/

namespace CollatzCycle.ClockGraph

open WordProblem.AffineReach

def cfg (m x h : ℤ) : Vec 3 := ![m, x, h]

def start : Vec 3 := cfg 3 3 1

def goal : Vec 3 := cfg 0 0 0

private def diagonal (a b h : ℤ) (ha : a ≠ 0) : Embedding 1 3 where
  linear := {
    toFun := fun v => cfg (a * v 0) (a * v 0) 0
    map_zero' := by ext i; fin_cases i <;> simp [cfg]
    map_add' := by intro x y; ext i; fin_cases i <;> simp [cfg, Pi.add_apply, mul_add] }
  offset := cfg b b h
  inj := by
    intro x y he
    have hxy : a * x 0 = a * y 0 := congrFun he 0
    ext i; fin_cases i
    exact mul_left_cancel₀ ha hxy

private def rectangular (a b c : ℤ) (ha : a ≠ 0) (hc : c ≠ 0) : Embedding 3 3 where
  linear := {
    toFun := fun v => cfg (v 0) (a * v 1) (c * v 2)
    map_zero' := by ext i; fin_cases i <;> simp [cfg]
    map_add' := by intro x y; ext i; fin_cases i <;> simp [cfg, Pi.add_apply, mul_add] }
  offset := cfg 0 b 0
  inj := by
    intro x y he
    have h0 : x 0 = y 0 := congrFun he 0
    have h1 : a * x 1 = a * y 1 := congrFun he 1
    have h2 : c * x 2 = c * y 2 := congrFun he 2
    ext i; fin_cases i
    · exact h0
    · exact mul_left_cancel₀ ha h1
    · exact mul_left_cancel₀ hc h2

private def evenPlane (b : ℤ) : Embedding 2 3 where
  linear := {
    toFun := fun v => cfg (v 0) (v 0) (2 * v 1)
    map_zero' := by ext i; fin_cases i <;> simp [cfg]
    map_add' := by intro x y; ext i; fin_cases i <;> simp [cfg, Pi.add_apply, mul_add] }
  offset := cfg 0 0 b
  inj := by
    intro x y he
    have h0 : x 0 = y 0 := congrFun he 0
    have h1 : 2 * x 1 = 2 * y 1 := congrFun he 2
    ext i; fin_cases i
    · exact h0
    · change x 1 = y 1
      omega

@[simp] private theorem diagonal_point (a b h : ℤ) (ha : a ≠ 0) (v : Vec 1) :
    (diagonal a b h ha).point v = cfg (a * v 0 + b) (a * v 0 + b) h := by
  ext i; fin_cases i <;> simp [Embedding.point, diagonal, cfg, Pi.add_apply]

@[simp] private theorem rect_point (a b c : ℤ) (ha : a ≠ 0) (hc : c ≠ 0) (v : Vec 3) :
    (rectangular a b c ha hc).point v = cfg (v 0) (a * v 1 + b) (c * v 2) := by
  ext i; fin_cases i <;> simp [Embedding.point, rectangular, cfg, Pi.add_apply]

@[simp] private theorem evenPlane_point (b : ℤ) (v : Vec 2) :
    (evenPlane b).point v = cfg (v 0) (v 0) (2 * v 1 + b) := by
  ext i; fin_cases i <;> simp [Embedding.point, evenPlane, cfg, Pi.add_apply]

private def candidate (bit : ℤ) : Rule 3 :=
  ⟨1, diagonal 1 3 1 one_ne_zero, diagonal 2 (3 + bit) 1 two_ne_zero⟩

private def evenStep : Rule 3 :=
  ⟨3, rectangular 2 0 2 two_ne_zero two_ne_zero, rectangular 1 0 1 one_ne_zero one_ne_zero⟩

private def oddStep : Rule 3 :=
  ⟨3, rectangular 2 1 1 two_ne_zero one_ne_zero, rectangular 3 2 2 (by decide) two_ne_zero⟩

private def clockShift : Rule 3 := ⟨2, evenPlane 0, evenPlane 2⟩

private def diagonalShift : Rule 3 := ⟨1, diagonal 1 0 0 one_ne_zero, diagonal 1 1 0 one_ne_zero⟩

/-- Binary enumeration, shortcut Collatz steps and translations in the accepting set. -/
def rules : List (Rule 3) :=
  [candidate 0, candidate 1, evenStep, oddStep, clockShift, diagonalShift]

private abbrev Reach := Connected rules

private theorem candidate_edge (r : ℤ) (hr : r = 0 ∨ r = 1) (a : ℤ) :
    Reach (cfg (a + 3) (a + 3) 1) (cfg (2 * a + (3 + r)) (2 * a + (3 + r)) 1) := by
  have h := connected_rule (rules := rules) (r := candidate r)
    (by rcases hr with rfl | rfl <;> simp [rules]) (![a])
  simpa [candidate] using h

private theorem even_edge (m x h : ℤ) : Reach (cfg m (2 * x) (2 * h)) (cfg m x h) := by
  simpa [evenStep] using connected_rule (rules := rules) (r := evenStep) (by simp [rules]) (![m, x, h])

private theorem odd_edge (m x h : ℤ) : Reach (cfg m (2 * x + 1) h) (cfg m (3 * x + 2) (2 * h)) := by
  simpa [oddStep] using connected_rule (rules := rules) (r := oddStep) (by simp [rules]) (![m, x, h])

private theorem clock_edge (m h : ℤ) : Reach (cfg m m (2 * h)) (cfg m m (2 * h + 2)) := by
  simpa [clockShift] using connected_rule (rules := rules) (r := clockShift) (by simp [rules]) (![m, h])

private theorem diagonal_edge (m : ℤ) : Reach (cfg m m 0) (cfg (m + 1) (m + 1) 0) := by
  simpa [diagonalShift] using connected_rule (rules := rules) (r := diagonalShift) (by simp [rules]) (![m])

/-! ### Soundness -/

/-- Integer shortcut Collatz together with the additive exponent of the clock. -/
private def tick (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 - 1) else (3 * (p.1 / 2) + 2, p.2 + 1)

@[simp] private theorem tick_even (x h : ℤ) : tick (2 * x, h) = (x, h - 1) := by
  have hd : (2 * x) / 2 = x := by omega
  simp [tick, hd]

@[simp] private theorem tick_odd (x h : ℤ) : tick (2 * x + 1, h) = (3 * x + 2, h + 1) := by
  have hd : (2 * x + 1) / 2 = x := by omega
  simp [tick, hd]

private theorem tick_nat (n : ℕ) (t : ℤ) : (tick ((n : ℤ), t)).1 = (sc n : ℤ) := by
  have hd : ((n : ℤ) / 2) = ((n / 2 : ℕ) : ℤ) := by omega
  by_cases h : n % 2 = 0
  · have h' : (n : ℤ) % 2 = 0 := by omega
    rw [tick, if_pos h', sc_even h]
    exact hd
  · have h' : (n : ℤ) % 2 ≠ 0 := by omega
    rw [sc_odd (by omega), tick, if_neg h']
    change 3 * ((n : ℤ) / 2) + 2 = (↑((3 * n + 1) / 2) : ℤ)
    omega

private theorem tick_iterate_nat (i n : ℕ) (t : ℤ) : (tick^[i] ((n : ℤ), t)).1 = (sc^[i] n : ℤ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize tick^[i] ((n : ℤ), t) = p at ih ⊢
    obtain ⟨x, s⟩ := p
    change x = (sc^[i] n : ℤ) at ih
    subst x
    exact tick_nat _ _

private theorem tick_translate (p : ℤ × ℤ) (t : ℤ) :
    tick (p.1, p.2 + t) = ((tick p).1, (tick p).2 + t) := by
  obtain ⟨x, h⟩ := p
  simp only [tick]
  split <;> congr 1 <;> omega

private theorem tick_iterate_translate (i : ℕ) (p : ℤ × ℤ) (t : ℤ) :
    tick^[i] (p.1, p.2 + t) = ((tick^[i] p).1, (tick^[i] p).2 + t) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, tick_translate]

/-- On the ordinary shortcut cycle the clock is determined by the starting clock and the current value. -/
private theorem trivial_cycle_clock (p : ℤ × ℤ) (hp : p.1 = 1 ∨ p.1 = 2) (k : ℕ) :
    let q := tick^[k] p
    (q.1 = 1 ∨ q.1 = 2) ∧ q.2 - (if q.1 = 2 then 1 else 0) = p.2 - (if p.1 = 2 then 1 else 0) := by
  induction k with
  | zero => exact ⟨hp, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize tick^[k] p = q at ih ⊢
    obtain ⟨x, h⟩ := q
    obtain ⟨hx, he⟩ := ih
    change x = 1 ∨ x = 2 at hx
    rcases hx with rfl | rfl
    · have ht : tick (1, h) = (2, h + 1) := by simp [tick]
      rw [ht]
      exact ⟨Or.inr rfl, by simpa using he⟩
    · have ht : tick (2, h) = (1, h - 1) := by simp [tick]
      rw [ht]
      exact ⟨Or.inl rfl, by simpa using he⟩

/-- In the absence of a nontrivial cycle, equal positive shortcut iterates have equal clocks. -/
private theorem tick_eq_of_same_value (hnc : ¬ShortcutCycle) {m : ℕ} (hm : 0 < m) (i j : ℕ)
    (he : (tick^[i] ((m : ℤ), 0)).1 = (tick^[j] ((m : ℤ), 0)).1) :
    tick^[i] ((m : ℤ), 0) = tick^[j] ((m : ℤ), 0) := by
  wlog hle : i ≤ j generalizing i j
  · exact (this j i he.symm (by omega)).symm
  by_cases hij : i = j
  · subst j; rfl
  let k := j - i
  have hk : 0 < k := by dsimp [k]; omega
  have hj : j = k + i := by dsimp [k]; omega
  rw [tick_iterate_nat, tick_iterate_nat, Nat.cast_inj, hj, Function.iterate_add_apply] at he
  have hs : sc^[i] m = 1 ∨ sc^[i] m = 2 := by
    have hpos := sc_iterate_pos hm i
    by_contra hnot
    exact hnc ⟨sc^[i] m, k, by omega, hk, he.symm⟩
  let p := tick^[i] ((m : ℤ), 0)
  have hp : p.1 = 1 ∨ p.1 = 2 := by
    change (tick^[i] ((m : ℤ), 0)).1 = 1 ∨ (tick^[i] ((m : ℤ), 0)).1 = 2
    rw [tick_iterate_nat]
    rcases hs with h | h <;> simp [h]
  rw [hj, Function.iterate_add_apply]
  change p = tick^[k] p
  have hf : p.1 = (tick^[k] p).1 := by
    change (tick^[i] ((m : ℤ), 0)).1 = (tick^[k] (tick^[i] ((m : ℤ), 0))).1
    rw [← Function.iterate_add_apply, tick_iterate_nat, tick_iterate_nat, Nat.cast_inj,
      Function.iterate_add_apply]
    exact he
  have hclock := (trivial_cycle_clock p hp k).2
  rw [← hf] at hclock
  exact Prod.ext hf (by omega)

private def Joins (p q : ℤ × ℤ) : Prop := ∃ i j : ℕ, tick^[i] p = tick^[j] q

private theorem joins_next (p q : ℤ × ℤ) : Joins p q ↔ Joins p (tick q) := by
  constructor
  · rintro ⟨i, j, h⟩
    refine ⟨i + 1, j, ?_⟩
    rw [Function.iterate_succ_apply', ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact congrArg tick h
  · rintro ⟨i, j, h⟩
    exact ⟨i, j + 1, by rwa [Function.iterate_succ_apply]⟩

private def Good (p : Vec 3) : Prop :=
  3 ≤ p 0 ∧ ∃ e : ℕ, p 2 = (2 : ℤ) ^ e ∧ Joins (p 0, 0) (p 1, (e : ℤ))

private theorem good_seed (m : ℤ) : Good (cfg m m 1) ↔ 3 ≤ m := by
  exact ⟨And.left, fun h => ⟨h, 0, rfl, ⟨0, 0, rfl⟩⟩⟩

private theorem double_pow (h : ℤ) (e : ℕ) :
    2 * h = (2 : ℤ) ^ e ↔ ∃ k : ℕ, e = k + 1 ∧ h = (2 : ℤ) ^ k := by
  cases e with
  | zero => simp only [pow_zero]; omega
  | succ e =>
    rw [pow_succ']
    constructor
    · exact fun h' => ⟨e, rfl, mul_left_cancel₀ two_ne_zero h'⟩
    · rintro ⟨k, hk, rfl⟩
      have : e = k := by omega
      rw [this]

private theorem good_double (m x y h : ℤ)
    (hj : ∀ e : ℕ, Joins (m, 0) (x, (e : ℤ)) ↔ Joins (m, 0) (y, (e : ℤ) + 1)) :
    Good (cfg m x h) ↔ Good (cfg m y (2 * h)) := by
  constructor
  · rintro ⟨hm, e, he, hJ⟩
    refine ⟨hm, e + 1, ?_, ?_⟩
    · change h = (2 : ℤ) ^ e at he
      change 2 * h = _
      rw [pow_succ', ← he]
    · simpa only [Nat.cast_succ] using (hj e).1 hJ
  · rintro ⟨hm, e, he, hJ⟩
    obtain ⟨k, rfl, hk⟩ := (double_pow h e).1 he
    exact ⟨hm, k, hk, (hj k).2 (by simpa only [Nat.cast_succ] using hJ)⟩

private theorem good_even (m x h : ℤ) : Good (cfg m (2 * x) (2 * h)) ↔ Good (cfg m x h) := by
  refine (good_double m x (2 * x) h (fun e => ?_)).symm
  simpa using (joins_next (m, 0) (2 * x, (e : ℤ) + 1)).symm

private theorem good_odd (m x h : ℤ) : Good (cfg m (2 * x + 1) h) ↔ Good (cfg m (3 * x + 2) (2 * h)) := by
  exact good_double m _ _ h fun e => by simpa using joins_next (m, 0) (2 * x + 1, (e : ℤ))

private theorem not_good_even_diagonal (hnc : ¬ShortcutCycle) (m h : ℤ) : ¬Good (cfg m m (2 * h)) := by
  rintro ⟨hm, e, hh, i, j, he⟩
  change 3 ≤ m at hm
  obtain ⟨k, rfl, _⟩ := (double_pow h e).1 hh
  change tick^[i] (m, 0) = tick^[j] (m, ((k + 1 : ℕ) : ℤ)) at he
  have htranslate := tick_iterate_translate j (m, 0) ((k + 1 : ℕ) : ℤ)
  simp only [zero_add] at htranslate
  rw [htranslate] at he
  have hvals := congrArg Prod.fst he
  change (tick^[i] (m, 0)).1 = (tick^[j] (m, 0)).1 at hvals
  have hm' : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hpos : 0 < m.toNat := by omega
  have heq : tick^[i] (m, 0) = tick^[j] (m, 0) := by
    rw [← hm'] at hvals ⊢
    exact tick_eq_of_same_value hnc hpos i j hvals
  rw [heq] at he
  have h := congrArg Prod.snd he
  simp only at h
  omega

private theorem good_invariant (hnc : ¬ShortcutCycle) {p q : Vec 3} (h : Step rules p q) : Good p ↔ Good q := by
  obtain ⟨r, hr, v, rfl, rfl⟩ := h
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [candidate, diagonal_point, one_mul, add_zero, good_seed]
    omega
  · simp only [candidate, diagonal_point, one_mul, good_seed]
    omega
  · change Vec 3 at v
    simpa [evenStep] using good_even (v 0) (v 1) (v 2)
  · change Vec 3 at v
    simpa [oddStep] using good_odd (v 0) (v 1) (v 2)
  · change Vec 2 at v
    simp only [clockShift, evenPlane_point, add_zero]
    rw [show 2 * v 1 + 2 = 2 * (v 1 + 1) by ring]
    exact iff_of_false (not_good_even_diagonal hnc _ _) (not_good_even_diagonal hnc _ _)
  · simp only [diagonalShift, diagonal_point, one_mul, add_zero]
    exact iff_of_false (not_good_even_diagonal hnc _ 0) (not_good_even_diagonal hnc _ 0)

theorem cycle_of_connected (h : Connected rules start goal) : ShortcutCycle := by
  by_contra hnc
  have hg : ∀ {p q}, Connected rules p q → (Good p ↔ Good q) := by
    intro p q hpq
    induction hpq with
    | rel _ _ h => exact good_invariant hnc h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact not_good_even_diagonal hnc 0 0 ((hg h).1 ((good_seed 3).2 le_rfl))

/-! ### Completeness -/

private theorem reach_candidate (a : ℕ) : Reach start (cfg ((a : ℤ) + 3) ((a : ℤ) + 3) 1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      exact Relation.EqvGen.refl _
    have hl : a / 2 < a := by omega
    have hb : ((a % 2 : ℕ) : ℤ) = 0 ∨ ((a % 2 : ℕ) : ℤ) = 1 := by omega
    have he : 2 * ((a / 2 : ℕ) : ℤ) + (3 + ((a % 2 : ℕ) : ℤ)) = (a : ℤ) + 3 := by omega
    exact Relation.EqvGen.trans _ _ _ (ih (a / 2) hl)
      (by simpa only [he] using candidate_edge _ hb ((a / 2 : ℕ) : ℤ))

private theorem reach_clock_zero (m : ℤ) (h : ℕ) : Reach (cfg m m (2 * (h : ℤ))) (cfg m m 0) := by
  induction h with
  | zero => exact Relation.EqvGen.refl _
  | succ h ih =>
    have he : 2 * ((h + 1 : ℕ) : ℤ) = 2 * (h : ℤ) + 2 := by omega
    rw [he]
    exact Relation.EqvGen.trans _ _ _ (clock_edge m (h : ℤ)).symm ih

/-- Every nonnegative candidate on the zero-clock diagonal reaches the goal. -/
theorem reach_goal (m : ℕ) : Reach (cfg m m 0) goal := by
  induction m with
  | zero => exact Relation.EqvGen.refl _
  | succ m ih =>
    simpa only [Nat.cast_succ] using Relation.EqvGen.trans _ _ _ (diagonal_edge (m : ℤ)).symm ih

private theorem minimum_cycle (h : ShortcutCycle) :
    ∃ m k : ℕ, 3 ≤ m ∧ 0 < k ∧ sc^[k] m = m ∧ ∀ i, m ≤ sc^[i] m := by
  classical
  have hex : ∃ m : ℕ, 3 ≤ m ∧ ∃ k : ℕ, 0 < k ∧ sc^[k] m = m := by
    obtain ⟨m, k, hm, hk, he⟩ := h
    exact ⟨m, hm, k, hk, he⟩
  let m := Nat.find hex
  obtain ⟨hm, k, hk, he⟩ := Nat.find_spec hex
  refine ⟨m, k, hm, hk, he, fun i => ?_⟩
  have hperiod : sc^[k] (sc^[i] m) = sc^[i] m := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, he]
  have hi : 3 ≤ sc^[i] m := by
    have hpos := sc_iterate_pos (show 0 < m by omega) i
    by_contra hsmall
    have hs : sc^[i] m = 1 ∨ sc^[i] m = 2 := by omega
    have hpow : sc^[k * (i + 1)] m = m := Function.IsPeriodicPt.mul_const (f := sc) he (i + 1)
    have hki : i ≤ k * (i + 1) := by
      have hh := Nat.mul_le_mul_right (i + 1) (show 1 ≤ k by omega)
      omega
    let j := k * (i + 1) - i
    have hji : k * (i + 1) = j + i := by dsimp [j]; omega
    rw [hji, Function.iterate_add_apply] at hpow
    have hb : sc^[j] (sc^[i] m) ≤ 2 := by
      rcases hs with h1 | h2
      · rw [h1]; exact sc_iterate_one _
      · rw [h2, show 2 = sc 1 by decide, ← Function.iterate_succ_apply]; exact sc_iterate_one _
    omega
  exact Nat.find_min' hex ⟨hi, k, hk, hperiod⟩

/-- Along an orbit from its minimum `m`, the clock satisfies `x ≤ m * h`, strictly after step one.
The reachability argument uses only the two branch rules. -/
private theorem simulate_minimum_of {reach : Vec 3 → Vec 3 → Prop}
    (hrefl : ∀ p, reach p p) (htrans : ∀ {p q r}, reach p q → reach q r → reach p r)
    (he : ∀ m x h : ℤ, reach (cfg m (2 * x) (2 * h)) (cfg m x h))
    (ho : ∀ m x h : ℤ, reach (cfg m (2 * x + 1) h) (cfg m (3 * x + 2) (2 * h)))
    (m : ℕ) (hmin : ∀ i, m ≤ sc^[i] m) (hm : 3 ≤ m) (i : ℕ) :
    ∃ e : ℕ, reach (cfg m m 1) (cfg m (sc^[i] m : ℕ) ((2 : ℤ) ^ e)) ∧
      (sc^[i] m : ℤ) ≤ m * (2 : ℤ) ^ e ∧ (0 < i → (sc^[i] m : ℤ) < m * (2 : ℤ) ^ e) := by
  have hodd : m % 2 = 1 := by
    have h := hmin 1
    change m ≤ sc m at h
    by_cases hv : m % 2 = 0
    · rw [sc_even hv] at h; omega
    · omega
  induction i with
  | zero => exact ⟨0, hrefl _, by simp, by omega⟩
  | succ i ih =>
    obtain ⟨e, hreach, hle, hlt⟩ := ih
    let x := sc^[i] m
    have hx : m ≤ x := hmin i
    change reach (cfg m m 1) (cfg m x ((2 : ℤ) ^ e)) at hreach
    change (x : ℤ) ≤ m * (2 : ℤ) ^ e at hle
    change 0 < i → (x : ℤ) < m * (2 : ℤ) ^ e at hlt
    rw [Function.iterate_succ_apply']
    change ∃ e : ℕ, reach (cfg m m 1) (cfg m (sc x : ℕ) ((2 : ℤ) ^ e)) ∧
      (sc x : ℤ) ≤ m * (2 : ℤ) ^ e ∧ (0 < i + 1 → (sc x : ℤ) < m * (2 : ℤ) ^ e)
    by_cases hex : x % 2 = 0
    · have hei : 0 < e := by
        by_contra h
        have he : e = 0 := by omega
        rw [he, pow_zero, mul_one] at hle
        have hxm : x = m := by omega
        omega
      have hip : 0 < i := by
        by_contra h
        have hi : i = 0 := by omega
        have hxm : x = m := by simp [x, hi]
        omega
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hei.ne'
      have heven : (x : ℤ) = 2 * ((x / 2 : ℕ) : ℤ) := by omega
      have hscale : (m : ℤ) * (2 : ℤ) ^ (e + 1) = 2 * ((m : ℤ) * (2 : ℤ) ^ e) := by rw [pow_succ']; ring
      have hs := hlt hip
      rw [hscale, heven] at hs
      rw [sc_even hex]
      exact ⟨e, htrans hreach (by rw [pow_succ', heven]; exact he _ _ _),
        by omega, fun _ => by omega⟩
    · have he : (x : ℤ) = 2 * ((x / 2 : ℕ) : ℤ) + 1 := by omega
      have ht : (sc x : ℤ) = 3 * ((x / 2 : ℕ) : ℤ) + 2 := by rw [sc_odd (by omega)]; omega
      have hs : (sc x : ℤ) < 2 * (x : ℤ) := by omega
      have hscale : (m : ℤ) * (2 : ℤ) ^ (e + 1) = 2 * ((m : ℤ) * (2 : ℤ) ^ e) := by rw [pow_succ']; ring
      have hlt' : (sc x : ℤ) < m * (2 : ℤ) ^ (e + 1) := by rw [hscale]; omega
      exact ⟨e + 1, htrans hreach (by rw [pow_succ', he, ht]; exact ho _ _ _),
        hlt'.le, fun _ => hlt'⟩

theorem connected_of_cycle (h : ShortcutCycle) : Connected rules start goal := by
  obtain ⟨m, k, hm, hk, hcycle, hmin⟩ := minimum_cycle h
  obtain ⟨e, he, -, hlt⟩ := simulate_minimum_of Relation.EqvGen.refl
    (fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc) even_edge odd_edge m hmin hm k
  simp only [hcycle] at he hlt
  have hcand : Reach start (cfg m m 1) := by
    have hd : ((m - 3 : ℕ) : ℤ) + 3 = m := by omega
    simpa only [hd] using reach_candidate (m - 3)
  have hpos : 0 < e := by
    by_contra h
    have hz : e = 0 := by omega
    simpa [hz] using hlt hk
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hzero := reach_clock_zero (m : ℤ) (2 ^ e)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hzero
  rw [pow_succ'] at he
  exact Relation.EqvGen.trans _ _ _ hcand
    (Relation.EqvGen.trans _ _ _ he (Relation.EqvGen.trans _ _ _ hzero (reach_goal m)))

/-- The endpoints are connected exactly when a nontrivial positive shortcut Collatz cycle exists. -/
theorem connected_iff_cycle : Connected rules start goal ↔ ShortcutCycle :=
  ⟨cycle_of_connected, connected_of_cycle⟩

/-! ### A version using powers of two on the accepting diagonal -/

/-- All positive even clocks that occur at the end of a cycle are powers of two.
The accepting rule can therefore scale the clock and use `2` as the goal clock. -/
private def powerAccept : Rule 3 :=
  ⟨2, evenPlane 0, {
    linear := {
      toFun := fun v => cfg (v 0) (v 0) (4 * v 1)
      map_zero' := by ext i; fin_cases i <;> simp [cfg]
      map_add' := by intro x y; ext i; fin_cases i <;> simp [cfg, Pi.add_apply, mul_add] }
    offset := 0
    inj := by
      intro x y he
      have h0 : x 0 = y 0 := congrFun he 0
      have h1 : 4 * x 1 = 4 * y 1 := congrFun he 2
      ext i; fin_cases i
      · exact h0
      · change x 1 = y 1
        omega }⟩

@[simp] private theorem powerAccept_dst (v : Vec 2) :
    powerAccept.dst.point v = cfg (v 0) (v 0) (4 * v 1) := by
  change cfg (v 0) (v 0) (4 * v 1) + 0 = _
  exact add_zero _

private def diagonalTwo : Rule 3 :=
  ⟨1, diagonal 1 0 2 one_ne_zero, diagonal 1 1 2 one_ne_zero⟩

/-- The six rules of the cyclic-shift presentation. -/
def powerRules : List (Rule 3) :=
  [candidate 0, candidate 1, evenStep, oddStep, powerAccept, diagonalTwo]

/-- The point marked in the cyclic-shift presentation. -/
def powerGoal : Vec 3 := cfg 3 3 2

private abbrev PowerReach := Connected powerRules

private theorem power_scale_edge (m h : ℤ) : PowerReach (cfg m m (2 * h)) (cfg m m (4 * h)) := by
  have edge := connected_rule (rules := powerRules) (r := powerAccept) (by simp [powerRules]) (![m, h])
  change Connected powerRules ((evenPlane 0).point ![m, h]) (powerAccept.dst.point ![m, h]) at edge
  simpa using edge

private theorem power_diagonal_edge (m : ℤ) : PowerReach (cfg m m 2) (cfg (m + 1) (m + 1) 2) := by
  simpa [diagonalTwo] using connected_rule (rules := powerRules) (r := diagonalTwo)
    (by simp [powerRules]) (![m])

private theorem power_good_invariant (hnc : ¬ShortcutCycle) {p q : Vec 3} (h : Step powerRules p q) :
    Good p ↔ Good q := by
  obtain ⟨r, hr, v, rfl, rfl⟩ := h
  have hcase : r ∈ rules ∨ r = powerAccept ∨ r = diagonalTwo := by
    simp only [powerRules, rules, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  rcases hcase with hr | rfl | rfl
  · exact good_invariant hnc ⟨r, hr, v, rfl, rfl⟩
  · change Vec 2 at v
    change Good ((evenPlane 0).point v) ↔ Good (powerAccept.dst.point v)
    rw [evenPlane_point, add_zero, powerAccept_dst, show (4 : ℤ) * v 1 = 2 * (2 * v 1) by ring]
    exact iff_of_false (not_good_even_diagonal hnc _ _) (not_good_even_diagonal hnc _ _)
  · simp only [diagonalTwo, diagonal_point, one_mul, add_zero]
    exact iff_of_false (not_good_even_diagonal hnc _ 1) (not_good_even_diagonal hnc _ 1)

private theorem power_reach_seed (a : ℕ) : PowerReach start (cfg ((a : ℤ) + 3) ((a : ℤ) + 3) 1) := by
  have hedge (r : ℤ) (hr : r = 0 ∨ r = 1) (z : ℤ) :
      PowerReach (cfg (z + 3) (z + 3) 1) (cfg (2 * z + (3 + r)) (2 * z + (3 + r)) 1) := by
    have h := connected_rule (rules := powerRules) (r := candidate r)
      (by rcases hr with rfl | rfl <;> simp [powerRules]) (![z])
    simpa [candidate] using h
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a = 0
    · subst a; exact Relation.EqvGen.refl _
    have hlt : a / 2 < a := by omega
    have hb : ((a % 2 : ℕ) : ℤ) = 0 ∨ ((a % 2 : ℕ) : ℤ) = 1 := by omega
    have he : 2 * ((a / 2 : ℕ) : ℤ) + (3 + ((a % 2 : ℕ) : ℤ)) = (a : ℤ) + 3 := by omega
    exact Relation.EqvGen.trans _ _ _ (ih (a / 2) hlt) (by simpa only [he] using hedge _ hb ((a / 2 : ℕ) : ℤ))

private theorem power_reach_two (m : ℤ) (e : ℕ) : PowerReach (cfg m m ((2 : ℤ) ^ (e + 1))) (cfg m m 2) := by
  induction e with
  | zero => exact Relation.EqvGen.refl _
  | succ e ih =>
    have hx : (2 : ℤ) ^ (e + 1) = 2 * 2 ^ e := pow_succ' _ _
    have hy : (2 : ℤ) ^ (e + 1 + 1) = 4 * 2 ^ e := by rw [pow_succ', hx]; ring
    exact Relation.EqvGen.trans _ _ _ (by rw [hx, hy]; exact (power_scale_edge m (2 ^ e)).symm) ih

private theorem power_reach_goal (a : ℕ) : PowerReach (cfg ((a : ℤ) + 3) ((a : ℤ) + 3) 2) powerGoal := by
  induction a with
  | zero => exact Relation.EqvGen.refl _
  | succ a ih =>
    have h : ((a + 1 : ℕ) : ℤ) + 3 = ((a : ℤ) + 3) + 1 := by omega
    rw [h]
    exact Relation.EqvGen.trans _ _ _ (power_diagonal_edge _).symm ih

/-- The clock-doubling graph has the same acceptance criterion as the original graph. -/
theorem powerConnected_iff_cycle : PowerReach start powerGoal ↔ ShortcutCycle := by
  constructor
  · intro h
    by_contra hnc
    have hg : ∀ {p q}, PowerReach p q → (Good p ↔ Good q) := by
      intro p q hpq
      induction hpq with
      | rel _ _ h => exact power_good_invariant hnc h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact not_good_even_diagonal hnc 3 1 ((hg h).1 ((good_seed 3).2 le_rfl))
  · intro h
    obtain ⟨m, k, hm, hk, hcycle, hmin⟩ := minimum_cycle h
    have he (m x h : ℤ) : PowerReach (cfg m (2 * x) (2 * h)) (cfg m x h) := by
      simpa [evenStep] using connected_rule (rules := powerRules) (r := evenStep)
        (by simp [powerRules]) (![m, x, h])
    have ho (m x h : ℤ) : PowerReach (cfg m (2 * x + 1) h) (cfg m (3 * x + 2) (2 * h)) := by
      simpa [oddStep] using connected_rule (rules := powerRules) (r := oddStep)
        (by simp [powerRules]) (![m, x, h])
    obtain ⟨e, horbit, -, hlt⟩ := simulate_minimum_of Relation.EqvGen.refl
      (fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc) he ho m hmin hm k
    simp only [hcycle] at horbit hlt
    have hd : ((m - 3 : ℕ) : ℤ) + 3 = (m : ℤ) := by omega
    have hne : e ≠ 0 := fun h0 => by simpa [h0] using hlt hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    exact Relation.EqvGen.trans _ _ _ (by simpa only [hd] using power_reach_seed (m - 3))
      (Relation.EqvGen.trans _ _ _ horbit (Relation.EqvGen.trans _ _ _ (power_reach_two m j)
        (by simpa only [hd] using power_reach_goal (m - 3))))

private theorem power_zero_clock {p q : Vec 3} (h : PowerReach p q) : p 2 = 0 ↔ q 2 = 0 := by
  have edge : ∀ {a b}, Step powerRules a b → (a 2 = 0 ↔ b 2 = 0) := by
    intro a b he
    obtain ⟨r, hr, v, rfl, rfl⟩ := he
    simp only [powerRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [candidate, cfg]
    · simp [candidate, cfg]
    · change Vec 3 at v
      simp [evenStep, cfg]
    · change Vec 3 at v
      simp [oddStep, cfg]
    · change Vec 2 at v
      change ((evenPlane 0).point v) 2 = 0 ↔ (powerAccept.dst.point v) 2 = 0
      simp [cfg]
    · simp [diagonalTwo, cfg]
  induction h with
  | rel _ _ h => exact edge h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The source label and the four labels named by powers of the rule shifter are unmarked
in the absence of a nontrivial positive cycle. The zero-clock label is in a separate component. -/
theorem powerLabels_unmarked (hnc : ¬ShortcutCycle) {p : Vec 3}
    (hp : p ∈ [start, cfg 4 4 1, cfg 3 4 2, cfg 3 5 2, cfg 3 3 0]) :
    ¬Connected powerRules p powerGoal := by
  have no (q : Vec 3) (hq : PowerReach start q) : ¬PowerReach q powerGoal :=
    fun h => hnc (powerConnected_iff_cycle.mp (Relation.EqvGen.trans _ _ _ hq h))
  have odd3 : PowerReach start (cfg 3 5 2) := by
    simpa [start, oddStep] using connected_rule (rules := powerRules) (r := oddStep)
      (by simp [powerRules]) (![3, 1, 1])
  have odd5 : PowerReach (cfg 3 5 2) (cfg 3 8 4) := by
    simpa [oddStep] using connected_rule (rules := powerRules) (r := oddStep)
      (by simp [powerRules]) (![3, 2, 2])
  have half8 : PowerReach (cfg 3 8 4) (cfg 3 4 2) := by
    simpa [evenStep] using connected_rule (rules := powerRules) (r := evenStep)
      (by simp [powerRules]) (![3, 4, 2])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact no _ (Relation.EqvGen.refl _)
  · exact no _ (power_reach_seed 1)
  · exact no _ (Relation.EqvGen.trans _ _ _ odd3 (Relation.EqvGen.trans _ _ _ odd5 half8))
  · exact no _ odd3
  · intro h
    have hz := (power_zero_clock h).1 rfl
    change (2 : ℤ) = 0 at hz
    omega

end CollatzCycle.ClockGraph
