import QuiverMutation.UnitAlgoSound

/-!
# The cost of the one-vertex extension algorithm on every input

Counting the ticks of `UnitAlgoDefs.lean` (the guard on the input reads it once, `n²(s + 1)` steps for
`s = Nat.size (maxAbs B)`; everything else handles entries in `[-6, 6]`):
* `cost_ancLoop_le`: the ancestor loop with fuel `f` costs `≤ (f + 1)(cSrc + cMut)`;
* `cost_gameC_le`: a game with `f` rounds costs `≤ f · cRound` (`cRound = cPick + (n+1)(cSrc + cMut) + cMut`);
* `cost_extC_le`: one choice of `v` costs `≤ cExt n = (n + 2) · fuel · cRound + 3n + cCheck`;
* `cost_decideUnitC_le`: `(decideUnitC B).cost ≤ PU n s = 64 (n + 2)⁹ (s + 1)`, and `PU_le : PU m s ≤ (m + s + 3)¹⁴`.
-/

namespace QuiverMutation

open Matrix Costed

variable {n : ℕ}

namespace UnitAlgo

/-- One round of a game. -/
def cRound (n : ℕ) : ℕ := cPick n + (n + 1) * (cSrc n + cMut n) + cMut n

/-- One choice of `v`. -/
def cExt (n : ℕ) : ℕ := (n + 2) * (fuel n * cRound n) + 3 * n + cCheck n

lemma cost_mutG (k : Fin n) (M : Mat n) (ms : List (Fin n)) : (mutG k M ms).cost = cMut n := rfl

lemma cost_ancLoop_le (H : Finset (Fin n)) (i : Fin n) :
    ∀ f (M : Mat n) ms, (ancLoop H i f M ms).cost ≤ (f + 1) * (cSrc n + cMut n) := by
  intro f
  induction f with
  | zero =>
    intro M ms
    simp only [ancLoop, cost_bind, cost_tick, cost_pure, cSrc]
    omega
  | succ f ih =>
    intro M ms
    have hX : cSrc n + cMut n + (f + 1) * (cSrc n + cMut n) = (f + 1 + 1) * (cSrc n + cMut n) := by ring
    simp only [ancLoop, cost_bind, cost_tick]
    split_ifs
    · simp only [cost_pure]; nlinarith
    · split
      · simp only [cost_pure]; nlinarith
      · simp only [cost_bind, cost_mutG]
        split
        · simp only [cost_pure]; nlinarith
        · rename_i M' ms' _
          have := ih M' ms'; omega

lemma cost_fireC_le (H : Finset (Fin n)) (i : Fin n) (M : Mat n) (ms : List (Fin n)) :
    (fireC H i M ms).cost ≤ (n + 1) * (cSrc n + cMut n) + cMut n := by
  have h := cost_ancLoop_le H i n M ms
  simp only [fireC, cost_bind]
  split
  · simp only [cost_pure]; omega
  · rw [cost_mutG]; omega

lemma cost_gameC_le (H : Finset (Fin n)) (d : Fin n) :
    ∀ f (M : Mat n) ms, (gameC H d f M ms).cost ≤ f * cRound n := by
  intro f
  induction f with
  | zero => intro M ms; simp [gameC]
  | succ f ih =>
    intro M ms
    have hX : cRound n + f * cRound n = (f + 1) * cRound n := by ring
    have hP : cPick n ≤ cRound n := by unfold cRound; omega
    have hR : cPick n + ((n + 1) * (cSrc n + cMut n) + cMut n) = cRound n := by unfold cRound; omega
    simp only [gameC, cost_bind, cost_tick]
    split_ifs
    · simp only [cost_pure]; omega
    · split
      · simp only [cost_pure]; omega
      · rename_i i _
        simp only [cost_bind]
        have h1 := cost_fireC_le H i M ms
        split
        · simp only [cost_pure]; omega
        · rename_i M' ms' _
          have := ih M' ms'; omega

lemma cost_insLoop_le (v : Fin n) :
    ∀ us (I : Finset (Fin n)) (M : Mat n) ms,
      (insLoop v us I M ms).cost ≤ us.length * (fuel n * cRound n + 1) := by
  intro us
  induction us with
  | nil => intro I M ms; simp [insLoop]
  | cons u us ih =>
    intro I M ms
    have hX : fuel n * cRound n + 1 + us.length * (fuel n * cRound n + 1) =
        (us.length + 1) * (fuel n * cRound n + 1) := by
      ring
    simp only [insLoop, List.length_cons, cost_bind, cost_tick]
    split_ifs
    · have := ih I M ms; nlinarith
    · simp only [cost_bind]
      have h1 := cost_gameC_le I u (fuel n) M ms
      split
      · rename_i M' ms' _
        have := ih (insert u I) M' ms'; omega
      · simp only [cost_pure]; omega

lemma cost_checkC (M : Mat n) : (checkC M).cost = cCheck n := rfl

lemma cost_pivotC_le (M : Mat n) (ms : List (Fin n)) (v : Fin n) :
    (pivotC M ms v).cost ≤ 2 * n + fuel n * cRound n + cCheck n := by
  simp only [pivotC, cost_bind, cost_tick]
  split
  · simp only [cost_pure]; omega
  · rename_i p _
    simp only [cost_bind]
    have h1 := cost_gameC_le (Finset.univ.erase p) p (fuel n) M ms
    split
    · rw [cost_checkC]; omega
    · simp only [cost_pure]; omega

lemma cost_extC_le (B : Mat n) (v : Fin n) : (extC B v).cost ≤ cExt n := by
  have h0 := cost_insLoop_le v (List.finRange n) ∅ B []
  rw [List.length_finRange] at h0
  have hX : n * (fuel n * cRound n + 1) + fuel n * cRound n + fuel n * cRound n =
      (n + 2) * (fuel n * cRound n) + n := by ring
  unfold cExt
  simp only [extC, cost_bind]
  split
  · simp only [cost_pure]; omega
  · rename_i M ms _
    simp only [cost_bind]
    have h1 := cost_gameC_le (Finset.univ.erase v) v (fuel n) M ms
    split
    · rw [cost_checkC]; omega
    · rename_i M' ms' _
      have := cost_pivotC_le M' ms' v; omega
    · simp only [cost_pure]; omega

lemma cost_anyL_le {α : Type} (l : List α) (p : α → Costed Bool) (c : ℕ) (h : ∀ a ∈ l, (p a).cost ≤ c) :
    (anyL l p).cost ≤ l.length * c := by
  induction l with
  | nil => simp [anyL]
  | cons a l ih =>
    simp only [anyL, cost_bind, cost_pure, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.succ_mul]
    omega

/-! ### The closed form -/

lemma cAnc_le (n : ℕ) : cAnc n ≤ 2 * (n + 1) ^ 3 := by unfold cAnc; nlinarith

lemma cSrc_add_cMut_le (n : ℕ) : cSrc n + cMut n ≤ 20 * (n + 1) ^ 3 := by
  have := cAnc_le n
  unfold cSrc cMut; nlinarith

lemma cRound_le (n : ℕ) : cRound n ≤ 44 * (n + 1) ^ 4 := by
  have h1 := cAnc_le n
  have h2 := cSrc_add_cMut_le n
  have h3 : (n + 1) * (cSrc n + cMut n) ≤ 20 * (n + 1) ^ 4 := by
    calc (n + 1) * (cSrc n + cMut n) ≤ (n + 1) * (20 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ h2
      _ = 20 * (n + 1) ^ 4 := by ring
  have h4 : cPick n ≤ 8 * (n + 1) ^ 4 := by
    unfold cPick
    have : n * (cAnc n + 2 * n + 2) ≤ (n + 1) * (2 * (n + 1) ^ 3 + 2 * (n + 1) + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e : (n + 1) * (2 * (n + 1) ^ 3 + 2 * (n + 1) + 2) = 2 * (n + 1) ^ 4 + 2 * (n + 1) ^ 2 + 2 * (n + 1) := by
      ring
    have a1 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a2 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have h5 : cMut n ≤ 16 * (n + 1) ^ 4 := by unfold cMut; nlinarith
  unfold cRound; omega

lemma cExt_le (n : ℕ) : cExt n ≤ 54 * (n + 2) ^ 8 := by
  have h1 := cRound_le n
  have hN : n + 1 ≤ n + 2 := by omega
  have hf : fuel n ≤ (n + 2) ^ 3 := by
    unfold fuel
    have : n ^ 3 < (n + 2) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have h4 : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left hN 4
  have h2 : fuel n * cRound n ≤ 44 * (n + 2) ^ 7 := by
    calc fuel n * cRound n ≤ (n + 2) ^ 3 * (44 * (n + 2) ^ 4) := Nat.mul_le_mul hf (h1.trans (by omega))
      _ = 44 * (n + 2) ^ 7 := by ring
  have h3 : (n + 2) * (fuel n * cRound n) ≤ 44 * (n + 2) ^ 8 := by
    calc (n + 2) * (fuel n * cRound n) ≤ (n + 2) * (44 * (n + 2) ^ 7) := Nat.mul_le_mul_left _ h2
      _ = 44 * (n + 2) ^ 8 := by ring
  have hc : cCheck n ≤ 7 * (n + 2) ^ 8 := by
    have hA := cAnc_le n
    have e1 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hN 3
    have e2 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : cCheck n ≤ 7 * (n + 2) ^ 4 := by
      unfold cCheck
      have : n * (cAnc n + n + 2) ≤ (n + 2) * (2 * (n + 2) ^ 3 + (n + 2) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    omega
  have h2n : 3 * n ≤ 3 * (n + 2) ^ 8 := by
    have : n + 2 ≤ (n + 2) ^ 8 := Nat.le_self_pow (by norm_num) _
    omega
  unfold cExt; omega

end UnitAlgo

open UnitAlgo

/-- **The cost polynomial**: `PU n s = 64 (n + 2)⁹ (s + 1)`. -/
def PU (n s : ℕ) : ℕ := 64 * (n + 2) ^ 9 * (s + 1)

theorem PU_mono {m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') : PU m s ≤ PU m' s' := by
  unfold PU; gcongr

/-- A closed form: `PU m s ≤ (m + s + 3)¹⁴`. -/
theorem PU_le (m s : ℕ) : PU m s ≤ (m + s + 3) ^ 14 := by
  unfold PU
  have h1 : 64 ≤ (m + s + 3) ^ 4 :=
    le_trans (by norm_num : 64 ≤ 3 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
  have h2 : (m + 2) ^ 9 ≤ (m + s + 3) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have h3 : s + 1 ≤ m + s + 3 := by omega
  calc 64 * (m + 2) ^ 9 * (s + 1) ≤ (m + s + 3) ^ 4 * (m + s + 3) ^ 9 * (m + s + 3) := by gcongr
    _ = (m + s + 3) ^ 14 := by ring

/-- **The cost bound on every input.** -/
theorem cost_decideUnitC_le {n : ℕ} (B : Mat n) : (decideUnitC B).cost ≤ PU n (Nat.size (maxAbs B)) := by
  have hE := cExt_le n
  have hany := cost_anyL_le (List.finRange n) (extC B) (cExt n) fun v _ => cost_extC_le B v
  rw [List.length_finRange] at hany
  have hc : (decideUnitC B).cost ≤ n * n * (Nat.size (maxAbs B) + 1) + n * cExt n := by
    simp only [decideUnitC, cost_bind, cost_tick]
    split_ifs
    · omega
    · simp only [cost_pure]; omega
  generalize Nat.size (maxAbs B) = s at hc ⊢
  have e1 : n * n * (s + 1) ≤ (n + 2) ^ 9 * (s + 1) := by
    apply Nat.mul_le_mul_right
    calc n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (n + 2) ^ 2 := by ring
      _ ≤ (n + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : n * cExt n ≤ 54 * (n + 2) ^ 9 * (s + 1) := by
    calc n * cExt n ≤ (n + 2) * (54 * (n + 2) ^ 8) := Nat.mul_le_mul (by omega) hE
      _ = 54 * (n + 2) ^ 9 * 1 := by ring
      _ ≤ 54 * (n + 2) ^ 9 * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  unfold PU
  have : (n + 2) ^ 9 * (s + 1) + 54 * (n + 2) ^ 9 * (s + 1) ≤ 64 * (n + 2) ^ 9 * (s + 1) := by
    nlinarith [Nat.zero_le ((n + 2) ^ 9 * (s + 1))]
  omega

end QuiverMutation
