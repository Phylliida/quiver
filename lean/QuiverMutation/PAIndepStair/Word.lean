import Mathlib

/-!
# The Stair26 word process

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §0; agent MIRA2S. This file is the only interface between
the machine half (the tape realizes `nextW`) and the ordinal half (`nextW` is a size-greedy ordinal descent).

A **word** is a chronological list of digits `W = (w_1, …, w_d)`; its **cost** (size) is `Σ (w_i + 1)`. The
process (Mira-Cult/math, `pa-independent-beepers/machines/M26/PROOF.md` §1, after A. Kapila's 51-state beeper,
hexagonmath.org 2611.00281v1, §2.1):

* a word with a positive digit, `W = U ++ [c] ++ 0^z` with `c > 0`, goes to
  `U ++ [c-1] ++ clip (B^∞) (z+2)`, where `B` is the part of `U ++ [c-1]` after the last digit of `U` that is
  `< c` (an implicit leading `0` if there is none), and `clip f r` is the longest prefix of the stream `f` of
  cost `≤ r`, extended by one clipped digit so that the cost is exactly `r`;
* the all-zero word `0^ζ` goes to the staircase `stair (ζ+2) = clip (1,2,3,…) (ζ+2)`.
-/

namespace PAIndepStair

/-- Words: chronological digit lists. -/
abbrev Word := List ℕ

/-- The cost (size) `Σ (w_i + 1)`. -/
def cost : Word → ℕ
  | [] => 0
  | w :: ws => w + 1 + cost ws

@[simp] theorem cost_nil : cost [] = 0 := rfl
@[simp] theorem cost_cons (w : ℕ) (ws : Word) : cost (w :: ws) = w + 1 + cost ws := rfl

@[simp] theorem cost_append (U V : Word) : cost (U ++ V) = cost U + cost V := by
  induction U with
  | nil => simp
  | cons u us ih => simp [ih]; omega

@[simp] theorem cost_replicate_zero (z : ℕ) : cost (List.replicate z 0) = z := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, ih]; omega

theorem length_le_cost (W : Word) : W.length ≤ cost W := by
  induction W with
  | nil => simp
  | cons w ws ih => simp; omega

/-- Smoothness from a previous digit `p`: every digit is at most one more than its predecessor. -/
def SmoothFrom : ℕ → Word → Prop
  | _, [] => True
  | p, w :: ws => w ≤ p + 1 ∧ SmoothFrom w ws

/-- Smooth words (implicit initial digit `0`). -/
def Smooth (W : Word) : Prop := SmoothFrom 0 W

/-! ### Clipped prefixes of streams -/

/-- `clip f i r`: the digits `f i, f (i+1), …` taken while the remaining budget allows; when the next digit
does not fit, the remaining budget `r' ≥ 1` is spent on one clipped digit `r' - 1`. The cost is exactly `r`. -/
def clip (f : ℕ → ℕ) (i : ℕ) : ℕ → Word
  | 0 => []
  | r + 1 => if f i ≤ r then f i :: clip f (i + 1) (r - f i) else [r]
termination_by r => r
decreasing_by omega

theorem clip_zero (f : ℕ → ℕ) (i : ℕ) : clip f i 0 = [] := by
  rw [clip]

theorem clip_succ (f : ℕ → ℕ) (i r : ℕ) :
    clip f i (r + 1) = if f i ≤ r then f i :: clip f (i + 1) (r - f i) else [r] := by
  rw [clip]

theorem cost_clip (f : ℕ → ℕ) : ∀ (r i : ℕ), cost (clip f i r) = r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i
    cases r with
    | zero => simp [clip_zero]
    | succ r =>
      rw [clip_succ]
      split_ifs with h
      · simp only [cost_cons]
        rw [ih (r - f i) (by omega)]
        omega
      · simp

theorem clip_ne_nil (f : ℕ → ℕ) (i r : ℕ) (hr : 0 < r) : clip f i r ≠ [] := by
  intro h
  have := cost_clip f r i
  rw [h] at this
  simp at this
  omega

/-- The periodic stream `B^∞` (for `B ≠ []`). -/
def cyc (B : Word) (i : ℕ) : ℕ := B.getD (i % B.length) 0

/-! ### The process -/

/-- Decomposition of a reversed word `0^z ++ c :: U'` (`c > 0`) into `(z, c, U')`; `(z, 0, [])` for `0^z`. -/
def decompRev : List ℕ → ℕ × ℕ × List ℕ
  | [] => (0, 0, [])
  | 0 :: l => ((decompRev l).1 + 1, (decompRev l).2)
  | (c + 1) :: l => (0, c + 1, l)

/-- The block `B`: the part of `U ++ [c-1]` after the last digit of `U` below `c`. -/
def blockB (U : Word) (c : ℕ) : Word :=
  (U.reverse.takeWhile (fun x => decide (c ≤ x))).reverse ++ [c - 1]

/-- The positive cut `U c 0^z ↦ U (c-1) clip(B^∞, z+2)`. -/
def cutCore (U : Word) (c z : ℕ) : Word :=
  U ++ [c - 1] ++ clip (cyc (blockB U c)) 0 (z + 2)

/-- The staircase of cost `r`: the clipped prefix of `1, 2, 3, …`. -/
def stair (r : ℕ) : Word := clip (fun i => i + 1) 0 r

/-- Words all of whose digits are `0`. -/
def allZero (W : Word) : Bool := W.all (fun w => decide (w = 0))

/-- **One step of the Stair26 word process.** -/
def nextW (W : Word) : Word :=
  if allZero W then stair (W.length + 2)
  else cutCore (decompRev W.reverse).2.2.reverse (decompRev W.reverse).2.1 (decompRev W.reverse).1

/-! ### Basic facts -/

theorem decompRev_spec : ∀ l : List ℕ, (∀ x ∈ l, x = 0) ∨
    (0 < (decompRev l).2.1 ∧
      l = List.replicate (decompRev l).1 0 ++ (decompRev l).2.1 :: (decompRev l).2.2)
  | [] => .inl (by simp)
  | 0 :: l => by
      rcases decompRev_spec l with h | ⟨hc, hl⟩
      · exact .inl (by simpa using h)
      · refine .inr ⟨by simpa [decompRev] using hc, ?_⟩
        simp only [decompRev, List.replicate_succ, List.cons_append]
        exact congrArg _ hl
  | (c + 1) :: l => .inr ⟨by simp [decompRev], by simp [decompRev]⟩

theorem allZero_iff (W : Word) : allZero W = true ↔ ∀ x ∈ W, x = 0 := by
  simp [allZero]

/-- A word with a positive digit decomposes as `U ++ [c] ++ 0^z` with `c > 0`. -/
theorem decomp_of_not_allZero {W : Word} (h : allZero W = false) :
    0 < (decompRev W.reverse).2.1 ∧
      W = (decompRev W.reverse).2.2.reverse ++ [(decompRev W.reverse).2.1] ++
        List.replicate (decompRev W.reverse).1 0 := by
  rcases decompRev_spec W.reverse with h' | ⟨hc, hl⟩
  · exfalso
    have : allZero W = true := (allZero_iff W).2 (fun x hx => h' x (List.mem_reverse.2 hx))
    rw [this] at h; cases h
  · refine ⟨hc, ?_⟩
    generalize decompRev W.reverse = D at hl ⊢
    have := congrArg List.reverse hl
    rw [List.reverse_reverse] at this
    rw [this]
    simp

theorem cost_cutCore (U : Word) (c z : ℕ) (hc : 0 < c) :
    cost (cutCore U c z) = cost (U ++ [c] ++ List.replicate z 0) + 1 := by
  simp only [cutCore, cost_append, cost_cons, cost_nil, cost_clip, cost_replicate_zero]
  omega

theorem cost_stair (r : ℕ) : cost (stair r) = r := cost_clip _ r 0

theorem cost_allZero {W : Word} (h : allZero W = true) : cost W = W.length := by
  induction W with
  | nil => rfl
  | cons w ws ih =>
    simp only [allZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [cost_cons, List.length_cons, h.1]
    rw [ih h.2]
    omega

/-- The process raises the cost by `1` at a positive cut and by `2` at a restart. -/
theorem cost_nextW (W : Word) :
    cost (nextW W) = cost W + (if allZero W then 2 else 1) := by
  unfold nextW
  split_ifs with h
  · rw [cost_stair, cost_allZero h]
  · have h' : allZero W = false := by simpa using h
    obtain ⟨hc, hW⟩ := decomp_of_not_allZero h'
    rw [cost_cutCore _ _ _ hc, ← hW]

end PAIndepStair
