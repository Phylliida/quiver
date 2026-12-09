import Mathlib

/-!
# Odd–even transposition sort on a chain: the element at a position

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §E'; astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §3, "bubble-sort" argument).

Positions `1, …, a`; in round `m` the adjacent pairs `(r, r+1)` with `r ≡ par0 + m (mod 2)` are swapped
(unconditionally). Starting from the identity, the element at position `r` after `m ≤ a` rounds is

  `chainE a par0 r m = if r ≡ par0 + m then (if m < r then r - m else m + 1 - r)
                       else (if r + m ≤ a then r + m else 2a + 1 - r - m)`.

* `chainE_zero`: `E(r, 0) = r`; `chainE_a`: `E(r, a) = a + 1 - r` (reversal);
* `chainE_swap_left/right/stay`: the swap rule from round `m` to `m + 1`;
* **`chainE_lt`**: every swapped pair is increasing (`E(r, m) < E(r+1, m)` for `r ≡ par0 + m`, `m < a`), so every
  swap increases the number of inversions.
-/

namespace QuiverMutation.FPSTDec

/-- The element at position `r` after `m` rounds. -/
def chainE (a par0 r m : ℕ) : ℕ :=
  if r % 2 = (par0 + m) % 2 then (if m < r then r - m else m + 1 - r)
  else (if r + m ≤ a then r + m else 2 * a + 1 - r - m)

lemma chainE_zero (a par0 r : ℕ) (hr : 1 ≤ r) (hra : r ≤ a) : chainE a par0 r 0 = r := by
  unfold chainE; split_ifs <;> omega

lemma chainE_a (a par0 r : ℕ) (hr : 1 ≤ r) (hra : r ≤ a) : chainE a par0 r a = a + 1 - r := by
  unfold chainE; split_ifs <;> omega

lemma chainE_bounds (a par0 r m : ℕ) (hr : 1 ≤ r) (hra : r ≤ a) (hm : m ≤ a) :
    1 ≤ chainE a par0 r m ∧ chainE a par0 r m ≤ a := by
  unfold chainE; split_ifs <;> omega

/-- Left end of a swapped pair moves to the right end's element. -/
lemma chainE_swap_left (a par0 r m : ℕ) (hr : 1 ≤ r) (hra : r < a) (hm : m < a)
    (hp : r % 2 = (par0 + m) % 2) : chainE a par0 r (m + 1) = chainE a par0 (r + 1) m := by
  unfold chainE; split_ifs <;> omega

/-- Right end of a swapped pair. -/
lemma chainE_swap_right (a par0 r m : ℕ) (hr : 1 < r) (hra : r ≤ a) (hm : m < a)
    (hp : r % 2 ≠ (par0 + m) % 2) : chainE a par0 r (m + 1) = chainE a par0 (r - 1) m := by
  unfold chainE; split_ifs <;> omega

/-- Unpaired positions (at the ends) keep their element. -/
lemma chainE_stay_left (a par0 m : ℕ) (hm : m < a) (ha : 1 ≤ a) (hp : 1 % 2 ≠ (par0 + m) % 2) :
    chainE a par0 1 (m + 1) = chainE a par0 1 m := by
  unfold chainE; split_ifs <;> omega

lemma chainE_stay_right (a par0 m : ℕ) (hm : m < a) (ha : 1 ≤ a) (hp : a % 2 = (par0 + m) % 2) :
    chainE a par0 a (m + 1) = chainE a par0 a m := by
  unfold chainE; split_ifs <;> omega

/-- **Every swap increases inversions**: a swapped pair is increasing. -/
lemma chainE_lt (a par0 r m : ℕ) (hr : 1 ≤ r) (hra : r < a) (hm : m < a)
    (hp : r % 2 = (par0 + m) % 2) : chainE a par0 r m < chainE a par0 (r + 1) m := by
  unfold chainE; split_ifs <;> omega

end QuiverMutation.FPSTDec
