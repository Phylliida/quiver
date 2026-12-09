import QuiverMutation.NormRoute.NormDefs

/-!
# Certificate words for the eleven-generator cycle presentation

Lean checks the distinct windows in the words, their images under the swap of `s₁` and `s₂`,
and both orientations. The certificate includes one extra word for the norm construction.
-/

namespace CollatzCycle

open NormRoute SmallCancel SmallCancel.FP

def cycleWords : Fin 12 → XYWord := ![
  [2, 3, 3, 2, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 2, 3, 2, 3, 3, 0, 3, 0, 3, 3, 3, 0, 3, 2, 1, 1, 2, 3, 2, 2, 2, 3, 3, 0, 0, 3, 0, 3, 0, 1, 2, 3, 2, 2, 1, 1, 1, 1, 1, 1],
  [0, 3, 3, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 3, 2, 1, 0, 1, 2, 2, 1, 0, 1, 1, 0, 1, 1, 0, 3, 2, 3, 3, 2, 2, 1, 1, 1, 2, 3, 3, 3, 3, 2, 1, 2, 1, 1, 1, 0, 0, 3, 0, 3, 3, 3, 3, 3, 0, 0],
  [3, 3, 3, 0, 0, 1, 2, 1, 2, 1, 2, 2, 3, 3, 2, 1, 2, 3, 0, 3, 0, 1, 0, 1, 0, 3, 2, 1, 2, 3, 2, 3, 3, 0, 0, 0, 1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 1, 1, 0, 3, 3, 2, 3, 3, 0, 0, 3, 2, 2, 3, 3, 0, 1, 0, 0, 1, 2, 3, 2, 3, 3, 3, 2, 2, 1, 0, 1, 0, 1, 2, 3, 0, 3, 0, 3, 2, 2, 1, 2, 1, 2, 2, 2, 3, 0, 0, 0, 0, 1, 2],
  [1, 0, 1, 1, 0, 0, 0, 0, 0, 3, 3, 0, 1, 1, 0, 1, 2, 2, 3, 0, 1, 2, 1, 1, 0, 1, 0, 3, 3, 2, 3, 3, 0, 3, 2, 2, 3, 3, 3, 2, 1, 1, 0, 0, 1, 1, 2, 1, 0, 3, 0, 3, 0, 1, 0, 1, 0, 1, 2, 3],
  [3, 0, 1, 0, 3, 2, 2, 1, 2, 2, 3, 2, 3, 2, 2, 2, 2, 2, 3, 2, 1, 0, 0, 0, 0, 3, 2, 2, 1, 2, 2, 3, 0, 3, 0, 0, 3, 2, 3, 3, 2, 1, 2, 2, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 3, 0, 1, 0, 3, 0],
  [3, 0, 1, 1, 0, 1, 1, 0, 3, 2, 2, 1, 0, 0, 0, 3, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 2, 3, 2, 1, 0, 0, 1, 2, 2, 2, 3, 3, 0, 1, 0, 3, 3, 0, 3, 0, 3, 2, 3, 0, 1, 1, 2, 2, 2, 1, 1, 1, 2, 3],
  [3, 0, 1, 2, 1, 0, 3, 2, 2, 1, 1, 0, 0, 1, 2, 1, 2, 3, 0, 1, 1, 0, 0, 3, 0, 3, 3, 3, 2, 1, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 0, 0, 1, 1, 1, 1, 0, 1, 2, 1, 0, 1, 2, 3, 2, 2, 3, 3, 2],
  [3, 2, 2, 3, 3, 2, 1, 1, 0, 3, 0, 0, 3, 0, 3, 3, 0, 1, 0, 1, 2, 3, 2, 2, 3, 3, 3, 3, 0, 0, 0, 1, 2, 3, 3, 0, 0, 0, 3, 2, 2, 3, 0, 0, 3, 0, 1, 2, 2, 3, 2, 2, 3, 0, 3, 2, 2, 2, 3, 0],
  [1, 1, 0, 1, 1, 0, 1, 2, 3, 2, 1, 0, 0, 0, 3, 3, 3, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 2, 3, 0, 3, 0, 1, 2, 3, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 1, 1, 0, 1, 0, 3, 2, 3, 3, 0, 3, 2, 2],
  [0, 0, 1, 2, 2, 3, 2, 3, 2, 1, 2, 2, 3, 3, 2, 2, 2, 2, 1, 2, 3, 2, 1, 2, 3, 0, 3, 0, 1, 2, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 3, 3, 3, 2, 2, 2, 2, 3, 2, 2, 1, 2, 3, 0, 3, 0, 1, 0],
  [0, 1, 1, 0, 0, 0, 3, 3, 2, 1, 0, 3, 3, 2, 2, 1, 1, 0, 3, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 3, 0, 3, 3, 0, 0, 0, 3, 2, 3, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 2, 1, 0, 1, 1, 2]]

theorem cycleWords_reduced : ∀ j, (hJn cycleWords j).IsChain (· ≠ ·) := by decide +kernel

private theorem cycleWords_length : ∀ j, (hh (hJn cycleWords) j).length = 222 := by decide +kernel

/-! ### Checking window codes by slicing a base-five integer -/

private theorem encW_append (xs ys : List (Option (Fin 3))) :
    encW (xs ++ ys) = encW xs + 5 ^ xs.length * encW ys := by
  induction xs with
  | nil => simp [encW]
  | cons a xs ih => simp only [List.cons_append, encW, List.length_cons, ih, pow_succ']; ring

private theorem encW_bound (xs : List (Option (Fin 3))) : encW xs < 5 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have hb := (encSym_bounds a).2
    simp only [encW, List.length_cons, pow_succ']
    omega

private theorem encW_take (xs : List (Option (Fin 3))) (q : ℕ) (hq : q ≤ xs.length) :
    encW (xs.take q) = encW xs % 5 ^ q := by
  conv_rhs => rw [← List.take_append_drop q xs, encW_append, List.length_take, min_eq_left hq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  simpa only [List.length_take, min_eq_left hq] using encW_bound (xs.take q)

private theorem encW_drop (xs : List (Option (Fin 3))) (q : ℕ) (hq : q ≤ xs.length) :
    encW (xs.drop q) = encW xs / 5 ^ q := by
  have hp := Nat.pow_pos (n := q) (show 0 < 5 by decide)
  have hlt : encW (xs.take q) < 5 ^ q := by
    simpa only [List.length_take, min_eq_left hq] using encW_bound (xs.take q)
  conv_rhs => rw [← List.take_append_drop q xs, encW_append, List.length_take, min_eq_left hq]
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add]

private theorem encW_win (s : List (Option (Fin 3))) {L p : ℕ} (hp : p ≤ s.length) (hL : L ≤ s.length) :
    encW (win s L p) = encW (s ++ s) / 5 ^ p % 5 ^ L := by
  have hp' : p ≤ (s ++ s).length := by simp; omega
  have hL' : L ≤ ((s ++ s).drop p).length := by simp; omega
  rw [← encW_drop _ _ hp', ← encW_take _ _ hL', win, List.rotate_eq_drop_append_take hp,
    List.drop_append_of_le_length hp, List.take_append, List.take_append, List.take_take]
  congr 3
  apply min_eq_left
  simp only [List.length_drop]
  omega

private def slices (modulus : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, z => z % modulus :: slices modulus n (z / 5)

private theorem slices_eq (modulus n z : ℕ) :
    slices modulus n z = (List.range n).map (fun p => z / 5 ^ p % modulus) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [slices, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [pow_zero, Nat.div_one, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, Nat.div_div_eq_div_mul, pow_succ']

/-- The codes of the cyclic windows, computed by slicing base-five digits. -/
def windowCodes {W : ℕ} (h : Fin W → List (Fin 3)) (n L : ℕ) : List ℕ :=
  (List.finRange W).flatMap fun j => [true, false].flatMap fun eps =>
    let s := strW (h j) eps
    slices (5 ^ L) (n + 1) (encW (s ++ s))

private theorem windowCodes_eq {W n L : ℕ} (h : Fin W → List (Fin 3))
    (hlen : ∀ j, (h j).length = n) (hL : L ≤ n + 1) :
    windowCodes h n L = (winList h n L).map encW := by
  simp only [windowCodes, winList, triples, List.map_flatMap, List.map_map, slices_eq]
  apply List.flatMap_congr
  intro j _
  apply List.flatMap_congr
  intro eps _
  apply List.map_congr_left
  intro p hp
  simp only [List.mem_range] at hp
  have hlen' : (strW (h j) eps).length = n + 1 := by rw [length_strW, hlen]
  exact (encW_win _ (by omega) (by omega)).symm

/-- A sorted list of distinct codes certifies the original windows. -/
theorem winHyp_of_windowCodes {W n L : ℕ} (h : Fin W → List (Fin 3))
    (hlen : ∀ j, (h j).length = n) (hn : 0 < n) (hL : 2 ≤ L) (hb : 6 * (L + 1) < n + 1)
    (fuel : ℕ) (hs : (msortF fuel (windowCodes h n L)).IsChain (· < ·)) : WinHyp h n L :=
  winHyp_of_sorted h hlen hn hL hb fuel (by rw [← windowCodes_eq h hlen (by omega)]; exact hs)

set_option maxHeartbeats 0 in
private theorem cycleWords_sorted :
    (msortF 20 (windowCodes (hh (hJn cycleWords)) 222 36)).IsChain (· < ·) := by
  decide +kernel

theorem cycleWords_windows : WinHyp (hh (hJn cycleWords)) 222 36 :=
  winHyp_of_windowCodes _ cycleWords_length (by decide) (by decide) (by decide) 20 cycleWords_sorted

end CollatzCycle
