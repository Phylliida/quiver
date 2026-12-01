import QuiverMutation.SmallCancel.Window
namespace SmallCancel
/-- Digits `1 … 4` for the symbols (`none` is the `K`-syllable). -/
def encSym : Option (Fin 3) → ℕ
  | none => 1
  | some i => i.val + 2

/-- Self-delimiting base-5 encoding of a window. -/
def encW : List (Option (Fin 3)) → ℕ
  | [] => 0
  | a :: l => encSym a + 5 * encW l

theorem encSym_bounds (a : Option (Fin 3)) : 1 ≤ encSym a ∧ encSym a ≤ 4 := by
  rcases a with _ | ⟨i, hi⟩
  · simp [encSym]
  · simp only [encSym]; omega

theorem encSym_injective : Function.Injective encSym := by
  intro a b h
  rcases a with _ | ⟨i, hi⟩ <;> rcases b with _ | ⟨j, hj⟩
  · rfl
  · simp only [encSym] at h; omega
  · simp only [encSym] at h; omega
  · simp only [encSym] at h
    have : i = j := by omega
    subst this
    rfl

theorem encW_injective : Function.Injective encW := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b l' => have := encSym_bounds b; simp only [encW] at h; omega
  | cons a l ih =>
    intro l' h
    cases l' with
    | nil => have := encSym_bounds a; simp only [encW] at h; omega
    | cons b l' =>
      simp only [encW] at h
      have ha := encSym_bounds a
      have hb := encSym_bounds b
      rw [encSym_injective (by omega : encSym a = encSym b), ih (by omega : encW l = encW l')]

theorem nodup_of_encW {l : List (List (Option (Fin 3)))} (h : (l.map encW).Nodup) : l.Nodup :=
  List.Nodup.of_map _ h

/-! ### Collatz: six words of length 66 -/

/-- The Collatz `h`-words (for `a, b, t, s, c, x`). -/
def hCollatz : Fin 6 → List (Fin 3) := ![
  [0, 2, 0, 2, 0, 1, 2, 0, 2, 1, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 0,
    1, 0, 1, 0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 0, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 0, 2],
  [1, 0, 1, 2, 1, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 2, 1, 0, 2, 1,
    0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 1, 2, 1, 2, 0, 1, 2, 0, 1, 0, 2, 0, 1],
  [1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 1, 0, 2, 0, 1, 0, 1,
    2, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 0, 2, 0],
  [1, 0, 1, 0, 1, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0,
    1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 1, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1],
  [1, 2, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 1, 0, 1, 0, 1, 0,
    2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 0],
  [0, 2, 0, 2, 1, 0, 2, 1, 2, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 2, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 2,
    0, 1, 2, 0, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 2, 1, 0, 1, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1]]


#eval ((winList2 hCollatz 66 10 0 1).map encW).length
example : ((winList2 hCollatz 66 10 0 1).map encW).Nodup := by decide +kernel
set_option maxRecDepth 20000 in
example : ((winList2 hCollatz 66 10 0 1).map encW).Nodup := by decide +kernel
end SmallCancel
