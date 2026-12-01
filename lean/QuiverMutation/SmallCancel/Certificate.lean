import QuiverMutation.SmallCancel.Window

/-!
# Explicit window certificates (SC-M1)

`docs/small-cancellation/BLUEPRINT-SC.md`, §4. Words found by the greedy search of
`docs/small-cancellation/window_experiment.py` (seeds 1, 2; the shorter certificates recorded in the journal):

* **Collatz** (`W = 6`: `a, b, t, s, c, x`): `hCollatz`, words of length `n = 66`, windows of length `L = 10`
  (`6 · 11 = 66 < 67`); **`collatz_C6`**;
* **KLR** (`W = 4`: three generators and `x`): `hKLR`, `n = 54`, `L = 8` (`6 · 9 = 54 < 55`); **`klr_C6`**.

Both hold for *arbitrary* `K` and `g : Fin W → K` (Lemma W needs nothing about the `g k`). The window lists are
checked pair by pair (`winList2`, `C6_of_windows2`) by `decide +kernel` on a self-delimiting base-5 encoding
(`encW_injective`). The words are reduced
(`hCollatz_reduced`, `hKLR_reduced`) and of even length, so they lie in the free subgroup `⟨t₁t₀, t₂t₀⟩`.
-/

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

theorem hCollatz_length : ∀ k, (hCollatz k).length = 66 := by decide +kernel

theorem hCollatz_reduced : ∀ k, (hCollatz k).IsChain (· ≠ ·) := by decide +kernel

set_option maxHeartbeats 0 in
theorem hCollatz_windows : ∀ k₁ k₂ : Fin 6, k₁ ≤ k₂ → (winList2 hCollatz 66 10 k₁ k₂).Nodup := by
  intro k₁ k₂ hk
  fin_cases k₁ <;> fin_cases k₂ <;>
    first | exact absurd hk (by decide) | exact nodup_of_encW (by decide +kernel)

/-- **C′(1/6) for the Collatz identifying relators** `h_g · g⁻¹`, for any `K` and any `g`. -/
theorem collatz_C6 {K : Type} [Group K] (g : Fin 6 → K) :
    C6 (symmClosure (List.ofFn fun k => relW (hCollatz k) (g k))) :=
  C6_of_windows2 hCollatz g hCollatz_length hCollatz_windows (by norm_num)

/-! ### KLR: four words of length 54 -/

/-- The KLR `h`-words (three generators and `x`). -/
def hKLR : Fin 4 → List (Fin 3) := ![
  [1, 0, 2, 1, 2, 0, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2,
    1, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 2, 0, 2, 0, 1, 2, 1],
  [1, 0, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1, 2, 0, 1, 0, 1, 0, 2, 0, 1, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 0,
    1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 2, 0, 2, 1, 0],
  [0, 1, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 2, 1, 0, 2, 1, 2, 1, 0, 1, 2, 0,
    1, 2, 0, 2, 1, 2, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 0, 2],
  [0, 2, 0, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2, 1, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1,
    0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2]]

theorem hKLR_length : ∀ k, (hKLR k).length = 54 := by decide +kernel

theorem hKLR_reduced : ∀ k, (hKLR k).IsChain (· ≠ ·) := by decide +kernel

set_option maxHeartbeats 0 in
theorem hKLR_windows : ∀ k₁ k₂ : Fin 4, k₁ ≤ k₂ → (winList2 hKLR 54 8 k₁ k₂).Nodup := by
  intro k₁ k₂ hk
  fin_cases k₁ <;> fin_cases k₂ <;>
    first | exact absurd hk (by decide) | exact nodup_of_encW (by decide +kernel)

/-- **C′(1/6) for the KLR identifying relators**, for any `K` and any `g`. -/
theorem klr_C6 {K : Type} [Group K] (g : Fin 4 → K) :
    C6 (symmClosure (List.ofFn fun k => relW (hKLR k) (g k))) :=
  C6_of_windows2 hKLR g hKLR_length hKLR_windows (by norm_num)

end SmallCancel
