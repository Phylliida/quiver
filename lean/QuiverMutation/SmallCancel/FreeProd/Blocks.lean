import QuiverMutation.SmallCancel.FreeProd.Labels

/-!
# Blocks of a subdivided relator (free products, part 2)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §8. The letters of `word hw ε κ` fall into `n + 1` blocks (`n` letters
`t`, one `K`-run); `bp` is the block position of a letter, matching the symbol string `strW hw ε` of `Window.lean`.

* `sym_word`, `bp_step`: symbols and positions; positions advance by one except inside the `K`-run;
* **`sym_window`**: along a stretch of a rotated word with no two consecutive `K`-letters, the symbols are a
  window of `strW`;
* `strW_not`: `strW hw (!ε)` is the reverse of `strW hw ε`;
* **`val_rotate_block`**: the value of a rotation starting at a block boundary does not see the subdivision;
* `rinv_rotate`.
-/

namespace SmallCancel.FP

open SmallCancel SmallCancel.Diagram Monoid

set_option linter.unusedSectionVars false

variable {K : Type} [Group K]

/-- The block position of the letter with index `i`. -/
def bp (n k : ℕ) (ε : Bool) (i : ℕ) : ℕ :=
  if ε then (if i < n then i else n) else (if i < k then 0 else i - k + 1)

theorem length_word (hw : List (Fin 3)) (ε : Bool) (κ : List K) :
    (word hw ε κ).length = hw.length + κ.length := by
  cases ε <;> simp [word]; omega

theorem length_strW (hw : List (Fin 3)) (ε : Bool) : (strW hw ε).length = hw.length + 1 := by
  cases ε <;> simp [strW]

theorem bp_lt {n k : ℕ} {ε : Bool} {i : ℕ} (hi : i < n + k) : bp n k ε i < n + 1 := by
  unfold bp; split_ifs <;> omega

theorem sym_word (hw : List (Fin 3)) (ε : Bool) (κ : List K) {i : ℕ} (hi : i < hw.length + κ.length) :
    (word hw ε κ)[i]?.map Lbl.sym = (strW hw ε)[bp hw.length κ.length ε i]? := by
  cases ε
  · simp only [word, Bool.false_eq_true, if_false, strW, bp]
    by_cases hk : i < κ.length
    · rw [List.getElem?_append_left (by simpa using hk), if_pos hk]
      simp [List.getElem?_map, hk]
    · rw [List.getElem?_append_right (by simp; omega), if_neg hk]
      simp only [List.length_map, List.getElem?_map, Option.map_map]
      rw [show i - κ.length + 1 = (i - κ.length) + 1 from rfl, List.getElem?_cons_succ,
        List.getElem?_map]
      rfl
  · simp only [word, if_true, strW, bp]
    by_cases hn : i < hw.length
    · rw [List.getElem?_append_left (by simpa using hn), if_pos hn,
        List.getElem?_append_left (by simpa using hn)]
      simp [List.getElem?_map, Option.map_map]; rfl
    · rw [List.getElem?_append_right (by simp; omega), if_neg hn,
        List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.getElem?_map, Nat.sub_self]
      rw [List.getElem?_eq_getElem (by omega)]
      simp

theorem sym_strW_lt (hw : List (Fin 3)) (ε : Bool) {p : ℕ} (hp : p < hw.length + 1) :
    ∃ x, (strW hw ε)[p]? = some x := by
  rw [List.getElem?_eq_getElem (by rw [length_strW]; exact hp)]; exact ⟨_, rfl⟩

/-- Positions advance by one from a letter to the next, except between two `K`-letters. -/
theorem bp_step (hw : List (Fin 3)) (hn : 0 < hw.length) (ε : Bool) (κ : List K) (hk : 0 < κ.length)
    {i : ℕ} (hi : i < hw.length + κ.length)
    (hK : ¬ (word hw ε κ)[i]?.map Lbl.sym = some none ∨
      ¬ (word hw ε κ)[(i + 1) % (hw.length + κ.length)]?.map Lbl.sym = some none) :
    bp hw.length κ.length ε ((i + 1) % (hw.length + κ.length)) =
      (bp hw.length κ.length ε i + 1) % (hw.length + 1) := by
  set n := hw.length with hn'
  set k := κ.length with hk'
  by_cases hlast : i + 1 = n + k
  · rw [hlast, Nat.mod_self]
    have hik : ¬ i < k := by omega
    have hin : ¬ i < n := by omega
    cases ε
    · unfold bp
      simp only [Bool.false_eq_true, if_false, if_pos hk, if_neg hik]
      rw [show i - k + 1 + 1 = n + 1 by omega, Nat.mod_self]
    · unfold bp
      simp only [if_true, if_pos hn, if_neg hin, Nat.mod_self]
  · have hi1 : (i + 1) % (n + k) = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hi1] at hK ⊢
    rw [sym_word hw ε κ hi, sym_word hw ε κ (by omega)] at hK
    cases ε
    · simp only [bp, Bool.false_eq_true, if_false] at hK ⊢
      by_cases h1 : i + 1 < k
      · exfalso
        rw [if_pos (by omega), if_pos h1] at hK
        simp [strW] at hK
      · rw [if_neg h1]
        by_cases h2 : i < k
        · rw [if_pos h2, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [if_neg h2, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [bp, if_true] at hK ⊢
      by_cases h1 : i + 1 < n
      · rw [if_pos h1, if_pos (by omega), Nat.mod_eq_of_lt (by omega)]
      · by_cases h2 : i < n
        · rw [if_neg h1, if_pos h2, Nat.mod_eq_of_lt (by omega)]; omega
        · exfalso
          rw [if_neg h1, if_neg h2] at hK
          simp [strW, List.getElem?_append_right] at hK

/-- **Symbols along a stretch without two consecutive `K`-letters form a window of `strW`.** -/
theorem sym_window (hw : List (Fin 3)) (hn : 0 < hw.length) (ε : Bool) (κ : List K) (hk : 0 < κ.length)
    {r : ℕ} (hr : r < hw.length + κ.length) {m : ℕ}
    (hK : ∀ u, u + 1 < m → ¬ ((word hw ε κ).rotate r)[u]?.map Lbl.sym = some none ∨
      ¬ ((word hw ε κ).rotate r)[u + 1]?.map Lbl.sym = some none)
    (hm : m ≤ hw.length + κ.length) :
    ∀ u, u < m → ((word hw ε κ).rotate r)[u]?.map Lbl.sym =
      (strW hw ε)[(bp hw.length κ.length ε r + u) % (hw.length + 1)]? := by
  set ℓ := hw.length + κ.length with hℓ'
  have hℓ : (word hw ε κ).length = ℓ := length_word hw ε κ
  have hrot : ∀ v, v < ℓ → ((word hw ε κ).rotate r)[v]? = (word hw ε κ)[(r + v) % ℓ]? := by
    intro v hv
    rw [List.getElem?_rotate (by rw [hℓ]; exact hv), hℓ, add_comm v r]
  have key : ∀ u, u < m → bp hw.length κ.length ε ((r + u) % ℓ) =
      (bp hw.length κ.length ε r + u) % (hw.length + 1) := by
    intro u
    induction u with
    | zero =>
      intro _
      rw [Nat.add_zero, Nat.mod_eq_of_lt hr, Nat.add_zero, Nat.mod_eq_of_lt (bp_lt hr)]
    | succ u ih =>
      intro hu
      have hmod : ((r + u) % ℓ + 1) % ℓ = (r + (u + 1)) % ℓ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; rfl
      have hstep := bp_step hw hn ε κ hk (i := (r + u) % ℓ) (Nat.mod_lt _ (by omega)) (by
        have := hK u (by omega)
        rw [hrot u (by omega), hrot (u + 1) (by omega)] at this
        rw [hmod]; exact this)
      rw [hmod] at hstep
      rw [hstep, ih (by omega), Nat.mod_add_mod, add_assoc]
  intro u hu
  rw [hrot u (by omega), sym_word hw ε κ (Nat.mod_lt _ (by omega)), key u hu]

/-- Positions along a stretch without two consecutive `K`-letters. -/
theorem bp_window (hw : List (Fin 3)) (hn : 0 < hw.length) (ε : Bool) (κ : List K) (hk : 0 < κ.length)
    {r : ℕ} (hr : r < hw.length + κ.length) {m : ℕ}
    (hK : ∀ u, u + 1 < m → ¬ ((word hw ε κ).rotate r)[u]?.map Lbl.sym = some none ∨
      ¬ ((word hw ε κ).rotate r)[u + 1]?.map Lbl.sym = some none)
    (hm : m ≤ hw.length + κ.length) :
    ∀ u, u < m → bp hw.length κ.length ε ((r + u) % (hw.length + κ.length)) =
      (bp hw.length κ.length ε r + u) % (hw.length + 1) := by
  set ℓ := hw.length + κ.length with hℓ'
  have hℓ : (word hw ε κ).length = ℓ := length_word hw ε κ
  have hrot : ∀ v, v < ℓ → ((word hw ε κ).rotate r)[v]? = (word hw ε κ)[(r + v) % ℓ]? := by
    intro v hv
    rw [List.getElem?_rotate (by rw [hℓ]; exact hv), hℓ, add_comm v r]
  intro u
  induction u with
  | zero =>
    intro _
    rw [Nat.add_zero, Nat.mod_eq_of_lt hr, Nat.add_zero, Nat.mod_eq_of_lt (bp_lt hr)]
  | succ u ih =>
    intro hu
    have hmod : ((r + u) % ℓ + 1) % ℓ = (r + (u + 1)) % ℓ := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; rfl
    have hstep := bp_step hw hn ε κ hk (i := (r + u) % ℓ) (Nat.mod_lt _ (by omega)) (by
      have := hK u (by omega)
      rw [hrot u (by omega), hrot (u + 1) (by omega)] at this
      rw [hmod]; exact this)
    rw [hmod] at hstep
    rw [hstep, ih (by omega), Nat.mod_add_mod, add_assoc]

/-- The symbols of a stretch, as a list. -/
theorem sym_take (hw : List (Fin 3)) (hn : 0 < hw.length) (ε : Bool) (κ : List K) (hk : 0 < κ.length)
    {r : ℕ} (hr : r < hw.length + κ.length) {m : ℕ}
    (hK : ∀ u, u + 1 < m → ¬ ((word hw ε κ).rotate r)[u]?.map Lbl.sym = some none ∨
      ¬ ((word hw ε κ).rotate r)[u + 1]?.map Lbl.sym = some none)
    (hm : m ≤ hw.length + κ.length) (hmN : m ≤ hw.length + 1) :
    (((word hw ε κ).rotate r).take m).map Lbl.sym =
      ((strW hw ε).rotate (bp hw.length κ.length ε r)).take m := by
  have hsw := sym_window hw hn ε κ hk hr hK hm
  apply List.ext_getElem? 
  intro u
  rw [List.getElem?_map, List.getElem?_take, List.getElem?_take]
  split_ifs with hu
  · rw [hsw u hu, List.getElem?_rotate (by rw [length_strW]; omega), length_strW, add_comm u]
  · rfl

theorem strW_not (hw : List (Fin 3)) (ε : Bool) : strW hw (!ε) = (strW hw ε).reverse := by
  cases ε <;> simp [strW, List.map_reverse]

/-- The window of a rotated list, as a function. -/
theorem win_eq_of_getElem {s : List (Option (Fin 3))} {L q : ℕ} (hq : q < s.length) (hL : L ≤ s.length)
    {σ : List (Option (Fin 3))} (hσ : σ.length = L)
    (h : ∀ u (hu : u < L), σ[u]'(by omega) = s[(q + u) % s.length]'(Nat.mod_lt _ (by omega))) :
    win s L q = σ := by
  unfold win
  apply List.ext_getElem (by simp; omega)
  intro u h1 h2
  rw [List.getElem_take, List.getElem_rotate, h u (by omega), add_comm]

/-! ### Values -/

theorem val_map_k (κ : List K) : val (κ.map Lbl.k) = ofK κ.prod := by
  induction κ with
  | nil => simp
  | cons y κ ih => rw [List.map_cons, val_cons, ih, List.prod_cons, map_mul]; rfl

theorem rot_app_left {α : Type*} (H A : List α) {i : ℕ} (hi : i ≤ H.length) :
    (H ++ A).rotate i = H.drop i ++ A ++ H.take i := by
  rw [List.rotate_eq_drop_append_take (by simp; omega), List.drop_append_of_le_length hi,
    List.take_append_of_le_length hi, List.append_assoc]

theorem rot_app_right {α : Type*} (A B : List α) {i : ℕ} (h1 : A.length ≤ i)
    (h2 : i ≤ A.length + B.length) :
    (A ++ B).rotate i = B.drop (i - A.length) ++ A ++ B.take (i - A.length) := by
  rw [List.rotate_eq_drop_append_take (by simp; omega), List.drop_append, List.take_append,
    List.drop_eq_nil_of_le h1, List.take_of_length_le h1, List.nil_append, List.append_assoc]

/-- The value of a rotation starting at a block boundary does not see the subdivision of `κ`. -/
theorem val_rotate_block (hw : List (Fin 3)) (ε : Bool) (κ : List K) (y : K) (hy : κ.prod = y)
    (hk : 0 < κ.length) {i : ℕ} (hi : i < hw.length + κ.length)
    (hb : (ε = true → i ≤ hw.length) ∧ (ε = false → i = 0 ∨ κ.length ≤ i)) :
    val ((word hw ε κ).rotate i) = val ((word hw ε [y]).rotate (bp hw.length κ.length ε i)) := by
  have hA : val (κ.map Lbl.k) = val [Lbl.k y] := by
    rw [val_map_k, hy]; simp [val, evW, lev]
  cases ε
  · rcases hb.2 rfl with h0 | hki
    · subst h0
      simp only [bp, Bool.false_eq_true, if_false, if_pos hk, List.rotate_zero, word]
      rw [val_append, val_append, hA]; rfl
    · simp only [word, Bool.false_eq_true, if_false, bp, if_neg (show ¬ i < κ.length by omega)]
      rw [rot_app_right _ _ (by simp; omega) (by simp; omega),
        rot_app_right _ _ (by simp) (by simp; omega)]
      simp only [List.length_map, List.length_singleton, show i - κ.length + 1 - 1 = i - κ.length by omega]
      rw [val_append, val_append, val_append, val_append, hA]; rfl
  · have hi' := hb.1 rfl
    have hbp : bp hw.length κ.length true i = i := by
      unfold bp; simp only [if_true]; split_ifs <;> omega
    simp only [word, if_true, hbp]
    rw [rot_app_left _ _ (by simp; omega), rot_app_left _ _ (by simp; omega)]
    rw [val_append, val_append, val_append, val_append, hA]; rfl

theorem rinv_rotate {α : Type*} (f : α → α) (l : List α) {a : ℕ} (ha : a ≤ l.length) :
    rinv f (l.rotate a) = (rinv f l).rotate (l.length - a) := by
  rw [List.rotate_eq_drop_append_take ha, rinv_append]
  conv_rhs => rw [← List.take_append_drop a l, rinv_append]
  have : (List.take a l ++ List.drop a l).length - a = (rinv f (List.drop a l)).length := by
    simp [rinv]
  rw [this, List.rotate_append_length_eq]

end SmallCancel.FP
