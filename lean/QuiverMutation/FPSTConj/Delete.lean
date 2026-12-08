import QuiverMutation.FPSTConj.Words

/-!
# Deleting an isolated letter

A letter whose level differs by at least `2` from the levels of all other letters takes part in no face and no
edge; deleting it relabels the quiver (`qequiv_delete`).
-/

namespace QuiverMutation.FPSTConj

/-- Position in the original word of position `x` of the word with position `q` deleted. -/
def dsk (q x : ℕ) : ℕ := if x < q then x else x + 1

/-- Inverse of `dsk q` (on positions `≠ q`). -/
def und (q y : ℕ) : ℕ := if y < q then y else y - 1

lemma dsk_lt_iff (q x y : ℕ) : dsk q x < dsk q y ↔ x < y := by unfold dsk; split_ifs <;> omega
lemma dsk_ne (q x : ℕ) : dsk q x ≠ q := by unfold dsk; split_ifs <;> omega
lemma dsk_und {q y : ℕ} (h : y ≠ q) : dsk q (und q y) = y := by unfold dsk und; split_ifs <;> omega
lemma und_dsk (q x : ℕ) : und q (dsk q x) = x := by unfold dsk und; split_ifs <;> omega

section del

variable {w : ℕ → Ltr} {q : ℕ}
  (hiso : ∀ x, x ≠ q → (w x).lvl + 2 ≤ (w q).lvl ∨ (w q).lvl + 2 ≤ (w x).lvl)
include hiso

lemma ne_q_of_lvl {x y : ℕ} (hy : y ≠ q) (hl : (w x).lvl = (w y).lvl) : x ≠ q := by
  rintro rfl; have := hiso y hy; omega

theorem hasPrev_del (e : ℕ) : HasPrev (wev (w ∘ dsk q)) e ↔ HasPrev (wev w) (dsk q e) := by
  constructor
  · rintro ⟨r, hr, hl⟩
    exact ⟨dsk q r, (dsk_lt_iff q r e).2 hr, hl⟩
  · rintro ⟨r, hr, hl⟩
    have hrq : r ≠ q := ne_q_of_lvl hiso (dsk_ne q e) hl
    refine ⟨und q r, ?_, ?_⟩
    · rw [← dsk_lt_iff q, dsk_und hrq]; exact hr
    · show (w (dsk q (und q r))).lvl = (w (dsk q e)).lvl
      rw [dsk_und hrq]; exact hl

theorem prv_del {e : ℕ} (he : HasPrev (wev w) (dsk q e)) :
    prv (wev (w ∘ dsk q)) e = und q (prv (wev w) (dsk q e)) := by
  have h1 := prv_lt he
  have h2 := prv_lvl he
  have hpq : prv (wev w) (dsk q e) ≠ q := ne_q_of_lvl hiso (dsk_ne q e) h2
  apply prv_eq_of
  · rw [← dsk_lt_iff q, dsk_und hpq]; exact h1
  · show (w (dsk q (und q _))).lvl = (w (dsk q e)).lvl
    rw [dsk_und hpq]; exact h2
  · intro r hr1 hr2 hl
    change (w (dsk q r)).lvl = (w (dsk q e)).lvl at hl
    rw [← dsk_lt_iff q, dsk_und hpq] at hr1
    exact prv_max hr1 ((dsk_lt_iff q r e).2 hr2) hl

theorem fq_del {e f : ℕ} (he : HasPrev (wev w) (dsk q e)) (hf : HasPrev (wev w) (dsk q f)) :
    fq (w ∘ dsk q) e f = fq w (dsk q e) (dsk q f) := by
  rw [fq_eq_fqLoc, fq_eq_fqLoc, prv_del hiso he, prv_del hiso hf]
  have hpe : prv (wev w) (dsk q e) ≠ q := ne_q_of_lvl hiso (dsk_ne q e) (prv_lvl he)
  have hpf : prv (wev w) (dsk q f) ≠ q := ne_q_of_lvl hiso (dsk_ne q f) (prv_lvl hf)
  simp only [Function.comp, dsk_und hpe, dsk_und hpf]
  generalize ha : prv (wev w) (dsk q e) = a at *
  generalize hb : prv (wev w) (dsk q f) = b at *
  obtain ⟨a', rfl⟩ : ∃ a', a = dsk q a' := ⟨und q a, (dsk_und hpe).symm⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = dsk q b' := ⟨und q b, (dsk_und hpf).symm⟩
  simp only [und_dsk]
  exact fqLoc_congr (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _)
    (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _)
    (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _)

end del

/-- **Deleting an isolated letter** from a word is a relabelling of the fence quiver. -/
theorem qequiv_delete (u v : List Ltr) (d : Ltr)
    (hiso : ∀ x, x ≠ u.length → (toW (u ++ [d] ++ v) x).lvl + 2 ≤ d.lvl ∨ d.lvl + 2 ≤ (toW (u ++ [d] ++ v) x).lvl) :
    QEquiv (FQ (u ++ [d] ++ v)) (FQ (u ++ v)) := by
  have hd : toW (u ++ [d] ++ v) u.length = d := by
    simp [toW, List.getD_eq_getElem?_getD, List.append_assoc]
  have hiso' : ∀ x, x ≠ u.length → (toW (u ++ [d] ++ v) x).lvl + 2 ≤ (toW (u ++ [d] ++ v) u.length).lvl ∨
      (toW (u ++ [d] ++ v) u.length).lvl + 2 ≤ (toW (u ++ [d] ++ v) x).lvl := by rw [hd]; exact hiso
  have hw : toW (u ++ v) = toW (u ++ [d] ++ v) ∘ dsk u.length := by
    funext x
    simp only [toW, Function.comp, dsk, List.getD_eq_getElem?_getD]
    split_ifs with h
    · rw [List.getElem?_append_left h, List.append_assoc, List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega), List.append_assoc, List.getElem?_append_right (by omega)]
      rw [show x + 1 - u.length = (x - u.length) + 1 by omega]; simp
  unfold FQ
  rw [hw]
  have hlen : (u ++ [d] ++ v).length = (u ++ v).length + 1 := by simp; omega
  refine QEquiv.symm (QEquiv.of_eq_submatrix
    (⟨fun e => ⟨⟨dsk u.length e.1, by have := e.1.2; have := hlen; unfold dsk; split_ifs <;> omega⟩,
        (hasPrev_del hiso' e.1).1 e.2⟩,
      fun e => ⟨⟨und u.length e.1, by
          have h1 := e.1.2
          have := hlen
          have : u.length ≤ (u ++ v).length := by simp
          have hne : (e.1 : ℕ) ≠ u.length := fun h => by
            obtain ⟨r, hr, hl⟩ := e.2
            have := hiso' r (by omega); change (toW _ r).lvl = (toW _ (e.1 : ℕ)).lvl at hl; rw [h] at hl; omega
          unfold und; split_ifs <;> omega⟩, by
          have hne : (e.1 : ℕ) ≠ u.length := fun h => by
            obtain ⟨r, hr, hl⟩ := e.2
            have := hiso' r (by omega); change (toW _ r).lvl = (toW _ (e.1 : ℕ)).lvl at hl; rw [h] at hl; omega
          rw [hasPrev_del hiso', dsk_und hne]; exact e.2⟩,
      fun e => by apply Subtype.ext; apply Fin.ext; simp [und_dsk],
      fun e => by
        apply Subtype.ext; apply Fin.ext
        have hne : (e.1 : ℕ) ≠ u.length := fun h => by
          obtain ⟨r, hr, hl⟩ := e.2
          have := hiso' r (by omega); change (toW _ r).lvl = (toW _ (e.1 : ℕ)).lvl at hl; rw [h] at hl; omega
        simp [dsk_und hne]⟩ : Face (toW (u ++ [d] ++ v) ∘ dsk u.length) (u ++ v).length ≃
          Face (toW (u ++ [d] ++ v)) (u ++ [d] ++ v).length) ?_)
  ext e f
  simp only [Matrix.submatrix_apply, fenceQuiver, Equiv.coe_fn_mk]
  exact fq_del hiso' ((hasPrev_del hiso' e.1).1 e.2) ((hasPrev_del hiso' f.1).1 f.2)

end QuiverMutation.FPSTConj
