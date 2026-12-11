import QuiverMutation.FeST.Three52

/-!
# Acyclic triangles in minimal non-decomposable quivers: the neighbour types (SURF5c)

For an acyclic triangle `a → b → c`, `a → c` in an MND quiver, every fibre system of a small full subquiver
containing it has the three edges in three distinct triangles ("hollow"), and every other vertex `w` is of one of
four types (`MND.acyc_types`):
`(S a w, S b w, S c w) ∈ {(0,0,0), (-1,1,0), (0,-1,1), (-1,0,1)}`.
This is a building block for the condition `LocCrit.orient` (see `surf3/THM52.md`, "HT analysis").
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- **Neighbour types of an acyclic triangle.** -/
theorem acyc_types {a b c : V} (hab : S a b = 1) (hbc : S b c = 1) (hac : S a c = 1) (w : V) (hwa : w ≠ a)
    (hwb : w ≠ b) (hwc : w ≠ c) :
    (S a w = 0 ∧ S b w = 0 ∧ S c w = 0) ∨ (S a w = -1 ∧ S b w = 1 ∧ S c w = 0) ∨
      (S a w = 0 ∧ S b w = -1 ∧ S c w = 1) ∨ (S a w = -1 ∧ S b w = 0 ∧ S c w = 1) := by
  have hab' : a ≠ b := h.ne_of_ne (by rw [hab]; norm_num)
  have hbc' : b ≠ c := h.ne_of_ne (by rw [hbc]; norm_num)
  have hac' : a ≠ c := h.ne_of_ne (by rw [hac]; norm_num)
  have c4 : ({a, b, c, w} : Finset V).card ≤ 4 := Finset.card_le_four
  have h8 := h.card8
  obtain ⟨Θ, hΘ, -, -⟩ := h.snd {a, b, c, w} (by omega)
  have ma : a ∈ ({a, b, c, w} : Finset V) := by simp
  have mb : b ∈ ({a, b, c, w} : Finset V) := by simp
  have mc : c ∈ ({a, b, c, w} : Finset V) := by simp
  have mw : w ∈ ({a, b, c, w} : Finset V) := by simp
  have Θab : Θ.mat a b = 1 := by rw [hΘ a b ma mb]; exact hab
  have Θbc : Θ.mat b c = 1 := by rw [hΘ b c mb mc]; exact hbc
  have Θac : Θ.mat a c = 1 := by rw [hΘ a c ma mc]; exact hac
  obtain ⟨tab, a1, b1⟩ := Θ.exists_at_of_ne (by rw [Θab]; norm_num : Θ.mat a b ≠ 0)
  obtain ⟨tbc, b2, c2⟩ := Θ.exists_at_of_ne (by rw [Θbc]; norm_num : Θ.mat b c ≠ 0)
  obtain ⟨tac, a3, c3⟩ := Θ.exists_at_of_ne (by rw [Θac]; norm_num : Θ.mat a c ≠ 0)
  have eab := Θ.mat_eq_contrib_of_share (Or.inl Θab) a1 b1
  have ebc := Θ.mat_eq_contrib_of_share (Or.inl Θbc) b2 c2
  have eac := Θ.mat_eq_contrib_of_share (Or.inl Θac) a3 c3
  -- a triangle containing all three would orient them cyclically
  have notall : ∀ t, Θ.At a t → Θ.At b t → Θ.At c t → False := by
    intro t ⟨i, hi⟩ hbt hct
    have e1 := Θ.mat_eq_contrib_of_share (Or.inl Θab) ⟨i, hi⟩ hbt
    have e2 := Θ.mat_eq_contrib_of_share (Or.inl Θbc) hbt hct
    have e3 := Θ.mat_eq_contrib_of_share (Or.inl Θac) ⟨i, hi⟩ hct
    have m1 := Θ.mem_of_contrib_pos hi (by rw [← e1, Θab]; norm_num)
    have m2 := Θ.mem_of_contrib_pos m1 (by rw [← e2, Θbc]; norm_num)
    have := Θ.contrib_eval hi m2
    rw [← e3, Θac] at this
    revert this; fin_cases i <;> decide
  have d1 : tab ≠ tac := fun e => notall tab a1 b1 (e ▸ c3)
  have d2 : tab ≠ tbc := fun e => notall tab a1 b1 (e ▸ c2)
  have d3 : tbc ≠ tac := fun e => notall tac a3 (e ▸ b2) c3
  have A2 := two_tris d1 a1 a3
  have B2 := two_tris d2 b1 b2
  have C2 := two_tris d3 c2 c3
  obtain ⟨ka, hka⟩ := a1; obtain ⟨kb, hkb⟩ := b2; obtain ⟨kc, hkc⟩ := a3
  have pb : b ∈ Θ.F tab (ka + 1) := Θ.mem_of_contrib_pos hka (by rw [← eab, Θab]; norm_num)
  have pc : c ∈ Θ.F tbc (kb + 1) := Θ.mem_of_contrib_pos hkb (by rw [← ebc, Θbc]; norm_num)
  have pc' : c ∈ Θ.F tac (kc + 1) := Θ.mem_of_contrib_pos hkc (by rw [← eac, Θac]; norm_num)
  -- singleton fibres
  have sa1 : Θ.F tab ka = {a} := Θ.card_one_of_two d1 hka hkc
  have sb1 : Θ.F tab (ka + 1) = {b} := Θ.card_one_of_two d2 pb hkb
  have sb2 : Θ.F tbc kb = {b} := Θ.card_one_of_two (Ne.symm d2) hkb pb
  have sc2 : Θ.F tbc (kb + 1) = {c} := Θ.card_one_of_two d3 pc pc'
  have sa3 : Θ.F tac kc = {a} := Θ.card_one_of_two (Ne.symm d1) hkc hka
  have sc3 : Θ.F tac (kc + 1) = {c} := Θ.card_one_of_two (Ne.symm d3) pc' pc
  -- the three contributions
  have nw : ∀ (x : V), w ≠ x → ind01 (w ∈ ({x} : Finset V)) = 0 := fun x hx =>
    ind01_f (by rw [Finset.mem_singleton]; exact hx)
  have f1 : ka + 1 + 1 = ka + 2 := by rw [add_assoc]; rfl
  have f2 : ka + 1 + 2 = ka := by rw [add_assoc]; exact add_eq_left.2 (by decide)
  have g1 : kb + 1 + 1 = kb + 2 := by rw [add_assoc]; rfl
  have g2 : kb + 1 + 2 = kb := by rw [add_assoc]; exact add_eq_left.2 (by decide)
  have h1 : kc + 1 + 1 = kc + 2 := by rw [add_assoc]; rfl
  have h2 : kc + 1 + 2 = kc := by rw [add_assoc]; exact add_eq_left.2 (by decide)
  have Sa : S a w = -ind01 (w ∈ Θ.F tab (ka + 2)) - ind01 (w ∈ Θ.F tac (kc + 2)) := by
    rw [← hΘ a w ma mw, Θ.mat_eq_two d1 (fun r h1 h2 l hl => by
      rcases A2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) w, Θ.contrib_row hka, Θ.contrib_row hkc, sb1, sc3,
      nw b hwb, nw c hwc]; ring
  have Sb : S b w = ind01 (w ∈ Θ.F tab (ka + 2)) - ind01 (w ∈ Θ.F tbc (kb + 2)) := by
    rw [← hΘ b w mb mw, Θ.mat_eq_two d2 (fun r h1 h2 l hl => by
      rcases B2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) w, Θ.contrib_row pb, Θ.contrib_row hkb, f1, f2,
      sa1, sc2, nw a hwa, nw c hwc]; ring
  have Sc : S c w = ind01 (w ∈ Θ.F tbc (kb + 2)) + ind01 (w ∈ Θ.F tac (kc + 2)) := by
    rw [← hΘ c w mc mw, Θ.mat_eq_two d3 (fun r h1 h2 l hl => by
      rcases C2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) w, Θ.contrib_row pc, Θ.contrib_row pc', g1, g2, h1, h2,
      sb2, sa3, nw b hwb, nw a hwa]; ring
  have b01 : ∀ (p : Prop) [Decidable p], ind01 p = 0 ∨ ind01 p = 1 := fun p _ => by
    unfold ind01; split_ifs <;> simp
  have sa := h.simple a w
  have sc := h.simple c w
  rcases b01 (w ∈ Θ.F tab (ka + 2)) with ea | ea <;> rcases b01 (w ∈ Θ.F tbc (kb + 2)) with eb | eb <;>
    rcases b01 (w ∈ Θ.F tac (kc + 2)) with ec | ec <;> simp only [ea, eb, ec] at Sa Sb Sc <;>
    first
    | (left; exact ⟨by linarith, by linarith, by linarith⟩)
    | (right; left; exact ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; left; exact ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; exact ⟨by linarith, by linarith, by linarith⟩)
    | (exfalso; omega)

end MND

end QuiverMutation.FeST
