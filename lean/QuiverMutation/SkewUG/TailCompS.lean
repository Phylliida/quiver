import QuiverMutation.SkewUG.ShearCompS

/-!
# The tail of the fast path (SKEWAFF)

Integer functionals `p, β` and `L > 0` stand for the lexicographic functional `lx L p β = p/L + ε β`.

* `playG_lx`: plays commute with `lx`;
* `lexPos_iff`: `lexPos (p j) (β j) ↔ 0 < lx L p β j`;
* **`tailT_complete`**: if `N(lx L p β)` is finite with at most `f` elements, `tailT R f p β` returns the totals of a
  sort of `lx L p β`;
* `Qfam_eq_lx`: at `t = 1/L` with `L = -ℓ`, `b = 1`, the family is `lx L P (-1)`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {m : ℕ}

/-- `p / L + ε β`. -/
def lx (L : ℚ) (p β : Fin m → ℤ) : Fin m → LQ := lexF (fun j => (p j : ℚ) / L) (fun j => (β j : ℚ))

lemma fireG_lx (N : Matrix (Fin m) (Fin m) ℤ) (L : ℚ) (p β : Fin m → ℤ) (i : Fin m) :
    fireG N (lx L p β) i = lx L (fireG N p i) (fireG N β i) := by
  funext j
  simp only [fireG, lx, lexF, LQ.mk_zsmul, LQ.mk_sub, smul_eq_mul]
  congr 1
  · push_cast; ring
  · push_cast; ring

lemma playG_lx (N : Matrix (Fin m) (Fin m) ℤ) (L : ℚ) (w : List (Fin m)) :
    ∀ p β : Fin m → ℤ, playG N (lx L p β) w = lx L (playG N p w) (playG N β w) := by
  induction w with
  | nil => intros; rfl
  | cons i w ih => intro p β; simp only [playG_cons]; rw [fireG_lx, ih]

lemma lexPos_iff {L : ℚ} (hL : 0 < L) (p β : ℤ) :
    lexPos p β = true ↔ (0 : LQ) < LQ.mk ((p : ℚ) / L) (β : ℚ) := by
  rw [lex_pos_iff]
  simp only [lexPos, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; exact div_pos (by exact_mod_cast h) hL
    · right; exact ⟨by rw [h1]; simp, by exact_mod_cast h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · left
      have : (0 : ℚ) < p := by
        have := mul_pos h hL
        rwa [div_mul_cancel₀ _ hL.ne'] at this
      exact_mod_cast this
    · right
      refine ⟨?_, by exact_mod_cast h2⟩
      have : (p : ℚ) = 0 := by
        rcases div_eq_zero_iff.1 h1 with h | h
        · exact h
        · exact absurd h hL.ne'
      exact_mod_cast this

lemma lx_apply (L : ℚ) (p β : Fin m → ℤ) (j : Fin m) : lx L p β j = LQ.mk ((p j : ℚ) / L) (β j : ℚ) := rfl

/-- **Completeness of the tail.** -/
theorem tailT_complete {R : Matrix (Fin m) (Fin m) ℤ} {e : Fin m → ℤ} (h : SGCM R e) {L : ℚ} (hL : 0 < L) :
    ∀ (f : ℕ) (p β : Fin m → ℤ), (NsetS R (lx L p β)).Finite → (NsetS R (lx L p β)).ncard ≤ f →
      ∃ w, tailT R f p β = some (regG R.transpose p w) ∧ Sorted R.transpose (lx L p β) w := by
  intro f
  induction f with
  | zero =>
    intro p β hf hn
    have he : NsetS R (lx L p β) = ∅ := (Set.ncard_eq_zero hf).1 (by omega)
    have hle := (NsetS_eq_empty_iff _).1 he
    refine ⟨[], ?_, trivial, hle⟩
    simp only [tailT]
    rw [if_pos]
    · rfl
    · intro j
      by_contra hj
      have := (lexPos_iff hL _ _).1 (by simpa using hj)
      exact absurd (hle j) (not_le.2 this)
  | succ f ih =>
    intro p β hf hn
    simp only [tailT]
    split
    · rename_i hnone
      have hle : ∀ j, lx L p β j ≤ 0 := by
        intro j
        by_contra hj; push Not at hj
        have := List.find?_eq_none.1 hnone j (List.mem_finRange j)
        exact this ((lexPos_iff hL _ _).2 hj)
      exact ⟨[], rfl, trivial, hle⟩
    · rename_i j hj
      have hj' : lexPos (p j) (β j) = true := by simpa using List.find?_some hj
      have hpos : 0 < lx L p β j := (lexPos_iff hL _ _).1 hj'
      have hf' := (NsetS_fire_finite_iff h hpos).2 hf
      have hn' := NsetS_fire_ncard h hpos hf
      rw [fireG_lx] at hf' hn'
      obtain ⟨w, hw, hs⟩ := ih _ _ hf' (by omega)
      refine ⟨j :: w, ?_, ⟨hpos, ?_⟩, ?_⟩
      · rw [hw]; rfl
      · rw [fireG_lx]; exact hs.1
      · simp only [playG_cons]; rw [fireG_lx]; exact hs.2

/-- At `t = 1/L` (`L = -ℓ > 0`, `b = 1`), the family is `lx L P (-1)`. -/
lemma Qfam_eq_lx {P δ : Fin m → ℤ} (hbd : 0 < ∑ j, δ j) {L : ℚ} (hL : L = -((∑ j, δ j * P j : ℤ) : ℚ))
    (hL0 : 0 < L) :
    Qfam P (fun _ => 1) δ (1 / L) = lx L P (fun _ => -1) := by
  funext j
  simp only [Qfam, lexF, lx, qfam, vvec, bdel, lev, one_mul]
  congr 1
  · have hb : ((∑ j, δ j : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hbd.ne'
    push_cast at hb ⊢
    rw [hL] at hL0 ⊢
    push_cast at hL0 ⊢
    have hS : (∑ x, (δ x : ℚ) * (P x : ℚ)) ≠ 0 := by
      intro h0; rw [h0] at hL0; simp at hL0
    field_simp
    ring
  all_goals (push_cast; ring)

end SkewUG

end QuiverMutation
