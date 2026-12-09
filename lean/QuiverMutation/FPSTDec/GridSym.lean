import QuiverMutation.FPSTDec.GridDyn

/-!
# Symmetries of the batch maps; backward batches

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §E'.

* `bat_transpose`: transposing the grid exchanges horizontal and vertical, so `bat p q c false = τ ∘ bat q p c true ∘ τ`.
* `bwd`: the backward batches from stage `0` (classes `1, 2, 3, …`, horizontal sinks); **`bwd_end`**: after `q + 1`
  backward batches a nonnegative `G` becomes `-G ∘ R_j` on the box; `bwd_neg`: negative coordinates.
* `bat_Ri`, `bat_Rj`: the reflections `R_i (i, j) = (p+1-i, j)`, `R_j (i, j) = (i, q+1-j)` intertwine the batch of
  class `c` with the batch of class `c + p + 1`, resp. `c + q + 1`.
-/

namespace QuiverMutation.FPSTDec

open QuiverMutation

/-- Transposition of grid functions. -/
def tr (G : GV) : GV := fun v => G (v.2, v.1)

@[simp] lemma tr_tr (G : GV) : tr (tr G) = G := rfl

lemma inBox_swap {p q : ℕ} {v : ℕ × ℕ} : InBox q p (v.2, v.1) ↔ InBox p q v := by
  unfold InBox; simp; tauto

theorem bat_transpose (p q c : ℕ) (G : GV) : bat p q c false G = tr (bat q p c true (tr G)) := by
  funext v
  simp only [bat, tr, inBox_swap]
  split_ifs with h1 h2 h3 h3
  · rfl
  · omega
  · omega
  · simp only [Bool.not_false, Bool.not_true]; ring
  · rfl

/-- Backward batches from stage `0`. -/
def bwd (p q : ℕ) (G : GV) : ℕ → GV
  | 0 => G
  | s + 1 => bat p q (s + 1) false (bwd p q G s)

lemma bwd_eq (p q : ℕ) (G : GV) : ∀ s, bwd p q G s = tr (fwd q p 1 (tr G) s)
  | 0 => rfl
  | s + 1 => by
    rw [bwd, bwd_eq p q G s, bat_transpose, tr_tr, fwd, add_comm 1 s]

lemma tr_supp {p q : ℕ} {G : GV} (h : ∀ v, ¬ InBox p q v → G v = 0) : ∀ v, ¬ InBox q p v → tr G v = 0 := by
  intro v hv; exact h (v.2, v.1) (by rwa [← inBox_swap] at hv)

/-- After `q + 1` backward batches: `G ↦ -G ∘ R_j`. -/
theorem bwd_end (p q : ℕ) (G : GV) (hsupp : ∀ v, ¬ InBox p q v → G v = 0) (hnn : ∀ v, 0 ≤ G v)
    (i j : ℕ) (hb : InBox p q (i, j)) : bwd p q G (q + 1) (i, j) = -G (i, q + 1 - j) := by
  rw [bwd_eq]
  exact fwd_end q p 1 (tr G) (tr_supp hsupp) (fun v => hnn _) j i (inBox_swap.mpr hb)

theorem bwd_neg (p q : ℕ) (G : GV) (hsupp : ∀ v, ¬ InBox p q v → G v = 0) (hnn : ∀ v, 0 ≤ G v)
    (hpos : ∀ v, InBox p q v → 0 < G v) (hp : 1 ≤ p) (hq : 1 ≤ q) (h2 : 2 ≤ p * q)
    (s : ℕ) (hs0 : 0 < s) (hs : s ≤ q + 1) : ∃ v, InBox p q v ∧ bwd p q G s v < 0 := by
  obtain ⟨v, hv, hneg⟩ := fwd_neg q p 1 (tr G) (tr_supp hsupp) (fun v => hnn _)
    (fun v hv => hpos _ (inBox_swap.mp hv)) hq hp (by rwa [mul_comm]) s hs0 hs
  exact ⟨(v.2, v.1), inBox_swap.mpr (by simpa using hv), by rw [bwd_eq]; exact hneg⟩

/-! ### Reflections -/

/-- `R_i`. -/
def Ri (p : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (p + 1 - v.1, v.2)

/-- `R_j`. -/
def Rj (q : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (v.1, q + 1 - v.2)

lemma inBox_Ri {p q : ℕ} {v : ℕ × ℕ} : InBox p q (Ri p v) ↔ InBox p q v := by
  unfold InBox Ri; simp only; omega

lemma inBox_Rj {p q : ℕ} {v : ℕ × ℕ} : InBox p q (Rj q v) ↔ InBox p q v := by
  unfold InBox Rj; simp only; omega

theorem bat_Ri (p q c : ℕ) (hs : Bool) (G : GV) (hG : ∀ v, ¬ InBox p q v → G v = 0) :
    bat p q c hs (G ∘ Ri p) = bat p q (c + p + 1) hs G ∘ Ri p := by
  funext v
  simp only [bat, Function.comp_apply, inBox_Ri]
  split_ifs with h1 h2 h3 h3
  · simp [Ri]
  · exfalso; unfold Ri InBox at *; simp only at *; omega
  · exfalso; unfold Ri InBox at *; simp only at *; omega
  · obtain ⟨g1, g2, g3, g4⟩ := h1
    have e1 : Ri p (v.1 - 1, v.2) = ((Ri p v).1 + 1, (Ri p v).2) ∨ ¬ InBox p q (v.1 - 1, v.2) := by
      by_cases h : v.1 = 1
      · right; unfold InBox; omega
      · left; unfold Ri; simp only; ext <;> simp <;> omega
    have e2 : Ri p (v.1 + 1, v.2) = ((Ri p v).1 - 1, (Ri p v).2) ∨ ¬ InBox p q (v.1 + 1, v.2) := by
      by_cases h : v.1 = p
      · right; unfold InBox; omega
      · left; unfold Ri; simp only; ext <;> simp <;> omega
    have hL : G (Ri p (v.1 - 1, v.2)) = G ((Ri p v).1 + 1, (Ri p v).2) := by
      rcases e1 with e | e
      · rw [e]
      · have : v.1 = 1 := by unfold InBox at e; omega
        rw [hG _ (by rwa [inBox_Ri]), hG]; unfold InBox Ri; simp only; omega
    have hR : G (Ri p (v.1 + 1, v.2)) = G ((Ri p v).1 - 1, (Ri p v).2) := by
      rcases e2 with e | e
      · rw [e]
      · have : v.1 = p := by unfold InBox at e; omega
        rw [hG _ (by rwa [inBox_Ri]), hG]; unfold InBox Ri; simp only; omega
    simp only [Ri] at hL hR ⊢
    rw [hL, hR]; ring
  · rfl

theorem bat_Rj (p q c : ℕ) (hs : Bool) (G : GV) (hG : ∀ v, ¬ InBox p q v → G v = 0) :
    bat p q c hs (G ∘ Rj q) = bat p q (c + q + 1) hs G ∘ Rj q := by
  funext v
  simp only [bat, Function.comp_apply, inBox_Rj]
  split_ifs with h1 h2 h3 h3
  · simp [Rj]
  · exfalso; unfold Rj InBox at *; simp only at *; omega
  · exfalso; unfold Rj InBox at *; simp only at *; omega
  · obtain ⟨g1, g2, g3, g4⟩ := h1
    have hL : G (Rj q (v.1, v.2 - 1)) = G ((Rj q v).1, (Rj q v).2 + 1) := by
      by_cases h : v.2 = 1
      · rw [hG _ (by rw [inBox_Rj]; unfold InBox; omega), hG]; unfold InBox Rj; simp only; omega
      · congr 1 <;> (unfold Rj; ext <;> simp <;> omega)
    have hR : G (Rj q (v.1, v.2 + 1)) = G ((Rj q v).1, (Rj q v).2 - 1) := by
      by_cases h : v.2 = q
      · rw [hG _ (by rw [inBox_Rj]; unfold InBox; omega), hG]; unfold InBox Rj; simp only; omega
      · congr 1 <;> (unfold Rj; ext <;> simp <;> omega)
    simp only [Rj] at hL hR ⊢
    rw [hL, hR]; ring
  · rfl

end QuiverMutation.FPSTDec
