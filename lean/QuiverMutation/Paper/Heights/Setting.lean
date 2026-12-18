import QuiverMutation.Paper.Heights.Thm63Final
import QuiverMutation.Paper.Order.Thm48

/-!
# Paper §6, the standing assumptions from the input, and Theorem 6.3 for the input quiver

§6 opens: "Throughout, the quiver is connected and mutation-acyclic, `S` is indefinite, the order is the one supplied
by Theorem 4.8, and `U` is the companion in this order. So `U` has a frame `(E, L)` with `E` connected and `G_E`
indefinite, and the results of Section 3 apply to `E`. … It only knows `U`, the polynomial `f = f_U = f_E` and its
largest real root `ρ`."

* `Paper.text_6_0`: this paragraph: with `ρ` as in Theorem 4.8, for every nonzero `z` with `M(ρ)z = 0` and every order
  `o` extending the relation of `U_*`, `U = U(B, o)` has a frame `(E, L)` with `E` connected and `G_E` indefinite
  (`Setting6`), and `ρ` is the largest real root of `f_U = f_E`.
* `Paper.thm_6_3_input`: Theorem 6.3 stated for the input quiver `B` in this setting (with `β` bounding the entries of
  `B`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial Plane.Laurent

variable {m : ℕ}

lemma companionAt_abs_le {B : Mat (m + 1)} {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) (o : Equiv.Perm (Fin (m + 1)))
    (i j : Fin (m + 1)) (hij : i ≠ j) : |companionAt B o i j| ≤ β := by
  simp only [companionAt, companion, relabel, submatrix_apply]
  rw [if_neg hij]
  split_ifs
  · rw [abs_neg]; exact hβ _ _
  · simp

/-- **Paper §6, opening paragraph.** If the quiver `B` is connected and mutation-acyclic and `S` is indefinite, then
with `ρ` as in Theorem 4.8, for every nonzero `z` with `M(ρ)z = 0` and every order `o` extending the relation of
`U_*` (the orders supplied by Theorem 4.8), the companion `U = U(B, o)` has a frame `(E, L)` with `E` connected and
`G_E` indefinite (`Setting6`), and `ρ` is the largest real root of `f = f_U` (`= f_E`). -/
theorem text_6_0 {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) (hma : MutationAcyclic B)
    (hSind : Indefinite (Smat B)) :
    ∃ ρ : ℝ, ∀ z : Fin (m + 1) → ℝ, z ≠ 0 → pencilM B (coeff B) ρ *ᵥ z = 0 →
      ∀ o : Equiv.Perm (Fin (m + 1)), (∀ i j, UstarRel B z i j → opos o i < opos o j) →
        (∃ Q L : Mat (m + 1), Setting6 (companionAt B o) Q L ∧ fU (companionAt B o) = fU (companion Q)) ∧
        IsLargestRealRoot (fU (companionAt B o)) ρ := by
  obtain ⟨ρ, ⟨F, hF, hFρ, hρ1, -⟩, -, hall⟩ := thm_4_8 hB hconn hma hSind
  refine ⟨ρ, fun z hz0 hz o ho => ?_⟩
  obtain ⟨-, -, -, hord⟩ := hall z hz0 hz
  obtain ⟨hcomp, -, Q, L, hS, hL⟩ := hord o ho
  have h6 : Setting6 (companionAt B o) Q L := ⟨companionAt_isUnitri B o, hS, hL⟩
  refine ⟨⟨Q, L, h6, eq_3_1_frame h6.unitri h6.frame⟩, ?_⟩
  -- `F` and `f_U` agree away from `0`, and `0` is not a root of `f_U`
  have hagree : ∀ t : ℝ, t ≠ 0 → (realP F).eval t = (realP (fU (companionAt B o))).eval t := fun t ht => by
    rw [← hF t ht, text_4_f hB hconn hcomp ht]
  have h0 : ¬ (realP (fU (companionAt B o))).IsRoot 0 := by
    rw [realP_isRoot_iff]
    exact fU_root_ne_zero (K := ℝ) (companionAt_isUnitri B o) |>.mt (by simp)
  refine ⟨?_, fun t ht => ?_⟩
  · have := hFρ.1
    rw [IsRoot, hagree ρ (by linarith)] at this
    exact this
  · have ht0 : t ≠ 0 := fun h => h0 (h ▸ ht)
    apply hFρ.2 t
    rw [IsRoot, hagree t ht0]
    exact ht

/-- **Theorem 6.3 (thm:heights), for the input quiver.** Let the quiver `B` be connected and mutation-acyclic with `S`
indefinite, `β` a bound on the absolute values of the entries of `B`, `ρ` as in Theorem 4.8, `z ≠ 0` with
`M(ρ)z = 0`, `o` an order extending the relation of `U_*` (the order supplied by Theorem 4.8) and `U = U(B, o)`.
Let `ρ̂ ≤ ρ` be rational with `ρ - ρ̂ ≤ 𝓗^{-n}/(2D)` and let `w_j` (`j = 1, …, n+1`) be integer rows with
`|w_j - 𝓜(x - t_j y)| ≤ 1` entrywise. For at least one `j`, `w_j` satisfies Hypothesis (H) for `U`; every entry of
every `w_j` is at most `3𝓗^{4n+6}` in absolute value. -/
theorem thm_6_3_input {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) (hma : MutationAcyclic B)
    (hSind : Indefinite (Smat B)) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ ρ : ℝ, ∀ z : Fin (m + 1) → ℝ, z ≠ 0 → pencilM B (coeff B) ρ *ᵥ z = 0 →
      ∀ o : Equiv.Perm (Fin (m + 1)), (∀ i j, UstarRel B z i j → opos o i < opos o j) →
      ∀ ρh : ℚ, (ρh : ℝ) ≤ ρ → ρ - ρh ≤ (Hn (m + 1) β : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) / (2 * Dn (m + 1) β) →
      ∀ w : ℕ → Vec (m + 1), (∀ j, 1 ≤ j → j ≤ m + 2 → ∀ i,
        |(w j i : ℝ) - Mn (m + 1) β * (xRow (companionAt B o) ρ i -
          tj (m + 1) ρh j * yRow (companionAt B o) ρ i)| ≤ 1) →
      (∃ j, 1 ≤ j ∧ j ≤ m + 2 ∧ HypH (companionAt B o) (w j)) ∧
        ∀ j, 1 ≤ j → j ≤ m + 2 → ∀ i, |w j i| ≤ 3 * (Hn (m + 1) β : ℤ) ^ (4 * (m + 1) + 6) := by
  obtain ⟨ρ, h⟩ := text_6_0 hB hconn hma hSind
  refine ⟨ρ, fun z hz0 hz o ho ρh hρh hρh' w hw => ?_⟩
  obtain ⟨⟨Q, L, h6, -⟩, hρ⟩ := h z hz0 hz o ho
  exact thm_6_3 h6 (companionAt_abs_le hβ o) hρ hρh hρh' w hw

end QuiverMutation.Paper
