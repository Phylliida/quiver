import QuiverMutation.FPSTDec.ChainE
import QuiverMutation.Basic

/-!
# Tropical dynamics of the bipartite belt of the square grid

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §E, §E'; astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §3).

Grid functions `G : ℕ × ℕ → ℤ` supported in the box `1 ≤ i ≤ p`, `1 ≤ j ≤ q`. `bat p q c hs` is the tropical map of
the simultaneous mutation of all box vertices of parity `c` in the square grid quiver in which these vertices are
horizontal sources (`hs = true`) or horizontal sinks (`hs = false`), and vertical sinks resp. sources.

**`fwd_formula`** (row decoupling): starting from a nonnegative `G`, after `m ≤ p + 1` forward batches (classes
`c0, c0 + 1, …`, horizontal sources) the value at `(r, j)` is `Z_j(E(r+1, m)) - Z_j(E(r, m))`, where `Z_j` is the
prefix sum of row `j` and `E = chainE (p+1) (c0 + j)` the odd–even transposition sort. Consequently
**`fwd_end`**: after `p + 1` batches, `G ↦ -G ∘ R_i` (`R_i (r, j) = (p + 1 - r, j)`), and **`fwd_neg`**: for strictly
positive `G` and `0 < m ≤ p + 1` some coordinate is negative.
-/

namespace QuiverMutation.FPSTDec

open Finset QuiverMutation

/-- Grid functions. -/
abbrev GV := ℕ × ℕ → ℤ

/-- The box `[1, p] × [1, q]`. -/
def InBox (p q : ℕ) (v : ℕ × ℕ) : Prop := 1 ≤ v.1 ∧ v.1 ≤ p ∧ 1 ≤ v.2 ∧ v.2 ≤ q

instance (p q : ℕ) (v : ℕ × ℕ) : Decidable (InBox p q v) := by unfold InBox; infer_instance

/-- Contribution of a mutated neighbour along an arrow out of it (`true`) or into it (`false`). -/
def fh (b : Bool) (z : ℤ) : ℤ := if b then pos z else -pos (-z)

/-- One batch of mutations (see the module docstring). -/
def bat (p q c : ℕ) (hs : Bool) (G : GV) : GV := fun v =>
  if InBox p q v then
    if (v.1 + v.2) % 2 = c % 2 then -G v
    else G v + fh hs (G (v.1 - 1, v.2)) + fh hs (G (v.1 + 1, v.2)) +
      fh (!hs) (G (v.1, v.2 - 1)) + fh (!hs) (G (v.1, v.2 + 1))
  else 0

/-- Forward batches with horizontal sources, starting class `c0`. -/
def fwd (p q c0 : ℕ) (G : GV) : ℕ → GV
  | 0 => G
  | m + 1 => bat p q (c0 + m) true (fwd p q c0 G m)

/-- Prefix sums of row `j`. -/
def Zr (G : GV) (j u : ℕ) : ℤ := ∑ s ∈ Ico 1 u, G (s, j)

lemma Zr_mono {G : GV} (hG : ∀ v, 0 ≤ G v) (j : ℕ) {u u' : ℕ} (h : u ≤ u') : Zr G j u ≤ Zr G j u' := by
  unfold Zr
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h) (fun i _ _ => hG _)

lemma Zr_succ (G : GV) (j u : ℕ) (hu : 1 ≤ u) : Zr G j (u + 1) = Zr G j u + G (u, j) := by
  unfold Zr; rw [sum_Ico_succ_top hu]

lemma Zr_strict {G : GV} (hG : ∀ v, 0 ≤ G v) {p q j : ℕ} (hpos : ∀ v, InBox p q v → 0 < G v) (hj : 1 ≤ j)
    (hjq : j ≤ q) {u u' : ℕ} (hu : 1 ≤ u) (h : u < u') (hu' : u' ≤ p + 1) : Zr G j u < Zr G j u' := by
  have h1 := Zr_succ G j u hu
  have h2 := Zr_mono hG j (show u + 1 ≤ u' by omega)
  have h3 := hpos (u, j) ⟨hu, by omega, hj, hjq⟩
  omega

lemma fwd_supp (p q c0 : ℕ) (G : GV) (hG : ∀ v, ¬ InBox p q v → G v = 0) (m : ℕ) :
    ∀ v, ¬ InBox p q v → fwd p q c0 G m v = 0 := by
  intro v hv
  cases m with
  | zero => exact hG v hv
  | succ m => simp [fwd, bat, hv]

/-- **Row decoupling** (astraprover §3). -/
theorem fwd_formula (p q c0 : ℕ) (G : GV) (hsupp : ∀ v, ¬ InBox p q v → G v = 0) (hnn : ∀ v, 0 ≤ G v) :
    ∀ m, m ≤ p + 1 → ∀ r j, InBox p q (r, j) →
      fwd p q c0 G m (r, j) = Zr G j (chainE (p + 1) (c0 + j) (r + 1) m) - Zr G j (chainE (p + 1) (c0 + j) r m)
  | 0, _, r, j, hb => by
    obtain ⟨h1, h2, h3, h4⟩ := hb
    rw [chainE_zero _ _ _ (by omega) (by omega), chainE_zero _ _ _ (by omega) (by omega), Zr_succ G j r h1]
    simp [fwd]
  | m + 1, hm, r, j, hb => by
    have ih := fwd_formula p q c0 G hsupp hnn m (by omega)
    have hs := fwd_supp p q c0 G hsupp m
    obtain ⟨h1, h2, h3, h4⟩ := hb
    -- values of mutated box vertices are nonnegative
    have hmut : ∀ r' j', InBox p q (r', j') → (r' + j') % 2 = (c0 + m) % 2 → 0 ≤ fwd p q c0 G m (r', j') := by
      intro r' j' hb' hp'
      rw [ih r' j' hb']
      obtain ⟨g1, g2, g3, g4⟩ := hb'
      have := chainE_lt (p + 1) (c0 + j') r' m g1 (by omega) (by omega) (by omega)
      have := Zr_mono hnn j' this.le
      omega
    have hmut' : ∀ r' j', (r' + j') % 2 = (c0 + m) % 2 → 0 ≤ fwd p q c0 G m (r', j') := by
      intro r' j' hp'
      by_cases hb' : InBox p q (r', j')
      · exact hmut r' j' hb' hp'
      · rw [hs _ hb']
    show bat p q (c0 + m) true (fwd p q c0 G m) (r, j) = _
    simp only [bat, if_pos (show InBox p q (r, j) from ⟨h1, h2, h3, h4⟩)]
    by_cases hp : (r + j) % 2 = (c0 + m) % 2
    · rw [if_pos hp, ih r j ⟨h1, h2, h3, h4⟩,
        chainE_swap_left _ _ r m h1 (by omega) (by omega) (by omega),
        chainE_swap_right _ _ (r + 1) m (by omega) (by omega) (by omega) (by omega)]
      simp
    · rw [if_neg hp]
      simp only [fh, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      have v1 := hmut' r (j - 1) (by omega)
      have v2 := hmut' r (j + 1) (by omega)
      have e1 : pos (-fwd p q c0 G m (r, j - 1)) = 0 := by unfold pos; omega
      have e2 : pos (-fwd p q c0 G m (r, j + 1)) = 0 := by unfold pos; omega
      have h3' := hmut' (r - 1) j (by omega)
      have h4' := hmut' (r + 1) j (by omega)
      have e3 : pos (fwd p q c0 G m (r - 1, j)) = fwd p q c0 G m (r - 1, j) := by unfold pos; omega
      have e4 : pos (fwd p q c0 G m (r + 1, j)) = fwd p q c0 G m (r + 1, j) := by unfold pos; omega
      rw [e1, e2, e3, e4, ih r j ⟨h1, h2, h3, h4⟩]
      -- left neighbour
      have hL : fwd p q c0 G m (r - 1, j) + (-Zr G j (chainE (p + 1) (c0 + j) r m)) =
          -Zr G j (chainE (p + 1) (c0 + j) r (m + 1)) := by
        by_cases hr1 : r = 1
        · subst hr1
          rw [hs _ (by simp [InBox]), chainE_stay_left _ _ m (by omega) (by omega) (by omega)]; ring
        · rw [ih (r - 1) j ⟨by omega, by omega, h3, h4⟩, show r - 1 + 1 = r by omega,
            chainE_swap_right _ _ r m (by omega) (by omega) (by omega) (by omega)]; ring
      -- right neighbour
      have hR : fwd p q c0 G m (r + 1, j) + Zr G j (chainE (p + 1) (c0 + j) (r + 1) m) =
          Zr G j (chainE (p + 1) (c0 + j) (r + 1) (m + 1)) := by
        by_cases hrp : r = p
        · subst hrp
          rw [hs _ (by simp [InBox]), chainE_stay_right _ _ m (by omega) (by omega) (by omega)]; ring
        · rw [ih (r + 1) j ⟨by omega, by omega, h3, h4⟩,
            chainE_swap_left _ _ (r + 1) m (by omega) (by omega) (by omega) (by omega)]; ring
      linear_combination hL + hR

/-- After `p + 1` forward batches: `G ↦ -G ∘ R_i`. -/
theorem fwd_end (p q c0 : ℕ) (G : GV) (hsupp : ∀ v, ¬ InBox p q v → G v = 0) (hnn : ∀ v, 0 ≤ G v)
    (r j : ℕ) (hb : InBox p q (r, j)) : fwd p q c0 G (p + 1) (r, j) = -G (p + 1 - r, j) := by
  rw [fwd_formula p q c0 G hsupp hnn (p + 1) le_rfl r j hb]
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only at h1 h2 h3 h4
  rw [chainE_a _ _ _ (by omega) (by omega), chainE_a _ _ _ (by omega) (by omega)]
  have hu : 1 ≤ p + 1 - r := by omega
  have e1 : p + 1 + 1 - (r + 1) = p + 1 - r := by omega
  have e2 : p + 1 + 1 - r = (p + 1 - r) + 1 := by omega
  rw [e1, e2, Zr_succ G j _ hu]; ring

/-- For strictly positive `G` (and at least two box vertices), every `0 < m ≤ p + 1` gives a negative coordinate. -/
theorem fwd_neg (p q c0 : ℕ) (G : GV) (hsupp : ∀ v, ¬ InBox p q v → G v = 0) (hnn : ∀ v, 0 ≤ G v)
    (hpos : ∀ v, InBox p q v → 0 < G v) (hp : 1 ≤ p) (hq : 1 ≤ q) (h2 : 2 ≤ p * q)
    (m : ℕ) (hm0 : 0 < m) (hm : m ≤ p + 1) : ∃ v, InBox p q v ∧ fwd p q c0 G m v < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  -- a box vertex of parity `c0 + m`
  obtain ⟨r, j, hb, hpar⟩ : ∃ r j, InBox p q (r, j) ∧ (r + j) % 2 = (c0 + m) % 2 := by
    by_cases h11 : (1 + 1) % 2 = (c0 + m) % 2
    · exact ⟨1, 1, ⟨le_rfl, hp, le_rfl, hq⟩, h11⟩
    · by_cases hp2 : 2 ≤ p
      · exact ⟨2, 1, ⟨by omega, hp2, le_rfl, hq⟩, by omega⟩
      · have hq2 : 2 ≤ q := by
          by_contra hc; have : p = 1 := by omega
          have : q = 1 := by omega
          subst_vars; simp at h2
        exact ⟨1, 2, ⟨le_rfl, hp, by omega, hq2⟩, by omega⟩
  refine ⟨(r, j), hb, ?_⟩
  show bat p q (c0 + m) true (fwd p q c0 G m) (r, j) < 0
  have hval : bat p q (c0 + m) true (fwd p q c0 G m) (r, j) = -fwd p q c0 G m (r, j) := by
    simp only [bat, if_pos hb]; rw [if_pos hpar]
  rw [hval, fwd_formula p q c0 G hsupp hnn m (by omega) r j hb]
  obtain ⟨g1, g2, g3, g4⟩ := hb
  simp only at g1 g2 g3 g4
  have hlt := chainE_lt (p + 1) (c0 + j) r m g1 (by omega) (by omega) (by omega)
  have hb1 := chainE_bounds (p + 1) (c0 + j) r m g1 (by omega) (by omega)
  have hb2 := chainE_bounds (p + 1) (c0 + j) (r + 1) m (by omega) (by omega) (by omega)
  have := Zr_strict hnn hpos g3 g4 hb1.1 hlt hb2.2
  omega

end QuiverMutation.FPSTDec
