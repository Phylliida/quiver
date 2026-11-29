import QuiverMutation.ProperOrders
import QuiverMutation.SeedOrder

/-!
# The c-vector companion is admissible (Seven's companion facts, in our setting)

Let `Q₀` be acyclic (upper labelled) and `t = seedOf Q₀ ks` a seed of its mutation class. The Gram matrix
`S = cGram Q₀ ks` of the c-vectors of `t` in the symmetric form `cartan Q₀` is an **admissible quasi-Cartan
companion** of `t.B` (`cGram_admissible`): `S_ii = 2`, `|S_ij| = |b_ij|`, and on every chordless cycle the number
of positive entries of `S` is odd iff the cycle is oriented.

Proof: at the seed order `σ` (`seedOrder`), `S_ij = −b_ij` when `i` precedes `j`. So `S_ij > 0` iff the arrow
between `i` and `j` points backward in `σ`, i.e. iff the winding summand of the edge is nonzero. Theorem P
(`thmP`: `σ ∈ Λ(t.B)`) makes the winding `±1` on oriented and `0` on non-oriented chordless cycles, and the winding
has the parity of the number of backward arrows.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The Gram matrix of the c-vectors of a seed in the symmetric form of the initial quiver. -/
def cGram (Q0 : Mat n) (ks : List (Fin n)) : Mat n :=
  fun i j => bil (cartan Q0) ((seedOf Q0 ks).cvec i) ((seedOf Q0 ks).cvec j)

/-- An admissible quasi-Cartan companion of `B`. -/
def Admissible (S B : Mat n) : Prop :=
  (∀ i, S i i = 2) ∧ (∀ i j, i ≠ j → |S i j| = |B i j|) ∧
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
    (Odd ((Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card) ↔ (IsFwd B w ∨ IsBwd B w))

lemma bil_add_transpose (M : Mat n) (x y : Vec n) : bil (M + Mᵀ) x y = bil M x y + bil M y x := by
  simp only [bil, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm x (y ᵥ* M),
    dotProduct_mulVec]

/-- Parity of a sum of terms in `{−1, 0, 1}`. -/
lemma odd_sum_iff {ℓ : ℕ} (f : Fin ℓ → ℤ) (hf : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1) :
    Odd (∑ i, f i) ↔ Odd ((Finset.univ.filter fun i => f i ≠ 0).card) := by
  have hcard : (((Finset.univ.filter fun i => f i ≠ 0).card : ℕ) : ℤ) = ∑ i, (if f i ≠ 0 then 1 else 0) := by
    rw [Finset.sum_boole]
  have hev : Even (∑ i, f i - ((Finset.univ.filter fun i => f i ≠ 0).card : ℤ)) := by
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    rcases hf i with h | h | h <;> simp [h]
  have h2 := Int.even_sub.1 hev
  rw [← Int.odd_coe_nat, ← Int.not_even_iff_odd, ← Int.not_even_iff_odd, h2]

/-- **The c-vector companion is admissible.** -/
theorem cGram_admissible {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) (ks : List (Fin n)) :
    Admissible (cGram Q0 ks) (seedOf Q0 ks).B := by
  set t := seedOf Q0 ks
  obtain ⟨σ, hgram, -, -, -, -⟩ := seedOrder hskew hup ks
  have hΛ : InLambda t.B σ := thmP hskew hup ks hgram
  have hBskew : IsSkew t.B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
  set U := companionAt t.B σ
  -- the Gram matrix through the seed order
  have hS : ∀ i j, cGram Q0 ks i j = U (σ.symm i) (σ.symm j) + U (σ.symm j) (σ.symm i) := fun i j => by
    have h1 := hgram (σ.symm i) (σ.symm j)
    have h2 := hgram (σ.symm j) (σ.symm i)
    simp only [Equiv.apply_symm_apply] at h1 h2
    simp only [cGram, cartan_eq_companion_add hskew hup, bil_add_transpose]
    rw [h1, h2]
  have hU : ∀ a b, U a b = if a = b then 1 else if a < b then -t.B (σ a) (σ b) else 0 := fun a b => by
    simp only [U, companionAt, companion, relabel, submatrix_apply]
  -- off-diagonal entries
  have hoff : ∀ i j, i ≠ j → cGram Q0 ks i j =
      if σ.symm i < σ.symm j then -t.B i j else t.B i j := fun i j hij => by
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    rw [hS, hU, hU, if_neg hne, if_neg (Ne.symm hne)]
    simp only [Equiv.apply_symm_apply]
    by_cases hlt : σ.symm i < σ.symm j
    · rw [if_pos hlt, if_neg (not_lt.2 hlt.le), if_pos hlt]; ring
    · have hgt : σ.symm j < σ.symm i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
      rw [if_neg hlt, if_pos hgt, if_neg hlt, hBskew j i]; ring
  refine ⟨fun i => ?_, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · rw [hS, hU]; simp
  · rw [hoff i j hij]; split_ifs <;> simp [abs_neg]
  · -- positive entries are exactly the nonzero winding summands
    set f : Fin ℓ → ℤ := fun i =>
      (if 0 < t.B (w i) (w (finRotate ℓ i)) ∧ opos σ (w (finRotate ℓ i)) < opos σ (w i) then 1 else 0) -
        (if t.B (w i) (w (finRotate ℓ i)) < 0 ∧ opos σ (w i) < opos σ (w (finRotate ℓ i)) then 1 else 0)
    have hwind : wind t.B σ w = ∑ i, f i := rfl
    have hf3 : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1 := fun i => by
      simp only [f]
      split_ifs with h1 h2
      · exact absurd (h1.1.trans h2.1) (lt_irrefl _)
      all_goals norm_num
    have hpos : ∀ i, (0 < cGram Q0 ks (w i) (w (finRotate ℓ i)) ↔ f i ≠ 0) := fun i => by
      have hβ := hw.adj i
      have hne : w i ≠ w (finRotate ℓ i) := fun h => hβ (by
        rw [h]; have := hBskew (w (finRotate ℓ i)) (w (finRotate ℓ i)); omega)
      have hpq : (σ.symm (w i)).val ≠ (σ.symm (w (finRotate ℓ i))).val := fun h =>
        hne (σ.symm.injective (Fin.ext h))
      rw [hoff _ _ hne]
      simp only [f, opos, Fin.lt_def]
      split_ifs <;> omega
    have hfilter : (Finset.univ.filter fun i => 0 < cGram Q0 ks (w i) (w (finRotate ℓ i))) =
        Finset.univ.filter fun i => f i ≠ 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpos i
    rw [hfilter, ← odd_sum_iff f hf3, ← hwind, hΛ ℓ w hw]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]

end QuiverMutation
