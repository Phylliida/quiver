import QuiverMutation.SkewP.UnitPivotGameS
import QuiverMutation.UnitSourceGame
import QuiverMutation.SkewUG.FinitePlayS

/-!
# The source game is a numbers game, and it is short: skew-symmetrizable (SKEWP, M3)

Symmetrizable versions of `UnitSource.lean` and `UnitSourceGame.lean`. Let `v` be the distinguished vertex and `H`
the quiver on the other vertices. Mutating at a source `k` of `H` with `b_vk ≥ 0`:
* fires the row `z = (b_vj)` of `v`: `z_i ↦ z_i - a_ki z_k` with `A = cartan B` (`mutate_source_rowS`; this is the
  numbers game of the transpose, `UGCharge.fire Aᵀ`, as `A` is not symmetric now);
* keeps `|b_ij|` on `H` (`mutate_source_absS`).

With SKEWUG's potential `NS` (`SkewUG.NS_fire`: every positive firing of `Cᵀ` lowers it by one, and
`SkewUG.NS_le`: it is at most `(s+1)^8`), a source game on a part `H` whose symmetrized Cartan matrix is positive
definite has at most `n^8` positive firings (`source_game_countS`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ}

/-- **Mutation at a source of `H` fires the row of `v`** (with the transpose of the Cartan matrix). -/
theorem mutate_source_rowS {B : Mat n} {v k : Fin n} (hvk : v ≠ k)
    (hsrc : ∀ j, j ≠ v → 0 ≤ B k j) (hz : 0 ≤ B v k) :
    ∀ i, i ≠ v → mutate k B v i = UGCharge.fire (cartan B).transpose (fun j => B v j) k i := by
  intro i hiv
  unfold mutate UGCharge.fire
  simp only [transpose_apply, cartan]
  by_cases hik : i = k
  · subst hik
    simp only [hvk, false_or, if_true]
    ring
  · have hki := hsrc i hiv
    rw [if_neg (by rintro (h | h); exact hvk h; exact hik h), if_neg (Ne.symm hik),
      pos_of_nonneg' hz, pos_of_nonneg' hki, pos_of_nonpos' (by omega : -B k i ≤ 0), abs_of_nonneg hki]
    ring

/-- **Mutation at a source of `H` keeps `|b_ij|` on `H`.** -/
theorem mutate_source_absS {B : Mat n} (hB : IsSymz d B) {v k : Fin n}
    (hsrc : ∀ j, j ≠ v → 0 ≤ B k j) : ∀ i j, i ≠ v → j ≠ v → |mutate k B i j| = |B i j| := by
  intro i j hiv hjv
  unfold mutate
  split_ifs with h
  · rw [abs_neg]
  · push Not at h
    have hik : B i k ≤ 0 := sz_nonpos_of_nonneg hB (hsrc i hiv)
    rw [pos_of_nonpos' hik, pos_of_nonpos' (by have := hsrc j hjv; omega : -B k j ≤ 0)]
    ring_nf

namespace SkewUGP

open QuiverMutation.SkewUG UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-- **A play of the transposed numbers game that may idle has at most `(s+1)^8` firings.** -/
theorem mixed_play_countS (h : SGCM C e) (hpd : PosDefZ (SkewUG.DA C e)) {p : ℕ → ι → ℤ} {j : ℕ → ι}
    (fired : ℕ → Prop) [DecidablePred fired] {T : ℕ}
    (hstep : ∀ t < T, (fired t ∧ 0 < p t (j t) ∧ p (t + 1) = UGCharge.fire C.transpose (p t) (j t)) ∨
      (¬ fired t ∧ p (t + 1) = p t)) :
    ((Finset.range T).filter fired).card ≤ (Fintype.card ι + 1) ^ 8 := by
  have key : ∀ t ≤ T, NS h hpd (p t) + ((Finset.range t).filter fired).card = NS h hpd (p 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]
      rcases hstep t (by omega) with ⟨hf, hp, he⟩ | ⟨hf, he⟩
      · rw [if_pos hf, Finset.card_insert_of_notMem (by simp)]
        have := NS_fire h hpd (p t) hp
        rw [← he] at this
        omega
      · rw [if_neg hf, he]; exact ih
  have h1 := key T le_rfl
  have h2 := NS_le h hpd (p 0)
  omega

end SkewUGP

/-- The symmetrizer restricted to the vertices other than `v`. -/
def dOff (d : Fin n → ℤ) (v : Fin n) : {j // j ≠ v} → ℤ := fun a => d a.1

lemma sgcm_cartanOff {B : Mat n} (hB : IsSymz d B) (v : Fin n) : SkewUG.SGCM (cartanOff B v) (dOff d v) where
  diag a := by simp [cartanOff, cartan]
  off a b hab := by
    have : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    simp only [cartanOff, cartan, if_neg this]; exact neg_nonpos.2 (abs_nonneg _)
  pos a := hB.pos a.1
  sym a b := by
    simp only [cartanOff, cartan, dOff]
    by_cases h : a.1 = b.1
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg (Ne.symm h)]
      have e1 : d a.1 * |B a.1 b.1| = |d a.1 * B a.1 b.1| := by rw [abs_mul, abs_of_pos (hB.pos _)]
      have e2 : d b.1 * |B b.1 a.1| = |d b.1 * B b.1 a.1| := by rw [abs_mul, abs_of_pos (hB.pos _)]
      rw [mul_neg, mul_neg, e1, e2, abs_d_mul hB]

/-- **The source game is short** (skew-symmetrizable): at most `n^8` steps have `b_{v k_t} > 0`. -/
theorem source_game_countS {Bs : ℕ → Mat n} {k : ℕ → Fin n} {v : Fin n} {T : ℕ} (hsz : IsSymz d (Bs 0))
    (hstep : ∀ t < T, Bs (t + 1) = mutate (k t) (Bs t)) (hkv : ∀ t < T, k t ≠ v)
    (hsrc : ∀ t < T, ∀ j, j ≠ v → 0 ≤ Bs t (k t) j) (hz : ∀ t < T, 0 ≤ Bs t v (k t))
    (hpd : UGFinite.PosDefZ (SkewUG.DA (cartanOff (Bs 0) v) (dOff d v))) :
    ((Finset.range T).filter fun t => 0 < Bs t v (k t)).card ≤ n ^ 8 := by
  classical
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  have hsk : ∀ t ≤ T, IsSymz d (Bs t) := by
    intro t ht
    induction t with
    | zero => exact hsz
    | succ t ih => rw [hstep t (by omega)]; exact (ih (by omega)).mutate _
  have hcart : ∀ t ≤ T, cartanOff (Bs t) v = cartanOff (Bs 0) v := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih (by omega)]
      funext a b
      simp only [cartanOff, cartan]
      split_ifs
      · rfl
      · rw [hstep t (by omega), mutate_source_absS (hsk t (by omega)) (hsrc t (by omega)) a.1 b.1 a.2 b.2]
  set ι := {j : Fin n // j ≠ v}
  have j0 : ι := ⟨k 0, hkv 0 hT⟩
  set p : ℕ → ι → ℤ := fun t a => Bs t v a.1
  set j : ℕ → ι := fun t => if h : k t ≠ v then ⟨k t, h⟩ else j0
  have hj : ∀ t < T, (j t).1 = k t := fun t ht => by simp only [j, dif_pos (hkv t ht)]
  have hcount := SkewUGP.mixed_play_countS (sgcm_cartanOff hsz v) hpd (p := p) (j := j)
    (fun t => 0 < Bs t v (k t)) (T := T) (fun t ht => by
      have hrow := mutate_source_rowS (Ne.symm (hkv t ht)) (hsrc t ht) (hz t ht)
      by_cases hpos : 0 < Bs t v (k t)
      · left
        refine ⟨hpos, by simp only [p, hj t ht]; exact hpos, ?_⟩
        funext a
        simp only [p, UGCharge.fire]
        rw [hstep t ht, hrow a.1 a.2, ← hcart t ht.le]
        simp only [UGCharge.fire, cartanOff, transpose_apply, hj t ht]
      · right
        refine ⟨hpos, ?_⟩
        have hz0 : Bs t v (k t) = 0 := le_antisymm (not_lt.1 hpos) (hz t ht)
        funext a
        simp only [p]
        rw [hstep t ht, hrow a.1 a.2]
        simp [UGCharge.fire, hz0])
  have hcard : Fintype.card ι + 1 = n := by
    simp only [ι, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have := (v : Fin n).isLt; omega
  rw [hcard] at hcount
  exact hcount

end QuiverMutation.SkewP
