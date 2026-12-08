import QuiverMutation.FiniteType.BGZWheel

/-!
# BGZ, part 6: walking around the wheel (FZFT, Theorem 3)

The parity argument replacing [BGZ, Lemma 3.6] (arXiv:math/0411341) in Case 2 of [BGZ, Lemma 4.4]:
a chordless cycle `w` of `B'` avoiding `k`, with `k` joined to `w 0` and every sector chordless, cannot exist
when `B'` has a positive quasi-Cartan companion and all chordless cycles through `k` are oriented.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- All chordless cycles through `k` are cyclically oriented. -/
def OrientedAt (B : Mat n) (k : Fin n) : Prop :=
  ∀ (m : ℕ) (v : Fin m → Fin n), IsChordlessCycle B v → (∃ i, v i = k) → IsFwd B v ∨ IsBwd B v

/-- Positive entries of `A` along the rim of `w` up to position `p`. -/
def rim (A : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) (hℓ : 0 < ℓ) (p : ℕ) : ℕ :=
  ∑ t ∈ Finset.range p, ind (A (zz w hℓ t) (zz w hℓ (t + 1)))

/-- The sign `(-1)^(c-1)`. -/
def sgnC (c : ℕ) : ℤ := if c % 2 = 1 then 1 else -1

section Walk

variable {ℓ : ℕ} {w : Fin ℓ → Fin n} (hℓ : 0 < ℓ) {A B' : Mat n} (hB' : IsSkew B') {k : Fin n}
  (hA : PosComp A B') (hw : IsChordlessCycle B' w) (hkw : ∀ i, w i ≠ k) (hok : OrientedAt B' k)
include hℓ hB' hA hw hkw hok

/-- One sector of the walk: the parity invariant and the sign of the spoke move on. -/
lemma walk_step {p q c : ℕ} (hpq : p < q) (hq : q ≤ ℓ) (hlen : q - p + 2 ≤ ℓ)
    (hpN : B' k (zz w hℓ p) ≠ 0) (hqN : B' k (zz w hℓ q) ≠ 0)
    (hmid : ∀ t, p < t → t < q → B' k (zz w hℓ t) = 0)
    (hJ : (rim A w hℓ p + ind (A k (zz w hℓ 0)) + ind (A (zz w hℓ p) k) + c) % 2 = 1)
    (hS : B' k (zz w hℓ p) = sgnC c * B' k (zz w hℓ 0)) :
    (rim A w hℓ q + ind (A k (zz w hℓ 0)) + ind (A (zz w hℓ q) k) + (c + 1)) % 2 = 1 ∧
      B' k (zz w hℓ q) = sgnC (c + 1) * B' k (zz w hℓ 0) := by
  have hch := sec_chordless hℓ hB' hw hkw hpq hq hlen hpN hqN hmid
  have hor := hok _ _ hch ⟨0, secC_zero hℓ⟩
  have halt := sec_alt hℓ hB' hw hkw hpq hq hlen hpN hqN (hA.abs_le hB' _ _) (hA.abs_le hB' _ _) hor
  have hodd := hA.odd_pos hB' hch
  rw [sec_pos hℓ hpq, Nat.odd_iff] at hodd
  have hrim : rim A w hℓ q = rim A w hℓ p + ∑ t ∈ Finset.Ico p q, ind (A (zz w hℓ t) (zz w hℓ (t + 1))) := by
    unfold rim; rw [Finset.sum_range_add_sum_Ico _ hpq.le]
  have hsym : A (zz w hℓ p) k = A k (zz w hℓ p) := hA.1.1 _ _
  refine ⟨?_, ?_⟩
  · rw [hrim]; rw [hsym] at hJ; omega
  · rw [halt, hS]; unfold sgnC
    by_cases hc : c % 2 = 1
    · rw [if_pos hc, if_neg (by omega)]; ring
    · rw [if_neg hc, if_pos (by omega)]; ring

/-- **The wheel is impossible** when every sector is chordless. -/
theorem wheel_false (hz0 : B' k (zz w hℓ 0) ≠ 0) (hlen0 : nxtP B' k w hℓ 0 hℓ + 2 ≤ ℓ)
    (hlen1 : ∀ h1 : 1 < ℓ, B' k (zz w hℓ 1) ≠ 0 → nxtP B' k w hℓ 1 h1 < ℓ) : False := by
  have hz : zz w hℓ ℓ = zz w hℓ 0 := by rw [zz_end, zz_lt]
  have hsym0 : A (zz w hℓ 0) k = A k (zz w hℓ 0) := hA.1.1 _ _
  -- the rim of `w` has an odd number of positive entries
  have hrimℓ : rim A w hℓ ℓ % 2 = 1 := by
    have := hA.odd_pos hB' hw
    rw [w_pos hℓ, Nat.odd_iff] at this; exact this
  suffices H : ∀ d p c, ℓ - p = d → ∀ hp : p < ℓ, B' k (zz w hℓ p) ≠ 0 →
      (rim A w hℓ p + ind (A k (zz w hℓ 0)) + ind (A (zz w hℓ p) k) + c) % 2 = 1 →
      B' k (zz w hℓ p) = sgnC c * B' k (zz w hℓ 0) → False by
    refine H _ 0 1 rfl hℓ hz0 ?_ (by simp [sgnC])
    rw [hsym0]; simp [rim]; omega
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p c hd hp hpN hJ hS
  obtain ⟨hpq, hq'⟩ := nxtP_spec (B' := B') (k := k) (w := w) hℓ hp
  have hle := nxtP_le (B' := B') (k := k) (w := w) hℓ hp
  set q := nxtP B' k w hℓ p hp with hqdef
  have hlen : q - p + 2 ≤ ℓ := by
    rcases Nat.lt_or_ge p 2 with h2 | h2
    · rcases Nat.lt_or_ge p 1 with h1 | h1
      · obtain rfl : p = 0 := by omega
        exact (by omega : q - 0 + 2 ≤ ℓ)
      · obtain rfl : p = 1 := by omega
        have := hlen1 hp hpN
        omega
    · omega
  have hqN : B' k (zz w hℓ q) ≠ 0 := by
    rcases hq' with h | h
    · rw [h, hz]; exact hz0
    · exact h.2
  have hmid : ∀ t, p < t → t < q → B' k (zz w hℓ t) = 0 := fun t h1 h2 =>
    nxtP_min (B' := B') (k := k) (w := w) hℓ hp h1 h2
  obtain ⟨hJ', hS'⟩ := walk_step hℓ hB' hA hw hkw hok hpq hle hlen hpN hqN hmid hJ hS
  rcases hq' with h | h
  · -- closing up: `c + 1` is both even and odd
    rw [h, hz, hsym0] at hJ'
    rw [h, hz] at hS'
    unfold sgnC at hS'
    by_cases hc : (c + 1) % 2 = 1
    · omega
    · rw [if_neg hc] at hS'; omega
  · exact ih (ℓ - q) (by omega) q (c + 1) rfl h.1 hqN hJ' hS'

end Walk

end FiniteType

end QuiverMutation
