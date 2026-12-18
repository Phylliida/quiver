import QuiverMutation.ProperOrders
import QuiverMutation.SeedOrder

/-!
# Paper §4.1: periods of cycles and compatible orders (Definition 4.1, Proposition 4.2)

An order of the vertices `1, …, n` is a permutation `o` (position `a` holds the vertex `o a`; the
position of `v` is `opos o v`). On each arrow `i → j` put `k_ij = 0` if `i` comes before `j` and
`k_ij = 1` otherwise (`kOrd`). The *period* of a cycle `w 0 - w 1 - ⋯ - w (ℓ-1) - w 0` of the
underlying simple graph, traversed in this direction, is the sum of `k` over the edges traversed
along their arrows minus the sum over the edges traversed against their arrows (`pPeriod`).

* `Paper.def_4_1`: `Compatible B o` (Definition 4.1) is the library's `InLambda B o` (the winding
  number of [FN, Def 2.10] is the period).
* `Paper.prop_4_2`: every seed order is compatible (proved, via Seven's argument in
  `SevenCycles.lean`; no appeal to [Ne] or [FN, Cor 14.10]).
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- The exponent `k_ij` of an order on an arrow `i → j`: `0` if `i` comes before `j`, else `1`. -/
def kOrd (o : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ := if opos o i < opos o j then 0 else 1

/-- The *period* of the cycle `w 0 - w 1 - ⋯ - w (ℓ-1) - w 0` (traversed in this direction) for
exponents `k` on the arrows: `+k_ij` for an edge traversed along its arrow `i → j`, `-k_ij` for an
edge traversed against its arrow `i → j`. Multiplicities play no role. -/
def pPeriod (B : Mat n) (k : Fin n → Fin n → ℤ) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  ∑ t, (if 0 < B (w t) (w (finRotate ℓ t)) then k (w t) (w (finRotate ℓ t))
    else if B (w t) (w (finRotate ℓ t)) < 0 then -k (w (finRotate ℓ t)) (w t) else 0)

/-- **Definition 4.1 (def:compatible).** An order is *compatible* if every chordless cycle of length
at least `3` has period `1` if its arrows all point the same way around the cycle and it is
traversed along them, `-1` if traversed against them, and `0` otherwise. -/
def Compatible (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
    pPeriod B (kOrd o) w = if IsFwd B w then 1 else if IsBwd B w then -1 else 0

lemma kOrd_term {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) (x y : Fin n) :
    (if 0 < B x y then kOrd o x y else if B x y < 0 then -kOrd o y x else 0) =
      (if 0 < B x y ∧ opos o y < opos o x then 1 else 0) -
        (if B x y < 0 ∧ opos o x < opos o y then 1 else 0) := by
  by_cases hxy : x = y
  · subst hxy; have : B x x = 0 := by have := hB x x; omega
    simp [this]
  have hne : opos o x ≠ opos o y := fun h => hxy (opos_injective o h)
  unfold kOrd
  split_ifs <;> omega

/-- The period of an order is the winding number `wind` of [FN, Def 2.10] / [Ne]. -/
lemma pPeriod_kOrd {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) {ℓ : ℕ}
    (w : Fin ℓ → Fin n) : pPeriod B (kOrd o) w = wind B o w := by
  unfold pPeriod wind
  exact Finset.sum_congr rfl fun t _ => kOrd_term hB o _ _

/-- **Definition 4.1** agrees with the library's `Λ(B)`: `Compatible B o ↔ InLambda B o`. -/
theorem def_4_1 {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    Compatible B o ↔ InLambda B o := by
  unfold Compatible InLambda
  simp only [pPeriod_kOrd hB]

/-- A *seed order* (Paper §4.1): the companion of `B` in the order `o`, as a matrix indexed by labels,
is `LᵀEL` where `E = companion Q₀` is the Euler matrix of an acyclic quiver and `L` is the matrix of
`c`-vectors of a seed of `Q₀` (columns indexed by the labels). In positions:
`U(B, o)_{ab} = χ_E(c_{o a}, c_{o b})`. -/
def IsSeedOrder (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∃ (Q0 : Mat n) (ks : List (Fin n)), IsSkew Q0 ∧ UpperLabelled Q0 ∧
    ∀ a b, companionAt B o a b =
      bil (companion Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b))

/-- For skew `X`, `X = Uᵀ - U` with `U = companion X`. -/
lemma skew_eq_companion (X : Mat n) (hX : IsSkew X) (a b : Fin n) :
    X a b = companion X b a - companion X a b := by
  simp only [companion]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h]
  · simp; have := hX a a; omega
  · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h]; rw [hX]

/-- The labelled exchange matrix is read off from the labelled companion. -/
lemma label_skew {X : Mat n} (hX : IsSkew X) (o : Equiv.Perm (Fin n)) (v w : Fin n) :
    X v w = companionAt X o (o.symm w) (o.symm v) - companionAt X o (o.symm v) (o.symm w) := by
  have := skew_eq_companion (relabel o X) (fun i j => hX _ _) (o.symm v) (o.symm w)
  simpa [companionAt] using this

/-- **Proposition 4.2 (prop:compatible).** Every seed order is compatible. -/
theorem prop_4_2 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : IsSeedOrder B o) :
    Compatible B o := by
  obtain ⟨Q0, ks, hQ, hup, hgram⟩ := h
  set t := seedOf Q0 ks
  -- the top block of the seed is `B`
  obtain ⟨σ, hσ, -⟩ := seedOrder hQ hup ks
  have hBt : IsSkew t.B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hQ
  have hlab : ∀ (X : Mat n) (p : Equiv.Perm (Fin n)), IsSkew X →
      (∀ a b, companionAt X p a b = bil (companion Q0) (t.cvec (p a)) (t.cvec (p b))) →
      ∀ v w, X v w = bil (companion Q0) (t.cvec w) (t.cvec v) -
        bil (companion Q0) (t.cvec v) (t.cvec w) := by
    intro X p hX hp v w
    rw [label_skew hX p, hp, hp]; simp
  have heq : t.B = B := by
    ext v w
    rw [hlab t.B σ hBt (fun a b => (hσ a b).symm), hlab B o hB hgram]
  rw [def_4_1 hB]
  have := thmP hQ hup ks (o := o) (fun a b => by rw [heq]; exact (hgram a b).symm)
  rwa [heq] at this

end QuiverMutation.Paper
