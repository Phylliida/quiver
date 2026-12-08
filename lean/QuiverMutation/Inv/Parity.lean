import QuiverMutation.ReflClass

/-!
# The parity graph mod 4 (wiki A4; survey §1.2)

If every entry of `B` is even, then every mutation correction `[a]₊[b]₊ − [−a]₊[−b]₊` is a difference of
products of two even numbers, hence `≡ 0 (mod 4)`, and negation fixes the residue `2 (mod 4)`. So the
**parity graph** `Γ(B) = {(i, j) : b_ij ≡ 2 (mod 4)}` is a mutation invariant:

* `allEven_mutate`, `allEven_mutateSeq`: all-even is preserved (wiki A3);
* `parity_mutate`: `(μ_k B) i j % 4 = 2 ↔ B i j % 4 = 2`;
* `parity_mutateSeq`: the same along any word;
* `parity_mutEquiv`: for `MutEquiv B B'` there is a relabelling `π` with
  `B' (π i) (π j) % 4 = 2 ↔ B i j % 4 = 2` for all `i, j`, i.e. `Γ(B)` is the pullback of `Γ(B')` by `π`.

No skew-symmetry is needed.
-/

namespace QuiverMutation.Inv

variable {n : ℕ}

/-- All entries are even. -/
def AllEven (B : Mat n) : Prop := ∀ i j, Even (B i j)

/-- The parity graph `Γ(B)`: `i — j` iff `b_ij ≡ 2 (mod 4)`. -/
def parityGraph (B : Mat n) (i j : Fin n) : Prop := B i j % 4 = 2

lemma even_pos {x : ℤ} (hx : Even x) : Even (pos x) := by
  unfold pos
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]; exact ⟨0, rfl⟩
  · rw [max_eq_left h]; exact hx

lemma four_dvd_mul_of_even {a b : ℤ} (ha : Even a) (hb : Even b) : 4 ∣ a * b := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  exact ⟨a' * b', by ring⟩

/-- The mutation correction of two even entries is `≡ 0 (mod 4)`. -/
lemma four_dvd_corr {a b : ℤ} (ha : Even a) (hb : Even b) :
    4 ∣ pos a * pos b - pos (-a) * pos (-b) :=
  dvd_sub (four_dvd_mul_of_even (even_pos ha) (even_pos hb))
    (four_dvd_mul_of_even (even_pos ha.neg) (even_pos hb.neg))

lemma mutate_apply_eq (k : Fin n) (B : Mat n) (i j : Fin n) :
    mutate k B i j = if i = k ∨ j = k then -B i j
      else B i j + (pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)) := by
  unfold mutate; split_ifs <;> ring

/-- **Wiki A3.** Mutation preserves "all entries even". -/
theorem allEven_mutate {B : Mat n} (hB : AllEven B) (k : Fin n) : AllEven (mutate k B) := by
  intro i j
  rw [mutate_apply_eq]
  split_ifs
  · exact (hB i j).neg
  · obtain ⟨c, hc⟩ := four_dvd_corr (hB i k) (hB k j)
    refine (hB i j).add ?_
    rw [hc]; exact ⟨2 * c, by ring⟩

theorem allEven_mutateSeq {B : Mat n} (hB : AllEven B) (ks : List (Fin n)) :
    AllEven (mutateSeq ks B) := by
  induction ks generalizing B with
  | nil => exact hB
  | cons k ks ih => exact ih (allEven_mutate hB k)

/-- **Parity graph, one step (wiki A4).** For all-even `B`, mutation at `k` preserves
`b_ij ≡ 2 (mod 4)` for every pair `i, j`. -/
theorem parity_mutate {B : Mat n} (hB : AllEven B) (k i j : Fin n) :
    mutate k B i j % 4 = 2 ↔ B i j % 4 = 2 := by
  rw [mutate_apply_eq]
  obtain ⟨b, hb⟩ := hB i j
  split_ifs
  · omega
  · obtain ⟨c, hc⟩ := four_dvd_corr (hB i k) (hB k j)
    rw [hc]; omega

/-- **Parity graph along a word (wiki A4).** -/
theorem parity_mutateSeq {B : Mat n} (hB : AllEven B) (ks : List (Fin n)) (i j : Fin n) :
    mutateSeq ks B i j % 4 = 2 ↔ B i j % 4 = 2 := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => rw [mutateSeq_cons, ih (allEven_mutate hB k), parity_mutate hB]

/-- The same, with the parity graph as a relation. -/
theorem parityGraph_mutateSeq {B : Mat n} (hB : AllEven B) (ks : List (Fin n)) :
    parityGraph (mutateSeq ks B) = parityGraph B := by
  funext i j; exact propext (parity_mutateSeq hB ks i j)

/-- **Parity graph under mutation equivalence (wiki A4).** If `B` is all-even and `MutEquiv B B'`,
then there is a relabelling `π` such that `b'_{π i, π j} ≡ 2 (mod 4) ↔ b_ij ≡ 2 (mod 4)` for all
`i, j`: the parity graph of `B` is the pullback of the parity graph of `B'` along `π`. -/
theorem parity_mutEquiv {B B' : Mat n} (hB : AllEven B) (h : MutEquiv B B') :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, B' (π i) (π j) % 4 = 2 ↔ B i j % 4 = 2 := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨π, fun i j => ?_⟩
  rw [← relabel_apply π B', ← hks, parity_mutateSeq hB]

/-- The `ZMOD 4` form of `parity_mutEquiv`. -/
theorem parity_mutEquiv_zmod {B B' : Mat n} (hB : AllEven B) (h : MutEquiv B B') :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, B' (π i) (π j) ≡ 2 [ZMOD 4] ↔ B i j ≡ 2 [ZMOD 4] := by
  obtain ⟨π, hπ⟩ := parity_mutEquiv hB h
  exact ⟨π, fun i j => hπ i j⟩

/-- `B'` is all-even too, so the statement is symmetric. -/
theorem allEven_of_mutEquiv {B B' : Mat n} (hB : AllEven B) (h : MutEquiv B B') : AllEven B' := by
  obtain ⟨ks, π, hks⟩ := h
  intro a b
  have := allEven_mutateSeq hB ks (π.symm a) (π.symm b)
  rw [hks] at this
  simpa using this

end QuiverMutation.Inv
