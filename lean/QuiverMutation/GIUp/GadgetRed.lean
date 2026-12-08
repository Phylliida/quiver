import QuiverMutation.GIUp.GadgetIso
import QuiverMutation.GIUp.Final

/-!
# Mutation equivalence with a graph isomorphism oracle

**Weighted quiver isomorphism reduces to graph isomorphism.** For skew `A, A'` of size `m`, let
`s = max 2 (size of the largest entry)` and `gadMat A s` the adjacency matrix of the gadget graph of the positive
part of `A` (`Gadget.lean`). Then `A ≅ A'` iff the two gadget graphs are isomorphic (`gadMat_iff`).
`isoStep gi q` answers an isomorphism query `q` with one call of a GI oracle, after `cGad` steps to build the
gadget matrices (`isoOfGI`, correct for a correct GI oracle: `isoOracle_of_GI`).

**Composition.** `transl x R` runs the oracle computation `x` with every oracle call replaced by the subroutine `R`:
same value, `R`'s steps added for each call, `R`'s queries in place of `x`'s. `meqViaGI gi = transl (meqViaIso
(isoOfGI gi)) (isoStep gi)` is the reduction of mutation equivalence to graph isomorphism.
-/

namespace QuiverMutation

namespace GIUp

open Matrix OCosted

variable {m n : ℕ}

/-- The digit count of the gadgets for a query. -/
def gadS (A A' : Mat m) : ℕ := max 2 (Nat.size (max (maxAbs A) (maxAbs A')))

/-- The adjacency matrix of the gadget graph. -/
def gadMat (A : Mat m) (s : ℕ) : Mat (gN m s) := adjMat (gG (s := s) (wOf A)) gEnc

/-- **Weighted quiver isomorphism is graph isomorphism of the gadget graphs.** -/
theorem gadMat_iff {A A' : Mat m} (hA : IsSkew A) (hA' : IsSkew A') :
    Nonempty (sgOf (gadMat A (gadS A A')) ≃g sgOf (gadMat A' (gadS A A'))) ↔
      ∃ π : Equiv.Perm (Fin m), relabel π A = A' := by
  have hs : 2 ≤ gadS A A' := le_max_left _ _
  have h1 : Nat.size (maxAbs A) ≤ gadS A A' :=
    (Nat.size_le_size (le_max_left _ _)).trans (le_max_right _ _)
  have h2 : Nat.size (maxAbs A') ≤ gadS A A' :=
    (Nat.size_le_size (le_max_right _ _)).trans (le_max_right _ _)
  unfold gadMat
  rw [nonempty_iso_adjMat_iff, gadget_iff hs (wOf_lt h1) (wOf_lt h2)]
  constructor
  · rintro ⟨π, h⟩
    rw [wOf_relabel_iff hA hA'] at h
    exact ⟨π.symm, by rw [← h, relabel_symm]⟩
  · rintro ⟨σ, h⟩
    refine ⟨σ.symm, (wOf_relabel_iff hA hA' σ.symm).2 ?_⟩
    rw [← h, relabel_symm]

/-- Steps to build the gadget matrices: the digit count (`2 m²` comparisons and halvings), the binary digits of
the `m²` weights (`2 (s + 2)` per weight), then each of the `N²` entries (`N = gN m s`): decoding the two indices
(`≤ N` comparisons and subtractions) and the edge test (`≤ 4 s + 20` comparisons). -/
def cGad (m s : ℕ) : ℕ := 4 * m * m * (s + 2) + gN m s * gN m s * (gN m s + 4 * s + 20)

/-- **One isomorphism query, answered by one GI query.** -/
def isoStep (gi : (m : ℕ) → Mat m → Mat m → Bool) (q : Query) : OCosted Bool :=
  otick (cGad q.1 (gadS q.2.1 q.2.2)) >>= fun _ =>
    ask gi (gN q.1 (gadS q.2.1 q.2.2)) (gadMat q.2.1 (gadS q.2.1 q.2.2)) (gadMat q.2.2 (gadS q.2.1 q.2.2))

/-- The isomorphism oracle implemented with a GI oracle. -/
def isoOfGI (gi : (m : ℕ) → Mat m → Mat m → Bool) : (m : ℕ) → Mat m → Mat m → Bool :=
  fun m A A' => (isoStep gi ⟨m, (A, A')⟩).val

/-- **A correct GI oracle gives a correct quiver isomorphism oracle.** -/
theorem isoOracle_of_GI {gi : (m : ℕ) → Mat m → Mat m → Bool} (hgi : GIOracle gi) : IsoOracle (isoOfGI gi) := by
  intro m A A' hA hA'
  show (isoStep gi ⟨m, (A, A')⟩).val = true ↔ _
  simp only [isoStep, OCosted.val_bind, val_ask]
  rw [hgi _ (gadMat A (gadS A A')) (gadMat A' (gadS A A')) (isAdjMat_adjMat _ _) (isAdjMat_adjMat _ _)]
  exact gadMat_iff hA hA'

lemma cost_isoStep (gi : (m : ℕ) → Mat m → Mat m → Bool) (q : Query) :
    (isoStep gi q).cost = cGad q.1 (gadS q.2.1 q.2.2) + 2 * gN q.1 (gadS q.2.1 q.2.2) * gN q.1 (gadS q.2.1 q.2.2) := by
  simp [isoStep]

lemma queries_isoStep (gi : (m : ℕ) → Mat m → Mat m → Bool) (q : Query) :
    (isoStep gi q).queries = [⟨gN q.1 (gadS q.2.1 q.2.2), (gadMat q.2.1 (gadS q.2.1 q.2.2),
      gadMat q.2.2 (gadS q.2.1 q.2.2))⟩] := by
  simp [isoStep]

/-! ### Composition -/

/-- **Run `x` with every oracle call replaced by the subroutine `R`.** -/
def transl {α : Type} (x : OCosted α) (R : Query → OCosted Bool) : OCosted α :=
  ⟨x.val, x.cost + (x.queries.map fun q => (R q).cost).sum, x.queries.flatMap fun q => (R q).queries⟩

/-- **The reduction of mutation equivalence to graph isomorphism.** -/
def meqViaGI (gi : (m : ℕ) → Mat m → Mat m → Bool) (B B' : Mat n) : OCosted Bool :=
  transl (meqViaIso (isoOfGI gi) B B') (isoStep gi)

/-- **Correctness with a GI oracle.** -/
theorem meqViaGI_iff {gi : (m : ℕ) → Mat m → Mat m → Bool} (hgi : GIOracle gi) {B B' : Mat n}
    (hB : IsSkew B) (hB' : IsSkew B') :
    (meqViaGI gi B B').val = true ↔ MutationAcyclic B ∧ MutEquiv B B' :=
  meqViaIso_iff (isoOracle_of_GI hgi) hB hB'

/-- Every GI query comes from an isomorphism query of `meqViaIso`. -/
lemma queries_meqViaGI_mem (gi : (m : ℕ) → Mat m → Mat m → Bool) (B B' : Mat n) :
    ∀ g ∈ (meqViaGI gi B B').queries, ∃ q ∈ (meqViaIso (isoOfGI gi) B B').queries,
      g = ⟨gN q.1 (gadS q.2.1 q.2.2), (gadMat q.2.1 (gadS q.2.1 q.2.2), gadMat q.2.2 (gadS q.2.1 q.2.2))⟩ := by
  intro g hg
  simp only [meqViaGI, transl, List.mem_flatMap, queries_isoStep, List.mem_singleton] at hg
  exact hg

/-- **As many GI calls as isomorphism calls.** -/
lemma queries_meqViaGI_length (gi : (m : ℕ) → Mat m → Mat m → Bool) (B B' : Mat n) :
    (meqViaGI gi B B').queries.length = (meqViaIso (isoOfGI gi) B B').queries.length := by
  simp only [meqViaGI, transl, List.length_flatMap, queries_isoStep, List.length_singleton]
  simp

/-! ### Sizes -/

lemma gN_mono {m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') : gN m s ≤ gN m' s' := by
  unfold gN; gcongr

lemma cGad_mono {m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') : cGad m s ≤ cGad m' s' := by
  unfold cGad
  have := gN_mono hm hs
  gcongr

lemma size_maxAbs_le {A : Mat m} {S : ℕ} (h : ∀ i j, Nat.size (A i j).natAbs ≤ S) : Nat.size (maxAbs A) ≤ S := by
  apply Nat.size_le.2
  unfold maxAbs
  rw [Finset.sup_lt_iff (by positivity)]
  intro p _
  exact Nat.size_le.1 (h p.1 p.2)

/-- The digit count of the gadgets, for queries with entries of bit size `≤ S`. -/
lemma gadS_le {A A' : Mat m} {S : ℕ} (h : ∀ i j, Nat.size (A i j).natAbs ≤ S)
    (h' : ∀ i j, Nat.size (A' i j).natAbs ≤ S) : gadS A A' ≤ S + 2 := by
  unfold gadS
  have : Nat.size (max (maxAbs A) (maxAbs A')) ≤ S := by
    rcases le_total (maxAbs A) (maxAbs A') with h1 | h1
    · rw [max_eq_right h1]; exact size_maxAbs_le h'
    · rw [max_eq_left h1]; exact size_maxAbs_le h
  omega

/-- The bit-size budget of the isomorphism queries of `meqViaIso`. -/
def sB (n : ℕ) (B B' : Mat n) : ℕ := (n + 1) * (Nat.size (max (maxAbs B) (maxAbs B')) + 2)

/-- **Every GI query** is a pair of adjacency matrices on at most `gN n (sB + 2)` vertices. -/
theorem meqViaGI_queries_size (gi : (m : ℕ) → Mat m → Mat m → Bool) {B B' : Mat n} (hB : IsSkew B)
    (hB' : IsSkew B') :
    ∀ g ∈ (meqViaGI gi B B').queries, g.1 ≤ gN n (sB n B B' + 2) ∧ IsAdjMat g.2.1 ∧ IsAdjMat g.2.2 := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := queries_meqViaGI_mem gi B B' g hg
  obtain ⟨h1, -, -, h4, h5⟩ := meqViaIso_queries_size (isoOfGI gi) hB hB' q hq
  exact ⟨gN_mono h1 (gadS_le h4 h5), isAdjMat_adjMat _ _, isAdjMat_adjMat _ _⟩

/-- **The cost with a GI oracle**, structured: `meqViaIso`, plus for each of its at most `n³` calls the gadget
construction and the writing of the GI query. -/
theorem meqViaGI_cost_le (gi : (m : ℕ) → Mat m → Mat m → Bool) {B B' : Mat n} (hB : IsSkew B)
    (hB' : IsSkew B') :
    (meqViaGI gi B B').cost ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 274 +
      n * (n * n) * (cGad n (sB n B B' + 2) + 2 * gN n (sB n B B' + 2) * gN n (sB n B B' + 2)) := by
  set C := cGad n (sB n B B' + 2) + 2 * gN n (sB n B B' + 2) * gN n (sB n B B' + 2)
  have hsum := List.sum_le_card_nsmul ((meqViaIso (isoOfGI gi) B B').queries.map fun q => (isoStep gi q).cost) C
    (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, -, -, h4, h5⟩ := meqViaIso_queries_size (isoOfGI gi) hB hB' q hq
      rw [cost_isoStep]
      have e1 : cGad q.1 (gadS q.2.1 q.2.2) ≤ cGad n (sB n B B' + 2) := cGad_mono h1 (gadS_le h4 h5)
      have e2 : gN q.1 (gadS q.2.1 q.2.2) ≤ gN n (sB n B B' + 2) := gN_mono h1 (gadS_le h4 h5)
      have e3 := Nat.mul_le_mul e2 e2
      simp only [C, mul_assoc]
      omega)
  rw [List.length_map, smul_eq_mul] at hsum
  have hlen := meqViaIso_queries_length (isoOfGI gi) B B'
  have hc := meqViaIso_cost (isoOfGI gi) B B'
  show (meqViaIso (isoOfGI gi) B B').cost + _ ≤ _
  have : (meqViaIso (isoOfGI gi) B B').queries.length * C ≤ n * (n * n) * C := Nat.mul_le_mul_right _ hlen
  omega

end GIUp

end QuiverMutation
