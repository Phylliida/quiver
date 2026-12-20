import QuiverMutation.TLP.L2
import QuiverMutation.NZ

/-!
# Seed orders are totally linearly proper (NT Thm 5.1, 5.2) — milestone TLP2/M1

[NT] S. Neville, H. Thomas, *A skew-symmetrizable extension of the theory of cyclically ordered
quivers* (manuscript, December 2026; `spth.tex`), Thm 5.1, Thm 5.2.
[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "Acyclic quivers, stars and the count (L1)",
Sufficiency.

**The Gram computation.** `vgram B o` is the companion of `B` in the order `o`, indexed by
vertices: `1` on the diagonal, `-b_ij` if `i` precedes `j`, `0` otherwise. If `c` is a family of
vectors whose Gram matrix for a form `E` is `vgram B o`, and `(+)_k` holds, then the family `c'` with
`c'_k = -c_k`, `c'_j = c_j + [b_kj]₊ c_k` (the `c`-vector update at a positive `c_k`) has Gram
matrix `vgram (μ_k B) (μ_k^+ o)` (`gram_plus`); dually for `(−)_k`, `[-b_kj]₊` and `μ_k^-`
(`gram_minus`). The companion determines the linear wiggle class (`lwEquiv_iff_vgram`).

**Seed orders.** `SeedGram Q0 ks π B o`: `Q0` is upper labelled acyclic,
`mutateSeq ks Q0 = relabel π B`, and the `c`-vectors of `seedOf Q0 ks` (vertex `i` ↔ label `π⁻¹ i`) have Gram matrix `vgram B o` for
the Euler form `companion Q0`. `SeedOrd B o` hides `Q0, ks, π`. With `π = 1` this is `IsGramOrder`
(the hypothesis of `thmP`, property (a) of `seedOrder`).
* `SeedGram.cut`: a cut arrow has nonnegative head and non-nonnegative tail (from the [ST] order of
  `seedOrder`: `StOk` and positive columns first, transported along the common wiggle class).
* `SeedGram.linProper`, `isGramOrder_linProper`, `nt_thm_5_2` (**[NT, Thm 5.2]**): seed orders are
  linearly proper (prescribed windings by `thmP`; no two successive cut arrows by `cut`).
* `SeedGram.plus/minus/step`, `isGramOrder_plus/minus` (**propagation**): at a vertex with `c_k ≥ 0`
  (`c_k ≤ 0`) the plus (minus) move is available after linear wiggles and carries the seed order to a
  seed order of `μ_k t` (`gram_plus`/`gram_minus` with the coefficient mutation formula).
* `isStrategy_seedOrd`, `SeedOrd.tlpOnline`, `isGramOrder_tlpOnline`, `seedOrder_tlp`: **seed orders
  are online TLP**.
* `exists_tlp_of_mutationAcyclic` (**[NT, Thm 5.1]**, skew-symmetric case): every mutation-acyclic
  `B` has a TLP order (`exists_tlpOnline_of_mutationAcyclic`: even online).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### The vertex-indexed companion -/

/-- The companion `U(B, o)` indexed by vertices: `1` on the diagonal, `-b_ij` if `i` precedes `j`
in `o`, and `0` if `j` precedes `i`. -/
def vgram (B : Mat n) (o : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if i = j then 1 else if opos o i < opos o j then -B i j else 0

lemma vgram_self (B : Mat n) (o : Equiv.Perm (Fin n)) (i : Fin n) : vgram B o i i = 1 := by
  simp [vgram]

lemma vgram_of_ne {B : Mat n} (o : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    vgram B o i j = if opos o i < opos o j then -B i j else 0 := by
  simp [vgram, h]

/-- The `c`-vectors after mutation at `k` with `c_k ≥ 0`. -/
def cplus (B : Mat n) (c : Fin n → Vec n) (k j : Fin n) : Vec n :=
  if j = k then -c k else c j + pos (B k j) • c k

/-- The `c`-vectors after mutation at `k` with `c_k ≤ 0`. -/
def cminus (B : Mat n) (c : Fin n → Vec n) (k j : Fin n) : Vec n :=
  if j = k then -c k else c j + pos (-B k j) • c k

lemma cplus_self (B : Mat n) (c : Fin n → Vec n) (k : Fin n) : cplus B c k k = -c k := by
  simp [cplus]

lemma cplus_ne (B : Mat n) (c : Fin n → Vec n) {k j : Fin n} (h : j ≠ k) :
    cplus B c k j = c j + pos (B k j) • c k := by
  simp [cplus, h]

lemma cminus_self (B : Mat n) (c : Fin n → Vec n) (k : Fin n) : cminus B c k k = -c k := by
  simp [cminus]

lemma cminus_ne (B : Mat n) (c : Fin n → Vec n) {k j : Fin n} (h : j ≠ k) :
    cminus B c k j = c j + pos (-B k j) • c k := by
  simp [cminus, h]

lemma bil_add_smul (E : Mat n) (x y z : Vec n) (a b : ℤ) :
    bil E (x + a • z) (y + b • z) =
      bil E x y + b * bil E x z + a * bil E z y + a * b * bil E z z := by
  simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

lemma bil_neg_add_smul (E : Mat n) (y z : Vec n) (b : ℤ) :
    bil E (-z) (y + b • z) = -bil E z y - b * bil E z z := by
  simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, neg_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

lemma bil_add_smul_neg (E : Mat n) (x z : Vec n) (a : ℤ) :
    bil E (x + a • z) (-z) = -bil E x z - a * bil E z z := by
  simp only [bil, mulVec_neg, add_dotProduct, dotProduct_neg, smul_dotProduct, smul_eq_mul]
  ring

lemma bil_neg_neg (E : Mat n) (z : Vec n) : bil E (-z) (-z) = bil E z z := by
  simp only [bil, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

lemma pos_self' {x : ℤ} (h : 0 ≤ x) : pos x = x := max_eq_left h

lemma pos_zero' {x : ℤ} (h : x ≤ 0) : pos x = 0 := max_eq_right h

/-! ### The Gram matrix after a proper mutation -/

/-- **[P10, Sufficiency]** The `c`-vector update at a positive vertex realizes `μ_k^+` on the
Gram order. -/
theorem gram_plus {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : PlusAt B o k) {E : Mat n} {c : Fin n → Vec n}
    (hG : ∀ i j, bil E (c i) (c j) = vgram B o i j) (i j : Fin n) :
    bil E (cplus B c k i) (cplus B c k j) = vgram (mutate k B) (mutPlus B o k) i j := by
  have hkk : bil E (c k) (c k) = 1 := by rw [hG, vgram_self]
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj; rw [cplus_self, bil_neg_neg, hkk, vgram_self]
    -- row of the moved vertex
    simp only [cplus_self, cplus_ne B c hj, bil_neg_add_smul, hkk, hG, vgram_of_ne o (Ne.symm hj),
      vgram_of_ne (mutPlus B o i) (Ne.symm hj), mutPlus_k_lt o hj, mutate_apply_k_left]
    have hne := opos_injective' o hj
    rcases lt_trichotomy (B i j) 0 with h | h | h
    · rw [pos_zero' h.le]
      have hiff := hk.plusPos_lt_iff hB (w := j) h.ne
      by_cases h1 : opos o i < opos o j
      · rw [if_pos h1, if_pos (hiff.2 ⟨h, h1⟩)]; ring
      · rw [if_neg h1, if_neg (fun h' => h1 (hiff.1 h').2)]; ring
    · simp [h, pos]
    · rw [pos_self' h.le]
      have h1 := (hk j h).1
      have h2 := opos_le_plusPos (B := B) o (k := i) (Or.inl h)
      rw [if_pos h1, if_neg (by omega)]; ring
  by_cases hj : j = k
  · subst hj
    -- column of the moved vertex
    simp only [cplus_self, cplus_ne B c hi, bil_add_smul_neg, hkk, hG, vgram_of_ne o hi,
      vgram_of_ne (mutPlus B o j) hi, mutPlus_lt_k o hi, mutate_apply_k_right]
    have hne := opos_injective' o hi
    rcases lt_trichotomy (B j i) 0 with h | h | h
    · rw [pos_zero' h.le]
      have hiff := hk.plusPos_lt_iff hB (w := i) h.ne
      by_cases h1 : opos o i < opos o j
      · rw [if_pos h1, if_pos (by by_contra hc; exact absurd (hiff.1 (by omega)).2 (by omega))]
        ring
      · rw [if_neg h1, if_neg (by intro hc; have := hiff.2 ⟨h, by omega⟩; omega)]; ring
    · have : B i j = 0 := by rw [hB j i, h, neg_zero]
      simp [h, this, pos]
    · rw [pos_self' h.le]
      have h1 := (hk i h).1
      have h2 := opos_le_plusPos (B := B) o (k := j) (Or.inl h)
      rw [if_neg (by omega), if_pos h2, hB j i]; ring
  -- entries away from the moved vertex
  simp only [cplus_ne B c hi, cplus_ne B c hj, bil_add_smul, hkk, hG]
  by_cases hij : i = j
  · subst hij
    simp only [vgram_self, vgram_of_ne o hi, vgram_of_ne o (Ne.symm hi)]
    rcases le_or_gt (B k i) 0 with h | h
    · rw [pos_zero' h]; ring
    · have h1 := (hk i h).1
      rw [pos_self' h.le, if_neg (by omega), if_pos h1]; ring
  simp only [vgram_of_ne o hij, vgram_of_ne o hi, vgram_of_ne o (Ne.symm hj),
    vgram_of_ne (mutPlus B o k) hij, mutPlus_lt_iff_of_ne o hi hj]
  have hmut : mutate k B i j = B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j) := by
    simp only [mutate, if_neg (show ¬ (i = k ∨ j = k) by tauto)]
  rw [hmut, hB k i]
  have nij := opos_injective' o hij
  have nik := opos_injective' o hi
  have njk := opos_injective' o hj
  -- the order constraints of `(+)_k`
  have F1 : 0 < B k i → opos o k < opos o i := fun h => (hk i h).1
  have F2 : 0 < B k j → opos o k < opos o j := fun h => (hk j h).1
  have F3 : 0 < B k i → B k j < 0 → opos o k < opos o j → opos o i < opos o j := fun h h' h'' =>
    (hk i h).2 j (by rw [hB k j]; omega) h''
  have F4 : B k i < 0 → 0 < B k j → (opos o i < opos o j ↔ opos o i < opos o k) := fun h h' =>
    hk.lt_iff_of_path hB (by rw [hB k i]; omega) h'
  rcases lt_trichotomy (B k i) 0 with hx | hx | hx <;>
    rcases lt_trichotomy (B k j) 0 with hy | hy | hy <;>
    (try rw [hx]) <;> (try rw [hy]) <;>
    simp only [pos, max_def, neg_neg, neg_zero, le_refl, if_true, mul_zero, zero_mul] <;>
    (try split_ifs) <;> first | ring1 | (exfalso; omega)

/-- **[P10, Sufficiency]** The `c`-vector update at a negative vertex realizes `μ_k^-` on the
Gram order. -/
theorem gram_minus {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : MinusAt B o k) {E : Mat n} {c : Fin n → Vec n}
    (hG : ∀ i j, bil E (c i) (c j) = vgram B o i j) (i j : Fin n) :
    bil E (cminus B c k i) (cminus B c k j) = vgram (mutate k B) (mutMinus B o k) i j := by
  have hkk : bil E (c k) (c k) = 1 := by rw [hG, vgram_self]
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj; rw [cminus_self, bil_neg_neg, hkk, vgram_self]
    -- row of the moved vertex
    simp only [cminus_self, cminus_ne B c hj, bil_neg_add_smul, hkk, hG,
      vgram_of_ne o (Ne.symm hj), vgram_of_ne (mutMinus B o i) (Ne.symm hj), mutMinus_k_lt o hj,
      mutate_apply_k_left]
    have hne := opos_injective' o hj
    have F1 : 0 < B i j → (opos o j < minusPos B o i ↔ opos o j < opos o i) := fun h => by
      rw [hk.lt_minusPos_iff hB h.ne']; simp [h]
    have F2 : B i j < 0 → minusPos B o i ≤ opos o j := fun h =>
      minusPos_le_opos o (Or.inl (by rw [hB i j]; omega))
    have F3 : B i j < 0 → opos o j < opos o i := fun h => (hk j (by rw [hB i j]; omega)).1
    rcases lt_trichotomy (B i j) 0 with hy | hy | hy <;> (try rw [hy]) <;>
      simp only [pos, max_def, neg_neg, neg_zero, le_refl, if_true, mul_one] <;>
      (try split_ifs) <;> first | ring1 | (exfalso; omega)
  by_cases hj : j = k
  · subst hj
    -- column of the moved vertex
    simp only [cminus_self, cminus_ne B c hi, bil_add_smul_neg, hkk, hG, vgram_of_ne o hi,
      vgram_of_ne (mutMinus B o j) hi, mutMinus_lt_k o hi, mutate_apply_k_right]
    have hne := opos_injective' o hi
    have F1 : 0 < B j i → (opos o i < minusPos B o j ↔ opos o i < opos o j) := fun h => by
      rw [hk.lt_minusPos_iff hB h.ne']; simp [h]
    have F2 : B j i < 0 → minusPos B o j ≤ opos o i := fun h =>
      minusPos_le_opos o (Or.inl (by rw [hB j i]; omega))
    have F3 : B j i < 0 → opos o i < opos o j := fun h => (hk i (by rw [hB j i]; omega)).1
    rw [hB j i]
    rcases lt_trichotomy (B j i) 0 with hy | hy | hy <;> (try rw [hy]) <;>
      simp only [pos, max_def, neg_neg, neg_zero, le_refl, if_true, mul_one] <;>
      (try split_ifs) <;> first | ring1 | (exfalso; omega)
  -- entries away from the moved vertex
  simp only [cminus_ne B c hi, cminus_ne B c hj, bil_add_smul, hkk, hG]
  have nik := opos_injective' o hi
  have M1 : B k i < 0 → opos o i < opos o k := fun h => (hk i (by rw [hB k i]; omega)).1
  by_cases hij : i = j
  · subst hij
    simp only [vgram_self, vgram_of_ne o hi, vgram_of_ne o (Ne.symm hi)]
    rw [hB k i]
    rcases lt_trichotomy (B k i) 0 with hx | hx | hx <;> (try rw [hx]) <;>
      simp only [pos, max_def, neg_neg, neg_zero, le_refl, if_true, mul_zero, zero_mul,
        mul_one] <;>
      (try split_ifs) <;> first | ring1 | (exfalso; omega)
  simp only [vgram_of_ne o hij, vgram_of_ne o hi, vgram_of_ne o (Ne.symm hj),
    vgram_of_ne (mutMinus B o k) hij, mutMinus_lt_iff_of_ne o hi hj]
  have hmut : mutate k B i j = B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j) := by
    simp only [mutate, if_neg (show ¬ (i = k ∨ j = k) by tauto)]
  rw [hmut, hB k i]
  have nij := opos_injective' o hij
  have njk := opos_injective' o hj
  have M2 : B k j < 0 → opos o j < opos o k := fun h => (hk j (by rw [hB k j]; omega)).1
  have M4 : B k i < 0 → 0 < B k j → (opos o i < opos o j ↔ opos o k < opos o j) := fun h h' =>
    hk.lt_iff_of_path hB (by rw [hB k i]; omega) h'
  have M5 : 0 < B k i → B k j < 0 → (opos o j < opos o i ↔ opos o k < opos o i) := fun h h' =>
    hk.lt_iff_of_path hB (by rw [hB k j]; omega) h
  rcases lt_trichotomy (B k i) 0 with hx | hx | hx <;>
    rcases lt_trichotomy (B k j) 0 with hy | hy | hy <;>
    (try rw [hx]) <;> (try rw [hy]) <;>
    simp only [pos, max_def, neg_neg, neg_zero, le_refl, if_true, mul_zero, zero_mul] <;>
    (try split_ifs) <;> first | ring1 | (exfalso; omega)

/-! ### The Gram order determines the linear wiggle class -/

lemma vgram_perm (B : Mat n) (o : Equiv.Perm (Fin n)) (a b : Fin n) :
    vgram B o (o a) (o b) = companion (relabel o B) a b := by
  simp only [vgram, companion, relabel_apply, opos, Equiv.symm_apply_apply, o.injective.eq_iff,
    Fin.lt_def]

/-- In a Gram order, `i` precedes the joined `j` iff `χ(c_j, c_i) = 0`. -/
lemma vgram_lt_iff {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : B i j ≠ 0) : opos o i < opos o j ↔ vgram B o j i = 0 := by
  have hne := ne_of_joined hB h
  have hji : B j i ≠ 0 := by rw [hB i j]; exact neg_ne_zero.2 h
  have := opos_injective' o hne
  rw [vgram_of_ne o hne.symm]
  constructor
  · intro hlt; rw [if_neg (by omega)]
  · intro h0; by_contra hc; rw [if_pos (by omega)] at h0; exact hji (neg_eq_zero.1 h0)

/-- Orders with the same companion have the same orientation. -/
lemma sameOr_of_vgram {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : ∀ i j, vgram B o i j = vgram B o' i j) : SameOr B o o' := fun i j hij => by
  rw [vgram_lt_iff hB o hij, vgram_lt_iff hB o' hij, h]

/-- The companion depends only on the orientation of the joined pairs. -/
lemma vgram_congr {B : Mat n} {o o' : Equiv.Perm (Fin n)} (h : SameOr B o o')
    (i j : Fin n) : vgram B o i j = vgram B o' i j := by
  by_cases hij : i = j
  · subst hij; rw [vgram_self, vgram_self]
  rw [vgram_of_ne o hij, vgram_of_ne o' hij]
  by_cases h0 : B i j = 0
  · simp [h0]
  simp only [h i j h0]

/-- Two orders are linearly wiggle equivalent iff they have the same companion. -/
theorem lwEquiv_iff_vgram {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} :
    LWEquiv B o o' ↔ ∀ i j, vgram B o i j = vgram B o' i j := by
  rw [lwEquiv_iff_sameOr hB]
  exact ⟨vgram_congr, sameOr_of_vgram hB⟩

/-! ### Seed orders -/

/-- The `c`-vector of the seed `seedOf Q0 ks` attached to the vertex `i` of `B` when
`mutateSeq ks Q0 = relabel π B` (label `π⁻¹ i`). -/
def cv (Q0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)) (i : Fin n) : Vec n :=
  (seedOf Q0 ks).cvec (π.symm i)

/-- **Seed order data** [NT, Thm 5.2], [P10, Sufficiency]: `Q0` is skew-symmetric and upper
labelled (acyclic, with arrows `i → j` only for `i < j`), the seed of `Q0` along `ks` has exchange
matrix `B` up to the relabelling `π`, and the Gram matrix of its `c`-vectors for the Euler form
`χ = companion Q0` is the companion of `B` in the order `o` (upper unitriangular in `o`). -/
def SeedGram (Q0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)) (B : Mat n)
    (o : Equiv.Perm (Fin n)) : Prop :=
  IsSkew Q0 ∧ UpperLabelled Q0 ∧ mutateSeq ks Q0 = relabel π B ∧
    ∀ i j, bil (companion Q0) (cv Q0 ks π i) (cv Q0 ks π j) = vgram B o i j

/-- `o` is a **seed order** of `B`: the noncrossing order of the `c`-vectors of a seed of an acyclic
initial matrix whose exchange matrix is `B` (up to relabelling). -/
def SeedOrd (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∃ (Q0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), SeedGram Q0 ks π B o

namespace SeedGram

variable {Q0 : Mat n} {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} {B : Mat n}
  {o : Equiv.Perm (Fin n)}

lemma skew (h : SeedGram Q0 ks π B o) : IsSkew B := by
  obtain ⟨hQ, -, hks, -⟩ := h
  intro i j
  have := mutateSeq_isSkew ks hQ (π.symm i) (π.symm j)
  rw [hks] at this
  simpa using this

lemma seedB (h : SeedGram Q0 ks π B o) (i j : Fin n) :
    (seedOf Q0 ks).B (π.symm i) (π.symm j) = B i j := seedB_eq h.2.2.1 i j

/-- Translation between the label-indexed Gram condition (as in `seedOrder`, `thmP`) and the
vertex-indexed one. -/
lemma gram_translate (hks : mutateSeq ks Q0 = relabel π B) (o : Equiv.Perm (Fin n)) :
    (∀ a b, bil (companion Q0) ((seedOf Q0 ks).cvec ((o.trans π.symm) a))
        ((seedOf Q0 ks).cvec ((o.trans π.symm) b)) = companionAt (seedOf Q0 ks).B (o.trans π.symm) a b) ↔
      ∀ i j, bil (companion Q0) (cv Q0 ks π i) (cv Q0 ks π j) = vgram B o i j := by
  have hrel : relabel (o.trans π.symm) (seedOf Q0 ks).B = relabel o B := by
    rw [seedOf_B, hks, relabel_relabel]
    ext a b; simp
  have key : ∀ a b, companionAt (seedOf Q0 ks).B (o.trans π.symm) a b = vgram B o (o a) (o b) := by
    intro a b; rw [vgram_perm, companionAt, hrel]
  simp only [key, Equiv.trans_apply]
  constructor
  · intro h i j
    have := h (o.symm i) (o.symm j)
    simpa [cv] using this
  · intro h a b
    exact h (o a) (o b)

lemma inLambda (h : SeedGram Q0 ks π B o) : InLambda B o := by
  obtain ⟨hQ, hup, hks, hG⟩ := h
  have := thmP hQ hup ks ((gram_translate hks o).2 hG)
  rw [seedOf_B, hks] at this
  have h2 := InLambda.of_relabel this
  have e : (o.trans π.symm).trans π = o := by ext a; simp
  rwa [e] at h2

/-- The noncrossing order of [ST] (`seedOrder`) in vertex form. -/
lemma exists_sigma (hQ : IsSkew Q0) (hup : UpperLabelled Q0) (hks : mutateSeq ks Q0 = relabel π B) :
    ∃ ρ : Equiv.Perm (Fin n), SeedGram Q0 ks π B ρ ∧
      ∀ i j, 0 < B i j → opos ρ j < opos ρ i → Nonneg (cv Q0 ks π j) ∧ ¬ Nonneg (cv Q0 ks π i) := by
  obtain ⟨σ, hσ, hst, -, -, -⟩ := seedOrder hQ hup ks
  set ρ := σ.trans π
  have e : ρ.trans π.symm = σ := by ext a; simp [ρ]
  have hG : ∀ i j, bil (companion Q0) (cv Q0 ks π i) (cv Q0 ks π j) = vgram B ρ i j := by
    apply (gram_translate hks ρ).1
    rw [e]; exact hσ
  refine ⟨ρ, ⟨hQ, hup, hks, hG⟩, fun i j hij hlt => ?_⟩
  set a := ρ.symm j
  set b := ρ.symm i
  have hab : a < b := Fin.lt_def.2 hlt
  have hσa : σ a = π.symm j := by simp [a, ρ]
  have hσb : σ b = π.symm i := by simp [b, ρ]
  obtain ⟨h1, h2⟩ := hst a b hab
  have hBs : IsSkew B := SeedGram.skew ⟨hQ, hup, hks, hG⟩
  have hU : companionAt (seedOf Q0 ks).B σ a b = B i j := by
    simp only [companionAt, companion, relabel_apply, hσa, hσb, seedB_eq hks, if_neg hab.ne,
      if_pos hab]
    rw [hBs j i]
  simp only [hσa, hσb, hU] at h1 h2
  by_cases hj : Nonneg (cv Q0 ks π j) <;> by_cases hi : Nonneg (cv Q0 ks π i) <;>
    simp only [cv] at hj hi <;> simp only [hj, hi, if_true, if_false] at h1 h2
  · have := h1 trivial; omega
  · exact ⟨hj, hi⟩
  · have := h2 trivial trivial; omega
  · have := h1 trivial; omega

/-- In a seed order a cut arrow `i → j` (`j` before `i`) has a nonnegative head `c_j` and a tail
`c_i` that is not nonnegative [P10, Sufficiency]. -/
lemma cut (h : SeedGram Q0 ks π B o) {i j : Fin n} (hij : 0 < B i j) (hlt : opos o j < opos o i) :
    Nonneg (cv Q0 ks π j) ∧ ¬ Nonneg (cv Q0 ks π i) := by
  have hB := h.skew
  obtain ⟨ρ, hρ, hcut⟩ := exists_sigma h.1 h.2.1 h.2.2.1
  have hs : SameOr B o ρ := sameOr_of_vgram hB fun a b => by rw [← h.2.2.2, ← hρ.2.2.2]
  have hji : B j i ≠ 0 := by rw [hB i j]; omega
  exact hcut i j hij ((hs j i hji).1 hlt)

/-- **[NT, Thm 5.2]** (linear properness): seed orders are linearly proper. -/
theorem linProper (h : SeedGram Q0 ks π B o) : LinProper B o := by
  have hB := h.skew
  refine (linProper_iff_not_cut_cut hB h.inLambda).2 fun x y z hxy hyz hc => ?_
  have h1 := h.cut hxy (cutDeg_eq_one_iff.1 hc.1)
  have h2 := h.cut hyz (cutDeg_eq_one_iff.1 hc.2)
  exact h2.2 h1.1

lemma lw (h : SeedGram Q0 ks π B o) {o' : Equiv.Perm (Fin n)} (he : LWEquiv B o o') :
    SeedGram Q0 ks π B o' := by
  have hB := h.skew
  refine ⟨h.1, h.2.1, h.2.2.1, fun i j => ?_⟩
  rw [h.2.2.2, vgram_congr ((lwEquiv_iff_sameOr hB).1 he)]

lemma mutateSeq_step (h : SeedGram Q0 ks π B o) (k : Fin n) :
    mutateSeq (ks ++ [π.symm k]) Q0 = relabel π (mutate k B) := by
  rw [mutateSeq_append, h.2.2.1, mutateSeq_cons, mutateSeq_nil, ← relabel_mutate,
    Equiv.apply_symm_apply]

lemma cv_plus (h : SeedGram Q0 ks π B o) {k : Fin n} (hc : Nonneg (cv Q0 ks π k)) :
    cv Q0 (ks ++ [π.symm k]) π = cplus B (cv Q0 ks π) k := by
  funext j
  simp only [cv, seedOf_append_singleton]
  by_cases hj : j = k
  · subst hj; rw [cvec_mutate_self, cplus_self]; rfl
  · have hj' : π.symm j ≠ π.symm k := fun e => hj (π.symm.injective e)
    rw [(cvec_mutate_ne hj').1 hc, cplus_ne B _ hj, h.seedB]; rfl

lemma cv_minus (h : SeedGram Q0 ks π B o) {k : Fin n} (hc : Nonpos (cv Q0 ks π k)) :
    cv Q0 (ks ++ [π.symm k]) π = cminus B (cv Q0 ks π) k := by
  funext j
  simp only [cv, seedOf_append_singleton]
  by_cases hj : j = k
  · subst hj; rw [cvec_mutate_self, cminus_self]; rfl
  · have hj' : π.symm j ≠ π.symm k := fun e => hj (π.symm.injective e)
    rw [(cvec_mutate_ne hj').2 hc, cminus_ne B _ hj, h.seedB]; rfl

/-- **[NT, Thm 5.2]** (propagation, positive `c_k`): `μ_k^+` carries a seed order to a seed order of
the mutated seed. -/
theorem plus (h : SeedGram Q0 ks π B o) {k : Fin n} (hc : Nonneg (cv Q0 ks π k))
    (hk : PlusAt B o k) : SeedGram Q0 (ks ++ [π.symm k]) π (mutate k B) (mutPlus B o k) := by
  refine ⟨h.1, h.2.1, h.mutateSeq_step k, fun i j => ?_⟩
  rw [h.cv_plus hc]
  exact gram_plus h.skew hk h.2.2.2 i j

/-- **[NT, Thm 5.2]** (propagation, negative `c_k`): `μ_k^-` carries a seed order to a seed order of
the mutated seed. -/
theorem minus (h : SeedGram Q0 ks π B o) {k : Fin n} (hc : Nonpos (cv Q0 ks π k))
    (hk : MinusAt B o k) : SeedGram Q0 (ks ++ [π.symm k]) π (mutate k B) (mutMinus B o k) := by
  refine ⟨h.1, h.2.1, h.mutateSeq_step k, fun i j => ?_⟩
  rw [h.cv_minus hc]
  exact gram_minus h.skew hk h.2.2.2 i j

/-- At a vertex with nonnegative `c`-vector the plus move is available after linear wiggles. -/
lemma exists_plusAt (h : SeedGram Q0 ks π B o) {k : Fin n} (hc : Nonneg (cv Q0 ks π k)) :
    ∃ o1, LWEquiv B o o1 ∧ PlusAt B o1 k := by
  have hB := h.skew
  obtain ⟨o1, he, hp | hm⟩ := (linProper_iff hB o).1 h.linProper k
  · exact ⟨o1, he, hp⟩
  refine ⟨o1, he, IsLinProperAt.plusAt ⟨fun u hu => (hm u hu).1, fun v hv => ?_⟩⟩
  have := opos_injective' o1 (ne_of_pos hB hv)
  by_contra hc'
  exact ((h.lw he).cut hv (by omega)).2 hc

/-- At a vertex whose `c`-vector is not nonnegative the minus move is available after linear
wiggles. -/
lemma exists_minusAt (h : SeedGram Q0 ks π B o) {k : Fin n} (hc : ¬ Nonneg (cv Q0 ks π k)) :
    ∃ o1, LWEquiv B o o1 ∧ MinusAt B o1 k := by
  have hB := h.skew
  obtain ⟨o1, he, hp | hm⟩ := (linProper_iff hB o).1 h.linProper k
  · refine ⟨o1, he, IsLinProperAt.minusAt ⟨fun u hu => ?_, fun v hv => (hp v hv).1⟩⟩
    have := opos_injective' o1 (ne_of_pos hB hu)
    by_contra hc'
    exact hc ((h.lw he).cut hu (by omega)).1
  · exact ⟨o1, he, hm⟩

/-- **[NT, Thm 5.2]** (propagation): every mutation can be performed properly from a seed order,
with the sign of `c_k`, ending in a seed order of the mutated seed. -/
theorem step (h : SeedGram Q0 ks π B o) (k : Fin n) :
    ∃ o', LRun B o [k] o' ∧ SeedGram Q0 (ks ++ [π.symm k]) π (mutate k B) o' := by
  by_cases hc : Nonneg (cv Q0 ks π k)
  · obtain ⟨o1, he, hp⟩ := h.exists_plusAt hc
    exact ⟨_, .cons he (.plus hp) (.nil (LWEquiv.refl _ _)), (h.lw he).plus hc hp⟩
  · have hc' : Nonpos (cv Q0 ks π k) :=
      (cvec_signCoherent h.1 h.2.1 ks (π.symm k)).resolve_left hc
    obtain ⟨o1, he, hm⟩ := h.exists_minusAt hc
    exact ⟨_, .cons he (.minus hm) (.nil (LWEquiv.refl _ _)), (h.lw he).minus hc' hm⟩

/-- **Seed orders of one seed form one linear wiggle class.** -/
lemma lwEquiv (h : SeedGram Q0 ks π B o) {o' : Equiv.Perm (Fin n)} (h' : SeedGram Q0 ks π B o') :
    LWEquiv B o o' :=
  (lwEquiv_iff_vgram h.skew).2 fun i j => by rw [← h.2.2.2, ← h'.2.2.2]

end SeedGram

/-! ### Seed orders are totally linearly proper; NT Thm 5.1 -/

/-- Seed orders form a strategy: they are linearly proper and every mutation leads properly to a
seed order. -/
theorem isStrategy_seedOrd : IsStrategy (SeedOrd (n := n)) := by
  rintro B o ⟨Q0, ks, π, h⟩
  refine ⟨h.linProper, fun k => ?_⟩
  obtain ⟨o', hr, h'⟩ := h.step k
  exact ⟨o', hr, ⟨Q0, _, π, h'⟩⟩

/-- **Seed orders are online TLP** [NT, §5], [P10, Sufficiency]. -/
theorem SeedOrd.tlpOnline {B : Mat n} {o : Equiv.Perm (Fin n)} (h : SeedOrd B o) :
    TLPOnline B o := ⟨SeedOrd, isStrategy_seedOrd, h⟩

/-- **Seed orders are TLP.** -/
theorem SeedOrd.tlp {B : Mat n} {o : Equiv.Perm (Fin n)} (h : SeedOrd B o) : TLP B o :=
  h.tlpOnline.tlp

/-- A mutation-acyclic matrix has a seed order. -/
theorem exists_seedOrd {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) :
    ∃ o, SeedOrd B o := by
  obtain ⟨Q0, ks, π, hQ, hup, hks, -⟩ := exists_acyclic_seed hB hMA
  obtain ⟨ρ, hρ, -⟩ := SeedGram.exists_sigma hQ hup hks
  exact ⟨ρ, Q0, ks, π, hρ⟩

/-- **[NT, Thm 5.1]** (skew-symmetric case): every mutation-acyclic skew-symmetric matrix has a
linear order that is totally linearly proper; the signs can even be chosen online. -/
theorem exists_tlpOnline_of_mutationAcyclic {B : Mat n} (hB : IsSkew B)
    (hMA : MutationAcyclic B) : ∃ o, TLPOnline B o := by
  obtain ⟨o, h⟩ := exists_seedOrd hB hMA
  exact ⟨o, h.tlpOnline⟩

/-- **[NT, Thm 5.1]** (skew-symmetric case): every mutation-acyclic skew-symmetric matrix `B` has a
linear order `≺` such that `(B, ≺)` is totally linearly proper. -/
theorem exists_tlp_of_mutationAcyclic {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) :
    ∃ o, TLP B o := by
  obtain ⟨o, h⟩ := exists_seedOrd hB hMA
  exact ⟨o, h.tlp⟩

/-! ### Upper labelled initial matrix: the seed orders of `seedOf B0 ks` -/

/-- `o` is a seed order of the seed `seedOf B0 ks` [NT, Thm 5.2], [ST]: the Gram matrix of the
`c`-vectors in the order `o` for the Euler form `χ = companion B0` is the upper unitriangular
companion `U(B^t, o)` of the seed's exchange matrix (the hypothesis of `thmP`, property (a) of
`seedOrder`). -/
def IsGramOrder (B0 : Mat n) (ks : List (Fin n)) (o : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b, bil (companion B0) ((seedOf B0 ks).cvec (o a)) ((seedOf B0 ks).cvec (o b)) =
    companionAt (seedOf B0 ks).B o a b

lemma seedGram_one_iff {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (o : Equiv.Perm (Fin n)) :
    SeedGram B0 ks 1 (mutateSeq ks B0) o ↔ IsGramOrder B0 ks o := by
  have hks : mutateSeq ks B0 = relabel 1 (mutateSeq ks B0) := (relabel_one _).symm
  have e : o.trans (1 : Equiv.Perm (Fin n)).symm = o := by ext a; simp
  have := SeedGram.gram_translate hks o
  rw [e] at this
  unfold IsGramOrder SeedGram
  rw [this]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hskew, hup, hks, h⟩⟩

variable {B0 : Mat n} {ks : List (Fin n)} {o : Equiv.Perm (Fin n)}

/-- **[NT, Thm 5.2]** (linear properness): every seed order of a seed of an upper labelled acyclic
`B0` is linearly proper for the seed's exchange matrix. -/
theorem isGramOrder_linProper (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (h : IsGramOrder B0 ks o) : LinProper (mutateSeq ks B0) o :=
  ((seedGram_one_iff hskew hup ks o).2 h).linProper

/-- The seed orders of one seed form one linear wiggle class. -/
theorem isGramOrder_lwEquiv_iff (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (h : IsGramOrder B0 ks o) (o' : Equiv.Perm (Fin n)) :
    IsGramOrder B0 ks o' ↔ LWEquiv (mutateSeq ks B0) o o' := by
  have hS := (seedGram_one_iff hskew hup ks o).2 h
  constructor
  · intro h'; exact hS.lwEquiv ((seedGram_one_iff hskew hup ks o').2 h')
  · intro he; exact (seedGram_one_iff hskew hup ks o').1 (hS.lw he)

lemma seedGram_one_step {k : Fin n} {o' : Equiv.Perm (Fin n)}
    (h : SeedGram B0 (ks ++ [(1 : Equiv.Perm (Fin n)).symm k]) 1 (mutate k (mutateSeq ks B0)) o') :
    SeedGram B0 (ks ++ [k]) 1 (mutateSeq (ks ++ [k]) B0) o' := by
  have e2 : mutate k (mutateSeq ks B0) = mutateSeq (ks ++ [k]) B0 := by rw [mutateSeq_append]; rfl
  rw [e2] at h
  exact h

/-- **[NT, Thm 5.2]** (propagation, positive `c_k`): if `c_k ≥ 0`, the plus move at `k` is
available after linear wiggles, and every plus move at `k` from the class of a seed order gives a
seed order of the mutated seed. -/
theorem isGramOrder_plus (hskew : IsSkew B0) (hup : UpperLabelled B0) (h : IsGramOrder B0 ks o)
    {k : Fin n} (hc : Nonneg ((seedOf B0 ks).cvec k)) :
    (∃ o1, LWEquiv (mutateSeq ks B0) o o1 ∧ PlusAt (mutateSeq ks B0) o1 k) ∧
      ∀ o1, LWEquiv (mutateSeq ks B0) o o1 → PlusAt (mutateSeq ks B0) o1 k →
        IsGramOrder B0 (ks ++ [k]) (mutPlus (mutateSeq ks B0) o1 k) := by
  have hS := (seedGram_one_iff hskew hup ks o).2 h
  refine ⟨hS.exists_plusAt hc, fun o1 he hp => ?_⟩
  exact (seedGram_one_iff hskew hup _ _).1 (seedGram_one_step ((hS.lw he).plus hc hp))

/-- **[NT, Thm 5.2]** (propagation, negative `c_k`): if `c_k ≤ 0`, the minus move at `k` is
available after linear wiggles, and every minus move at `k` from the class of a seed order gives a
seed order of the mutated seed. -/
theorem isGramOrder_minus (hskew : IsSkew B0) (hup : UpperLabelled B0) (h : IsGramOrder B0 ks o)
    {k : Fin n} (hc : Nonpos ((seedOf B0 ks).cvec k)) :
    (∃ o1, LWEquiv (mutateSeq ks B0) o o1 ∧ MinusAt (mutateSeq ks B0) o1 k) ∧
      ∀ o1, LWEquiv (mutateSeq ks B0) o o1 → MinusAt (mutateSeq ks B0) o1 k →
        IsGramOrder B0 (ks ++ [k]) (mutMinus (mutateSeq ks B0) o1 k) := by
  have hS := (seedGram_one_iff hskew hup ks o).2 h
  refine ⟨?_, fun o1 he hm => ?_⟩
  · by_cases hc' : Nonneg ((seedOf B0 ks).cvec k)
    · -- `c_k = 0` is impossible: `χ(c_k, c_k) = 1`
      exfalso
      have h0 : (seedOf B0 ks).cvec k = 0 := funext fun i => le_antisymm (hc i) (hc' i)
      have := hS.2.2.2 k k
      rw [vgram_self] at this
      change bil (companion B0) ((seedOf B0 ks).cvec k) ((seedOf B0 ks).cvec k) = 1 at this
      rw [h0] at this
      simp [bil] at this
    · exact hS.exists_minusAt hc'
  · exact (seedGram_one_iff hskew hup _ _).1 (seedGram_one_step ((hS.lw he).minus hc hm))

/-- **[NT, Thm 5.2]** For every seed of an upper labelled acyclic `B0` there is a seed order: the
`c`-vectors in the order `o` have upper unitriangular Gram matrix `U(B^t, o)` for the Euler form,
the nonnegative ones come first, and `(B^t, o)` is linearly proper. -/
theorem nt_thm_5_2 (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ o, IsGramOrder B0 ks o ∧
      (∀ a b, a < b → ¬ (Nonpos ((seedOf B0 ks).cvec (o a)) ∧ Nonneg ((seedOf B0 ks).cvec (o b)))) ∧
      LinProper (mutateSeq ks B0) o := by
  obtain ⟨σ, hσ, -, -, hpos, -⟩ := seedOrder hskew hup ks
  exact ⟨σ, hσ, hpos, isGramOrder_linProper hskew hup hσ⟩

/-- **Seed orders are (online) TLP** [P10, Sufficiency]. -/
theorem isGramOrder_tlpOnline (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (h : IsGramOrder B0 ks o) : TLPOnline (mutateSeq ks B0) o :=
  SeedOrd.tlpOnline ⟨B0, ks, 1, (seedGram_one_iff hskew hup ks o).2 h⟩

/-- **Seed orders are TLP**: every seed of an upper labelled acyclic `B0` has a seed order, and every
seed order is online TLP (hence TLP). -/
theorem seedOrder_tlp (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ o, IsGramOrder B0 ks o ∧ TLPOnline (mutateSeq ks B0) o ∧ TLP (mutateSeq ks B0) o := by
  obtain ⟨σ, hσ, -⟩ := seedOrder hskew hup ks
  have h := isGramOrder_tlpOnline hskew hup hσ
  exact ⟨σ, hσ, h, h.tlp⟩

end QuiverMutation.TLP
