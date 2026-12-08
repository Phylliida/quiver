import QuiverMutation.GIUp.GadgetRed
import QuiverMutation.GIUp.Queries2
import QuiverMutation.GIUp.Lower

/-!
# Mutation equivalence with a mutation-acyclic side is polynomial-time equivalent to graph isomorphism

PAPER-DRAFT (`docs/mutation-equivalence/PAPER-DRAFT.md`), main theorem, both directions in the cost model of
`DecideCost.lean` (unit-cost steps, ticks next to computations; oracle calls logged with their inputs):

* **Upper bound** (`meq_le_GI`): `meqViaGI gi` decides "`B` mutation-acyclic and `B ~ B'`" for skew `B, B'` with a
  GI oracle `gi` (graphs as adjacency matrices, `SimpleGraph` isomorphism); at most `(n + s + 3)^275` steps outside
  the oracle, at most `n²` oracle calls, each on two adjacency matrices of size at most `(n + s + 3)^22`
  (`s` the bit size of the largest entry).
* **GI → GI with minimum degree ≥ 3** (`GI_le_GI3`): `join4` (four universal vertices), `48 (p + 4)²` steps.
* **Lower bound** (`GI_le_meq`): `giToMeq` maps graphs `G, H` on `Fin p` to skew `B, B'` on at most
  `p + 4 + (p + 4)²` vertices with entries `≤ 3`, `B` acyclic, and `G ≅ H ↔ B ~ B'`; at most `(p + 5)^9` steps.
-/

namespace QuiverMutation

namespace GIUp

open Matrix OCosted

/-! ### Costed reductions on the graph side -/

variable {p : ℕ}

/-- `join4` with steps: `4` rounds, each writing an adjacency matrix of size `≤ p + 4` (`≤ 6` steps per entry:
decoding both indices, the comparison with the last index, two reads). -/
def join4C (A : Mat p) : Costed (Mat (p + 1 + 1 + 1 + 1)) := ⟨join4 A, 24 * (p + 4) * (p + 4)⟩

/-- The steps of `giToMeq`: `join4` twice; the two edge lists (`2 q²` pair tests, `q = p + 4`); the two quivers
(`N² (N + 6)` each, `N ≤ p + 4 + q²`: decoding both indices, the lookup of the edge in the list, a comparison). -/
def cLow (p : ℕ) : ℕ :=
  48 * (p + 4) * (p + 4) + 4 * (p + 4) * (p + 4) +
    2 * ((p + 4 + (p + 4) * (p + 4)) * (p + 4 + (p + 4) * (p + 4)) * (p + 4 + (p + 4) * (p + 4) + 6))

/-- **The lower-bound reduction, with steps.** -/
def giToMeqC (A A' : Mat p) : Costed (Σ n, Mat n × Mat n) := ⟨giToMeq A A', cLow p⟩

lemma cLow_le (p : ℕ) : cLow p ≤ (p + 5) ^ 9 := by
  unfold cLow
  have hN : p + 4 + (p + 4) * (p + 4) ≤ (p + 5) * (p + 5) := by nlinarith
  have h1 : (p + 4 + (p + 4) * (p + 4)) * (p + 4 + (p + 4) * (p + 4)) ≤ (p + 5) * (p + 5) * ((p + 5) * (p + 5)) :=
    Nat.mul_le_mul hN hN
  have h2 : p + 4 + (p + 4) * (p + 4) + 6 ≤ 2 * ((p + 5) * (p + 5)) := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : (p + 4) * (p + 4) ≤ (p + 5) * (p + 5) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : (p + 5) * (p + 5) * ((p + 5) * (p + 5)) * (2 * ((p + 5) * (p + 5))) = 2 * (p + 5) ^ 6 := by ring
  have h5 : (p + 5) * (p + 5) ≤ (p + 5) ^ 6 := by
    calc (p + 5) * (p + 5) = (p + 5) ^ 2 := by ring
      _ ≤ (p + 5) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : 56 * (p + 5) ^ 6 ≤ (p + 5) ^ 9 := by
    have : 56 ≤ (p + 5) ^ 3 := by
      calc 56 ≤ 5 ^ 3 := by norm_num
        _ ≤ (p + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc 56 * (p + 5) ^ 6 ≤ (p + 5) ^ 3 * (p + 5) ^ 6 := Nat.mul_le_mul_right _ this
      _ = (p + 5) ^ 9 := by rw [← pow_add]
  have h7 : 48 * (p + 4) * (p + 4) + 4 * (p + 4) * (p + 4) = 52 * ((p + 4) * (p + 4)) := by ring
  omega

lemma pow_mul_pow_le {Z a b c : ℕ} (hZ : 1 ≤ Z) (h : a + b ≤ c) : Z ^ a * Z ^ b ≤ Z ^ c := by
  rw [← pow_add]; exact Nat.pow_le_pow_right hZ h

/-! ### Closed-form bounds for the upper bound -/

variable {n : ℕ}

lemma gN_le_pow (m s : ℕ) : gN m s ≤ (m + s + 2) ^ 8 := by
  set t := m + s + 2
  have ht : 2 ≤ t := by omega
  have h0 : gN m s ≤ gN t t := gN_mono (by omega) (by omega)
  have h1 : gN t t = 3 * t ^ 4 + 2 * t ^ 3 + 7 * t ^ 2 + 4 * t := by unfold gN; ring
  have a1 : t ≤ t ^ 4 := Nat.le_self_pow (by norm_num) t
  have a2 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a3 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a4 : 16 ≤ t ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
  have a5 : 16 * t ^ 4 ≤ t ^ 8 := by
    calc 16 * t ^ 4 ≤ t ^ 4 * t ^ 4 := Nat.mul_le_mul_right _ a4
      _ = t ^ 8 := by ring
  omega

set_option exponentiation.threshold 300 in
/-- **The cost with a GI oracle**, closed form. -/
theorem meqViaGI_cost (gi : (m : ℕ) → Mat m → Mat m → Bool) {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') :
    (meqViaGI gi B B').cost ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 275 := by
  set s0 := Nat.size (max (maxAbs B) (maxAbs B'))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = n + s0 + 3 := ⟨_, rfl⟩
  rw [← hZ]
  have hZ3 : 3 ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  set S := sB n B B' + 2
  have hS : S ≤ Z ^ 2 := by
    show (n + 1) * (s0 + 2) + 2 ≤ Z ^ 2
    rw [hZ]; nlinarith
  -- the gadget size
  have hG : gN n S ≤ Z ^ 22 := by
    have h1 := gN_le_pow n S
    have h2 : n + S + 2 ≤ 2 * Z ^ 2 := by
      have : n + 2 ≤ Z ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Z)
      omega
    have h3 : (n + S + 2) ^ 8 ≤ (2 * Z ^ 2) ^ 8 := Nat.pow_le_pow_left h2 8
    have h4 : (2 * Z ^ 2) ^ 8 = 256 * Z ^ 16 := by rw [mul_pow, ← pow_mul]; norm_num
    have h5 : 256 ≤ Z ^ 6 := by
      calc 256 ≤ 3 ^ 6 := by norm_num
        _ ≤ Z ^ 6 := Nat.pow_le_pow_left hZ3 6
    have h6 : 256 * Z ^ 16 ≤ Z ^ 22 := by
      calc 256 * Z ^ 16 ≤ Z ^ 6 * Z ^ 16 := Nat.mul_le_mul_right _ h5
        _ = Z ^ 22 := by rw [← pow_add]
    omega
  -- one GI query
  have hq : cGad n S + 2 * gN n S * gN n S ≤ Z ^ 69 := by
    unfold cGad
    set N := gN n S
    have a2 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have a4 : Z ^ 4 ≤ Z ^ 22 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have a9 : 9 * Z ^ 2 ≤ Z ^ 4 := by
      have : 9 ≤ Z ^ 2 := by nlinarith
      calc 9 * Z ^ 2 ≤ Z ^ 2 * Z ^ 2 := Nat.mul_le_mul_right _ this
        _ = Z ^ 4 := by rw [← pow_add]
    have e1 : 4 * n * n * (S + 2) ≤ 4 * Z * Z * (Z ^ 2 + 2) := by gcongr <;> omega
    have e1' : 4 * Z * Z * (Z ^ 2 + 2) = 4 * Z ^ 4 + 8 * Z ^ 2 := by ring
    have e2 : N + 4 * S + 20 ≤ 3 * Z ^ 22 := by omega
    have e3 : N * N * (N + 4 * S + 20) ≤ Z ^ 22 * Z ^ 22 * (3 * Z ^ 22) := by gcongr
    have e4 : 2 * N * N ≤ 2 * (Z ^ 22 * Z ^ 22) := by
      have := Nat.mul_le_mul hG hG
      rw [mul_assoc]; omega
    have f1 : Z ^ 22 * Z ^ 22 ≤ Z ^ 66 := pow_mul_pow_le hZ1 (by norm_num)
    have f2 : Z ^ 22 * Z ^ 22 * (3 * Z ^ 22) ≤ 3 * Z ^ 66 := by
      have : Z ^ 22 * Z ^ 22 * (3 * Z ^ 22) = 3 * (Z ^ 22 * Z ^ 22 * Z ^ 22) := by ring
      rw [this]
      have : Z ^ 22 * Z ^ 22 * Z ^ 22 ≤ Z ^ 66 := by
        rw [← pow_add, ← pow_add]
      omega
    have f3 : Z ^ 4 ≤ Z ^ 66 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have f4 : 27 * Z ^ 66 ≤ Z ^ 69 := by
      have : 27 ≤ Z ^ 3 := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ Z ^ 3 := Nat.pow_le_pow_left hZ3 3
      calc 27 * Z ^ 66 ≤ Z ^ 3 * Z ^ 66 := Nat.mul_le_mul_right _ this
        _ = Z ^ 69 := by rw [← pow_add]
    omega
  -- all queries
  set C := cGad n S + 2 * gN n S * gN n S
  have hsum := List.sum_le_card_nsmul ((meqViaIso (isoOfGI gi) B B').queries.map fun q => (isoStep gi q).cost) C
    (by
      intro x hx
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, -, -, h4, h5⟩ := meqViaIso_queries_size (isoOfGI gi) hB hB' q hq'
      rw [cost_isoStep]
      have e1 : cGad q.1 (gadS q.2.1 q.2.2) ≤ cGad n S := cGad_mono h1 (gadS_le h4 h5)
      have e2 : gN q.1 (gadS q.2.1 q.2.2) ≤ gN n S := gN_mono h1 (gadS_le h4 h5)
      have e3 := Nat.mul_le_mul e2 e2
      simp only [C, mul_assoc]
      omega)
  rw [List.length_map, smul_eq_mul] at hsum
  have hlen := meqViaIso_queries_length_sq (isoOfGI gi) hB' (B := B)
  have hc : (meqViaIso (isoOfGI gi) B B').cost ≤ Z ^ 274 := by
    rw [hZ]; exact meqViaIso_cost (isoOfGI gi) B B'
  show (meqViaIso (isoOfGI gi) B B').cost + _ ≤ _
  have h1 : (meqViaIso (isoOfGI gi) B B').queries.length * C ≤ Z ^ 2 * Z ^ 69 := by
    apply Nat.mul_le_mul _ hq
    calc _ ≤ n * n := hlen
      _ ≤ Z * Z := Nat.mul_le_mul (by omega) (by omega)
      _ = Z ^ 2 := by ring
  have h2 : Z ^ 2 * Z ^ 69 ≤ Z ^ 274 := pow_mul_pow_le hZ1 (by norm_num)
  have h3 : 2 * Z ^ 274 ≤ Z ^ 275 := by
    calc 2 * Z ^ 274 ≤ Z * Z ^ 274 := Nat.mul_le_mul_right _ (by omega)
      _ = Z ^ 275 := by rw [← pow_succ']
  omega

/-- **GI queries of `meqViaGI`**: at most `n²`, each a pair of adjacency matrices on at most `(n + s + 3)^22`
vertices. -/
theorem meqViaGI_queries (gi : (m : ℕ) → Mat m → Mat m → Bool) {B B' : Mat n} (hB : IsSkew B)
    (hB' : IsSkew B') :
    (meqViaGI gi B B').queries.length ≤ n * n ∧
      ∀ g ∈ (meqViaGI gi B B').queries, g.1 ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 22 ∧
        IsAdjMat g.2.1 ∧ IsAdjMat g.2.2 := by
  refine ⟨by rw [queries_meqViaGI_length]; exact meqViaIso_queries_length_sq _ hB', fun g hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := meqViaGI_queries_size gi hB hB' g hg
  refine ⟨h1.trans ?_, h2, h3⟩
  set s0 := Nat.size (max (maxAbs B) (maxAbs B'))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = n + s0 + 3 := ⟨_, rfl⟩
  rw [← hZ]
  have hZ3 : 3 ≤ Z := by omega
  have hS : sB n B B' + 2 ≤ Z ^ 2 := by
    show (n + 1) * (s0 + 2) + 2 ≤ Z ^ 2
    rw [hZ]; nlinarith
  have h4 := gN_le_pow n (sB n B B' + 2)
  have h5 : n + (sB n B B' + 2) + 2 ≤ 2 * Z ^ 2 := by
    have : n + 2 ≤ Z ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Z)
    omega
  have h6 : (n + (sB n B B' + 2) + 2) ^ 8 ≤ (2 * Z ^ 2) ^ 8 := Nat.pow_le_pow_left h5 8
  have h7 : (2 * Z ^ 2) ^ 8 = 256 * Z ^ 16 := by rw [mul_pow, ← pow_mul]; norm_num
  have h8 : 256 * Z ^ 16 ≤ Z ^ 22 := by
    have : 256 ≤ Z ^ 6 := by
      calc 256 ≤ 3 ^ 6 := by norm_num
        _ ≤ Z ^ 6 := Nat.pow_le_pow_left hZ3 6
    calc 256 * Z ^ 16 ≤ Z ^ 6 * Z ^ 16 := Nat.mul_le_mul_right _ this
      _ = Z ^ 22 := by rw [← pow_add]
  omega

/-! ### The three reductions -/

/-- **Upper bound: mutation equivalence (one side mutation-acyclic) reduces to graph isomorphism**
(PAPER-DRAFT, main theorem, upper bound). -/
theorem meq_le_GI {gi : (m : ℕ) → Mat m → Mat m → Bool} (hgi : GIOracle gi) {B B' : Mat n}
    (hB : IsSkew B) (hB' : IsSkew B') :
    ((meqViaGI gi B B').val = true ↔ MutationAcyclic B ∧ MutEquiv B B') ∧
      (meqViaGI gi B B').cost ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 275 ∧
      (meqViaGI gi B B').queries.length ≤ n ^ 2 ∧
      ∀ g ∈ (meqViaGI gi B B').queries, g.1 ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 22 ∧
        IsAdjMat g.2.1 ∧ IsAdjMat g.2.2 :=
  ⟨meqViaGI_iff hgi hB hB', meqViaGI_cost gi hB hB',
    (meqViaGI_queries gi hB hB').1.trans (le_of_eq (by ring)), (meqViaGI_queries gi hB hB').2⟩

/-- **Graph isomorphism reduces to graph isomorphism with minimum degree ≥ 3** (four universal vertices). -/
theorem GI_le_GI3 (A A' : Mat p) :
    (Nonempty (sgOf A ≃g sgOf A') ↔ Nonempty (sgOf (join4C A).val ≃g sgOf (join4C A').val)) ∧
      IsAdjMat (join4C A).val ∧ IsAdjMat (join4C A').val ∧
      (∀ x, 3 ≤ (sgOf (join4C A).val).degree x) ∧ (∀ x, 3 ≤ (sgOf (join4C A').val).degree x) ∧
      (join4C A).cost + (join4C A').cost ≤ 48 * (p + 4) * (p + 4) :=
  ⟨join4_iff A A', isAdjMat_join4 A, isAdjMat_join4 A', three_le_degree_join4 A, three_le_degree_join4 A',
    by simp only [join4C]; ring_nf; omega⟩

/-- **Lower bound: graph isomorphism reduces to mutation equivalence with an acyclic side**
(PAPER-DRAFT, "Lower bound (GI-hardness)"). -/
theorem GI_le_meq (A A' : Mat p) :
    (Nonempty (sgOf A ≃g sgOf A') ↔ MutEquiv (giToMeqC A A').val.2.1 (giToMeqC A A').val.2.2) ∧
      IsSkew (giToMeqC A A').val.2.1 ∧ IsSkew (giToMeqC A A').val.2.2 ∧
      IsAcyclic (giToMeqC A A').val.2.1 ∧
      (giToMeqC A A').val.1 ≤ p + 4 + (p + 4) * (p + 4) ∧
      (∀ i j, |(giToMeqC A A').val.2.1 i j| ≤ 3) ∧ (∀ i j, |(giToMeqC A A').val.2.2 i j| ≤ 3) ∧
      (giToMeqC A A').cost ≤ (p + 5) ^ 9 :=
  ⟨giToMeq_iff A A', (giToMeq_skew A A').1, (giToMeq_skew A A').2, giToMeq_fst_acyclic A A',
    giToMeq_size A A', (giToMeq_abs A A').1, (giToMeq_abs A A').2, cLow_le p⟩

end GIUp

end QuiverMutation
