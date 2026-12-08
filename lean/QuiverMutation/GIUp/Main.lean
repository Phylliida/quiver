import QuiverMutation.GIUp.Reps
import QuiverMutation.GIUp.Comps
import QuiverMutation.GIUp.Test

/-!
# Mutation equivalence of mutation-acyclic quivers reduces to graph isomorphism

PAPER-DRAFT (`docs/mutation-equivalence/PAPER-DRAFT.md`), main theorem, upper bound: deciding `MutEquiv B B'` for
skew `B, B'` with `B` mutation-acyclic is polynomial-time reducible to isomorphism of weighted quivers.

**The reduction** `meqViaIso iso B B'` (oracle `iso` for isomorphism of skew integer matrices up to relabelling):
1. run the polynomial decider `decidePoly` on `B` and on `B'`; if either is not mutation-acyclic, answer NO;
2. compute the roots of the components of `B` and `B'` (`rootsC`), and for each component an acyclic quiver of its
   mutation class with the connected-case decider (`connRepO`, `repsC`);
3. match the components greedily (`greedyO`), comparing two components with `testT`: rooted canonical forms
   (`canonC`, the push-down normal form of the reflection class with a given vertex as only source) compared by the oracle.

**Results** (`s` = bit size of the largest entry of `B` and `B'`, `N = n + s + 3`):
* `meqViaIso_iff`: answer YES iff `B` is mutation-acyclic and `B ~ B'`. So for mutation-acyclic `B` it decides
  `MutEquiv B B'` (`meqViaIso_iff_of_mutationAcyclic`), and it answers NO if `B'` is not mutation-acyclic
  (`meqViaIso_of_not_mutationAcyclic`).
* `meqViaIso_cost`: at most `N^274` steps outside the oracle (cost model of `DecideCost.lean`).
* `meqViaIso_queries_length`: at most `n³` oracle calls.
* `meqViaIso_queries_size`: every query is a pair of skew matrices of size `≤ n` whose entries have bit size
  `≤ (n + 1)(s + 2)`.
-/

namespace QuiverMutation

namespace GIUp

open Matrix Costed OCosted

variable {n : ℕ}

/-! ### The procedure -/

/-- The roots, with steps: per vertex its component (`(n + 2)⁴` steps, as in `decideCompC`) and the test that it is
the least vertex of its component (`n`). -/
def rootsC (B : Mat n) : Costed (List (Fin n)) := ⟨roots B, n * ((n + 2) ^ 4 + n)⟩

/-- The acyclic quiver found for the component of `r` (the block itself if none was found, which does not happen
for mutation-acyclic inputs). -/
def repOf (B : Mat n) (r : Fin n) : Σ m, Mat m :=
  match (connRepO (blk B r).2).val with
  | some Q => ⟨(blk B r).1, Q⟩
  | none => blk B r

/-- The representatives of the listed components, with steps: per component the extraction of its block (`n²`)
and the connected-case decider. -/
def repsC (B : Mat n) (rs : List (Fin n)) : Costed (Fin n → Σ m, Mat m) :=
  ⟨repOf B, (rs.map fun r => n * n + (connRepO (blk B r).2).cost).sum⟩

/-- **The reduction of mutation equivalence to quiver isomorphism.** -/
def meqViaIso (iso : (m : ℕ) → Mat m → Mat m → Bool) (B B' : Mat n) : OCosted Bool :=
  liftC (decidePoly B) >>= fun a =>
  liftC (decidePoly B') >>= fun b =>
  if a && b then
    liftC (rootsC B) >>= fun rs =>
    liftC (rootsC B') >>= fun rs' =>
    liftC (repsC B rs) >>= fun R =>
    liftC (repsC B' rs') >>= fun R' =>
    greedyO (fun r r' => testT iso (R r) (R' r')) rs rs'
  else pure false

/-! ### Representatives -/

lemma repOf_fst (B : Mat n) (r : Fin n) : (repOf B r).1 = (blk B r).1 := by
  unfold repOf; split <;> rfl

lemma blk_fst_le (B : Mat n) (r : Fin n) : (blk B r).1 ≤ n := by
  show (Comp.vlist (Comp.closure B r)).length ≤ n
  rw [Comp.length_vlist]; simpa using Finset.card_le_univ (Comp.closure B r)

lemma wT_mono {m n β β' : ℕ} (hm : m ≤ n) (hβ : β ≤ β') : wT m β ≤ wT n β' := by
  unfold wT
  have h1 : (1 + β) ^ m ≤ (1 + β') ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 := Nat.mul_le_mul hm h1
  omega

/-- **The representatives**: acyclic, connected, skew, in the class of the block, entries bounded. -/
theorem repOf_spec {B : Mat n} (hB : IsSkew B) (hma : MutationAcyclic B) (r : Fin n) :
    IsSkew (repOf B r).2 ∧ IsAcyclic (repOf B r).2 ∧ IsConnected (repOf B r).2 ∧ HME (blk B r) (repOf B r) ∧
      ∀ i j, |(repOf B r).2 i j| ≤ (max (wT n (maxAbs B)) 2 : ℕ) := by
  have hk : IsSkew (blk B r).2 := Comp.subM_skew hB _
  have hc : IsConnected (blk B r).2 := Comp.isConnected_subM_closure hB r
  have hm : MutationAcyclic (blk B r).2 := Comp.mutationAcyclic_subM hB (Comp.closed_closure hB r) hma
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.1 (connRepO_isSome hk hc hm)
  have hrep : repOf B r = ⟨(blk B r).1, Q⟩ := by unfold repOf; rw [hQ]
  rw [hrep]
  obtain ⟨hQs, hQa, hBQ⟩ := connRepO_sound hk hQ
  have hQc : IsConnected Q := by
    obtain ⟨ks, π, h⟩ := hBQ
    exact isConnected_of_mutateSeq_eq hc h
  refine ⟨hQs, hQa, hQc, (hme_iff_mutEquiv _ _).2 hBQ, ?_⟩
  · intro i j
    have hb := abs_le_of_acyclic_rep hk hc (fun i j => abs_le_maxAbs _ i j) hQa hBQ i j
    refine hb.trans ?_
    have : wT (blk B r).1 (maxAbs (blk B r).2) ≤ wT n (maxAbs B) :=
      wT_mono (blk_fst_le B r) (Comp.maxAbs_subM_le B _)
    exact_mod_cast (max_le_max this le_rfl)

lemma mutationAcyclic_of_mutEquiv {B B' : Mat n} (hma : MutationAcyclic B) (h : MutEquiv B B') :
    MutationAcyclic B' := by
  obtain ⟨ls, hls⟩ := hma
  have h1 : MutEquiv (mutateSeq ls B) B' := (show MutEquiv B (mutateSeq ls B) from ⟨ls, 1, rfl⟩).symm.trans h
  obtain ⟨ks, π, hks⟩ := h1
  exact mutationAcyclic_of_mutateSeq hls ks π hks

/-! ### Correctness -/

/-- **Correctness of the reduction.** For skew `B, B'` and a correct oracle, `meqViaIso` answers YES iff `B` is
mutation-acyclic and mutation equivalent to `B'`. -/
theorem meqViaIso_iff {iso : (m : ℕ) → Mat m → Mat m → Bool} (hiso : IsoOracle iso) {B B' : Mat n}
    (hB : IsSkew B) (hB' : IsSkew B') :
    (meqViaIso iso B B').val = true ↔ MutationAcyclic B ∧ MutEquiv B B' := by
  simp only [meqViaIso, OCosted.val_bind, val_liftC]
  by_cases hab : ((decidePoly B).val && (decidePoly B').val) = true
  · rw [if_pos hab]
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hab
    have hmaB := (decidePoly_iff hB).1 ha
    have hmaB' := (decidePoly_iff hB').1 hb
    simp only [OCosted.val_bind, val_liftC]
    show (greedyO (fun r r' => testT iso (repOf B r) (repOf B' r')) (roots B) (roots B')).val = true ↔ _
    have hdi : ∀ a d b c, HME (repOf B a) (repOf B' b) → HME (repOf B a) (repOf B' c) →
        HME (repOf B d) (repOf B' b) → HME (repOf B d) (repOf B' c) :=
      fun a d b c h1 h2 h3 => h3.trans (h1.symm.trans h2)
    have ht : ∀ a ∈ roots B, ∀ b ∈ roots B',
        ((testT iso (repOf B a) (repOf B' b)).val = true ↔ HME (repOf B a) (repOf B' b)) := by
      intro a _ b _
      obtain ⟨h1, h2, h3, -, -⟩ := repOf_spec hB hmaB a
      obtain ⟨h1', h2', h3', -, -⟩ := repOf_spec hB' hmaB' b
      exact testT_iff hiso h1 h1' h2 h2' h3 h3'
    rw [greedyO_iff _ (fun r r' => HME (repOf B r) (repOf B' r')) hdi (roots B) (roots B') ht,
      and_iff_right hmaB, mutEquiv_iff_listMatch hB hB']
    have hrel : (fun r r' => HME (repOf B r) (repOf B' r')) = (fun r r' => HME (blk B r) (blk B' r')) := by
      funext r r'
      have e1 := (repOf_spec hB hmaB r).2.2.2.1
      have e2 := (repOf_spec hB' hmaB' r').2.2.2.1
      exact propext ⟨fun h => (e1.trans h).trans e2.symm, fun h => (e1.symm.trans h).trans e2⟩
    rw [hrel]
  · rw [if_neg hab]
    simp only [OCosted.val_pure, Bool.false_eq_true, false_iff, not_and]
    intro hma hme
    apply hab
    rw [Bool.and_eq_true, decidePoly_iff hB, decidePoly_iff hB']
    exact ⟨hma, mutationAcyclic_of_mutEquiv hma hme⟩

/-- **For mutation-acyclic `B`, the reduction decides mutation equivalence.** -/
theorem meqViaIso_iff_of_mutationAcyclic {iso : (m : ℕ) → Mat m → Mat m → Bool} (hiso : IsoOracle iso)
    {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') (hma : MutationAcyclic B) :
    (meqViaIso iso B B').val = true ↔ MutEquiv B B' := by
  rw [meqViaIso_iff hiso hB hB', and_iff_right hma]

/-- **If `B'` is not mutation-acyclic, the answer is NO.** -/
theorem meqViaIso_of_not_mutationAcyclic {iso : (m : ℕ) → Mat m → Mat m → Bool} (hiso : IsoOracle iso)
    {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') (hma' : ¬ MutationAcyclic B') :
    (meqViaIso iso B B').val = false := by
  by_contra h
  rw [Bool.not_eq_false, meqViaIso_iff hiso hB hB'] at h
  exact hma' (mutationAcyclic_of_mutEquiv h.1 h.2)

/-! ### Oracle calls -/

/-- **At most `n³` oracle calls.** -/
theorem meqViaIso_queries_length (iso : (m : ℕ) → Mat m → Mat m → Bool) (B B' : Mat n) :
    (meqViaIso iso B B').queries.length ≤ n * (n * n) := by
  simp only [meqViaIso, queries_bind, queries_liftC, List.nil_append, val_liftC]
  split_ifs
  · have hq := queries_greedyO_length (fun r r' => testT iso (repOf B r) (repOf B' r')) n (roots B) (roots B')
      (fun a _ b _ => (queries_testT_length iso _ _).trans (by rw [repOf_fst]; exact blk_fst_le B' b))
    have h1 : (roots B).length ≤ n := (List.length_filter_le _ _).trans (by simp)
    have h2 : (roots B').length ≤ n := (List.length_filter_le _ _).trans (by simp)
    refine (hq.trans ?_)
    show (roots B).length * ((roots B').length * n) ≤ n * (n * n)
    gcongr
  · simp

/-- The entry bound of the queries: `max (n + n (1 + β)^n) 2` for `β` the largest entry. -/
def qBound (n β : ℕ) : ℕ := max (wT n β) 2

/-- **Every oracle query** is a pair of skew-symmetric matrices of size `≤ n` with entries `≤ qBound n β`. -/
theorem meqViaIso_queries_mem (iso : (m : ℕ) → Mat m → Mat m → Bool) {B B' : Mat n} (hB : IsSkew B)
    (hB' : IsSkew B') :
    ∀ q ∈ (meqViaIso iso B B').queries, q.1 ≤ n ∧ IsSkew q.2.1 ∧ IsSkew q.2.2 ∧
      (∀ i j, |q.2.1 i j| ≤ qBound n (max (maxAbs B) (maxAbs B'))) ∧
      (∀ i j, |q.2.2 i j| ≤ qBound n (max (maxAbs B) (maxAbs B'))) := by
  intro q hq
  simp only [meqViaIso, queries_bind, queries_liftC, List.nil_append, val_liftC] at hq
  split_ifs at hq with hab
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hab
    have hmaB := (decidePoly_iff hB).1 ha
    have hmaB' := (decidePoly_iff hB').1 hb
    obtain ⟨a, -, b, -, hqab⟩ := queries_greedyO_mem _ _ _ q hq
    obtain ⟨hs, -, -, -, hbd⟩ := repOf_spec hB hmaB a
    obtain ⟨hs', -, -, -, hbd'⟩ := repOf_spec hB' hmaB' b
    set X : ℤ := ((qBound n (max (maxAbs B) (maxAbs B')) : ℕ) : ℤ)
    have hX : ((max (wT n (maxAbs B)) 2 : ℕ) : ℤ) ≤ X := by
      unfold X qBound
      exact_mod_cast max_le_max (wT_mono le_rfl (le_max_left _ _)) le_rfl
    have hX' : ((max (wT n (maxAbs B')) 2 : ℕ) : ℤ) ≤ X := by
      unfold X qBound
      exact_mod_cast max_le_max (wT_mono le_rfl (le_max_right _ _)) le_rfl
    obtain ⟨h1, h2, h3⟩ := queries_testT_mem iso hs hs' (X := X) (fun i j => (hbd i j).trans hX)
      (fun i j => (hbd' i j).trans hX') q hqab
    refine ⟨?_, ?_, ?_, h2, h3⟩
    · rw [h1, repOf_fst]; exact blk_fst_le B' b
    · -- the queries are canonical forms, hence skew
      unfold testT at hqab
      split_ifs at hqab with hsz hm
      · simp only [anyO, queries_bind, queries_liftC, queries_pure, List.nil_append, List.append_nil,
          val_liftC] at hqab
        obtain ⟨v', -, hv'⟩ := queries_findO_mem _ _ q hqab
        simp only [queries_bind, queries_liftC, queries_ask, List.nil_append, List.mem_singleton] at hv'
        subst hv'
        exact isSkew_reidx (canonC_isSkew hs _) _
      · simp at hqab
      · simp at hqab
    · unfold testT at hqab
      split_ifs at hqab with hsz hm
      · simp only [anyO, queries_bind, queries_liftC, queries_pure, List.nil_append, List.append_nil,
          val_liftC] at hqab
        obtain ⟨v', -, hv'⟩ := queries_findO_mem _ _ q hqab
        simp only [queries_bind, queries_liftC, queries_ask, List.nil_append, List.mem_singleton] at hv'
        subst hv'
        exact canonC_isSkew hs' _
      · simp at hqab
      · simp at hqab
  · simp at hq

/-- The bit size of the entry bound. -/
theorem size_qBound_le (n β : ℕ) : Nat.size (qBound n β) ≤ (n + 1) * (Nat.size β + 2) := by
  unfold qBound wT
  set s := Nat.size β with hs
  have hβ : 1 + β ≤ 2 ^ s := by
    have : β < 2 ^ s := by rw [hs]; exact Nat.lt_size_self β
    omega
  have h1 : (1 + β) ^ n ≤ 2 ^ (s * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hβ n
  have h2 : n < 2 ^ n := Nat.lt_two_pow_self
  have h3 : n * (1 + β) ^ n < 2 ^ n * 2 ^ (s * n) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (by positivity)) (Nat.mul_le_mul_left _ h1)
  have h4 : n + n * (1 + β) ^ n < 2 ^ (n + s * n + 1) := by
    have e : 2 ^ (n + s * n + 1) = 2 ^ n * 2 ^ (s * n) + 2 ^ n * 2 ^ (s * n) := by
      rw [pow_succ, pow_add]; ring
    have h5 : 2 ^ n ≤ 2 ^ n * 2 ^ (s * n) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have h6 : max (n + n * (1 + β) ^ n) 2 < 2 ^ ((n + 1) * (s + 2)) := by
    have e : n + s * n + 1 ≤ (n + 1) * (s + 2) := by nlinarith
    have h7 : 2 ^ (n + s * n + 1) ≤ 2 ^ ((n + 1) * (s + 2)) := Nat.pow_le_pow_right (by norm_num) e
    have h8 : 2 < 2 ^ ((n + 1) * (s + 2)) := by
      have : 2 ≤ (n + 1) * (s + 2) := by nlinarith
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
    exact max_lt (lt_of_lt_of_le h4 h7) h8
  exact Nat.size_le.2 h6

/-- **Query sizes**: every oracle query is on at most `n` vertices, and every entry has bit size at most
`(n + 1)(s + 2)`, `s` the bit size of the largest entry of the input. -/
theorem meqViaIso_queries_size (iso : (m : ℕ) → Mat m → Mat m → Bool) {B B' : Mat n} (hB : IsSkew B)
    (hB' : IsSkew B') :
    ∀ q ∈ (meqViaIso iso B B').queries, q.1 ≤ n ∧ IsSkew q.2.1 ∧ IsSkew q.2.2 ∧
      (∀ i j, Nat.size (q.2.1 i j).natAbs ≤ (n + 1) * (Nat.size (max (maxAbs B) (maxAbs B')) + 2)) ∧
      (∀ i j, Nat.size (q.2.2 i j).natAbs ≤ (n + 1) * (Nat.size (max (maxAbs B) (maxAbs B')) + 2)) := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := meqViaIso_queries_mem iso hB hB' q hq
  have key : ∀ x : ℤ, |x| ≤ (qBound n (max (maxAbs B) (maxAbs B')) : ℕ) →
      Nat.size x.natAbs ≤ (n + 1) * (Nat.size (max (maxAbs B) (maxAbs B')) + 2) := by
    intro x hx
    have : x.natAbs ≤ qBound n (max (maxAbs B) (maxAbs B')) := by
      rw [Int.abs_eq_natAbs] at hx; exact_mod_cast hx
    exact (Nat.size_le_size this).trans (size_qBound_le _ _)
  exact ⟨h1, h2, h3, fun i j => key _ (h4 i j), fun i j => key _ (h5 i j)⟩

end GIUp

end QuiverMutation
