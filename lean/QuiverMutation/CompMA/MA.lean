import QuiverMutation.CompMA.Prim

/-!
# Mutation-acyclicity is a primitive recursive (hence computable) predicate

Mathlib's notion: `PrimrecPred` / `ComputablePred` (partial recursive functions), on `Mat n` with the
encoding `Primcodable.finArrow` (`Tang.instPrimcodableMat`). No cost model is involved.

The decider is the exponential search `decideMA'` of `DecideExp.lean` (`decideMA'_iff`, Speyer–Thomas,
no axioms beyond the standard three), rewritten as a bounded search with explicit numeric bounds. With
`s = matSize B = Σ |b_ij|` (an upper bound for `β = maxAbs B`):

* mutation words of length `≤ Rb n s = (2s+5)^{n²} + 1` (the number of rounds of the breadth-first search
  `reach (max β 2) B`, `exists_short_seq_of_mem_reach`);
* certificates `(B⁰, r, σ)` with entries `≤ Xb n s = (n+s+2)^{5(n+3)⁴}` (`certBound'_le` and monotonicity of the
  certificate search in the box).

`mutationAcyclic_iff_maSearch`: for skew `B`, `MutationAcyclic B ↔ maSearch B`, where `maSearch B` says: some word
`l` of length `≤ Rb n s`, some `B⁰, r` with entries `≤ Xb n s` and some permutation `σ` pass
`Certificate.check` at `mutateSeq l B`. Every piece is primitive recursive (`CompMA/Prim.lean`).

* **`primrecPred_mutationAcyclic`**: `PrimrecPred fun B : Mat n => IsSkew B ∧ MutationAcyclic B`;
* **`computablePred_mutationAcyclic`**: `ComputablePred fun B : Mat n => IsSkew B ∧ MutationAcyclic B`.
-/

namespace CompMA

open QuiverMutation Tang KDesc CMatDichotomy Matrix

variable {n : ℕ}

/-! ### The breadth-first search uses short words -/

/-- Every quiver found in `j` rounds of the breadth-first search is reached by a word of length `≤ j`. -/
lemma exists_short_seq_of_mem_iter {K : ℕ} {B : Mat n} :
    ∀ j, ∀ M ∈ (bfsStep K)^[j] {B}, ∃ l : List (Fin n), l.length ≤ j ∧ mutateSeq l B = M := by
  intro j
  induction j with
  | zero =>
    intro M hM
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hM
    exact ⟨[], le_refl _, by rw [hM]; rfl⟩
  | succ j ih =>
    intro M hM
    rw [Function.iterate_succ_apply'] at hM
    unfold bfsStep at hM
    rcases Finset.mem_union.1 hM with h | h
    · obtain ⟨l, hl, e⟩ := ih M h
      exact ⟨l, by omega, e⟩
    · obtain ⟨⟨M', k⟩, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h).1
      obtain ⟨l, hl, e⟩ := ih M' (Finset.mem_product.1 hp).1
      exact ⟨l ++ [k], by simp; omega, by rw [mutateSeq_append, e]; rfl⟩

lemma exists_short_seq_of_mem_reach {K : ℕ} {B M : Mat n} (h : M ∈ reach K B) :
    ∃ l : List (Fin n), l.length ≤ (2 * K + 1) ^ (n * n) + 1 ∧ mutateSeq l B = M :=
  exists_short_seq_of_mem_iter _ M h

/-! ### Explicit bounds -/

lemma maxAbs_le_matSize (B : Mat n) : maxAbs B ≤ matSize B := by
  unfold maxAbs matSize
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  exact (Finset.single_le_sum (f := fun j => (B i j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (B i j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The bound on the length of mutation words: `(2s+5)^{n²} + 1`. -/
def Rb (n s : ℕ) : ℕ := (2 * s + 5) ^ (n * n) + 1

/-- The bound on the entries of certificates: `(n+s+2)^{5(n+3)⁴}`. -/
def Xb (n s : ℕ) : ℕ := (n + s + 2) ^ (5 * (n + 3) ^ 4)

lemma reach_len_le_Rb {β s : ℕ} (h : β ≤ s) : (2 * max β 2 + 1) ^ (n * n) + 1 ≤ Rb n s := by
  unfold Rb
  have : 2 * max β 2 + 1 ≤ 2 * s + 5 := by omega
  exact Nat.add_le_add_right (Nat.pow_le_pow_left this _) 1

lemma certBound'_le_Xb {β s : ℕ} (h : β ≤ s) : certBound' n β ≤ Xb n s :=
  (certBound'_le n β).trans (Nat.pow_le_pow_left (by omega) _)

lemma mem_matBox_iff_mem_boxList {K : ℕ} {M : Mat n} : M ∈ matBox n K ↔ M ∈ boxList n K := by
  refine (mem_matBox (M := (M : Fin n → Fin n → ℤ))).trans ?_
  rw [mem_boxList]
  unfold InBox
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Int.abs_eq_natAbs]
  exact Nat.cast_le

lemma mem_boxList_mono {K K' : ℕ} {M : Mat n} (h : M ∈ boxList n K) (hK : K ≤ K') :
    M ∈ boxList n K' := by
  rw [mem_boxList] at h ⊢
  exact fun i j => (h i j).trans hK

/-! ### The bounded search -/

/-- **The bounded search**: a word `l` of length `≤ Rb n s` and a certificate `(B⁰, r, σ)` with entries
`≤ Xb n s` for `mutateSeq l B`, `s = matSize B`. -/
def maSearch (B : Mat n) : Prop :=
  ∃ l ∈ wordsUpTo n (Rb n (matSize B)), ∃ B0 ∈ boxList n (Xb n (matSize B)),
    ∃ r ∈ boxList n (Xb n (matSize B)), ∃ σ : Equiv.Perm (Fin n),
      (Certificate.mk B0 r σ).check (mutateSeq l B) = true

/-- **Mutation-acyclicity is the bounded search** (for skew `B`). -/
theorem mutationAcyclic_iff_maSearch {B : Mat n} (hB : IsSkew B) : MutationAcyclic B ↔ maSearch B := by
  constructor
  · intro h
    have hd := (decideMA'_iff hB).2 h
    simp only [decideMA', decide_eq_true_eq] at hd
    obtain ⟨M, hM, hc⟩ := hd
    obtain ⟨l, hl, rfl⟩ := exists_short_seq_of_mem_reach hM
    have hs := maxAbs_le_matSize B
    simp only [certSearch, decide_eq_true_eq] at hc
    obtain ⟨B0, hB0, r, hr, σ, hch⟩ := hc
    refine ⟨l, mem_wordsUpTo.2 (hl.trans (reach_len_le_Rb hs)), B0, ?_, r, ?_, σ, hch⟩
    · exact mem_boxList_mono (mem_matBox_iff_mem_boxList.1 hB0) (certBound'_le_Xb hs)
    · exact mem_boxList_mono (mem_matBox_iff_mem_boxList.1 hr) (certBound'_le_Xb hs)
  · rintro ⟨l, -, B0, -, r, -, σ, hch⟩
    obtain ⟨ks, hks⟩ := Certificate.mutationAcyclic_of_check hch
    exact ⟨l ++ ks, by rwa [mutateSeq_append]⟩

/-! ### Primitive recursiveness -/

theorem primrec_Rb (n : ℕ) : Primrec (Rb n) :=
  (Primrec.succ.comp ((primrec_pow_const (n * n)).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 5)))).of_eq fun _ => rfl

theorem primrec_Xb (n : ℕ) : Primrec (Xb n) :=
  ((primrec_pow_const (5 * (n + 3) ^ 4)).comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const n) Primrec.id) (Primrec.const 2))).of_eq fun _ => rfl

theorem primrecPred_maSearch (n : ℕ) : PrimrecPred (maSearch : Mat n → Prop) := by
  -- the innermost level: `((B, l), B0), r`
  have h3 : PrimrecPred fun q : ((Mat n × List (Fin n)) × Mat n) × Mat n =>
      ∃ σ : Equiv.Perm (Fin n), (Certificate.mk q.1.2 q.2 σ).check (mutateSeq q.1.1.2 q.1.1.1) = true :=
    primrecPred_exists_fintype fun σ => primrecPred_bool (primrec_check σ (Primrec.snd.comp Primrec.fst)
      Primrec.snd ((primrec_mutateSeq n).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hX : Primrec fun B : Mat n => boxList n (Xb n (matSize B)) :=
    primrec_boxList.comp ((primrec_Xb n).comp primrec_matSize)
  have h2 : PrimrecPred fun q : (Mat n × List (Fin n)) × Mat n =>
      ∃ r ∈ boxList n (Xb n (matSize q.1.1)), ∃ σ : Equiv.Perm (Fin n),
        (Certificate.mk q.2 r σ).check (mutateSeq q.1.2 q.1.1) = true :=
    primrecPred_exists_mem (hX.comp (Primrec.fst.comp Primrec.fst)) h3
  have h1 : PrimrecPred fun q : Mat n × List (Fin n) =>
      ∃ B0 ∈ boxList n (Xb n (matSize q.1)), ∃ r ∈ boxList n (Xb n (matSize q.1)),
        ∃ σ : Equiv.Perm (Fin n), (Certificate.mk B0 r σ).check (mutateSeq q.2 q.1) = true :=
    primrecPred_exists_mem (hX.comp Primrec.fst) h2
  exact primrecPred_exists_mem (primrec_wordsUpTo.comp ((primrec_Rb n).comp primrec_matSize)) h1

/-- **Mutation-acyclicity is primitive recursive** (Mathlib's `PrimrecPred`). -/
theorem primrecPred_mutationAcyclic (n : ℕ) :
    PrimrecPred fun B : Mat n => IsSkew B ∧ MutationAcyclic B :=
  ((primrecPred_isSkew Primrec.id).and (primrecPred_maSearch n)).of_eq fun _ =>
    ⟨fun h => ⟨h.1, (mutationAcyclic_iff_maSearch h.1).2 h.2⟩,
      fun h => ⟨h.1, (mutationAcyclic_iff_maSearch h.1).1 h.2⟩⟩

/-- **Mutation-acyclicity is decidable** (Mathlib's `ComputablePred`: decided by a partial recursive
function, with the encoding `Primcodable.finArrow` of `Mat n`). -/
theorem computablePred_mutationAcyclic (n : ℕ) :
    ComputablePred fun B : Mat n => IsSkew B ∧ MutationAcyclic B :=
  (primrecPred_mutationAcyclic n).computablePred

end CompMA
