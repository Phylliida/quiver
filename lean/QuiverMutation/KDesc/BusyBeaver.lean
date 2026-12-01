import QuiverMutation.Tang.REMutEquiv
import Mathlib.Computability.Reduce

/-!
# The Busy-Beaver corollary: no computable bound on mutation distance or arrow weights

`docs/kernel-descent/journal-BB.md`. For a fixed quiver `B₀` whose mutation class is undecidable:

* **`not_computable_length_bound`**: no computable `f` bounds the length of a shortest connecting mutation word
  by `f (matSize B)` for all `B ∼ B₀`;
* **`not_computable_weight_bound`**: no computable `g` bounds the largest arrow weight needed along some
  connecting word by `g (matSize B)`.

**The Busy-Beaver analogy.** The mutation class of `B₀` is recursively enumerable (`Tang.rePred_mutEquiv`), so
`B ∼ B₀` is witnessed by a finite word. The function `D(s) = max {dist(B₀, B) : B ∼ B₀, matSize B ≤ s}` is like
the Busy-Beaver function `BB(s) = max {running time of a halting machine of size ≤ s}`: both are well defined,
and both eventually exceed every computable function, because a computable upper bound would turn the
enumeration into a decision procedure. Bounding the weights is no easier: a word that stays in the box
`|b_ij| ≤ M` can be shortened to at most `(2M+1)^(n²)` steps (`within_of_bounded`).

**Contrast with `KDesc`.** For a strict source with one-dimensional kernel (`KDesc.InKD`), descent gives a
computable bound and `KDesc.kdDecide_iff` decides the class. By `KLR/BusyBeaver.lean` (instances
`klr_mutation_distance_not_computably_bounded` and the 264-vertex strict source), strict sources of larger
corank already have no computable bound.

Contents: `matSize`, `MutEquivWithin`, `MutEquivBounded`; `wordsUpTo`, `primrec_withinTest`,
**`computablePred_within`** (`(B, L) ↦ MutEquivWithin L B₀ B` is computable); the shortening lemma `shorten`.
-/

namespace KDesc

open QuiverMutation Tang

variable {n : ℕ}

/-! ### Definitions -/

/-- The size of a quiver: the total arrow weight `∑ |b_ij|`. -/
def matSize (B : Mat n) : ℕ := ∑ i, ∑ j, (B i j).natAbs

/-- Mutation equivalence by a word of length at most `L` (up to relabelling, as in `MutEquiv`). -/
def MutEquivWithin (L : ℕ) (B B' : Mat n) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), ks.length ≤ L ∧ mutateSeq ks B = relabel π B'

/-- All entries of `A` are at most `M` in absolute value. -/
def InBox (M : ℕ) (A : Mat n) : Prop := ∀ a b, (A a b).natAbs ≤ M

/-- Mutation equivalence along a word whose intermediate matrices, endpoints included, all have
`|b_ij| ≤ M`. -/
def MutEquivBounded (M : ℕ) (B B' : Mat n) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks B = relabel π B' ∧
    ∀ i ≤ ks.length, InBox M (mutateSeq (ks.take i) B)

theorem MutEquivWithin.mutEquiv {L : ℕ} {B B' : Mat n} (h : MutEquivWithin L B B') : MutEquiv B B' := by
  obtain ⟨ks, π, -, h⟩ := h
  exact ⟨ks, π, h⟩

/-! ### Computability of the size -/

theorem primrec_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_add.comp primrec_int_toNat primrec_int_negPart).of_eq fun z => by
    rcases Int.natAbs_eq z with h | h <;> omega

theorem primrec_matSize : Primrec (matSize : Mat n → ℕ) := by
  have hrow : Primrec₂ fun (B : Mat n) (i : Fin n) => ∑ j, ((B i j).natAbs : ℤ) :=
    primrec_int_sum (primrec_int_ofNat.comp (primrec_natAbs.comp
      (primrec_mat_entry (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  refine (primrec_int_toNat.comp (primrec_int_sum hrow)).of_eq fun B => ?_
  have e : (∑ i, ∑ j, ((B i j).natAbs : ℤ)) = ((matSize B : ℕ) : ℤ) := by simp [matSize]
  show (∑ i, ∑ j, ((B i j).natAbs : ℤ)).toNat = matSize B
  rw [e, Int.toNat_natCast]

/-! ### Computability of bounded-length equivalence -/

/-- All words of length at most `L` (with repetitions). -/
def wordsUpTo (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | L + 1 => [] :: (wordsUpTo n L).flatMap fun w => (List.finRange n).map fun k => k :: w

theorem mem_wordsUpTo {L : ℕ} {ks : List (Fin n)} : ks ∈ wordsUpTo n L ↔ ks.length ≤ L := by
  induction L generalizing ks with
  | zero => cases ks <;> simp [wordsUpTo]
  | succ L ih =>
    cases ks with
    | nil => simp [wordsUpTo]
    | cons k w =>
      simp only [wordsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
        List.length_cons]
      constructor
      · rintro (h | ⟨w', hw', k', he⟩)
        · cases h
        · cases he; have := ih.1 hw'; omega
      · intro h; exact Or.inr ⟨w, ih.2 (by omega), k, rfl⟩

theorem primrec_wordsUpTo : Primrec (wordsUpTo n) := by
  have hstep : Primrec₂ fun (_ : ℕ) (ws : List (List (Fin n))) =>
      [] :: ws.flatMap fun w => (List.finRange n).map fun k => k :: w := by
    have hin : Primrec fun y : (ℕ × List (List (Fin n))) × List (Fin n) =>
        (List.finRange n).map fun k => k :: y.2 :=
      Primrec.list_map (Primrec.const (List.finRange n))
        ((Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)
    have hfm : Primrec fun x : ℕ × List (List (Fin n)) =>
        x.2.flatMap fun w => (List.finRange n).map fun k => k :: w :=
      Primrec.list_flatMap Primrec.snd hin.to₂
    exact (Primrec.list_cons.comp (Primrec.const ([] : List (Fin n))) hfm).to₂
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun L => ?_
  induction L with
  | zero => rfl
  | succ L ih => simp only [wordsUpTo]; rw [← ih]

/-- Decidable `∃` over a finite type of a family of primrec predicates is primrec. -/
theorem primrec_exists_fintype {α β : Type*} [Primcodable α] [Fintype β] (q : α → β → Bool)
    (h : ∀ b, Primrec fun a => q a b) : Primrec fun a => decide (∃ b, q a b = true) := by
  classical
  have hl : ∀ l : List β, Primrec fun a => decide (∃ b ∈ l, q a b = true) := by
    intro l
    induction l with
    | nil => exact (Primrec.const false).of_eq fun a => by simp
    | cons b l ih =>
      refine (Primrec.or.comp (h b) ih).of_eq fun a => ?_
      simp only [List.mem_cons, exists_eq_or_imp, Bool.decide_or, Bool.decide_eq_true]
  refine (hl Finset.univ.toList).of_eq fun a => ?_
  simp

/-- The test: some word of length at most `L` and some map `σ`, bijective, with `mutateSeq ks B₀ = B_σ`. -/
def withinTest (B₀ : Mat n) (p : Mat n × ℕ) : Bool :=
  (wordsUpTo n p.2).foldl (fun acc ks => acc || decide (∃ σ : Fin n → Fin n,
    (decide (Function.Bijective σ) && decide (mutateSeq ks B₀ = fun a b => p.1 (σ a) (σ b))) = true))
    false

lemma foldl_or_iff {β : Type*} (p : β → Bool) :
    ∀ (l : List β) (acc : Bool), l.foldl (fun acc x => acc || p x) acc = true ↔
      acc = true ∨ ∃ x ∈ l, p x = true
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, foldl_or_iff p l]
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

theorem withinTest_iff (B₀ : Mat n) (p : Mat n × ℕ) :
    withinTest B₀ p = true ↔ MutEquivWithin p.2 B₀ p.1 := by
  unfold withinTest
  rw [foldl_or_iff]
  simp only [Bool.false_eq_true, false_or, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨ks, hks, σ, hσ, h⟩
    exact ⟨ks, Equiv.ofBijective σ hσ, mem_wordsUpTo.1 hks, h⟩
  · rintro ⟨ks, π, hlen, h⟩
    exact ⟨ks, mem_wordsUpTo.2 hlen, π, π.bijective, h⟩

theorem primrec_withinTest (B₀ : Mat n) : Primrec (withinTest B₀) := by
  -- the inner test for a fixed map `σ`
  have hσ : ∀ σ : Fin n → Fin n, Primrec fun x : Mat n × List (Fin n) =>
      (decide (Function.Bijective σ) && decide (mutateSeq x.2 B₀ = fun a b => x.1 (σ a) (σ b))) := by
    intro σ
    have hrel : Primrec fun x : Mat n × List (Fin n) => ((fun a b => x.1 (σ a) (σ b)) : Mat n) :=
      primrec_mat_of_entry (primrec_mat_entry (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.dom_finite σ).comp (Primrec.snd.comp Primrec.fst)) ((Primrec.dom_finite σ).comp Primrec.snd))
    have hseq : Primrec fun x : Mat n × List (Fin n) => mutateSeq x.2 B₀ :=
      (primrec_mutateSeq n).comp Primrec.snd (Primrec.const B₀)
    exact Primrec.and.comp (Primrec.const _) (PrimrecPred.decide (Primrec.eq.comp hseq hrel))
  have hQ := primrec_exists_fintype _ hσ
  have h := Primrec.list_foldl (f := fun p : Mat n × ℕ => wordsUpTo n p.2) (g := fun _ => false)
    (h := fun p (q : Bool × List (Fin n)) => q.1 || decide (∃ σ : Fin n → Fin n,
      (decide (Function.Bijective σ) && decide (mutateSeq q.2 B₀ = fun a b => p.1 (σ a) (σ b))) = true))
    (primrec_wordsUpTo.comp Primrec.snd) (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hQ.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))).to₂
  exact h.of_eq fun p => rfl

/-- **Bounded-length mutation equivalence to `B₀` is computable** (in the target and the bound). -/
theorem computablePred_within (B₀ : Mat n) :
    ComputablePred fun p : Mat n × ℕ => MutEquivWithin p.2 B₀ p.1 := by
  classical
  refine ⟨inferInstance, (primrec_withinTest B₀).to_comp.of_eq fun p => ?_⟩
  exact Bool.eq_iff_iff.2 (by rw [withinTest_iff, decide_eq_true_iff])

/-! ### No computable length bound -/

/-- **No computable bound on the mutation distance** to a quiver with undecidable mutation class. -/
theorem not_computable_length_bound {B₀ : Mat n}
    (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ B, MutEquiv B₀ B → MutEquivWithin (f (matSize B)) B₀ B := by
  rintro ⟨f, hf, hb⟩
  apply hund
  have hred : (fun B : Mat n => MutEquiv B₀ B) ≤₀ fun p : Mat n × ℕ => MutEquivWithin p.2 B₀ p.1 :=
    ⟨fun B => (B, f (matSize B)), Computable.pair Computable.id (hf.comp primrec_matSize.to_comp),
      fun B => ⟨hb B, fun h => h.mutEquiv⟩⟩
  exact ComputablePred.computable_of_manyOneReducible hred (computablePred_within B₀)

/-! ### Shortening inside a box -/

/-- Entries in the box `[-M, M]`, coded in `Fin (2M+1)`. -/
def boxCode (M : ℕ) (A : Mat n) : Fin n → Fin n → Fin (2 * M + 1) := fun a b =>
  ⟨(A a b + M).toNat % (2 * M + 1), Nat.mod_lt _ (by omega)⟩

theorem boxCode_inj {M : ℕ} {A A' : Mat n} (hA : InBox M A) (hA' : InBox M A')
    (h : boxCode M A = boxCode M A') : A = A' := by
  funext a b
  have e := congrArg Fin.val (congrFun (congrFun h a) b)
  simp only [boxCode] at e
  have h1 := hA a b
  have h2 := hA' a b
  have k1 : (A a b + M).toNat < 2 * M + 1 := by omega
  have k2 : (A' a b + M).toNat < 2 * M + 1 := by omega
  rw [Nat.mod_eq_of_lt k1, Nat.mod_eq_of_lt k2] at e
  omega

theorem card_boxCodes (M : ℕ) :
    Fintype.card (Fin n → Fin n → Fin (2 * M + 1)) = (2 * M + 1) ^ (n * n) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul]

/-- **Shortening**: a word staying in the box can be replaced by one of length at most `(2M+1)^(n²)` with
the same endpoint. -/
theorem shorten (B : Mat n) (M : ℕ) : ∀ (ks : List (Fin n)),
    (∀ i ≤ ks.length, InBox M (mutateSeq (ks.take i) B)) →
      ∃ ks' : List (Fin n), ks'.length ≤ (2 * M + 1) ^ (n * n) ∧ mutateSeq ks' B = mutateSeq ks B := by
  intro ks
  induction hl : ks.length using Nat.strong_induction_on generalizing ks with
  | _ len ih =>
    intro hbox
    by_cases hsmall : ks.length < (2 * M + 1) ^ (n * n)
    · exact ⟨ks, hsmall.le, rfl⟩
    -- cut out a loop between two equal intermediate matrices
    have cut : ∀ i j : ℕ, i < j → j ≤ ks.length → mutateSeq (ks.take i) B = mutateSeq (ks.take j) B →
        ∃ ks' : List (Fin n), ks'.length ≤ (2 * M + 1) ^ (n * n) ∧ mutateSeq ks' B = mutateSeq ks B := by
      intro i j hij hj he
      set ks'' := ks.take i ++ ks.drop j with hks''
      have hti : (ks.take i).length = i := List.length_take_of_le (by omega)
      have hlen'' : ks''.length = i + (ks.length - j) := by
        rw [hks'', List.length_append, hti, List.length_drop]
      have hsame : mutateSeq ks'' B = mutateSeq ks B := by
        conv_rhs => rw [← List.take_append_drop j ks]
        rw [hks'', mutateSeq_append, mutateSeq_append, he]
      have hbox'' : ∀ t ≤ ks''.length, InBox M (mutateSeq (ks''.take t) B) := by
        intro t ht
        rw [hks'', List.take_append, hti]
        by_cases hti' : t ≤ i
        · rw [List.take_take, min_eq_left hti', show t - i = 0 by omega, List.take_zero, List.append_nil]
          exact hbox t (by omega)
        · rw [List.take_of_length_le (by rw [hti]; omega), mutateSeq_append, he, ← mutateSeq_append,
            ← List.take_add]
          exact hbox _ (by omega)
      obtain ⟨ks', hlen', heq'⟩ := ih ks''.length (by omega) ks'' rfl hbox''
      exact ⟨ks', hlen', heq'.trans hsame⟩
    have hcard : Fintype.card (Fin n → Fin n → Fin (2 * M + 1)) < Fintype.card (Fin (ks.length + 1)) := by
      rw [card_boxCodes, Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (ks.length + 1) => boxCode M (mutateSeq (ks.take i) B)) hcard
    have he := boxCode_inj (hbox i (by omega)) (hbox j (by omega)) hg
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
    · exact cut i j h1 (by omega) he
    · exact cut j i h1 (by omega) he.symm

theorem within_of_bounded {M : ℕ} {B B' : Mat n} (h : MutEquivBounded M B B') :
    MutEquivWithin ((2 * M + 1) ^ (n * n)) B B' := by
  obtain ⟨ks, π, heq, hbox⟩ := h
  obtain ⟨ks', hlen, h'⟩ := shorten B M ks hbox
  exact ⟨ks', π, hlen, h'.trans heq⟩

/-! ### No computable weight bound -/

theorem primrec_pow_const (e : ℕ) : Primrec fun x : ℕ => x ^ e := by
  induction e with
  | zero => exact (Primrec.const 1).of_eq fun x => by simp
  | succ e ih => exact (Primrec.nat_mul.comp ih Primrec.id).of_eq fun x => by simp [pow_succ]

/-- **No computable bound on the arrow weights** needed to reach the targets. -/
theorem not_computable_weight_bound {B₀ : Mat n}
    (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    ¬ ∃ g : ℕ → ℕ, Computable g ∧ ∀ B, MutEquiv B₀ B → MutEquivBounded (g (matSize B)) B₀ B := by
  rintro ⟨g, hg, hb⟩
  refine not_computable_length_bound hund ⟨fun s => (2 * g s + 1) ^ (n * n), ?_,
    fun B hB => within_of_bounded (hb B hB)⟩
  have hF : Primrec fun x : ℕ => (2 * x + 1) ^ (n * n) :=
    (primrec_pow_const (n * n)).comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))
  exact hF.to_comp.comp hg

end KDesc
