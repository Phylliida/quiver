import QuiverMutation.CMatDichotomy.Search
import QuiverMutation.Seeds

/-!
# Principal-coefficient seed membership is recursively enumerable

`docs/formalization-survey/misc/PLAN.md`. Seeds are the library's `Seed n` and `seedOf B₀ ks` (`Seeds.lean`):
the extended exchange matrix `(B; C)` reached from `(B₀; I)` by mutating along `ks`.

* `IsPrincipalSeed B₀ B C`: `(B; C)` is a (labelled) seed of `B₀` with principal coefficients;
* `IsPrincipalSeedUpTo B₀ B C`: the same up to a simultaneous relabelling of the mutable indices (rows of `C`, the
  frozen indices, stay fixed), i.e. membership in the principal-coefficient exchange graph proper;
* `seedPair`, `primrec_seedPair`: the seed as a pair of matrices, primitive recursive in the word;
* **`rePred_isPrincipalSeed`**, **`rePred_isPrincipalSeedUpTo`**: both membership problems are r.e.
-/

namespace CMatDichotomy

open QuiverMutation Tang KDesc Encodable

variable {n : ℕ}

/-! ### Seed membership -/

/-- **`(B; C)` is a seed of `B₀` with principal coefficients**: it is reached from `(B₀; I)` by a mutation
sequence (labelled seeds). -/
def IsPrincipalSeed (B₀ B C : Mat n) : Prop := ∃ ks : List (Fin n), seedOf B₀ ks = ⟨B, C⟩

/-- **`(B; C)` is a seed of `B₀` with principal coefficients up to relabelling**: some seed of `B₀` is
`(B_π; C_π)` for a permutation `π` of the mutable indices (`B_π = relabel π B`, columns of `C` permuted by `π`).
This is membership in the principal-coefficient exchange graph, whose vertices are seeds up to relabelling. -/
def IsPrincipalSeedUpTo (B₀ B C : Mat n) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), seedOf B₀ ks = ⟨relabel π B, relabelCols π C⟩

/-- Every exchange matrix of the pattern occurs in a seed (so the C-bound condition is never vacuous). -/
theorem isPrincipalSeed_seedOf (B₀ : Mat n) (ks : List (Fin n)) :
    IsPrincipalSeed B₀ (mutateSeq ks B₀) (seedOf B₀ ks).C :=
  ⟨ks, by rw [← seedOf_B B₀ ks]⟩

theorem IsPrincipalSeed.mutEquiv {B₀ B C : Mat n} (h : IsPrincipalSeed B₀ B C) : MutEquiv B₀ B := by
  obtain ⟨ks, h⟩ := h
  refine ⟨ks, 1, ?_⟩
  rw [← seedOf_B, h]
  rfl

theorem IsPrincipalSeedUpTo.mutEquiv {B₀ B C : Mat n} (h : IsPrincipalSeedUpTo B₀ B C) : MutEquiv B₀ B := by
  obtain ⟨ks, π, h⟩ := h
  exact ⟨ks, π, by rw [← seedOf_B, h]⟩

/-! ### Seeds as pairs of matrices -/

/-- The bottom-half (C-matrix) part of the mutation of an extended matrix `(B; C)` at `k`. -/
def mutC (k : Fin n) (B C : Mat n) : Mat n := fun i j =>
  if j = k then -C i j else C i j + pos (C i k) * pos (B k j) - pos (-C i k) * pos (-B k j)

/-- One mutation step of an extended matrix, as a pair `(B, C)`. -/
def seedStep (p : Mat n × Mat n) (k : Fin n) : Mat n × Mat n := (mutate k p.1, mutC k p.1 p.2)

/-- The seed `seedOf B₀ ks` as a pair of matrices. -/
def seedPair (B₀ : Mat n) (ks : List (Fin n)) : Mat n × Mat n := ks.foldl seedStep (B₀, 1)

lemma foldl_seedStep (ks : List (Fin n)) (t : Seed n) :
    ks.foldl seedStep (t.B, t.C) =
      ((ks.foldl (fun t k => t.mutate k) t).B, (ks.foldl (fun t k => t.mutate k) t).C) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => exact ih (t.mutate k)

theorem seedPair_eq (B₀ : Mat n) (ks : List (Fin n)) :
    seedPair B₀ ks = ((seedOf B₀ ks).B, (seedOf B₀ ks).C) :=
  foldl_seedStep ks ⟨B₀, 1⟩

theorem seedOf_eq_iff (B₀ B C : Mat n) (ks : List (Fin n)) :
    seedOf B₀ ks = ⟨B, C⟩ ↔ seedPair B₀ ks = (B, C) := by
  rw [seedPair_eq]
  cases seedOf B₀ ks
  simp

theorem primrec_mutC : Primrec fun q : (Fin n × Mat n) × Mat n => mutC q.1.1 q.1.2 q.2 := by
  refine primrec_mat_of_entry (B := fun q : (Fin n × Mat n) × Mat n => mutC q.1.1 q.1.2 q.2) ?_
  -- r = (((k, B), C), i), j)
  have hk : Primrec fun r : (((Fin n × Mat n) × Mat n) × Fin n) × Fin n => r.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hB : Primrec fun r : (((Fin n × Mat n) × Mat n) × Fin n) × Fin n => r.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hC : Primrec fun r : (((Fin n × Mat n) × Mat n) × Fin n) × Fin n => r.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec fun r : (((Fin n × Mat n) × Mat n) × Fin n) × Fin n => r.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun r : (((Fin n × Mat n) × Mat n) × Fin n) × Fin n => r.2 := Primrec.snd
  have hCij := primrec_mat_entry hC hi hj
  have hCik := primrec_mat_entry hC hi hk
  have hBkj := primrec_mat_entry hB hk hj
  have h := Primrec.ite (Primrec.eq.comp hj hk) (Primrec.int_neg hCij)
    (Primrec.int_sub (Primrec.int_add hCij (Primrec.int_mul (Primrec.int_pos hCik) (Primrec.int_pos hBkj)))
      (Primrec.int_mul (Primrec.int_pos (Primrec.int_neg hCik)) (Primrec.int_pos (Primrec.int_neg hBkj))))
  exact h.of_eq fun r => rfl

theorem primrec_seedStep : Primrec₂ (seedStep : Mat n × Mat n → Fin n → Mat n × Mat n) := by
  have h1 : Primrec fun q : (Mat n × Mat n) × Fin n => mutate q.2 q.1.1 :=
    (primrec_mutate n).comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have h2 : Primrec fun q : (Mat n × Mat n) × Fin n => mutC q.2 q.1.1 q.1.2 :=
    primrec_mutC.comp (Primrec.pair (Primrec.pair Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
  exact (Primrec.pair h1 h2).of_eq fun q => rfl

theorem primrec_seedPair (B₀ : Mat n) : Primrec (seedPair B₀) := by
  have h := Primrec.list_foldl (f := fun ks : List (Fin n) => ks) (g := fun _ => ((B₀, 1) : Mat n × Mat n))
    (h := fun _ q => seedStep q.1 q.2) Primrec.id (Primrec.const _)
    (primrec_seedStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun ks => rfl

/-! ### Recursive enumerability -/

/-- A predicate witnessed by a computable test over `ℕ` is r.e. -/
theorem rePred_of_exists_nat {α : Type*} [Primcodable α] {p : α → Prop} {t : α → ℕ → Bool}
    (ht : Computable₂ t) (h : ∀ a, p a ↔ ∃ m, t a m = true) : REPred p := by
  have hp : Partrec fun a => Nat.rfind fun m => Part.some (t a m) := Partrec.rfind ht.partrec₂
  refine (Partrec.dom_re hp).of_eq fun a => ?_
  rw [Nat.rfind_dom, h]
  constructor
  · rintro ⟨m, hm, -⟩
    exact ⟨m, (Part.mem_some_iff.1 hm).symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, Part.mem_some_iff.2 hm.symm, fun _ => trivial⟩

/-- Decoding a word with the `Primcodable` structure of `List (Fin n)`. -/
def decodeW (n : ℕ) (m : ℕ) : Option (List (Fin n)) := @decode (List (Fin n)) Primcodable.toEncodable m

/-- Encoding a word with the same structure. -/
def encodeW (n : ℕ) (ks : List (Fin n)) : ℕ := @encode (List (Fin n)) Primcodable.toEncodable ks

theorem decodeW_encodeW (ks : List (Fin n)) : decodeW n (encodeW n ks) = some ks :=
  @encodek _ Primcodable.toEncodable ks

/-- A general r.e. criterion: `∃ ks, q x ks` for a primrec test `q`. -/
theorem rePred_exists_word {α : Type*} [Primcodable α] {q : α → List (Fin n) → Bool} (hq : Primrec₂ q) :
    REPred fun x => ∃ ks : List (Fin n), q x ks = true := by
  refine rePred_of_exists_nat (t := fun x m => Option.elim (decodeW n m) false (q x)) ?_ fun x => ?_
  · have h := Primrec.option_casesOn (o := fun p : α × ℕ => decodeW n p.2)
      (Primrec.decode.comp Primrec.snd) (Primrec.const false) (hq.comp (Primrec.fst.comp Primrec.fst)
        Primrec.snd).to₂
    have h' : Primrec fun p : α × ℕ => Option.elim (decodeW n p.2) false (q p.1) :=
      h.of_eq fun p => by dsimp only; cases decodeW n p.2 <;> rfl
    exact h'.to_comp.to₂
  · dsimp only
    constructor
    · rintro ⟨ks, h⟩
      exact ⟨encodeW n ks, by rw [decodeW_encodeW]; exact h⟩
    · rintro ⟨m, h⟩
      cases e : decodeW n m with
      | none => rw [e] at h; exact absurd h (by simp)
      | some ks => rw [e] at h; exact ⟨ks, h⟩

/-- **Principal-coefficient seed membership is r.e.** -/
theorem rePred_isPrincipalSeed (B₀ : Mat n) :
    REPred fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2 := by
  have hq : Primrec₂ fun (p : Mat n × Mat n) (ks : List (Fin n)) => decide (seedPair B₀ ks = p) :=
    (PrimrecPred.decide (Primrec.eq.comp ((primrec_seedPair B₀).comp Primrec.snd) Primrec.fst)).to₂
  refine (rePred_exists_word hq).of_eq fun p => ?_
  simp only [IsPrincipalSeed, seedOf_eq_iff, decide_eq_true_eq]

/-- **Principal-coefficient seed membership up to relabelling is r.e.** -/
theorem rePred_isPrincipalSeedUpTo (B₀ : Mat n) :
    REPred fun p : Mat n × Mat n => IsPrincipalSeedUpTo B₀ p.1 p.2 := by
  have hπ : ∀ π : Equiv.Perm (Fin n), Primrec fun x : (Mat n × Mat n) × List (Fin n) =>
      decide (seedPair B₀ x.2 = (relabel π x.1.1, relabelCols π x.1.2)) := fun π =>
    PrimrecPred.decide (Primrec.eq.comp ((primrec_seedPair B₀).comp Primrec.snd)
      (Primrec.pair ((primrec_relabel π).comp (Primrec.fst.comp Primrec.fst))
        ((primrec_relabelCols π).comp (Primrec.snd.comp Primrec.fst))))
  have hq := primrec_exists_fintype _ hπ
  refine (rePred_exists_word hq.to₂).of_eq fun p => ?_
  simp only [IsPrincipalSeedUpTo, seedOf_eq_iff, decide_eq_true_eq]

end CMatDichotomy
