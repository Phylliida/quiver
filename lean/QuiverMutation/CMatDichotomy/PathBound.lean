import QuiverMutation.CMatDichotomy.Dichotomy

/-!
# The path form of the C-matrix dichotomy

`docs/formalization-survey/misc/PLAN.md` item 6. A growth condition that makes principal-coefficient seed
membership decidable:

* `SeedPathBoundedBy B₀ g`: every seed `(B; C)` of `B₀` is reached by some word along which all extended matrices
  (exchange matrices **and** C-matrices) have entries at most `g B C`;
* **`computablePred_isPrincipalSeed_of_pathBounded`**: for computable `g` this makes seed membership decidable (a
  word inside a box can be shortened by pigeonhole, `seed_shorten`, so the search is finite);
* **`cmat_dichotomy_path`**: hence, for `B₀` with undecidable class, the two growth conditions "seeds are reached
  inside a computable box" and "the C-matrices needed are computably bounded" cannot both hold.

The bound has to cover the exchange matrices along the path too: without sign-coherence of `B₀` (not available in
Lean for non-acyclic `B₀`) a bound on the C-matrices alone does not bound them.
-/

namespace CMatDichotomy

open QuiverMutation Tang KDesc

variable {n : ℕ}

/-! ### Pigeonhole shortening for a deterministic walk -/

section Shorten

variable {σ γ : Type*} [Fintype γ] (step : σ → Fin n → σ) (s₀ : σ)

/-- **Shortening**: if all states of a walk lie in a set on which `code` (into a finite type `γ`) is injective,
some word of length at most `|γ|` reaches the same final state. -/
theorem shorten_gen (P : σ → Prop) (code : σ → γ)
    (hinj : ∀ a b, P a → P b → code a = code b → a = b) :
    ∀ ks : List (Fin n), (∀ i ≤ ks.length, P ((ks.take i).foldl step s₀)) →
      ∃ ks' : List (Fin n), ks'.length ≤ Fintype.card γ ∧ ks'.foldl step s₀ = ks.foldl step s₀ := by
  intro ks
  induction hl : ks.length using Nat.strong_induction_on generalizing ks with
  | _ len ih =>
    intro hbox
    by_cases hsmall : ks.length < Fintype.card γ
    · exact ⟨ks, hsmall.le, rfl⟩
    -- cut out a loop between two equal intermediate states
    have cut : ∀ i j : ℕ, i < j → j ≤ ks.length →
        (ks.take i).foldl step s₀ = (ks.take j).foldl step s₀ →
        ∃ ks' : List (Fin n), ks'.length ≤ Fintype.card γ ∧ ks'.foldl step s₀ = ks.foldl step s₀ := by
      intro i j hij hj he
      set ks'' := ks.take i ++ ks.drop j with hks''
      have hti : (ks.take i).length = i := List.length_take_of_le (by omega)
      have hlen'' : ks''.length = i + (ks.length - j) := by
        rw [hks'', List.length_append, hti, List.length_drop]
      have hsame : ks''.foldl step s₀ = ks.foldl step s₀ := by
        conv_rhs => rw [← List.take_append_drop j ks]
        rw [hks'', List.foldl_append, List.foldl_append, he]
      have hbox'' : ∀ t ≤ ks''.length, P ((ks''.take t).foldl step s₀) := by
        intro t ht
        rw [hks'', List.take_append, hti]
        by_cases hti' : t ≤ i
        · rw [List.take_take, min_eq_left hti', show t - i = 0 by omega, List.take_zero, List.append_nil]
          exact hbox t (by omega)
        · rw [List.take_of_length_le (by rw [hti]; omega), List.foldl_append, he, ← List.foldl_append,
            ← List.take_add]
          exact hbox _ (by omega)
      obtain ⟨ks', hlen', heq'⟩ := ih ks''.length (by omega) ks'' rfl hbox''
      exact ⟨ks', hlen', heq'.trans hsame⟩
    have hcard : Fintype.card γ < Fintype.card (Fin (ks.length + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (ks.length + 1) => code ((ks.take i).foldl step s₀)) hcard
    have he := hinj _ _ (hbox i (by omega)) (hbox j (by omega)) hg
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
    · exact cut i j h1 (by omega) he
    · exact cut j i h1 (by omega) he.symm

end Shorten

/-- The number of extended matrices `(B; C)` with entries in `[-M, M]`. -/
def seedBoxCard (n M : ℕ) : ℕ := (2 * M + 1) ^ (n * n) * (2 * M + 1) ^ (n * n)

/-- **Shortening for seeds**: a word along which all extended matrices lie in the box `[-M, M]` can be replaced by
one of length at most `seedBoxCard n M` reaching the same seed. -/
theorem seed_shorten (B₀ : Mat n) (M : ℕ) (ks : List (Fin n))
    (hbox : ∀ i ≤ ks.length, InBox M (seedOf B₀ (ks.take i)).B ∧ InBox M (seedOf B₀ (ks.take i)).C) :
    ∃ ks' : List (Fin n), ks'.length ≤ seedBoxCard n M ∧ seedPair B₀ ks' = seedPair B₀ ks := by
  have h := shorten_gen seedStep ((B₀, 1) : Mat n × Mat n) (fun p => InBox M p.1 ∧ InBox M p.2)
    (fun p => (boxCode M p.1, boxCode M p.2))
    (fun a b ha hb he => Prod.ext (boxCode_inj ha.1 hb.1 (congrArg Prod.fst he))
      (boxCode_inj ha.2 hb.2 (congrArg Prod.snd he))) ks (fun i hi => by
        have e := seedPair_eq B₀ (ks.take i)
        simp only [seedPair] at e
        rw [e]
        exact hbox i hi)
  obtain ⟨ks', hlen, heq⟩ := h
  refine ⟨ks', ?_, heq⟩
  rw [Fintype.card_prod, card_boxCodes] at hlen
  exact hlen

/-! ### Bounded-length seed membership -/

/-- `(B; C)` is reached from `(B₀; I)` by a word of length at most `L`. -/
def SeedWithin (B₀ : Mat n) (L : ℕ) (B C : Mat n) : Prop :=
  ∃ ks : List (Fin n), ks.length ≤ L ∧ seedPair B₀ ks = (B, C)

/-- **Bounded-length seed membership is computable** (in the extended matrix and the bound). -/
theorem computablePred_seedWithin (B₀ : Mat n) :
    ComputablePred fun q : (Mat n × Mat n) × ℕ => SeedWithin B₀ q.2 q.1.1 q.1.2 := by
  have hR : ComputablePred fun x : ((Mat n × Mat n) × ℕ) × List (Fin n) => seedPair B₀ x.2 = x.1.1 :=
    PrimrecPred.computablePred (Primrec.eq.comp ((primrec_seedPair B₀).comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst))
  refine (computablePred_exists_mem (L := fun q : (Mat n × Mat n) × ℕ => wordsUpTo n q.2)
    (R := fun q ks => seedPair B₀ ks = q.1) (primrec_wordsUpTo.comp Primrec.snd).to_comp hR).of_eq
      fun q => ?_
  simp only [SeedWithin, mem_wordsUpTo]

/-! ### The path form -/

/-- **Seeds of `B₀` are reached inside the box `g`**: every seed `(B; C)` of `B₀` is reached by some word along
which all extended matrices have entries at most `g B C` in absolute value. -/
def SeedPathBoundedBy (B₀ : Mat n) (g : Mat n → Mat n → ℕ) : Prop :=
  ∀ ks : List (Fin n), ∃ ks' : List (Fin n), seedOf B₀ ks' = seedOf B₀ ks ∧
    ∀ i ≤ ks'.length, InBox (g (seedOf B₀ ks).B (seedOf B₀ ks).C) (seedOf B₀ (ks'.take i)).B ∧
      InBox (g (seedOf B₀ ks).B (seedOf B₀ ks).C) (seedOf B₀ (ks'.take i)).C

/-- **A computable path bound makes principal-coefficient seed membership decidable.** -/
theorem computablePred_isPrincipalSeed_of_pathBounded {B₀ : Mat n} {g : Mat n → Mat n → ℕ}
    (hg : Computable₂ g) (hb : SeedPathBoundedBy B₀ g) :
    ComputablePred fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2 := by
  have key : ∀ p : Mat n × Mat n,
      IsPrincipalSeed B₀ p.1 p.2 ↔ SeedWithin B₀ (seedBoxCard n (g p.1 p.2)) p.1 p.2 := by
    rintro ⟨B, C⟩
    constructor
    · rintro ⟨ks, hks⟩
      obtain ⟨ks', hsame, hbox⟩ := hb ks
      rw [hks] at hbox
      obtain ⟨ks'', hlen, heq⟩ := seed_shorten B₀ _ ks' hbox
      refine ⟨ks'', hlen, ?_⟩
      rw [heq, seedPair_eq, hsame, hks]
    · rintro ⟨ks, -, h⟩
      exact ⟨ks, (seedOf_eq_iff B₀ B C ks).2 h⟩
  have hN : Primrec (seedBoxCard n) := by
    have h1 : Primrec fun M : ℕ => (2 * M + 1) ^ (n * n) :=
      (primrec_pow_const (n * n)).comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))
    exact (Primrec.nat_mul.comp h1 h1).of_eq fun M => rfl
  exact ComputablePred.computable_of_manyOneReducible
    ⟨fun p => (p, seedBoxCard n (g p.1 p.2)), Computable.pair Computable.id (hN.to_comp.comp hg), key⟩
    (computablePred_seedWithin B₀)

/-- **The path form of the C-matrix dichotomy.** If the mutation class of `B₀` is undecidable, the seeds of `B₀`
are not both reached inside a computable box `g B C` and accompanied by computably bounded C-matrices. -/
theorem cmat_dichotomy_path {B₀ : Mat n} (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    ¬ ((∃ g : Mat n → Mat n → ℕ, Computable₂ g ∧ SeedPathBoundedBy B₀ g) ∧
      ∃ f : Mat n → ℕ, Computable f ∧ CMatBoundedBy B₀ f) := by
  rintro ⟨⟨g, hg, hpb⟩, hf⟩
  exact cmat_dichotomy hund ⟨computablePred_isPrincipalSeed_of_pathBounded hg hpb, hf⟩

end CMatDichotomy
