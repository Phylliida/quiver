import QuiverMutation.KLR.Explicit.Rules
import QuiverMutation.KLR.Bridge

/-!
# Explicit seed, part 4: the explicit Thue seed and relators, generically (KLR port, milestone B4)

New file (not backported). For a supported source TM1 program with listed letters, variables and support,
and an explicit binary block code, this runs Kegel–Li–Ren's construction (MIT License, © 2026 Qiuyu Ren)
with every choice replaced by explicit data:

* `rulesG`: the explicit Post rule list (with the identity rule `([], [])` adjoined at index `0`, as in their
  `FiniteReindex.enumeratedF`), and `finiteSystem_rulesG` identifying it with their rule set;
* `eG`: the explicit alphabet equivalence `Alphabet ≃ Fin n` (their `Fintype.equivFin` replaced);
* `FG`, `EG`, `PG`: the explicit finite fixed-target seed, and **`seedG_undecidable`**;
* `U₃G`, `V₃G`, `P₀G`: Matiyasevich's compression applied to it (their computable definitions);
* `relsG`: the nine relators of their 3-generator host presentation, and **`relsG_undecidable`**.
-/

namespace Undecidability
namespace Explicit

open Turing Thue Thue.Matiyasevich1993 Thue.Matiyasevich1993.FiniteReindex

section Seed

variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ] [DecidableEq Γ] [Fintype Γ]
  [DecidableEq σ] [Fintype σ] [DecidableEq Λ] (B : TM1BinaryAdapter.Code Γ) (M : Λ → TM1.Stmt Γ Λ σ)
  {S : Finset Λ} (hS : TM1.Supports M S) {ΓL : List Γ} (hΓ : ∀ a, a ∈ ΓL) {σL : List σ}
  (hσ : ∀ v, v ∈ σL) {SL : List Λ} (hSL : ∀ l, l ∈ SL ↔ l ∈ S)

/-- The alphabet size. -/
abbrev nG : ℕ := (symLG B M hΓ hσ hSL).length

/-- The explicit alphabet equivalence. -/
def eG : AlphaG B M S ≃ Fin (nG B M hΓ hσ hSL) := (alphaEquivG B M hΓ hσ hSL).symm

/-- The explicit rule list: the identity rule, then Post's rules. -/
def rulesG : List (List (AlphaG B M S) × List (AlphaG B M S)) :=
  ([], []) :: PostMachine.rulesOf (postMachineC B M hS hΓ hσ hSL) (phaseL (stateLG B M hΓ hσ hSL))

/-- The number of rules. -/
abbrev rG : ℕ := (rulesG B M hS hΓ hσ hSL).length

/-- Left sides over the Thue alphabet. -/
def FαG : Fin (rG B M hS hΓ hσ hSL) → List (AlphaG B M S) := fun i => ((rulesG B M hS hΓ hσ hSL).get i).1

/-- Right sides over the Thue alphabet. -/
def EαG : Fin (rG B M hS hΓ hσ hSL) → List (AlphaG B M S) := fun i => ((rulesG B M hS hΓ hσ hSL).get i).2

/-- **The explicit seed: left sides.** -/
def FG : Fin (rG B M hS hΓ hσ hSL) → List (Fin (nG B M hΓ hσ hSL)) :=
  mappedF (eG B M hΓ hσ hSL) (FαG B M hS hΓ hσ hSL)

/-- **The explicit seed: right sides.** -/
def EG : Fin (rG B M hS hΓ hσ hSL) → List (Fin (nG B M hΓ hσ hSL)) :=
  mappedE (eG B M hΓ hσ hSL) (EαG B M hS hΓ hσ hSL)

/-- **The explicit seed: target word.** -/
def PG : List (Fin (nG B M hΓ hσ hSL)) := mapWord (eG B M hΓ hσ hSL) PostMachine.target

theorem finiteSystem_rulesG :
    finiteSystem (FαG B M hS hΓ hσ hSL) (EαG B M hS hΓ hσ hSL) =
      insert ([], []) (PostMachine.system (SupportedTM1Thue.postMachine B M S hS)) := by
  have hQ := mem_phaseL (mem_stateLG B M hΓ hσ hSL)
  rw [← postMachineC_eq B M hS hΓ hσ hSL]
  ext ⟨l, r⟩
  simp only [finiteSystem, Set.mem_range, Set.mem_insert_iff, PostMachine.system, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, hi⟩
    have hm : (l, r) ∈ rulesG B M hS hΓ hσ hSL := by
      rw [← hi]
      exact List.get_mem _ _
    rcases List.mem_cons.1 hm with h | h
    · exact Or.inl h
    · exact Or.inr ((PostMachine.mem_rulesOf _ hQ l r).1 h)
  · intro h
    have hm : (l, r) ∈ rulesG B M hS hΓ hσ hSL := by
      rcases h with h | h
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons_of_mem _ ((PostMachine.mem_rulesOf _ hQ l r).2 h)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
    exact ⟨i, by simp only [FαG, EαG, hi]⟩

/-- **The explicit seed has undecidable fixed-target problem** whenever the source program has undecidable
halting. -/
theorem seedG_undecidable [Primcodable Γ]
    (hund : ¬ ComputablePred fun input : List Γ => (TM1.eval M input).Dom) :
    ¬ ComputablePred fun Q : List (Fin (nG B M hΓ hσ hSL)) =>
      ThueEq (finiteSystem (FG B M hS hΓ hσ hSL) (EG B M hS hΓ hσ hSL)) Q (PG B M hΓ hσ hSL) := by
  letI : Primcodable (AlphaG B M S) := Primcodable.ofEquiv _ (eG B M hΓ hσ hSL)
  haveI : Finite (AlphaG B M S) := Finite.of_equiv _ (eG B M hΓ hσ hSL).symm
  have h1 : ¬ ComputablePred fun Q : List (AlphaG B M S) =>
      ThueEq (PostMachine.system (SupportedTM1Thue.postMachine B M S hS)) Q PostMachine.target := by
    apply not_computablePred_of_manyOneReducible hund
    exact ⟨SupportedTM1Thue.start B M S hS, SupportedTM1Thue.start_computable B M S hS,
      fun input => (SupportedTM1Thue.thue_iff_eval_dom B M S hS input).symm⟩
  have h2 : ¬ ComputablePred fun Q : List (AlphaG B M S) =>
      ThueEq (finiteSystem (FαG B M hS hΓ hσ hSL) (EαG B M hS hΓ hσ hSL)) Q PostMachine.target := by
    intro hdec
    apply h1
    exact hdec.of_eq fun Q => by rw [finiteSystem_rulesG, insert_identity_iff]
  exact (alphabetEmbedding (eG B M hΓ hσ hSL) (FαG B M hS hΓ hσ hSL)
    (EαG B M hS hΓ hσ hSL)).target_undecidable PostMachine.target h2

/-! ### Compression and the host presentation -/

/-- Matiyasevich's first binary word. -/
def U₃G : List (Fin 2) := Compression.U₃ (FG B M hS hΓ hσ hSL) (EG B M hS hΓ hσ hSL)

/-- Matiyasevich's second binary word. -/
def V₃G : List (Fin 2) := Compression.V₃ (FG B M hS hΓ hσ hSL) (EG B M hS hΓ hσ hSL)

/-- The compressed target word. -/
def P₀G : List (Fin 2) :=
  Compression.fullEncode (FG B M hS hΓ hσ hSL) (EG B M hS hΓ hσ hSL) (PG B M hΓ hσ hSL)

theorem baseSystemG_undecidable [Primcodable Γ]
    (hund : ¬ ComputablePred fun input : List Γ => (TM1.eval M input).Dom) :
    ¬ ComputablePred fun Q : List (Fin 2) =>
      ThueEq (baseSystem (U₃G B M hS hΓ hσ hSL) (V₃G B M hS hΓ hσ hSL)) Q (P₀G B M hS hΓ hσ hSL) :=
  (Compression.embeddingOfBridge (FG B M hS hΓ hσ hSL) (EG B M hS hΓ hσ hSL)
    (Compression.priorityBridge_of_contextual Compression.contextualReplacement _ _)).target_undecidable
    _ (seedG_undecidable B M hS hΓ hσ hSL hund)

/-- Their host presentation of the explicit seed. -/
def presG : FP 3 9 :=
  Host.presentation (encodedF (U₃G B M hS hΓ hσ hSL)) (encodedE (V₃G B M hS hΓ hσ hSL))
    (eta (P₀G B M hS hΓ hσ hSL))

/-- **The nine relators.** -/
def relsG : List (WordProblem.Word 3) := Tang.relsOfFP (presG B M hS hΓ hσ hSL)

theorem relsG_length : (relsG B M hS hΓ hσ hSL).length = 9 := Tang.relsOfFP_length _

theorem presG_wordProblem_unsolvable [Primcodable Γ]
    (hund : ¬ ComputablePred fun input : List Γ => (TM1.eval M input).Dom) :
    ¬ ComputablePred (presG B M hS hΓ hσ hSL).wordProblem :=
  Host.wordProblem_unsolvable (encodedDatum (U₃G B M hS hΓ hσ hSL) (V₃G B M hS hΓ hσ hSL)
    (P₀G B M hS hΓ hσ hSL) (Compression.U₃_ne_nil _ _) (Compression.V₃_ne_nil _ _)
    (Compression.fullEncode_ne_nil _ _ _) (baseSystemG_undecidable B M hS hΓ hσ hSL hund))

/-- **The nine relators have undecidable word problem** whenever the source program has undecidable
halting. -/
theorem relsG_undecidable [Primcodable Γ]
    (hund : ¬ ComputablePred fun input : List Γ => (TM1.eval M input).Dom) :
    ¬ ComputablePred fun u : WordProblem.Word 3 => WordProblem.IsTrivial (relsG B M hS hΓ hσ hSL) u :=
  fun h => presG_wordProblem_unsolvable B M hS hΓ hσ hSL hund
    (h.of_eq fun w => (Tang.wordProblem_iff_isTrivial _ w).symm)

end Seed

end Explicit
end Undecidability
