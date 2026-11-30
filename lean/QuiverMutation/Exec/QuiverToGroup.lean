import Mathlib.Computability.RE
import QuiverMutation.Tang.REMutEquiv
import QuiverMutation.WordProblem.Main

/-!
# Mutation equivalence reduces to the word problem of the Novikov–Boone group

The converse direction of Tang's reduction: for each `N`, mutation equivalence of pairs of `N × N`
quivers many-one reduces (computably) to the word problem of the fixed finite presentation
`WordProblem.nbRels` on `WordProblem.nbGens` generators (Track N).

* `primrec_mutEquivTest₂`: the test `Tang.mutEquivTest B B' n` is primitive recursive in
  `((B, B'), n)` (the proof of `Tang.primrec_mutEquivTest` with `B₀` as an argument).
* `rePred_mutEquiv₂`: mutation equivalence of pairs is r.e. (unbounded search, as in
  `Tang.rePred_mutEquiv`).
* `mutEquiv_to_word`: a code `c` for the semi-decider (Mathlib's `Nat.Partrec.Code.exists_code`), then
  `f (B, B') = nbWord c (encode (B, B'))` with `WordProblem.nbWord_spec`, `WordProblem.nbWord_computable`.

**No explicit `f` yet.** A concrete `def f` would need two things that do not exist today:
1. `WordProblem.nbWord` is a `noncomputable def` (through `univTable`/`univCode`); it becomes computable
   only after milestones E1–E6 of `docs/executable/BLUEPRINT-E.md` (explicit universal program).
2. An explicit `Nat.Partrec.Code` for `mutEquivSearch N` (the one used here comes from
   `Nat.Partrec.Code.exists_code`, an existential). Writing it by hand means decoding the `Primcodable`
   encodings of `Mat N × Mat N` and of the witness `(ks, σ)`, integer arithmetic for `mutateSeq`, the
   bijectivity and equality tests, and `rfind`, all as `Nat.Partrec.Code` terms with `eval` lemmas,
   i.e. a data-level twin of the needed part of Mathlib's `Primrec` library (estimate 1–2k lines).
-/

namespace Exec

open QuiverMutation Tang Encodable

/-- The test of `Tang.mutEquiv_iff_test`, with both quivers as arguments, is primitive recursive. -/
theorem primrec_mutEquivTest₂ (N : ℕ) :
    Primrec₂ (fun (p : Mat N × Mat N) (n : ℕ) => mutEquivTest p.1 p.2 n) := by
  have hbij : Primrec fun σ : Fin N → Fin N => decide (Function.Bijective σ) :=
    Primrec.dom_finite _
  -- the relabelled second matrix `B'_σ`
  have hrel : Primrec fun y : ((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      ((fun a b => y.1.1.2 (y.2.2 a) (y.2.2 b)) : Mat N) := by
    refine primrec_mat_of_entry ?_
    have hσ : Primrec fun r : ((((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N))) × Fin N) ×
        Fin N => r.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact primrec_mat_entry
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.fin_app.comp hσ (Primrec.snd.comp Primrec.fst)) (Primrec.fin_app.comp hσ Primrec.snd)
  -- the mutated first matrix
  have hseq : Primrec fun y : ((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      mutateSeq y.2.1 y.1.1.1 :=
    (primrec_mutateSeq N).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have heq : Primrec fun y : ((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      decide (mutateSeq y.2.1 y.1.1.1 = fun a b => y.1.1.2 (y.2.2 a) (y.2.2 b)) :=
    PrimrecPred.decide (Primrec.eq.comp hseq hrel)
  have hg : Primrec₂ fun (p : (Mat N × Mat N) × ℕ) (x : List (Fin N) × (Fin N → Fin N)) =>
      decide (Function.Bijective x.2) &&
        decide (mutateSeq x.1 p.1.1 = fun a b => p.1.2 (x.2 a) (x.2 b)) :=
    (Primrec.and.comp (hbij.comp (Primrec.snd.comp Primrec.snd)) heq).to₂
  have h := Primrec.option_casesOn
    (o := fun p : (Mat N × Mat N) × ℕ => decodeWP N p.2)
    (Primrec.decode.comp Primrec.snd) (Primrec.const false) hg
  refine h.of_eq fun p => ?_
  simp only [mutEquivTest]
  rcases decodeWP N p.2 with _ | ⟨ks, σ⟩ <;> rfl

/-- The semi-decider: search for a witness `(ks, σ)`. -/
def mutEquivSearch (N : ℕ) (p : Mat N × Mat N) : Part ℕ :=
  Nat.rfind fun n => Part.some (mutEquivTest p.1 p.2 n)

theorem partrec_mutEquivSearch (N : ℕ) : Partrec (mutEquivSearch N) :=
  Partrec.rfind (primrec_mutEquivTest₂ N).to_comp.partrec₂

theorem mutEquivSearch_dom {N : ℕ} (p : Mat N × Mat N) :
    (mutEquivSearch N p).Dom ↔ MutEquiv p.1 p.2 := by
  rw [mutEquivSearch, Nat.rfind_dom, mutEquiv_iff_test]
  constructor
  · rintro ⟨n, hn, -⟩
    exact ⟨n, Part.mem_some_iff.1 hn |>.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Part.mem_some_iff.2 hn.symm, fun _ => trivial⟩

/-- **Mutation equivalence of pairs of quivers is r.e.** -/
theorem rePred_mutEquiv₂ (N : ℕ) : REPred (fun p : Mat N × Mat N => MutEquiv p.1 p.2) :=
  (Partrec.dom_re (partrec_mutEquivSearch N)).of_eq fun p => mutEquivSearch_dom p

/-- The code of a pair (with the `Primcodable` structure of `Mat N × Mat N`). -/
def encodePair (N : ℕ) (p : Mat N × Mat N) : ℕ := @encode (Mat N × Mat N) Primcodable.toEncodable p

/-- **Mutation equivalence reduces to the word problem of the fixed Novikov–Boone group.** -/
theorem mutEquiv_to_word (N : ℕ) :
    ∃ f : Mat N × Mat N → WordProblem.Word WordProblem.nbGens, Computable f ∧
      ∀ B B', MutEquiv B B' ↔ WordProblem.IsTrivial WordProblem.nbRels (f (B, B')) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (partrec_mutEquivSearch N)
  refine ⟨fun p => WordProblem.nbWord c (encodePair N p),
    WordProblem.nbWord_computable.comp (Computable.const c) Computable.encode, fun B B' => ?_⟩
  rw [← WordProblem.nbWord_spec, hc, ← mutEquivSearch_dom (B, B')]
  simp only [encodePair, @encodek _ Primcodable.toEncodable, Part.coe_some, Part.bind_some,
    Part.map_Dom]

end Exec

/-
Axiom check (`lean/scratch-Q2G/Axioms.lean`, 2026-11-30): `mutEquiv_to_word`, `rePred_mutEquiv₂`,
`primrec_mutEquivTest₂` depend on [propext, Classical.choice, Quot.sound]. The requested statement is
restated there verbatim as an `example` and accepted.
-/
