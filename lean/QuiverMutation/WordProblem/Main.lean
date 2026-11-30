import QuiverMutation.WordProblem.Universal
import QuiverMutation.WordProblem.Simulate
import QuiverMutation.WordProblem.Presentation
import QuiverMutation.WordProblem.Computability

/-!
# Track N exports: the Novikov–Boone theorem in many-one complete form

Milestone N8 (second half) of `docs/tang-undecidability/BLUEPRINT-N.md`; the statements are those of
`docs/tang-undecidability/INTERFACE.md` (with `nbGens`, `nbRels`, `nbWord` as `noncomputable def`,
the refinement allowed there: the only noncomputable ingredient is `univTable`).

Chain: `(c.eval n).Dom`
`↔ univTable halts on the input tape of ⟨c, n⟩` (`univTable_spec`, N1)
`↔ (stD 0, tapeVal input) reaches (0, 0) in univMM` (`sim_halts_iff`, N3)
`↔ IsTrivial (presRels univMM) (commWord …)` (`isTrivial_commWord`, N7, via N4–N6).
-/

namespace WordProblem

/-- The modular machine simulating the universal table. -/
noncomputable def univMM : ModMachine := simMachine univTable

/-- Number of generators of the fixed finite presentation. -/
noncomputable def nbGens : ℕ := univMM.quads.length + 4

/-- The fixed finite relator list. -/
noncomputable def nbRels : List (Word nbGens) := presRels univMM

/-- The word `[k, t(α, β)]` for the configuration encoding program `c` on input `n`. -/
noncomputable def nbWord (c : Nat.Partrec.Code) (n : ℕ) : Word nbGens :=
  commWord univMM.quads.length (stD univTable 0)
    (tapeVal univTable (univTable.input (Nat.pair (Encodable.encode c) n)))

theorem nbWord_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ IsTrivial nbRels (nbWord c n) :=
  (univTable_spec c n).trans ((sim_halts_iff univTable _ (input_lt univTable _)).symm.trans
    (isTrivial_commWord univMM _ _).symm)

theorem nbWord_computable : Computable₂ nbWord := by
  have h : Primrec₂ nbWord :=
    (primrec_commWord univMM.quads.length).comp (Primrec.const (stD univTable 0))
      ((primrec_tapeVal univTable).comp ((primrec_input univTable).comp
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)))
  exact h.to_comp

/-- Corollary (many-one completeness of the word problem). -/
theorem novikovBoone : ∃ (k : ℕ) (rels : List (Word k)),
    ∀ A : ℕ → Prop, REPred A →
      ∃ f : ℕ → Word k, Computable f ∧ ∀ n, A n ↔ IsTrivial rels (f n) := by
  refine ⟨nbGens, nbRels, fun A hA => ?_⟩
  let g : ℕ →. ℕ := fun n => (Part.assert (A n) fun _ => Part.some ()).map fun _ => 0
  have hg : Partrec g := Partrec.map hA (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨nbWord c, nbWord_computable.comp (Computable.const c) Computable.id, fun n => ?_⟩
  rw [← nbWord_spec, hc]
  simp [g, Part.assert]

end WordProblem
