import QuiverMutation.WordProblem.Universal
import QuiverMutation.WordProblem.Simulate
import QuiverMutation.WordProblem.Presentation

open WordProblem

-- the N8 chain, as a smoke test of compatibility
example (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔
      IsTrivial (presRels (simMachine univTable))
        (commWord (simMachine univTable).quads.length (stD univTable 0)
          (tapeVal univTable (univTable.input (Nat.pair (Encodable.encode c) n)))) := by
  rw [univTable_spec, ← sim_halts_iff univTable _ (input_lt univTable _), isTrivial_commWord]
