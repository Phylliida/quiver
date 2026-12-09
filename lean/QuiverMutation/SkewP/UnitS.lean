import QuiverMutation.SkewP.UnitAlgoCompleteS
import QuiverMutation.SkewP.UnitAlgoCostS

/-!
# The UNIT branch for skew-symmetrizable inputs: summary (SKEWP, M3)

`decideUnitCS B` (`UnitAlgoDefsS.lean`) is the library's one-vertex extension algorithm with the guard
`|b_ij| ≤ 4` and source-game fuel `n^8 + 1`. It reads only `B`.

* `decideUnitCS_sound` (unconditional): for skew-symmetrizable `B`, a `true` answer means `B` is mutation-acyclic.
* `decideUnitCS_complete` (unconditional): on an input with a companion system `CompSysS ds B`, it answers `true`.
* `compSysS_of_st` (staged on `STAllS`): inputs mutation-equivalent to a connected upper labelled skew-symmetrizable
  `Q₀` with `symz d Q₀` positive semidefinite (finite or affine type) have a companion system.
* `cost_decideUnitCS_le` (unconditional): cost `≤ 64 (n+2)^14 (s+1) ≤ (n + s + 3)^19`, `s = size (maxAbs B)`.
* `decideUnitCS_true_st` (staged): the combination of the last two.
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ}

lemma isSymz_relabel {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) (σ : Equiv.Perm (Fin n)) :
    IsSymz (d ∘ σ) (relabel σ B) :=
  ⟨fun i => h.pos (σ i), fun i j => by simp only [Function.comp_apply, relabel_apply]; exact h.2 _ _⟩

/-- **Completeness of the UNIT branch on finite/affine skew-symmetrizable classes** (staged on `STAllS`). -/
theorem decideUnitCS_true_st (hST : STAllS) {d : Fin n → ℤ} {B Q0 : Mat n} (h : IsSymz d Q0)
    (hup : UpperLabelled Q0) (hconn : IsConnected Q0) (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (hn : 0 < n)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks Q0 = relabel π B) :
    (decideUnitCS B).val = true := by
  obtain ⟨C⟩ := compSysS_of_st hST h hup hconn hpsd hn hks
  have hB : B = relabel π.symm (mutateSeq ks Q0) := by rw [hks, relabel_symm]
  have hBs : IsSymz (d ∘ π.symm) B := by rw [hB]; exact isSymz_relabel (h.mutateSeq ks) π.symm
  exact decideUnitCS_complete B hBs C

end QuiverMutation.SkewP
