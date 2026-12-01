import QuiverMutation.Collatz.Tern.Quiver
import QuiverMutation.Collatz.AreaTransfer

/-!
# The area transfer for the ternary family

`docs/collatz/BAND-BLUEPRINT.md`, §5 (B4 instantiated). Every mutation word (with endpoint relabelling) of length `d`
from `srcT` to `tgtT n` yields a derivation of `ternWord n` over `ternRels` with at most `d / 4` relator conjugates
(`P = CG3`, generator images `gens3`, infinite order by `gens3_inf`).

* **`tern_transfer`**.
-/

namespace Collatz.Tern

open Tang WordProblem QuiverMutation Collatz

theorem gens3_zpow_inj (j : Fin 6) (n m : ℤ) (h : gens3 j ^ n = gens3 j ^ m) : n = m := by
  have : gens3 j ^ (n - m) = 1 := by rw [zpow_sub, h, mul_inv_cancel]
  have := gens3_inf j _ this
  omega

/-- **Mutation words on the ternary family give derivations of `u_n` of length `≤ d / 4`.** -/
theorem tern_transfer (n : ℕ) (ks : List (Fin 620)) (π : Equiv.Perm (Fin 620))
    (hw : mutateSeq ks srcT = relabel π (tgtT n)) :
    ∃ D : List (Word 6 × Word 6 × Bool), (∀ q ∈ D, q.2.1 ∈ ternRels) ∧
      dval D = FreeGroup.mk (ternWord n) ∧ 4 * D.length ≤ ks.length := by
  unfold srcT tgtT at hw
  obtain ⟨ks', π', hlen, hw'⟩ := cast_wordT tern_size
    (quiverOfSC2 (repNP 5) ternRels (XTP (repNP 5) ternRels))
    (quiverOfSC2 (repNP 5) ternRels (YTP (repNP 5) ternRels (ternWord n))) ks π hw
  obtain ⟨D, hD, hv, hl⟩ := area_of_mutateSeq (repNP 5) ternRels (ternWord n) gens3 relators3_hold
    gens3_zpow_inj hw'
  exact ⟨D, hD, hv, by omega⟩

end Collatz.Tern
