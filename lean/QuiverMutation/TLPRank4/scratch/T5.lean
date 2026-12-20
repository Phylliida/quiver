import QuiverMutation.TLPRank4.Frozen
namespace QuiverMutation.TLP
open Matrix QuiverMutation QuiverMutation.COQ
variable {n : ℕ}
lemma square_chordless {M : Mat n} {x a y b : Fin n} (h1 : x ≠ a) (h2 : x ≠ y) (h3 : x ≠ b)
    (h4 : a ≠ y) (h5 : a ≠ b) (h6 : y ≠ b) (hxa : M x a ≠ 0) (hay : M a y ≠ 0) (hyb : M y b ≠ 0)
    (hbx : M b x ≠ 0) (hxy : M x y = 0) (hyx : M y x = 0) (hab : M a b = 0) (hba : M b a = 0) :
    IsChordlessCycle M ![x, a, y, b] := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact hxa
    · exact hay
    · exact hyb
    · exact hbx
  · intro i j hij hj hi
    have key : ∀ i j : Fin 4, i ≠ j → j ≠ finRotate 4 i → i ≠ finRotate 4 j →
        (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by decide
    rcases key i j hij hj hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hyx
    · exact hab
    · exact hba
end QuiverMutation.TLP
