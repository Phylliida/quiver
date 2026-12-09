import QuiverMutation.FeST.Enum.Frame
import QuiverMutation.FeST.Enum.Reps

/-!
# Order 2 (SURF4): a connected quiver on two vertices with entries in `[-2, 2]` is a relabelling of
`A₂` (`b = 1`) or of the Kronecker quiver (`b = 2`).
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

lemma mat2_ext {R S : Mat 2} (h01 : R 0 1 = S 0 1) (hR : IsSkew R) (hS : IsSkew S) : R = S := by
  have r00 := hR 0 0; have r11 := hR 1 1; have r10 := hR 0 1
  have s00 := hS 0 0; have s11 := hS 1 1; have s10 := hS 0 1
  funext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

theorem classified2 : Classified 2 reps2 := by
  intro R hR hc hr _
  have h01 : R 0 1 ≠ 0 := by
    obtain ⟨u, w, hu, hw, huw⟩ := exists_edge_out hc (fun x => x = 0) (a := 0) (b := 1) rfl (by decide)
    have hu' : u = 0 := hu
    have hw' : w ≠ 0 := hw
    subst hu'
    have : w = 1 := by fin_cases w <;> simp_all
    subst this; exact huw
  have hb := abs_le.1 (hr 0 1)
  have hd1 : IsSkew (dec 2 1114) := by decide
  have hd2 : IsSkew (dec 2 1058) := by decide
  have v1 : dec 2 1114 0 1 = 1 := by decide
  have v2 : dec 2 1058 0 1 = 2 := by decide
  have mem1 : (1114 : ℕ) ∈ reps2 := by decide
  have mem2 : (1058 : ℕ) ∈ reps2 := by decide
  have swapped : ∀ S : Mat 2, IsSkew S → (relabel (Equiv.swap 0 1) S) 0 1 = -S 0 1 := by
    intro S hS; simp only [relabel_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hS 0 1
  have rel_skew : ∀ S : Mat 2, IsSkew S → IsSkew (relabel (Equiv.swap 0 1) S) := fun S hS i j => hS _ _
  have key : R 0 1 = 1 ∨ R 0 1 = 2 ∨ R 0 1 = -1 ∨ R 0 1 = -2 := by omega
  rcases key with h | h | h | h
  · exact ⟨1114, mem1, [], 1, mat2_ext (by simp [mutateSeq, h, v1]) hR hd1⟩
  · exact ⟨1058, mem2, [], 1, mat2_ext (by simp [mutateSeq, h, v2]) hR hd2⟩
  · refine ⟨1114, mem1, [], Equiv.swap 0 1, mat2_ext ?_ hR (rel_skew _ hd1)⟩
    rw [swapped _ hd1, v1]; simpa [mutateSeq] using h
  · refine ⟨1058, mem2, [], Equiv.swap 0 1, mat2_ext ?_ hR (rel_skew _ hd2)⟩
    rw [swapped _ hd2, v2]; simpa [mutateSeq] using h

end QuiverMutation.FeST.Enum
