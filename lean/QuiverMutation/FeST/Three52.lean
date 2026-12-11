import QuiverMutation.FeST.NE

/-!
# The "three" condition of the local criterion for minimal non-decomposable quivers (SURF5c)

`MND.three`: in an MND quiver (`n ≥ 8`) no vertex has three pairwise non-adjacent neighbours (no induced claw);
this is `LocCrit.three`.  Proof: the claw lemma (`MND.claw`) yields an exact pair among the three neighbours,
which `MND.no_exact` excludes.
-/

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- **No induced claw** (the condition `LocCrit.three`). -/
theorem three (v a b c : V) (ha : S v a ≠ 0) (hb : S v b ≠ 0) (hc : S v c ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : S a b ≠ 0 ∨ S b c ≠ 0 ∨ S a c ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨e, he, hx⟩ := h.claw hab hbc hac ha hb hc hn.1 hn.2.1 hn.2.2
  rcases hx with hx | hx | hx
  · exact h.no_exact he hab hx
  · exact h.no_exact he hbc hx
  · exact h.no_exact he hac hx

/-- **At most two in-neighbours** (FeST Cor 5.6, in-part). -/
theorem in_le_two {v a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : 0 < S a v) (hb : 0 < S b v) (hc : 0 < S c v) : False := by
  rcases h.in_triple hab hbc hac ha hb hc with hx | hx | hx
  · exact h.no_exact (Or.inl rfl) hab hx
  · exact h.no_exact (Or.inl rfl) hbc hx
  · exact h.no_exact (Or.inl rfl) hac hx

/-- **At most two out-neighbours** (FeST Cor 5.6, out-part). -/
theorem out_le_two {v a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : S a v < 0) (hb : S b v < 0) (hc : S c v < 0) : False := by
  rcases h.out_triple hab hbc hac ha hb hc with hx | hx | hx
  · exact h.no_exact (Or.inl rfl) hab hx
  · exact h.no_exact (Or.inl rfl) hbc hx
  · exact h.no_exact (Or.inl rfl) hac hx

end MND

end QuiverMutation.FeST
