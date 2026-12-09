import QuiverMutation.FeST.Enum.Frame
import QuiverMutation.FeST.Enum.FibCert

/-!
# From a classification up to mutation to "decomposable or exceptional" (SURF4)
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

/-- Quivers mutation equivalent to one of the eleven exceptional quivers (on the same vertex set). -/
lemma isExceptionalType_of {n : ℕ} {B Q : Mat n} (hQ : (⟨n, Q⟩ : Σ m, Mat m) ∈ exceptional)
    (h : MutEquiv B Q) : IsExceptionalType B :=
  ⟨⟨n, Q⟩, hQ, Equiv.refl _, h⟩

/-- If every connected mutation-finite quiver of order `k` is mutation equivalent to a representative, and
every representative is certified decomposable or exceptional, every connected mutation-finite quiver of
order `k` is decomposable or of exceptional type. -/
theorem small_class {k : ℕ} (hk : 3 ≤ k) {decs : List (ℕ × List Tri)} {excs : List ℕ}
    (hcl : Classified k (decs.map Prod.fst ++ excs))
    (hdec : decs.all (fun p => fibOK k p.1 p.2) = true)
    (hexc : ∀ c ∈ excs, ∃ Q : Mat k, (⟨k, Q⟩ : Σ m, Mat m) ∈ exceptional ∧ MutEquiv (dec k c) Q)
    (B : Mat k) (hB : IsSkew B) (hc : QConn B) (hf : MutFinite B) :
    Decomposable B ∨ IsExceptionalType B := by
  obtain ⟨c, hcm, he⟩ := hcl B hB hc (abs_le_two_of_mutFinite hB hc hk hf) hf
  rcases List.mem_append.1 hcm with h | h
  · left
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have := List.all_eq_true.1 hdec p hp
    exact me_decomposable he (decomposable_of_fibOK this)
  · right
    obtain ⟨Q, hQ, hQe⟩ := hexc c h
    exact isExceptionalType_of hQ (he.trans hQe)

end QuiverMutation.FeST.Enum
