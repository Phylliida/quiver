import QuiverMutation.Seven.Slotted

/-! # The induced subdivision theorem -/
namespace QuiverMutation.Seven
variable {n m : ℕ} {B : Mat n} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}

/-- All the strings can be reduced one after another. Only the principal
submatrix on the marked labels has to equal the template in the result. -/
theorem Fits.reduce (g : Fits B Q H L) (sk : IsSkew B) (sq : IsSkew Q) :
    ∃ ks : List (Fin n), ks.length ≤ ∑ i ∈ H, (3*(L.len i-2)+1) ∧
      (mutateSeq ks B).submatrix L.e L.e = Q := by
  induction H using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨[],by simp,by funext i j;exact g.core i j (by simp) (by simp)⟩
  | @insert k H hk ih =>
    obtain ⟨r,len,h⟩ := g.erase (Finset.mem_insert_self k H) sk sq
    rw [Finset.erase_insert hk] at h
    obtain ⟨s,l,e⟩ := ih h (mutateSeq_isSkew _ sk)
    refine ⟨r++s,?_,?_⟩
    · rw [List.length_append,Finset.sum_insert hk];exact Nat.add_le_add len l
    rw [mutateSeq_append];exact e

theorem Outside.stretch (bad : Outside Q) (hm : 0 < m) (sq : IsSkew Q) (sk : IsSkew B)
    (sub : Stretch B Q H) : Outside B := by
  obtain ⟨L,g⟩ := sub
  obtain ⟨ks,_,e⟩ := g.reduce sk sq
  exact bad.lift hm ks L.e.injective e

/-- Ordinary induced occurrences are the zero-slot case. -/
theorem stretch_empty : Stretch B Q ∅ ↔ ∃ e : Fin m ↪ Fin n, B.submatrix e e = Q := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L.e,by funext i j;exact h.core i j (by simp) (by simp)⟩
  · rintro ⟨e,h⟩
    exact ⟨⟨e,fun k _ => e k,fun _ => 0⟩,fun i j _ _ => congrFun (congrFun h i) j,
      by simp, by simp, by simp⟩
end QuiverMutation.Seven
