import QuiverMutation.CKFin.CycDet
import QuiverMutation.CKFin.CycleClass

/-!
# Acyclic quivers of type `Ã`: reflection classes and mutation invariance of `{p, q}` (CKFin)

`IsCycleQ Q p`: the underlying graph of `Q` is one `n`-cycle (`n ≥ 3`) with all weights `1`, and `p`
arrows point in one direction around it (`n − p` in the other).

* `atilde_reflEquiv_iff`: for acyclic `Q`, `Q'` of this shape (with `p`, `p'`), `Q` and `Q'` are reflection
  equivalent iff `{p, n − p} = {p', n − p'}`.
* `atilde_mutEquiv`: if moreover `Q` and `Q'` are mutation equivalent, then `{p, n − p} = {p', n − p'}`.

The invariant is the Coxeter polynomial `(x^p − 1)(x^q − 1)`, here evaluated at `2`
(`chi2_cycQ`), which is constant on mutation-equivalent acyclic quivers (`chi2_eq_of_mutEquiv`).
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-- The underlying graph of `Q` is one `n`-cycle (`n ≥ 3`) with all weights `1`, and (after relabelling the
cycle as `0 — 1 — ⋯ — (n-1) — 0`) `p` of its `n` arrows point in the direction `k → k+1`. -/
def IsCycleQ (Q : Mat n) (p : ℕ) : Prop :=
  3 ≤ n ∧ ∃ (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool), Q = relabel σ (cycQ n s) ∧ pcount s = p

lemma mutEquiv_of_reflTransGen {B B' : Mat n} (h : Relation.ReflTransGen ReflStep B B') :
    ∃ ks : List (Fin n), mutateSeq ks B = B' := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hs ih =>
    obtain ⟨ks, hks⟩ := ih
    obtain ⟨k, -, rfl⟩ := hs
    exact ⟨ks ++ [k], by rw [mutateSeq_append, hks]; rfl⟩

lemma mutEquiv_of_reflEquiv {B B' : Mat n} (h : ReflEquiv B B') : MutEquiv B B' := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨ks, hks⟩ := mutEquiv_of_reflTransGen hπ
  exact ⟨ks, π, hks⟩

lemma isSkew_relabel' {B : Mat n} (hB : IsSkew B) (σ : Equiv.Perm (Fin n)) :
    IsSkew (relabel σ B) := fun i j => hB (σ i) (σ j)

/-- **`Ã` cycles: the reflection class is determined by `{p, q}`.** -/
theorem atilde_reflEquiv_iff {Q Q' : Mat n} {p p' : ℕ} (hQ : IsCycleQ Q p) (hQ' : IsCycleQ Q' p')
    (ha : IsAcyclic Q) (ha' : IsAcyclic Q') : ReflEquiv Q Q' ↔ (p' = p ∨ p' = n - p) := by
  obtain ⟨hn, σ, s, rfl, rfl⟩ := hQ
  obtain ⟨-, σ', s', rfl, rfl⟩ := hQ'
  rw [reflEquiv_relabel_left, reflEquiv_relabel_right]
  have hsk := cycQ_isSkew hn s
  constructor
  · intro h
    have hm := mutEquiv_of_reflEquiv h
    have ha0 : IsAcyclic (cycQ n s) := (isAcyclic_relabel_iff σ _).1 ha
    have ha0' : IsAcyclic (cycQ n s') := (isAcyclic_relabel_iff σ' _).1 ha'
    exact pq_of_chi2 hn (chi2_eq_of_mutEquiv hsk ha0 ha0' hm)
  · rintro (h | h)
    · exact reflEquiv_of_reflTransGen (cycQ_reach hn h.symm)
    · have h1 : ReflEquiv (cycQ n s) (cycQ n (revWord s)) := by
        rw [← relabel_rev_cycQ hn s, reflEquiv_relabel_right]; exact reflEquiv_refl _
      have h2 : pcount (revWord s) = pcount s' := by rw [pcount_revWord, h]
      exact reflEquiv_trans h1 (reflEquiv_of_reflTransGen (cycQ_reach hn h2))

/-- **`Ã` cycles: `{p, q}` is a mutation invariant among acyclic cycles.** -/
theorem atilde_mutEquiv {Q Q' : Mat n} {p p' : ℕ} (hQ : IsCycleQ Q p) (hQ' : IsCycleQ Q' p')
    (ha : IsAcyclic Q) (ha' : IsAcyclic Q') (hm : MutEquiv Q Q') : p' = p ∨ p' = n - p := by
  obtain ⟨hn, σ, s, rfl, rfl⟩ := hQ
  obtain ⟨-, σ', s', rfl, rfl⟩ := hQ'
  have h := chi2_eq_of_mutEquiv (isSkew_relabel' (cycQ_isSkew hn s) σ) ha ha' hm
  rw [chi2_relabel, chi2_relabel] at h
  exact pq_of_chi2 hn h

/-- A quiver with the weights of a cycle is a cycle quiver. -/
lemma eq_cycQ_of_abs (hn : 3 ≤ n) {B : Mat n} (hB : IsSkew B) {s : Fin n → Bool}
    (habs : ∀ i j, |B i j| = |cycQ n s i j|) :
    B = cycQ n (fun k => decide (0 < B k (finRotate n k))) := by
  ext i j
  have h := habs i j
  rw [abs_cycQ hn] at h
  unfold cycQ
  by_cases h1 : j = finRotate n i
  · rw [if_pos (Or.inl h1)] at h
    rw [if_pos h1, h1]
    rw [h1] at h
    rcases abs_eq (zero_le_one) |>.1 h with e | e <;> simp only [e] <;> norm_num
  · by_cases h2 : i = finRotate n j
    · rw [if_pos (Or.inr h2)] at h
      rw [if_neg h1, if_pos h2, h2, hB]
      rw [h2] at h
      have h' : |B j (finRotate n j)| = 1 := by rw [← abs_neg, ← hB]; exact h
      rcases abs_eq (zero_le_one) |>.1 h' with e | e <;> simp only [e] <;> norm_num
    · rw [if_neg (by tauto)] at h
      rw [if_neg h1, if_neg h2]
      exact abs_eq_zero.1 h

end CKFin

end QuiverMutation
