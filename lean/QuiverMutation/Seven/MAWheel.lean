import QuiverMutation.Seven.SeedMove
import QuiverMutation.Seven.LocalStep

/-! # Realization forces parity on all wheels -/
namespace QuiverMutation.Seven
open FiniteType Patterns
variable {n m : ℕ} {B S : Mat n}

/-- Entrywise naturality on a full subquiver containing the pivot. -/
lemma compMut_sub (B S : Mat n) {f : Fin m → Fin n} (hf : Function.Injective f) (k : Fin m) :
    (compMut S B (f k)).submatrix f f = compMut (S.submatrix f f) (B.submatrix f f) k := by
  funext i j
  simp only [Matrix.submatrix_apply,compMut_apply,hf.eq_iff]

/-- An actual mutation-acyclic graph cannot fail the one-step signing test.
The initial signing can be *any* admissible symmetric one. -/
theorem ma_transport (sk : IsSkew B) (ma : MutationAcyclic B) (ad : Admissible S B)
    (sy : ∀ i j, S i j = S j i) (k : Fin n) :
    Admissible (compMut S B k) (mutate k B) := by
  obtain ⟨Q,ks,π,sq,up,e,_⟩ := exists_acyclic_seed sk ma
  have label : relabel π.symm (seedOf Q ks).B = B := by rw [seedOf_B,e,relabel_symm]
  have seed := admissible_relabel (cGram_admissible sq up ks) π.symm
  rw [label] at seed
  have good := admissible_relabel (gram_step sq up ks (π.symm k)) π.symm
  have eq1 : relabel π.symm (mutate (π.symm k) (seedOf Q ks).B) = mutate k B := by
    rw [show relabel π.symm (mutate (π.symm k) (seedOf Q ks).B) =
      mutate k (relabel π.symm (seedOf Q ks).B) from submatrix_mutate π.symm.injective k _, label]
  have eq2 := compMut_sub (seedOf Q ks).B (cGram Q ks) π.symm.injective k
  change relabel π.symm _ = compMut (relabel π.symm _) (relabel π.symm _) k at eq2
  rw [label] at eq2
  rw [eq1,eq2] at good
  exact move_unique sk ad seed sy (fun _ _ => aT_symm sq up ks _ _) good

/-- The two obligations together are not stronger than the sought theorem.
The second is restricted to steps at which some appropriate signing exists. -/
def LocalTests (n : ℕ) :=
  (∀ B S : Mat n, IsSkew B → IsConnected B → Admissible S B →
    (∀ i j, S i j = S j i) → IsPSD S → corank S = 1 → ¬ Forbidden B →
      ∀ k, LongWheels S B k) ∧
  (∀ B : Mat n, IsSkew B → IsConnected B → LocalAffine B →
    ∀ k, SignedOne (mutate k B) → ¬ Forbidden (mutate k B))

theorem single_iff_local (hn : 0 < n) : SingleDiagram n ↔ LocalTests n := by
  refine ⟨fun e => ⟨?_,?_⟩,fun h => single_of_local hn h.1 h.2⟩
  · intro Q A sk co a s p r free k
    have aff := (e Q sk co).mpr ⟨⟨A,a,s,p,r⟩,free⟩
    have t : Thin Q A := ⟨a,s,p,((corank_one_iff s p).mp r).1⟩
    exact (t.long_iff sk k).mp (ma_transport sk aff.ma a s k)
  · intro Q sk co h k _
    exact ((single_iff_step hn).mp e Q sk co h k).2
end QuiverMutation.Seven
