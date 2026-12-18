import QuiverMutation.Seven.NoExtension
import QuiverMutation.Seven.Subdiagram

/-! # Mutation-finiteness of acyclic quivers

Do not confuse `MutFinite` (finitely many exchange matrices on fixed labels)
with `TwoFinite` (finite cluster type). The rank hypothesis is essential:
every rank two quiver is mutation-finite. -/
namespace QuiverMutation.Seven
open AffClass FeST FiniteType
variable {n : ℕ} {B Q : Mat n}

lemma mutFinite_of_equiv (fin : MutFinite B) (hm : MutEquiv B Q) : MutFinite Q := by
  obtain ⟨ks,π,eq⟩ := hm.symm
  exact MutFinite.of_gmutateSeq_eq ks π eq fin

lemma finite_acyclic (sk : IsSkew B) (up : UpperLabelled B) (ps : IsPSD (cartan B)) :
    MutFinite B := by
  apply mutFinite_of_bounded
  intro ks i j
  have h := abs_B_le_two sk up ks ps i j
  rw [seedOf_B] at h; exact h

lemma psd_of_mutFinite (sk : IsSkew B) (up : UpperLabelled B) (conn : IsConnected B)
    (hn : 3 ≤ n) (fin : MutFinite B) : IsPSD (cartan B) := by
  by_cases pd : PosDef (cartan B)
  · intro x;by_cases hx : x = 0
    · simp [hx,bil]
    · exact (pd x hx).le
  have bound : ∀ i j, |B i j| ≤ 2 := (fest_thm_2_6 B sk conn hn).mp fin []
  obtain ⟨m,hm,f,hf,c,a⟩ := affine_subdiagram sk bound pd
  have le : m ≤ n := by simpa using Fintype.card_le_of_injective f hf
  rcases le.lt_or_eq with lt|eq
  · exact (no_affine_sub sk up conn fin hm lt hf c a).elim
  · subst m
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    exact (psd_relabel_iff σ).mp (psd_of_isAffOrient a)

/-- Type test before naming the underlying diagram. -/
theorem mutFinite_iff_psd (sk : IsSkew B) (ac : IsAcyclic B) (conn : IsConnected B)
    (hn : 3 ≤ n) : MutFinite B ↔ IsPSD (cartan B) := by
  obtain ⟨σ,up⟩ := ac
  have hm : MutEquiv (relabel σ B) B := ⟨[],σ,rfl⟩
  constructor
  · intro fin
    exact (psd_relabel_iff σ).mp (psd_of_mutFinite (isSkew_relabel sk σ) up
      (isConnected_relabel conn σ) hn (mutFinite_of_equiv fin hm.symm))
  · intro ps
    exact mutFinite_of_equiv (finite_acyclic (isSkew_relabel sk σ) up ((psd_relabel_iff σ).mpr ps)) hm

/-- Seven, arXiv:0804.1456, Theorem 3.5, skew-symmetric case. -/
theorem theorem_3_5 (sk : IsSkew B) (ac : IsAcyclic B) (conn : IsConnected B)
    (hn : 3 ≤ n) : MutFinite B ↔ Gabriel.IsDynOrient B ∨ IsAffOrient B := by
  rw [mutFinite_iff_psd sk ac conn hn]
  constructor
  · intro ps
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rcases trichotomy sk conn with h|h|⟨x,hx⟩
    · exact .inl h
    · exact .inr h
    · exact absurd hx (not_lt.mpr (ps x))
  · rintro (d|a)
    · intro x; by_cases hx : x = 0
      · simp [hx,bil]
      · exact (posDef_of_isDynOrient d x hx).le
    · exact psd_of_isAffOrient a

/-- In rank at least three, having thin admissible companions everywhere is
exactly mutation-acyclicity plus finiteness of the mutation class. -/
theorem everywhere_iff_finite (sk : IsSkew B) (conn : IsConnected B) (hn : 3 ≤ n) :
    Everywhere B ↔ MutationAcyclic B ∧ MutFinite B := by
  constructor
  · intro h
    obtain ⟨Q,sq,up,ps,hm⟩ := (everywhere_iff sk conn (by omega)).mp h
    exact ⟨acyclic_of_orbit sk h,mutFinite_of_equiv (finite_acyclic sq up ps) hm.symm⟩
  · rintro ⟨yes,fin⟩
    obtain ⟨Q,_,_,sq,up,_,hm⟩ := exists_acyclic_seed sk yes
    exact (everywhere_iff sk conn (by omega)).mpr ⟨Q,sq,up,
      psd_of_mutFinite sq up (conn_of_class conn hm) hn (mutFinite_of_equiv fin hm),hm⟩

/-- One can replace the two promised properties in 3.3 by three familiar
mutation-invariant predicates. -/
theorem affine_iff_finite (sk : IsSkew B) (conn : IsConnected B) (hn : 3 ≤ n) :
    AffineClass B ↔ MutationAcyclic B ∧ MutFinite B ∧ ¬TwoFinite B := by
  rw [affine_iff_everywhere sk conn (by omega),everywhere_iff_finite sk conn hn,and_assoc]
end QuiverMutation.Seven
