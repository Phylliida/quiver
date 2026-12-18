import QuiverMutation.Plane.V7.Double
import QuiverMutation.Plane.Laurent.Seed
import QuiverMutation.AffClass.Converse

/-! The class-level reduction is separate from recognizing the class.
`Laurent.sym` is the existing tree signing. No new affine recognition
criterion, search for a projected order or solver is invoked here. -/
namespace QuiverMutation.Plane.V7
open AffClass
variable {m : ℕ} {B Q : Mat (m+1)}

/-- Mutation class of an acyclic Dynkin or extended Dynkin orientation.
`UpperLabelled` matters: not every orientation of an affine cycle is acyclic. -/
def FiniteOrAffine {n : ℕ} (B : Mat n) : Prop :=
  ∃ Q : Mat n, IsSkew Q ∧ UpperLabelled Q ∧
    (Gabriel.IsDynOrient Q ∨ IsAffOrient Q) ∧ MutEquiv Q B

lemma realization_psd (sk : IsSkew Q) (co : IsConnected Q)
    (ty : Gabriel.IsDynOrient Q ∨ IsAffOrient Q) : IsPSD (cartan Q) := by
  rcases ty with h|h
  · have hp := (posDef_iff_isDynOrient sk co).2 h
    intro x
    by_cases hx : x = 0
    · simp [hx,bil]
    exact (hp x hx).le
  · exact psd_of_isAffOrient h

/-- The tree signing detects the type of any acyclic realization. -/
theorem signing_psd_iff (sk : IsSkew B) (co : IsConnected B) (sq : IsSkew Q)
    (up : UpperLabelled Q) {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))}
    (e : mutateSeq ks Q = relabel π B) : IsPSD (Laurent.sym B) ↔ IsPSD (cartan Q) := by
  obtain ⟨o,ho,eq⟩ := Laurent.seed_label sq up e
  constructor
  · intro hs
    obtain ⟨L,tr⟩ := isTransport_of_inLambda' sq up e ho
    by_contra neg
    exact Laurent.not_psd sk co ho sq up tr neg hs
  · intro hq
    apply (Laurent.signed_label sk co ho).psd
    rw [eq]
    intro x
    rw [bil_relabel]
    exact cGram_psd ks hq _

/-- No PSD assumption on the input. In particular, the negative verdict
of a class test alone does not refute mutation-acyclicity in wild type. -/
theorem class_iff (sk : IsSkew B) (co : IsConnected B) :
    FiniteOrAffine B ↔ MutationAcyclic B ∧ IsPSD (Laurent.sym B) := by
  constructor
  · rintro ⟨Q,sq,up,ty,ks,π,e⟩
    have ma := mutationAcyclic_of_mutateSeq up.isAcyclic ks π e
    have conn : IsConnected Q := by
      apply isConnected_of_mutateSeq_eq co (ks := ks.reverse.map π) (π := π.symm)
      rw [← relabel_symm π B, ←relabel_mutateSeq, ←e, List.map_map]
      simp [mutateSeq_reverse]
    exact ⟨ma,(signing_psd_iff sk co sq up e).2 (realization_psd sq conn ty)⟩
  · rintro ⟨yes,ps⟩
    obtain ⟨Q,ks,π,sq,up,e,ms,σ,g⟩ := exists_acyclic_seed sk yes
    have conn := isConnected_of_mutateSeq_eq co g
    have hp := (signing_psd_iff sk co sq up e).1 ps
    refine ⟨Q,sq,up,?_,ks,π,e⟩
    rcases trichotomy sq conn with h | h | ⟨x,hx⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hx (not_lt.mpr (hp x))

/-- v7 `dispatch7`: on the PSD branch it suffices to decide class membership. -/
theorem psd_handoff (sk : IsSkew B) (co : IsConnected B) (ps : IsPSD (Laurent.sym B)) :
    MutationAcyclic B ↔ FiniteOrAffine B := by
  rw [class_iff sk co, and_iff_left ps]

/-- The multiplicity, mixed-cycle and twin-neighbor guards are necessary
at every point along the normalization, including away from the chosen cycle. -/
theorem guard_of_psd_yes (sk : IsSkew B) (co : IsConnected B) (ps : IsPSD (Laurent.sym B))
    (yes : MutationAcyclic B) (ms : List (Fin (m+1))) : Guard (mutateSeq ms B) := by
  obtain ⟨Q,ks,π,sq,up,e,ls,σ,g⟩ := exists_acyclic_seed sk yes
  have eq : mutateSeq (ks ++ ms.map π.symm) Q = relabel π (mutateSeq ms B) := by
    rw [mutateSeq_append,e,←relabel_mutateSeq,List.map_map]
    simp
  obtain ⟨C⟩ := compSys_of sq up (isConnected_of_mutateSeq_eq co g)
    ((signing_psd_iff sk co sq up e).1 ps) (Nat.succ_pos _) eq
  obtain ⟨r,hr⟩ := C.base
  exact guard_of_admissible (mutateSeq_isSkew ms sk) (C.adm []) (C.sym []) (C.psd []) hr
end QuiverMutation.Plane.V7
