import QuiverMutation.CK.BraidEquiv
import QuiverMutation.SmallSeed

/-!
# Corollary 1 of the braid-orbit note: the orbit is a complete invariant on mutation-acyclic quivers

`docs/note-braid-orbit-acyclic.md`, Corollary 1. Conventions of S. Fomin, S. Neville, *Cyclically
ordered quivers*, arXiv:2406.03604: `Λ(B)` (`InLambda`) is the set of linear orders whose winding
numbers on chordless cycles are those of a totally proper cyclic ordering, and the companion of
`(B, o)` is `companionAt B o`.

* `braidOrbit_of_inLambda` (the Fomin–Neville fact used by the note, "proper mutations and wiggles
  stay in one orbit", in the form needed): if `B` is mutation equivalent to an upper labelled acyclic
  `A` and `o ∈ Λ(B)`, then `companionAt B o ∈ B_n^± · U_A`. Proof: transport data
  (`isTransport_of_inLambda'`, Theorem P + [FN, Thm 2.14]) and Hurwitz transitivity
  (`braidOrbit_of_transport`).
* `cor1` (**Corollary 1**): for mutation-acyclic `Q₁`, `Q₂` with orders `o₁ ∈ Λ(Q₁)`, `o₂ ∈ Λ(Q₂)`, if
  the companions lie in one signed braid orbit, then `Q₁` and `Q₂` are mutation equivalent.
* `braidOrbit_iff_mutEquiv`: together with the converse, the signed braid orbit of the companion is
  a complete mutation invariant on mutation-acyclic quivers.
-/

namespace QuiverMutation

namespace CK

open Matrix

variable {n : ℕ}

/-- Orders in `Λ` of a mutation-acyclic quiver give transport data from an acyclic seed. -/
lemma transport_of_lambda {m : ℕ} {Q : Mat (m + 1)} (hQ : IsSkew Q) (hMA : MutationAcyclic Q)
    {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda Q o) :
    ∃ A L : Mat (m + 1), IsSkew A ∧ UpperLabelled A ∧ MutEquiv Q A ∧
      IsTransport A (companionAt Q o) L := by
  obtain ⟨A, ks, π, hAs, hAu, hks, hQA⟩ := exists_acyclic_seed hQ hMA
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hAs hAu hks ho
  exact ⟨A, L, hAs, hAu, hQA, hL⟩

/-- **Orders of `Λ` stay in the braid orbit** (the consequence of [FN, Thm `th:braid-vs-COQ-mut`]
used in `docs/note-braid-orbit-acyclic.md`, Corollary 1): if `B` is mutation equivalent to an upper
labelled acyclic `A` and `o ∈ Λ(B)`, then the companion of `(B, o)` lies in `B_n^± · U_A`. -/
theorem braidOrbit_of_inLambda {A B : Mat n} (hA : IsSkew A) (hup : UpperLabelled A)
    (hm : MutEquiv A B) {o : Equiv.Perm (Fin n)} (ho : InLambda B o) :
    CKWild.InBraidOrbit (companion A) (companionAt B o) := by
  rcases n with _ | m
  · refine ⟨simple, .refl, ?_⟩
    ext i; exact isEmptyElim i
  obtain ⟨ks, π, hks⟩ := hm
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hA hup hks ho
  exact braidOrbit_of_transport hA hup (companion_isUnitri _) hL

/-- **Corollary 1** (`docs/note-braid-orbit-acyclic.md`). Let `Q₁`, `Q₂` be mutation-acyclic, with
orders `o₁ ∈ Λ(Q₁)`, `o₂ ∈ Λ(Q₂)` (totally proper orders, [FN]). If the companions `U(Q₁, o₁)` and
`U(Q₂, o₂)` lie in one signed braid orbit, then `Q₁` and `Q₂` are mutation equivalent. -/
theorem cor1 {Q1 Q2 : Mat n} (h1s : IsSkew Q1) (h2s : IsSkew Q2) (h1 : MutationAcyclic Q1)
    (h2 : MutationAcyclic Q2) {o1 o2 : Equiv.Perm (Fin n)} (ho1 : InLambda Q1 o1)
    (ho2 : InLambda Q2 o2) (h : CKWild.InBraidOrbit (companionAt Q1 o1) (companionAt Q2 o2)) :
    MutEquiv Q1 Q2 := by
  rcases n with _ | m
  · exact ⟨[], 1, by ext i; exact isEmptyElim i⟩
  obtain ⟨A1, L1, hA1s, hA1u, hQA1, hL1⟩ := transport_of_lambda h1s h1 ho1
  obtain ⟨A2, L2, hA2s, hA2u, hQA2, hL2⟩ := transport_of_lambda h2s h2 ho2
  -- transport data from `A₁` to `U(Q₂, o₂)`
  obtain ⟨M, hM⟩ := isTransport_of_transport_braidOrbit hA1s hA1u hL1 h
  -- `U_{A₂}` lies in the orbit of `U(Q₂, o₂)`
  have hU2 : IsUnitri (companionAt Q2 o2) := companion_isUnitri _
  have hO2 := InBraidOrbit.symm_companion hA2s hA2u hU2 (braidOrbit_of_transport hA2s hA2u hU2 hL2)
  -- transport data from `A₁` to `U_{A₂}`, then Theorem A
  obtain ⟨N, hN⟩ := isTransport_of_transport_braidOrbit hA1s hA1u hM hO2
  have hre := theoremA_transport _ hA1s hA1u hA2s hA2u hN
  exact (hQA1.trans (CKFin.mutEquiv_of_reflEquiv hre)).trans hQA2.symm

/-- Converse of Corollary 1: mutation-equivalent quivers (one of them mutation-acyclic) have their
`Λ`-companions in one signed braid orbit. -/
theorem braidOrbit_of_mutEquiv {Q1 Q2 : Mat n} (h1s : IsSkew Q1) (h1 : MutationAcyclic Q1)
    {o1 o2 : Equiv.Perm (Fin n)} (ho1 : InLambda Q1 o1) (ho2 : InLambda Q2 o2)
    (hm : MutEquiv Q1 Q2) : CKWild.InBraidOrbit (companionAt Q1 o1) (companionAt Q2 o2) := by
  obtain ⟨A, ks, π, hAs, hAu, hks, hQA⟩ := exists_acyclic_seed h1s h1
  have hO1 := braidOrbit_of_inLambda hAs hAu hQA.symm ho1
  have hO2 := braidOrbit_of_inLambda hAs hAu (hQA.symm.trans hm) ho2
  exact InBraidOrbit.trans' (InBraidOrbit.symm_companion hAs hAu (companion_isUnitri _) hO1) hO2

/-- **The signed braid orbit is a complete mutation invariant on mutation-acyclic quivers**
(`docs/note-braid-orbit-acyclic.md`, Corollary 1 and its converse). For mutation-acyclic `Q₁`, `Q₂`
with orders `o₁ ∈ Λ(Q₁)`, `o₂ ∈ Λ(Q₂)`: `U(Q₂, o₂) ∈ B_n^± · U(Q₁, o₁)` iff `Q₁ ~ Q₂`. -/
theorem braidOrbit_iff_mutEquiv {Q1 Q2 : Mat n} (h1s : IsSkew Q1) (h2s : IsSkew Q2)
    (h1 : MutationAcyclic Q1) (h2 : MutationAcyclic Q2) {o1 o2 : Equiv.Perm (Fin n)}
    (ho1 : InLambda Q1 o1) (ho2 : InLambda Q2 o2) :
    CKWild.InBraidOrbit (companionAt Q1 o1) (companionAt Q2 o2) ↔ MutEquiv Q1 Q2 :=
  ⟨cor1 h1s h2s h1 h2 ho1 ho2, braidOrbit_of_mutEquiv h1s h1 ho1 ho2⟩

end CK

end QuiverMutation
