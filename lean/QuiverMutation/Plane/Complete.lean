import QuiverMutation.Plane.AreaBound

/-! # Completeness of exact wall descent

The order-specific result works at *any* transported order and for every
anchor. The driver theorem specializes that result to the winding-order
selector. No approximation loop, fallback reducer or geometric hypothesis
is used in the headline iff.
-/
namespace QuiverMutation.Plane
open Matrix
variable {n : ℕ} {Q B L : Mat n} {σ : Equiv.Perm (Fin n)}

theorem transported_laws (hs : IsSkew Q) (hu : UpperLabelled Q) (hc : IsConnected Q)
    (hw : IsWild Q) (sd : SpectralData Q) (tr : IsTransport Q (companionAt B σ) L) (z : Fin n) :
    Laws (companionAt B σ) (heightRow (companionAt B σ) z sd.ρ) (oracle (companionAt B σ) z)
      (box n (maxAbs B)) := by
  have ht : IsUnitri (companionAt B σ) := companion_isUnitri _
  obtain ⟨A, anchor⟩ := axis_exists hs hu hc hw sd tr ht z
  exact (anchored_atlas ⟨hs,hu,hc,hw⟩ A (z := z) anchor).laws ht (oracle_spec hs hu sd tr.1 ht z)

/-- Every transported order on a connected wild acyclic seed is reduced
successfully with the computed box and fuel. The input is connected. -/
theorem reduce_complete (hb : IsSkew B) (conn : IsConnected B) (hs : IsSkew Q)
    (hu : UpperLabelled Q) (hc : IsConnected Q) (hw : IsWild Q) (sd : SpectralData Q)
    (tr : IsTransport Q (companionAt B σ) L) (z : Fin n) :
    let U := companionAt B σ
    let J := box n (maxAbs B)
    ∃ V, reduce U (oracle U z) J (levels U z J) = some V ∧ Dyadic.isConnectedB (V + Vᵀ) = true := by
  apply reduce_of_laws hs hu sd tr.1 z (transported_laws hs hu hc hw sd tr z)
  rw [DecideW.transpose_sub_companionAt hb];exact isConnected_relabel conn σ

theorem transport_laws : TransportLaws := by
  intro m B Q L σ _ hs hu hc hw sd tr
  exact transported_laws hs hu hc hw sd tr 0

theorem component_iff (hb : IsSkew B) (hc : IsConnected B) :
    component B = true ↔ MutationAcyclic B :=
  ⟨component_sound hb, component_of_laws transport_laws hb hc⟩

/-- **Two-sided correctness** for the staged driver, including disconnected
and empty quivers. Its wild branch uses the exact height `A+F` even on walls. -/
theorem staged_iff (hb : IsSkew B) : staged B = true ↔ MutationAcyclic B :=
  staged_iff_of_laws transport_laws hb

theorem staged_complete (hb : IsSkew B) (h : MutationAcyclic B) : staged B = true :=
  (staged_iff hb).mpr h

theorem staged_false_iff (hb : IsSkew B) : staged B = false ↔ ¬ MutationAcyclic B := by
  rw [←staged_iff hb];simp

end QuiverMutation.Plane
