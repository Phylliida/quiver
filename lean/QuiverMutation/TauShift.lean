import QuiverMutation.ClusterStab

/-!
# Lemma `tau-shift` (formerly a claim axiom, now a theorem)

Let `Q₀` be connected and wild and `t` a seed. There are a seed `t'` with `B^{t'} = B^t` (up to
relabelling) and seeds `t'_k` (`k ≥ 0`) with `C_{t'_k} = Φ^{-k} C_{t'}` and `B^{t'_k} = B^{t'}`.

Proof (writeup Section `sec:tauproof`): re-root the cluster pattern by source rounds; in the cluster
category this is `τ_C`, and by Lemma D the classes `Φ^m C` stabilize (`tauShift_of_cluster`). The
cluster-category facts are the fields of `ClusterModel` (`clusterModel_exists`).
-/

namespace QuiverMutation

variable {n : ℕ}

/-- **Lemma `tau-shift`**. -/
theorem tauShift {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B0 ks').B = relabel π (seedOf B0 ks).B ∧
      ∀ k : ℕ, ∃ ksk : List (Fin n),
        (seedOf B0 ksk).C = coxPow (companion_isUnitri B0) (-(k : ℤ)) * (seedOf B0 ks').C ∧
        (seedOf B0 ksk).B = (seedOf B0 ks').B := by
  obtain ⟨D, ⟨C⟩⟩ := clusterModel_exists hskew hup hconn hwild
  exact D.tauShift_of_cluster C hskew hup ks

end QuiverMutation
