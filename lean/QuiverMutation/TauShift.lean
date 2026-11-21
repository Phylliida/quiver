import QuiverMutation.Comb.TauShift
import QuiverMutation.Perron

/-!
# Lemma `tau-shift` (formerly a claim axiom, now a theorem)

Let `Q₀` be connected and wild and `t` a seed. There are a seed `t'` with `B^{t'} = B^t` (up to
relabelling) and seeds `t'_k` (`k ≥ 0`) with `C_{t'_k} = Φ^{-k} C_{t'}` and `B^{t'_k} = B^{t'}`.

Proof (writeup Section `sec:tauproof`): re-root the cluster pattern by reversed source rounds; on
`d`-vectors this is the class-level `τ_C⁻¹` (Theorem F2, `Comb/Reroot.lean`), and the classes
`Φ^m d`, hence `Φ^m C`, stabilize (`Comb/TauShift.lean`, `tauShift_of_tclassSep`). The only input
from wildness is `TclassSep B⁰` (no transjective class is minus another), which holds because the
Perron functional `p` is positive on the transjective classes (`tclassSep`). No cluster category
is used (axiom-removal milestone M-A4).
-/

namespace QuiverMutation

variable {n : ℕ}

/-- For connected wild `B⁰` no transjective class is minus another one: `p > 0` on all of them
(`pF_tclass_pos`). -/
theorem tclassSep {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) : TclassSep B0 := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  intro a b i j h
  have h1 := pF_tclass_pos hskew hup sd a i
  have h2 := pF_tclass_pos hskew hup sd b j
  rw [h, ev_neg] at h1
  linarith

/-- **Lemma `tau-shift`**. -/
theorem tauShift {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B0 ks').B = relabel π (seedOf B0 ks).B ∧
      ∀ k : ℕ, ∃ ksk : List (Fin n),
        (seedOf B0 ksk).C = coxPow (companion_isUnitri B0) (-(k : ℤ)) * (seedOf B0 ks').C ∧
        (seedOf B0 ksk).B = (seedOf B0 ks').B :=
  tauShift_of_tclassSep hskew hup (tclassSep hskew hup hconn hwild) ks

end QuiverMutation
