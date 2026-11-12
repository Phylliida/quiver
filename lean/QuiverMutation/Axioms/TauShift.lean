import QuiverMutation.Spectral

/-!
# Axiom: Lemma `tau-shift` (only sketched in the writeup)

**This is a claim of the writeup whose proof is only sketched** (via cluster categories: seeds
correspond to cluster-tilting objects of `D^b(mod kQ₀)/τ⁻¹[1]` [BMRRT, CK2, ST Thm 9.1], `τ_C` is an
autoequivalence preserving exchange matrices, and on module cluster-tilting objects `g`-vectors are
classes in the basis of projectives, so `C_{τ⁻¹t} = Φ⁻¹ C_t` [NZ Thm 1.2]). The conventions in the
last step were not checked. Only Theorem B uses it; Theorems B′ and D avoid it.

Let `Q₀` be connected and wild and `t` a seed. There are a seed `t'` with `B^{t'} = B^t` up to
relabelling and seeds `t'_k` (`k ≥ 0`) with `C_{t'_k} = Φ^{-k} C_{t'}` and `B^{t'_k} = B^{t'}`.
-/

namespace QuiverMutation

variable {n : ℕ}

/-- **Lemma `tau-shift`** (sketched in the writeup; flagged claim). -/
axiom tauShift {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B0 ks').B = relabel π (seedOf B0 ks).B ∧
      ∀ k : ℕ, ∃ ksk : List (Fin n),
        (seedOf B0 ksk).C = coxPow (companion_isUnitri B0) (-(k : ℤ)) * (seedOf B0 ks').C ∧
        (seedOf B0 ksk).B = (seedOf B0 ks').B

end QuiverMutation
