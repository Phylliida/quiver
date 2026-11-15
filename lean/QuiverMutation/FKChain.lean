import QuiverMutation.NegPattern
import QuiverMutation.Axioms.FuKeller

/-!
# Changing the initial seed back along a path

`backFrom φ B p v` composes the piecewise-linear maps `φ` backwards along the path `p` from the
seed with exchange matrix `B` (Dehy–Keller's `g†`-vectors [DK, §3] when `φ` is their map, which is
the map `gMut` of [FK, Thm 6.3(e)] for skew-symmetric `B`). Iterating the axiom
`fuKeller_gvec_mutation` backwards along a coherent path (`hasGVecAt_backFrom`) shows that the
`g`-vector of `x_{l;p}` with respect to the initial seed is `backFrom gMut B⁰ p e_l`. At `-B⁰` along
`srcRound n ++ ks` this is `-gmat B⁰ ks e_l` (`backFrom_neg_round`), by uniqueness of `g`-vectors at
the initial seed and the degree computation of `ClusterDegree.lean`.

[DK] R. Dehy, B. Keller, *On the combinatorics of rigid objects in 2-Calabi-Yau categories*,
IMRN 2008 (arXiv:0709.0882; `docs/papers/dehy-keller-0709.0882/main.tex`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The backward composition of the maps `φ (b_t) k` along `p`, starting from the exchange matrix
`B` at the beginning of `p`. -/
def backFrom (φ : Mat n → Fin n → Vec n → Vec n) : Mat n → List (Fin n) → Vec n → Vec n
  | _, [], v => v
  | B, k :: p, v => φ (mutate k B) k (backFrom φ (mutate k B) p v)

lemma isSkew_neg {B0 : Mat n} (h : IsSkew B0) : IsSkew (-B0) := fun i j => by
  simp only [Matrix.neg_apply, h i j]

/-- Iterating [FK, Thm 6.3(e)] backwards along a coherent path. -/
theorem hasGVecAt_backFrom (B0 : Mat n) (hskew : IsSkew B0) (hacyc : IsAcyclic B0)
    (z : Amb n) (hz : IsClusterVar B0 z) :
    ∀ (p q : List (Fin n)), CoherentPath B0 (q ++ p) → ∀ v,
      HasGVecAt (clusOf B0 (q ++ p)) z v →
      HasGVecAt (clusOf B0 q) z (backFrom gMut (mutateSeq q B0) p v) := by
  intro p
  induction p with
  | nil => intro q _ v h; simpa [backFrom] using h
  | cons k p ih =>
    intro q hcoh v h
    have e : q ++ k :: p = (q ++ [k]) ++ p := by simp
    rw [e] at hcoh h
    have h1 := ih (q ++ [k]) hcoh v h
    have h2 := fuKeller_gvec_mutation B0 hskew hacyc (q ++ [k]) k z hz _ h1
    have hcohk : CoherentPath B0 (q ++ [k]) := hcoh.of_prefix (List.prefix_append _ _)
    have hcohq : CoherentPath B0 q := hcohk.of_prefix (List.prefix_append _ _)
    have hinv : clusOf B0 (q ++ [k] ++ [k]) = clusOf B0 q := by
      rw [clusOf_append_singleton, clusOf_append_singleton]
      apply CSeed.mutate_mutate
      · have hs : IsSkew (clusOf B0 q).s.B := by
          rw [clusOf_s, seedOf_B]; exact mutateSeq_isSkew q hskew
        have := hs k k; omega
      · exact (repAt_of_coherent B0 hskew q hcohq).x_ne_zero k
      · exact exch_ne_zero_of_coherent B0 hskew q k hcohk
    rw [hinv] at h2
    have hB : (clusOf B0 (q ++ [k])).s.B = mutate k (mutateSeq q B0) := by
      rw [clusOf_s, seedOf_B, mutateSeq_append]; rfl
    rw [hB] at h2
    have hB' : mutateSeq (q ++ [k]) B0 = mutate k (mutateSeq q B0) := by
      rw [mutateSeq_append]; rfl
    rw [hB'] at h2
    simpa [backFrom] using h2

/-- **The `g`-vectors of `-B⁰` along `srcRound n ++ ks`**: `backFrom gMut (-B⁰) (srcRound n ++ ks) e_l
= -gmat B⁰ ks e_l`. -/
theorem backFrom_neg_round {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (l : Fin n) :
    backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l := by
  set p := srcRound n ++ ks
  have hcoh := coherent_neg_round hskew hup ks
  have h1 := hasGVecAt_self (clusOf (-B0) p) l
  have h2 := hasGVecAt_backFrom (-B0) (isSkew_neg hskew) (isAcyclic_neg hskew hup)
    ((clusOf (-B0) p).x l) ⟨p, l, rfl⟩ p [] (by simpa using hcoh) (simple l) (by simpa using h1)
  have h3 := hasGVecAt_init_gmat (-B0) (isSkew_neg hskew) p hcoh l
  simp only [mutateSeq, List.foldl_nil] at h2
  rw [hasGVecAt_init_unique h2 h3, gmat_neg_round hskew hup]
  ext i; simp

end QuiverMutation
