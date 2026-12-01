import QuiverMutation.Collatz.AffineTwoGen
import QuiverMutation.Collatz.DistanceUpper196
import QuiverMutation.Tang.MetricSC2

/-!
# Mutation distance on the 196-vertex exported Collatz family

`docs/collatz/DISTANCE-BLUEPRINT.md`, §7. The exported family `collatzSourceSC2`, `collatzTargetBinSC2 n`
(`Collatz/QuiverSC2.lean`, `Collatz/Fast2.lean`; the two-generator form `twoGenRels collatzRels`, letters `repNP 1`,
`NSC2 (twoGenRels collatzRels) = 196` by `collatzSC2_size`):

* **`collatz196_distance_lower`**: every mutation word (with relabelling) from the source to the target of `n` has
  length `≥ 8 T(n) − 4` (`collatz196_distance_lower_cdist`: `8 δ(n) + 4 ≤ ks.length`);
* `collatz196_distance_upper` (`Collatz/DistanceUpper196.lean`): some word has length `≤ 374 400 · S(n)²`;
* **`collatz196_distance`**: both; `collatz196_distance_fin`: the same on `Fin 196` (`src196`, `tgt196 n`, casts of
  the exported matrices), with `collatz196_iff`.

The lower-bound chain is that of the 388-vertex family with D4 replaced by `refl_len_ge_collatz2` (the affine action
through the Higman–Neumann–Neumann coding, `Collatz/AffineTwoGen.lean`); D1 (`Tang.refl_len_of_mutateSeq`) is
generic, and D2/D3 are statements about the Collatz group `K`.
-/

namespace Collatz

open Tang WordProblem QuiverMutation

/-- `8 δ(n) + 4` mutations are needed on the 196-vertex family. -/
theorem collatz196_distance_lower_cdist (n : ℕ) (h : ∃ k, collatz^[k] n = 1)
    (ks : List (Fin (NSC2 (twoGenRels collatzRels)))) (π : Equiv.Perm (Fin (NSC2 (twoGenRels collatzRels))))
    (hw : mutateSeq ks collatzSourceSC2 = relabel π (collatzTargetBinSC2 n)) :
    8 * cdist n + 4 ≤ ks.length := by
  obtain ⟨l, hl, h4⟩ :=
    refl_len_of_mutateSeq (repNP 1) (twoGenRels collatzRels) (twoGenWord (collatzWordBin n)) hw
  have hr := refl_len_ge_collatz2 (repNP 1) n h l hl
  omega

/-- **Collatz stopping time bounds the mutation distance on the exported 196-vertex family**: every mutation word
(with endpoint relabelling) from `collatzSourceSC2` to `collatzTargetBinSC2 n` has length at least `8 T(n) − 4`. -/
theorem collatz196_distance_lower (n : ℕ) (h : ∃ k, collatz^[k] n = 1)
    (ks : List (Fin (NSC2 (twoGenRels collatzRels)))) (π : Equiv.Perm (Fin (NSC2 (twoGenRels collatzRels))))
    (hw : mutateSeq ks collatzSourceSC2 = relabel π (collatzTargetBinSC2 n)) :
    8 * collatzStop n ≤ ks.length + 4 := by
  have h1 := collatz196_distance_lower_cdist n h ks π hw
  have h2 := collatzStop_le_cdist_succ h
  omega

/-- **Both bounds on the exported family.** -/
theorem collatz196_distance (n : ℕ) (h : ∃ k, collatz^[k] n = 1) :
    (∀ (ks : List (Fin (NSC2 (twoGenRels collatzRels)))) (π : Equiv.Perm (Fin (NSC2 (twoGenRels collatzRels)))),
      mutateSeq ks collatzSourceSC2 = relabel π (collatzTargetBinSC2 n) → 8 * collatzStop n ≤ ks.length + 4) ∧
    ∃ (ks : List (Fin (NSC2 (twoGenRels collatzRels)))) (π : Equiv.Perm (Fin (NSC2 (twoGenRels collatzRels)))),
      mutateSeq ks collatzSourceSC2 = relabel π (collatzTargetBinSC2 n) ∧ ks.length ≤ 374400 * sizeBound n ^ 2 :=
  ⟨fun ks π hw => collatz196_distance_lower n h ks π hw, collatz196_distance_upper n h⟩

/-! ### On `Fin 196` -/

/-- The exported source, on `Fin 196`. -/
def src196 : Mat 196 := collatzSC2_size ▸ collatzSourceSC2

/-- The exported binary target of `n`, on `Fin 196`. -/
def tgt196 (n : ℕ) : Mat 196 := collatzSC2_size ▸ collatzTargetBinSC2 n

private lemma cast_mutEquiv196 {N N' : ℕ} (h : N = N') (B B' : Mat N) :
    MutEquiv (h ▸ B : Mat N') (h ▸ B' : Mat N') ↔ MutEquiv B B' := by
  subst h; rfl

private lemma cast_word_down {N N' : ℕ} (h : N = N') (B B' : Mat N) (ks : List (Fin N'))
    (π : Equiv.Perm (Fin N')) (hw : mutateSeq ks (h ▸ B : Mat N') = relabel π (h ▸ B' : Mat N')) :
    ∃ (ks' : List (Fin N)) (π' : Equiv.Perm (Fin N)), ks'.length = ks.length ∧
      mutateSeq ks' B = relabel π' B' := by
  subst h; exact ⟨ks, π, rfl, hw⟩

private lemma cast_word_up {N N' : ℕ} (h : N = N') (B B' : Mat N) (ks : List (Fin N))
    (π : Equiv.Perm (Fin N)) (hw : mutateSeq ks B = relabel π B') :
    ∃ (ks' : List (Fin N')) (π' : Equiv.Perm (Fin N')), ks'.length = ks.length ∧
      mutateSeq ks' (h ▸ B : Mat N') = relabel π' (h ▸ B' : Mat N') := by
  subst h; exact ⟨ks, π, rfl, hw⟩

/-- The `Fin 196` family is the exported one: `src196 ∼ tgt196 n` iff the Collatz orbit of `n` reaches `1`. -/
theorem collatz196_iff (n : ℕ) : (∃ k, collatz^[k] n = 1) ↔ MutEquiv src196 (tgt196 n) :=
  (collatz_quiverBinSC2_iff n).trans (cast_mutEquiv196 collatzSC2_size _ _).symm

/-- **Both bounds on `Fin 196`.** -/
theorem collatz196_distance_fin (n : ℕ) (h : ∃ k, collatz^[k] n = 1) :
    (∀ (ks : List (Fin 196)) (π : Equiv.Perm (Fin 196)),
      mutateSeq ks src196 = relabel π (tgt196 n) → 8 * collatzStop n ≤ ks.length + 4) ∧
    ∃ (ks : List (Fin 196)) (π : Equiv.Perm (Fin 196)),
      mutateSeq ks src196 = relabel π (tgt196 n) ∧ ks.length ≤ 374400 * sizeBound n ^ 2 := by
  refine ⟨fun ks π hw => ?_, ?_⟩
  · obtain ⟨ks', π', hlen, hw'⟩ := cast_word_down collatzSC2_size _ _ ks π hw
    have := collatz196_distance_lower n h ks' π' hw'
    omega
  · obtain ⟨ks, π, hw, hlen⟩ := collatz196_distance_upper n h
    obtain ⟨ks', π', hlen', hw'⟩ := cast_word_up collatzSC2_size _ _ ks π hw
    exact ⟨ks', π', hw', hlen' ▸ hlen⟩

end Collatz
