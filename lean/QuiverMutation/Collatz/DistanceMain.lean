import QuiverMutation.Collatz.AffineAction
import QuiverMutation.Tang.MetricSC2

/-!
# Collatz stopping time bounds the mutation distance (milestone D5)

`docs/collatz/DISTANCE-BLUEPRINT.md`. The direct five-generator self-cancelling stage-2 Collatz family
(388 vertices; letters `repNP 4`; binary targets with `O(log n)`-bit entries):

* `src5 : Mat 388`, `tgt5 n : Mat 388` (computable), **`collatz5_size : NSC2 collatzRels = 388`**;
* **`collatz5_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv src5 (tgt5 n)`**;
* **`collatz_distance_lower`**: every mutation word (with relabelling) from `src5` to `tgt5 n` has length
  `≥ 8 T(n) − 4`, i.e. `8 · collatzStop n ≤ ks.length + 4`, where `T(n) = collatzStop n` is the stopping time;
  `collatz_distance_lower_cdist`: `8 δ(n) + 4 ≤ ks.length` (`δ` the undirected distance to `1`).

The chain (constants `c = 8`, `c′ = 4`):
* `ks.length ≥ 4 ℓ` (`Tang.refl_len_of_mutateSeq`, metric extraction, D1);
* `ℓ ≥ |b_n|_H` (`refl_len_ge_collatz`, the affine discrepancy invariant, D4);
* `|b_n|_H ≥ 2 δ(n) + 1` (`hlen_bb_ge`, quantitative Britton, D3);
* `δ(n) ≥ T(n) − 1` (`collatzStop_le_cdist_succ`, D2).

For example `n = 27` (`T = 111`): at least `884` mutations; the targets have entries of `O(log n)` bits.
-/

namespace Collatz

open Tang WordProblem QuiverMutation

/-- **The size**: `388 = 4 · 96 + 4` (`96 = (2·5 + 2)(7 + 1)` normals). -/
theorem collatz5_size : NSC2 collatzRels = 388 := by
  rw [NSC2_eq, mTP_eq, collatzRels_length]

/-- The source of the five-generator family. -/
def src5 : Mat 388 :=
  collatz5_size ▸ quiverOfSC2 (repNP 4) collatzRels (XTP (repNP 4) collatzRels)

/-- The target of the five-generator family for `n` (binary spelling). -/
def tgt5 (n : ℕ) : Mat 388 :=
  collatz5_size ▸ quiverOfSC2 (repNP 4) collatzRels (YTP (repNP 4) collatzRels (collatzWordBin n))

private lemma cast_mutEquiv {N N' : ℕ} (h : N = N') (B B' : Mat N) :
    MutEquiv (h ▸ B : Mat N') (h ▸ B' : Mat N') ↔ MutEquiv B B' := by
  subst h; rfl

private lemma cast_word {N N' : ℕ} (h : N = N') (B B' : Mat N) (ks : List (Fin N'))
    (π : Equiv.Perm (Fin N')) (hw : mutateSeq ks (h ▸ B : Mat N') = relabel π (h ▸ B' : Mat N')) :
    ∃ (ks' : List (Fin N)) (π' : Equiv.Perm (Fin N)), ks'.length = ks.length ∧
      mutateSeq ks' B = relabel π' B' := by
  subst h; exact ⟨ks, π, rfl, hw⟩

/-- **The family is the right one**: `src5 ∼ tgt5 n` iff the Collatz orbit of `n` reaches `1`. -/
theorem collatz5_iff (n : ℕ) : (∃ k, collatz^[k] n = 1) ↔ MutEquiv src5 (tgt5 n) := by
  exact (isTrivial_collatzWordBin_iff n).symm.trans
    ((isTrivial_iff_mutEquivSC2 (repNP 4) collatzRels (collatzWordBin n)).trans
      (cast_mutEquiv collatz5_size _ _).symm)

/-- `8 δ(n) + 4` mutations are needed. -/
theorem collatz_distance_lower_cdist (n : ℕ) (h : ∃ k, collatz^[k] n = 1) (ks : List (Fin 388))
    (π : Equiv.Perm (Fin 388)) (hw : mutateSeq ks src5 = relabel π (tgt5 n)) :
    8 * cdist n + 4 ≤ ks.length := by
  obtain ⟨ks', π', hlen, hw'⟩ := cast_word collatz5_size _ _ ks π hw
  obtain ⟨l, hl, h4⟩ := refl_len_of_mutateSeq (repNP 4) collatzRels (collatzWordBin n) hw'
  have hr := refl_len_ge_collatz (repNP 4) n h l hl
  omega

/-- **Collatz stopping time bounds the mutation distance**: every mutation word (with endpoint relabelling) from the
fixed 388-vertex source `src5` to the target `tgt5 n` has length at least `8 T(n) − 4`. -/
theorem collatz_distance_lower (n : ℕ) (h : ∃ k, collatz^[k] n = 1) (ks : List (Fin 388))
    (π : Equiv.Perm (Fin 388)) (hw : mutateSeq ks src5 = relabel π (tgt5 n)) :
    8 * collatzStop n ≤ ks.length + 4 := by
  have h1 := collatz_distance_lower_cdist n h ks π hw
  have h2 := collatzStop_le_cdist_succ h
  omega

end Collatz
