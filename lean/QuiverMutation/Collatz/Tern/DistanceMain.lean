import QuiverMutation.Collatz.Tern.Transfer
import QuiverMutation.Collatz.Tern.Lambda

/-!
# The weighted mutation lower bound on the ternary family (assembly)

`docs/collatz/BAND-BLUEPRINT.md`, §6 (B5). `BandLower` is the statement of the band count
`Collatz.Tern.band_lower` (BAND-BLUEPRINT §1; proved by the small-cancellation agent). From it and the transfer
`tern_transfer`:

* **`tern_distance_lower_of_band`**: `8 Δ(n) + 8 δ(n) + 4 ≤ d` for every mutation word (with relabelling) from
  `srcT` to `tgtT n` (`n` convergent);
* `tern_distance_lower_stop_of_band`: `16 T(n) − 12 ≤ d` (`δ ≤ Δ`, `T ≤ δ + 1`).

The unconditional theorems are one-line instances once `band_lower` is available.
-/

namespace Collatz.Tern

open Tang WordProblem QuiverMutation Collatz

/-- The band count `A_joint(u_n) ≥ 2 Δ(n) + 2 δ(n) + 1` (statement of `band_lower`). -/
def BandLower : Prop :=
  ∀ (n : ℕ), (∃ k, collatz^[k] n = 1) → ∀ D : List (Word 6 × Word 6 × Bool), (∀ q ∈ D, q.2.1 ∈ ternRels) →
    dval D = FreeGroup.mk (ternWord n) → 2 * DeltaW n + 2 * cdist n + 1 ≤ D.countP (fun q => charged q.2.1)

/-- **The weighted lower bound**, from the band count. -/
theorem tern_distance_lower_of_band (hB : BandLower) (n : ℕ) (h : ∃ k, collatz^[k] n = 1)
    (ks : List (Fin 620)) (π : Equiv.Perm (Fin 620)) (hw : mutateSeq ks srcT = relabel π (tgtT n)) :
    8 * DeltaW n + 8 * cdist n + 4 ≤ ks.length := by
  obtain ⟨D, hD, hv, hl⟩ := tern_transfer n ks π hw
  have h1 := hB n h D hD hv
  have h2 : D.countP (fun q => charged q.2.1) ≤ D.length := List.countP_le_length
  omega

/-- **Stopping-time form**, from the band count: `16 T(n) ≤ d + 12`. -/
theorem tern_distance_lower_stop_of_band (hB : BandLower) (n : ℕ) (h : ∃ k, collatz^[k] n = 1)
    (ks : List (Fin 620)) (π : Equiv.Perm (Fin 620)) (hw : mutateSeq ks srcT = relabel π (tgtT n)) :
    16 * collatzStop n ≤ ks.length + 12 := by
  have h1 := tern_distance_lower_of_band hB n h ks π hw
  have h2 := cdist_le_deltaW ((natCast_mem_compOne_iff n).2 h)
  have h3 := collatzStop_le_cdist_succ h
  omega

end Collatz.Tern
