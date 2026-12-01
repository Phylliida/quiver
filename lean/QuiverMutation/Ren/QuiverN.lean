import QuiverMutation.Ren.Bridge
import QuiverMutation.NormRoute.ComputN
import QuiverMutation.NormRoute.Cert
import QuiverMutation.NormRoute.QuiverN3

/-!
# Ren's `2/3` universal group on the norm route: undecidable quivers with 40 and 38 vertices (milestone R5)

This file is new (not backported). The norm route (`QuiverMutation/NormRoute/`) turns any relator list with
undecidable word problem and an odd number `r` of relators into an undecidable mutation class on
`4 (r + 6) + 4` vertices (`undecidable_quiverN`, one-row stage 2) or `4 (r + 6) + 2` vertices
(`undecidable_quiverN3`, two-row stage 3), given window-certified `XY`-words `ξ` for the `k + 1` letters.

Ren's universal group has `k = 2` generators and `r = 3` relators (`Tang.ren_isTrivial_undecidable`), so the
certificate needs `k + 1 = 3` words; the first three Collatz words `ξCol` are used (as `ξKLR` uses four), with
their window certificate re-checked by `decide +kernel` exactly as in `NormRoute/Cert.lean`.

* **`ren_undecidable_quiver40`**: `∃ B₀ : Mat 40, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·)`;
* **`ren_undecidable_quiver38`**: the same with 38 vertices (stage 3).
-/

namespace NormRoute

open SmallCancel SmallCancel.FP Tang QuiverMutation WordProblem

/-- The certificate words for Ren's two generators and `x`: the first three Collatz words. -/
def ξRen : Fin 3 → XYWord := fun j => ξCol (Fin.castLE (by norm_num) j)

/-- The Ren certificate words in `J`. -/
def hRenN (j : Fin 3) : List (Fin 3) := jred (expandJ (ξRen j))

theorem hRenN_length : ∀ j, (hh hRenN j).length = 146 := by decide +kernel

theorem hRenN_reduced : ∀ j, (hRenN j).IsChain (· ≠ ·) := by decide +kernel

set_option maxHeartbeats 0 in
theorem hRenN_sorted : (msortF 20 ((winList (hh hRenN) 146 23).map encW)).IsChain (· < ·) := by
  decide +kernel

/-- **The window certificate of the σ-closed Ren family.** -/
theorem winHyp_renN : WinHyp (hh hRenN) 146 23 :=
  winHyp_of_sorted _ hRenN_length (by norm_num) (by norm_num) (by norm_num) 20 hRenN_sorted

private theorem ren_transport_castN {N N' : ℕ} (h : N = N') (B₀ : Mat N)
    (hB : IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)) :
    ∃ B₀ : Mat N', IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N' => MutEquiv B₀ B) := by
  subst h; exact ⟨B₀, hB⟩

/-- **An undecidable mutation class on 40 vertices** (Ren's `2/3` universal group, norm route, stage 2). -/
theorem ren_undecidable_quiver40 :
    ∃ B₀ : Mat 40, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·) := by
  obtain ⟨rels, hlen, hund⟩ := ren_isTrivial_undecidable
  have hN : NSC2of (GN rels ξRen).length = 40 := by rw [NSC2of_GN, hlen]
  have hodd : Odd rels.length := by rw [hlen]; decide
  exact ren_transport_castN hN _ (undecidable_quiverN rels ξRen winHyp_renN hRenN_reduced hodd hund)

/-- **An undecidable mutation class on 38 vertices** (Ren's `2/3` universal group, norm route, two-row stage 3). -/
theorem ren_undecidable_quiver38 :
    ∃ B₀ : Mat 38, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·) := by
  obtain ⟨rels, hlen, hund⟩ := ren_isTrivial_undecidable
  have hN : NSC3of (GN rels ξRen).length = 38 := by rw [NSC3of_GN, hlen]
  have hodd : Odd rels.length := by rw [hlen]; decide
  exact ren_transport_castN hN _ (undecidable_quiverN3 rels ξRen winHyp_renN hRenN_reduced hodd hund)

end NormRoute
