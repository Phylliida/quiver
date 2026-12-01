import QuiverMutation.NormRoute.Cert
namespace NormRoute
open SmallCancel SmallCancel.FP
def ξRen' : Fin 3 → XYWord := fun j => ξCol (Fin.castLE (by norm_num) j)
def hRenN' (j : Fin 3) : List (Fin 3) := jred (expandJ (ξRen' j))
theorem hRenN'_length : ∀ j, (hh hRenN' j).length = 146 := by decide +kernel
theorem hRenN'_reduced : ∀ j, (hRenN' j).IsChain (· ≠ ·) := by decide +kernel
set_option maxHeartbeats 0 in
theorem hRenN'_sorted : (msortF 20 ((winList (hh hRenN') 146 23).map encW)).IsChain (· < ·) := by
  decide +kernel
end NormRoute
