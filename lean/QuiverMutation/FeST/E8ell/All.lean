import QuiverMutation.FeST.E8ell.C0
import QuiverMutation.FeST.E8ell.C1
import QuiverMutation.FeST.E8ell.C2
import QuiverMutation.FeST.E8ell.C3
import QuiverMutation.FeST.E8ell.C4
import QuiverMutation.FeST.E8ell.C5
import QuiverMutation.FeST.E8ell.C6
import QuiverMutation.FeST.E8ell.C7
import QuiverMutation.FeST.E8ell.C8
import QuiverMutation.FeST.E8ell.C9
import QuiverMutation.FeST.E8ell.C10
import QuiverMutation.FeST.E8ell.C11
import QuiverMutation.FeST.E8ell.C12
import QuiverMutation.FeST.E8ell.C13
import QuiverMutation.FeST.E8ell.C14
import QuiverMutation.FeST.E8ell.C15
import QuiverMutation.FeST.E8ell.C16
import QuiverMutation.FeST.E8ell.C17
import QuiverMutation.FeST.E8ell.C18
import QuiverMutation.FeST.E8ell.C19
import QuiverMutation.FeST.E8ell.C20
import QuiverMutation.FeST.E8ell.C21
import QuiverMutation.FeST.E8ell.C22
import QuiverMutation.FeST.E8ell.C23
import QuiverMutation.FeST.E8ell.C24
import QuiverMutation.FeST.E8ell.C25
import QuiverMutation.FeST.E8ell.C26
import QuiverMutation.FeST.E8ell.C27
import QuiverMutation.FeST.E8ell.C28
import QuiverMutation.FeST.E8ell.C29
import QuiverMutation.FeST.E8ell.C30
import QuiverMutation.FeST.E8ell.C31

/-! Finiteness of the mutation class of `E8ell` (5739 quivers up to relabelling). -/

namespace QuiverMutation.FeST.Cert

set_option maxRecDepth 100000

theorem E8ell_check : checkTree 10 E8ellT E8ellT = true := by
  have h := congrArg (checkTree 10 E8ellT) E8ellT_eq
  rw [h]
  simp only [checkTree, E8ellS0_check, E8ellS1_check, E8ellS2_check, E8ellS3_check, E8ellS4_check, E8ellS5_check, E8ellS6_check, E8ellS7_check, E8ellS8_check, E8ellS9_check, E8ellS10_check, E8ellS11_check, E8ellS12_check, E8ellS13_check, E8ellS14_check, E8ellS15_check, E8ellS16_check, E8ellS17_check, E8ellS18_check, E8ellS19_check, E8ellS20_check, E8ellS21_check, E8ellS22_check, E8ellS23_check, E8ellS24_check, E8ellS25_check, E8ellS26_check, E8ellS27_check, E8ellS28_check, E8ellS29_check, E8ellS30_check, E8ellS31_check, Bool.and_true]
  decide +kernel

theorem E8ell_mem : mem E8ellT 582011250287619591583843963737195174243006094884490030605053189465525026881511399539422914 = true := by decide +kernel

theorem E8ell_perm : permOK 10 271101720020887282160400 = true := by decide +kernel

theorem E8ell_eq : ∀ i j : Fin 10, E8ellQ i j = ent 10 582011250287619591583843963737195174243006094884490030605053189465525026881511399539422914 (pE 271101720020887282160400 i) (pE 271101720020887282160400 j) := by decide +kernel

/-- The mutation class of `E8ell` is finite (5739 quivers up to relabelling). -/
theorem E8ell_mutFinite : MutFinite E8ellQ :=
  mutFinite_of_check E8ell_check E8ell_mem (relabel_eq_of E8ell_perm E8ell_eq)

end QuiverMutation.FeST.Cert
