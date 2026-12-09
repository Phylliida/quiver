import QuiverMutation.FeST.CertE7ell.C0
import QuiverMutation.FeST.CertE7ell.C1
import QuiverMutation.FeST.CertE7ell.C2
import QuiverMutation.FeST.CertE7ell.C3

/-! Finiteness of the mutation class of `CertE7ell` (506 quivers up to relabelling). -/

namespace QuiverMutation.FeST.Cert

set_option maxRecDepth 100000

theorem CertE7ell_check : checkTree 9 CertE7ellT CertE7ellT = true := by
  have h := congrArg (checkTree 9 CertE7ellT) CertE7ellT_eq
  rw [h]
  simp only [checkTree, CertE7ellS0_check, CertE7ellS1_check, CertE7ellS2_check, CertE7ellS3_check, Bool.and_true]
  decide +kernel

theorem CertE7ell_mem : mem CertE7ellT 4066114562049180204828698461008323831391581146963404201575294474021058242 = true := by decide +kernel

theorem CertE7ell_perm : permOK 9 2443281084211928715792 = true := by decide +kernel

theorem CertE7ell_eq : ∀ i j : Fin 9, CertE7ellQ i j = ent 9 4066114562049180204828698461008323831391581146963404201575294474021058242 (pE 2443281084211928715792 i) (pE 2443281084211928715792 j) := by decide +kernel

/-- The mutation class of `CertE7ell` is finite (506 quivers up to relabelling). -/
theorem CertE7ell_mutFinite : MutFinite CertE7ellQ :=
  mutFinite_of_check CertE7ell_check CertE7ell_mem (relabel_eq_of CertE7ell_perm CertE7ell_eq)

end QuiverMutation.FeST.Cert
