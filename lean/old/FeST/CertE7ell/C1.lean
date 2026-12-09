import QuiverMutation.FeST.CertE7ell.Top

namespace QuiverMutation.FeST.Cert

set_option maxRecDepth 100000

theorem CertE7ellS1_check : checkTree 9 CertE7ellT CertE7ellS1 = true := by decide +kernel

end QuiverMutation.FeST.Cert
