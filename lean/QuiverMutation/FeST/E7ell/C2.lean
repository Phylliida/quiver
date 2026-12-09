import QuiverMutation.FeST.E7ell.Top

namespace QuiverMutation.FeST.Cert

set_option maxRecDepth 100000

theorem E7ellS2_check : checkTree 9 E7ellT E7ellS2 = true := by decide +kernel

end QuiverMutation.FeST.Cert
