import QuiverMutation.FeST.E8ell.Top

namespace QuiverMutation.FeST.Cert

set_option maxRecDepth 100000

theorem E8ellS8_check : checkTree 10 E8ellT E8ellS8 = true := by decide +kernel

end QuiverMutation.FeST.Cert
