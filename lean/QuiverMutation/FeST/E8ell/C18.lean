import QuiverMutation.FeST.E8ell.Top

namespace QuiverMutation.FeST.Cert

set_option maxRecDepth 100000

theorem E8ellS18_check : checkTree 10 E8ellT E8ellS18 = true := by decide +kernel

end QuiverMutation.FeST.Cert
