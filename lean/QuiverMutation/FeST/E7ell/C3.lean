import QuiverMutation.FeST.E7ell.Top

namespace QuiverMutation.FeST.Cert

set_option maxRecDepth 100000

theorem E7ellS3_check : checkTree 9 E7ellT E7ellS3 = true := by decide +kernel

end QuiverMutation.FeST.Cert
