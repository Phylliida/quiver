import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2100–2149 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2100 : Fin 10 → Mat 10 := ![e8C_1990, e8C_1502, e8C_3371, e8C_1210, e8C_1999, e8C_2080, e8C_3374, e8C_3378, e8C_1207, e8C_3379]
def e8Kt_2100 : Fin 10 → Fin 10 → ℕ := ![e8K_1990, e8K_1502, e8K_3371, e8K_1210, e8K_1999, e8K_2080, e8K_3374, e8K_3378, e8K_1207, e8K_3379]
theorem e8ok_2100 : CheckData e8C_2100 e8K_2100 e8P_2100 e8G_2100 e8Ct_2100 e8Kt_2100 e8Q_2100 e8H_2100 := by
  decide +kernel
theorem e8ca_2100 : e8cert.CheckAt ⟨2100, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2100
def e8Ct_2101 : Fin 10 → Mat 10 := ![e8C_1991, e8C_2614, e8C_3380, e8C_1524, e8C_1339, e8C_2083, e8C_3381, e8C_3377, e8C_3379, e8C_1207]
def e8Kt_2101 : Fin 10 → Fin 10 → ℕ := ![e8K_1991, e8K_2614, e8K_3380, e8K_1524, e8K_1339, e8K_2083, e8K_3381, e8K_3377, e8K_3379, e8K_1207]
theorem e8ok_2101 : CheckData e8C_2101 e8K_2101 e8P_2101 e8G_2101 e8Ct_2101 e8Kt_2101 e8Q_2101 e8H_2101 := by
  decide +kernel
theorem e8ca_2101 : e8cert.CheckAt ⟨2101, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2101
def e8Ct_2102 : Fin 10 → Mat 10 := ![e8C_1211, e8C_1418, e8C_2074, e8C_3373, e8C_2113, e8C_2086, e8C_2105, e8C_1208, e8C_2467, e8C_3341]
def e8Kt_2102 : Fin 10 → Fin 10 → ℕ := ![e8K_1211, e8K_1418, e8K_2074, e8K_3373, e8K_2113, e8K_2086, e8K_2105, e8K_1208, e8K_2467, e8K_3341]
theorem e8ok_2102 : CheckData e8C_2102 e8K_2102 e8P_2102 e8G_2102 e8Ct_2102 e8Kt_2102 e8Q_2102 e8H_2102 := by
  decide +kernel
theorem e8ca_2102 : e8cert.CheckAt ⟨2102, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2102
def e8Ct_2103 : Fin 10 → Mat 10 := ![e8C_1212, e8C_1443, e8C_2094, e8C_3374, e8C_2111, e8C_2081, e8C_1210, e8C_2510, e8C_1208, e8C_3321]
def e8Kt_2103 : Fin 10 → Fin 10 → ℕ := ![e8K_1212, e8K_1443, e8K_2094, e8K_3374, e8K_2111, e8K_2081, e8K_1210, e8K_2510, e8K_1208, e8K_3321]
theorem e8ok_2103 : CheckData e8C_2103 e8K_2103 e8P_2103 e8G_2103 e8Ct_2103 e8Kt_2103 e8Q_2103 e8H_2103 := by
  decide +kernel
theorem e8ca_2103 : e8cert.CheckAt ⟨2103, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2103
def e8Ct_2104 : Fin 10 → Mat 10 := ![e8C_1213, e8C_2547, e8C_2063, e8C_3382, e8C_1511, e8C_2085, e8C_1525, e8C_3301, e8C_3321, e8C_1208]
def e8Kt_2104 : Fin 10 → Fin 10 → ℕ := ![e8K_1213, e8K_2547, e8K_2063, e8K_3382, e8K_1511, e8K_2085, e8K_1525, e8K_3301, e8K_3321, e8K_1208]
theorem e8ok_2104 : CheckData e8C_2104 e8K_2104 e8P_2104 e8G_2104 e8Ct_2104 e8Kt_2104 e8Q_2104 e8H_2104 := by
  decide +kernel
theorem e8ca_2104 : e8cert.CheckAt ⟨2104, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2104
def e8Ct_2105 : Fin 10 → Mat 10 := ![e8C_1214, e8C_1504, e8C_2115, e8C_3375, e8C_2115, e8C_2078, e8C_1209, e8C_2102, e8C_2616, e8C_3383]
def e8Kt_2105 : Fin 10 → Fin 10 → ℕ := ![e8K_1214, e8K_1504, e8K_2115, e8K_3375, e8K_2115, e8K_2078, e8K_1209, e8K_2102, e8K_2616, e8K_3383]
theorem e8ok_2105 : CheckData e8C_2105 e8K_2105 e8P_2105 e8G_2105 e8Ct_2105 e8Kt_2105 e8Q_2105 e8H_2105 := by
  decide +kernel
theorem e8ca_2105 : e8cert.CheckAt ⟨2105, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2105
def e8Ct_2106 : Fin 10 → Mat 10 := ![e8C_1215, e8C_1505, e8C_2123, e8C_3376, e8C_1215, e8C_2076, e8C_2642, e8C_2107, e8C_1209, e8C_2123]
def e8Kt_2106 : Fin 10 → Fin 10 → ℕ := ![e8K_1215, e8K_1505, e8K_2123, e8K_3376, e8K_1215, e8K_2076, e8K_2642, e8K_2107, e8K_1209, e8K_2123]
theorem e8ok_2106 : CheckData e8C_2106 e8K_2106 e8P_2106 e8G_2106 e8Ct_2106 e8Kt_2106 e8Q_2106 e8H_2106 := by
  decide +kernel
theorem e8ca_2106 : e8cert.CheckAt ⟨2106, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2106
def e8Ct_2107 : Fin 10 → Mat 10 := ![e8C_1216, e8C_1506, e8C_2129, e8C_3378, e8C_1216, e8C_2079, e8C_2536, e8C_1210, e8C_2106, e8C_2129]
def e8Kt_2107 : Fin 10 → Fin 10 → ℕ := ![e8K_1216, e8K_1506, e8K_2129, e8K_3378, e8K_1216, e8K_2079, e8K_2536, e8K_1210, e8K_2106, e8K_2129]
theorem e8ok_2107 : CheckData e8C_2107 e8K_2107 e8P_2107 e8G_2107 e8Ct_2107 e8Kt_2107 e8Q_2107 e8H_2107 := by
  decide +kernel
theorem e8ca_2107 : e8cert.CheckAt ⟨2107, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2107
def e8Ct_2108 : Fin 10 → Mat 10 := ![e8C_2467, e8C_1507, e8C_1784, e8C_3197, e8C_2120, e8C_2067, e8C_2114, e8C_2110, e8C_1211, e8C_3384]
def e8Kt_2108 : Fin 10 → Fin 10 → ℕ := ![e8K_2467, e8K_1507, e8K_1784, e8K_3197, e8K_2120, e8K_2067, e8K_2114, e8K_2110, e8K_1211, e8K_3384]
theorem e8ok_2108 : CheckData e8C_2108 e8K_2108 e8P_2108 e8G_2108 e8Ct_2108 e8Kt_2108 e8Q_2108 e8H_2108 := by
  decide +kernel
theorem e8ca_2108 : e8cert.CheckAt ⟨2108, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2108
def e8Ct_2109 : Fin 10 → Mat 10 := ![e8C_3341, e8C_2616, e8C_1785, e8C_3385, e8C_2121, e8C_2068, e8C_2115, e8C_2113, e8C_3386, e8C_1211]
def e8Kt_2109 : Fin 10 → Fin 10 → ℕ := ![e8K_3341, e8K_2616, e8K_1785, e8K_3385, e8K_2121, e8K_2068, e8K_2115, e8K_2113, e8K_3386, e8K_1211]
theorem e8ok_2109 : CheckData e8C_2109 e8K_2109 e8P_2109 e8G_2109 e8Ct_2109 e8Kt_2109 e8Q_2109 e8H_2109 := by
  decide +kernel
theorem e8ca_2109 : e8cert.CheckAt ⟨2109, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2109
def e8Ct_2110 : Fin 10 → Mat 10 := ![e8C_2510, e8C_1509, e8C_1786, e8C_3199, e8C_2122, e8C_2069, e8C_1644, e8C_1212, e8C_2108, e8C_2537]
def e8Kt_2110 : Fin 10 → Fin 10 → ℕ := ![e8K_2510, e8K_1509, e8K_1786, e8K_3199, e8K_2122, e8K_2069, e8K_1644, e8K_1212, e8K_2108, e8K_2537]
theorem e8ok_2110 : CheckData e8C_2110 e8K_2110 e8P_2110 e8G_2110 e8Ct_2110 e8Kt_2110 e8Q_2110 e8H_2110 := by
  decide +kernel
theorem e8ca_2110 : e8cert.CheckAt ⟨2110, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2110
def e8Ct_2111 : Fin 10 → Mat 10 := ![e8C_3321, e8C_2618, e8C_1787, e8C_3387, e8C_2119, e8C_2070, e8C_2103, e8C_3388, e8C_1213, e8C_1212]
def e8Kt_2111 : Fin 10 → Fin 10 → ℕ := ![e8K_3321, e8K_2618, e8K_1787, e8K_3387, e8K_2119, e8K_2070, e8K_2103, e8K_3388, e8K_1213, e8K_1212]
theorem e8ok_2111 : CheckData e8C_2111 e8K_2111 e8P_2111 e8G_2111 e8Ct_2111 e8Kt_2111 e8Q_2111 e8H_2111 := by
  decide +kernel
theorem e8ca_2111 : e8cert.CheckAt ⟨2111, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2111
def e8Ct_2112 : Fin 10 → Mat 10 := ![e8C_3389, e8C_3390, e8C_1788, e8C_1213, e8C_2117, e8C_2071, e8C_3214, e8C_3391, e8C_3387, e8C_1994]
def e8Kt_2112 : Fin 10 → Fin 10 → ℕ := ![e8K_3389, e8K_3390, e8K_1788, e8K_1213, e8K_2117, e8K_2071, e8K_3214, e8K_3391, e8K_3387, e8K_1994]
theorem e8ok_2112 : CheckData e8C_2112 e8K_2112 e8P_2112 e8G_2112 e8Ct_2112 e8Kt_2112 e8Q_2112 e8H_2112 := by
  decide +kernel
theorem e8ca_2112 : e8cert.CheckAt ⟨2112, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2112
def e8Ct_2113 : Fin 10 → Mat 10 := ![e8C_3301, e8C_3392, e8C_1789, e8C_3391, e8C_2118, e8C_2072, e8C_2102, e8C_1213, e8C_3393, e8C_2109]
def e8Kt_2113 : Fin 10 → Fin 10 → ℕ := ![e8K_3301, e8K_3392, e8K_1789, e8K_3391, e8K_2118, e8K_2072, e8K_2102, e8K_1213, e8K_3393, e8K_2109]
theorem e8ok_2113 : CheckData e8C_2113 e8K_2113 e8P_2113 e8G_2113 e8Ct_2113 e8Kt_2113 e8Q_2113 e8H_2113 := by
  decide +kernel
theorem e8ca_2113 : e8cert.CheckAt ⟨2113, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2113
def e8Ct_2114 : Fin 10 → Mat 10 := ![e8C_2616, e8C_1514, e8C_1790, e8C_3203, e8C_1663, e8C_2073, e8C_2116, e8C_2108, e8C_1214, e8C_3394]
def e8Kt_2114 : Fin 10 → Fin 10 → ℕ := ![e8K_2616, e8K_1514, e8K_1790, e8K_3203, e8K_1663, e8K_2073, e8K_2116, e8K_2108, e8K_1214, e8K_3394]
theorem e8ok_2114 : CheckData e8C_2114 e8K_2114 e8P_2114 e8G_2114 e8Ct_2114 e8Kt_2114 e8Q_2114 e8H_2114 := by
  decide +kernel
theorem e8ca_2114 : e8cert.CheckAt ⟨2114, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2114
def e8Ct_2115 : Fin 10 → Mat 10 := ![e8C_3383, e8C_2105, e8C_1519, e8C_3395, e8C_1517, e8C_2074, e8C_2105, e8C_2109, e8C_2482, e8C_1214]
def e8Kt_2115 : Fin 10 → Fin 10 → ℕ := ![e8K_3383, e8K_2105, e8K_1519, e8K_3395, e8K_1517, e8K_2074, e8K_2105, e8K_2109, e8K_2482, e8K_1214]
theorem e8ok_2115 : CheckData e8C_2115 e8K_2115 e8P_2115 e8G_2115 e8Ct_2115 e8Kt_2115 e8Q_2115 e8H_2115 := by
  decide +kernel
theorem e8ca_2115 : e8cert.CheckAt ⟨2115, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2115
def e8Ct_2116 : Fin 10 → Mat 10 := ![e8C_2642, e8C_1515, e8C_1791, e8C_3205, e8C_1646, e8C_2075, e8C_1215, e8C_1644, e8C_2114, e8C_2529]
def e8Kt_2116 : Fin 10 → Fin 10 → ℕ := ![e8K_2642, e8K_1515, e8K_1791, e8K_3205, e8K_1646, e8K_2075, e8K_1215, e8K_1644, e8K_2114, e8K_2529]
theorem e8ok_2116 : CheckData e8C_2116 e8K_2116 e8P_2116 e8G_2116 e8Ct_2116 e8Kt_2116 e8Q_2116 e8H_2116 := by
  decide +kernel
theorem e8ca_2116 : e8cert.CheckAt ⟨2116, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2116
def e8Ct_2117 : Fin 10 → Mat 10 := ![e8C_2002, e8C_1530, e8C_3396, e8C_1217, e8C_2005, e8C_2127, e8C_2112, e8C_3397, e8C_3398, e8C_3399]
def e8Kt_2117 : Fin 10 → Fin 10 → ℕ := ![e8K_2002, e8K_1530, e8K_3396, e8K_1217, e8K_2005, e8K_2127, e8K_2112, e8K_3397, e8K_3398, e8K_3399]
theorem e8ok_2117 : CheckData e8C_2117 e8K_2117 e8P_2117 e8G_2117 e8Ct_2117 e8Kt_2117 e8Q_2117 e8H_2117 := by
  decide +kernel
theorem e8ca_2117 : e8cert.CheckAt ⟨2117, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2117
def e8Ct_2118 : Fin 10 → Mat 10 := ![e8C_1218, e8C_1438, e8C_2090, e8C_3397, e8C_2121, e8C_1439, e8C_2113, e8C_1217, e8C_2470, e8C_3317]
def e8Kt_2118 : Fin 10 → Fin 10 → ℕ := ![e8K_1218, e8K_1438, e8K_2090, e8K_3397, e8K_2121, e8K_1439, e8K_2113, e8K_1217, e8K_2470, e8K_3317]
theorem e8ok_2118 : CheckData e8C_2118 e8K_2118 e8P_2118 e8G_2118 e8Ct_2118 e8Kt_2118 e8Q_2118 e8H_2118 := by
  decide +kernel
theorem e8ca_2118 : e8cert.CheckAt ⟨2118, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2118
def e8Ct_2119 : Fin 10 → Mat 10 := ![e8C_1219, e8C_1531, e8C_2119, e8C_3398, e8C_1219, e8C_1535, e8C_2111, e8C_2618, e8C_1217, e8C_2119]
def e8Kt_2119 : Fin 10 → Fin 10 → ℕ := ![e8K_1219, e8K_1531, e8K_2119, e8K_3398, e8K_1219, e8K_1535, e8K_2111, e8K_2618, e8K_1217, e8K_2119]
theorem e8ok_2119 : CheckData e8C_2119 e8K_2119 e8P_2119 e8G_2119 e8Ct_2119 e8Kt_2119 e8Q_2119 e8H_2119 := by
  decide +kernel
theorem e8ca_2119 : e8cert.CheckAt ⟨2119, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2119
def e8Ct_2120 : Fin 10 → Mat 10 := ![e8C_2470, e8C_1532, e8C_1792, e8C_3219, e8C_2124, e8C_1661, e8C_2108, e8C_2122, e8C_1218, e8C_3400]
def e8Kt_2120 : Fin 10 → Fin 10 → ℕ := ![e8K_2470, e8K_1532, e8K_1792, e8K_3219, e8K_2124, e8K_1661, e8K_2108, e8K_2122, e8K_1218, e8K_3400]
theorem e8ok_2120 : CheckData e8C_2120 e8K_2120 e8P_2120 e8G_2120 e8Ct_2120 e8Kt_2120 e8Q_2120 e8H_2120 := by
  decide +kernel
theorem e8ca_2120 : e8cert.CheckAt ⟨2120, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2120
def e8Ct_2121 : Fin 10 → Mat 10 := ![e8C_3317, e8C_2642, e8C_1793, e8C_3401, e8C_2123, e8C_2128, e8C_2109, e8C_2118, e8C_3402, e8C_1218]
def e8Kt_2121 : Fin 10 → Fin 10 → ℕ := ![e8K_3317, e8K_2642, e8K_1793, e8K_3401, e8K_2123, e8K_2128, e8K_2109, e8K_2118, e8K_3402, e8K_1218]
theorem e8ok_2121 : CheckData e8C_2121 e8K_2121 e8P_2121 e8G_2121 e8Ct_2121 e8Kt_2121 e8Q_2121 e8H_2121 := by
  decide +kernel
theorem e8ca_2121 : e8cert.CheckAt ⟨2121, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2121
def e8Ct_2122 : Fin 10 → Mat 10 := ![e8C_2618, e8C_1534, e8C_1794, e8C_3221, e8C_1645, e8C_1674, e8C_2110, e8C_1219, e8C_2120, e8C_2521]
def e8Kt_2122 : Fin 10 → Fin 10 → ℕ := ![e8K_2618, e8K_1534, e8K_1794, e8K_3221, e8K_1645, e8K_1674, e8K_2110, e8K_1219, e8K_2120, e8K_2521]
theorem e8ok_2122 : CheckData e8C_2122 e8K_2122 e8P_2122 e8G_2122 e8Ct_2122 e8Kt_2122 e8Q_2122 e8H_2122 := by
  decide +kernel
theorem e8ca_2122 : e8cert.CheckAt ⟨2122, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2122
def e8Ct_2123 : Fin 10 → Mat 10 := ![e8C_1220, e8C_1516, e8C_2106, e8C_3403, e8C_1220, e8C_2129, e8C_1517, e8C_2121, e8C_2479, e8C_2106]
def e8Kt_2123 : Fin 10 → Fin 10 → ℕ := ![e8K_1220, e8K_1516, e8K_2106, e8K_3403, e8K_1220, e8K_2129, e8K_1517, e8K_2121, e8K_2479, e8K_2106]
theorem e8ok_2123 : CheckData e8C_2123 e8K_2123 e8P_2123 e8G_2123 e8Ct_2123 e8Kt_2123 e8Q_2123 e8H_2123 := by
  decide +kernel
theorem e8ca_2123 : e8cert.CheckAt ⟨2123, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2123
def e8Ct_2124 : Fin 10 → Mat 10 := ![e8C_2479, e8C_1538, e8C_1795, e8C_3226, e8C_2125, e8C_2130, e8C_1663, e8C_2120, e8C_1220, e8C_3404]
def e8Kt_2124 : Fin 10 → Fin 10 → ℕ := ![e8K_2479, e8K_1538, e8K_1795, e8K_3226, e8K_2125, e8K_2130, e8K_1663, e8K_2120, e8K_1220, e8K_3404]
theorem e8ok_2124 : CheckData e8C_2124 e8K_2124 e8P_2124 e8G_2124 e8Ct_2124 e8Kt_2124 e8Q_2124 e8H_2124 := by
  decide +kernel
theorem e8ca_2124 : e8cert.CheckAt ⟨2124, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2124
def e8Ct_2125 : Fin 10 → Mat 10 := ![e8C_2518, e8C_1539, e8C_1796, e8C_3228, e8C_1221, e8C_2131, e8C_2126, e8C_1645, e8C_2124, e8C_2518]
def e8Kt_2125 : Fin 10 → Fin 10 → ℕ := ![e8K_2518, e8K_1539, e8K_1796, e8K_3228, e8K_1221, e8K_2131, e8K_2126, e8K_1645, e8K_2124, e8K_2518]
theorem e8ok_2125 : CheckData e8C_2125 e8K_2125 e8P_2125 e8G_2125 e8Ct_2125 e8Kt_2125 e8Q_2125 e8H_2125 := by
  decide +kernel
theorem e8ca_2125 : e8cert.CheckAt ⟨2125, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2125
def e8Ct_2126 : Fin 10 → Mat 10 := ![e8C_2526, e8C_1540, e8C_1797, e8C_3231, e8C_1224, e8C_1667, e8C_1646, e8C_2125, e8C_1663, e8C_2526]
def e8Kt_2126 : Fin 10 → Fin 10 → ℕ := ![e8K_2526, e8K_1540, e8K_1797, e8K_3231, e8K_1224, e8K_1667, e8K_1646, e8K_2125, e8K_1663, e8K_2526]
theorem e8ok_2126 : CheckData e8C_2126 e8K_2126 e8P_2126 e8G_2126 e8Ct_2126 e8Kt_2126 e8Q_2126 e8H_2126 := by
  decide +kernel
theorem e8ca_2126 : e8cert.CheckAt ⟨2126, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2126
def e8Ct_2127 : Fin 10 → Mat 10 := ![e8C_2013, e8C_1541, e8C_3405, e8C_1227, e8C_2016, e8C_2091, e8C_2117, e8C_2514, e8C_2644, e8C_3405]
def e8Kt_2127 : Fin 10 → Fin 10 → ℕ := ![e8K_2013, e8K_1541, e8K_3405, e8K_1227, e8K_2016, e8K_2091, e8K_2117, e8K_2514, e8K_2644, e8K_3405]
theorem e8ok_2127 : CheckData e8C_2127 e8K_2127 e8P_2127 e8G_2127 e8Ct_2127 e8Kt_2127 e8Q_2127 e8H_2127 := by
  decide +kernel
theorem e8ca_2127 : e8cert.CheckAt ⟨2127, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2127
def e8Ct_2128 : Fin 10 → Mat 10 := ![e8C_2059, e8C_2536, e8C_1402, e8C_3406, e8C_2129, e8C_2088, e8C_2121, e8C_1439, e8C_2441, e8C_1228]
def e8Kt_2128 : Fin 10 → Fin 10 → ℕ := ![e8K_2059, e8K_2536, e8K_1402, e8K_3406, e8K_2129, e8K_2088, e8K_2121, e8K_1439, e8K_2441, e8K_1228]
theorem e8ok_2128 : CheckData e8C_2128 e8K_2128 e8P_2128 e8G_2128 e8Ct_2128 e8Kt_2128 e8Q_2128 e8H_2128 := by
  decide +kernel
theorem e8ca_2128 : e8cert.CheckAt ⟨2128, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2128
def e8Ct_2129 : Fin 10 → Mat 10 := ![e8C_1230, e8C_1520, e8C_2107, e8C_3407, e8C_1230, e8C_1521, e8C_2123, e8C_2128, e8C_2487, e8C_2107]
def e8Kt_2129 : Fin 10 → Fin 10 → ℕ := ![e8K_1230, e8K_1520, e8K_2107, e8K_3407, e8K_1230, e8K_1521, e8K_2123, e8K_2128, e8K_2487, e8K_2107]
theorem e8ok_2129 : CheckData e8C_2129 e8K_2129 e8P_2129 e8G_2129 e8Ct_2129 e8Kt_2129 e8Q_2129 e8H_2129 := by
  decide +kernel
theorem e8ca_2129 : e8cert.CheckAt ⟨2129, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2129
def e8Ct_2130 : Fin 10 → Mat 10 := ![e8C_2487, e8C_1542, e8C_1798, e8C_3240, e8C_2131, e8C_1665, e8C_2124, e8C_1661, e8C_1230, e8C_3408]
def e8Kt_2130 : Fin 10 → Fin 10 → ℕ := ![e8K_2487, e8K_1542, e8K_1798, e8K_3240, e8K_2131, e8K_1665, e8K_2124, e8K_1661, e8K_1230, e8K_3408]
theorem e8ok_2130 : CheckData e8C_2130 e8K_2130 e8P_2130 e8G_2130 e8Ct_2130 e8Kt_2130 e8Q_2130 e8H_2130 := by
  decide +kernel
theorem e8ca_2130 : e8cert.CheckAt ⟨2130, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2130
def e8Ct_2131 : Fin 10 → Mat 10 := ![e8C_2544, e8C_1543, e8C_1799, e8C_3242, e8C_1231, e8C_2132, e8C_2125, e8C_1647, e8C_2130, e8C_2544]
def e8Kt_2131 : Fin 10 → Fin 10 → ℕ := ![e8K_2544, e8K_1543, e8K_1799, e8K_3242, e8K_1231, e8K_2132, e8K_2125, e8K_1647, e8K_2130, e8K_2544]
theorem e8ok_2131 : CheckData e8C_2131 e8K_2131 e8P_2131 e8G_2131 e8Ct_2131 e8Kt_2131 e8Q_2131 e8H_2131 := by
  decide +kernel
theorem e8ca_2131 : e8cert.CheckAt ⟨2131, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2131
def e8Ct_2132 : Fin 10 → Mat 10 := ![e8C_2551, e8C_1544, e8C_1800, e8C_3245, e8C_1234, e8C_1648, e8C_1667, e8C_2131, e8C_1665, e8C_2551]
def e8Kt_2132 : Fin 10 → Fin 10 → ℕ := ![e8K_2551, e8K_1544, e8K_1800, e8K_3245, e8K_1234, e8K_1648, e8K_1667, e8K_2131, e8K_1665, e8K_2551]
theorem e8ok_2132 : CheckData e8C_2132 e8K_2132 e8P_2132 e8G_2132 e8Ct_2132 e8Kt_2132 e8Q_2132 e8H_2132 := by
  decide +kernel
theorem e8ca_2132 : e8cert.CheckAt ⟨2132, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2132
def e8Ct_2133 : Fin 10 → Mat 10 := ![e8C_2137, e8C_3024, e8C_2306, e8C_2398, e8C_1326, e8C_1270, e8C_1240, e8C_3409, e8C_3410, e8C_3411]
def e8Kt_2133 : Fin 10 → Fin 10 → ℕ := ![e8K_2137, e8K_3024, e8K_2306, e8K_2398, e8K_1326, e8K_1270, e8K_1240, e8K_3409, e8K_3410, e8K_3411]
theorem e8ok_2133 : CheckData e8C_2133 e8K_2133 e8P_2133 e8G_2133 e8Ct_2133 e8Kt_2133 e8Q_2133 e8H_2133 := by
  decide +kernel
theorem e8ca_2133 : e8cert.CheckAt ⟨2133, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2133
def e8Ct_2134 : Fin 10 → Mat 10 := ![e8C_1242, e8C_3025, e8C_2285, e8C_2399, e8C_1327, e8C_1271, e8C_3412, e8C_1240, e8C_3413, e8C_3414]
def e8Kt_2134 : Fin 10 → Fin 10 → ℕ := ![e8K_1242, e8K_3025, e8K_2285, e8K_2399, e8K_1327, e8K_1271, e8K_3412, e8K_1240, e8K_3413, e8K_3414]
theorem e8ok_2134 : CheckData e8C_2134 e8K_2134 e8P_2134 e8G_2134 e8Ct_2134 e8Kt_2134 e8Q_2134 e8H_2134 := by
  decide +kernel
theorem e8ca_2134 : e8cert.CheckAt ⟨2134, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2134
def e8Ct_2135 : Fin 10 → Mat 10 := ![e8C_1243, e8C_3026, e8C_2295, e8C_2400, e8C_1328, e8C_1272, e8C_3410, e8C_3415, e8C_1240, e8C_3416]
def e8Kt_2135 : Fin 10 → Fin 10 → ℕ := ![e8K_1243, e8K_3026, e8K_2295, e8K_2400, e8K_1328, e8K_1272, e8K_3410, e8K_3415, e8K_1240, e8K_3416]
theorem e8ok_2135 : CheckData e8C_2135 e8K_2135 e8P_2135 e8G_2135 e8Ct_2135 e8Kt_2135 e8Q_2135 e8H_2135 := by
  decide +kernel
theorem e8ca_2135 : e8cert.CheckAt ⟨2135, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2135
def e8Ct_2136 : Fin 10 → Mat 10 := ![e8C_1244, e8C_3417, e8C_2305, e8C_2401, e8C_1329, e8C_2197, e8C_3418, e8C_3414, e8C_3416, e8C_1240]
def e8Kt_2136 : Fin 10 → Fin 10 → ℕ := ![e8K_1244, e8K_3417, e8K_2305, e8K_2401, e8K_1329, e8K_2197, e8K_3418, e8K_3414, e8K_3416, e8K_1240]
theorem e8ok_2136 : CheckData e8C_2136 e8K_2136 e8P_2136 e8G_2136 e8Ct_2136 e8Kt_2136 e8Q_2136 e8H_2136 := by
  decide +kernel
theorem e8ca_2136 : e8cert.CheckAt ⟨2136, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2136
def e8Ct_2137 : Fin 10 → Mat 10 := ![e8C_1241, e8C_3028, e8C_2309, e8C_2854, e8C_2159, e8C_2148, e8C_2133, e8C_3419, e8C_3420, e8C_3421]
def e8Kt_2137 : Fin 10 → Fin 10 → ℕ := ![e8K_1241, e8K_3028, e8K_2309, e8K_2854, e8K_2159, e8K_2148, e8K_2133, e8K_3419, e8K_3420, e8K_3421]
theorem e8ok_2137 : CheckData e8C_2137 e8K_2137 e8P_2137 e8G_2137 e8Ct_2137 e8Kt_2137 e8Q_2137 e8H_2137 := by
  decide +kernel
theorem e8ca_2137 : e8cert.CheckAt ⟨2137, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2137
def e8Ct_2138 : Fin 10 → Mat 10 := ![e8C_3422, e8C_3029, e8C_2311, e8C_2855, e8C_2160, e8C_2149, e8C_2141, e8C_1241, e8C_3423, e8C_3424]
def e8Kt_2138 : Fin 10 → Fin 10 → ℕ := ![e8K_3422, e8K_3029, e8K_2311, e8K_2855, e8K_2160, e8K_2149, e8K_2141, e8K_1241, e8K_3423, e8K_3424]
theorem e8ok_2138 : CheckData e8C_2138 e8K_2138 e8P_2138 e8G_2138 e8Ct_2138 e8Kt_2138 e8Q_2138 e8H_2138 := by
  decide +kernel
theorem e8ca_2138 : e8cert.CheckAt ⟨2138, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2138
def e8Ct_2139 : Fin 10 → Mat 10 := ![e8C_3420, e8C_3030, e8C_2297, e8C_2851, e8C_2161, e8C_2150, e8C_1243, e8C_3425, e8C_1241, e8C_3426]
def e8Kt_2139 : Fin 10 → Fin 10 → ℕ := ![e8K_3420, e8K_3030, e8K_2297, e8K_2851, e8K_2161, e8K_2150, e8K_1243, e8K_3425, e8K_1241, e8K_3426]
theorem e8ok_2139 : CheckData e8C_2139 e8K_2139 e8P_2139 e8G_2139 e8Ct_2139 e8Kt_2139 e8Q_2139 e8H_2139 := by
  decide +kernel
theorem e8ca_2139 : e8cert.CheckAt ⟨2139, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2139
def e8Ct_2140 : Fin 10 → Mat 10 := ![e8C_3421, e8C_3427, e8C_2310, e8C_2853, e8C_2162, e8C_2151, e8C_2147, e8C_3428, e8C_3426, e8C_1241]
def e8Kt_2140 : Fin 10 → Fin 10 → ℕ := ![e8K_3421, e8K_3427, e8K_2310, e8K_2853, e8K_2162, e8K_2151, e8K_2147, e8K_3428, e8K_3426, e8K_1241]
theorem e8ok_2140 : CheckData e8C_2140 e8K_2140 e8P_2140 e8G_2140 e8Ct_2140 e8Kt_2140 e8Q_2140 e8H_2140 := by
  decide +kernel
theorem e8ca_2140 : e8cert.CheckAt ⟨2140, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2140
def e8Ct_2141 : Fin 10 → Mat 10 := ![e8C_3429, e8C_3032, e8C_2287, e8C_2847, e8C_2163, e8C_2155, e8C_1242, e8C_2138, e8C_3430, e8C_3431]
def e8Kt_2141 : Fin 10 → Fin 10 → ℕ := ![e8K_3429, e8K_3032, e8K_2287, e8K_2847, e8K_2163, e8K_2155, e8K_1242, e8K_2138, e8K_3430, e8K_3431]
theorem e8ok_2141 : CheckData e8C_2141 e8K_2141 e8P_2141 e8G_2141 e8Ct_2141 e8Kt_2141 e8Q_2141 e8H_2141 := by
  decide +kernel
theorem e8ca_2141 : e8cert.CheckAt ⟨2141, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2141
def e8Ct_2142 : Fin 10 → Mat 10 := ![e8C_3413, e8C_3033, e8C_2281, e8C_2845, e8C_2164, e8C_1249, e8C_3432, e8C_2144, e8C_1242, e8C_3433]
def e8Kt_2142 : Fin 10 → Fin 10 → ℕ := ![e8K_3413, e8K_3033, e8K_2281, e8K_2845, e8K_2164, e8K_1249, e8K_3432, e8K_2144, e8K_1242, e8K_3433]
theorem e8ok_2142 : CheckData e8C_2142 e8K_2142 e8P_2142 e8G_2142 e8Ct_2142 e8Kt_2142 e8Q_2142 e8H_2142 := by
  decide +kernel
theorem e8ca_2142 : e8cert.CheckAt ⟨2142, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2142
def e8Ct_2143 : Fin 10 → Mat 10 := ![e8C_3414, e8C_3434, e8C_2286, e8C_2846, e8C_1722, e8C_1681, e8C_3435, e8C_1244, e8C_3433, e8C_1242]
def e8Kt_2143 : Fin 10 → Fin 10 → ℕ := ![e8K_3414, e8K_3434, e8K_2286, e8K_2846, e8K_1722, e8K_1681, e8K_3435, e8K_1244, e8K_3433, e8K_1242]
theorem e8ok_2143 : CheckData e8C_2143 e8K_2143 e8P_2143 e8G_2143 e8Ct_2143 e8Kt_2143 e8Q_2143 e8H_2143 := by
  decide +kernel
theorem e8ca_2143 : e8cert.CheckAt ⟨2143, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2143
def e8Ct_2144 : Fin 10 → Mat 10 := ![e8C_3415, e8C_3035, e8C_2291, e8C_2849, e8C_2165, e8C_1250, e8C_3436, e8C_1243, e8C_2142, e8C_3437]
def e8Kt_2144 : Fin 10 → Fin 10 → ℕ := ![e8K_3415, e8K_3035, e8K_2291, e8K_2849, e8K_2165, e8K_1250, e8K_3436, e8K_1243, e8K_2142, e8K_3437]
theorem e8ok_2144 : CheckData e8C_2144 e8K_2144 e8P_2144 e8G_2144 e8Ct_2144 e8Kt_2144 e8Q_2144 e8H_2144 := by
  decide +kernel
theorem e8ca_2144 : e8cert.CheckAt ⟨2144, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2144
def e8Ct_2145 : Fin 10 → Mat 10 := ![e8C_3416, e8C_3438, e8C_2296, e8C_2850, e8C_1723, e8C_1682, e8C_3439, e8C_3437, e8C_1244, e8C_1243]
def e8Kt_2145 : Fin 10 → Fin 10 → ℕ := ![e8K_3416, e8K_3438, e8K_2296, e8K_2850, e8K_1723, e8K_1682, e8K_3439, e8K_3437, e8K_1244, e8K_1243]
theorem e8ok_2145 : CheckData e8C_2145 e8K_2145 e8P_2145 e8G_2145 e8Ct_2145 e8Kt_2145 e8Q_2145 e8H_2145 := by
  decide +kernel
theorem e8ca_2145 : e8cert.CheckAt ⟨2145, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2145
def e8Ct_2146 : Fin 10 → Mat 10 := ![e8C_3417, e8C_1244, e8C_3440, e8C_2717, e8C_1720, e8C_2776, e8C_3441, e8C_3434, e8C_3438, e8C_1911]
def e8Kt_2146 : Fin 10 → Fin 10 → ℕ := ![e8K_3417, e8K_1244, e8K_3440, e8K_2717, e8K_1720, e8K_2776, e8K_3441, e8K_3434, e8K_3438, e8K_1911]
theorem e8ok_2146 : CheckData e8C_2146 e8K_2146 e8P_2146 e8G_2146 e8Ct_2146 e8Kt_2146 e8Q_2146 e8H_2146 := by
  decide +kernel
theorem e8ca_2146 : e8cert.CheckAt ⟨2146, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2146
def e8Ct_2147 : Fin 10 → Mat 10 := ![e8C_3442, e8C_3441, e8C_2308, e8C_2852, e8C_1721, e8C_1680, e8C_1244, e8C_3443, e8C_3439, e8C_2140]
def e8Kt_2147 : Fin 10 → Fin 10 → ℕ := ![e8K_3442, e8K_3441, e8K_2308, e8K_2852, e8K_1721, e8K_1680, e8K_1244, e8K_3443, e8K_3439, e8K_2140]
theorem e8ok_2147 : CheckData e8C_2147 e8K_2147 e8P_2147 e8G_2147 e8Ct_2147 e8Kt_2147 e8Q_2147 e8H_2147 := by
  decide +kernel
theorem e8ca_2147 : e8cert.CheckAt ⟨2147, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2147
def e8Ct_2148 : Fin 10 → Mat 10 := ![e8C_1245, e8C_3039, e8C_2269, e8C_2413, e8C_1352, e8C_1274, e8C_2137, e8C_3444, e8C_3445, e8C_3446]
def e8Kt_2148 : Fin 10 → Fin 10 → ℕ := ![e8K_1245, e8K_3039, e8K_2269, e8K_2413, e8K_1352, e8K_1274, e8K_2137, e8K_3444, e8K_3445, e8K_3446]
theorem e8ok_2148 : CheckData e8C_2148 e8K_2148 e8P_2148 e8G_2148 e8Ct_2148 e8Kt_2148 e8Q_2148 e8H_2148 := by
  decide +kernel
theorem e8ca_2148 : e8cert.CheckAt ⟨2148, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2148
def e8Ct_2149 : Fin 10 → Mat 10 := ![e8C_3447, e8C_3040, e8C_2271, e8C_2840, e8C_2175, e8C_2152, e8C_2138, e8C_1245, e8C_3448, e8C_3449]
def e8Kt_2149 : Fin 10 → Fin 10 → ℕ := ![e8K_3447, e8K_3040, e8K_2271, e8K_2840, e8K_2175, e8K_2152, e8K_2138, e8K_1245, e8K_3448, e8K_3449]
theorem e8ok_2149 : CheckData e8C_2149 e8K_2149 e8P_2149 e8G_2149 e8Ct_2149 e8Kt_2149 e8Q_2149 e8H_2149 := by
  decide +kernel
theorem e8ca_2149 : e8cert.CheckAt ⟨2149, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2149

theorem e8chunk42 : ∀ (i : ℕ) (h : i < 5739), 2100 ≤ i → i < 2150 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2100, e8ca_2101, e8ca_2102, e8ca_2103, e8ca_2104, e8ca_2105, e8ca_2106, e8ca_2107, e8ca_2108, e8ca_2109, e8ca_2110, e8ca_2111, e8ca_2112, e8ca_2113, e8ca_2114, e8ca_2115, e8ca_2116, e8ca_2117, e8ca_2118, e8ca_2119, e8ca_2120, e8ca_2121, e8ca_2122, e8ca_2123, e8ca_2124, e8ca_2125, e8ca_2126, e8ca_2127, e8ca_2128, e8ca_2129, e8ca_2130, e8ca_2131, e8ca_2132, e8ca_2133, e8ca_2134, e8ca_2135, e8ca_2136, e8ca_2137, e8ca_2138, e8ca_2139, e8ca_2140, e8ca_2141, e8ca_2142, e8ca_2143, e8ca_2144, e8ca_2145, e8ca_2146, e8ca_2147, e8ca_2148, e8ca_2149]

end QuiverMutation.COQ3
