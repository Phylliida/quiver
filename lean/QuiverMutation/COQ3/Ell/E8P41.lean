import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2050–2099 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2050 : Fin 10 → Mat 10 := ![e8C_1190, e8C_1391, e8C_2562, e8C_3263, e8C_2078, e8C_2063, e8C_1178, e8C_2047, e8C_3300, e8C_3301]
def e8Kt_2050 : Fin 10 → Fin 10 → ℕ := ![e8K_1190, e8K_1391, e8K_2562, e8K_3263, e8K_2078, e8K_2063, e8K_1178, e8K_2047, e8K_3300, e8K_3301]
theorem e8ok_2050 : CheckData e8C_2050 e8K_2050 e8P_2050 e8G_2050 e8Ct_2050 e8Kt_2050 e8Q_2050 e8H_2050 := by
  decide +kernel
theorem e8ca_2050 : e8cert.CheckAt ⟨2050, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2050
def e8Ct_2051 : Fin 10 → Mat 10 := ![e8C_1191, e8C_1392, e8C_2554, e8C_3264, e8C_2076, e8C_1185, e8C_3302, e8C_2053, e8C_1178, e8C_3303]
def e8Kt_2051 : Fin 10 → Fin 10 → ℕ := ![e8K_1191, e8K_1392, e8K_2554, e8K_3264, e8K_2076, e8K_1185, e8K_3302, e8K_2053, e8K_1178, e8K_3303]
theorem e8ok_2051 : CheckData e8C_2051 e8K_2051 e8P_2051 e8G_2051 e8Ct_2051 e8Kt_2051 e8Q_2051 e8H_2051 := by
  decide +kernel
theorem e8ca_2051 : e8cert.CheckAt ⟨2051, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2051
def e8Ct_2052 : Fin 10 → Mat 10 := ![e8C_1192, e8C_2447, e8C_2561, e8C_3304, e8C_1421, e8C_1470, e8C_3305, e8C_1180, e8C_3303, e8C_1178]
def e8Kt_2052 : Fin 10 → Fin 10 → ℕ := ![e8K_1192, e8K_2447, e8K_2561, e8K_3304, e8K_1421, e8K_1470, e8K_3305, e8K_1180, e8K_3303, e8K_1178]
theorem e8ok_2052 : CheckData e8C_2052 e8K_2052 e8P_2052 e8G_2052 e8Ct_2052 e8Kt_2052 e8Q_2052 e8H_2052 := by
  decide +kernel
theorem e8ca_2052 : e8cert.CheckAt ⟨2052, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2052
def e8Ct_2053 : Fin 10 → Mat 10 := ![e8C_1193, e8C_1394, e8C_2570, e8C_3266, e8C_2079, e8C_1186, e8C_2591, e8C_1179, e8C_2051, e8C_3306]
def e8Kt_2053 : Fin 10 → Fin 10 → ℕ := ![e8K_1193, e8K_1394, e8K_2570, e8K_3266, e8K_2079, e8K_1186, e8K_2591, e8K_1179, e8K_2051, e8K_3306]
theorem e8ok_2053 : CheckData e8C_2053 e8K_2053 e8P_2053 e8G_2053 e8Ct_2053 e8Kt_2053 e8Q_2053 e8H_2053 := by
  decide +kernel
theorem e8ca_2053 : e8cert.CheckAt ⟨2053, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2053
def e8Ct_2054 : Fin 10 → Mat 10 := ![e8C_1194, e8C_2451, e8C_2577, e8C_3307, e8C_1425, e8C_1480, e8C_3308, e8C_3306, e8C_1180, e8C_1179]
def e8Kt_2054 : Fin 10 → Fin 10 → ℕ := ![e8K_1194, e8K_2451, e8K_2577, e8K_3307, e8K_1425, e8K_1480, e8K_3308, e8K_3306, e8K_1180, e8K_1179]
theorem e8ok_2054 : CheckData e8C_2054 e8K_2054 e8P_2054 e8G_2054 e8Ct_2054 e8Kt_2054 e8Q_2054 e8H_2054 := by
  decide +kernel
theorem e8ca_2054 : e8cert.CheckAt ⟨2054, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2054
def e8Ct_2055 : Fin 10 → Mat 10 := ![e8C_2082, e8C_3309, e8C_3310, e8C_1180, e8C_2496, e8C_2589, e8C_3311, e8C_3304, e8C_3307, e8C_2035]
def e8Kt_2055 : Fin 10 → Fin 10 → ℕ := ![e8K_2082, e8K_3309, e8K_3310, e8K_1180, e8K_2496, e8K_2589, e8K_3311, e8K_3304, e8K_3307, e8K_2035]
theorem e8ok_2055 : CheckData e8C_2055 e8K_2055 e8P_2055 e8G_2055 e8Ct_2055 e8Kt_2055 e8Q_2055 e8H_2055 := by
  decide +kernel
theorem e8ca_2055 : e8cert.CheckAt ⟨2055, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2055
def e8Ct_2056 : Fin 10 → Mat 10 := ![e8C_1196, e8C_3312, e8C_2591, e8C_3311, e8C_1429, e8C_1490, e8C_1180, e8C_3313, e8C_3308, e8C_2049]
def e8Kt_2056 : Fin 10 → Fin 10 → ℕ := ![e8K_1196, e8K_3312, e8K_2591, e8K_3311, e8K_1429, e8K_1490, e8K_1180, e8K_3313, e8K_3308, e8K_2049]
theorem e8ok_2056 : CheckData e8C_2056 e8K_2056 e8P_2056 e8G_2056 e8Ct_2056 e8Kt_2056 e8Q_2056 e8H_2056 := by
  decide +kernel
theorem e8ca_2056 : e8cert.CheckAt ⟨2056, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2056
def e8Ct_2057 : Fin 10 → Mat 10 := ![e8C_1197, e8C_1400, e8C_2537, e8C_3189, e8C_2092, e8C_2060, e8C_2047, e8C_1181, e8C_3314, e8C_3315]
def e8Kt_2057 : Fin 10 → Fin 10 → ℕ := ![e8K_1197, e8K_1400, e8K_2537, e8K_3189, e8K_2092, e8K_2060, e8K_2047, e8K_1181, e8K_3314, e8K_3315]
theorem e8ok_2057 : CheckData e8C_2057 e8K_2057 e8P_2057 e8G_2057 e8Ct_2057 e8Kt_2057 e8Q_2057 e8H_2057 := by
  decide +kernel
theorem e8ca_2057 : e8cert.CheckAt ⟨2057, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2057
def e8Ct_2058 : Fin 10 → Mat 10 := ![e8C_1198, e8C_1401, e8C_2529, e8C_3271, e8C_2090, e8C_1183, e8C_2048, e8C_3316, e8C_1181, e8C_3317]
def e8Kt_2058 : Fin 10 → Fin 10 → ℕ := ![e8K_1198, e8K_1401, e8K_2529, e8K_3271, e8K_2090, e8K_1183, e8K_2048, e8K_3316, e8K_1181, e8K_3317]
theorem e8ok_2058 : CheckData e8C_2058 e8K_2058 e8P_2058 e8G_2058 e8Ct_2058 e8Kt_2058 e8Q_2058 e8H_2058 := by
  decide +kernel
theorem e8ca_2058 : e8cert.CheckAt ⟨2058, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2058
def e8Ct_2059 : Fin 10 → Mat 10 := ![e8C_1199, e8C_2128, e8C_2536, e8C_3318, e8C_1439, e8C_1454, e8C_2049, e8C_3319, e8C_3317, e8C_1181]
def e8Kt_2059 : Fin 10 → Fin 10 → ℕ := ![e8K_1199, e8K_2128, e8K_2536, e8K_3318, e8K_1439, e8K_1454, e8K_2049, e8K_3319, e8K_3317, e8K_1181]
theorem e8ok_2059 : CheckData e8C_2059 e8K_2059 e8P_2059 e8G_2059 e8Ct_2059 e8Kt_2059 e8Q_2059 e8H_2059 := by
  decide +kernel
theorem e8ca_2059 : e8cert.CheckAt ⟨2059, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2059
def e8Ct_2060 : Fin 10 → Mat 10 := ![e8C_1200, e8C_1403, e8C_2521, e8C_3273, e8C_2094, e8C_1182, e8C_2063, e8C_2057, e8C_3320, e8C_3321]
def e8Kt_2060 : Fin 10 → Fin 10 → ℕ := ![e8K_1200, e8K_1403, e8K_2521, e8K_3273, e8K_2094, e8K_1182, e8K_2063, e8K_2057, e8K_3320, e8K_3321]
theorem e8ok_2060 : CheckData e8C_2060 e8K_2060 e8P_2060 e8G_2060 e8Ct_2060 e8Kt_2060 e8Q_2060 e8H_2060 := by
  decide +kernel
theorem e8ca_2060 : e8cert.CheckAt ⟨2060, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2060
def e8Ct_2061 : Fin 10 → Mat 10 := ![e8C_1201, e8C_1404, e8C_2518, e8C_3274, e8C_1201, e8C_3322, e8C_2064, e8C_2062, e8C_1182, e8C_2518]
def e8Kt_2061 : Fin 10 → Fin 10 → ℕ := ![e8K_1201, e8K_1404, e8K_2518, e8K_3274, e8K_1201, e8K_3322, e8K_2064, e8K_2062, e8K_1182, e8K_2518]
theorem e8ok_2061 : CheckData e8C_2061 e8K_2061 e8P_2061 e8G_2061 e8Ct_2061 e8Kt_2061 e8Q_2061 e8H_2061 := by
  decide +kernel
theorem e8ca_2061 : e8cert.CheckAt ⟨2061, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2061
def e8Ct_2062 : Fin 10 → Mat 10 := ![e8C_1202, e8C_1405, e8C_2526, e8C_3276, e8C_1202, e8C_2561, e8C_2066, e8C_1183, e8C_2061, e8C_2526]
def e8Kt_2062 : Fin 10 → Fin 10 → ℕ := ![e8K_1202, e8K_1405, e8K_2526, e8K_3276, e8K_1202, e8K_2561, e8K_2066, e8K_1183, e8K_2061, e8K_2526]
theorem e8ok_2062 : CheckData e8C_2062 e8K_2062 e8P_2062 e8G_2062 e8Ct_2062 e8Kt_2062 e8Q_2062 e8H_2062 := by
  decide +kernel
theorem e8ca_2062 : e8cert.CheckAt ⟨2062, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2062
def e8Ct_2063 : Fin 10 → Mat 10 := ![e8C_1203, e8C_1406, e8C_2547, e8C_3280, e8C_1525, e8C_1184, e8C_2050, e8C_2060, e8C_2498, e8C_2104]
def e8Kt_2063 : Fin 10 → Fin 10 → ℕ := ![e8K_1203, e8K_1406, e8K_2547, e8K_3280, e8K_1525, e8K_1184, e8K_2050, e8K_2060, e8K_2498, e8K_2104]
theorem e8ok_2063 : CheckData e8C_2063 e8K_2063 e8P_2063 e8G_2063 e8Ct_2063 e8Kt_2063 e8Q_2063 e8H_2063 := by
  decide +kernel
theorem e8ca_2063 : e8cert.CheckAt ⟨2063, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2063
def e8Ct_2064 : Fin 10 → Mat 10 := ![e8C_1204, e8C_1407, e8C_2544, e8C_3281, e8C_1204, e8C_3323, e8C_2065, e8C_2061, e8C_1184, e8C_2544]
def e8Kt_2064 : Fin 10 → Fin 10 → ℕ := ![e8K_1204, e8K_1407, e8K_2544, e8K_3281, e8K_1204, e8K_3323, e8K_2065, e8K_2061, e8K_1184, e8K_2544]
theorem e8ok_2064 : CheckData e8C_2064 e8K_2064 e8P_2064 e8G_2064 e8Ct_2064 e8Kt_2064 e8Q_2064 e8H_2064 := by
  decide +kernel
theorem e8ca_2064 : e8cert.CheckAt ⟨2064, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2064
def e8Ct_2065 : Fin 10 → Mat 10 := ![e8C_1205, e8C_1408, e8C_2551, e8C_3283, e8C_1205, e8C_2577, e8C_1185, e8C_2066, e8C_2064, e8C_2551]
def e8Kt_2065 : Fin 10 → Fin 10 → ℕ := ![e8K_1205, e8K_1408, e8K_2551, e8K_3283, e8K_1205, e8K_2577, e8K_1185, e8K_2066, e8K_2064, e8K_2551]
theorem e8ok_2065 : CheckData e8C_2065 e8K_2065 e8P_2065 e8G_2065 e8Ct_2065 e8Kt_2065 e8Q_2065 e8H_2065 := by
  decide +kernel
theorem e8ca_2065 : e8cert.CheckAt ⟨2065, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2065
def e8Ct_2066 : Fin 10 → Mat 10 := ![e8C_1206, e8C_1409, e8C_2454, e8C_3287, e8C_1206, e8C_1489, e8C_1186, e8C_2062, e8C_2065, e8C_2454]
def e8Kt_2066 : Fin 10 → Fin 10 → ℕ := ![e8K_1206, e8K_1409, e8K_2454, e8K_3287, e8K_1206, e8K_1489, e8K_1186, e8K_2062, e8K_2065, e8K_2454]
theorem e8ok_2066 : CheckData e8C_2066 e8K_2066 e8P_2066 e8G_2066 e8Ct_2066 e8Kt_2066 e8Q_2066 e8H_2066 := by
  decide +kernel
theorem e8ca_2066 : e8cert.CheckAt ⟨2066, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2066
def e8Ct_2067 : Fin 10 → Mat 10 := ![e8C_3294, e8C_1410, e8C_1758, e8C_3120, e8C_2108, e8C_2087, e8C_2073, e8C_2069, e8C_1187, e8C_3324]
def e8Kt_2067 : Fin 10 → Fin 10 → ℕ := ![e8K_3294, e8K_1410, e8K_1758, e8K_3120, e8K_2108, e8K_2087, e8K_2073, e8K_2069, e8K_1187, e8K_3324]
theorem e8ok_2067 : CheckData e8C_2067 e8K_2067 e8P_2067 e8G_2067 e8Ct_2067 e8Kt_2067 e8Q_2067 e8H_2067 := by
  decide +kernel
theorem e8ca_2067 : e8cert.CheckAt ⟨2067, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2067
def e8Ct_2068 : Fin 10 → Mat 10 := ![e8C_3295, e8C_2467, e8C_1759, e8C_3325, e8C_2109, e8C_2088, e8C_2074, e8C_2072, e8C_3326, e8C_1187]
def e8Kt_2068 : Fin 10 → Fin 10 → ℕ := ![e8K_3295, e8K_2467, e8K_1759, e8K_3325, e8K_2109, e8K_2088, e8K_2074, e8K_2072, e8K_3326, e8K_1187]
theorem e8ok_2068 : CheckData e8C_2068 e8K_2068 e8P_2068 e8G_2068 e8Ct_2068 e8Kt_2068 e8Q_2068 e8H_2068 := by
  decide +kernel
theorem e8ca_2068 : e8cert.CheckAt ⟨2068, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2068
def e8Ct_2069 : Fin 10 → Mat 10 := ![e8C_3296, e8C_1412, e8C_1760, e8C_3122, e8C_2110, e8C_2089, e8C_1641, e8C_1188, e8C_2067, e8C_2593]
def e8Kt_2069 : Fin 10 → Fin 10 → ℕ := ![e8K_3296, e8K_1412, e8K_1760, e8K_3122, e8K_2110, e8K_2089, e8K_1641, e8K_1188, e8K_2067, e8K_2593]
theorem e8ok_2069 : CheckData e8C_2069 e8K_2069 e8P_2069 e8G_2069 e8Ct_2069 e8Kt_2069 e8Q_2069 e8H_2069 := by
  decide +kernel
theorem e8ca_2069 : e8cert.CheckAt ⟨2069, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2069
def e8Ct_2070 : Fin 10 → Mat 10 := ![e8C_3297, e8C_2470, e8C_1761, e8C_3327, e8C_2111, e8C_2090, e8C_2081, e8C_3328, e8C_1189, e8C_1188]
def e8Kt_2070 : Fin 10 → Fin 10 → ℕ := ![e8K_3297, e8K_2470, e8K_1761, e8K_3327, e8K_2111, e8K_2090, e8K_2081, e8K_3328, e8K_1189, e8K_1188]
theorem e8ok_2070 : CheckData e8C_2070 e8K_2070 e8P_2070 e8G_2070 e8Ct_2070 e8Kt_2070 e8Q_2070 e8H_2070 := by
  decide +kernel
theorem e8ca_2070 : e8cert.CheckAt ⟨2070, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2070
def e8Ct_2071 : Fin 10 → Mat 10 := ![e8C_3329, e8C_3330, e8C_1762, e8C_1189, e8C_2112, e8C_2091, e8C_3138, e8C_3331, e8C_3327, e8C_1955]
def e8Kt_2071 : Fin 10 → Fin 10 → ℕ := ![e8K_3329, e8K_3330, e8K_1762, e8K_1189, e8K_2112, e8K_2091, e8K_3138, e8K_3331, e8K_3327, e8K_1955]
theorem e8ok_2071 : CheckData e8C_2071 e8K_2071 e8P_2071 e8G_2071 e8Ct_2071 e8Kt_2071 e8Q_2071 e8H_2071 := by
  decide +kernel
theorem e8ca_2071 : e8cert.CheckAt ⟨2071, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2071
def e8Ct_2072 : Fin 10 → Mat 10 := ![e8C_3299, e8C_3332, e8C_1763, e8C_3331, e8C_2113, e8C_2092, e8C_2086, e8C_1189, e8C_3333, e8C_2068]
def e8Kt_2072 : Fin 10 → Fin 10 → ℕ := ![e8K_3299, e8K_3332, e8K_1763, e8K_3331, e8K_2113, e8K_2092, e8K_2086, e8K_1189, e8K_3333, e8K_2068]
theorem e8ok_2072 : CheckData e8C_2072 e8K_2072 e8P_2072 e8G_2072 e8Ct_2072 e8Kt_2072 e8Q_2072 e8H_2072 := by
  decide +kernel
theorem e8ca_2072 : e8cert.CheckAt ⟨2072, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2072
def e8Ct_2073 : Fin 10 → Mat 10 := ![e8C_3300, e8C_1417, e8C_1764, e8C_3126, e8C_2114, e8C_1670, e8C_2075, e8C_2067, e8C_1190, e8C_3334]
def e8Kt_2073 : Fin 10 → Fin 10 → ℕ := ![e8K_3300, e8K_1417, e8K_1764, e8K_3126, e8K_2114, e8K_1670, e8K_2075, e8K_2067, e8K_1190, e8K_3334]
theorem e8ok_2073 : CheckData e8C_2073 e8K_2073 e8P_2073 e8G_2073 e8Ct_2073 e8Kt_2073 e8Q_2073 e8H_2073 := by
  decide +kernel
theorem e8ca_2073 : e8cert.CheckAt ⟨2073, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2073
def e8Ct_2074 : Fin 10 → Mat 10 := ![e8C_3301, e8C_2102, e8C_1529, e8C_3335, e8C_2115, e8C_1525, e8C_2078, e8C_2068, e8C_2499, e8C_1190]
def e8Kt_2074 : Fin 10 → Fin 10 → ℕ := ![e8K_3301, e8K_2102, e8K_1529, e8K_3335, e8K_2115, e8K_1525, e8K_2078, e8K_2068, e8K_2499, e8K_1190]
theorem e8ok_2074 : CheckData e8C_2074 e8K_2074 e8P_2074 e8G_2074 e8Ct_2074 e8Kt_2074 e8Q_2074 e8H_2074 := by
  decide +kernel
theorem e8ca_2074 : e8cert.CheckAt ⟨2074, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2074
def e8Ct_2075 : Fin 10 → Mat 10 := ![e8C_3302, e8C_1419, e8C_1765, e8C_3128, e8C_2116, e8C_1643, e8C_1191, e8C_1641, e8C_2073, e8C_2578]
def e8Kt_2075 : Fin 10 → Fin 10 → ℕ := ![e8K_3302, e8K_1419, e8K_1765, e8K_3128, e8K_2116, e8K_1643, e8K_1191, e8K_1641, e8K_2073, e8K_2578]
theorem e8ok_2075 : CheckData e8C_2075 e8K_2075 e8P_2075 e8G_2075 e8Ct_2075 e8Kt_2075 e8Q_2075 e8H_2075 := by
  decide +kernel
theorem e8ca_2075 : e8cert.CheckAt ⟨2075, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2075
def e8Ct_2076 : Fin 10 → Mat 10 := ![e8C_3303, e8C_2479, e8C_1766, e8C_3336, e8C_2106, e8C_2051, e8C_3337, e8C_2079, e8C_1192, e8C_1191]
def e8Kt_2076 : Fin 10 → Fin 10 → ℕ := ![e8K_3303, e8K_2479, e8K_1766, e8K_3336, e8K_2106, e8K_2051, e8K_3337, e8K_2079, e8K_1192, e8K_1191]
theorem e8ok_2076 : CheckData e8C_2076 e8K_2076 e8P_2076 e8G_2076 e8Ct_2076 e8Kt_2076 e8Q_2076 e8H_2076 := by
  decide +kernel
theorem e8ca_2076 : e8cert.CheckAt ⟨2076, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2076
def e8Ct_2077 : Fin 10 → Mat 10 := ![e8C_3338, e8C_3339, e8C_1767, e8C_1192, e8C_2099, e8C_3168, e8C_3340, e8C_1195, e8C_3336, e8C_1958]
def e8Kt_2077 : Fin 10 → Fin 10 → ℕ := ![e8K_3338, e8K_3339, e8K_1767, e8K_1192, e8K_2099, e8K_3168, e8K_3340, e8K_1195, e8K_3336, e8K_1958]
theorem e8ok_2077 : CheckData e8C_2077 e8K_2077 e8P_2077 e8G_2077 e8Ct_2077 e8Kt_2077 e8Q_2077 e8H_2077 := by
  decide +kernel
theorem e8ca_2077 : e8cert.CheckAt ⟨2077, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2077
def e8Ct_2078 : Fin 10 → Mat 10 := ![e8C_3305, e8C_3341, e8C_1768, e8C_3340, e8C_2105, e8C_2050, e8C_1192, e8C_2086, e8C_3342, e8C_2074]
def e8Kt_2078 : Fin 10 → Fin 10 → ℕ := ![e8K_3305, e8K_3341, e8K_1768, e8K_3340, e8K_2105, e8K_2050, e8K_1192, e8K_2086, e8K_3342, e8K_2074]
theorem e8ok_2078 : CheckData e8C_2078 e8K_2078 e8P_2078 e8G_2078 e8Ct_2078 e8Kt_2078 e8Q_2078 e8H_2078 := by
  decide +kernel
theorem e8ca_2078 : e8cert.CheckAt ⟨2078, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2078
def e8Ct_2079 : Fin 10 → Mat 10 := ![e8C_3306, e8C_2487, e8C_1769, e8C_3343, e8C_2107, e8C_2053, e8C_2592, e8C_1194, e8C_2076, e8C_1193]
def e8Kt_2079 : Fin 10 → Fin 10 → ℕ := ![e8K_3306, e8K_2487, e8K_1769, e8K_3343, e8K_2107, e8K_2053, e8K_2592, e8K_1194, e8K_2076, e8K_1193]
theorem e8ok_2079 : CheckData e8C_2079 e8K_2079 e8P_2079 e8G_2079 e8Ct_2079 e8Kt_2079 e8Q_2079 e8H_2079 := by
  decide +kernel
theorem e8ca_2079 : e8cert.CheckAt ⟨2079, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2079
def e8Ct_2080 : Fin 10 → Mat 10 := ![e8C_3344, e8C_3345, e8C_1770, e8C_1194, e8C_2100, e8C_3175, e8C_3346, e8C_3343, e8C_1195, e8C_1960]
def e8Kt_2080 : Fin 10 → Fin 10 → ℕ := ![e8K_3344, e8K_3345, e8K_1770, e8K_1194, e8K_2100, e8K_3175, e8K_3346, e8K_3343, e8K_1195, e8K_1960]
theorem e8ok_2080 : CheckData e8C_2080 e8K_2080 e8P_2080 e8G_2080 e8Ct_2080 e8Kt_2080 e8Q_2080 e8H_2080 := by
  decide +kernel
theorem e8ca_2080 : e8cert.CheckAt ⟨2080, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2080
def e8Ct_2081 : Fin 10 → Mat 10 := ![e8C_3308, e8C_3347, e8C_1771, e8C_3346, e8C_2103, e8C_2048, e8C_1194, e8C_3348, e8C_1196, e8C_2070]
def e8Kt_2081 : Fin 10 → Fin 10 → ℕ := ![e8K_3308, e8K_3347, e8K_1771, e8K_3346, e8K_2103, e8K_2048, e8K_1194, e8K_3348, e8K_1196, e8K_2070]
theorem e8ok_2081 : CheckData e8C_2081 e8K_2081 e8P_2081 e8G_2081 e8Ct_2081 e8Kt_2081 e8Q_2081 e8H_2081 := by
  decide +kernel
theorem e8ca_2081 : e8cert.CheckAt ⟨2081, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2081
def e8Ct_2082 : Fin 10 → Mat 10 := ![e8C_1195, e8C_3349, e8C_2915, e8C_2055, e8C_3350, e8C_3351, e8C_3352, e8C_3338, e8C_3344, e8C_1961]
def e8Kt_2082 : Fin 10 → Fin 10 → ℕ := ![e8K_1195, e8K_3349, e8K_2915, e8K_2055, e8K_3350, e8K_3351, e8K_3352, e8K_3338, e8K_3344, e8K_1961]
theorem e8ok_2082 : CheckData e8C_2082 e8K_2082 e8P_2082 e8G_2082 e8Ct_2082 e8Kt_2082 e8Q_2082 e8H_2082 := by
  decide +kernel
theorem e8ca_2082 : e8cert.CheckAt ⟨2082, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2082
def e8Ct_2083 : Fin 10 → Mat 10 := ![e8C_3353, e8C_1195, e8C_2716, e8C_1428, e8C_2101, e8C_3181, e8C_3354, e8C_3339, e8C_3345, e8C_1294]
def e8Kt_2083 : Fin 10 → Fin 10 → ℕ := ![e8K_3353, e8K_1195, e8K_2716, e8K_1428, e8K_2101, e8K_3181, e8K_3354, e8K_3339, e8K_3345, e8K_1294]
theorem e8ok_2083 : CheckData e8C_2083 e8K_2083 e8P_2083 e8G_2083 e8Ct_2083 e8Kt_2083 e8Q_2083 e8H_2083 := by
  decide +kernel
theorem e8ca_2083 : e8cert.CheckAt ⟨2083, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2083
def e8Ct_2084 : Fin 10 → Mat 10 := ![e8C_3352, e8C_3263, e8C_1774, e8C_1196, e8C_2098, e8C_3183, e8C_1195, e8C_3355, e8C_3346, e8C_3138]
def e8Kt_2084 : Fin 10 → Fin 10 → ℕ := ![e8K_3352, e8K_3263, e8K_1774, e8K_1196, e8K_2098, e8K_3183, e8K_1195, e8K_3355, e8K_3346, e8K_3138]
theorem e8ok_2084 : CheckData e8C_2084 e8K_2084 e8P_2084 e8G_2084 e8Ct_2084 e8Kt_2084 e8Q_2084 e8H_2084 := by
  decide +kernel
theorem e8ca_2084 : e8cert.CheckAt ⟨2084, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2084
def e8Ct_2085 : Fin 10 → Mat 10 := ![e8C_3312, e8C_1196, e8C_2760, e8C_3356, e8C_2104, e8C_2049, e8C_1429, e8C_3357, e8C_3347, e8C_1414]
def e8Kt_2085 : Fin 10 → Fin 10 → ℕ := ![e8K_3312, e8K_1196, e8K_2760, e8K_3356, e8K_2104, e8K_2049, e8K_1429, e8K_3357, e8K_3347, e8K_1414]
theorem e8ok_2085 : CheckData e8C_2085 e8K_2085 e8P_2085 e8G_2085 e8Ct_2085 e8Kt_2085 e8Q_2085 e8H_2085 := by
  decide +kernel
theorem e8ca_2085 : e8cert.CheckAt ⟨2085, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2085
def e8Ct_2086 : Fin 10 → Mat 10 := ![e8C_3313, e8C_3358, e8C_1776, e8C_3355, e8C_2102, e8C_2047, e8C_2078, e8C_1196, e8C_3359, e8C_2072]
def e8Kt_2086 : Fin 10 → Fin 10 → ℕ := ![e8K_3313, e8K_3358, e8K_1776, e8K_3355, e8K_2102, e8K_2047, e8K_2078, e8K_1196, e8K_3359, e8K_2072]
theorem e8ok_2086 : CheckData e8C_2086 e8K_2086 e8P_2086 e8G_2086 e8Ct_2086 e8Kt_2086 e8Q_2086 e8H_2086 := by
  decide +kernel
theorem e8ca_2086 : e8cert.CheckAt ⟨2086, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2086
def e8Ct_2087 : Fin 10 → Mat 10 := ![e8C_3314, e8C_1435, e8C_1777, e8C_3139, e8C_1661, e8C_2093, e8C_2067, e8C_2089, e8C_1197, e8C_3360]
def e8Kt_2087 : Fin 10 → Fin 10 → ℕ := ![e8K_3314, e8K_1435, e8K_1777, e8K_3139, e8K_1661, e8K_2093, e8K_2067, e8K_2089, e8K_1197, e8K_3360]
theorem e8ok_2087 : CheckData e8C_2087 e8K_2087 e8P_2087 e8G_2087 e8Ct_2087 e8Kt_2087 e8Q_2087 e8H_2087 := by
  decide +kernel
theorem e8ca_2087 : e8cert.CheckAt ⟨2087, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2087
def e8Ct_2088 : Fin 10 → Mat 10 := ![e8C_3315, e8C_2510, e8C_1778, e8C_3361, e8C_2128, e8C_2094, e8C_2068, e8C_2092, e8C_3362, e8C_1197]
def e8Kt_2088 : Fin 10 → Fin 10 → ℕ := ![e8K_3315, e8K_2510, e8K_1778, e8K_3361, e8K_2128, e8K_2094, e8K_2068, e8K_2092, e8K_3362, e8K_1197]
theorem e8ok_2088 : CheckData e8C_2088 e8K_2088 e8P_2088 e8G_2088 e8Ct_2088 e8Kt_2088 e8Q_2088 e8H_2088 := by
  decide +kernel
theorem e8ca_2088 : e8cert.CheckAt ⟨2088, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2088
def e8Ct_2089 : Fin 10 → Mat 10 := ![e8C_3316, e8C_1437, e8C_1779, e8C_3141, e8C_1674, e8C_1642, e8C_2069, e8C_1198, e8C_2087, e8C_2562]
def e8Kt_2089 : Fin 10 → Fin 10 → ℕ := ![e8K_3316, e8K_1437, e8K_1779, e8K_3141, e8K_1674, e8K_1642, e8K_2069, e8K_1198, e8K_2087, e8K_2562]
theorem e8ok_2089 : CheckData e8C_2089 e8K_2089 e8P_2089 e8G_2089 e8Ct_2089 e8Kt_2089 e8Q_2089 e8H_2089 := by
  decide +kernel
theorem e8ca_2089 : e8cert.CheckAt ⟨2089, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2089
def e8Ct_2090 : Fin 10 → Mat 10 := ![e8C_3317, e8C_2118, e8C_1537, e8C_3363, e8C_1535, e8C_2058, e8C_2070, e8C_2621, e8C_1199, e8C_1198]
def e8Kt_2090 : Fin 10 → Fin 10 → ℕ := ![e8K_3317, e8K_2118, e8K_1537, e8K_3363, e8K_1535, e8K_2058, e8K_2070, e8K_2621, e8K_1199, e8K_1198]
theorem e8ok_2090 : CheckData e8C_2090 e8K_2090 e8P_2090 e8G_2090 e8Ct_2090 e8Kt_2090 e8Q_2090 e8H_2090 := by
  decide +kernel
theorem e8ca_2090 : e8cert.CheckAt ⟨2090, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2090
def e8Ct_2091 : Fin 10 → Mat 10 := ![e8C_3364, e8C_3365, e8C_1780, e8C_1199, e8C_2127, e8C_3156, e8C_2071, e8C_3366, e8C_3363, e8C_1965]
def e8Kt_2091 : Fin 10 → Fin 10 → ℕ := ![e8K_3364, e8K_3365, e8K_1780, e8K_1199, e8K_2127, e8K_3156, e8K_2071, e8K_3366, e8K_3363, e8K_1965]
theorem e8ok_2091 : CheckData e8C_2091 e8K_2091 e8P_2091 e8G_2091 e8Ct_2091 e8Kt_2091 e8Q_2091 e8H_2091 := by
  decide +kernel
theorem e8ca_2091 : e8cert.CheckAt ⟨2091, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2091
def e8Ct_2092 : Fin 10 → Mat 10 := ![e8C_3319, e8C_3319, e8C_1441, e8C_3366, e8C_1439, e8C_2057, e8C_2072, e8C_1199, e8C_2473, e8C_2088]
def e8Kt_2092 : Fin 10 → Fin 10 → ℕ := ![e8K_3319, e8K_3319, e8K_1441, e8K_3366, e8K_1439, e8K_2057, e8K_2072, e8K_1199, e8K_2473, e8K_2088]
theorem e8ok_2092 : CheckData e8C_2092 e8K_2092 e8P_2092 e8G_2092 e8Ct_2092 e8Kt_2092 e8Q_2092 e8H_2092 := by
  decide +kernel
theorem e8ca_2092 : e8cert.CheckAt ⟨2092, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2092
def e8Ct_2093 : Fin 10 → Mat 10 := ![e8C_3320, e8C_1442, e8C_1781, e8C_3145, e8C_1665, e8C_2095, e8C_1670, e8C_2087, e8C_1200, e8C_3367]
def e8Kt_2093 : Fin 10 → Fin 10 → ℕ := ![e8K_3320, e8K_1442, e8K_1781, e8K_3145, e8K_1665, e8K_2095, e8K_1670, e8K_2087, e8K_1200, e8K_3367]
theorem e8ok_2093 : CheckData e8C_2093 e8K_2093 e8P_2093 e8G_2093 e8Ct_2093 e8Kt_2093 e8Q_2093 e8H_2093 := by
  decide +kernel
theorem e8ca_2093 : e8cert.CheckAt ⟨2093, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2093
def e8Ct_2094 : Fin 10 → Mat 10 := ![e8C_3321, e8C_2103, e8C_1523, e8C_3368, e8C_1521, e8C_2060, e8C_1525, e8C_2088, e8C_2490, e8C_1200]
def e8Kt_2094 : Fin 10 → Fin 10 → ℕ := ![e8K_3321, e8K_2103, e8K_1523, e8K_3368, e8K_1521, e8K_2060, e8K_1525, e8K_2088, e8K_2490, e8K_1200]
theorem e8ok_2094 : CheckData e8C_2094 e8K_2094 e8P_2094 e8G_2094 e8Ct_2094 e8Kt_2094 e8Q_2094 e8H_2094 := by
  decide +kernel
theorem e8ca_2094 : e8cert.CheckAt ⟨2094, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2094
def e8Ct_2095 : Fin 10 → Mat 10 := ![e8C_3322, e8C_1444, e8C_1782, e8C_3147, e8C_1648, e8C_1201, e8C_2096, e8C_1642, e8C_2093, e8C_2554]
def e8Kt_2095 : Fin 10 → Fin 10 → ℕ := ![e8K_3322, e8K_1444, e8K_1782, e8K_3147, e8K_1648, e8K_1201, e8K_2096, e8K_1642, e8K_2093, e8K_2554]
theorem e8ok_2095 : CheckData e8C_2095 e8K_2095 e8P_2095 e8G_2095 e8Ct_2095 e8Kt_2095 e8Q_2095 e8H_2095 := by
  decide +kernel
theorem e8ca_2095 : e8cert.CheckAt ⟨2095, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2095
def e8Ct_2096 : Fin 10 → Mat 10 := ![e8C_3323, e8C_1460, e8C_1783, e8C_3159, e8C_1649, e8C_1204, e8C_1643, e8C_2095, e8C_1670, e8C_2570]
def e8Kt_2096 : Fin 10 → Fin 10 → ℕ := ![e8K_3323, e8K_1460, e8K_1783, e8K_3159, e8K_1649, e8K_1204, e8K_1643, e8K_2095, e8K_1670, e8K_2570]
theorem e8ok_2096 : CheckData e8C_2096 e8K_2096 e8P_2096 e8G_2096 e8Ct_2096 e8Kt_2096 e8Q_2096 e8H_2096 := by
  decide +kernel
theorem e8ca_2096 : e8cert.CheckAt ⟨2096, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2096
def e8Ct_2097 : Fin 10 → Mat 10 := ![e8C_1720, e8C_2605, e8C_1207, e8C_1524, e8C_2000, e8C_3350, e8C_3369, e8C_3370, e8C_3371, e8C_3372]
def e8Kt_2097 : Fin 10 → Fin 10 → ℕ := ![e8K_1720, e8K_2605, e8K_1207, e8K_1524, e8K_2000, e8K_3350, e8K_3369, e8K_3370, e8K_3371, e8K_3372]
theorem e8ok_2097 : CheckData e8C_2097 e8K_2097 e8P_2097 e8G_2097 e8Ct_2097 e8Kt_2097 e8Q_2097 e8H_2097 := by
  decide +kernel
theorem e8ca_2097 : e8cert.CheckAt ⟨2097, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2097
def e8Ct_2098 : Fin 10 → Mat 10 := ![e8C_1988, e8C_1500, e8C_3369, e8C_1208, e8C_3214, e8C_2084, e8C_1207, e8C_3373, e8C_3374, e8C_3260]
def e8Kt_2098 : Fin 10 → Fin 10 → ℕ := ![e8K_1988, e8K_1500, e8K_3369, e8K_1208, e8K_3214, e8K_2084, e8K_1207, e8K_3373, e8K_3374, e8K_3260]
theorem e8ok_2098 : CheckData e8C_2098 e8K_2098 e8P_2098 e8G_2098 e8Ct_2098 e8Kt_2098 e8Q_2098 e8H_2098 := by
  decide +kernel
theorem e8ca_2098 : e8cert.CheckAt ⟨2098, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2098
def e8Ct_2099 : Fin 10 → Mat 10 := ![e8C_1989, e8C_1501, e8C_3370, e8C_1209, e8C_1997, e8C_2077, e8C_3375, e8C_1207, e8C_3376, e8C_3377]
def e8Kt_2099 : Fin 10 → Fin 10 → ℕ := ![e8K_1989, e8K_1501, e8K_3370, e8K_1209, e8K_1997, e8K_2077, e8K_3375, e8K_1207, e8K_3376, e8K_3377]
theorem e8ok_2099 : CheckData e8C_2099 e8K_2099 e8P_2099 e8G_2099 e8Ct_2099 e8Kt_2099 e8Q_2099 e8H_2099 := by
  decide +kernel
theorem e8ca_2099 : e8cert.CheckAt ⟨2099, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2099

theorem e8chunk41 : ∀ (i : ℕ) (h : i < 5739), 2050 ≤ i → i < 2100 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2050, e8ca_2051, e8ca_2052, e8ca_2053, e8ca_2054, e8ca_2055, e8ca_2056, e8ca_2057, e8ca_2058, e8ca_2059, e8ca_2060, e8ca_2061, e8ca_2062, e8ca_2063, e8ca_2064, e8ca_2065, e8ca_2066, e8ca_2067, e8ca_2068, e8ca_2069, e8ca_2070, e8ca_2071, e8ca_2072, e8ca_2073, e8ca_2074, e8ca_2075, e8ca_2076, e8ca_2077, e8ca_2078, e8ca_2079, e8ca_2080, e8ca_2081, e8ca_2082, e8ca_2083, e8ca_2084, e8ca_2085, e8ca_2086, e8ca_2087, e8ca_2088, e8ca_2089, e8ca_2090, e8ca_2091, e8ca_2092, e8ca_2093, e8ca_2094, e8ca_2095, e8ca_2096, e8ca_2097, e8ca_2098, e8ca_2099]

end QuiverMutation.COQ3
