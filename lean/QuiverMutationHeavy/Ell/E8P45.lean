import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2250–2299 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2250 : Fin 10 → Mat 10 := ![e8C_3526, e8C_3141, e8C_1601, e8C_1437, e8C_1675, e8C_1652, e8C_2225, e8C_1297, e8C_2248, e8C_3625]
def e8Kt_2250 : Fin 10 → Fin 10 → ℕ := ![e8K_3526, e8K_3141, e8K_1601, e8K_1437, e8K_1675, e8K_1652, e8K_2225, e8K_1297, e8K_2248, e8K_3625]
theorem e8ok_2250 : CheckData e8C_2250 e8K_2250 e8P_2250 e8G_2250 e8Ct_2250 e8Kt_2250 e8Q_2250 e8H_2250 := by
  decide +kernel
theorem e8ca_2250 : e8cert.CheckAt ⟨2250, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2250
def e8Ct_2251 : Fin 10 → Mat 10 := ![e8C_3626, e8C_3627, e8C_2723, e8C_2513, e8C_2367, e8C_2265, e8C_2226, e8C_3628, e8C_1298, e8C_1297]
def e8Kt_2251 : Fin 10 → Fin 10 → ℕ := ![e8K_3626, e8K_3627, e8K_2723, e8K_2513, e8K_2367, e8K_2265, e8K_2226, e8K_3628, e8K_1298, e8K_1297]
theorem e8ok_2251 : CheckData e8C_2251 e8K_2251 e8P_2251 e8G_2251 e8Ct_2251 e8Kt_2251 e8Q_2251 e8H_2251 := by
  decide +kernel
theorem e8ca_2251 : e8cert.CheckAt ⟨2251, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2251
def e8Ct_2252 : Fin 10 → Mat 10 := ![e8C_1298, e8C_3629, e8C_2724, e8C_2515, e8C_3630, e8C_3541, e8C_2227, e8C_3631, e8C_3626, e8C_2201]
def e8Kt_2252 : Fin 10 → Fin 10 → ℕ := ![e8K_1298, e8K_3629, e8K_2724, e8K_2515, e8K_3630, e8K_3541, e8K_2227, e8K_3631, e8K_3626, e8K_2201]
theorem e8ok_2252 : CheckData e8C_2252 e8K_2252 e8P_2252 e8G_2252 e8Ct_2252 e8Kt_2252 e8Q_2252 e8H_2252 := by
  decide +kernel
theorem e8ca_2252 : e8cert.CheckAt ⟨2252, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2252
def e8Ct_2253 : Fin 10 → Mat 10 := ![e8C_3629, e8C_1298, e8C_2725, e8C_3365, e8C_2369, e8C_3155, e8C_2228, e8C_3632, e8C_3627, e8C_1965]
def e8Kt_2253 : Fin 10 → Fin 10 → ℕ := ![e8K_3629, e8K_1298, e8K_2725, e8K_3365, e8K_2369, e8K_3155, e8K_2228, e8K_3632, e8K_3627, e8K_1965]
theorem e8ok_2253 : CheckData e8C_2253 e8K_2253 e8P_2253 e8G_2253 e8Ct_2253 e8Kt_2253 e8Q_2253 e8H_2253 := by
  decide +kernel
theorem e8ca_2253 : e8cert.CheckAt ⟨2253, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2253
def e8Ct_2254 : Fin 10 → Mat 10 := ![e8C_3631, e8C_3632, e8C_3633, e8C_3634, e8C_2370, e8C_2271, e8C_2229, e8C_1298, e8C_3635, e8C_2249]
def e8Kt_2254 : Fin 10 → Fin 10 → ℕ := ![e8K_3631, e8K_3632, e8K_3633, e8K_3634, e8K_2370, e8K_2271, e8K_2229, e8K_1298, e8K_3635, e8K_2249]
theorem e8ok_2254 : CheckData e8C_2254 e8K_2254 e8P_2254 e8G_2254 e8Ct_2254 e8Kt_2254 e8Q_2254 e8H_2254 := by
  decide +kernel
theorem e8ca_2254 : e8cert.CheckAt ⟨2254, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2254
def e8Ct_2255 : Fin 10 → Mat 10 := ![e8C_3531, e8C_3145, e8C_1605, e8C_1442, e8C_1666, e8C_2257, e8C_1672, e8C_2248, e8C_1299, e8C_3636]
def e8Kt_2255 : Fin 10 → Fin 10 → ℕ := ![e8K_3531, e8K_3145, e8K_1605, e8K_1442, e8K_1666, e8K_2257, e8K_1672, e8K_2248, e8K_1299, e8K_3636]
theorem e8ok_2255 : CheckData e8C_2255 e8K_2255 e8P_2255 e8G_2255 e8Ct_2255 e8Kt_2255 e8Q_2255 e8H_2255 := by
  decide +kernel
theorem e8ca_2255 : e8cert.CheckAt ⟨2255, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2255
def e8Ct_2256 : Fin 10 → Mat 10 := ![e8C_3637, e8C_3638, e8C_2727, e8C_2517, e8C_2376, e8C_2261, e8C_2272, e8C_2249, e8C_3639, e8C_1299]
def e8Kt_2256 : Fin 10 → Fin 10 → ℕ := ![e8K_3637, e8K_3638, e8K_2727, e8K_2517, e8K_2376, e8K_2261, e8K_2272, e8K_2249, e8K_3639, e8K_1299]
theorem e8ok_2256 : CheckData e8C_2256 e8K_2256 e8P_2256 e8G_2256 e8Ct_2256 e8Kt_2256 e8Q_2256 e8H_2256 := by
  decide +kernel
theorem e8ca_2256 : e8cert.CheckAt ⟨2256, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2256
def e8Ct_2257 : Fin 10 → Mat 10 := ![e8C_3533, e8C_3147, e8C_1607, e8C_1444, e8C_1658, e8C_1300, e8C_2273, e8C_1652, e8C_2255, e8C_3640]
def e8Kt_2257 : Fin 10 → Fin 10 → ℕ := ![e8K_3533, e8K_3147, e8K_1607, e8K_1444, e8K_1658, e8K_1300, e8K_2273, e8K_1652, e8K_2255, e8K_3640]
theorem e8ok_2257 : CheckData e8C_2257 e8K_2257 e8P_2257 e8G_2257 e8Ct_2257 e8Kt_2257 e8Q_2257 e8H_2257 := by
  decide +kernel
theorem e8ca_2257 : e8cert.CheckAt ⟨2257, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2257
def e8Ct_2258 : Fin 10 → Mat 10 := ![e8C_3641, e8C_3642, e8C_2671, e8C_2519, e8C_2153, e8C_3643, e8C_2274, e8C_2262, e8C_1301, e8C_1300]
def e8Kt_2258 : Fin 10 → Fin 10 → ℕ := ![e8K_3641, e8K_3642, e8K_2671, e8K_2519, e8K_2153, e8K_3643, e8K_2274, e8K_2262, e8K_1301, e8K_1300]
theorem e8ok_2258 : CheckData e8C_2258 e8K_2258 e8P_2258 e8G_2258 e8Ct_2258 e8Kt_2258 e8Q_2258 e8H_2258 := by
  decide +kernel
theorem e8ca_2258 : e8cert.CheckAt ⟨2258, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2258
def e8Ct_2259 : Fin 10 → Mat 10 := ![e8C_1301, e8C_3644, e8C_2388, e8C_2522, e8C_1705, e8C_3645, e8C_2275, e8C_1304, e8C_3641, e8C_2204]
def e8Kt_2259 : Fin 10 → Fin 10 → ℕ := ![e8K_1301, e8K_3644, e8K_2388, e8K_2522, e8K_1705, e8K_3645, e8K_2275, e8K_1304, e8K_3641, e8K_2204]
theorem e8ok_2259 : CheckData e8C_2259 e8K_2259 e8P_2259 e8G_2259 e8Ct_2259 e8Kt_2259 e8Q_2259 e8H_2259 := by
  decide +kernel
theorem e8ca_2259 : e8cert.CheckAt ⟨2259, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2259
def e8Ct_2260 : Fin 10 → Mat 10 := ![e8C_3644, e8C_1301, e8C_2652, e8C_3275, e8C_3019, e8C_3646, e8C_2276, e8C_1305, e8C_3642, e8C_1968]
def e8Kt_2260 : Fin 10 → Fin 10 → ℕ := ![e8K_3644, e8K_1301, e8K_2652, e8K_3275, e8K_3019, e8K_3646, e8K_2276, e8K_1305, e8K_3642, e8K_1968]
theorem e8ok_2260 : CheckData e8C_2260 e8K_2260 e8P_2260 e8G_2260 e8Ct_2260 e8Kt_2260 e8Q_2260 e8H_2260 := by
  decide +kernel
theorem e8ca_2260 : e8cert.CheckAt ⟨2260, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2260
def e8Ct_2261 : Fin 10 → Mat 10 := ![e8C_3645, e8C_3646, e8C_3647, e8C_3648, e8C_2152, e8C_1301, e8C_2277, e8C_2271, e8C_3649, e8C_2256]
def e8Kt_2261 : Fin 10 → Fin 10 → ℕ := ![e8K_3645, e8K_3646, e8K_3647, e8K_3648, e8K_2152, e8K_1301, e8K_2277, e8K_2271, e8K_3649, e8K_2256]
theorem e8ok_2261 : CheckData e8C_2261 e8K_2261 e8P_2261 e8G_2261 e8Ct_2261 e8Kt_2261 e8Q_2261 e8H_2261 := by
  decide +kernel
theorem e8ca_2261 : e8cert.CheckAt ⟨2261, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2261
def e8Ct_2262 : Fin 10 → Mat 10 := ![e8C_3650, e8C_3651, e8C_2672, e8C_2527, e8C_2154, e8C_3652, e8C_2288, e8C_1303, e8C_2258, e8C_1302]
def e8Kt_2262 : Fin 10 → Fin 10 → ℕ := ![e8K_3650, e8K_3651, e8K_2672, e8K_2527, e8K_2154, e8K_3652, e8K_2288, e8K_1303, e8K_2258, e8K_1302]
theorem e8ok_2262 : CheckData e8C_2262 e8K_2262 e8P_2262 e8G_2262 e8Ct_2262 e8Kt_2262 e8Q_2262 e8H_2262 := by
  decide +kernel
theorem e8ca_2262 : e8cert.CheckAt ⟨2262, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2262
def e8Ct_2263 : Fin 10 → Mat 10 := ![e8C_1303, e8C_3653, e8C_2389, e8C_2530, e8C_1707, e8C_3654, e8C_1317, e8C_3650, e8C_1304, e8C_2206]
def e8Kt_2263 : Fin 10 → Fin 10 → ℕ := ![e8K_1303, e8K_3653, e8K_2389, e8K_2530, e8K_1707, e8K_3654, e8K_1317, e8K_3650, e8K_1304, e8K_2206]
theorem e8ok_2263 : CheckData e8C_2263 e8K_2263 e8P_2263 e8G_2263 e8Ct_2263 e8Kt_2263 e8Q_2263 e8H_2263 := by
  decide +kernel
theorem e8ca_2263 : e8cert.CheckAt ⟨2263, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2263
def e8Ct_2264 : Fin 10 → Mat 10 := ![e8C_3653, e8C_1303, e8C_2653, e8C_3277, e8C_3020, e8C_3655, e8C_1318, e8C_3651, e8C_1305, e8C_1970]
def e8Kt_2264 : Fin 10 → Fin 10 → ℕ := ![e8K_3653, e8K_1303, e8K_2653, e8K_3277, e8K_3020, e8K_3655, e8K_1318, e8K_3651, e8K_1305, e8K_1970]
theorem e8ok_2264 : CheckData e8C_2264 e8K_2264 e8P_2264 e8G_2264 e8Ct_2264 e8Kt_2264 e8Q_2264 e8H_2264 := by
  decide +kernel
theorem e8ca_2264 : e8cert.CheckAt ⟨2264, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2264
def e8Ct_2265 : Fin 10 → Mat 10 := ![e8C_3654, e8C_3655, e8C_3656, e8C_3657, e8C_2150, e8C_1303, e8C_2297, e8C_3658, e8C_1306, e8C_2251]
def e8Kt_2265 : Fin 10 → Fin 10 → ℕ := ![e8K_3654, e8K_3655, e8K_3656, e8K_3657, e8K_2150, e8K_1303, e8K_2297, e8K_3658, e8K_1306, e8K_2251]
theorem e8ok_2265 : CheckData e8C_2265 e8K_2265 e8P_2265 e8G_2265 e8Ct_2265 e8Kt_2265 e8Q_2265 e8H_2265 := by
  decide +kernel
theorem e8ca_2265 : e8cert.CheckAt ⟨2265, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2265
def e8Ct_2266 : Fin 10 → Mat 10 := ![e8C_1305, e8C_1304, e8C_2379, e8C_3278, e8C_1971, e8C_3659, e8C_1320, e8C_3644, e8C_3653, e8C_3103]
def e8Kt_2266 : Fin 10 → Fin 10 → ℕ := ![e8K_1305, e8K_1304, e8K_2379, e8K_3278, e8K_1971, e8K_3659, e8K_1320, e8K_3644, e8K_3653, e8K_3103]
theorem e8ok_2266 : CheckData e8C_2266 e8K_2266 e8P_2266 e8G_2266 e8Ct_2266 e8Kt_2266 e8Q_2266 e8H_2266 := by
  decide +kernel
theorem e8ca_2266 : e8cert.CheckAt ⟨2266, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2266
def e8Ct_2267 : Fin 10 → Mat 10 := ![e8C_1306, e8C_3659, e8C_3660, e8C_3661, e8C_1708, e8C_1304, e8C_2301, e8C_3662, e8C_3654, e8C_3541]
def e8Kt_2267 : Fin 10 → Fin 10 → ℕ := ![e8K_1306, e8K_3659, e8K_3660, e8K_3661, e8K_1708, e8K_1304, e8K_2301, e8K_3662, e8K_3654, e8K_3541]
theorem e8ok_2267 : CheckData e8C_2267 e8K_2267 e8P_2267 e8G_2267 e8Ct_2267 e8Kt_2267 e8Q_2267 e8H_2267 := by
  decide +kernel
theorem e8ca_2267 : e8cert.CheckAt ⟨2267, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2267
def e8Ct_2268 : Fin 10 → Mat 10 := ![e8C_3659, e8C_1306, e8C_3663, e8C_3442, e8C_3018, e8C_1305, e8C_2304, e8C_2789, e8C_3655, e8C_3155]
def e8Kt_2268 : Fin 10 → Fin 10 → ℕ := ![e8K_3659, e8K_1306, e8K_3663, e8K_3442, e8K_3018, e8K_1305, e8K_2304, e8K_2789, e8K_3655, e8K_3155]
theorem e8ok_2268 : CheckData e8C_2268 e8K_2268 e8P_2268 e8G_2268 e8Ct_2268 e8Kt_2268 e8Q_2268 e8H_2268 := by
  decide +kernel
theorem e8ca_2268 : e8cert.CheckAt ⟨2268, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2268
def e8Ct_2269 : Fin 10 → Mat 10 := ![e8C_3660, e8C_3663, e8C_1306, e8C_3664, e8C_2148, e8C_1553, e8C_2309, e8C_3665, e8C_3656, e8C_1603]
def e8Kt_2269 : Fin 10 → Fin 10 → ℕ := ![e8K_3660, e8K_3663, e8K_1306, e8K_3664, e8K_2148, e8K_1553, e8K_2309, e8K_3665, e8K_3656, e8K_1603]
theorem e8ok_2269 : CheckData e8C_2269 e8K_2269 e8P_2269 e8G_2269 e8Ct_2269 e8Kt_2269 e8Q_2269 e8H_2269 := by
  decide +kernel
theorem e8ca_2269 : e8cert.CheckAt ⟨2269, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2269
def e8Ct_2270 : Fin 10 → Mat 10 := ![e8C_3661, e8C_3666, e8C_3664, e8C_1306, e8C_2151, e8C_1457, e8C_2310, e8C_3667, e8C_3657, e8C_1440]
def e8Kt_2270 : Fin 10 → Fin 10 → ℕ := ![e8K_3661, e8K_3666, e8K_3664, e8K_1306, e8K_2151, e8K_1457, e8K_2310, e8K_3667, e8K_3657, e8K_1440]
theorem e8ok_2270 : CheckData e8C_2270 e8K_2270 e8P_2270 e8G_2270 e8Ct_2270 e8Kt_2270 e8Q_2270 e8H_2270 := by
  decide +kernel
theorem e8ca_2270 : e8cert.CheckAt ⟨2270, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2270
def e8Ct_2271 : Fin 10 → Mat 10 := ![e8C_3662, e8C_2789, e8C_3668, e8C_3669, e8C_2149, e8C_2261, e8C_2311, e8C_1306, e8C_3670, e8C_2254]
def e8Kt_2271 : Fin 10 → Fin 10 → ℕ := ![e8K_3662, e8K_2789, e8K_3668, e8K_3669, e8K_2149, e8K_2261, e8K_2311, e8K_1306, e8K_3670, e8K_2254]
theorem e8ok_2271 : CheckData e8C_2271 e8K_2271 e8P_2271 e8G_2271 e8Ct_2271 e8Kt_2271 e8Q_2271 e8H_2271 := by
  decide +kernel
theorem e8ca_2271 : e8cert.CheckAt ⟨2271, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2271
def e8Ct_2272 : Fin 10 → Mat 10 := ![e8C_3671, e8C_3672, e8C_1610, e8C_1500, e8C_1499, e8C_2277, e8C_2231, e8C_2256, e8C_3673, e8C_1307]
def e8Kt_2272 : Fin 10 → Fin 10 → ℕ := ![e8K_3671, e8K_3672, e8K_1610, e8K_1500, e8K_1499, e8K_2277, e8K_2231, e8K_2256, e8K_3673, e8K_1307]
theorem e8ok_2272 : CheckData e8C_2272 e8K_2272 e8P_2272 e8G_2272 e8Ct_2272 e8Kt_2272 e8Q_2272 e8H_2272 := by
  decide +kernel
theorem e8ca_2272 : e8cert.CheckAt ⟨2272, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2272
def e8Ct_2273 : Fin 10 → Mat 10 := ![e8C_3544, e8C_3159, e8C_1608, e8C_1460, e8C_1659, e8C_1308, e8C_1653, e8C_2257, e8C_1672, e8C_3674]
def e8Kt_2273 : Fin 10 → Fin 10 → ℕ := ![e8K_3544, e8K_3159, e8K_1608, e8K_1460, e8K_1659, e8K_1308, e8K_1653, e8K_2257, e8K_1672, e8K_3674]
theorem e8ok_2273 : CheckData e8C_2273 e8K_2273 e8P_2273 e8G_2273 e8Ct_2273 e8Kt_2273 e8Q_2273 e8H_2273 := by
  decide +kernel
theorem e8ca_2273 : e8cert.CheckAt ⟨2273, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2273
def e8Ct_2274 : Fin 10 → Mat 10 := ![e8C_3675, e8C_3676, e8C_2674, e8C_2545, e8C_2156, e8C_3677, e8C_2278, e8C_2258, e8C_1309, e8C_1308]
def e8Kt_2274 : Fin 10 → Fin 10 → ℕ := ![e8K_3675, e8K_3676, e8K_2674, e8K_2545, e8K_2156, e8K_3677, e8K_2278, e8K_2258, e8K_1309, e8K_1308]
theorem e8ok_2274 : CheckData e8C_2274 e8K_2274 e8P_2274 e8G_2274 e8Ct_2274 e8Kt_2274 e8Q_2274 e8H_2274 := by
  decide +kernel
theorem e8ca_2274 : e8cert.CheckAt ⟨2274, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2274
def e8Ct_2275 : Fin 10 → Mat 10 := ![e8C_1309, e8C_3678, e8C_2391, e8C_2548, e8C_1711, e8C_3679, e8C_1312, e8C_2259, e8C_3675, e8C_2211]
def e8Kt_2275 : Fin 10 → Fin 10 → ℕ := ![e8K_1309, e8K_3678, e8K_2391, e8K_2548, e8K_1711, e8K_3679, e8K_1312, e8K_2259, e8K_3675, e8K_2211]
theorem e8ok_2275 : CheckData e8C_2275 e8K_2275 e8P_2275 e8G_2275 e8Ct_2275 e8Kt_2275 e8Q_2275 e8H_2275 := by
  decide +kernel
theorem e8ca_2275 : e8cert.CheckAt ⟨2275, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2275
def e8Ct_2276 : Fin 10 → Mat 10 := ![e8C_3678, e8C_1309, e8C_2654, e8C_3282, e8C_3021, e8C_3680, e8C_1313, e8C_2260, e8C_3676, e8C_1975]
def e8Kt_2276 : Fin 10 → Fin 10 → ℕ := ![e8K_3678, e8K_1309, e8K_2654, e8K_3282, e8K_3021, e8K_3680, e8K_1313, e8K_2260, e8K_3676, e8K_1975]
theorem e8ok_2276 : CheckData e8C_2276 e8K_2276 e8P_2276 e8G_2276 e8Ct_2276 e8Kt_2276 e8Q_2276 e8H_2276 := by
  decide +kernel
theorem e8ca_2276 : e8cert.CheckAt ⟨2276, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2276
def e8Ct_2277 : Fin 10 → Mat 10 := ![e8C_3679, e8C_3680, e8C_2731, e8C_2608, e8C_2155, e8C_1309, e8C_2287, e8C_2261, e8C_3681, e8C_2272]
def e8Kt_2277 : Fin 10 → Fin 10 → ℕ := ![e8K_3679, e8K_3680, e8K_2731, e8K_2608, e8K_2155, e8K_1309, e8K_2287, e8K_2261, e8K_3681, e8K_2272]
theorem e8ok_2277 : CheckData e8C_2277 e8K_2277 e8P_2277 e8G_2277 e8Ct_2277 e8Kt_2277 e8Q_2277 e8H_2277 := by
  decide +kernel
theorem e8ca_2277 : e8cert.CheckAt ⟨2277, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2277
def e8Ct_2278 : Fin 10 → Mat 10 := ![e8C_3682, e8C_3683, e8C_2675, e8C_2552, e8C_2157, e8C_3684, e8C_1311, e8C_2288, e8C_2274, e8C_1310]
def e8Kt_2278 : Fin 10 → Fin 10 → ℕ := ![e8K_3682, e8K_3683, e8K_2675, e8K_2552, e8K_2157, e8K_3684, e8K_1311, e8K_2288, e8K_2274, e8K_1310]
theorem e8ok_2278 : CheckData e8C_2278 e8K_2278 e8P_2278 e8G_2278 e8Ct_2278 e8Kt_2278 e8Q_2278 e8H_2278 := by
  decide +kernel
theorem e8ca_2278 : e8cert.CheckAt ⟨2278, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2278
def e8Ct_2279 : Fin 10 → Mat 10 := ![e8C_1311, e8C_3685, e8C_2392, e8C_2555, e8C_1713, e8C_3686, e8C_3682, e8C_2289, e8C_1312, e8C_2213]
def e8Kt_2279 : Fin 10 → Fin 10 → ℕ := ![e8K_1311, e8K_3685, e8K_2392, e8K_2555, e8K_1713, e8K_3686, e8K_3682, e8K_2289, e8K_1312, e8K_2213]
theorem e8ok_2279 : CheckData e8C_2279 e8K_2279 e8P_2279 e8G_2279 e8Ct_2279 e8Kt_2279 e8Q_2279 e8H_2279 := by
  decide +kernel
theorem e8ca_2279 : e8cert.CheckAt ⟨2279, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2279
def e8Ct_2280 : Fin 10 → Mat 10 := ![e8C_3685, e8C_1311, e8C_2655, e8C_3284, e8C_3022, e8C_3687, e8C_3683, e8C_2290, e8C_1313, e8C_1977]
def e8Kt_2280 : Fin 10 → Fin 10 → ℕ := ![e8K_3685, e8K_1311, e8K_2655, e8K_3284, e8K_3022, e8K_3687, e8K_3683, e8K_2290, e8K_1313, e8K_1977]
theorem e8ok_2280 : CheckData e8C_2280 e8K_2280 e8P_2280 e8G_2280 e8Ct_2280 e8Kt_2280 e8Q_2280 e8H_2280 := by
  decide +kernel
theorem e8ca_2280 : e8cert.CheckAt ⟨2280, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2280
def e8Ct_2281 : Fin 10 → Mat 10 := ![e8C_3686, e8C_3687, e8C_3688, e8C_3689, e8C_2142, e8C_1311, e8C_3690, e8C_2291, e8C_1314, e8C_2233]
def e8Kt_2281 : Fin 10 → Fin 10 → ℕ := ![e8K_3686, e8K_3687, e8K_3688, e8K_3689, e8K_2142, e8K_1311, e8K_3690, e8K_2291, e8K_1314, e8K_2233]
theorem e8ok_2281 : CheckData e8C_2281 e8K_2281 e8P_2281 e8G_2281 e8Ct_2281 e8Kt_2281 e8Q_2281 e8H_2281 := by
  decide +kernel
theorem e8ca_2281 : e8cert.CheckAt ⟨2281, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2281
def e8Ct_2282 : Fin 10 → Mat 10 := ![e8C_1313, e8C_1312, e8C_2380, e8C_3285, e8C_1978, e8C_3691, e8C_3678, e8C_1320, e8C_3685, e8C_3110]
def e8Kt_2282 : Fin 10 → Fin 10 → ℕ := ![e8K_1313, e8K_1312, e8K_2380, e8K_3285, e8K_1978, e8K_3691, e8K_3678, e8K_1320, e8K_3685, e8K_3110]
theorem e8ok_2282 : CheckData e8C_2282 e8K_2282 e8P_2282 e8G_2282 e8Ct_2282 e8Kt_2282 e8Q_2282 e8H_2282 := by
  decide +kernel
theorem e8ca_2282 : e8cert.CheckAt ⟨2282, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2282
def e8Ct_2283 : Fin 10 → Mat 10 := ![e8C_1314, e8C_3691, e8C_3692, e8C_3693, e8C_1714, e8C_1312, e8C_3694, e8C_1321, e8C_3686, e8C_3552]
def e8Kt_2283 : Fin 10 → Fin 10 → ℕ := ![e8K_1314, e8K_3691, e8K_3692, e8K_3693, e8K_1714, e8K_1312, e8K_3694, e8K_1321, e8K_3686, e8K_3552]
theorem e8ok_2283 : CheckData e8C_2283 e8K_2283 e8P_2283 e8G_2283 e8Ct_2283 e8Kt_2283 e8Q_2283 e8H_2283 := by
  decide +kernel
theorem e8ca_2283 : e8cert.CheckAt ⟨2283, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2283
def e8Ct_2284 : Fin 10 → Mat 10 := ![e8C_3691, e8C_1314, e8C_3695, e8C_3696, e8C_3015, e8C_1313, e8C_3697, e8C_1322, e8C_3687, e8C_3167]
def e8Kt_2284 : Fin 10 → Fin 10 → ℕ := ![e8K_3691, e8K_1314, e8K_3695, e8K_3696, e8K_3015, e8K_1313, e8K_3697, e8K_1322, e8K_3687, e8K_3167]
theorem e8ok_2284 : CheckData e8C_2284 e8K_2284 e8P_2284 e8G_2284 e8Ct_2284 e8Kt_2284 e8Q_2284 e8H_2284 := by
  decide +kernel
theorem e8ca_2284 : e8cert.CheckAt ⟨2284, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2284
def e8Ct_2285 : Fin 10 → Mat 10 := ![e8C_3692, e8C_3695, e8C_1314, e8C_3698, e8C_2134, e8C_1550, e8C_3699, e8C_1323, e8C_3688, e8C_1589]
def e8Kt_2285 : Fin 10 → Fin 10 → ℕ := ![e8K_3692, e8K_3695, e8K_1314, e8K_3698, e8K_2134, e8K_1550, e8K_3699, e8K_1323, e8K_3688, e8K_1589]
theorem e8ok_2285 : CheckData e8C_2285 e8K_2285 e8P_2285 e8G_2285 e8Ct_2285 e8Kt_2285 e8Q_2285 e8H_2285 := by
  decide +kernel
theorem e8ca_2285 : e8cert.CheckAt ⟨2285, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2285
def e8Ct_2286 : Fin 10 → Mat 10 := ![e8C_3693, e8C_3700, e8C_3698, e8C_1314, e8C_2143, e8C_1473, e8C_3701, e8C_1324, e8C_3689, e8C_1422]
def e8Kt_2286 : Fin 10 → Fin 10 → ℕ := ![e8K_3693, e8K_3700, e8K_3698, e8K_1314, e8K_2143, e8K_1473, e8K_3701, e8K_1324, e8K_3689, e8K_1422]
theorem e8ok_2286 : CheckData e8C_2286 e8K_2286 e8P_2286 e8G_2286 e8Ct_2286 e8Kt_2286 e8Q_2286 e8H_2286 := by
  decide +kernel
theorem e8ca_2286 : e8cert.CheckAt ⟨2286, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2286
def e8Ct_2287 : Fin 10 → Mat 10 := ![e8C_3694, e8C_3697, e8C_3702, e8C_3703, e8C_2141, e8C_2277, e8C_1314, e8C_2311, e8C_3704, e8C_2236]
def e8Kt_2287 : Fin 10 → Fin 10 → ℕ := ![e8K_3694, e8K_3697, e8K_3702, e8K_3703, e8K_2141, e8K_2277, e8K_1314, e8K_2311, e8K_3704, e8K_2236]
theorem e8ok_2287 : CheckData e8C_2287 e8K_2287 e8P_2287 e8G_2287 e8Ct_2287 e8Kt_2287 e8Q_2287 e8H_2287 := by
  decide +kernel
theorem e8ca_2287 : e8cert.CheckAt ⟨2287, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2287
def e8Ct_2288 : Fin 10 → Mat 10 := ![e8C_3705, e8C_3706, e8C_2676, e8C_2457, e8C_2158, e8C_2386, e8C_1316, e8C_2262, e8C_2278, e8C_1315]
def e8Kt_2288 : Fin 10 → Fin 10 → ℕ := ![e8K_3705, e8K_3706, e8K_2676, e8K_2457, e8K_2158, e8K_2386, e8K_1316, e8K_2262, e8K_2278, e8K_1315]
theorem e8ok_2288 : CheckData e8C_2288 e8K_2288 e8P_2288 e8G_2288 e8Ct_2288 e8Kt_2288 e8Q_2288 e8H_2288 := by
  decide +kernel
theorem e8ca_2288 : e8cert.CheckAt ⟨2288, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2288
def e8Ct_2289 : Fin 10 → Mat 10 := ![e8C_1316, e8C_3707, e8C_2394, e8C_2571, e8C_1716, e8C_3708, e8C_3705, e8C_1317, e8C_2279, e8C_2217]
def e8Kt_2289 : Fin 10 → Fin 10 → ℕ := ![e8K_1316, e8K_3707, e8K_2394, e8K_2571, e8K_1716, e8K_3708, e8K_3705, e8K_1317, e8K_2279, e8K_2217]
theorem e8ok_2289 : CheckData e8C_2289 e8K_2289 e8P_2289 e8G_2289 e8Ct_2289 e8Kt_2289 e8Q_2289 e8H_2289 := by
  decide +kernel
theorem e8ca_2289 : e8cert.CheckAt ⟨2289, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2289
def e8Ct_2290 : Fin 10 → Mat 10 := ![e8C_3707, e8C_1316, e8C_2656, e8C_3288, e8C_3023, e8C_3709, e8C_3706, e8C_1318, e8C_2280, e8C_1981]
def e8Kt_2290 : Fin 10 → Fin 10 → ℕ := ![e8K_3707, e8K_1316, e8K_2656, e8K_3288, e8K_3023, e8K_3709, e8K_3706, e8K_1318, e8K_2280, e8K_1981]
theorem e8ok_2290 : CheckData e8C_2290 e8K_2290 e8P_2290 e8G_2290 e8Ct_2290 e8Kt_2290 e8Q_2290 e8H_2290 := by
  decide +kernel
theorem e8ca_2290 : e8cert.CheckAt ⟨2290, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2290
def e8Ct_2291 : Fin 10 → Mat 10 := ![e8C_3708, e8C_3709, e8C_3710, e8C_3711, e8C_2144, e8C_1316, e8C_3712, e8C_1319, e8C_2281, e8C_2237]
def e8Kt_2291 : Fin 10 → Fin 10 → ℕ := ![e8K_3708, e8K_3709, e8K_3710, e8K_3711, e8K_2144, e8K_1316, e8K_3712, e8K_1319, e8K_2281, e8K_2237]
theorem e8ok_2291 : CheckData e8C_2291 e8K_2291 e8P_2291 e8G_2291 e8Ct_2291 e8Kt_2291 e8Q_2291 e8H_2291 := by
  decide +kernel
theorem e8ca_2291 : e8cert.CheckAt ⟨2291, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2291
def e8Ct_2292 : Fin 10 → Mat 10 := ![e8C_1318, e8C_1317, e8C_2381, e8C_3289, e8C_1982, e8C_3713, e8C_3653, e8C_3707, e8C_1320, e8C_3114]
def e8Kt_2292 : Fin 10 → Fin 10 → ℕ := ![e8K_1318, e8K_1317, e8K_2381, e8K_3289, e8K_1982, e8K_3713, e8K_3653, e8K_3707, e8K_1320, e8K_3114]
theorem e8ok_2292 : CheckData e8C_2292 e8K_2292 e8P_2292 e8G_2292 e8Ct_2292 e8Kt_2292 e8Q_2292 e8H_2292 := by
  decide +kernel
theorem e8ca_2292 : e8cert.CheckAt ⟨2292, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2292
def e8Ct_2293 : Fin 10 → Mat 10 := ![e8C_1319, e8C_3713, e8C_3714, e8C_3715, e8C_1717, e8C_1317, e8C_3716, e8C_3708, e8C_1321, e8C_3558]
def e8Kt_2293 : Fin 10 → Fin 10 → ℕ := ![e8K_1319, e8K_3713, e8K_3714, e8K_3715, e8K_1717, e8K_1317, e8K_3716, e8K_3708, e8K_1321, e8K_3558]
theorem e8ok_2293 : CheckData e8C_2293 e8K_2293 e8P_2293 e8G_2293 e8Ct_2293 e8Kt_2293 e8Q_2293 e8H_2293 := by
  decide +kernel
theorem e8ca_2293 : e8cert.CheckAt ⟨2293, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2293
def e8Ct_2294 : Fin 10 → Mat 10 := ![e8C_3713, e8C_1319, e8C_3717, e8C_3718, e8C_3016, e8C_1318, e8C_3719, e8C_3709, e8C_1322, e8C_3174]
def e8Kt_2294 : Fin 10 → Fin 10 → ℕ := ![e8K_3713, e8K_1319, e8K_3717, e8K_3718, e8K_3016, e8K_1318, e8K_3719, e8K_3709, e8K_1322, e8K_3174]
theorem e8ok_2294 : CheckData e8C_2294 e8K_2294 e8P_2294 e8G_2294 e8Ct_2294 e8Kt_2294 e8Q_2294 e8H_2294 := by
  decide +kernel
theorem e8ca_2294 : e8cert.CheckAt ⟨2294, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2294
def e8Ct_2295 : Fin 10 → Mat 10 := ![e8C_3714, e8C_3717, e8C_1319, e8C_3720, e8C_2135, e8C_1551, e8C_3721, e8C_3710, e8C_1323, e8C_1592]
def e8Kt_2295 : Fin 10 → Fin 10 → ℕ := ![e8K_3714, e8K_3717, e8K_1319, e8K_3720, e8K_2135, e8K_1551, e8K_3721, e8K_3710, e8K_1323, e8K_1592]
theorem e8ok_2295 : CheckData e8C_2295 e8K_2295 e8P_2295 e8G_2295 e8Ct_2295 e8Kt_2295 e8Q_2295 e8H_2295 := by
  decide +kernel
theorem e8ca_2295 : e8cert.CheckAt ⟨2295, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2295
def e8Ct_2296 : Fin 10 → Mat 10 := ![e8C_3715, e8C_3722, e8C_3720, e8C_1319, e8C_2145, e8C_1483, e8C_3723, e8C_3711, e8C_1324, e8C_1426]
def e8Kt_2296 : Fin 10 → Fin 10 → ℕ := ![e8K_3715, e8K_3722, e8K_3720, e8K_1319, e8K_2145, e8K_1483, e8K_3723, e8K_3711, e8K_1324, e8K_1426]
theorem e8ok_2296 : CheckData e8C_2296 e8K_2296 e8P_2296 e8G_2296 e8Ct_2296 e8Kt_2296 e8Q_2296 e8H_2296 := by
  decide +kernel
theorem e8ca_2296 : e8cert.CheckAt ⟨2296, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2296
def e8Ct_2297 : Fin 10 → Mat 10 := ![e8C_3716, e8C_3719, e8C_3724, e8C_3725, e8C_2139, e8C_2265, e8C_1319, e8C_3726, e8C_1325, e8C_2240]
def e8Kt_2297 : Fin 10 → Fin 10 → ℕ := ![e8K_3716, e8K_3719, e8K_3724, e8K_3725, e8K_2139, e8K_2265, e8K_1319, e8K_3726, e8K_1325, e8K_2240]
theorem e8ok_2297 : CheckData e8C_2297 e8K_2297 e8P_2297 e8G_2297 e8Ct_2297 e8Kt_2297 e8Q_2297 e8H_2297 := by
  decide +kernel
theorem e8ca_2297 : e8cert.CheckAt ⟨2297, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2297
def e8Ct_2298 : Fin 10 → Mat 10 := ![e8C_1322, e8C_1321, e8C_3727, e8C_3728, e8C_1984, e8C_1320, e8C_3729, e8C_3691, e8C_3713, e8C_3730]
def e8Kt_2298 : Fin 10 → Fin 10 → ℕ := ![e8K_1322, e8K_1321, e8K_3727, e8K_3728, e8K_1984, e8K_1320, e8K_3729, e8K_3691, e8K_3713, e8K_3730]
theorem e8ok_2298 : CheckData e8C_2298 e8K_2298 e8P_2298 e8G_2298 e8Ct_2298 e8Kt_2298 e8Q_2298 e8H_2298 := by
  decide +kernel
theorem e8ca_2298 : e8cert.CheckAt ⟨2298, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2298
def e8Ct_2299 : Fin 10 → Mat 10 := ![e8C_1323, e8C_3727, e8C_1321, e8C_3731, e8C_1372, e8C_1367, e8C_3732, e8C_3692, e8C_3714, e8C_2714]
def e8Kt_2299 : Fin 10 → Fin 10 → ℕ := ![e8K_1323, e8K_3727, e8K_1321, e8K_3731, e8K_1372, e8K_1367, e8K_3732, e8K_3692, e8K_3714, e8K_2714]
theorem e8ok_2299 : CheckData e8C_2299 e8K_2299 e8P_2299 e8G_2299 e8Ct_2299 e8Kt_2299 e8Q_2299 e8H_2299 := by
  decide +kernel
theorem e8ca_2299 : e8cert.CheckAt ⟨2299, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2299

theorem e8chunk45 : ∀ (i : ℕ) (h : i < 5739), 2250 ≤ i → i < 2300 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2250, e8ca_2251, e8ca_2252, e8ca_2253, e8ca_2254, e8ca_2255, e8ca_2256, e8ca_2257, e8ca_2258, e8ca_2259, e8ca_2260, e8ca_2261, e8ca_2262, e8ca_2263, e8ca_2264, e8ca_2265, e8ca_2266, e8ca_2267, e8ca_2268, e8ca_2269, e8ca_2270, e8ca_2271, e8ca_2272, e8ca_2273, e8ca_2274, e8ca_2275, e8ca_2276, e8ca_2277, e8ca_2278, e8ca_2279, e8ca_2280, e8ca_2281, e8ca_2282, e8ca_2283, e8ca_2284, e8ca_2285, e8ca_2286, e8ca_2287, e8ca_2288, e8ca_2289, e8ca_2290, e8ca_2291, e8ca_2292, e8ca_2293, e8ca_2294, e8ca_2295, e8ca_2296, e8ca_2297, e8ca_2298, e8ca_2299]

end QuiverMutation.COQ3
