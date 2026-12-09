import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2150–2199 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2150 : Fin 10 → Mat 10 := ![e8C_3445, e8C_3041, e8C_2265, e8C_2838, e8C_2176, e8C_1247, e8C_2139, e8C_3450, e8C_1245, e8C_3451]
def e8Kt_2150 : Fin 10 → Fin 10 → ℕ := ![e8K_3445, e8K_3041, e8K_2265, e8K_2838, e8K_2176, e8K_1247, e8K_2139, e8K_3450, e8K_1245, e8K_3451]
theorem e8ok_2150 : CheckData e8C_2150 e8K_2150 e8P_2150 e8G_2150 e8Ct_2150 e8Kt_2150 e8Q_2150 e8H_2150 := by
  decide +kernel
theorem e8ca_2150 : e8cert.CheckAt ⟨2150, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2150
def e8Ct_2151 : Fin 10 → Mat 10 := ![e8C_3446, e8C_3452, e8C_2270, e8C_2839, e8C_1744, e8C_1684, e8C_2140, e8C_3453, e8C_3451, e8C_1245]
def e8Kt_2151 : Fin 10 → Fin 10 → ℕ := ![e8K_3446, e8K_3452, e8K_2270, e8K_2839, e8K_1744, e8K_1684, e8K_2140, e8K_3453, e8K_3451, e8K_1245]
theorem e8ok_2151 : CheckData e8C_2151 e8K_2151 e8P_2151 e8G_2151 e8Ct_2151 e8Kt_2151 e8Q_2151 e8H_2151 := by
  decide +kernel
theorem e8ca_2151 : e8cert.CheckAt ⟨2151, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2151
def e8Ct_2152 : Fin 10 → Mat 10 := ![e8C_3454, e8C_3043, e8C_2261, e8C_2836, e8C_2180, e8C_1246, e8C_2155, e8C_2149, e8C_3455, e8C_3456]
def e8Kt_2152 : Fin 10 → Fin 10 → ℕ := ![e8K_3454, e8K_3043, e8K_2261, e8K_2836, e8K_2180, e8K_1246, e8K_2155, e8K_2149, e8K_3455, e8K_3456]
theorem e8ok_2152 : CheckData e8C_2152 e8K_2152 e8P_2152 e8G_2152 e8Ct_2152 e8Kt_2152 e8Q_2152 e8H_2152 := by
  decide +kernel
theorem e8ca_2152 : e8cert.CheckAt ⟨2152, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2152
def e8Ct_2153 : Fin 10 → Mat 10 := ![e8C_2203, e8C_3044, e8C_2258, e8C_2835, e8C_1264, e8C_3457, e8C_2156, e8C_2154, e8C_1246, e8C_2800]
def e8Kt_2153 : Fin 10 → Fin 10 → ℕ := ![e8K_2203, e8K_3044, e8K_2258, e8K_2835, e8K_1264, e8K_3457, e8K_2156, e8K_2154, e8K_1246, e8K_2800]
theorem e8ok_2153 : CheckData e8C_2153 e8K_2153 e8P_2153 e8G_2153 e8Ct_2153 e8Kt_2153 e8Q_2153 e8H_2153 := by
  decide +kernel
theorem e8ca_2153 : e8cert.CheckAt ⟨2153, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2153
def e8Ct_2154 : Fin 10 → Mat 10 := ![e8C_2205, e8C_3045, e8C_2262, e8C_2837, e8C_1265, e8C_3458, e8C_2158, e8C_1247, e8C_2153, e8C_2801]
def e8Kt_2154 : Fin 10 → Fin 10 → ℕ := ![e8K_2205, e8K_3045, e8K_2262, e8K_2837, e8K_1265, e8K_3458, e8K_2158, e8K_1247, e8K_2153, e8K_2801]
theorem e8ok_2154 : CheckData e8C_2154 e8K_2154 e8P_2154 e8G_2154 e8Ct_2154 e8Kt_2154 e8Q_2154 e8H_2154 := by
  decide +kernel
theorem e8ca_2154 : e8cert.CheckAt ⟨2154, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2154
def e8Ct_2155 : Fin 10 → Mat 10 := ![e8C_2637, e8C_3046, e8C_2277, e8C_2843, e8C_2184, e8C_1248, e8C_2141, e8C_2152, e8C_3459, e8C_2615]
def e8Kt_2155 : Fin 10 → Fin 10 → ℕ := ![e8K_2637, e8K_3046, e8K_2277, e8K_2843, e8K_2184, e8K_1248, e8K_2141, e8K_2152, e8K_3459, e8K_2615]
theorem e8ok_2155 : CheckData e8C_2155 e8K_2155 e8P_2155 e8G_2155 e8Ct_2155 e8Kt_2155 e8Q_2155 e8H_2155 := by
  decide +kernel
theorem e8ca_2155 : e8cert.CheckAt ⟨2155, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2155
def e8Ct_2156 : Fin 10 → Mat 10 := ![e8C_2210, e8C_3047, e8C_2274, e8C_2842, e8C_1267, e8C_3460, e8C_2157, e8C_2153, e8C_1248, e8C_2803]
def e8Kt_2156 : Fin 10 → Fin 10 → ℕ := ![e8K_2210, e8K_3047, e8K_2274, e8K_2842, e8K_1267, e8K_3460, e8K_2157, e8K_2153, e8K_1248, e8K_2803]
theorem e8ok_2156 : CheckData e8C_2156 e8K_2156 e8P_2156 e8G_2156 e8Ct_2156 e8Kt_2156 e8Q_2156 e8H_2156 := by
  decide +kernel
theorem e8ca_2156 : e8cert.CheckAt ⟨2156, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2156
def e8Ct_2157 : Fin 10 → Mat 10 := ![e8C_2212, e8C_3048, e8C_2278, e8C_2844, e8C_1268, e8C_3461, e8C_1249, e8C_2158, e8C_2156, e8C_2804]
def e8Kt_2157 : Fin 10 → Fin 10 → ℕ := ![e8K_2212, e8K_3048, e8K_2278, e8K_2844, e8K_1268, e8K_3461, e8K_1249, e8K_2158, e8K_2156, e8K_2804]
theorem e8ok_2157 : CheckData e8C_2157 e8K_2157 e8P_2157 e8G_2157 e8Ct_2157 e8Kt_2157 e8Q_2157 e8H_2157 := by
  decide +kernel
theorem e8ca_2157 : e8cert.CheckAt ⟨2157, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2157
def e8Ct_2158 : Fin 10 → Mat 10 := ![e8C_2216, e8C_3049, e8C_2288, e8C_2848, e8C_1269, e8C_2397, e8C_1250, e8C_2154, e8C_2157, e8C_2805]
def e8Kt_2158 : Fin 10 → Fin 10 → ℕ := ![e8K_2216, e8K_3049, e8K_2288, e8K_2848, e8K_1269, e8K_2397, e8K_1250, e8K_2154, e8K_2157, e8K_2805]
theorem e8ok_2158 : CheckData e8C_2158 e8K_2158 e8P_2158 e8G_2158 e8Ct_2158 e8Kt_2158 e8Q_2158 e8H_2158 := by
  decide +kernel
theorem e8ca_2158 : e8cert.CheckAt ⟨2158, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2158
def e8Ct_2159 : Fin 10 → Mat 10 := ![e8C_1251, e8C_3053, e8C_2343, e8C_2607, e8C_1341, e8C_2137, e8C_1326, e8C_3462, e8C_3463, e8C_3464]
def e8Kt_2159 : Fin 10 → Fin 10 → ℕ := ![e8K_1251, e8K_3053, e8K_2343, e8K_2607, e8K_1341, e8K_2137, e8K_1326, e8K_3462, e8K_3463, e8K_3464]
theorem e8ok_2159 : CheckData e8C_2159 e8K_2159 e8P_2159 e8G_2159 e8Ct_2159 e8Kt_2159 e8Q_2159 e8H_2159 := by
  decide +kernel
theorem e8ca_2159 : e8cert.CheckAt ⟨2159, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2159
def e8Ct_2160 : Fin 10 → Mat 10 := ![e8C_3465, e8C_3054, e8C_2345, e8C_2879, e8C_2166, e8C_2138, e8C_2163, e8C_1251, e8C_3466, e8C_3467]
def e8Kt_2160 : Fin 10 → Fin 10 → ℕ := ![e8K_3465, e8K_3054, e8K_2345, e8K_2879, e8K_2166, e8K_2138, e8K_2163, e8K_1251, e8K_3466, e8K_3467]
theorem e8ok_2160 : CheckData e8C_2160 e8K_2160 e8P_2160 e8G_2160 e8Ct_2160 e8Kt_2160 e8Q_2160 e8H_2160 := by
  decide +kernel
theorem e8ca_2160 : e8cert.CheckAt ⟨2160, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2160
def e8Ct_2161 : Fin 10 → Mat 10 := ![e8C_3463, e8C_3055, e8C_2339, e8C_2877, e8C_2167, e8C_2139, e8C_1253, e8C_3468, e8C_1251, e8C_3469]
def e8Kt_2161 : Fin 10 → Fin 10 → ℕ := ![e8K_3463, e8K_3055, e8K_2339, e8K_2877, e8K_2167, e8K_2139, e8K_1253, e8K_3468, e8K_1251, e8K_3469]
theorem e8ok_2161 : CheckData e8C_2161 e8K_2161 e8P_2161 e8G_2161 e8Ct_2161 e8Kt_2161 e8Q_2161 e8H_2161 := by
  decide +kernel
theorem e8ca_2161 : e8cert.CheckAt ⟨2161, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2161
def e8Ct_2162 : Fin 10 → Mat 10 := ![e8C_3464, e8C_3470, e8C_2344, e8C_2878, e8C_1733, e8C_2140, e8C_1721, e8C_3471, e8C_3469, e8C_1251]
def e8Kt_2162 : Fin 10 → Fin 10 → ℕ := ![e8K_3464, e8K_3470, e8K_2344, e8K_2878, e8K_1733, e8K_2140, e8K_1721, e8K_3471, e8K_3469, e8K_1251]
theorem e8ok_2162 : CheckData e8C_2162 e8K_2162 e8P_2162 e8G_2162 e8Ct_2162 e8Kt_2162 e8Q_2162 e8H_2162 := by
  decide +kernel
theorem e8ca_2162 : e8cert.CheckAt ⟨2162, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2162
def e8Ct_2163 : Fin 10 → Mat 10 := ![e8C_3472, e8C_3057, e8C_2335, e8C_2875, e8C_2171, e8C_2141, e8C_1252, e8C_2160, e8C_3473, e8C_3474]
def e8Kt_2163 : Fin 10 → Fin 10 → ℕ := ![e8K_3472, e8K_3057, e8K_2335, e8K_2875, e8K_2171, e8K_2141, e8K_1252, e8K_2160, e8K_3473, e8K_3474]
theorem e8ok_2163 : CheckData e8C_2163 e8K_2163 e8P_2163 e8G_2163 e8Ct_2163 e8Kt_2163 e8Q_2163 e8H_2163 := by
  decide +kernel
theorem e8ca_2163 : e8cert.CheckAt ⟨2163, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2163
def e8Ct_2164 : Fin 10 → Mat 10 := ![e8C_2316, e8C_3058, e8C_2332, e8C_2874, e8C_1258, e8C_2142, e8C_3475, e8C_2165, e8C_1252, e8C_2863]
def e8Kt_2164 : Fin 10 → Fin 10 → ℕ := ![e8K_2316, e8K_3058, e8K_2332, e8K_2874, e8K_1258, e8K_2142, e8K_3475, e8K_2165, e8K_1252, e8K_2863]
theorem e8ok_2164 : CheckData e8C_2164 e8K_2164 e8P_2164 e8G_2164 e8Ct_2164 e8Kt_2164 e8Q_2164 e8H_2164 := by
  decide +kernel
theorem e8ca_2164 : e8cert.CheckAt ⟨2164, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2164
def e8Ct_2165 : Fin 10 → Mat 10 := ![e8C_2318, e8C_3059, e8C_2336, e8C_2876, e8C_1259, e8C_2144, e8C_3476, e8C_1253, e8C_2164, e8C_2864]
def e8Kt_2165 : Fin 10 → Fin 10 → ℕ := ![e8K_2318, e8K_3059, e8K_2336, e8K_2876, e8K_1259, e8K_2144, e8K_3476, e8K_1253, e8K_2164, e8K_2864]
theorem e8ok_2165 : CheckData e8C_2165 e8K_2165 e8P_2165 e8G_2165 e8Ct_2165 e8Kt_2165 e8Q_2165 e8H_2165 := by
  decide +kernel
theorem e8ca_2165 : e8cert.CheckAt ⟨2165, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2165
def e8Ct_2166 : Fin 10 → Mat 10 := ![e8C_3477, e8C_3061, e8C_2355, e8C_2887, e8C_2168, e8C_2175, e8C_2160, e8C_1254, e8C_3478, e8C_3479]
def e8Kt_2166 : Fin 10 → Fin 10 → ℕ := ![e8K_3477, e8K_3061, e8K_2355, e8K_2887, e8K_2168, e8K_2175, e8K_2160, e8K_1254, e8K_3478, e8K_3479]
theorem e8ok_2166 : CheckData e8C_2166 e8K_2166 e8P_2166 e8G_2166 e8Ct_2166 e8Kt_2166 e8Q_2166 e8H_2166 := by
  decide +kernel
theorem e8ca_2166 : e8cert.CheckAt ⟨2166, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2166
def e8Ct_2167 : Fin 10 → Mat 10 := ![e8C_2347, e8C_3062, e8C_2352, e8C_2886, e8C_1256, e8C_2176, e8C_2161, e8C_3480, e8C_1254, e8C_2882]
def e8Kt_2167 : Fin 10 → Fin 10 → ℕ := ![e8K_2347, e8K_3062, e8K_2352, e8K_2886, e8K_1256, e8K_2176, e8K_2161, e8K_3480, e8K_1254, e8K_2882]
theorem e8ok_2167 : CheckData e8C_2167 e8K_2167 e8P_2167 e8G_2167 e8Ct_2167 e8Kt_2167 e8Q_2167 e8H_2167 := by
  decide +kernel
theorem e8ca_2167 : e8cert.CheckAt ⟨2167, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2167
def e8Ct_2168 : Fin 10 → Mat 10 := ![e8C_2356, e8C_3063, e8C_2358, e8C_2890, e8C_1255, e8C_2177, e8C_2171, e8C_2166, e8C_3481, e8C_2888]
def e8Kt_2168 : Fin 10 → Fin 10 → ℕ := ![e8K_2356, e8K_3063, e8K_2358, e8K_2890, e8K_1255, e8K_2177, e8K_2171, e8K_2166, e8K_3481, e8K_2888]
theorem e8ok_2168 : CheckData e8C_2168 e8K_2168 e8P_2168 e8G_2168 e8Ct_2168 e8Kt_2168 e8Q_2168 e8H_2168 := by
  decide +kernel
theorem e8ca_2168 : e8cert.CheckAt ⟨2168, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2168
def e8Ct_2169 : Fin 10 → Mat 10 := ![e8C_1346, e8C_3064, e8C_1346, e8C_1738, e8C_3482, e8C_2178, e8C_2172, e8C_2170, e8C_1255, e8C_1738]
def e8Kt_2169 : Fin 10 → Fin 10 → ℕ := ![e8K_1346, e8K_3064, e8K_1346, e8K_1738, e8K_3482, e8K_2178, e8K_2172, e8K_2170, e8K_1255, e8K_1738]
theorem e8ok_2169 : CheckData e8C_2169 e8K_2169 e8P_2169 e8G_2169 e8Ct_2169 e8Kt_2169 e8Q_2169 e8H_2169 := by
  decide +kernel
theorem e8ca_2169 : e8cert.CheckAt ⟨2169, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2169
def e8Ct_2170 : Fin 10 → Mat 10 := ![e8C_1347, e8C_3065, e8C_1347, e8C_1739, e8C_3483, e8C_2179, e8C_2174, e8C_1256, e8C_2169, e8C_1739]
def e8Kt_2170 : Fin 10 → Fin 10 → ℕ := ![e8K_1347, e8K_3065, e8K_1347, e8K_1739, e8K_3483, e8K_2179, e8K_2174, e8K_1256, e8K_2169, e8K_1739]
theorem e8ok_2170 : CheckData e8C_2170 e8K_2170 e8P_2170 e8G_2170 e8Ct_2170 e8Kt_2170 e8Q_2170 e8H_2170 := by
  decide +kernel
theorem e8ca_2170 : e8cert.CheckAt ⟨2170, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2170
def e8Ct_2171 : Fin 10 → Mat 10 := ![e8C_2360, e8C_3066, e8C_2361, e8C_2627, e8C_1257, e8C_2184, e8C_2163, e8C_2168, e8C_3484, e8C_2611]
def e8Kt_2171 : Fin 10 → Fin 10 → ℕ := ![e8K_2360, e8K_3066, e8K_2361, e8K_2627, e8K_1257, e8K_2184, e8K_2163, e8K_2168, e8K_3484, e8K_2611]
theorem e8ok_2171 : CheckData e8C_2171 e8K_2171 e8P_2171 e8G_2171 e8Ct_2171 e8Kt_2171 e8Q_2171 e8H_2171 := by
  decide +kernel
theorem e8ca_2171 : e8cert.CheckAt ⟨2171, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2171
def e8Ct_2172 : Fin 10 → Mat 10 := ![e8C_1349, e8C_3067, e8C_1349, e8C_1741, e8C_3485, e8C_2185, e8C_2173, e8C_2169, e8C_1257, e8C_1741]
def e8Kt_2172 : Fin 10 → Fin 10 → ℕ := ![e8K_1349, e8K_3067, e8K_1349, e8K_1741, e8K_3485, e8K_2185, e8K_2173, e8K_2169, e8K_1257, e8K_1741]
theorem e8ok_2172 : CheckData e8C_2172 e8K_2172 e8P_2172 e8G_2172 e8Ct_2172 e8Kt_2172 e8Q_2172 e8H_2172 := by
  decide +kernel
theorem e8ca_2172 : e8cert.CheckAt ⟨2172, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2172
def e8Ct_2173 : Fin 10 → Mat 10 := ![e8C_1350, e8C_3068, e8C_1350, e8C_1742, e8C_3486, e8C_2187, e8C_1258, e8C_2174, e8C_2172, e8C_1742]
def e8Kt_2173 : Fin 10 → Fin 10 → ℕ := ![e8K_1350, e8K_3068, e8K_1350, e8K_1742, e8K_3486, e8K_2187, e8K_1258, e8K_2174, e8K_2172, e8K_1742]
theorem e8ok_2173 : CheckData e8C_2173 e8K_2173 e8P_2173 e8G_2173 e8Ct_2173 e8Kt_2173 e8Q_2173 e8H_2173 := by
  decide +kernel
theorem e8ca_2173 : e8cert.CheckAt ⟨2173, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2173
def e8Ct_2174 : Fin 10 → Mat 10 := ![e8C_1351, e8C_3069, e8C_1351, e8C_1743, e8C_2390, e8C_1660, e8C_1259, e8C_2170, e8C_2173, e8C_1743]
def e8Kt_2174 : Fin 10 → Fin 10 → ℕ := ![e8K_1351, e8K_3069, e8K_1351, e8K_1743, e8K_2390, e8K_1660, e8K_1259, e8K_2170, e8K_2173, e8K_1743]
theorem e8ok_2174 : CheckData e8C_2174 e8K_2174 e8P_2174 e8G_2174 e8Ct_2174 e8Kt_2174 e8Q_2174 e8H_2174 := by
  decide +kernel
theorem e8ca_2174 : e8cert.CheckAt ⟨2174, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2174
def e8Ct_2175 : Fin 10 → Mat 10 := ![e8C_3487, e8C_3071, e8C_2370, e8C_2896, e8C_2177, e8C_2149, e8C_2166, e8C_1260, e8C_3488, e8C_3489]
def e8Kt_2175 : Fin 10 → Fin 10 → ℕ := ![e8K_3487, e8K_3071, e8K_2370, e8K_2896, e8K_2177, e8K_2149, e8K_2166, e8K_1260, e8K_3488, e8K_3489]
theorem e8ok_2175 : CheckData e8C_2175 e8K_2175 e8P_2175 e8G_2175 e8Ct_2175 e8Kt_2175 e8Q_2175 e8H_2175 := by
  decide +kernel
theorem e8ca_2175 : e8cert.CheckAt ⟨2175, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2175
def e8Ct_2176 : Fin 10 → Mat 10 := ![e8C_2364, e8C_3072, e8C_2367, e8C_2645, e8C_1262, e8C_2150, e8C_2167, e8C_3490, e8C_1260, e8C_2641]
def e8Kt_2176 : Fin 10 → Fin 10 → ℕ := ![e8K_2364, e8K_3072, e8K_2367, e8K_2645, e8K_1262, e8K_2150, e8K_2167, e8K_3490, e8K_1260, e8K_2641]
theorem e8ok_2176 : CheckData e8C_2176 e8K_2176 e8P_2176 e8G_2176 e8Ct_2176 e8Kt_2176 e8Q_2176 e8H_2176 := by
  decide +kernel
theorem e8ca_2176 : e8cert.CheckAt ⟨2176, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2176
def e8Ct_2177 : Fin 10 → Mat 10 := ![e8C_2371, e8C_3073, e8C_2373, e8C_2899, e8C_1261, e8C_2180, e8C_2168, e8C_2175, e8C_3491, e8C_2897]
def e8Kt_2177 : Fin 10 → Fin 10 → ℕ := ![e8K_2371, e8K_3073, e8K_2373, e8K_2899, e8K_1261, e8K_2180, e8K_2168, e8K_2175, e8K_3491, e8K_2897]
theorem e8ok_2177 : CheckData e8C_2177 e8K_2177 e8P_2177 e8G_2177 e8Ct_2177 e8Kt_2177 e8Q_2177 e8H_2177 := by
  decide +kernel
theorem e8ca_2177 : e8cert.CheckAt ⟨2177, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2177
def e8Ct_2178 : Fin 10 → Mat 10 := ![e8C_1357, e8C_3074, e8C_1357, e8C_1749, e8C_3492, e8C_2181, e8C_2169, e8C_2179, e8C_1261, e8C_1749]
def e8Kt_2178 : Fin 10 → Fin 10 → ℕ := ![e8K_1357, e8K_3074, e8K_1357, e8K_1749, e8K_3492, e8K_2181, e8K_2169, e8K_2179, e8K_1261, e8K_1749]
theorem e8ok_2178 : CheckData e8C_2178 e8K_2178 e8P_2178 e8G_2178 e8Ct_2178 e8Kt_2178 e8Q_2178 e8H_2178 := by
  decide +kernel
theorem e8ca_2178 : e8cert.CheckAt ⟨2178, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2178
def e8Ct_2179 : Fin 10 → Mat 10 := ![e8C_1358, e8C_3075, e8C_1358, e8C_1750, e8C_3493, e8C_2183, e8C_2170, e8C_1262, e8C_2178, e8C_1750]
def e8Kt_2179 : Fin 10 → Fin 10 → ℕ := ![e8K_1358, e8K_3075, e8K_1358, e8K_1750, e8K_3493, e8K_2183, e8K_2170, e8K_1262, e8K_2178, e8K_1750]
theorem e8ok_2179 : CheckData e8C_2179 e8K_2179 e8P_2179 e8G_2179 e8Ct_2179 e8Kt_2179 e8Q_2179 e8H_2179 := by
  decide +kernel
theorem e8ca_2179 : e8cert.CheckAt ⟨2179, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2179
def e8Ct_2180 : Fin 10 → Mat 10 := ![e8C_2375, e8C_3076, e8C_2376, e8C_2631, e8C_1263, e8C_2152, e8C_2184, e8C_2177, e8C_3494, e8C_2613]
def e8Kt_2180 : Fin 10 → Fin 10 → ℕ := ![e8K_2375, e8K_3076, e8K_2376, e8K_2631, e8K_1263, e8K_2152, e8K_2184, e8K_2177, e8K_3494, e8K_2613]
theorem e8ok_2180 : CheckData e8C_2180 e8K_2180 e8P_2180 e8G_2180 e8Ct_2180 e8Kt_2180 e8Q_2180 e8H_2180 := by
  decide +kernel
theorem e8ca_2180 : e8cert.CheckAt ⟨2180, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2180
def e8Ct_2181 : Fin 10 → Mat 10 := ![e8C_1360, e8C_3077, e8C_1360, e8C_1752, e8C_3495, e8C_2182, e8C_2185, e8C_2178, e8C_1263, e8C_1752]
def e8Kt_2181 : Fin 10 → Fin 10 → ℕ := ![e8K_1360, e8K_3077, e8K_1360, e8K_1752, e8K_3495, e8K_2182, e8K_2185, e8K_2178, e8K_1263, e8K_1752]
theorem e8ok_2181 : CheckData e8C_2181 e8K_2181 e8P_2181 e8G_2181 e8Ct_2181 e8Kt_2181 e8Q_2181 e8H_2181 := by
  decide +kernel
theorem e8ca_2181 : e8cert.CheckAt ⟨2181, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2181
def e8Ct_2182 : Fin 10 → Mat 10 := ![e8C_1361, e8C_3078, e8C_1361, e8C_1753, e8C_3496, e8C_1264, e8C_2186, e8C_2183, e8C_2181, e8C_1753]
def e8Kt_2182 : Fin 10 → Fin 10 → ℕ := ![e8K_1361, e8K_3078, e8K_1361, e8K_1753, e8K_3496, e8K_1264, e8K_2186, e8K_2183, e8K_2181, e8K_1753]
theorem e8ok_2182 : CheckData e8C_2182 e8K_2182 e8P_2182 e8G_2182 e8Ct_2182 e8Kt_2182 e8Q_2182 e8H_2182 := by
  decide +kernel
theorem e8ca_2182 : e8cert.CheckAt ⟨2182, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2182
def e8Ct_2183 : Fin 10 → Mat 10 := ![e8C_1362, e8C_3079, e8C_1362, e8C_1754, e8C_2393, e8C_1265, e8C_1660, e8C_2179, e8C_2182, e8C_1754]
def e8Kt_2183 : Fin 10 → Fin 10 → ℕ := ![e8K_1362, e8K_3079, e8K_1362, e8K_1754, e8K_2393, e8K_1265, e8K_1660, e8K_2179, e8K_2182, e8K_1754]
theorem e8ok_2183 : CheckData e8C_2183 e8K_2183 e8P_2183 e8G_2183 e8Ct_2183 e8Kt_2183 e8Q_2183 e8H_2183 := by
  decide +kernel
theorem e8ca_2183 : e8cert.CheckAt ⟨2183, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2183
def e8Ct_2184 : Fin 10 → Mat 10 := ![e8C_1527, e8C_3080, e8C_1499, e8C_1526, e8C_1266, e8C_2155, e8C_2171, e8C_2180, e8C_3497, e8C_1503]
def e8Kt_2184 : Fin 10 → Fin 10 → ℕ := ![e8K_1527, e8K_3080, e8K_1499, e8K_1526, e8K_1266, e8K_2155, e8K_2171, e8K_2180, e8K_3497, e8K_1503]
theorem e8ok_2184 : CheckData e8C_2184 e8K_2184 e8P_2184 e8G_2184 e8Ct_2184 e8Kt_2184 e8Q_2184 e8H_2184 := by
  decide +kernel
theorem e8ca_2184 : e8cert.CheckAt ⟨2184, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2184
def e8Ct_2185 : Fin 10 → Mat 10 := ![e8C_1363, e8C_3081, e8C_1363, e8C_1755, e8C_3498, e8C_2186, e8C_2172, e8C_2181, e8C_1266, e8C_1755]
def e8Kt_2185 : Fin 10 → Fin 10 → ℕ := ![e8K_1363, e8K_3081, e8K_1363, e8K_1755, e8K_3498, e8K_2186, e8K_2172, e8K_2181, e8K_1266, e8K_1755]
theorem e8ok_2185 : CheckData e8C_2185 e8K_2185 e8P_2185 e8G_2185 e8Ct_2185 e8Kt_2185 e8Q_2185 e8H_2185 := by
  decide +kernel
theorem e8ca_2185 : e8cert.CheckAt ⟨2185, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2185
def e8Ct_2186 : Fin 10 → Mat 10 := ![e8C_1364, e8C_3082, e8C_1364, e8C_1756, e8C_3499, e8C_1267, e8C_2187, e8C_2182, e8C_2185, e8C_1756]
def e8Kt_2186 : Fin 10 → Fin 10 → ℕ := ![e8K_1364, e8K_3082, e8K_1364, e8K_1756, e8K_3499, e8K_1267, e8K_2187, e8K_2182, e8K_2185, e8K_1756]
theorem e8ok_2186 : CheckData e8C_2186 e8K_2186 e8P_2186 e8G_2186 e8Ct_2186 e8Kt_2186 e8Q_2186 e8H_2186 := by
  decide +kernel
theorem e8ca_2186 : e8cert.CheckAt ⟨2186, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2186
def e8Ct_2187 : Fin 10 → Mat 10 := ![e8C_1365, e8C_3083, e8C_1365, e8C_1757, e8C_2395, e8C_1268, e8C_2173, e8C_1660, e8C_2186, e8C_1757]
def e8Kt_2187 : Fin 10 → Fin 10 → ℕ := ![e8K_1365, e8K_3083, e8K_1365, e8K_1757, e8K_2395, e8K_1268, e8K_2173, e8K_1660, e8K_2186, e8K_1757]
theorem e8ok_2187 : CheckData e8C_2187 e8K_2187 e8P_2187 e8G_2187 e8Ct_2187 e8Kt_2187 e8Q_2187 e8H_2187 := by
  decide +kernel
theorem e8ca_2187 : e8cert.CheckAt ⟨2187, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2187
def e8Ct_2188 : Fin 10 → Mat 10 := ![e8C_1285, e8C_3084, e8C_2657, e8C_2402, e8C_3409, e8C_2199, e8C_2191, e8C_1270, e8C_3500, e8C_3501]
def e8Kt_2188 : Fin 10 → Fin 10 → ℕ := ![e8K_1285, e8K_3084, e8K_2657, e8K_2402, e8K_3409, e8K_2199, e8K_2191, e8K_1270, e8K_3500, e8K_3501]
theorem e8ok_2188 : CheckData e8C_2188 e8K_2188 e8P_2188 e8G_2188 e8Ct_2188 e8Kt_2188 e8Q_2188 e8H_2188 := by
  decide +kernel
theorem e8ca_2188 : e8cert.CheckAt ⟨2188, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2188
def e8Ct_2189 : Fin 10 → Mat 10 := ![e8C_1286, e8C_3085, e8C_2658, e8C_2403, e8C_3410, e8C_2200, e8C_1272, e8C_3502, e8C_1270, e8C_3503]
def e8Kt_2189 : Fin 10 → Fin 10 → ℕ := ![e8K_1286, e8K_3085, e8K_2658, e8K_2403, e8K_3410, e8K_2200, e8K_1272, e8K_3502, e8K_1270, e8K_3503]
theorem e8ok_2189 : CheckData e8C_2189 e8K_2189 e8P_2189 e8G_2189 e8Ct_2189 e8Kt_2189 e8Q_2189 e8H_2189 := by
  decide +kernel
theorem e8ca_2189 : e8cert.CheckAt ⟨2189, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2189
def e8Ct_2190 : Fin 10 → Mat 10 := ![e8C_2227, e8C_3504, e8C_2659, e8C_2404, e8C_3505, e8C_2201, e8C_2198, e8C_3506, e8C_3503, e8C_1270]
def e8Kt_2190 : Fin 10 → Fin 10 → ℕ := ![e8K_2227, e8K_3504, e8K_2659, e8K_2404, e8K_3505, e8K_2201, e8K_2198, e8K_3506, e8K_3503, e8K_1270]
theorem e8ok_2190 : CheckData e8C_2190 e8K_2190 e8P_2190 e8G_2190 e8Ct_2190 e8Kt_2190 e8Q_2190 e8H_2190 := by
  decide +kernel
theorem e8ca_2190 : e8cert.CheckAt ⟨2190, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2190
def e8Ct_2191 : Fin 10 → Mat 10 := ![e8C_1288, e8C_3087, e8C_2660, e8C_2405, e8C_3412, e8C_2209, e8C_1271, e8C_2188, e8C_3507, e8C_3508]
def e8Kt_2191 : Fin 10 → Fin 10 → ℕ := ![e8K_1288, e8K_3087, e8K_2660, e8K_2405, e8K_3412, e8K_2209, e8K_1271, e8K_2188, e8K_3507, e8K_3508]
theorem e8ok_2191 : CheckData e8C_2191 e8K_2191 e8P_2191 e8G_2191 e8Ct_2191 e8Kt_2191 e8Q_2191 e8H_2191 := by
  decide +kernel
theorem e8ca_2191 : e8cert.CheckAt ⟨2191, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2191
def e8Ct_2192 : Fin 10 → Mat 10 := ![e8C_1289, e8C_3088, e8C_2661, e8C_2406, e8C_3413, e8C_1279, e8C_3509, e8C_2194, e8C_1271, e8C_3510]
def e8Kt_2192 : Fin 10 → Fin 10 → ℕ := ![e8K_1289, e8K_3088, e8K_2661, e8K_2406, e8K_3413, e8K_1279, e8K_3509, e8K_2194, e8K_1271, e8K_3510]
theorem e8ok_2192 : CheckData e8C_2192 e8K_2192 e8P_2192 e8G_2192 e8Ct_2192 e8Kt_2192 e8Q_2192 e8H_2192 := by
  decide +kernel
theorem e8ca_2192 : e8cert.CheckAt ⟨2192, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2192
def e8Ct_2193 : Fin 10 → Mat 10 := ![e8C_2234, e8C_3511, e8C_2662, e8C_2407, e8C_3512, e8C_2215, e8C_3513, e8C_1273, e8C_3510, e8C_1271]
def e8Kt_2193 : Fin 10 → Fin 10 → ℕ := ![e8K_2234, e8K_3511, e8K_2662, e8K_2407, e8K_3512, e8K_2215, e8K_3513, e8K_1273, e8K_3510, e8K_1271]
theorem e8ok_2193 : CheckData e8C_2193 e8K_2193 e8P_2193 e8G_2193 e8Ct_2193 e8Kt_2193 e8Q_2193 e8H_2193 := by
  decide +kernel
theorem e8ca_2193 : e8cert.CheckAt ⟨2193, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2193
def e8Ct_2194 : Fin 10 → Mat 10 := ![e8C_1291, e8C_3090, e8C_2663, e8C_2408, e8C_3415, e8C_1281, e8C_2755, e8C_1272, e8C_2192, e8C_3514]
def e8Kt_2194 : Fin 10 → Fin 10 → ℕ := ![e8K_1291, e8K_3090, e8K_2663, e8K_2408, e8K_3415, e8K_1281, e8K_2755, e8K_1272, e8K_2192, e8K_3514]
theorem e8ok_2194 : CheckData e8C_2194 e8K_2194 e8P_2194 e8G_2194 e8Ct_2194 e8Kt_2194 e8Q_2194 e8H_2194 := by
  decide +kernel
theorem e8ca_2194 : e8cert.CheckAt ⟨2194, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2194
def e8Ct_2195 : Fin 10 → Mat 10 := ![e8C_2238, e8C_3515, e8C_2664, e8C_2409, e8C_3516, e8C_2219, e8C_3517, e8C_3514, e8C_1273, e8C_1272]
def e8Kt_2195 : Fin 10 → Fin 10 → ℕ := ![e8K_2238, e8K_3515, e8K_2664, e8K_2409, e8K_3516, e8K_2219, e8K_3517, e8K_3514, e8K_1273, e8K_1272]
theorem e8ok_2195 : CheckData e8C_2195 e8K_2195 e8P_2195 e8G_2195 e8Ct_2195 e8Kt_2195 e8Q_2195 e8H_2195 := by
  decide +kernel
theorem e8ca_2195 : e8cert.CheckAt ⟨2195, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2195
def e8Ct_2196 : Fin 10 → Mat 10 := ![e8C_3135, e8C_1273, e8C_3518, e8C_2410, e8C_3519, e8C_3118, e8C_3520, e8C_3511, e8C_3515, e8C_1941]
def e8Kt_2196 : Fin 10 → Fin 10 → ℕ := ![e8K_3135, e8K_1273, e8K_3518, e8K_2410, e8K_3519, e8K_3118, e8K_3520, e8K_3511, e8K_3515, e8K_1941]
theorem e8ok_2196 : CheckData e8C_2196 e8K_2196 e8P_2196 e8G_2196 e8Ct_2196 e8Kt_2196 e8Q_2196 e8H_2196 := by
  decide +kernel
theorem e8ca_2196 : e8cert.CheckAt ⟨2196, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2196
def e8Ct_2197 : Fin 10 → Mat 10 := ![e8C_2242, e8C_3519, e8C_2598, e8C_2411, e8C_1273, e8C_1683, e8C_3521, e8C_3512, e8C_3516, e8C_2136]
def e8Kt_2197 : Fin 10 → Fin 10 → ℕ := ![e8K_2242, e8K_3519, e8K_2598, e8K_2411, e8K_1273, e8K_1683, e8K_3521, e8K_3512, e8K_3516, e8K_2136]
theorem e8ok_2197 : CheckData e8C_2197 e8K_2197 e8P_2197 e8G_2197 e8Ct_2197 e8Kt_2197 e8Q_2197 e8H_2197 := by
  decide +kernel
theorem e8ca_2197 : e8cert.CheckAt ⟨2197, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2197
def e8Ct_2198 : Fin 10 → Mat 10 := ![e8C_3522, e8C_3520, e8C_2666, e8C_2412, e8C_3521, e8C_2222, e8C_1273, e8C_3523, e8C_3517, e8C_2190]
def e8Kt_2198 : Fin 10 → Fin 10 → ℕ := ![e8K_3522, e8K_3520, e8K_2666, e8K_2412, e8K_3521, e8K_2222, e8K_1273, e8K_3523, e8K_3517, e8K_2190]
theorem e8ok_2198 : CheckData e8C_2198 e8K_2198 e8P_2198 e8G_2198 e8Ct_2198 e8Kt_2198 e8Q_2198 e8H_2198 := by
  decide +kernel
theorem e8ca_2198 : e8cert.CheckAt ⟨2198, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2198
def e8Ct_2199 : Fin 10 → Mat 10 := ![e8C_1296, e8C_3095, e8C_2667, e8C_2414, e8C_3444, e8C_2202, e8C_2188, e8C_1274, e8C_3524, e8C_3525]
def e8Kt_2199 : Fin 10 → Fin 10 → ℕ := ![e8K_1296, e8K_3095, e8K_2667, e8K_2414, e8K_3444, e8K_2202, e8K_2188, e8K_1274, e8K_3524, e8K_3525]
theorem e8ok_2199 : CheckData e8C_2199 e8K_2199 e8P_2199 e8G_2199 e8Ct_2199 e8Kt_2199 e8Q_2199 e8H_2199 := by
  decide +kernel
theorem e8ca_2199 : e8cert.CheckAt ⟨2199, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2199

theorem e8chunk43 : ∀ (i : ℕ) (h : i < 5739), 2150 ≤ i → i < 2200 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2150, e8ca_2151, e8ca_2152, e8ca_2153, e8ca_2154, e8ca_2155, e8ca_2156, e8ca_2157, e8ca_2158, e8ca_2159, e8ca_2160, e8ca_2161, e8ca_2162, e8ca_2163, e8ca_2164, e8ca_2165, e8ca_2166, e8ca_2167, e8ca_2168, e8ca_2169, e8ca_2170, e8ca_2171, e8ca_2172, e8ca_2173, e8ca_2174, e8ca_2175, e8ca_2176, e8ca_2177, e8ca_2178, e8ca_2179, e8ca_2180, e8ca_2181, e8ca_2182, e8ca_2183, e8ca_2184, e8ca_2185, e8ca_2186, e8ca_2187, e8ca_2188, e8ca_2189, e8ca_2190, e8ca_2191, e8ca_2192, e8ca_2193, e8ca_2194, e8ca_2195, e8ca_2196, e8ca_2197, e8ca_2198, e8ca_2199]

end QuiverMutation.COQ3
