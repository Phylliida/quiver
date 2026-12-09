import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2200–2249 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2200 : Fin 10 → Mat 10 := ![e8C_1297, e8C_3096, e8C_2668, e8C_2415, e8C_3445, e8C_1276, e8C_2189, e8C_3526, e8C_1274, e8C_3527]
def e8Kt_2200 : Fin 10 → Fin 10 → ℕ := ![e8K_1297, e8K_3096, e8K_2668, e8K_2415, e8K_3445, e8K_1276, e8K_2189, e8K_3526, e8K_1274, e8K_3527]
theorem e8ok_2200 : CheckData e8C_2200 e8K_2200 e8P_2200 e8G_2200 e8Ct_2200 e8Kt_2200 e8Q_2200 e8H_2200 := by
  decide +kernel
theorem e8ca_2200 : e8cert.CheckAt ⟨2200, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2200
def e8Ct_2201 : Fin 10 → Mat 10 := ![e8C_2252, e8C_3528, e8C_2669, e8C_2416, e8C_3529, e8C_2208, e8C_2190, e8C_3530, e8C_3527, e8C_1274]
def e8Kt_2201 : Fin 10 → Fin 10 → ℕ := ![e8K_2252, e8K_3528, e8K_2669, e8K_2416, e8K_3529, e8K_2208, e8K_2190, e8K_3530, e8K_3527, e8K_1274]
theorem e8ok_2201 : CheckData e8C_2201 e8K_2201 e8P_2201 e8G_2201 e8Ct_2201 e8Kt_2201 e8Q_2201 e8H_2201 := by
  decide +kernel
theorem e8ca_2201 : e8cert.CheckAt ⟨2201, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2201
def e8Ct_2202 : Fin 10 → Mat 10 := ![e8C_1299, e8C_3098, e8C_2670, e8C_2417, e8C_3454, e8C_1275, e8C_2209, e8C_2199, e8C_3531, e8C_3532]
def e8Kt_2202 : Fin 10 → Fin 10 → ℕ := ![e8K_1299, e8K_3098, e8K_2670, e8K_2417, e8K_3454, e8K_1275, e8K_2209, e8K_2199, e8K_3531, e8K_3532]
theorem e8ok_2202 : CheckData e8C_2202 e8K_2202 e8P_2202 e8G_2202 e8Ct_2202 e8Kt_2202 e8Q_2202 e8H_2202 := by
  decide +kernel
theorem e8ca_2202 : e8cert.CheckAt ⟨2202, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2202
def e8Ct_2203 : Fin 10 → Mat 10 := ![e8C_1300, e8C_3099, e8C_2671, e8C_2418, e8C_2153, e8C_3533, e8C_2210, e8C_2205, e8C_1275, e8C_3534]
def e8Kt_2203 : Fin 10 → Fin 10 → ℕ := ![e8K_1300, e8K_3099, e8K_2671, e8K_2418, e8K_2153, e8K_3533, e8K_2210, e8K_2205, e8K_1275, e8K_3534]
theorem e8ok_2203 : CheckData e8C_2203 e8K_2203 e8P_2203 e8G_2203 e8Ct_2203 e8Kt_2203 e8Q_2203 e8H_2203 := by
  decide +kernel
theorem e8ca_2203 : e8cert.CheckAt ⟨2203, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2203
def e8Ct_2204 : Fin 10 → Mat 10 := ![e8C_2259, e8C_3535, e8C_2523, e8C_2419, e8C_1685, e8C_3536, e8C_2211, e8C_1277, e8C_3534, e8C_1275]
def e8Kt_2204 : Fin 10 → Fin 10 → ℕ := ![e8K_2259, e8K_3535, e8K_2523, e8K_2419, e8K_1685, e8K_3536, e8K_2211, e8K_1277, e8K_3534, e8K_1275]
theorem e8ok_2204 : CheckData e8C_2204 e8K_2204 e8P_2204 e8G_2204 e8Ct_2204 e8Kt_2204 e8Q_2204 e8H_2204 := by
  decide +kernel
theorem e8ca_2204 : e8cert.CheckAt ⟨2204, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2204
def e8Ct_2205 : Fin 10 → Mat 10 := ![e8C_1302, e8C_3101, e8C_2672, e8C_2420, e8C_2154, e8C_2756, e8C_2216, e8C_1276, e8C_2203, e8C_3537]
def e8Kt_2205 : Fin 10 → Fin 10 → ℕ := ![e8K_1302, e8K_3101, e8K_2672, e8K_2420, e8K_2154, e8K_2756, e8K_2216, e8K_1276, e8K_2203, e8K_3537]
theorem e8ok_2205 : CheckData e8C_2205 e8K_2205 e8P_2205 e8G_2205 e8Ct_2205 e8Kt_2205 e8Q_2205 e8H_2205 := by
  decide +kernel
theorem e8ca_2205 : e8cert.CheckAt ⟨2205, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2205
def e8Ct_2206 : Fin 10 → Mat 10 := ![e8C_2263, e8C_3538, e8C_2531, e8C_2421, e8C_1686, e8C_3539, e8C_1282, e8C_3537, e8C_1277, e8C_1276]
def e8Kt_2206 : Fin 10 → Fin 10 → ℕ := ![e8K_2263, e8K_3538, e8K_2531, e8K_2421, e8K_1686, e8K_3539, e8K_1282, e8K_3537, e8K_1277, e8K_1276]
theorem e8ok_2206 : CheckData e8C_2206 e8K_2206 e8P_2206 e8G_2206 e8Ct_2206 e8Kt_2206 e8Q_2206 e8H_2206 := by
  decide +kernel
theorem e8ca_2206 : e8cert.CheckAt ⟨2206, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2206
def e8Ct_2207 : Fin 10 → Mat 10 := ![e8C_3103, e8C_1277, e8C_3253, e8C_2422, e8C_1677, e8C_3540, e8C_1283, e8C_3535, e8C_3538, e8C_1945]
def e8Kt_2207 : Fin 10 → Fin 10 → ℕ := ![e8K_3103, e8K_1277, e8K_3253, e8K_2422, e8K_1677, e8K_3540, e8K_1283, e8K_3535, e8K_3538, e8K_1945]
theorem e8ok_2207 : CheckData e8C_2207 e8K_2207 e8P_2207 e8G_2207 e8Ct_2207 e8Kt_2207 e8Q_2207 e8H_2207 := by
  decide +kernel
theorem e8ca_2207 : e8cert.CheckAt ⟨2207, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2207
def e8Ct_2208 : Fin 10 → Mat 10 := ![e8C_3541, e8C_3540, e8C_2539, e8C_2423, e8C_2798, e8C_1277, e8C_2222, e8C_3542, e8C_3539, e8C_2201]
def e8Kt_2208 : Fin 10 → Fin 10 → ℕ := ![e8K_3541, e8K_3540, e8K_2539, e8K_2423, e8K_2798, e8K_1277, e8K_2222, e8K_3542, e8K_3539, e8K_2201]
theorem e8ok_2208 : CheckData e8C_2208 e8K_2208 e8P_2208 e8G_2208 e8Ct_2208 e8Kt_2208 e8Q_2208 e8H_2208 := by
  decide +kernel
theorem e8ca_2208 : e8cert.CheckAt ⟨2208, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2208
def e8Ct_2209 : Fin 10 → Mat 10 := ![e8C_1307, e8C_3105, e8C_2673, e8C_2424, e8C_2637, e8C_1278, e8C_2191, e8C_2202, e8C_2773, e8C_3543]
def e8Kt_2209 : Fin 10 → Fin 10 → ℕ := ![e8K_1307, e8K_3105, e8K_2673, e8K_2424, e8K_2637, e8K_1278, e8K_2191, e8K_2202, e8K_2773, e8K_3543]
theorem e8ok_2209 : CheckData e8C_2209 e8K_2209 e8P_2209 e8G_2209 e8Ct_2209 e8Kt_2209 e8Q_2209 e8H_2209 := by
  decide +kernel
theorem e8ca_2209 : e8cert.CheckAt ⟨2209, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2209
def e8Ct_2210 : Fin 10 → Mat 10 := ![e8C_1308, e8C_3106, e8C_2674, e8C_2425, e8C_2156, e8C_3544, e8C_2212, e8C_2203, e8C_1278, e8C_3545]
def e8Kt_2210 : Fin 10 → Fin 10 → ℕ := ![e8K_1308, e8K_3106, e8K_2674, e8K_2425, e8K_2156, e8K_3544, e8K_2212, e8K_2203, e8K_1278, e8K_3545]
theorem e8ok_2210 : CheckData e8C_2210 e8K_2210 e8P_2210 e8G_2210 e8Ct_2210 e8Kt_2210 e8Q_2210 e8H_2210 := by
  decide +kernel
theorem e8ca_2210 : e8cert.CheckAt ⟨2210, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2210
def e8Ct_2211 : Fin 10 → Mat 10 := ![e8C_2275, e8C_3546, e8C_2549, e8C_2426, e8C_1687, e8C_3547, e8C_1280, e8C_2204, e8C_3545, e8C_1278]
def e8Kt_2211 : Fin 10 → Fin 10 → ℕ := ![e8K_2275, e8K_3546, e8K_2549, e8K_2426, e8K_1687, e8K_3547, e8K_1280, e8K_2204, e8K_3545, e8K_1278]
theorem e8ok_2211 : CheckData e8C_2211 e8K_2211 e8P_2211 e8G_2211 e8Ct_2211 e8Kt_2211 e8Q_2211 e8H_2211 := by
  decide +kernel
theorem e8ca_2211 : e8cert.CheckAt ⟨2211, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2211
def e8Ct_2212 : Fin 10 → Mat 10 := ![e8C_1310, e8C_3108, e8C_2675, e8C_2427, e8C_2157, e8C_2757, e8C_1279, e8C_2216, e8C_2210, e8C_3548]
def e8Kt_2212 : Fin 10 → Fin 10 → ℕ := ![e8K_1310, e8K_3108, e8K_2675, e8K_2427, e8K_2157, e8K_2757, e8K_1279, e8K_2216, e8K_2210, e8K_3548]
theorem e8ok_2212 : CheckData e8C_2212 e8K_2212 e8P_2212 e8G_2212 e8Ct_2212 e8Kt_2212 e8Q_2212 e8H_2212 := by
  decide +kernel
theorem e8ca_2212 : e8cert.CheckAt ⟨2212, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2212
def e8Ct_2213 : Fin 10 → Mat 10 := ![e8C_2279, e8C_3549, e8C_2556, e8C_2428, e8C_1688, e8C_3550, e8C_3548, e8C_2217, e8C_1280, e8C_1279]
def e8Kt_2213 : Fin 10 → Fin 10 → ℕ := ![e8K_2279, e8K_3549, e8K_2556, e8K_2428, e8K_1688, e8K_3550, e8K_3548, e8K_2217, e8K_1280, e8K_1279]
theorem e8ok_2213 : CheckData e8C_2213 e8K_2213 e8P_2213 e8G_2213 e8Ct_2213 e8Kt_2213 e8Q_2213 e8H_2213 := by
  decide +kernel
theorem e8ca_2213 : e8cert.CheckAt ⟨2213, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2213
def e8Ct_2214 : Fin 10 → Mat 10 := ![e8C_3110, e8C_1280, e8C_3256, e8C_2429, e8C_1678, e8C_3551, e8C_3546, e8C_1283, e8C_3549, e8C_1948]
def e8Kt_2214 : Fin 10 → Fin 10 → ℕ := ![e8K_3110, e8K_1280, e8K_3256, e8K_2429, e8K_1678, e8K_3551, e8K_3546, e8K_1283, e8K_3549, e8K_1948]
theorem e8ok_2214 : CheckData e8C_2214 e8K_2214 e8P_2214 e8G_2214 e8Ct_2214 e8Kt_2214 e8Q_2214 e8H_2214 := by
  decide +kernel
theorem e8ca_2214 : e8cert.CheckAt ⟨2214, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2214
def e8Ct_2215 : Fin 10 → Mat 10 := ![e8C_3552, e8C_3551, e8C_2564, e8C_2430, e8C_2792, e8C_1280, e8C_3553, e8C_1284, e8C_3550, e8C_2193]
def e8Kt_2215 : Fin 10 → Fin 10 → ℕ := ![e8K_3552, e8K_3551, e8K_2564, e8K_2430, e8K_2792, e8K_1280, e8K_3553, e8K_1284, e8K_3550, e8K_2193]
theorem e8ok_2215 : CheckData e8C_2215 e8K_2215 e8P_2215 e8G_2215 e8Ct_2215 e8Kt_2215 e8Q_2215 e8H_2215 := by
  decide +kernel
theorem e8ca_2215 : e8cert.CheckAt ⟨2215, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2215
def e8Ct_2216 : Fin 10 → Mat 10 := ![e8C_1315, e8C_3112, e8C_2676, e8C_2431, e8C_2158, e8C_1650, e8C_1281, e8C_2205, e8C_2212, e8C_3554]
def e8Kt_2216 : Fin 10 → Fin 10 → ℕ := ![e8K_1315, e8K_3112, e8K_2676, e8K_2431, e8K_2158, e8K_1650, e8K_1281, e8K_2205, e8K_2212, e8K_3554]
theorem e8ok_2216 : CheckData e8C_2216 e8K_2216 e8P_2216 e8G_2216 e8Ct_2216 e8Kt_2216 e8Q_2216 e8H_2216 := by
  decide +kernel
theorem e8ca_2216 : e8cert.CheckAt ⟨2216, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2216
def e8Ct_2217 : Fin 10 → Mat 10 := ![e8C_2289, e8C_3555, e8C_2572, e8C_2432, e8C_1689, e8C_3556, e8C_3554, e8C_1282, e8C_2213, e8C_1281]
def e8Kt_2217 : Fin 10 → Fin 10 → ℕ := ![e8K_2289, e8K_3555, e8K_2572, e8K_2432, e8K_1689, e8K_3556, e8K_3554, e8K_1282, e8K_2213, e8K_1281]
theorem e8ok_2217 : CheckData e8C_2217 e8K_2217 e8P_2217 e8G_2217 e8Ct_2217 e8Kt_2217 e8Q_2217 e8H_2217 := by
  decide +kernel
theorem e8ca_2217 : e8cert.CheckAt ⟨2217, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2217
def e8Ct_2218 : Fin 10 → Mat 10 := ![e8C_3114, e8C_1282, e8C_3258, e8C_2433, e8C_1679, e8C_3557, e8C_3538, e8C_3555, e8C_1283, e8C_1950]
def e8Kt_2218 : Fin 10 → Fin 10 → ℕ := ![e8K_3114, e8K_1282, e8K_3258, e8K_2433, e8K_1679, e8K_3557, e8K_3538, e8K_3555, e8K_1283, e8K_1950]
theorem e8ok_2218 : CheckData e8C_2218 e8K_2218 e8P_2218 e8G_2218 e8Ct_2218 e8Kt_2218 e8Q_2218 e8H_2218 := by
  decide +kernel
theorem e8ca_2218 : e8cert.CheckAt ⟨2218, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2218
def e8Ct_2219 : Fin 10 → Mat 10 := ![e8C_3558, e8C_3557, e8C_2580, e8C_2434, e8C_2794, e8C_1282, e8C_3559, e8C_3556, e8C_1284, e8C_2195]
def e8Kt_2219 : Fin 10 → Fin 10 → ℕ := ![e8K_3558, e8K_3557, e8K_2580, e8K_2434, e8K_2794, e8K_1282, e8K_3559, e8K_3556, e8K_1284, e8K_2195]
theorem e8ok_2219 : CheckData e8C_2219 e8K_2219 e8P_2219 e8G_2219 e8Ct_2219 e8Kt_2219 e8Q_2219 e8H_2219 := by
  decide +kernel
theorem e8ca_2219 : e8cert.CheckAt ⟨2219, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2219
def e8Ct_2220 : Fin 10 → Mat 10 := ![e8C_3560, e8C_1284, e8C_3259, e8C_2435, e8C_2780, e8C_1283, e8C_3561, e8C_3551, e8C_3557, e8C_3118]
def e8Kt_2220 : Fin 10 → Fin 10 → ℕ := ![e8K_3560, e8K_1284, e8K_3259, e8K_2435, e8K_2780, e8K_1283, e8K_3561, e8K_3551, e8K_3557, e8K_3118]
theorem e8ok_2220 : CheckData e8C_2220 e8K_2220 e8P_2220 e8G_2220 e8Ct_2220 e8Kt_2220 e8Q_2220 e8H_2220 := by
  decide +kernel
theorem e8ca_2220 : e8cert.CheckAt ⟨2220, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2220
def e8Ct_2221 : Fin 10 → Mat 10 := ![e8C_1284, e8C_3562, e8C_2714, e8C_2502, e8C_1698, e8C_1321, e8C_3563, e8C_3552, e8C_3558, e8C_1293]
def e8Kt_2221 : Fin 10 → Fin 10 → ℕ := ![e8K_1284, e8K_3562, e8K_2714, e8K_2502, e8K_1698, e8K_1321, e8K_3563, e8K_3552, e8K_3558, e8K_1293]
theorem e8ok_2221 : CheckData e8C_2221 e8K_2221 e8P_2221 e8G_2221 e8Ct_2221 e8Kt_2221 e8Q_2221 e8H_2221 := by
  decide +kernel
theorem e8ca_2221 : e8cert.CheckAt ⟨2221, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2221
def e8Ct_2222 : Fin 10 → Mat 10 := ![e8C_3564, e8C_3561, e8C_2596, e8C_2436, e8C_2795, e8C_2208, e8C_1284, e8C_3565, e8C_3559, e8C_2198]
def e8Kt_2222 : Fin 10 → Fin 10 → ℕ := ![e8K_3564, e8K_3561, e8K_2596, e8K_2436, e8K_2795, e8K_2208, e8K_1284, e8K_3565, e8K_3559, e8K_2198]
theorem e8ok_2222 : CheckData e8C_2222 e8K_2222 e8P_2222 e8G_2222 e8Ct_2222 e8Kt_2222 e8Q_2222 e8H_2222 := by
  decide +kernel
theorem e8ca_2222 : e8cert.CheckAt ⟨2222, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2222
def e8Ct_2223 : Fin 10 → Mat 10 := ![e8C_3500, e8C_3120, e8C_1579, e8C_1410, e8C_2322, e8C_2248, e8C_2230, e8C_2225, e8C_1285, e8C_3566]
def e8Kt_2223 : Fin 10 → Fin 10 → ℕ := ![e8K_3500, e8K_3120, e8K_1579, e8K_1410, e8K_2322, e8K_2248, e8K_2230, e8K_2225, e8K_1285, e8K_3566]
theorem e8ok_2223 : CheckData e8C_2223 e8K_2223 e8P_2223 e8G_2223 e8Ct_2223 e8Kt_2223 e8Q_2223 e8H_2223 := by
  decide +kernel
theorem e8ca_2223 : e8cert.CheckAt ⟨2223, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2223
def e8Ct_2224 : Fin 10 → Mat 10 := ![e8C_3567, e8C_3568, e8C_2696, e8C_2468, e8C_2323, e8C_2249, e8C_2231, e8C_2229, e8C_3569, e8C_1285]
def e8Kt_2224 : Fin 10 → Fin 10 → ℕ := ![e8K_3567, e8K_3568, e8K_2696, e8K_2468, e8K_2323, e8K_2249, e8K_2231, e8K_2229, e8K_3569, e8K_1285]
theorem e8ok_2224 : CheckData e8C_2224 e8K_2224 e8P_2224 e8G_2224 e8Ct_2224 e8Kt_2224 e8Q_2224 e8H_2224 := by
  decide +kernel
theorem e8ca_2224 : e8cert.CheckAt ⟨2224, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2224
def e8Ct_2225 : Fin 10 → Mat 10 := ![e8C_3502, e8C_3122, e8C_1581, e8C_1412, e8C_2324, e8C_2250, e8C_1651, e8C_1286, e8C_2223, e8C_3570]
def e8Kt_2225 : Fin 10 → Fin 10 → ℕ := ![e8K_3502, e8K_3122, e8K_1581, e8K_1412, e8K_2324, e8K_2250, e8K_1651, e8K_1286, e8K_2223, e8K_3570]
theorem e8ok_2225 : CheckData e8C_2225 e8K_2225 e8P_2225 e8G_2225 e8Ct_2225 e8Kt_2225 e8Q_2225 e8H_2225 := by
  decide +kernel
theorem e8ca_2225 : e8cert.CheckAt ⟨2225, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2225
def e8Ct_2226 : Fin 10 → Mat 10 := ![e8C_3571, e8C_3572, e8C_2698, e8C_2471, e8C_2325, e8C_2251, e8C_2240, e8C_3573, e8C_1287, e8C_1286]
def e8Kt_2226 : Fin 10 → Fin 10 → ℕ := ![e8K_3571, e8K_3572, e8K_2698, e8K_2471, e8K_2325, e8K_2251, e8K_2240, e8K_3573, e8K_1287, e8K_1286]
theorem e8ok_2226 : CheckData e8C_2226 e8K_2226 e8P_2226 e8G_2226 e8Ct_2226 e8Kt_2226 e8Q_2226 e8H_2226 := by
  decide +kernel
theorem e8ca_2226 : e8cert.CheckAt ⟨2226, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2226
def e8Ct_2227 : Fin 10 → Mat 10 := ![e8C_1287, e8C_3574, e8C_2699, e8C_2474, e8C_3575, e8C_2252, e8C_3522, e8C_3576, e8C_3571, e8C_2190]
def e8Kt_2227 : Fin 10 → Fin 10 → ℕ := ![e8K_1287, e8K_3574, e8K_2699, e8K_2474, e8K_3575, e8K_2252, e8K_3522, e8K_3576, e8K_3571, e8K_2190]
theorem e8ok_2227 : CheckData e8C_2227 e8K_2227 e8P_2227 e8G_2227 e8Ct_2227 e8Kt_2227 e8Q_2227 e8H_2227 := by
  decide +kernel
theorem e8ca_2227 : e8cert.CheckAt ⟨2227, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2227
def e8Ct_2228 : Fin 10 → Mat 10 := ![e8C_3574, e8C_1287, e8C_2700, e8C_3330, e8C_2327, e8C_2253, e8C_3137, e8C_3577, e8C_3572, e8C_1955]
def e8Kt_2228 : Fin 10 → Fin 10 → ℕ := ![e8K_3574, e8K_1287, e8K_2700, e8K_3330, e8K_2327, e8K_2253, e8K_3137, e8K_3577, e8K_3572, e8K_1955]
theorem e8ok_2228 : CheckData e8C_2228 e8K_2228 e8P_2228 e8G_2228 e8Ct_2228 e8Kt_2228 e8Q_2228 e8H_2228 := by
  decide +kernel
theorem e8ca_2228 : e8cert.CheckAt ⟨2228, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2228
def e8Ct_2229 : Fin 10 → Mat 10 := ![e8C_3576, e8C_3577, e8C_3578, e8C_3579, e8C_2328, e8C_2254, e8C_2247, e8C_1287, e8C_3580, e8C_2224]
def e8Kt_2229 : Fin 10 → Fin 10 → ℕ := ![e8K_3576, e8K_3577, e8K_3578, e8K_3579, e8K_2328, e8K_2254, e8K_2247, e8K_1287, e8K_3580, e8K_2224]
theorem e8ok_2229 : CheckData e8C_2229 e8K_2229 e8P_2229 e8G_2229 e8Ct_2229 e8Kt_2229 e8Q_2229 e8H_2229 := by
  decide +kernel
theorem e8ca_2229 : e8cert.CheckAt ⟨2229, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2229
def e8Ct_2230 : Fin 10 → Mat 10 := ![e8C_3507, e8C_3126, e8C_1585, e8C_1417, e8C_2329, e8C_1672, e8C_2232, e8C_2223, e8C_1288, e8C_3581]
def e8Kt_2230 : Fin 10 → Fin 10 → ℕ := ![e8K_3507, e8K_3126, e8K_1585, e8K_1417, e8K_2329, e8K_1672, e8K_2232, e8K_2223, e8K_1288, e8K_3581]
theorem e8ok_2230 : CheckData e8C_2230 e8K_2230 e8P_2230 e8G_2230 e8Ct_2230 e8Kt_2230 e8Q_2230 e8H_2230 := by
  decide +kernel
theorem e8ca_2230 : e8cert.CheckAt ⟨2230, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2230
def e8Ct_2231 : Fin 10 → Mat 10 := ![e8C_3582, e8C_3583, e8C_2703, e8C_2478, e8C_2330, e8C_2272, e8C_2236, e8C_2224, e8C_3584, e8C_1288]
def e8Kt_2231 : Fin 10 → Fin 10 → ℕ := ![e8K_3582, e8K_3583, e8K_2703, e8K_2478, e8K_2330, e8K_2272, e8K_2236, e8K_2224, e8K_3584, e8K_1288]
theorem e8ok_2231 : CheckData e8C_2231 e8K_2231 e8P_2231 e8G_2231 e8Ct_2231 e8Kt_2231 e8Q_2231 e8H_2231 := by
  decide +kernel
theorem e8ca_2231 : e8cert.CheckAt ⟨2231, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2231
def e8Ct_2232 : Fin 10 → Mat 10 := ![e8C_3509, e8C_3128, e8C_1587, e8C_1419, e8C_2331, e8C_1653, e8C_1289, e8C_1651, e8C_2230, e8C_3585]
def e8Kt_2232 : Fin 10 → Fin 10 → ℕ := ![e8K_3509, e8K_3128, e8K_1587, e8K_1419, e8K_2331, e8K_1653, e8K_1289, e8K_1651, e8K_2230, e8K_3585]
theorem e8ok_2232 : CheckData e8C_2232 e8K_2232 e8P_2232 e8G_2232 e8Ct_2232 e8Kt_2232 e8Q_2232 e8H_2232 := by
  decide +kernel
theorem e8ca_2232 : e8cert.CheckAt ⟨2232, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2232
def e8Ct_2233 : Fin 10 → Mat 10 := ![e8C_3586, e8C_3587, e8C_2704, e8C_2480, e8C_2332, e8C_2281, e8C_3588, e8C_2237, e8C_1290, e8C_1289]
def e8Kt_2233 : Fin 10 → Fin 10 → ℕ := ![e8K_3586, e8K_3587, e8K_2704, e8K_2480, e8K_2332, e8K_2281, e8K_3588, e8K_2237, e8K_1290, e8K_1289]
theorem e8ok_2233 : CheckData e8C_2233 e8K_2233 e8P_2233 e8G_2233 e8Ct_2233 e8Kt_2233 e8Q_2233 e8H_2233 := by
  decide +kernel
theorem e8ca_2233 : e8cert.CheckAt ⟨2233, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2233
def e8Ct_2234 : Fin 10 → Mat 10 := ![e8C_1290, e8C_3589, e8C_2705, e8C_2483, e8C_3590, e8C_3552, e8C_3591, e8C_1293, e8C_3586, e8C_2193]
def e8Kt_2234 : Fin 10 → Fin 10 → ℕ := ![e8K_1290, e8K_3589, e8K_2705, e8K_2483, e8K_3590, e8K_3552, e8K_3591, e8K_1293, e8K_3586, e8K_2193]
theorem e8ok_2234 : CheckData e8C_2234 e8K_2234 e8P_2234 e8G_2234 e8Ct_2234 e8Kt_2234 e8Q_2234 e8H_2234 := by
  decide +kernel
theorem e8ca_2234 : e8cert.CheckAt ⟨2234, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2234
def e8Ct_2235 : Fin 10 → Mat 10 := ![e8C_3589, e8C_1290, e8C_2706, e8C_3339, e8C_2334, e8C_3167, e8C_3592, e8C_1294, e8C_3587, e8C_1958]
def e8Kt_2235 : Fin 10 → Fin 10 → ℕ := ![e8K_3589, e8K_1290, e8K_2706, e8K_3339, e8K_2334, e8K_3167, e8K_3592, e8K_1294, e8K_3587, e8K_1958]
theorem e8ok_2235 : CheckData e8C_2235 e8K_2235 e8P_2235 e8G_2235 e8Ct_2235 e8Kt_2235 e8Q_2235 e8H_2235 := by
  decide +kernel
theorem e8ca_2235 : e8cert.CheckAt ⟨2235, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2235
def e8Ct_2236 : Fin 10 → Mat 10 := ![e8C_3591, e8C_3592, e8C_3593, e8C_3594, e8C_2335, e8C_2287, e8C_1290, e8C_2247, e8C_3595, e8C_2231]
def e8Kt_2236 : Fin 10 → Fin 10 → ℕ := ![e8K_3591, e8K_3592, e8K_3593, e8K_3594, e8K_2335, e8K_2287, e8K_1290, e8K_2247, e8K_3595, e8K_2231]
theorem e8ok_2236 : CheckData e8C_2236 e8K_2236 e8P_2236 e8G_2236 e8Ct_2236 e8Kt_2236 e8Q_2236 e8H_2236 := by
  decide +kernel
theorem e8ca_2236 : e8cert.CheckAt ⟨2236, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2236
def e8Ct_2237 : Fin 10 → Mat 10 := ![e8C_3596, e8C_3597, e8C_2709, e8C_2488, e8C_2336, e8C_2291, e8C_3598, e8C_1292, e8C_2233, e8C_1291]
def e8Kt_2237 : Fin 10 → Fin 10 → ℕ := ![e8K_3596, e8K_3597, e8K_2709, e8K_2488, e8K_2336, e8K_2291, e8K_3598, e8K_1292, e8K_2233, e8K_1291]
theorem e8ok_2237 : CheckData e8C_2237 e8K_2237 e8P_2237 e8G_2237 e8Ct_2237 e8Kt_2237 e8Q_2237 e8H_2237 := by
  decide +kernel
theorem e8ca_2237 : e8cert.CheckAt ⟨2237, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2237
def e8Ct_2238 : Fin 10 → Mat 10 := ![e8C_1292, e8C_3599, e8C_2710, e8C_2491, e8C_3600, e8C_3558, e8C_3601, e8C_3596, e8C_1293, e8C_2195]
def e8Kt_2238 : Fin 10 → Fin 10 → ℕ := ![e8K_1292, e8K_3599, e8K_2710, e8K_2491, e8K_3600, e8K_3558, e8K_3601, e8K_3596, e8K_1293, e8K_2195]
theorem e8ok_2238 : CheckData e8C_2238 e8K_2238 e8P_2238 e8G_2238 e8Ct_2238 e8Kt_2238 e8Q_2238 e8H_2238 := by
  decide +kernel
theorem e8ca_2238 : e8cert.CheckAt ⟨2238, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2238
def e8Ct_2239 : Fin 10 → Mat 10 := ![e8C_3599, e8C_1292, e8C_2711, e8C_3345, e8C_2338, e8C_3174, e8C_3602, e8C_3597, e8C_1294, e8C_1960]
def e8Kt_2239 : Fin 10 → Fin 10 → ℕ := ![e8K_3599, e8K_1292, e8K_2711, e8K_3345, e8K_2338, e8K_3174, e8K_3602, e8K_3597, e8K_1294, e8K_1960]
theorem e8ok_2239 : CheckData e8C_2239 e8K_2239 e8P_2239 e8G_2239 e8Ct_2239 e8Kt_2239 e8Q_2239 e8H_2239 := by
  decide +kernel
theorem e8ca_2239 : e8cert.CheckAt ⟨2239, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2239
def e8Ct_2240 : Fin 10 → Mat 10 := ![e8C_3601, e8C_3602, e8C_3603, e8C_3604, e8C_2339, e8C_2297, e8C_1292, e8C_3605, e8C_1295, e8C_2226]
def e8Kt_2240 : Fin 10 → Fin 10 → ℕ := ![e8K_3601, e8K_3602, e8K_3603, e8K_3604, e8K_2339, e8K_2297, e8K_1292, e8K_3605, e8K_1295, e8K_2226]
theorem e8ok_2240 : CheckData e8C_2240 e8K_2240 e8P_2240 e8G_2240 e8Ct_2240 e8Kt_2240 e8Q_2240 e8H_2240 := by
  decide +kernel
theorem e8ca_2240 : e8cert.CheckAt ⟨2240, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2240
def e8Ct_2241 : Fin 10 → Mat 10 := ![e8C_1294, e8C_1293, e8C_2713, e8C_3353, e8C_3606, e8C_3607, e8C_3608, e8C_3589, e8C_3599, e8C_3135]
def e8Kt_2241 : Fin 10 → Fin 10 → ℕ := ![e8K_1294, e8K_1293, e8K_2713, e8K_3353, e8K_3606, e8K_3607, e8K_3608, e8K_3589, e8K_3599, e8K_3135]
theorem e8ok_2241 : CheckData e8C_2241 e8K_2241 e8P_2241 e8G_2241 e8Ct_2241 e8Kt_2241 e8Q_2241 e8H_2241 := by
  decide +kernel
theorem e8ca_2241 : e8cert.CheckAt ⟨2241, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2241
def e8Ct_2242 : Fin 10 → Mat 10 := ![e8C_1338, e8C_3606, e8C_2606, e8C_2501, e8C_1293, e8C_1698, e8C_3609, e8C_3590, e8C_3600, e8C_2197]
def e8Kt_2242 : Fin 10 → Fin 10 → ℕ := ![e8K_1338, e8K_3606, e8K_2606, e8K_2501, e8K_1293, e8K_1698, e8K_3609, e8K_3590, e8K_3600, e8K_2197]
theorem e8ok_2242 : CheckData e8C_2242 e8K_2242 e8P_2242 e8G_2242 e8Ct_2242 e8Kt_2242 e8Q_2242 e8H_2242 := by
  decide +kernel
theorem e8ca_2242 : e8cert.CheckAt ⟨2242, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2242
def e8Ct_2243 : Fin 10 → Mat 10 := ![e8C_1295, e8C_3608, e8C_3610, e8C_3611, e8C_3609, e8C_3563, e8C_1293, e8C_3612, e8C_3601, e8C_3522]
def e8Kt_2243 : Fin 10 → Fin 10 → ℕ := ![e8K_1295, e8K_3608, e8K_3610, e8K_3611, e8K_3609, e8K_3563, e8K_1293, e8K_3612, e8K_3601, e8K_3522]
theorem e8ok_2243 : CheckData e8C_2243 e8K_2243 e8P_2243 e8G_2243 e8Ct_2243 e8Kt_2243 e8Q_2243 e8H_2243 := by
  decide +kernel
theorem e8ca_2243 : e8cert.CheckAt ⟨2243, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2243
def e8Ct_2244 : Fin 10 → Mat 10 := ![e8C_3608, e8C_1295, e8C_3613, e8C_3614, e8C_2342, e8C_3182, e8C_1294, e8C_3615, e8C_3602, e8C_3137]
def e8Kt_2244 : Fin 10 → Fin 10 → ℕ := ![e8K_3608, e8K_1295, e8K_3613, e8K_3614, e8K_2342, e8K_3182, e8K_1294, e8K_3615, e8K_3602, e8K_3137]
theorem e8ok_2244 : CheckData e8C_2244 e8K_2244 e8P_2244 e8G_2244 e8Ct_2244 e8Kt_2244 e8Q_2244 e8H_2244 := by
  decide +kernel
theorem e8ca_2244 : e8cert.CheckAt ⟨2244, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2244
def e8Ct_2245 : Fin 10 → Mat 10 := ![e8C_3610, e8C_3613, e8C_1295, e8C_3616, e8C_2343, e8C_2309, e8C_1596, e8C_3617, e8C_3603, e8C_1583]
def e8Kt_2245 : Fin 10 → Fin 10 → ℕ := ![e8K_3610, e8K_3613, e8K_1295, e8K_3616, e8K_2343, e8K_2309, e8K_1596, e8K_3617, e8K_3603, e8K_1583]
theorem e8ok_2245 : CheckData e8C_2245 e8K_2245 e8P_2245 e8G_2245 e8Ct_2245 e8Kt_2245 e8Q_2245 e8H_2245 := by
  decide +kernel
theorem e8ca_2245 : e8cert.CheckAt ⟨2245, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2245
def e8Ct_2246 : Fin 10 → Mat 10 := ![e8C_3611, e8C_3618, e8C_3616, e8C_1295, e8C_2344, e8C_2310, e8C_1432, e8C_3619, e8C_3604, e8C_1415]
def e8Kt_2246 : Fin 10 → Fin 10 → ℕ := ![e8K_3611, e8K_3618, e8K_3616, e8K_1295, e8K_2344, e8K_2310, e8K_1432, e8K_3619, e8K_3604, e8K_1415]
theorem e8ok_2246 : CheckData e8C_2246 e8K_2246 e8P_2246 e8G_2246 e8Ct_2246 e8Kt_2246 e8Q_2246 e8H_2246 := by
  decide +kernel
theorem e8ca_2246 : e8cert.CheckAt ⟨2246, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2246
def e8Ct_2247 : Fin 10 → Mat 10 := ![e8C_3612, e8C_3615, e8C_3620, e8C_3621, e8C_2345, e8C_2311, e8C_2236, e8C_1295, e8C_3622, e8C_2229]
def e8Kt_2247 : Fin 10 → Fin 10 → ℕ := ![e8K_3612, e8K_3615, e8K_3620, e8K_3621, e8K_2345, e8K_2311, e8K_2236, e8K_1295, e8K_3622, e8K_2229]
theorem e8ok_2247 : CheckData e8C_2247 e8K_2247 e8P_2247 e8G_2247 e8Ct_2247 e8Kt_2247 e8Q_2247 e8H_2247 := by
  decide +kernel
theorem e8ca_2247 : e8cert.CheckAt ⟨2247, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2247
def e8Ct_2248 : Fin 10 → Mat 10 := ![e8C_3524, e8C_3139, e8C_1599, e8C_1435, e8C_1662, e8C_2255, e8C_2223, e8C_2250, e8C_1296, e8C_3623]
def e8Kt_2248 : Fin 10 → Fin 10 → ℕ := ![e8K_3524, e8K_3139, e8K_1599, e8K_1435, e8K_1662, e8K_2255, e8K_2223, e8K_2250, e8K_1296, e8K_3623]
theorem e8ok_2248 : CheckData e8C_2248 e8K_2248 e8P_2248 e8G_2248 e8Ct_2248 e8Kt_2248 e8Q_2248 e8H_2248 := by
  decide +kernel
theorem e8ca_2248 : e8cert.CheckAt ⟨2248, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2248
def e8Ct_2249 : Fin 10 → Mat 10 := ![e8C_3617, e8C_3624, e8C_2722, e8C_2511, e8C_2366, e8C_2256, e8C_2224, e8C_2254, e8C_3613, e8C_1296]
def e8Kt_2249 : Fin 10 → Fin 10 → ℕ := ![e8K_3617, e8K_3624, e8K_2722, e8K_2511, e8K_2366, e8K_2256, e8K_2224, e8K_2254, e8K_3613, e8K_1296]
theorem e8ok_2249 : CheckData e8C_2249 e8K_2249 e8P_2249 e8G_2249 e8Ct_2249 e8Kt_2249 e8Q_2249 e8H_2249 := by
  decide +kernel
theorem e8ca_2249 : e8cert.CheckAt ⟨2249, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2249

theorem e8chunk44 : ∀ (i : ℕ) (h : i < 5739), 2200 ≤ i → i < 2250 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2200, e8ca_2201, e8ca_2202, e8ca_2203, e8ca_2204, e8ca_2205, e8ca_2206, e8ca_2207, e8ca_2208, e8ca_2209, e8ca_2210, e8ca_2211, e8ca_2212, e8ca_2213, e8ca_2214, e8ca_2215, e8ca_2216, e8ca_2217, e8ca_2218, e8ca_2219, e8ca_2220, e8ca_2221, e8ca_2222, e8ca_2223, e8ca_2224, e8ca_2225, e8ca_2226, e8ca_2227, e8ca_2228, e8ca_2229, e8ca_2230, e8ca_2231, e8ca_2232, e8ca_2233, e8ca_2234, e8ca_2235, e8ca_2236, e8ca_2237, e8ca_2238, e8ca_2239, e8ca_2240, e8ca_2241, e8ca_2242, e8ca_2243, e8ca_2244, e8ca_2245, e8ca_2246, e8ca_2247, e8ca_2248, e8ca_2249]

end QuiverMutation.COQ3
