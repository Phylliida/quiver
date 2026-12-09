import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2300–2349 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2300 : Fin 10 → Mat 10 := ![e8C_1324, e8C_3733, e8C_3731, e8C_1321, e8C_1718, e8C_1491, e8C_3734, e8C_3693, e8C_3715, e8C_2502]
def e8Kt_2300 : Fin 10 → Fin 10 → ℕ := ![e8K_1324, e8K_3733, e8K_3731, e8K_1321, e8K_1718, e8K_1491, e8K_3734, e8K_3693, e8K_3715, e8K_2502]
theorem e8ok_2300 : CheckData e8C_2300 e8K_2300 e8P_2300 e8G_2300 e8Ct_2300 e8Kt_2300 e8Q_2300 e8H_2300 := by
  decide +kernel
theorem e8ca_2300 : e8cert.CheckAt ⟨2300, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2300
def e8Ct_2301 : Fin 10 → Mat 10 := ![e8C_1325, e8C_3729, e8C_3735, e8C_3736, e8C_1719, e8C_2267, e8C_1321, e8C_3737, e8C_3716, e8C_3563]
def e8Kt_2301 : Fin 10 → Fin 10 → ℕ := ![e8K_1325, e8K_3729, e8K_3735, e8K_3736, e8K_1719, e8K_2267, e8K_1321, e8K_3737, e8K_3716, e8K_3563]
theorem e8ok_2301 : CheckData e8C_2301 e8K_2301 e8P_2301 e8G_2301 e8Ct_2301 e8Kt_2301 e8Q_2301 e8H_2301 := by
  decide +kernel
theorem e8ca_2301 : e8cert.CheckAt ⟨2301, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2301
def e8Ct_2302 : Fin 10 → Mat 10 := ![e8C_3727, e8C_1323, e8C_1322, e8C_3738, e8C_2776, e8C_1545, e8C_3739, e8C_3695, e8C_3717, e8C_2717]
def e8Kt_2302 : Fin 10 → Fin 10 → ℕ := ![e8K_3727, e8K_1323, e8K_1322, e8K_3738, e8K_2776, e8K_1545, e8K_3739, e8K_3695, e8K_3717, e8K_2717]
theorem e8ok_2302 : CheckData e8C_2302 e8K_2302 e8P_2302 e8G_2302 e8Ct_2302 e8Kt_2302 e8Q_2302 e8H_2302 := by
  decide +kernel
theorem e8ca_2302 : e8cert.CheckAt ⟨2302, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2302
def e8Ct_2303 : Fin 10 → Mat 10 := ![e8C_3728, e8C_2307, e8C_3738, e8C_1322, e8C_3017, e8C_2046, e8C_3740, e8C_3696, e8C_3718, e8C_3269]
def e8Kt_2303 : Fin 10 → Fin 10 → ℕ := ![e8K_3728, e8K_2307, e8K_3738, e8K_1322, e8K_3017, e8K_2046, e8K_3740, e8K_3696, e8K_3718, e8K_3269]
theorem e8ok_2303 : CheckData e8C_2303 e8K_2303 e8P_2303 e8G_2303 e8Ct_2303 e8Kt_2303 e8Q_2303 e8H_2303 := by
  decide +kernel
theorem e8ca_2303 : e8cert.CheckAt ⟨2303, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2303
def e8Ct_2304 : Fin 10 → Mat 10 := ![e8C_3729, e8C_1325, e8C_3741, e8C_3742, e8C_3014, e8C_2268, e8C_1322, e8C_2599, e8C_3719, e8C_3182]
def e8Kt_2304 : Fin 10 → Fin 10 → ℕ := ![e8K_3729, e8K_1325, e8K_3741, e8K_3742, e8K_3014, e8K_2268, e8K_1322, e8K_2599, e8K_3719, e8K_3182]
theorem e8ok_2304 : CheckData e8C_2304 e8K_2304 e8P_2304 e8G_2304 e8Ct_2304 e8Kt_2304 e8Q_2304 e8H_2304 := by
  decide +kernel
theorem e8ca_2304 : e8cert.CheckAt ⟨2304, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2304
def e8Ct_2305 : Fin 10 → Mat 10 := ![e8C_3731, e8C_3743, e8C_1324, e8C_1323, e8C_2136, e8C_2598, e8C_3744, e8C_3698, e8C_3720, e8C_1431]
def e8Kt_2305 : Fin 10 → Fin 10 → ℕ := ![e8K_3731, e8K_3743, e8K_1324, e8K_1323, e8K_2136, e8K_2598, e8K_3744, e8K_3698, e8K_3720, e8K_1431]
theorem e8ok_2305 : CheckData e8C_2305 e8K_2305 e8P_2305 e8G_2305 e8Ct_2305 e8Kt_2305 e8Q_2305 e8H_2305 := by
  decide +kernel
theorem e8ca_2305 : e8cert.CheckAt ⟨2305, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2305
def e8Ct_2306 : Fin 10 → Mat 10 := ![e8C_3732, e8C_3739, e8C_2309, e8C_3745, e8C_2133, e8C_1549, e8C_1323, e8C_3746, e8C_3721, e8C_1596]
def e8Kt_2306 : Fin 10 → Fin 10 → ℕ := ![e8K_3732, e8K_3739, e8K_2309, e8K_3745, e8K_2133, e8K_1549, e8K_1323, e8K_3746, e8K_3721, e8K_1596]
theorem e8ok_2306 : CheckData e8C_2306 e8K_2306 e8P_2306 e8G_2306 e8Ct_2306 e8Kt_2306 e8Q_2306 e8H_2306 := by
  decide +kernel
theorem e8ca_2306 : e8cert.CheckAt ⟨2306, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2306
def e8Ct_2307 : Fin 10 → Mat 10 := ![e8C_3733, e8C_1324, e8C_3743, e8C_2303, e8C_3440, e8C_2589, e8C_3747, e8C_3700, e8C_3722, e8C_2496]
def e8Kt_2307 : Fin 10 → Fin 10 → ℕ := ![e8K_3733, e8K_1324, e8K_3743, e8K_2303, e8K_3440, e8K_2589, e8K_3747, e8K_3700, e8K_3722, e8K_2496]
theorem e8ok_2307 : CheckData e8C_2307 e8K_2307 e8P_2307 e8G_2307 e8Ct_2307 e8Kt_2307 e8Q_2307 e8H_2307 := by
  decide +kernel
theorem e8ca_2307 : e8cert.CheckAt ⟨2307, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2307
def e8Ct_2308 : Fin 10 → Mat 10 := ![e8C_3734, e8C_3747, e8C_3742, e8C_2310, e8C_2147, e8C_1494, e8C_1324, e8C_3748, e8C_3723, e8C_1432]
def e8Kt_2308 : Fin 10 → Fin 10 → ℕ := ![e8K_3734, e8K_3747, e8K_3742, e8K_2310, e8K_2147, e8K_1494, e8K_1324, e8K_3748, e8K_3723, e8K_1432]
theorem e8ok_2308 : CheckData e8C_2308 e8K_2308 e8P_2308 e8G_2308 e8Ct_2308 e8Kt_2308 e8Q_2308 e8H_2308 := by
  decide +kernel
theorem e8ca_2308 : e8cert.CheckAt ⟨2308, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2308
def e8Ct_2309 : Fin 10 → Mat 10 := ![e8C_3735, e8C_3741, e8C_1325, e8C_3749, e8C_2137, e8C_2269, e8C_2306, e8C_3750, e8C_3724, e8C_2245]
def e8Kt_2309 : Fin 10 → Fin 10 → ℕ := ![e8K_3735, e8K_3741, e8K_1325, e8K_3749, e8K_2137, e8K_2269, e8K_2306, e8K_3750, e8K_3724, e8K_2245]
theorem e8ok_2309 : CheckData e8C_2309 e8K_2309 e8P_2309 e8G_2309 e8Ct_2309 e8Kt_2309 e8Q_2309 e8H_2309 := by
  decide +kernel
theorem e8ca_2309 : e8cert.CheckAt ⟨2309, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2309
def e8Ct_2310 : Fin 10 → Mat 10 := ![e8C_3736, e8C_3751, e8C_3749, e8C_1325, e8C_2140, e8C_2270, e8C_2308, e8C_3752, e8C_3725, e8C_2246]
def e8Kt_2310 : Fin 10 → Fin 10 → ℕ := ![e8K_3736, e8K_3751, e8K_3749, e8K_1325, e8K_2140, e8K_2270, e8K_2308, e8K_3752, e8K_3725, e8K_2246]
theorem e8ok_2310 : CheckData e8C_2310 e8K_2310 e8P_2310 e8G_2310 e8Ct_2310 e8Kt_2310 e8Q_2310 e8H_2310 := by
  decide +kernel
theorem e8ca_2310 : e8cert.CheckAt ⟨2310, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2310
def e8Ct_2311 : Fin 10 → Mat 10 := ![e8C_3737, e8C_2599, e8C_3753, e8C_3754, e8C_2138, e8C_2271, e8C_2287, e8C_1325, e8C_3755, e8C_2247]
def e8Kt_2311 : Fin 10 → Fin 10 → ℕ := ![e8K_3737, e8K_2599, e8K_3753, e8K_3754, e8K_2138, e8K_2271, e8K_2287, e8K_1325, e8K_3755, e8K_2247]
theorem e8ok_2311 : CheckData e8C_2311 e8K_2311 e8P_2311 e8G_2311 e8Ct_2311 e8Kt_2311 e8Q_2311 e8H_2311 := by
  decide +kernel
theorem e8ca_2311 : e8cert.CheckAt ⟨2311, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2311
def e8Ct_2312 : Fin 10 → Mat 10 := ![e8C_1330, e8C_3187, e8C_2703, e8C_2478, e8C_3462, e8C_3409, e8C_2315, e8C_1326, e8C_3756, e8C_3757]
def e8Kt_2312 : Fin 10 → Fin 10 → ℕ := ![e8K_1330, e8K_3187, e8K_2703, e8K_2478, e8K_3462, e8K_3409, e8K_2315, e8K_1326, e8K_3756, e8K_3757]
theorem e8ok_2312 : CheckData e8C_2312 e8K_2312 e8P_2312 e8G_2312 e8Ct_2312 e8Kt_2312 e8Q_2312 e8H_2312 := by
  decide +kernel
theorem e8ca_2312 : e8cert.CheckAt ⟨2312, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2312
def e8Ct_2313 : Fin 10 → Mat 10 := ![e8C_1331, e8C_3188, e8C_2727, e8C_2517, e8C_3463, e8C_3410, e8C_1328, e8C_3758, e8C_1326, e8C_3759]
def e8Kt_2313 : Fin 10 → Fin 10 → ℕ := ![e8K_1331, e8K_3188, e8K_2727, e8K_2517, e8K_3463, e8K_3410, e8K_1328, e8K_3758, e8K_1326, e8K_3759]
theorem e8ok_2313 : CheckData e8C_2313 e8K_2313 e8P_2313 e8G_2313 e8Ct_2313 e8Kt_2313 e8Q_2313 e8H_2313 := by
  decide +kernel
theorem e8ca_2313 : e8cert.CheckAt ⟨2313, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2313
def e8Ct_2314 : Fin 10 → Mat 10 := ![e8C_2326, e8C_3760, e8C_2731, e8C_2608, e8C_3761, e8C_3411, e8C_2321, e8C_3762, e8C_3759, e8C_1326]
def e8Kt_2314 : Fin 10 → Fin 10 → ℕ := ![e8K_2326, e8K_3760, e8K_2731, e8K_2608, e8K_3761, e8K_3411, e8K_2321, e8K_3762, e8K_3759, e8K_1326]
theorem e8ok_2314 : CheckData e8C_2314 e8K_2314 e8P_2314 e8G_2314 e8Ct_2314 e8Kt_2314 e8Q_2314 e8H_2314 := by
  decide +kernel
theorem e8ca_2314 : e8cert.CheckAt ⟨2314, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2314
def e8Ct_2315 : Fin 10 → Mat 10 := ![e8C_1333, e8C_3190, e8C_2732, e8C_2609, e8C_3472, e8C_3412, e8C_1327, e8C_2312, e8C_3763, e8C_3764]
def e8Kt_2315 : Fin 10 → Fin 10 → ℕ := ![e8K_1333, e8K_3190, e8K_2732, e8K_2609, e8K_3472, e8K_3412, e8K_1327, e8K_2312, e8K_3763, e8K_3764]
theorem e8ok_2315 : CheckData e8C_2315 e8K_2315 e8P_2315 e8G_2315 e8Ct_2315 e8Kt_2315 e8Q_2315 e8H_2315 := by
  decide +kernel
theorem e8ca_2315 : e8cert.CheckAt ⟨2315, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2315
def e8Ct_2316 : Fin 10 → Mat 10 := ![e8C_1334, e8C_3191, e8C_2733, e8C_2610, e8C_2164, e8C_3413, e8C_3765, e8C_2318, e8C_1327, e8C_3766]
def e8Kt_2316 : Fin 10 → Fin 10 → ℕ := ![e8K_1334, e8K_3191, e8K_2733, e8K_2610, e8K_2164, e8K_3413, e8K_3765, e8K_2318, e8K_1327, e8K_3766]
theorem e8ok_2316 : CheckData e8C_2316 e8K_2316 e8P_2316 e8G_2316 e8Ct_2316 e8Kt_2316 e8Q_2316 e8H_2316 := by
  decide +kernel
theorem e8ca_2316 : e8cert.CheckAt ⟨2316, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2316
def e8Ct_2317 : Fin 10 → Mat 10 := ![e8C_2333, e8C_3767, e8C_2360, e8C_2611, e8C_1722, e8C_3414, e8C_3768, e8C_1329, e8C_3766, e8C_1327]
def e8Kt_2317 : Fin 10 → Fin 10 → ℕ := ![e8K_2333, e8K_3767, e8K_2360, e8K_2611, e8K_1722, e8K_3414, e8K_3768, e8K_1329, e8K_3766, e8K_1327]
theorem e8ok_2317 : CheckData e8C_2317 e8K_2317 e8P_2317 e8G_2317 e8Ct_2317 e8Kt_2317 e8Q_2317 e8H_2317 := by
  decide +kernel
theorem e8ca_2317 : e8cert.CheckAt ⟨2317, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2317
def e8Ct_2318 : Fin 10 → Mat 10 := ![e8C_1336, e8C_3193, e8C_2734, e8C_2612, e8C_2165, e8C_3415, e8C_2758, e8C_1328, e8C_2316, e8C_3769]
def e8Kt_2318 : Fin 10 → Fin 10 → ℕ := ![e8K_1336, e8K_3193, e8K_2734, e8K_2612, e8K_2165, e8K_3415, e8K_2758, e8K_1328, e8K_2316, e8K_3769]
theorem e8ok_2318 : CheckData e8C_2318 e8K_2318 e8P_2318 e8G_2318 e8Ct_2318 e8Kt_2318 e8Q_2318 e8H_2318 := by
  decide +kernel
theorem e8ca_2318 : e8cert.CheckAt ⟨2318, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2318
def e8Ct_2319 : Fin 10 → Mat 10 := ![e8C_2337, e8C_3770, e8C_2375, e8C_2613, e8C_1723, e8C_3416, e8C_3771, e8C_3769, e8C_1329, e8C_1328]
def e8Kt_2319 : Fin 10 → Fin 10 → ℕ := ![e8K_2337, e8K_3770, e8K_2375, e8K_2613, e8K_1723, e8K_3416, e8K_3771, e8K_3769, e8K_1329, e8K_1328]
theorem e8ok_2319 : CheckData e8C_2319 e8K_2319 e8P_2319 e8G_2319 e8Ct_2319 e8Kt_2319 e8Q_2319 e8H_2319 := by
  decide +kernel
theorem e8ca_2319 : e8cert.CheckAt ⟨2319, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2319
def e8Ct_2320 : Fin 10 → Mat 10 := ![e8C_3195, e8C_1329, e8C_3372, e8C_2614, e8C_1720, e8C_3417, e8C_3772, e8C_3767, e8C_3770, e8C_1991]
def e8Kt_2320 : Fin 10 → Fin 10 → ℕ := ![e8K_3195, e8K_1329, e8K_3372, e8K_2614, e8K_1720, e8K_3417, e8K_3772, e8K_3767, e8K_3770, e8K_1991]
theorem e8ok_2320 : CheckData e8C_2320 e8K_2320 e8P_2320 e8G_2320 e8Ct_2320 e8Kt_2320 e8Q_2320 e8H_2320 := by
  decide +kernel
theorem e8ca_2320 : e8cert.CheckAt ⟨2320, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2320
def e8Ct_2321 : Fin 10 → Mat 10 := ![e8C_3773, e8C_3772, e8C_2637, e8C_2615, e8C_2861, e8C_3418, e8C_1329, e8C_3774, e8C_3771, e8C_2314]
def e8Kt_2321 : Fin 10 → Fin 10 → ℕ := ![e8K_3773, e8K_3772, e8K_2637, e8K_2615, e8K_2861, e8K_3418, e8K_1329, e8K_3774, e8K_3771, e8K_2314]
theorem e8ok_2321 : CheckData e8C_2321 e8K_2321 e8P_2321 e8G_2321 e8Ct_2321 e8Kt_2321 e8Q_2321 e8H_2321 := by
  decide +kernel
theorem e8ca_2321 : e8cert.CheckAt ⟨2321, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2321
def e8Ct_2322 : Fin 10 → Mat 10 := ![e8C_3756, e8C_3197, e8C_1616, e8C_1507, e8C_2349, e8C_2223, e8C_2329, e8C_2324, e8C_1330, e8C_3775]
def e8Kt_2322 : Fin 10 → Fin 10 → ℕ := ![e8K_3756, e8K_3197, e8K_1616, e8K_1507, e8K_2349, e8K_2223, e8K_2329, e8K_2324, e8K_1330, e8K_3775]
theorem e8ok_2322 : CheckData e8C_2322 e8K_2322 e8P_2322 e8G_2322 e8Ct_2322 e8Kt_2322 e8Q_2322 e8H_2322 := by
  decide +kernel
theorem e8ca_2322 : e8cert.CheckAt ⟨2322, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2322
def e8Ct_2323 : Fin 10 → Mat 10 := ![e8C_3776, e8C_3777, e8C_2735, e8C_2617, e8C_2350, e8C_2224, e8C_2330, e8C_2328, e8C_3778, e8C_1330]
def e8Kt_2323 : Fin 10 → Fin 10 → ℕ := ![e8K_3776, e8K_3777, e8K_2735, e8K_2617, e8K_2350, e8K_2224, e8K_2330, e8K_2328, e8K_3778, e8K_1330]
theorem e8ok_2323 : CheckData e8C_2323 e8K_2323 e8P_2323 e8G_2323 e8Ct_2323 e8Kt_2323 e8Q_2323 e8H_2323 := by
  decide +kernel
theorem e8ca_2323 : e8cert.CheckAt ⟨2323, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2323
def e8Ct_2324 : Fin 10 → Mat 10 := ![e8C_3758, e8C_3199, e8C_1618, e8C_1509, e8C_2351, e8C_2225, e8C_1654, e8C_1331, e8C_2322, e8C_3779]
def e8Kt_2324 : Fin 10 → Fin 10 → ℕ := ![e8K_3758, e8K_3199, e8K_1618, e8K_1509, e8K_2351, e8K_2225, e8K_1654, e8K_1331, e8K_2322, e8K_3779]
theorem e8ok_2324 : CheckData e8C_2324 e8K_2324 e8P_2324 e8G_2324 e8Ct_2324 e8Kt_2324 e8Q_2324 e8H_2324 := by
  decide +kernel
theorem e8ca_2324 : e8cert.CheckAt ⟨2324, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2324
def e8Ct_2325 : Fin 10 → Mat 10 := ![e8C_3780, e8C_3781, e8C_2736, e8C_2619, e8C_2352, e8C_2226, e8C_2339, e8C_3782, e8C_1332, e8C_1331]
def e8Kt_2325 : Fin 10 → Fin 10 → ℕ := ![e8K_3780, e8K_3781, e8K_2736, e8K_2619, e8K_2352, e8K_2226, e8K_2339, e8K_3782, e8K_1332, e8K_1331]
theorem e8ok_2325 : CheckData e8C_2325 e8K_2325 e8P_2325 e8G_2325 e8Ct_2325 e8Kt_2325 e8Q_2325 e8H_2325 := by
  decide +kernel
theorem e8ca_2325 : e8cert.CheckAt ⟨2325, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2325
def e8Ct_2326 : Fin 10 → Mat 10 := ![e8C_1332, e8C_3783, e8C_2737, e8C_2622, e8C_3784, e8C_3575, e8C_3773, e8C_3785, e8C_3780, e8C_2314]
def e8Kt_2326 : Fin 10 → Fin 10 → ℕ := ![e8K_1332, e8K_3783, e8K_2737, e8K_2622, e8K_3784, e8K_3575, e8K_3773, e8K_3785, e8K_3780, e8K_2314]
theorem e8ok_2326 : CheckData e8C_2326 e8K_2326 e8P_2326 e8G_2326 e8Ct_2326 e8Kt_2326 e8Q_2326 e8H_2326 := by
  decide +kernel
theorem e8ca_2326 : e8cert.CheckAt ⟨2326, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2326
def e8Ct_2327 : Fin 10 → Mat 10 := ![e8C_3783, e8C_1332, e8C_2738, e8C_3390, e8C_2354, e8C_2228, e8C_3213, e8C_3471, e8C_3781, e8C_1994]
def e8Kt_2327 : Fin 10 → Fin 10 → ℕ := ![e8K_3783, e8K_1332, e8K_2738, e8K_3390, e8K_2354, e8K_2228, e8K_3213, e8K_3471, e8K_3781, e8K_1994]
theorem e8ok_2327 : CheckData e8C_2327 e8K_2327 e8P_2327 e8G_2327 e8Ct_2327 e8Kt_2327 e8Q_2327 e8H_2327 := by
  decide +kernel
theorem e8ca_2327 : e8cert.CheckAt ⟨2327, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2327
def e8Ct_2328 : Fin 10 → Mat 10 := ![e8C_3785, e8C_3471, e8C_3786, e8C_3787, e8C_2355, e8C_2229, e8C_2345, e8C_1332, e8C_3470, e8C_2323]
def e8Kt_2328 : Fin 10 → Fin 10 → ℕ := ![e8K_3785, e8K_3471, e8K_3786, e8K_3787, e8K_2355, e8K_2229, e8K_2345, e8K_1332, e8K_3470, e8K_2323]
theorem e8ok_2328 : CheckData e8C_2328 e8K_2328 e8P_2328 e8G_2328 e8Ct_2328 e8Kt_2328 e8Q_2328 e8H_2328 := by
  decide +kernel
theorem e8ca_2328 : e8cert.CheckAt ⟨2328, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2328
def e8Ct_2329 : Fin 10 → Mat 10 := ![e8C_3763, e8C_3203, e8C_1622, e8C_1514, e8C_1664, e8C_2230, e8C_2331, e8C_2322, e8C_1333, e8C_3788]
def e8Kt_2329 : Fin 10 → Fin 10 → ℕ := ![e8K_3763, e8K_3203, e8K_1622, e8K_1514, e8K_1664, e8K_2230, e8K_2331, e8K_2322, e8K_1333, e8K_3788]
theorem e8ok_2329 : CheckData e8C_2329 e8K_2329 e8P_2329 e8G_2329 e8Ct_2329 e8Kt_2329 e8Q_2329 e8H_2329 := by
  decide +kernel
theorem e8ca_2329 : e8cert.CheckAt ⟨2329, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2329
def e8Ct_2330 : Fin 10 → Mat 10 := ![e8C_3789, e8C_3790, e8C_2732, e8C_2609, e8C_2361, e8C_2231, e8C_2335, e8C_2323, e8C_3791, e8C_1333]
def e8Kt_2330 : Fin 10 → Fin 10 → ℕ := ![e8K_3789, e8K_3790, e8K_2732, e8K_2609, e8K_2361, e8K_2231, e8K_2335, e8K_2323, e8K_3791, e8K_1333]
theorem e8ok_2330 : CheckData e8C_2330 e8K_2330 e8P_2330 e8G_2330 e8Ct_2330 e8Kt_2330 e8Q_2330 e8H_2330 := by
  decide +kernel
theorem e8ca_2330 : e8cert.CheckAt ⟨2330, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2330
def e8Ct_2331 : Fin 10 → Mat 10 := ![e8C_3765, e8C_3205, e8C_1623, e8C_1515, e8C_1656, e8C_2232, e8C_1334, e8C_1654, e8C_2329, e8C_3792]
def e8Kt_2331 : Fin 10 → Fin 10 → ℕ := ![e8K_3765, e8K_3205, e8K_1623, e8K_1515, e8K_1656, e8K_2232, e8K_1334, e8K_1654, e8K_2329, e8K_3792]
theorem e8ok_2331 : CheckData e8C_2331 e8K_2331 e8P_2331 e8G_2331 e8Ct_2331 e8Kt_2331 e8Q_2331 e8H_2331 := by
  decide +kernel
theorem e8ca_2331 : e8cert.CheckAt ⟨2331, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2331
def e8Ct_2332 : Fin 10 → Mat 10 := ![e8C_3793, e8C_3794, e8C_2733, e8C_2625, e8C_2164, e8C_2233, e8C_3795, e8C_2336, e8C_1335, e8C_1334]
def e8Kt_2332 : Fin 10 → Fin 10 → ℕ := ![e8K_3793, e8K_3794, e8K_2733, e8K_2625, e8K_2164, e8K_2233, e8K_3795, e8K_2336, e8K_1335, e8K_1334]
theorem e8ok_2332 : CheckData e8C_2332 e8K_2332 e8P_2332 e8G_2332 e8Ct_2332 e8Kt_2332 e8Q_2332 e8H_2332 := by
  decide +kernel
theorem e8ca_2332 : e8cert.CheckAt ⟨2332, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2332
def e8Ct_2333 : Fin 10 → Mat 10 := ![e8C_1335, e8C_3796, e8C_2361, e8C_2627, e8C_1729, e8C_3590, e8C_3797, e8C_1338, e8C_3793, e8C_2317]
def e8Kt_2333 : Fin 10 → Fin 10 → ℕ := ![e8K_1335, e8K_3796, e8K_2361, e8K_2627, e8K_1729, e8K_3590, e8K_3797, e8K_1338, e8K_3793, e8K_2317]
theorem e8ok_2333 : CheckData e8C_2333 e8K_2333 e8P_2333 e8G_2333 e8Ct_2333 e8Kt_2333 e8Q_2333 e8H_2333 := by
  decide +kernel
theorem e8ca_2333 : e8cert.CheckAt ⟨2333, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2333
def e8Ct_2334 : Fin 10 → Mat 10 := ![e8C_3796, e8C_1335, e8C_2729, e8C_3377, e8C_3051, e8C_2235, e8C_3798, e8C_1339, e8C_3794, e8C_1997]
def e8Kt_2334 : Fin 10 → Fin 10 → ℕ := ![e8K_3796, e8K_1335, e8K_2729, e8K_3377, e8K_3051, e8K_2235, e8K_3798, e8K_1339, e8K_3794, e8K_1997]
theorem e8ok_2334 : CheckData e8C_2334 e8K_2334 e8P_2334 e8G_2334 e8Ct_2334 e8Kt_2334 e8Q_2334 e8H_2334 := by
  decide +kernel
theorem e8ca_2334 : e8cert.CheckAt ⟨2334, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2334
def e8Ct_2335 : Fin 10 → Mat 10 := ![e8C_3797, e8C_3798, e8C_3799, e8C_3800, e8C_2163, e8C_2236, e8C_1335, e8C_2345, e8C_3801, e8C_2330]
def e8Kt_2335 : Fin 10 → Fin 10 → ℕ := ![e8K_3797, e8K_3798, e8K_3799, e8K_3800, e8K_2163, e8K_2236, e8K_1335, e8K_2345, e8K_3801, e8K_2330]
theorem e8ok_2335 : CheckData e8C_2335 e8K_2335 e8P_2335 e8G_2335 e8Ct_2335 e8Kt_2335 e8Q_2335 e8H_2335 := by
  decide +kernel
theorem e8ca_2335 : e8cert.CheckAt ⟨2335, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2335
def e8Ct_2336 : Fin 10 → Mat 10 := ![e8C_3802, e8C_3803, e8C_2734, e8C_2629, e8C_2165, e8C_2237, e8C_3804, e8C_1337, e8C_2332, e8C_1336]
def e8Kt_2336 : Fin 10 → Fin 10 → ℕ := ![e8K_3802, e8K_3803, e8K_2734, e8K_2629, e8K_2165, e8K_2237, e8K_3804, e8K_1337, e8K_2332, e8K_1336]
theorem e8ok_2336 : CheckData e8C_2336 e8K_2336 e8P_2336 e8G_2336 e8Ct_2336 e8Kt_2336 e8Q_2336 e8H_2336 := by
  decide +kernel
theorem e8ca_2336 : e8cert.CheckAt ⟨2336, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2336
def e8Ct_2337 : Fin 10 → Mat 10 := ![e8C_1337, e8C_3805, e8C_2376, e8C_2631, e8C_1731, e8C_3600, e8C_3806, e8C_3802, e8C_1338, e8C_2319]
def e8Kt_2337 : Fin 10 → Fin 10 → ℕ := ![e8K_1337, e8K_3805, e8K_2376, e8K_2631, e8K_1731, e8K_3600, e8K_3806, e8K_3802, e8K_1338, e8K_2319]
theorem e8ok_2337 : CheckData e8C_2337 e8K_2337 e8P_2337 e8G_2337 e8Ct_2337 e8Kt_2337 e8Q_2337 e8H_2337 := by
  decide +kernel
theorem e8ca_2337 : e8cert.CheckAt ⟨2337, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2337
def e8Ct_2338 : Fin 10 → Mat 10 := ![e8C_3805, e8C_1337, e8C_2730, e8C_3379, e8C_3052, e8C_2239, e8C_3807, e8C_3803, e8C_1339, e8C_1999]
def e8Kt_2338 : Fin 10 → Fin 10 → ℕ := ![e8K_3805, e8K_1337, e8K_2730, e8K_3379, e8K_3052, e8K_2239, e8K_3807, e8K_3803, e8K_1339, e8K_1999]
theorem e8ok_2338 : CheckData e8C_2338 e8K_2338 e8P_2338 e8G_2338 e8Ct_2338 e8Kt_2338 e8Q_2338 e8H_2338 := by
  decide +kernel
theorem e8ca_2338 : e8cert.CheckAt ⟨2338, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2338
def e8Ct_2339 : Fin 10 → Mat 10 := ![e8C_3806, e8C_3807, e8C_3808, e8C_3809, e8C_2161, e8C_2240, e8C_1337, e8C_3810, e8C_1340, e8C_2325]
def e8Kt_2339 : Fin 10 → Fin 10 → ℕ := ![e8K_3806, e8K_3807, e8K_3808, e8K_3809, e8K_2161, e8K_2240, e8K_1337, e8K_3810, e8K_1340, e8K_2325]
theorem e8ok_2339 : CheckData e8C_2339 e8K_2339 e8P_2339 e8G_2339 e8Ct_2339 e8Kt_2339 e8Q_2339 e8H_2339 := by
  decide +kernel
theorem e8ca_2339 : e8cert.CheckAt ⟨2339, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2339
def e8Ct_2340 : Fin 10 → Mat 10 := ![e8C_1339, e8C_1338, e8C_2605, e8C_3380, e8C_2000, e8C_3606, e8C_3811, e8C_3796, e8C_3805, e8C_3195]
def e8Kt_2340 : Fin 10 → Fin 10 → ℕ := ![e8K_1339, e8K_1338, e8K_2605, e8K_3380, e8K_2000, e8K_3606, e8K_3811, e8K_3796, e8K_3805, e8K_3195]
theorem e8ok_2340 : CheckData e8C_2340 e8K_2340 e8P_2340 e8G_2340 e8Ct_2340 e8Kt_2340 e8Q_2340 e8H_2340 := by
  decide +kernel
theorem e8ca_2340 : e8cert.CheckAt ⟨2340, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2340
def e8Ct_2341 : Fin 10 → Mat 10 := ![e8C_1340, e8C_3811, e8C_3671, e8C_3812, e8C_1732, e8C_3609, e8C_1338, e8C_3813, e8C_3806, e8C_3773]
def e8Kt_2341 : Fin 10 → Fin 10 → ℕ := ![e8K_1340, e8K_3811, e8K_3671, e8K_3812, e8K_1732, e8K_3609, e8K_1338, e8K_3813, e8K_3806, e8K_3773]
theorem e8ok_2341 : CheckData e8C_2341 e8K_2341 e8P_2341 e8G_2341 e8Ct_2341 e8Kt_2341 e8Q_2341 e8H_2341 := by
  decide +kernel
theorem e8ca_2341 : e8cert.CheckAt ⟨2341, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2341
def e8Ct_2342 : Fin 10 → Mat 10 := ![e8C_3811, e8C_1340, e8C_3569, e8C_3814, e8C_3050, e8C_2244, e8C_1339, e8C_3815, e8C_3807, e8C_3213]
def e8Kt_2342 : Fin 10 → Fin 10 → ℕ := ![e8K_3811, e8K_1340, e8K_3569, e8K_3814, e8K_3050, e8K_2244, e8K_1339, e8K_3815, e8K_3807, e8K_3213]
theorem e8ok_2342 : CheckData e8C_2342 e8K_2342 e8P_2342 e8G_2342 e8Ct_2342 e8Kt_2342 e8Q_2342 e8H_2342 := by
  decide +kernel
theorem e8ca_2342 : e8cert.CheckAt ⟨2342, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2342
def e8Ct_2343 : Fin 10 → Mat 10 := ![e8C_3671, e8C_3569, e8C_1340, e8C_3816, e8C_2159, e8C_2245, e8C_1610, e8C_3567, e8C_3808, e8C_1620]
def e8Kt_2343 : Fin 10 → Fin 10 → ℕ := ![e8K_3671, e8K_3569, e8K_1340, e8K_3816, e8K_2159, e8K_2245, e8K_1610, e8K_3567, e8K_3808, e8K_1620]
theorem e8ok_2343 : CheckData e8C_2343 e8K_2343 e8P_2343 e8G_2343 e8Ct_2343 e8Kt_2343 e8Q_2343 e8H_2343 := by
  decide +kernel
theorem e8ca_2343 : e8cert.CheckAt ⟨2343, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2343
def e8Ct_2344 : Fin 10 → Mat 10 := ![e8C_3812, e8C_3817, e8C_3816, e8C_1340, e8C_2162, e8C_2246, e8C_1528, e8C_3818, e8C_3809, e8C_1512]
def e8Kt_2344 : Fin 10 → Fin 10 → ℕ := ![e8K_3812, e8K_3817, e8K_3816, e8K_1340, e8K_2162, e8K_2246, e8K_1528, e8K_3818, e8K_3809, e8K_1512]
theorem e8ok_2344 : CheckData e8C_2344 e8K_2344 e8P_2344 e8G_2344 e8Ct_2344 e8Kt_2344 e8Q_2344 e8H_2344 := by
  decide +kernel
theorem e8ca_2344 : e8cert.CheckAt ⟨2344, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2344
def e8Ct_2345 : Fin 10 → Mat 10 := ![e8C_3813, e8C_3815, e8C_3819, e8C_3820, e8C_2160, e8C_2247, e8C_2335, e8C_1340, e8C_3821, e8C_2328]
def e8Kt_2345 : Fin 10 → Fin 10 → ℕ := ![e8K_3813, e8K_3815, e8K_3819, e8K_3820, e8K_2160, e8K_2247, e8K_2335, e8K_1340, e8K_3821, e8K_2328]
theorem e8ok_2345 : CheckData e8C_2345 e8K_2345 e8P_2345 e8G_2345 e8Ct_2345 e8Kt_2345 e8Q_2345 e8H_2345 := by
  decide +kernel
theorem e8ca_2345 : e8cert.CheckAt ⟨2345, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2345
def e8Ct_2346 : Fin 10 → Mat 10 := ![e8C_1342, e8C_3216, e8C_2723, e8C_2513, e8C_3477, e8C_2363, e8C_3462, e8C_1341, e8C_3822, e8C_3823]
def e8Kt_2346 : Fin 10 → Fin 10 → ℕ := ![e8K_1342, e8K_3216, e8K_2723, e8K_2513, e8K_3477, e8K_2363, e8K_3462, e8K_1341, e8K_3822, e8K_3823]
theorem e8ok_2346 : CheckData e8C_2346 e8K_2346 e8P_2346 e8G_2346 e8Ct_2346 e8Kt_2346 e8Q_2346 e8H_2346 := by
  decide +kernel
theorem e8ca_2346 : e8cert.CheckAt ⟨2346, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2346
def e8Ct_2347 : Fin 10 → Mat 10 := ![e8C_1343, e8C_3217, e8C_2741, e8C_2640, e8C_2167, e8C_2364, e8C_3463, e8C_3824, e8C_1341, e8C_3825]
def e8Kt_2347 : Fin 10 → Fin 10 → ℕ := ![e8K_1343, e8K_3217, e8K_2741, e8K_2640, e8K_2167, e8K_2364, e8K_3463, e8K_3824, e8K_1341, e8K_3825]
theorem e8ok_2347 : CheckData e8C_2347 e8K_2347 e8P_2347 e8G_2347 e8Ct_2347 e8Kt_2347 e8Q_2347 e8H_2347 := by
  decide +kernel
theorem e8ca_2347 : e8cert.CheckAt ⟨2347, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2347
def e8Ct_2348 : Fin 10 → Mat 10 := ![e8C_2353, e8C_3826, e8C_2364, e8C_2641, e8C_1733, e8C_2365, e8C_3464, e8C_3827, e8C_3825, e8C_1341]
def e8Kt_2348 : Fin 10 → Fin 10 → ℕ := ![e8K_2353, e8K_3826, e8K_2364, e8K_2641, e8K_1733, e8K_2365, e8K_3464, e8K_3827, e8K_3825, e8K_1341]
theorem e8ok_2348 : CheckData e8C_2348 e8K_2348 e8P_2348 e8G_2348 e8Ct_2348 e8Kt_2348 e8Q_2348 e8H_2348 := by
  decide +kernel
theorem e8ca_2348 : e8cert.CheckAt ⟨2348, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2348
def e8Ct_2349 : Fin 10 → Mat 10 := ![e8C_3822, e8C_3219, e8C_1626, e8C_1532, e8C_2357, e8C_1662, e8C_2322, e8C_2351, e8C_1342, e8C_3828]
def e8Kt_2349 : Fin 10 → Fin 10 → ℕ := ![e8K_3822, e8K_3219, e8K_1626, e8K_1532, e8K_2357, e8K_1662, e8K_2322, e8K_2351, e8K_1342, e8K_3828]
theorem e8ok_2349 : CheckData e8C_2349 e8K_2349 e8P_2349 e8G_2349 e8Ct_2349 e8Kt_2349 e8Q_2349 e8H_2349 := by
  decide +kernel
theorem e8ca_2349 : e8cert.CheckAt ⟨2349, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2349

theorem e8chunk46 : ∀ (i : ℕ) (h : i < 5739), 2300 ≤ i → i < 2350 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2300, e8ca_2301, e8ca_2302, e8ca_2303, e8ca_2304, e8ca_2305, e8ca_2306, e8ca_2307, e8ca_2308, e8ca_2309, e8ca_2310, e8ca_2311, e8ca_2312, e8ca_2313, e8ca_2314, e8ca_2315, e8ca_2316, e8ca_2317, e8ca_2318, e8ca_2319, e8ca_2320, e8ca_2321, e8ca_2322, e8ca_2323, e8ca_2324, e8ca_2325, e8ca_2326, e8ca_2327, e8ca_2328, e8ca_2329, e8ca_2330, e8ca_2331, e8ca_2332, e8ca_2333, e8ca_2334, e8ca_2335, e8ca_2336, e8ca_2337, e8ca_2338, e8ca_2339, e8ca_2340, e8ca_2341, e8ca_2342, e8ca_2343, e8ca_2344, e8ca_2345, e8ca_2346, e8ca_2347, e8ca_2348, e8ca_2349]

end QuiverMutation.COQ3
