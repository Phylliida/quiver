import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2350–2399 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2350 : Fin 10 → Mat 10 := ![e8C_3829, e8C_3830, e8C_2742, e8C_2643, e8C_2358, e8C_2366, e8C_2323, e8C_2355, e8C_3831, e8C_1342]
def e8Kt_2350 : Fin 10 → Fin 10 → ℕ := ![e8K_3829, e8K_3830, e8K_2742, e8K_2643, e8K_2358, e8K_2366, e8K_2323, e8K_2355, e8K_3831, e8K_1342]
theorem e8ok_2350 : CheckData e8C_2350 e8K_2350 e8P_2350 e8G_2350 e8Ct_2350 e8Kt_2350 e8Q_2350 e8H_2350 := by
  decide +kernel
theorem e8ca_2350 : e8cert.CheckAt ⟨2350, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2350
def e8Ct_2351 : Fin 10 → Mat 10 := ![e8C_3824, e8C_3221, e8C_1628, e8C_1534, e8C_1655, e8C_1675, e8C_2324, e8C_1343, e8C_2349, e8C_3832]
def e8Kt_2351 : Fin 10 → Fin 10 → ℕ := ![e8K_3824, e8K_3221, e8K_1628, e8K_1534, e8K_1655, e8K_1675, e8K_2324, e8K_1343, e8K_2349, e8K_3832]
theorem e8ok_2351 : CheckData e8C_2351 e8K_2351 e8P_2351 e8G_2351 e8Ct_2351 e8Kt_2351 e8Q_2351 e8H_2351 := by
  decide +kernel
theorem e8ca_2351 : e8cert.CheckAt ⟨2351, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2351
def e8Ct_2352 : Fin 10 → Mat 10 := ![e8C_3833, e8C_3834, e8C_2741, e8C_2640, e8C_2167, e8C_2367, e8C_2325, e8C_3835, e8C_1344, e8C_1343]
def e8Kt_2352 : Fin 10 → Fin 10 → ℕ := ![e8K_3833, e8K_3834, e8K_2741, e8K_2640, e8K_2167, e8K_2367, e8K_2325, e8K_3835, e8K_1344, e8K_1343]
theorem e8ok_2352 : CheckData e8C_2352 e8K_2352 e8P_2352 e8G_2352 e8Ct_2352 e8Kt_2352 e8Q_2352 e8H_2352 := by
  decide +kernel
theorem e8ca_2352 : e8cert.CheckAt ⟨2352, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2352
def e8Ct_2353 : Fin 10 → Mat 10 := ![e8C_1344, e8C_3836, e8C_2367, e8C_2645, e8C_1736, e8C_2368, e8C_3784, e8C_3837, e8C_3833, e8C_2348]
def e8Kt_2353 : Fin 10 → Fin 10 → ℕ := ![e8K_1344, e8K_3836, e8K_2367, e8K_2645, e8K_1736, e8K_2368, e8K_3784, e8K_3837, e8K_3833, e8K_2348]
theorem e8ok_2353 : CheckData e8C_2353 e8K_2353 e8P_2353 e8G_2353 e8Ct_2353 e8Kt_2353 e8Q_2353 e8H_2353 := by
  decide +kernel
theorem e8ca_2353 : e8cert.CheckAt ⟨2353, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2353
def e8Ct_2354 : Fin 10 → Mat 10 := ![e8C_3836, e8C_1344, e8C_2740, e8C_3399, e8C_3060, e8C_2369, e8C_2327, e8C_3428, e8C_3834, e8C_2005]
def e8Kt_2354 : Fin 10 → Fin 10 → ℕ := ![e8K_3836, e8K_1344, e8K_2740, e8K_3399, e8K_3060, e8K_2369, e8K_2327, e8K_3428, e8K_3834, e8K_2005]
theorem e8ok_2354 : CheckData e8C_2354 e8K_2354 e8P_2354 e8G_2354 e8Ct_2354 e8Kt_2354 e8Q_2354 e8H_2354 := by
  decide +kernel
theorem e8ca_2354 : e8cert.CheckAt ⟨2354, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2354
def e8Ct_2355 : Fin 10 → Mat 10 := ![e8C_3837, e8C_3428, e8C_3838, e8C_3839, e8C_2166, e8C_2370, e8C_2328, e8C_1344, e8C_3427, e8C_2350]
def e8Kt_2355 : Fin 10 → Fin 10 → ℕ := ![e8K_3837, e8K_3428, e8K_3838, e8K_3839, e8K_2166, e8K_2370, e8K_2328, e8K_1344, e8K_3427, e8K_2350]
theorem e8ok_2355 : CheckData e8C_2355 e8K_2355 e8P_2355 e8G_2355 e8Ct_2355 e8Kt_2355 e8Q_2355 e8H_2355 := by
  decide +kernel
theorem e8ca_2355 : e8cert.CheckAt ⟨2355, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2355
def e8Ct_2356 : Fin 10 → Mat 10 := ![e8C_1345, e8C_3225, e8C_2733, e8C_2625, e8C_2168, e8C_2371, e8C_2360, e8C_3477, e8C_3840, e8C_3766]
def e8Kt_2356 : Fin 10 → Fin 10 → ℕ := ![e8K_1345, e8K_3225, e8K_2733, e8K_2625, e8K_2168, e8K_2371, e8K_2360, e8K_3477, e8K_3840, e8K_3766]
theorem e8ok_2356 : CheckData e8C_2356 e8K_2356 e8P_2356 e8G_2356 e8Ct_2356 e8Kt_2356 e8Q_2356 e8H_2356 := by
  decide +kernel
theorem e8ca_2356 : e8cert.CheckAt ⟨2356, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2356
def e8Ct_2357 : Fin 10 → Mat 10 := ![e8C_3840, e8C_3226, e8C_1629, e8C_1538, e8C_2359, e8C_2372, e8C_1664, e8C_2349, e8C_1345, e8C_3841]
def e8Kt_2357 : Fin 10 → Fin 10 → ℕ := ![e8K_3840, e8K_3226, e8K_1629, e8K_1538, e8K_2359, e8K_2372, e8K_1664, e8K_2349, e8K_1345, e8K_3841]
theorem e8ok_2357 : CheckData e8C_2357 e8K_2357 e8P_2357 e8G_2357 e8Ct_2357 e8Kt_2357 e8Q_2357 e8H_2357 := by
  decide +kernel
theorem e8ca_2357 : e8cert.CheckAt ⟨2357, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2357
def e8Ct_2358 : Fin 10 → Mat 10 := ![e8C_3793, e8C_3842, e8C_2733, e8C_2610, e8C_2168, e8C_2373, e8C_2361, e8C_2350, e8C_3843, e8C_1345]
def e8Kt_2358 : Fin 10 → Fin 10 → ℕ := ![e8K_3793, e8K_3842, e8K_2733, e8K_2610, e8K_2168, e8K_2373, e8K_2361, e8K_2350, e8K_3843, e8K_1345]
theorem e8ok_2358 : CheckData e8C_2358 e8K_2358 e8P_2358 e8G_2358 e8Ct_2358 e8Kt_2358 e8Q_2358 e8H_2358 := by
  decide +kernel
theorem e8ca_2358 : e8cert.CheckAt ⟨2358, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2358
def e8Ct_2359 : Fin 10 → Mat 10 := ![e8C_3844, e8C_3228, e8C_1630, e8C_1539, e8C_1346, e8C_2374, e8C_2362, e8C_1655, e8C_2357, e8C_3845]
def e8Kt_2359 : Fin 10 → Fin 10 → ℕ := ![e8K_3844, e8K_3228, e8K_1630, e8K_1539, e8K_1346, e8K_2374, e8K_2362, e8K_1655, e8K_2357, e8K_3845]
theorem e8ok_2359 : CheckData e8C_2359 e8K_2359 e8P_2359 e8G_2359 e8Ct_2359 e8Kt_2359 e8Q_2359 e8H_2359 := by
  decide +kernel
theorem e8ca_2359 : e8cert.CheckAt ⟨2359, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2359
def e8Ct_2360 : Fin 10 → Mat 10 := ![e8C_1348, e8C_3229, e8C_1611, e8C_1518, e8C_2171, e8C_1527, e8C_3472, e8C_2356, e8C_2484, e8C_2317]
def e8Kt_2360 : Fin 10 → Fin 10 → ℕ := ![e8K_1348, e8K_3229, e8K_1611, e8K_1518, e8K_2171, e8K_1527, e8K_3472, e8K_2356, e8K_2484, e8K_2317]
theorem e8ok_2360 : CheckData e8C_2360 e8K_2360 e8P_2360 e8G_2360 e8Ct_2360 e8Kt_2360 e8Q_2360 e8H_2360 := by
  decide +kernel
theorem e8ca_2360 : e8cert.CheckAt ⟨2360, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2360
def e8Ct_2361 : Fin 10 → Mat 10 := ![e8C_2333, e8C_3846, e8C_1611, e8C_1501, e8C_2171, e8C_1499, e8C_2330, e8C_2358, e8C_3847, e8C_1348]
def e8Kt_2361 : Fin 10 → Fin 10 → ℕ := ![e8K_2333, e8K_3846, e8K_1611, e8K_1501, e8K_2171, e8K_1499, e8K_2330, e8K_2358, e8K_3847, e8K_1348]
theorem e8ok_2361 : CheckData e8C_2361 e8K_2361 e8P_2361 e8G_2361 e8Ct_2361 e8Kt_2361 e8Q_2361 e8H_2361 := by
  decide +kernel
theorem e8ca_2361 : e8cert.CheckAt ⟨2361, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2361
def e8Ct_2362 : Fin 10 → Mat 10 := ![e8C_3848, e8C_3231, e8C_1631, e8C_1540, e8C_1349, e8C_1668, e8C_1656, e8C_2359, e8C_1664, e8C_3849]
def e8Kt_2362 : Fin 10 → Fin 10 → ℕ := ![e8K_3848, e8K_3231, e8K_1631, e8K_1540, e8K_1349, e8K_1668, e8K_1656, e8K_2359, e8K_1664, e8K_3849]
theorem e8ok_2362 : CheckData e8C_2362 e8K_2362 e8P_2362 e8G_2362 e8Ct_2362 e8Kt_2362 e8Q_2362 e8H_2362 := by
  decide +kernel
theorem e8ca_2362 : e8cert.CheckAt ⟨2362, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2362
def e8Ct_2363 : Fin 10 → Mat 10 := ![e8C_1353, e8C_3232, e8C_1603, e8C_1440, e8C_3487, e8C_3444, e8C_2346, e8C_1352, e8C_2475, e8C_3664]
def e8Kt_2363 : Fin 10 → Fin 10 → ℕ := ![e8K_1353, e8K_3232, e8K_1603, e8K_1440, e8K_3487, e8K_3444, e8K_2346, e8K_1352, e8K_2475, e8K_3664]
theorem e8ok_2363 : CheckData e8C_2363 e8K_2363 e8P_2363 e8G_2363 e8Ct_2363 e8Kt_2363 e8Q_2363 e8H_2363 := by
  decide +kernel
theorem e8ca_2363 : e8cert.CheckAt ⟨2363, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2363
def e8Ct_2364 : Fin 10 → Mat 10 := ![e8C_1354, e8C_3233, e8C_1624, e8C_1536, e8C_2176, e8C_3445, e8C_2347, e8C_2623, e8C_1352, e8C_2348]
def e8Kt_2364 : Fin 10 → Fin 10 → ℕ := ![e8K_1354, e8K_3233, e8K_1624, e8K_1536, e8K_2176, e8K_3445, e8K_2347, e8K_2623, e8K_1352, e8K_2348]
theorem e8ok_2364 : CheckData e8C_2364 e8K_2364 e8P_2364 e8G_2364 e8Ct_2364 e8Kt_2364 e8Q_2364 e8H_2364 := by
  decide +kernel
theorem e8ca_2364 : e8cert.CheckAt ⟨2364, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2364
def e8Ct_2365 : Fin 10 → Mat 10 := ![e8C_2368, e8C_3850, e8C_1352, e8C_1744, e8C_1744, e8C_3446, e8C_2348, e8C_3446, e8C_2348, e8C_1352]
def e8Kt_2365 : Fin 10 → Fin 10 → ℕ := ![e8K_2368, e8K_3850, e8K_1352, e8K_1744, e8K_1744, e8K_3446, e8K_2348, e8K_3446, e8K_2348, e8K_1352]
theorem e8ok_2365 : CheckData e8C_2365 e8K_2365 e8P_2365 e8G_2365 e8Ct_2365 e8Kt_2365 e8Q_2365 e8H_2365 := by
  decide +kernel
theorem e8ca_2365 : e8cert.CheckAt ⟨2365, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2365
def e8Ct_2366 : Fin 10 → Mat 10 := ![e8C_3851, e8C_3852, e8C_2694, e8C_2542, e8C_2373, e8C_2249, e8C_2350, e8C_2370, e8C_3853, e8C_1353]
def e8Kt_2366 : Fin 10 → Fin 10 → ℕ := ![e8K_3851, e8K_3852, e8K_2694, e8K_2542, e8K_2373, e8K_2249, e8K_2350, e8K_2370, e8K_3853, e8K_1353]
theorem e8ok_2366 : CheckData e8C_2366 e8K_2366 e8P_2366 e8G_2366 e8Ct_2366 e8Kt_2366 e8Q_2366 e8H_2366 := by
  decide +kernel
theorem e8ca_2366 : e8cert.CheckAt ⟨2366, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2366
def e8Ct_2367 : Fin 10 → Mat 10 := ![e8C_2353, e8C_3854, e8C_1624, e8C_1530, e8C_2176, e8C_2251, e8C_2352, e8C_3855, e8C_1355, e8C_1354]
def e8Kt_2367 : Fin 10 → Fin 10 → ℕ := ![e8K_2353, e8K_3854, e8K_1624, e8K_1530, e8K_2176, e8K_2251, e8K_2352, e8K_3855, e8K_1355, e8K_1354]
theorem e8ok_2367 : CheckData e8C_2367 e8K_2367 e8P_2367 e8G_2367 e8Ct_2367 e8Kt_2367 e8Q_2367 e8H_2367 := by
  decide +kernel
theorem e8ca_2367 : e8cert.CheckAt ⟨2367, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2367
def e8Ct_2368 : Fin 10 → Mat 10 := ![e8C_1355, e8C_3856, e8C_1355, e8C_1747, e8C_1747, e8C_3630, e8C_2353, e8C_3630, e8C_2353, e8C_2365]
def e8Kt_2368 : Fin 10 → Fin 10 → ℕ := ![e8K_1355, e8K_3856, e8K_1355, e8K_1747, e8K_1747, e8K_3630, e8K_2353, e8K_3630, e8K_2353, e8K_2365]
theorem e8ok_2368 : CheckData e8C_2368 e8K_2368 e8P_2368 e8G_2368 e8Ct_2368 e8Kt_2368 e8Q_2368 e8H_2368 := by
  decide +kernel
theorem e8ca_2368 : e8cert.CheckAt ⟨2368, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2368
def e8Ct_2369 : Fin 10 → Mat 10 := ![e8C_3856, e8C_1355, e8C_2743, e8C_3405, e8C_3070, e8C_2253, e8C_2354, e8C_3857, e8C_3854, e8C_2016]
def e8Kt_2369 : Fin 10 → Fin 10 → ℕ := ![e8K_3856, e8K_1355, e8K_2743, e8K_3405, e8K_3070, e8K_2253, e8K_2354, e8K_3857, e8K_3854, e8K_2016]
theorem e8ok_2369 : CheckData e8C_2369 e8K_2369 e8P_2369 e8G_2369 e8Ct_2369 e8Kt_2369 e8Q_2369 e8H_2369 := by
  decide +kernel
theorem e8ca_2369 : e8cert.CheckAt ⟨2369, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2369
def e8Ct_2370 : Fin 10 → Mat 10 := ![e8C_3630, e8C_3857, e8C_2724, e8C_2923, e8C_2175, e8C_2254, e8C_2355, e8C_1355, e8C_3858, e8C_2366]
def e8Kt_2370 : Fin 10 → Fin 10 → ℕ := ![e8K_3630, e8K_3857, e8K_2724, e8K_2923, e8K_2175, e8K_2254, e8K_2355, e8K_1355, e8K_3858, e8K_2366]
theorem e8ok_2370 : CheckData e8C_2370 e8K_2370 e8P_2370 e8G_2370 e8Ct_2370 e8Kt_2370 e8Q_2370 e8H_2370 := by
  decide +kernel
theorem e8ca_2370 : e8cert.CheckAt ⟨2370, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2370
def e8Ct_2371 : Fin 10 → Mat 10 := ![e8C_1356, e8C_3239, e8C_2734, e8C_2629, e8C_2177, e8C_2375, e8C_2356, e8C_3487, e8C_3859, e8C_3769]
def e8Kt_2371 : Fin 10 → Fin 10 → ℕ := ![e8K_1356, e8K_3239, e8K_2734, e8K_2629, e8K_2177, e8K_2375, e8K_2356, e8K_3487, e8K_3859, e8K_3769]
theorem e8ok_2371 : CheckData e8C_2371 e8K_2371 e8P_2371 e8G_2371 e8Ct_2371 e8Kt_2371 e8Q_2371 e8H_2371 := by
  decide +kernel
theorem e8ca_2371 : e8cert.CheckAt ⟨2371, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2371
def e8Ct_2372 : Fin 10 → Mat 10 := ![e8C_3859, e8C_3240, e8C_1633, e8C_1542, e8C_2374, e8C_1666, e8C_2357, e8C_1662, e8C_1356, e8C_3860]
def e8Kt_2372 : Fin 10 → Fin 10 → ℕ := ![e8K_3859, e8K_3240, e8K_1633, e8K_1542, e8K_2374, e8K_1666, e8K_2357, e8K_1662, e8K_1356, e8K_3860]
theorem e8ok_2372 : CheckData e8C_2372 e8K_2372 e8P_2372 e8G_2372 e8Ct_2372 e8Kt_2372 e8Q_2372 e8H_2372 := by
  decide +kernel
theorem e8ca_2372 : e8cert.CheckAt ⟨2372, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2372
def e8Ct_2373 : Fin 10 → Mat 10 := ![e8C_3802, e8C_3861, e8C_2734, e8C_2612, e8C_2177, e8C_2376, e8C_2358, e8C_2366, e8C_3862, e8C_1356]
def e8Kt_2373 : Fin 10 → Fin 10 → ℕ := ![e8K_3802, e8K_3861, e8K_2734, e8K_2612, e8K_2177, e8K_2376, e8K_2358, e8K_2366, e8K_3862, e8K_1356]
theorem e8ok_2373 : CheckData e8C_2373 e8K_2373 e8P_2373 e8G_2373 e8Ct_2373 e8Kt_2373 e8Q_2373 e8H_2373 := by
  decide +kernel
theorem e8ca_2373 : e8cert.CheckAt ⟨2373, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2373
def e8Ct_2374 : Fin 10 → Mat 10 := ![e8C_3863, e8C_3242, e8C_1634, e8C_1543, e8C_1357, e8C_2377, e8C_2359, e8C_1657, e8C_2372, e8C_3864]
def e8Kt_2374 : Fin 10 → Fin 10 → ℕ := ![e8K_3863, e8K_3242, e8K_1634, e8K_1543, e8K_1357, e8K_2377, e8K_2359, e8K_1657, e8K_2372, e8K_3864]
theorem e8ok_2374 : CheckData e8C_2374 e8K_2374 e8P_2374 e8G_2374 e8Ct_2374 e8Kt_2374 e8Q_2374 e8H_2374 := by
  decide +kernel
theorem e8ca_2374 : e8cert.CheckAt ⟨2374, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2374
def e8Ct_2375 : Fin 10 → Mat 10 := ![e8C_1359, e8C_3243, e8C_1612, e8C_1522, e8C_2180, e8C_3454, e8C_1527, e8C_2371, e8C_2492, e8C_2319]
def e8Kt_2375 : Fin 10 → Fin 10 → ℕ := ![e8K_1359, e8K_3243, e8K_1612, e8K_1522, e8K_2180, e8K_3454, e8K_1527, e8K_2371, e8K_2492, e8K_2319]
theorem e8ok_2375 : CheckData e8C_2375 e8K_2375 e8P_2375 e8G_2375 e8Ct_2375 e8Kt_2375 e8Q_2375 e8H_2375 := by
  decide +kernel
theorem e8ca_2375 : e8cert.CheckAt ⟨2375, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2375
def e8Ct_2376 : Fin 10 → Mat 10 := ![e8C_2337, e8C_3865, e8C_1612, e8C_1502, e8C_2180, e8C_2256, e8C_1499, e8C_2373, e8C_3866, e8C_1359]
def e8Kt_2376 : Fin 10 → Fin 10 → ℕ := ![e8K_2337, e8K_3865, e8K_1612, e8K_1502, e8K_2180, e8K_2256, e8K_1499, e8K_2373, e8K_3866, e8K_1359]
theorem e8ok_2376 : CheckData e8C_2376 e8K_2376 e8P_2376 e8G_2376 e8Ct_2376 e8Kt_2376 e8Q_2376 e8H_2376 := by
  decide +kernel
theorem e8ca_2376 : e8cert.CheckAt ⟨2376, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2376
def e8Ct_2377 : Fin 10 → Mat 10 := ![e8C_3867, e8C_3245, e8C_1635, e8C_1544, e8C_1360, e8C_1658, e8C_1668, e8C_2374, e8C_1666, e8C_3868]
def e8Kt_2377 : Fin 10 → Fin 10 → ℕ := ![e8K_3867, e8K_3245, e8K_1635, e8K_1544, e8K_1360, e8K_1658, e8K_1668, e8K_2374, e8K_1666, e8K_3868]
theorem e8ok_2377 : CheckData e8C_2377 e8K_2377 e8P_2377 e8G_2377 e8Ct_2377 e8Kt_2377 e8Q_2377 e8H_2377 := by
  decide +kernel
theorem e8ca_2377 : e8cert.CheckAt ⟨2377, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2377
def e8Ct_2378 : Fin 10 → Mat 10 := ![e8C_1545, e8C_1367, e8C_2027, e8C_2585, e8C_3727, e8C_1366, e8C_3869, e8C_3870, e8C_3871, e8C_3872]
def e8Kt_2378 : Fin 10 → Fin 10 → ℕ := ![e8K_1545, e8K_1367, e8K_2027, e8K_2585, e8K_3727, e8K_1366, e8K_3869, e8K_3870, e8K_3871, e8K_3872]
theorem e8ok_2378 : CheckData e8C_2378 e8K_2378 e8P_2378 e8G_2378 e8Ct_2378 e8Kt_2378 e8Q_2378 e8H_2378 := by
  decide +kernel
theorem e8ca_2378 : e8cert.CheckAt ⟨2378, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2378
def e8Ct_2379 : Fin 10 → Mat 10 := ![e8C_1546, e8C_1368, e8C_2028, e8C_2533, e8C_2266, e8C_3873, e8C_1366, e8C_3874, e8C_3875, e8C_3876]
def e8Kt_2379 : Fin 10 → Fin 10 → ℕ := ![e8K_1546, e8K_1368, e8K_2028, e8K_2533, e8K_2266, e8K_3873, e8K_1366, e8K_3874, e8K_3875, e8K_3876]
theorem e8ok_2379 : CheckData e8C_2379 e8K_2379 e8P_2379 e8G_2379 e8Ct_2379 e8Kt_2379 e8Q_2379 e8H_2379 := by
  decide +kernel
theorem e8ca_2379 : e8cert.CheckAt ⟨2379, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2379
def e8Ct_2380 : Fin 10 → Mat 10 := ![e8C_1547, e8C_1369, e8C_2029, e8C_2558, e8C_2282, e8C_3870, e8C_3877, e8C_1366, e8C_3878, e8C_3879]
def e8Kt_2380 : Fin 10 → Fin 10 → ℕ := ![e8K_1547, e8K_1369, e8K_2029, e8K_2558, e8K_2282, e8K_3870, e8K_3877, e8K_1366, e8K_3878, e8K_3879]
theorem e8ok_2380 : CheckData e8C_2380 e8K_2380 e8P_2380 e8G_2380 e8Ct_2380 e8Kt_2380 e8Q_2380 e8H_2380 := by
  decide +kernel
theorem e8ca_2380 : e8cert.CheckAt ⟨2380, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2380
def e8Ct_2381 : Fin 10 → Mat 10 := ![e8C_1548, e8C_1370, e8C_2030, e8C_2574, e8C_2292, e8C_3871, e8C_3875, e8C_3880, e8C_1366, e8C_3881]
def e8Kt_2381 : Fin 10 → Fin 10 → ℕ := ![e8K_1548, e8K_1370, e8K_2030, e8K_2574, e8K_2292, e8K_3871, e8K_3875, e8K_3880, e8K_1366, e8K_3881]
theorem e8ok_2381 : CheckData e8C_2381 e8K_2381 e8P_2381 e8G_2381 e8Ct_2381 e8Kt_2381 e8Q_2381 e8H_2381 := by
  decide +kernel
theorem e8ca_2381 : e8cert.CheckAt ⟨2381, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2381
def e8Ct_2382 : Fin 10 → Mat 10 := ![e8C_1386, e8C_2396, e8C_2031, e8C_2396, e8C_2045, e8C_3882, e8C_3876, e8C_3879, e8C_3881, e8C_1366]
def e8Kt_2382 : Fin 10 → Fin 10 → ℕ := ![e8K_1386, e8K_2396, e8K_2031, e8K_2396, e8K_2045, e8K_3882, e8K_3876, e8K_3879, e8K_3881, e8K_1366]
theorem e8ok_2382 : CheckData e8C_2382 e8K_2382 e8P_2382 e8G_2382 e8Ct_2382 e8Kt_2382 e8Q_2382 e8H_2382 := by
  decide +kernel
theorem e8ca_2382 : e8cert.CheckAt ⟨2382, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2382
def e8Ct_2383 : Fin 10 → Mat 10 := ![e8C_1549, e8C_3869, e8C_1373, e8C_1651, e8C_3732, e8C_2387, e8C_1367, e8C_3570, e8C_3585, e8C_3598]
def e8Kt_2383 : Fin 10 → Fin 10 → ℕ := ![e8K_1549, e8K_3869, e8K_1373, e8K_1651, e8K_3732, e8K_2387, e8K_1367, e8K_3570, e8K_3585, e8K_3598]
theorem e8ok_2383 : CheckData e8C_2383 e8K_2383 e8P_2383 e8G_2383 e8Ct_2383 e8Kt_2383 e8Q_2383 e8H_2383 := by
  decide +kernel
theorem e8ca_2383 : e8cert.CheckAt ⟨2383, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2383
def e8Ct_2384 : Fin 10 → Mat 10 := ![e8C_1550, e8C_3870, e8C_1374, e8C_1652, e8C_3692, e8C_1369, e8C_3625, e8C_1367, e8C_3640, e8C_3652]
def e8Kt_2384 : Fin 10 → Fin 10 → ℕ := ![e8K_1550, e8K_3870, e8K_1374, e8K_1652, e8K_3692, e8K_1369, e8K_3625, e8K_1367, e8K_3640, e8K_3652]
theorem e8ok_2384 : CheckData e8C_2384 e8K_2384 e8P_2384 e8G_2384 e8Ct_2384 e8Kt_2384 e8Q_2384 e8H_2384 := by
  decide +kernel
theorem e8ca_2384 : e8cert.CheckAt ⟨2384, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2384
def e8Ct_2385 : Fin 10 → Mat 10 := ![e8C_1551, e8C_3871, e8C_1375, e8C_1653, e8C_3714, e8C_1370, e8C_3585, e8C_3674, e8C_1367, e8C_3684]
def e8Kt_2385 : Fin 10 → Fin 10 → ℕ := ![e8K_1551, e8K_3871, e8K_1375, e8K_1653, e8K_3714, e8K_1370, e8K_3585, e8K_3674, e8K_1367, e8K_3684]
theorem e8ok_2385 : CheckData e8C_2385 e8K_2385 e8P_2385 e8G_2385 e8Ct_2385 e8Kt_2385 e8Q_2385 e8H_2385 := by
  decide +kernel
theorem e8ca_2385 : e8cert.CheckAt ⟨2385, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2385
def e8Ct_2386 : Fin 10 → Mat 10 := ![e8C_1552, e8C_3883, e8C_1376, e8C_2288, e8C_3884, e8C_2397, e8C_3712, e8C_3652, e8C_3684, e8C_1367]
def e8Kt_2386 : Fin 10 → Fin 10 → ℕ := ![e8K_1552, e8K_3883, e8K_1376, e8K_2288, e8K_3884, e8K_2397, e8K_3712, e8K_3652, e8K_3684, e8K_1367]
theorem e8ok_2386 : CheckData e8C_2386 e8K_2386 e8P_2386 e8G_2386 e8Ct_2386 e8Kt_2386 e8Q_2386 e8H_2386 := by
  decide +kernel
theorem e8ca_2386 : e8cert.CheckAt ⟨2386, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2386
def e8Ct_2387 : Fin 10 → Mat 10 := ![e8C_1553, e8C_3873, e8C_1377, e8C_1654, e8C_3660, e8C_1368, e8C_2383, e8C_3779, e8C_3792, e8C_3804]
def e8Kt_2387 : Fin 10 → Fin 10 → ℕ := ![e8K_1553, e8K_3873, e8K_1377, e8K_1654, e8K_3660, e8K_1368, e8K_2383, e8K_3779, e8K_3792, e8K_3804]
theorem e8ok_2387 : CheckData e8C_2387 e8K_2387 e8P_2387 e8G_2387 e8Ct_2387 e8Kt_2387 e8Q_2387 e8H_2387 := by
  decide +kernel
theorem e8ca_2387 : e8cert.CheckAt ⟨2387, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2387
def e8Ct_2388 : Fin 10 → Mat 10 := ![e8C_1554, e8C_3874, e8C_1378, e8C_1655, e8C_2259, e8C_3832, e8C_2391, e8C_1368, e8C_3845, e8C_3483]
def e8Kt_2388 : Fin 10 → Fin 10 → ℕ := ![e8K_1554, e8K_3874, e8K_1378, e8K_1655, e8K_2259, e8K_3832, e8K_2391, e8K_1368, e8K_3845, e8K_3483]
theorem e8ok_2388 : CheckData e8C_2388 e8K_2388 e8P_2388 e8G_2388 e8Ct_2388 e8Kt_2388 e8Q_2388 e8H_2388 := by
  decide +kernel
theorem e8ca_2388 : e8cert.CheckAt ⟨2388, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2388
def e8Ct_2389 : Fin 10 → Mat 10 := ![e8C_1555, e8C_3875, e8C_1379, e8C_1656, e8C_2263, e8C_3792, e8C_1370, e8C_3849, e8C_1368, e8C_3486]
def e8Kt_2389 : Fin 10 → Fin 10 → ℕ := ![e8K_1555, e8K_3875, e8K_1379, e8K_1656, e8K_2263, e8K_3792, e8K_1370, e8K_3849, e8K_1368, e8K_3486]
theorem e8ok_2389 : CheckData e8C_2389 e8K_2389 e8P_2389 e8G_2389 e8Ct_2389 e8Kt_2389 e8Q_2389 e8H_2389 := by
  decide +kernel
theorem e8ca_2389 : e8cert.CheckAt ⟨2389, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2389
def e8Ct_2390 : Fin 10 → Mat 10 := ![e8C_1456, e8C_3885, e8C_1380, e8C_2174, e8C_1455, e8C_3476, e8C_1371, e8C_3483, e8C_3486, e8C_1368]
def e8Kt_2390 : Fin 10 → Fin 10 → ℕ := ![e8K_1456, e8K_3885, e8K_1380, e8K_2174, e8K_1455, e8K_3476, e8K_1371, e8K_3483, e8K_3486, e8K_1368]
theorem e8ok_2390 : CheckData e8C_2390 e8K_2390 e8P_2390 e8G_2390 e8Ct_2390 e8Kt_2390 e8Q_2390 e8H_2390 := by
  decide +kernel
theorem e8ca_2390 : e8cert.CheckAt ⟨2390, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2390
def e8Ct_2391 : Fin 10 → Mat 10 := ![e8C_1556, e8C_3877, e8C_1381, e8C_1657, e8C_2275, e8C_2775, e8C_1369, e8C_2388, e8C_3864, e8C_3493]
def e8Kt_2391 : Fin 10 → Fin 10 → ℕ := ![e8K_1556, e8K_3877, e8K_1381, e8K_1657, e8K_2275, e8K_2775, e8K_1369, e8K_2388, e8K_3864, e8K_3493]
theorem e8ok_2391 : CheckData e8C_2391 e8K_2391 e8P_2391 e8G_2391 e8Ct_2391 e8Kt_2391 e8Q_2391 e8H_2391 := by
  decide +kernel
theorem e8ca_2391 : e8cert.CheckAt ⟨2391, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2391
def e8Ct_2392 : Fin 10 → Mat 10 := ![e8C_1557, e8C_3878, e8C_1382, e8C_1658, e8C_2279, e8C_3640, e8C_3868, e8C_2394, e8C_1369, e8C_3496]
def e8Kt_2392 : Fin 10 → Fin 10 → ℕ := ![e8K_1557, e8K_3878, e8K_1382, e8K_1658, e8K_2279, e8K_3640, e8K_3868, e8K_2394, e8K_1369, e8K_3496]
theorem e8ok_2392 : CheckData e8C_2392 e8K_2392 e8P_2392 e8G_2392 e8Ct_2392 e8Kt_2392 e8Q_2392 e8H_2392 := by
  decide +kernel
theorem e8ca_2392 : e8cert.CheckAt ⟨2392, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2392
def e8Ct_2393 : Fin 10 → Mat 10 := ![e8C_1472, e8C_3886, e8C_1383, e8C_2183, e8C_1471, e8C_3458, e8C_3493, e8C_1371, e8C_3496, e8C_1369]
def e8Kt_2393 : Fin 10 → Fin 10 → ℕ := ![e8K_1472, e8K_3886, e8K_1383, e8K_2183, e8K_1471, e8K_3458, e8K_3493, e8K_1371, e8K_3496, e8K_1369]
theorem e8ok_2393 : CheckData e8C_2393 e8K_2393 e8P_2393 e8G_2393 e8Ct_2393 e8Kt_2393 e8Q_2393 e8H_2393 := by
  decide +kernel
theorem e8ca_2393 : e8cert.CheckAt ⟨2393, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2393
def e8Ct_2394 : Fin 10 → Mat 10 := ![e8C_1558, e8C_3880, e8C_1384, e8C_1659, e8C_2289, e8C_3674, e8C_2767, e8C_1370, e8C_2392, e8C_3499]
def e8Kt_2394 : Fin 10 → Fin 10 → ℕ := ![e8K_1558, e8K_3880, e8K_1384, e8K_1659, e8K_2289, e8K_3674, e8K_2767, e8K_1370, e8K_2392, e8K_3499]
theorem e8ok_2394 : CheckData e8C_2394 e8K_2394 e8P_2394 e8G_2394 e8Ct_2394 e8Kt_2394 e8Q_2394 e8H_2394 := by
  decide +kernel
theorem e8ca_2394 : e8cert.CheckAt ⟨2394, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2394
def e8Ct_2395 : Fin 10 → Mat 10 := ![e8C_1482, e8C_3887, e8C_1385, e8C_2187, e8C_1481, e8C_3461, e8C_3486, e8C_3499, e8C_1371, e8C_1370]
def e8Kt_2395 : Fin 10 → Fin 10 → ℕ := ![e8K_1482, e8K_3887, e8K_1385, e8K_2187, e8K_1481, e8K_3461, e8K_3486, e8K_3499, e8K_1371, e8K_1370]
theorem e8ok_2395 : CheckData e8C_2395 e8K_2395 e8P_2395 e8G_2395 e8Ct_2395 e8Kt_2395 e8Q_2395 e8H_2395 := by
  decide +kernel
theorem e8ca_2395 : e8cert.CheckAt ⟨2395, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2395
def e8Ct_2396 : Fin 10 → Mat 10 := ![e8C_1487, e8C_1371, e8C_2382, e8C_2754, e8C_1486, e8C_3888, e8C_3885, e8C_3886, e8C_3887, e8C_2382]
def e8Kt_2396 : Fin 10 → Fin 10 → ℕ := ![e8K_1487, e8K_1371, e8K_2382, e8K_2754, e8K_1486, e8K_3888, e8K_3885, e8K_3886, e8K_3887, e8K_2382]
theorem e8ok_2396 : CheckData e8C_2396 e8K_2396 e8P_2396 e8G_2396 e8Ct_2396 e8Kt_2396 e8Q_2396 e8H_2396 := by
  decide +kernel
theorem e8ca_2396 : e8cert.CheckAt ⟨2396, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2396
def e8Ct_2397 : Fin 10 → Mat 10 := ![e8C_1492, e8C_3888, e8C_1387, e8C_2158, e8C_2594, e8C_1371, e8C_3436, e8C_3458, e8C_3461, e8C_2386]
def e8Kt_2397 : Fin 10 → Fin 10 → ℕ := ![e8K_1492, e8K_3888, e8K_1387, e8K_2158, e8K_2594, e8K_1371, e8K_3436, e8K_3458, e8K_3461, e8K_2386]
theorem e8ok_2397 : CheckData e8C_2397 e8K_2397 e8P_2397 e8G_2397 e8Ct_2397 e8Kt_2397 e8Q_2397 e8H_2397 := by
  decide +kernel
theorem e8ca_2397 : e8cert.CheckAt ⟨2397, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2397
def e8Ct_2398 : Fin 10 → Mat 10 := ![e8C_2133, e8C_3183, e8C_3732, e8C_1774, e8C_1373, e8C_2854, e8C_1372, e8C_3889, e8C_3890, e8C_3891]
def e8Kt_2398 : Fin 10 → Fin 10 → ℕ := ![e8K_2133, e8K_3183, e8K_3732, e8K_1774, e8K_1373, e8K_2854, e8K_1372, e8K_3889, e8K_3890, e8K_3891]
theorem e8ok_2398 : CheckData e8C_2398 e8K_2398 e8P_2398 e8G_2398 e8Ct_2398 e8Kt_2398 e8Q_2398 e8H_2398 := by
  decide +kernel
theorem e8ca_2398 : e8cert.CheckAt ⟨2398, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2398
def e8Ct_2399 : Fin 10 → Mat 10 := ![e8C_2134, e8C_3168, e8C_3692, e8C_1767, e8C_1374, e8C_1714, e8C_3892, e8C_1372, e8C_3893, e8C_3894]
def e8Kt_2399 : Fin 10 → Fin 10 → ℕ := ![e8K_2134, e8K_3168, e8K_3692, e8K_1767, e8K_1374, e8K_1714, e8K_3892, e8K_1372, e8K_3893, e8K_3894]
theorem e8ok_2399 : CheckData e8C_2399 e8K_2399 e8P_2399 e8G_2399 e8Ct_2399 e8Kt_2399 e8Q_2399 e8H_2399 := by
  decide +kernel
theorem e8ca_2399 : e8cert.CheckAt ⟨2399, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2399

theorem e8chunk47 : ∀ (i : ℕ) (h : i < 5739), 2350 ≤ i → i < 2400 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2350, e8ca_2351, e8ca_2352, e8ca_2353, e8ca_2354, e8ca_2355, e8ca_2356, e8ca_2357, e8ca_2358, e8ca_2359, e8ca_2360, e8ca_2361, e8ca_2362, e8ca_2363, e8ca_2364, e8ca_2365, e8ca_2366, e8ca_2367, e8ca_2368, e8ca_2369, e8ca_2370, e8ca_2371, e8ca_2372, e8ca_2373, e8ca_2374, e8ca_2375, e8ca_2376, e8ca_2377, e8ca_2378, e8ca_2379, e8ca_2380, e8ca_2381, e8ca_2382, e8ca_2383, e8ca_2384, e8ca_2385, e8ca_2386, e8ca_2387, e8ca_2388, e8ca_2389, e8ca_2390, e8ca_2391, e8ca_2392, e8ca_2393, e8ca_2394, e8ca_2395, e8ca_2396, e8ca_2397, e8ca_2398, e8ca_2399]

end QuiverMutation.COQ3
