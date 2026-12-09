import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2400–2449 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2400 : Fin 10 → Mat 10 := ![e8C_2135, e8C_3175, e8C_3714, e8C_1770, e8C_1375, e8C_1717, e8C_3890, e8C_3895, e8C_1372, e8C_3896]
def e8Kt_2400 : Fin 10 → Fin 10 → ℕ := ![e8K_2135, e8K_3175, e8K_3714, e8K_1770, e8K_1375, e8K_1717, e8K_3890, e8K_3895, e8K_1372, e8K_3896]
theorem e8ok_2400 : CheckData e8C_2400 e8K_2400 e8P_2400 e8G_2400 e8Ct_2400 e8Kt_2400 e8Q_2400 e8H_2400 := by
  decide +kernel
theorem e8ca_2400 : e8cert.CheckAt ⟨2400, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2400
def e8Ct_2401 : Fin 10 → Mat 10 := ![e8C_2136, e8C_3897, e8C_3731, e8C_1773, e8C_2411, e8C_1718, e8C_3898, e8C_3894, e8C_3896, e8C_1372]
def e8Kt_2401 : Fin 10 → Fin 10 → ℕ := ![e8K_2136, e8K_3897, e8K_3731, e8K_1773, e8K_2411, e8K_1718, e8K_3898, e8K_3894, e8K_3896, e8K_1372]
theorem e8ok_2401 : CheckData e8C_2401 e8K_2401 e8P_2401 e8G_2401 e8Ct_2401 e8Kt_2401 e8Q_2401 e8H_2401 := by
  decide +kernel
theorem e8ca_2401 : e8cert.CheckAt ⟨2401, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2401
def e8Ct_2402 : Fin 10 → Mat 10 := ![e8C_2188, e8C_3260, e8C_3570, e8C_1388, e8C_3889, e8C_2414, e8C_2405, e8C_1373, e8C_3814, e8C_3899]
def e8Kt_2402 : Fin 10 → Fin 10 → ℕ := ![e8K_2188, e8K_3260, e8K_3570, e8K_1388, e8K_3889, e8K_2414, e8K_2405, e8K_1373, e8K_3814, e8K_3899]
theorem e8ok_2402 : CheckData e8C_2402 e8K_2402 e8P_2402 e8G_2402 e8Ct_2402 e8Kt_2402 e8Q_2402 e8H_2402 := by
  decide +kernel
theorem e8ca_2402 : e8cert.CheckAt ⟨2402, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2402
def e8Ct_2403 : Fin 10 → Mat 10 := ![e8C_2189, e8C_3261, e8C_3585, e8C_1389, e8C_3890, e8C_2415, e8C_1375, e8C_3900, e8C_1373, e8C_3901]
def e8Kt_2403 : Fin 10 → Fin 10 → ℕ := ![e8K_2189, e8K_3261, e8K_3585, e8K_1389, e8K_3890, e8K_2415, e8K_1375, e8K_3900, e8K_1373, e8K_3901]
theorem e8ok_2403 : CheckData e8C_2403 e8K_2403 e8P_2403 e8G_2403 e8Ct_2403 e8Kt_2403 e8Q_2403 e8H_2403 := by
  decide +kernel
theorem e8ca_2403 : e8cert.CheckAt ⟨2403, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2403
def e8Ct_2404 : Fin 10 → Mat 10 := ![e8C_2190, e8C_3902, e8C_3598, e8C_2442, e8C_3903, e8C_2416, e8C_2412, e8C_3904, e8C_3901, e8C_1373]
def e8Kt_2404 : Fin 10 → Fin 10 → ℕ := ![e8K_2190, e8K_3902, e8K_3598, e8K_2442, e8K_3903, e8K_2416, e8K_2412, e8K_3904, e8K_3901, e8K_1373]
theorem e8ok_2404 : CheckData e8C_2404 e8K_2404 e8P_2404 e8G_2404 e8Ct_2404 e8Kt_2404 e8Q_2404 e8H_2404 := by
  decide +kernel
theorem e8ca_2404 : e8cert.CheckAt ⟨2404, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2404
def e8Ct_2405 : Fin 10 → Mat 10 := ![e8C_2191, e8C_3263, e8C_3625, e8C_1391, e8C_3892, e8C_2424, e8C_1374, e8C_2402, e8C_3614, e8C_3905]
def e8Kt_2405 : Fin 10 → Fin 10 → ℕ := ![e8K_2191, e8K_3263, e8K_3625, e8K_1391, e8K_3892, e8K_2424, e8K_1374, e8K_2402, e8K_3614, e8K_3905]
theorem e8ok_2405 : CheckData e8C_2405 e8K_2405 e8P_2405 e8G_2405 e8Ct_2405 e8Kt_2405 e8Q_2405 e8H_2405 := by
  decide +kernel
theorem e8ca_2405 : e8cert.CheckAt ⟨2405, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2405
def e8Ct_2406 : Fin 10 → Mat 10 := ![e8C_2192, e8C_3264, e8C_3640, e8C_1392, e8C_3893, e8C_1382, e8C_3906, e8C_2408, e8C_1374, e8C_3907]
def e8Kt_2406 : Fin 10 → Fin 10 → ℕ := ![e8K_2192, e8K_3264, e8K_3640, e8K_1392, e8K_3893, e8K_1382, e8K_3906, e8K_2408, e8K_1374, e8K_3907]
theorem e8ok_2406 : CheckData e8C_2406 e8K_2406 e8P_2406 e8G_2406 e8Ct_2406 e8Kt_2406 e8Q_2406 e8H_2406 := by
  decide +kernel
theorem e8ca_2406 : e8cert.CheckAt ⟨2406, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2406
def e8Ct_2407 : Fin 10 → Mat 10 := ![e8C_2193, e8C_3908, e8C_3652, e8C_2448, e8C_3909, e8C_2430, e8C_3910, e8C_1376, e8C_3907, e8C_1374]
def e8Kt_2407 : Fin 10 → Fin 10 → ℕ := ![e8K_2193, e8K_3908, e8K_3652, e8K_2448, e8K_3909, e8K_2430, e8K_3910, e8K_1376, e8K_3907, e8K_1374]
theorem e8ok_2407 : CheckData e8C_2407 e8K_2407 e8P_2407 e8G_2407 e8Ct_2407 e8Kt_2407 e8Q_2407 e8H_2407 := by
  decide +kernel
theorem e8ca_2407 : e8cert.CheckAt ⟨2407, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2407
def e8Ct_2408 : Fin 10 → Mat 10 := ![e8C_2194, e8C_3266, e8C_3674, e8C_1394, e8C_3895, e8C_1384, e8C_2601, e8C_1375, e8C_2406, e8C_3911]
def e8Kt_2408 : Fin 10 → Fin 10 → ℕ := ![e8K_2194, e8K_3266, e8K_3674, e8K_1394, e8K_3895, e8K_1384, e8K_2601, e8K_1375, e8K_2406, e8K_3911]
theorem e8ok_2408 : CheckData e8C_2408 e8K_2408 e8P_2408 e8G_2408 e8Ct_2408 e8Kt_2408 e8Q_2408 e8H_2408 := by
  decide +kernel
theorem e8ca_2408 : e8cert.CheckAt ⟨2408, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2408
def e8Ct_2409 : Fin 10 → Mat 10 := ![e8C_2195, e8C_3912, e8C_3684, e8C_2452, e8C_3913, e8C_2434, e8C_3914, e8C_3911, e8C_1376, e8C_1375]
def e8Kt_2409 : Fin 10 → Fin 10 → ℕ := ![e8K_2195, e8K_3912, e8K_3684, e8K_2452, e8K_3913, e8K_2434, e8K_3914, e8K_3911, e8K_1376, e8K_1375]
theorem e8ok_2409 : CheckData e8C_2409 e8K_2409 e8P_2409 e8G_2409 e8Ct_2409 e8Kt_2409 e8Q_2409 e8H_2409 := by
  decide +kernel
theorem e8ca_2409 : e8cert.CheckAt ⟨2409, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2409
def e8Ct_2410 : Fin 10 → Mat 10 := ![e8C_2196, e8C_1376, e8C_3915, e8C_3309, e8C_3916, e8C_3292, e8C_3917, e8C_3908, e8C_3912, e8C_2035]
def e8Kt_2410 : Fin 10 → Fin 10 → ℕ := ![e8K_2196, e8K_1376, e8K_3915, e8K_3309, e8K_3916, e8K_3292, e8K_3917, e8K_3908, e8K_3912, e8K_2035]
theorem e8ok_2410 : CheckData e8C_2410 e8K_2410 e8P_2410 e8G_2410 e8Ct_2410 e8Kt_2410 e8Q_2410 e8H_2410 := by
  decide +kernel
theorem e8ca_2410 : e8cert.CheckAt ⟨2410, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2410
def e8Ct_2411 : Fin 10 → Mat 10 := ![e8C_2197, e8C_3916, e8C_3884, e8C_1900, e8C_1376, e8C_1804, e8C_3918, e8C_3909, e8C_3913, e8C_2401]
def e8Kt_2411 : Fin 10 → Fin 10 → ℕ := ![e8K_2197, e8K_3916, e8K_3884, e8K_1900, e8K_1376, e8K_1804, e8K_3918, e8K_3909, e8K_3913, e8K_2401]
theorem e8ok_2411 : CheckData e8C_2411 e8K_2411 e8P_2411 e8G_2411 e8Ct_2411 e8Kt_2411 e8Q_2411 e8H_2411 := by
  decide +kernel
theorem e8ca_2411 : e8cert.CheckAt ⟨2411, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2411
def e8Ct_2412 : Fin 10 → Mat 10 := ![e8C_2198, e8C_3917, e8C_3712, e8C_3919, e8C_3918, e8C_2436, e8C_1376, e8C_3920, e8C_3914, e8C_2404]
def e8Kt_2412 : Fin 10 → Fin 10 → ℕ := ![e8K_2198, e8K_3917, e8K_3712, e8K_3919, e8K_3918, e8K_2436, e8K_1376, e8K_3920, e8K_3914, e8K_2404]
theorem e8ok_2412 : CheckData e8C_2412 e8K_2412 e8P_2412 e8G_2412 e8Ct_2412 e8Kt_2412 e8Q_2412 e8H_2412 := by
  decide +kernel
theorem e8ca_2412 : e8cert.CheckAt ⟨2412, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2412
def e8Ct_2413 : Fin 10 → Mat 10 := ![e8C_2148, e8C_3156, e8C_3660, e8C_1780, e8C_1377, e8C_1708, e8C_2854, e8C_3921, e8C_3922, e8C_3923]
def e8Kt_2413 : Fin 10 → Fin 10 → ℕ := ![e8K_2148, e8K_3156, e8K_3660, e8K_1780, e8K_1377, e8K_1708, e8K_2854, e8K_3921, e8K_3922, e8K_3923]
theorem e8ok_2413 : CheckData e8C_2413 e8K_2413 e8P_2413 e8G_2413 e8Ct_2413 e8Kt_2413 e8Q_2413 e8H_2413 := by
  decide +kernel
theorem e8ca_2413 : e8cert.CheckAt ⟨2413, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2413
def e8Ct_2414 : Fin 10 → Mat 10 := ![e8C_2199, e8C_3189, e8C_3779, e8C_1400, e8C_3921, e8C_2417, e8C_2402, e8C_1377, e8C_3924, e8C_3925]
def e8Kt_2414 : Fin 10 → Fin 10 → ℕ := ![e8K_2199, e8K_3189, e8K_3779, e8K_1400, e8K_3921, e8K_2417, e8K_2402, e8K_1377, e8K_3924, e8K_3925]
theorem e8ok_2414 : CheckData e8C_2414 e8K_2414 e8P_2414 e8G_2414 e8Ct_2414 e8Kt_2414 e8Q_2414 e8H_2414 := by
  decide +kernel
theorem e8ca_2414 : e8cert.CheckAt ⟨2414, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2414
def e8Ct_2415 : Fin 10 → Mat 10 := ![e8C_2200, e8C_3271, e8C_3792, e8C_1401, e8C_3922, e8C_1379, e8C_2403, e8C_3926, e8C_1377, e8C_3927]
def e8Kt_2415 : Fin 10 → Fin 10 → ℕ := ![e8K_2200, e8K_3271, e8K_3792, e8K_1401, e8K_3922, e8K_1379, e8K_2403, e8K_3926, e8K_1377, e8K_3927]
theorem e8ok_2415 : CheckData e8C_2415 e8K_2415 e8P_2415 e8G_2415 e8Ct_2415 e8Kt_2415 e8Q_2415 e8H_2415 := by
  decide +kernel
theorem e8ca_2415 : e8cert.CheckAt ⟨2415, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2415
def e8Ct_2416 : Fin 10 → Mat 10 := ![e8C_2201, e8C_3928, e8C_3804, e8C_2463, e8C_3929, e8C_2423, e8C_2404, e8C_3930, e8C_3927, e8C_1377]
def e8Kt_2416 : Fin 10 → Fin 10 → ℕ := ![e8K_2201, e8K_3928, e8K_3804, e8K_2463, e8K_3929, e8K_2423, e8K_2404, e8K_3930, e8K_3927, e8K_1377]
theorem e8ok_2416 : CheckData e8C_2416 e8K_2416 e8P_2416 e8G_2416 e8Ct_2416 e8Kt_2416 e8Q_2416 e8H_2416 := by
  decide +kernel
theorem e8ca_2416 : e8cert.CheckAt ⟨2416, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2416
def e8Ct_2417 : Fin 10 → Mat 10 := ![e8C_2202, e8C_3273, e8C_3832, e8C_1403, e8C_3931, e8C_1378, e8C_2424, e8C_2414, e8C_3932, e8C_3933]
def e8Kt_2417 : Fin 10 → Fin 10 → ℕ := ![e8K_2202, e8K_3273, e8K_3832, e8K_1403, e8K_3931, e8K_1378, e8K_2424, e8K_2414, e8K_3932, e8K_3933]
theorem e8ok_2417 : CheckData e8C_2417 e8K_2417 e8P_2417 e8G_2417 e8Ct_2417 e8Kt_2417 e8Q_2417 e8H_2417 := by
  decide +kernel
theorem e8ca_2417 : e8cert.CheckAt ⟨2417, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2417
def e8Ct_2418 : Fin 10 → Mat 10 := ![e8C_2203, e8C_3274, e8C_3845, e8C_1404, e8C_2835, e8C_3934, e8C_2425, e8C_2420, e8C_1378, e8C_3935]
def e8Kt_2418 : Fin 10 → Fin 10 → ℕ := ![e8K_2203, e8K_3274, e8K_3845, e8K_1404, e8K_2835, e8K_3934, e8K_2425, e8K_2420, e8K_1378, e8K_3935]
theorem e8ok_2418 : CheckData e8C_2418 e8K_2418 e8P_2418 e8G_2418 e8Ct_2418 e8Kt_2418 e8Q_2418 e8H_2418 := by
  decide +kernel
theorem e8ca_2418 : e8cert.CheckAt ⟨2418, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2418
def e8Ct_2419 : Fin 10 → Mat 10 := ![e8C_2204, e8C_3936, e8C_3483, e8C_1891, e8C_1806, e8C_3937, e8C_2426, e8C_1380, e8C_3935, e8C_1378]
def e8Kt_2419 : Fin 10 → Fin 10 → ℕ := ![e8K_2204, e8K_3936, e8K_3483, e8K_1891, e8K_1806, e8K_3937, e8K_2426, e8K_1380, e8K_3935, e8K_1378]
theorem e8ok_2419 : CheckData e8C_2419 e8K_2419 e8P_2419 e8G_2419 e8Ct_2419 e8Kt_2419 e8Q_2419 e8H_2419 := by
  decide +kernel
theorem e8ca_2419 : e8cert.CheckAt ⟨2419, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2419
def e8Ct_2420 : Fin 10 → Mat 10 := ![e8C_2205, e8C_3276, e8C_3849, e8C_1405, e8C_2837, e8C_2567, e8C_2431, e8C_1379, e8C_2418, e8C_3938]
def e8Kt_2420 : Fin 10 → Fin 10 → ℕ := ![e8K_2205, e8K_3276, e8K_3849, e8K_1405, e8K_2837, e8K_2567, e8K_2431, e8K_1379, e8K_2418, e8K_3938]
theorem e8ok_2420 : CheckData e8C_2420 e8K_2420 e8P_2420 e8G_2420 e8Ct_2420 e8Kt_2420 e8Q_2420 e8H_2420 := by
  decide +kernel
theorem e8ca_2420 : e8cert.CheckAt ⟨2420, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2420
def e8Ct_2421 : Fin 10 → Mat 10 := ![e8C_2206, e8C_3939, e8C_3486, e8C_1892, e8C_1807, e8C_3940, e8C_1385, e8C_3938, e8C_1380, e8C_1379]
def e8Kt_2421 : Fin 10 → Fin 10 → ℕ := ![e8K_2206, e8K_3939, e8K_3486, e8K_1892, e8K_1807, e8K_3940, e8K_1385, e8K_3938, e8K_1380, e8K_1379]
theorem e8ok_2421 : CheckData e8C_2421 e8K_2421 e8P_2421 e8G_2421 e8Ct_2421 e8Kt_2421 e8Q_2421 e8H_2421 := by
  decide +kernel
theorem e8ca_2421 : e8cert.CheckAt ⟨2421, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2421
def e8Ct_2422 : Fin 10 → Mat 10 := ![e8C_2207, e8C_1380, e8C_3876, e8C_2534, e8C_1546, e8C_3941, e8C_1386, e8C_3936, e8C_3939, e8C_2039]
def e8Kt_2422 : Fin 10 → Fin 10 → ℕ := ![e8K_2207, e8K_1380, e8K_3876, e8K_2534, e8K_1546, e8K_3941, e8K_1386, e8K_3936, e8K_3939, e8K_2039]
theorem e8ok_2422 : CheckData e8C_2422 e8K_2422 e8P_2422 e8G_2422 e8Ct_2422 e8Kt_2422 e8Q_2422 e8H_2422 := by
  decide +kernel
theorem e8ca_2422 : e8cert.CheckAt ⟨2422, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2422
def e8Ct_2423 : Fin 10 → Mat 10 := ![e8C_2208, e8C_3941, e8C_3476, e8C_3005, e8C_2941, e8C_1380, e8C_2436, e8C_3942, e8C_3940, e8C_2416]
def e8Kt_2423 : Fin 10 → Fin 10 → ℕ := ![e8K_2208, e8K_3941, e8K_3476, e8K_3005, e8K_2941, e8K_1380, e8K_2436, e8K_3942, e8K_3940, e8K_2416]
theorem e8ok_2423 : CheckData e8C_2423 e8K_2423 e8P_2423 e8G_2423 e8Ct_2423 e8Kt_2423 e8Q_2423 e8H_2423 := by
  decide +kernel
theorem e8ca_2423 : e8cert.CheckAt ⟨2423, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2423
def e8Ct_2424 : Fin 10 → Mat 10 := ![e8C_2209, e8C_3280, e8C_2775, e8C_1406, e8C_2638, e8C_1381, e8C_2405, e8C_2417, e8C_2507, e8C_2926]
def e8Kt_2424 : Fin 10 → Fin 10 → ℕ := ![e8K_2209, e8K_3280, e8K_2775, e8K_1406, e8K_2638, e8K_1381, e8K_2405, e8K_2417, e8K_2507, e8K_2926]
theorem e8ok_2424 : CheckData e8C_2424 e8K_2424 e8P_2424 e8G_2424 e8Ct_2424 e8Kt_2424 e8Q_2424 e8H_2424 := by
  decide +kernel
theorem e8ca_2424 : e8cert.CheckAt ⟨2424, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2424
def e8Ct_2425 : Fin 10 → Mat 10 := ![e8C_2210, e8C_3281, e8C_3864, e8C_1407, e8C_2842, e8C_3943, e8C_2427, e8C_2418, e8C_1381, e8C_3944]
def e8Kt_2425 : Fin 10 → Fin 10 → ℕ := ![e8K_2210, e8K_3281, e8K_3864, e8K_1407, e8K_2842, e8K_3943, e8K_2427, e8K_2418, e8K_1381, e8K_3944]
theorem e8ok_2425 : CheckData e8C_2425 e8K_2425 e8P_2425 e8G_2425 e8Ct_2425 e8Kt_2425 e8Q_2425 e8H_2425 := by
  decide +kernel
theorem e8ca_2425 : e8cert.CheckAt ⟨2425, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2425
def e8Ct_2426 : Fin 10 → Mat 10 := ![e8C_2211, e8C_3945, e8C_3493, e8C_1893, e8C_1808, e8C_3946, e8C_1383, e8C_2419, e8C_3944, e8C_1381]
def e8Kt_2426 : Fin 10 → Fin 10 → ℕ := ![e8K_2211, e8K_3945, e8K_3493, e8K_1893, e8K_1808, e8K_3946, e8K_1383, e8K_2419, e8K_3944, e8K_1381]
theorem e8ok_2426 : CheckData e8C_2426 e8K_2426 e8P_2426 e8G_2426 e8Ct_2426 e8Kt_2426 e8Q_2426 e8H_2426 := by
  decide +kernel
theorem e8ca_2426 : e8cert.CheckAt ⟨2426, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2426
def e8Ct_2427 : Fin 10 → Mat 10 := ![e8C_2212, e8C_3283, e8C_3868, e8C_1408, e8C_2844, e8C_2583, e8C_1382, e8C_2431, e8C_2425, e8C_3947]
def e8Kt_2427 : Fin 10 → Fin 10 → ℕ := ![e8K_2212, e8K_3283, e8K_3868, e8K_1408, e8K_2844, e8K_2583, e8K_1382, e8K_2431, e8K_2425, e8K_3947]
theorem e8ok_2427 : CheckData e8C_2427 e8K_2427 e8P_2427 e8G_2427 e8Ct_2427 e8Kt_2427 e8Q_2427 e8H_2427 := by
  decide +kernel
theorem e8ca_2427 : e8cert.CheckAt ⟨2427, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2427
def e8Ct_2428 : Fin 10 → Mat 10 := ![e8C_2213, e8C_3948, e8C_3496, e8C_1894, e8C_1809, e8C_3949, e8C_3947, e8C_2432, e8C_1383, e8C_1382]
def e8Kt_2428 : Fin 10 → Fin 10 → ℕ := ![e8K_2213, e8K_3948, e8K_3496, e8K_1894, e8K_1809, e8K_3949, e8K_3947, e8K_2432, e8K_1383, e8K_1382]
theorem e8ok_2428 : CheckData e8C_2428 e8K_2428 e8P_2428 e8G_2428 e8Ct_2428 e8Kt_2428 e8Q_2428 e8H_2428 := by
  decide +kernel
theorem e8ca_2428 : e8cert.CheckAt ⟨2428, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2428
def e8Ct_2429 : Fin 10 → Mat 10 := ![e8C_2214, e8C_1383, e8C_3879, e8C_2559, e8C_1547, e8C_3950, e8C_3945, e8C_1386, e8C_3948, e8C_2042]
def e8Kt_2429 : Fin 10 → Fin 10 → ℕ := ![e8K_2214, e8K_1383, e8K_3879, e8K_2559, e8K_1547, e8K_3950, e8K_3945, e8K_1386, e8K_3948, e8K_2042]
theorem e8ok_2429 : CheckData e8C_2429 e8K_2429 e8P_2429 e8G_2429 e8Ct_2429 e8Kt_2429 e8Q_2429 e8H_2429 := by
  decide +kernel
theorem e8ca_2429 : e8cert.CheckAt ⟨2429, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2429
def e8Ct_2430 : Fin 10 → Mat 10 := ![e8C_2215, e8C_3950, e8C_3458, e8C_3003, e8C_2935, e8C_1383, e8C_3951, e8C_1387, e8C_3949, e8C_2407]
def e8Kt_2430 : Fin 10 → Fin 10 → ℕ := ![e8K_2215, e8K_3950, e8K_3458, e8K_3003, e8K_2935, e8K_1383, e8K_3951, e8K_1387, e8K_3949, e8K_2407]
theorem e8ok_2430 : CheckData e8C_2430 e8K_2430 e8P_2430 e8G_2430 e8Ct_2430 e8Kt_2430 e8Q_2430 e8H_2430 := by
  decide +kernel
theorem e8ca_2430 : e8cert.CheckAt ⟨2430, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2430
def e8Ct_2431 : Fin 10 → Mat 10 := ![e8C_2216, e8C_3287, e8C_2767, e8C_1409, e8C_2848, e8C_1495, e8C_1384, e8C_2420, e8C_2427, e8C_3010]
def e8Kt_2431 : Fin 10 → Fin 10 → ℕ := ![e8K_2216, e8K_3287, e8K_2767, e8K_1409, e8K_2848, e8K_1495, e8K_1384, e8K_2420, e8K_2427, e8K_3010]
theorem e8ok_2431 : CheckData e8C_2431 e8K_2431 e8P_2431 e8G_2431 e8Ct_2431 e8Kt_2431 e8Q_2431 e8H_2431 := by
  decide +kernel
theorem e8ca_2431 : e8cert.CheckAt ⟨2431, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2431
def e8Ct_2432 : Fin 10 → Mat 10 := ![e8C_2217, e8C_3952, e8C_3499, e8C_1895, e8C_1810, e8C_3953, e8C_3010, e8C_1385, e8C_2428, e8C_1384]
def e8Kt_2432 : Fin 10 → Fin 10 → ℕ := ![e8K_2217, e8K_3952, e8K_3499, e8K_1895, e8K_1810, e8K_3953, e8K_3010, e8K_1385, e8K_2428, e8K_1384]
theorem e8ok_2432 : CheckData e8C_2432 e8K_2432 e8P_2432 e8G_2432 e8Ct_2432 e8Kt_2432 e8Q_2432 e8H_2432 := by
  decide +kernel
theorem e8ca_2432 : e8cert.CheckAt ⟨2432, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2432
def e8Ct_2433 : Fin 10 → Mat 10 := ![e8C_2218, e8C_1385, e8C_3881, e8C_2575, e8C_1548, e8C_3954, e8C_3939, e8C_3952, e8C_1386, e8C_2044]
def e8Kt_2433 : Fin 10 → Fin 10 → ℕ := ![e8K_2218, e8K_1385, e8K_3881, e8K_2575, e8K_1548, e8K_3954, e8K_3939, e8K_3952, e8K_1386, e8K_2044]
theorem e8ok_2433 : CheckData e8C_2433 e8K_2433 e8P_2433 e8G_2433 e8Ct_2433 e8Kt_2433 e8Q_2433 e8H_2433 := by
  decide +kernel
theorem e8ca_2433 : e8cert.CheckAt ⟨2433, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2433
def e8Ct_2434 : Fin 10 → Mat 10 := ![e8C_2219, e8C_3954, e8C_3461, e8C_3004, e8C_2937, e8C_1385, e8C_3955, e8C_3953, e8C_1387, e8C_2409]
def e8Kt_2434 : Fin 10 → Fin 10 → ℕ := ![e8K_2219, e8K_3954, e8K_3461, e8K_3004, e8K_2937, e8K_1385, e8K_3955, e8K_3953, e8K_1387, e8K_2409]
theorem e8ok_2434 : CheckData e8C_2434 e8K_2434 e8P_2434 e8G_2434 e8Ct_2434 e8Kt_2434 e8Q_2434 e8H_2434 := by
  decide +kernel
theorem e8ca_2434 : e8cert.CheckAt ⟨2434, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2434
def e8Ct_2435 : Fin 10 → Mat 10 := ![e8C_2220, e8C_1387, e8C_3882, e8C_3956, e8C_2650, e8C_1386, e8C_3957, e8C_3950, e8C_3954, e8C_3292]
def e8Kt_2435 : Fin 10 → Fin 10 → ℕ := ![e8K_2220, e8K_1387, e8K_3882, e8K_3956, e8K_2650, e8K_1386, e8K_3957, e8K_3950, e8K_3954, e8K_3292]
theorem e8ok_2435 : CheckData e8C_2435 e8K_2435 e8P_2435 e8G_2435 e8Ct_2435 e8Kt_2435 e8Q_2435 e8H_2435 := by
  decide +kernel
theorem e8ca_2435 : e8cert.CheckAt ⟨2435, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2435
def e8Ct_2436 : Fin 10 → Mat 10 := ![e8C_2222, e8C_3957, e8C_3436, e8C_3958, e8C_2938, e8C_2423, e8C_1387, e8C_3959, e8C_3955, e8C_2412]
def e8Kt_2436 : Fin 10 → Fin 10 → ℕ := ![e8K_2222, e8K_3957, e8K_3436, e8K_3958, e8K_2938, e8K_2423, e8K_1387, e8K_3959, e8K_3955, e8K_2412]
theorem e8ok_2436 : CheckData e8C_2436 e8K_2436 e8P_2436 e8G_2436 e8Ct_2436 e8Kt_2436 e8Q_2436 e8H_2436 := by
  decide +kernel
theorem e8ca_2436 : e8cert.CheckAt ⟨2436, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2436
def e8Ct_2437 : Fin 10 → Mat 10 := ![e8C_1410, e8C_3294, e8C_1410, e8C_3814, e8C_2469, e8C_2460, e8C_2444, e8C_2439, e8C_1388, e8C_2469]
def e8Kt_2437 : Fin 10 → Fin 10 → ℕ := ![e8K_1410, e8K_3294, e8K_1410, e8K_3814, e8K_2469, e8K_2460, e8K_2444, e8K_2439, e8K_1388, e8K_2469]
theorem e8ok_2437 : CheckData e8C_2437 e8K_2437 e8P_2437 e8G_2437 e8Ct_2437 e8Kt_2437 e8Q_2437 e8H_2437 := by
  decide +kernel
theorem e8ca_2437 : e8cert.CheckAt ⟨2437, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2437
def e8Ct_2438 : Fin 10 → Mat 10 := ![e8C_1411, e8C_3393, e8C_1413, e8C_3960, e8C_2486, e8C_2461, e8C_1789, e8C_2443, e8C_2477, e8C_1388]
def e8Kt_2438 : Fin 10 → Fin 10 → ℕ := ![e8K_1411, e8K_3393, e8K_1413, e8K_3960, e8K_2486, e8K_2461, e8K_1789, e8K_2443, e8K_2477, e8K_1388]
theorem e8ok_2438 : CheckData e8C_2438 e8K_2438 e8P_2438 e8G_2438 e8Ct_2438 e8Kt_2438 e8Q_2438 e8H_2438 := by
  decide +kernel
theorem e8ca_2438 : e8cert.CheckAt ⟨2438, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2438
def e8Ct_2439 : Fin 10 → Mat 10 := ![e8C_1412, e8C_3296, e8C_1417, e8C_3900, e8C_2512, e8C_2462, e8C_1496, e8C_1389, e8C_2437, e8C_1776]
def e8Kt_2439 : Fin 10 → Fin 10 → ℕ := ![e8K_1412, e8K_3296, e8K_1417, e8K_3900, e8K_2512, e8K_2462, e8K_1496, e8K_1389, e8K_2437, e8K_1776]
theorem e8ok_2439 : CheckData e8C_2439 e8K_2439 e8P_2439 e8G_2439 e8Ct_2439 e8Kt_2439 e8Q_2439 e8H_2439 := by
  decide +kernel
theorem e8ca_2439 : e8cert.CheckAt ⟨2439, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2439
def e8Ct_2440 : Fin 10 → Mat 10 := ![e8C_1413, e8C_3402, e8C_1420, e8C_3961, e8C_2525, e8C_1793, e8C_2453, e8C_2486, e8C_1390, e8C_1389]
def e8Kt_2440 : Fin 10 → Fin 10 → ℕ := ![e8K_1413, e8K_3402, e8K_1420, e8K_3961, e8K_2525, e8K_1793, e8K_2453, e8K_2486, e8K_1390, e8K_1389]
theorem e8ok_2440 : CheckData e8C_2440 e8K_2440 e8P_2440 e8G_2440 e8Ct_2440 e8Kt_2440 e8Q_2440 e8H_2440 := by
  decide +kernel
theorem e8ca_2440 : e8cert.CheckAt ⟨2440, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2440
def e8Ct_2441 : Fin 10 → Mat 10 := ![e8C_1414, e8C_1390, e8C_2487, e8C_3962, e8C_2760, e8C_2128, e8C_3312, e8C_3362, e8C_3402, e8C_2049]
def e8Kt_2441 : Fin 10 → Fin 10 → ℕ := ![e8K_1414, e8K_1390, e8K_2487, e8K_3962, e8K_2760, e8K_2128, e8K_3312, e8K_3362, e8K_3402, e8K_2049]
theorem e8ok_2441 : CheckData e8C_2441 e8K_2441 e8P_2441 e8G_2441 e8Ct_2441 e8Kt_2441 e8Q_2441 e8H_2441 := by
  decide +kernel
theorem e8ca_2441 : e8cert.CheckAt ⟨2441, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2441
def e8Ct_2442 : Fin 10 → Mat 10 := ![e8C_2474, e8C_3962, e8C_2488, e8C_1390, e8C_3963, e8C_2463, e8C_3919, e8C_3964, e8C_3961, e8C_2404]
def e8Kt_2442 : Fin 10 → Fin 10 → ℕ := ![e8K_2474, e8K_3962, e8K_2488, e8K_1390, e8K_3963, e8K_2463, e8K_3919, e8K_3964, e8K_3961, e8K_2404]
theorem e8ok_2442 : CheckData e8C_2442 e8K_2442 e8P_2442 e8G_2442 e8Ct_2442 e8Kt_2442 e8Q_2442 e8H_2442 := by
  decide +kernel
theorem e8ca_2442 : e8cert.CheckAt ⟨2442, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2442
def e8Ct_2443 : Fin 10 → Mat 10 := ![e8C_1416, e8C_3362, e8C_1427, e8C_3964, e8C_2568, e8C_1778, e8C_2459, e8C_1390, e8C_2509, e8C_2438]
def e8Kt_2443 : Fin 10 → Fin 10 → ℕ := ![e8K_1416, e8K_3362, e8K_1427, e8K_3964, e8K_2568, e8K_1778, e8K_2459, e8K_1390, e8K_2509, e8K_2438]
theorem e8ok_2443 : CheckData e8C_2443 e8K_2443 e8P_2443 e8G_2443 e8Ct_2443 e8Kt_2443 e8Q_2443 e8H_2443 := by
  decide +kernel
theorem e8ca_2443 : e8cert.CheckAt ⟨2443, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2443
def e8Ct_2444 : Fin 10 → Mat 10 := ![e8C_1417, e8C_3300, e8C_1435, e8C_3614, e8C_2508, e8C_1433, e8C_2445, e8C_2437, e8C_1391, e8C_2512]
def e8Kt_2444 : Fin 10 → Fin 10 → ℕ := ![e8K_1417, e8K_3300, e8K_1435, e8K_3614, e8K_2508, e8K_1433, e8K_2445, e8K_2437, e8K_1391, e8K_2512]
theorem e8ok_2444 : CheckData e8C_2444 e8K_2444 e8P_2444 e8G_2444 e8Ct_2444 e8Kt_2444 e8Q_2444 e8H_2444 := by
  decide +kernel
theorem e8ca_2444 : e8cert.CheckAt ⟨2444, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2444
def e8Ct_2445 : Fin 10 → Mat 10 := ![e8C_1419, e8C_3302, e8C_1442, e8C_3906, e8C_2584, e8C_1484, e8C_1392, e8C_1496, e8C_2444, e8C_1771]
def e8Kt_2445 : Fin 10 → Fin 10 → ℕ := ![e8K_1419, e8K_3302, e8K_1442, e8K_3906, e8K_2584, e8K_1484, e8K_1392, e8K_1496, e8K_2444, e8K_1771]
theorem e8ok_2445 : CheckData e8C_2445 e8K_2445 e8P_2445 e8G_2445 e8Ct_2445 e8Kt_2445 e8Q_2445 e8H_2445 := by
  decide +kernel
theorem e8ca_2445 : e8cert.CheckAt ⟨2445, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2445
def e8Ct_2446 : Fin 10 → Mat 10 := ![e8C_1420, e8C_3404, e8C_1445, e8C_3965, e8C_1795, e8C_1782, e8C_2525, e8C_2450, e8C_1393, e8C_1392]
def e8Kt_2446 : Fin 10 → Fin 10 → ℕ := ![e8K_1420, e8K_3404, e8K_1445, e8K_3965, e8K_1795, e8K_1782, e8K_2525, e8K_2450, e8K_1393, e8K_1392]
theorem e8ok_2446 : CheckData e8C_2446 e8K_2446 e8P_2446 e8G_2446 e8Ct_2446 e8Kt_2446 e8Q_2446 e8H_2446 := by
  decide +kernel
theorem e8ca_2446 : e8cert.CheckAt ⟨2446, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2446
def e8Ct_2447 : Fin 10 → Mat 10 := ![e8C_1421, e8C_1393, e8C_2526, e8C_3966, e8C_1663, e8C_2561, e8C_3394, e8C_1396, e8C_3404, e8C_2052]
def e8Kt_2447 : Fin 10 → Fin 10 → ℕ := ![e8K_1421, e8K_1393, e8K_2526, e8K_3966, e8K_1663, e8K_2561, e8K_3394, e8K_1396, e8K_3404, e8K_2052]
theorem e8ok_2447 : CheckData e8C_2447 e8K_2447 e8P_2447 e8G_2447 e8Ct_2447 e8Kt_2447 e8Q_2447 e8H_2447 := by
  decide +kernel
theorem e8ca_2447 : e8cert.CheckAt ⟨2447, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2447
def e8Ct_2448 : Fin 10 → Mat 10 := ![e8C_2483, e8C_3966, e8C_2527, e8C_1393, e8C_3007, e8C_3003, e8C_3967, e8C_1398, e8C_3965, e8C_2407]
def e8Kt_2448 : Fin 10 → Fin 10 → ℕ := ![e8K_2483, e8K_3966, e8K_2527, e8K_1393, e8K_3007, e8K_3003, e8K_3967, e8K_1398, e8K_3965, e8K_2407]
theorem e8ok_2448 : CheckData e8C_2448 e8K_2448 e8P_2448 e8G_2448 e8Ct_2448 e8Kt_2448 e8Q_2448 e8H_2448 := by
  decide +kernel
theorem e8ca_2448 : e8cert.CheckAt ⟨2448, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2448
def e8Ct_2449 : Fin 10 → Mat 10 := ![e8C_1423, e8C_3394, e8C_1452, e8C_3967, e8C_1790, e8C_1779, e8C_1393, e8C_2459, e8C_2543, e8C_1789]
def e8Kt_2449 : Fin 10 → Fin 10 → ℕ := ![e8K_1423, e8K_3394, e8K_1452, e8K_3967, e8K_1790, e8K_1779, e8K_1393, e8K_2459, e8K_2543, e8K_1789]
theorem e8ok_2449 : CheckData e8C_2449 e8K_2449 e8P_2449 e8G_2449 e8Ct_2449 e8Kt_2449 e8Q_2449 e8H_2449 := by
  decide +kernel
theorem e8ca_2449 : e8cert.CheckAt ⟨2449, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2449

theorem e8chunk48 : ∀ (i : ℕ) (h : i < 5739), 2400 ≤ i → i < 2450 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2400, e8ca_2401, e8ca_2402, e8ca_2403, e8ca_2404, e8ca_2405, e8ca_2406, e8ca_2407, e8ca_2408, e8ca_2409, e8ca_2410, e8ca_2411, e8ca_2412, e8ca_2413, e8ca_2414, e8ca_2415, e8ca_2416, e8ca_2417, e8ca_2418, e8ca_2419, e8ca_2420, e8ca_2421, e8ca_2422, e8ca_2423, e8ca_2424, e8ca_2425, e8ca_2426, e8ca_2427, e8ca_2428, e8ca_2429, e8ca_2430, e8ca_2431, e8ca_2432, e8ca_2433, e8ca_2434, e8ca_2435, e8ca_2436, e8ca_2437, e8ca_2438, e8ca_2439, e8ca_2440, e8ca_2441, e8ca_2442, e8ca_2443, e8ca_2444, e8ca_2445, e8ca_2446, e8ca_2447, e8ca_2448, e8ca_2449]

end QuiverMutation.COQ3
