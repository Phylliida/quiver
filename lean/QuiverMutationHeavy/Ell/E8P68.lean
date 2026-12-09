import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3400–3449 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3400 : Fin 10 → Mat 10 := ![e8C_3347, e8C_3320, e8C_2525, e8C_4961, e8C_3404, e8C_2760, e8C_3384, e8C_2521, e8C_3402, e8C_2120]
def e8Kt_3400 : Fin 10 → Fin 10 → ℕ := ![e8K_3347, e8K_3320, e8K_2525, e8K_4961, e8K_3404, e8K_2760, e8K_3384, e8K_2521, e8K_3402, e8K_2120]
theorem e8ok_3400 : CheckData e8C_3400 e8K_3400 e8P_3400 e8G_3400 e8Ct_3400 e8Kt_3400 e8Q_3400 e8H_3400 := by
  decide +kernel
theorem e8ca_3400 : e8cert.CheckAt ⟨3400, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3400
def e8Ct_3401 : Fin 10 → Mat 10 := ![e8C_4952, e8C_4962, e8C_2929, e8C_2121, e8C_3403, e8C_3406, e8C_3385, e8C_4804, e8C_4963, e8C_3220]
def e8Kt_3401 : Fin 10 → Fin 10 → ℕ := ![e8K_4952, e8K_4962, e8K_2929, e8K_2121, e8K_3403, e8K_3406, e8K_3385, e8K_4804, e8K_4963, e8K_3220]
theorem e8ok_3401 : CheckData e8C_3401 e8K_3401 e8P_3401 e8G_3401 e8Ct_3401 e8Kt_3401 e8Q_3401 e8H_3401 := by
  decide +kernel
theorem e8ca_3401 : e8cert.CheckAt ⟨3401, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3401
def e8Ct_3402 : Fin 10 → Mat 10 := ![e8C_3297, e8C_4908, e8C_2440, e8C_4963, e8C_2479, e8C_2441, e8C_3386, e8C_2470, e8C_2121, e8C_3400]
def e8Kt_3402 : Fin 10 → Fin 10 → ℕ := ![e8K_3297, e8K_4908, e8K_2440, e8K_4963, e8K_2479, e8K_2441, e8K_3386, e8K_2470, e8K_2121, e8K_3400]
theorem e8ok_3402 : CheckData e8C_3402 e8K_3402 e8P_3402 e8G_3402 e8Ct_3402 e8Kt_3402 e8Q_3402 e8H_3402 := by
  decide +kernel
theorem e8ca_3402 : e8cert.CheckAt ⟨3402, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3402
def e8Ct_3403 : Fin 10 → Mat 10 := ![e8C_3225, e8C_2625, e8C_4948, e8C_2123, e8C_3227, e8C_3407, e8C_2626, e8C_3401, e8C_3989, e8C_4946]
def e8Kt_3403 : Fin 10 → Fin 10 → ℕ := ![e8K_3225, e8K_2625, e8K_4948, e8K_2123, e8K_3227, e8K_3407, e8K_2626, e8K_3401, e8K_3989, e8K_4946]
theorem e8ok_3403 : CheckData e8C_3403 e8K_3403 e8P_3403 e8G_3403 e8Ct_3403 e8Kt_3403 e8Q_3403 e8H_3403 := by
  decide +kernel
theorem e8ca_3403 : e8cert.CheckAt ⟨3403, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3403
def e8Ct_3404 : Fin 10 → Mat 10 := ![e8C_3303, e8C_3322, e8C_2446, e8C_4964, e8C_2518, e8C_3408, e8C_2447, e8C_3400, e8C_2479, e8C_2124]
def e8Kt_3404 : Fin 10 → Fin 10 → ℕ := ![e8K_3303, e8K_3322, e8K_2446, e8K_4964, e8K_2518, e8K_3408, e8K_2447, e8K_3400, e8K_2479, e8K_2124]
theorem e8ok_3404 : CheckData e8C_3404 e8K_3404 e8P_3404 e8G_3404 e8Ct_3404 e8Kt_3404 e8Q_3404 e8H_3404 := by
  decide +kernel
theorem e8ca_3404 : e8cert.CheckAt ⟨3404, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3404
def e8Ct_3405 : Fin 10 → Mat 10 := ![e8C_2893, e8C_2369, e8C_2127, e8C_2127, e8C_3237, e8C_4423, e8C_3396, e8C_3365, e8C_3399, e8C_3234]
def e8Kt_3405 : Fin 10 → Fin 10 → ℕ := ![e8K_2893, e8K_2369, e8K_2127, e8K_2127, e8K_3237, e8K_4423, e8K_3396, e8K_3365, e8K_3399, e8K_3234]
theorem e8ok_3405 : CheckData e8C_3405 e8K_3405 e8P_3405 e8G_3405 e8Ct_3405 e8Kt_3405 e8Q_3405 e8H_3405 := by
  decide +kernel
theorem e8ca_3405 : e8cert.CheckAt ⟨3405, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3405
def e8Ct_3406 : Fin 10 → Mat 10 := ![e8C_4782, e8C_4965, e8C_2463, e8C_2128, e8C_3407, e8C_3361, e8C_3401, e8C_4040, e8C_3962, e8C_3235]
def e8Kt_3406 : Fin 10 → Fin 10 → ℕ := ![e8K_4782, e8K_4965, e8K_2463, e8K_2128, e8K_3407, e8K_3361, e8K_3401, e8K_4040, e8K_3962, e8K_3235]
theorem e8ok_3406 : CheckData e8C_3406 e8K_3406 e8P_3406 e8G_3406 e8Ct_3406 e8Kt_3406 e8Q_3406 e8H_3406 := by
  decide +kernel
theorem e8ca_3406 : e8cert.CheckAt ⟨3406, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3406
def e8Ct_3407 : Fin 10 → Mat 10 := ![e8C_3239, e8C_2629, e8C_4949, e8C_2129, e8C_3241, e8C_2630, e8C_3403, e8C_3406, e8C_4002, e8C_4947]
def e8Kt_3407 : Fin 10 → Fin 10 → ℕ := ![e8K_3239, e8K_2629, e8K_4949, e8K_2129, e8K_3241, e8K_2630, e8K_3403, e8K_3406, e8K_4002, e8K_4947]
theorem e8ok_3407 : CheckData e8C_3407 e8K_3407 e8P_3407 e8G_3407 e8Ct_3407 e8Kt_3407 e8Q_3407 e8H_3407 := by
  decide +kernel
theorem e8ca_3407 : e8cert.CheckAt ⟨3407, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3407
def e8Ct_3408 : Fin 10 → Mat 10 := ![e8C_3306, e8C_3323, e8C_2450, e8C_4966, e8C_2544, e8C_2451, e8C_3404, e8C_2760, e8C_2487, e8C_2130]
def e8Kt_3408 : Fin 10 → Fin 10 → ℕ := ![e8K_3306, e8K_3323, e8K_2450, e8K_4966, e8K_2544, e8K_2451, e8K_3404, e8K_2760, e8K_2487, e8K_2130]
theorem e8ok_3408 : CheckData e8C_3408 e8K_3408 e8P_3408 e8G_3408 e8Ct_3408 e8Kt_3408 e8Q_3408 e8H_3408 := by
  decide +kernel
theorem e8ca_3408 : e8cert.CheckAt ⟨3408, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3408
def e8Ct_3409 : Fin 10 → Mat 10 := ![e8C_3419, e8C_4548, e8C_3746, e8C_3889, e8C_2312, e8C_2188, e8C_3412, e8C_2133, e8C_4967, e8C_4149]
def e8Kt_3409 : Fin 10 → Fin 10 → ℕ := ![e8K_3419, e8K_4548, e8K_3746, e8K_3889, e8K_2312, e8K_2188, e8K_3412, e8K_2133, e8K_4967, e8K_4149]
theorem e8ok_3409 : CheckData e8C_3409 e8K_3409 e8P_3409 e8G_3409 e8Ct_3409 e8Kt_3409 e8Q_3409 e8H_3409 := by
  decide +kernel
theorem e8ca_3409 : e8cert.CheckAt ⟨3409, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3409
def e8Ct_3410 : Fin 10 → Mat 10 := ![e8C_3420, e8C_4549, e8C_3721, e8C_3890, e8C_2313, e8C_2189, e8C_2135, e8C_4968, e8C_2133, e8C_4969]
def e8Kt_3410 : Fin 10 → Fin 10 → ℕ := ![e8K_3420, e8K_4549, e8K_3721, e8K_3890, e8K_2313, e8K_2189, e8K_2135, e8K_4968, e8K_2133, e8K_4969]
theorem e8ok_3410 : CheckData e8C_3410 e8K_3410 e8P_3410 e8G_3410 e8Ct_3410 e8Kt_3410 e8Q_3410 e8H_3410 := by
  decide +kernel
theorem e8ca_3410 : e8cert.CheckAt ⟨3410, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3410
def e8Ct_3411 : Fin 10 → Mat 10 := ![e8C_4970, e8C_4844, e8C_3745, e8C_3891, e8C_2314, e8C_3505, e8C_3418, e8C_4971, e8C_4969, e8C_2133]
def e8Kt_3411 : Fin 10 → Fin 10 → ℕ := ![e8K_4970, e8K_4844, e8K_3745, e8K_3891, e8K_2314, e8K_3505, e8K_3418, e8K_4971, e8K_4969, e8K_2133]
theorem e8ok_3411 : CheckData e8C_3411 e8K_3411 e8P_3411 e8G_3411 e8Ct_3411 e8Kt_3411 e8Q_3411 e8H_3411 := by
  decide +kernel
theorem e8ca_3411 : e8cert.CheckAt ⟨3411, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3411
def e8Ct_3412 : Fin 10 → Mat 10 := ![e8C_3429, e8C_4550, e8C_3699, e8C_3892, e8C_2315, e8C_2191, e8C_2134, e8C_3409, e8C_4972, e8C_3977]
def e8Kt_3412 : Fin 10 → Fin 10 → ℕ := ![e8K_3429, e8K_4550, e8K_3699, e8K_3892, e8K_2315, e8K_2191, e8K_2134, e8K_3409, e8K_4972, e8K_3977]
theorem e8ok_3412 : CheckData e8C_3412 e8K_3412 e8P_3412 e8G_3412 e8Ct_3412 e8Kt_3412 e8Q_3412 e8H_3412 := by
  decide +kernel
theorem e8ca_3412 : e8cert.CheckAt ⟨3412, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3412
def e8Ct_3413 : Fin 10 → Mat 10 := ![e8C_2142, e8C_4551, e8C_3688, e8C_3893, e8C_2316, e8C_2192, e8C_4973, e8C_3415, e8C_2134, e8C_4974]
def e8Kt_3413 : Fin 10 → Fin 10 → ℕ := ![e8K_2142, e8K_4551, e8K_3688, e8K_3893, e8K_2316, e8K_2192, e8K_4973, e8K_3415, e8K_2134, e8K_4974]
theorem e8ok_3413 : CheckData e8C_3413 e8K_3413 e8P_3413 e8G_3413 e8Ct_3413 e8Kt_3413 e8Q_3413 e8H_3413 := by
  decide +kernel
theorem e8ca_3413 : e8cert.CheckAt ⟨3413, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3413
def e8Ct_3414 : Fin 10 → Mat 10 := ![e8C_2143, e8C_4975, e8C_3698, e8C_3894, e8C_2317, e8C_3512, e8C_4976, e8C_2136, e8C_4974, e8C_2134]
def e8Kt_3414 : Fin 10 → Fin 10 → ℕ := ![e8K_2143, e8K_4975, e8K_3698, e8K_3894, e8K_2317, e8K_3512, e8K_4976, e8K_2136, e8K_4974, e8K_2134]
theorem e8ok_3414 : CheckData e8C_3414 e8K_3414 e8P_3414 e8G_3414 e8Ct_3414 e8Kt_3414 e8Q_3414 e8H_3414 := by
  decide +kernel
theorem e8ca_3414 : e8cert.CheckAt ⟨3414, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3414
def e8Ct_3415 : Fin 10 → Mat 10 := ![e8C_2144, e8C_4553, e8C_3710, e8C_3895, e8C_2318, e8C_2194, e8C_4133, e8C_2135, e8C_3413, e8C_4977]
def e8Kt_3415 : Fin 10 → Fin 10 → ℕ := ![e8K_2144, e8K_4553, e8K_3710, e8K_3895, e8K_2318, e8K_2194, e8K_4133, e8K_2135, e8K_3413, e8K_4977]
theorem e8ok_3415 : CheckData e8C_3415 e8K_3415 e8P_3415 e8G_3415 e8Ct_3415 e8Kt_3415 e8Q_3415 e8H_3415 := by
  decide +kernel
theorem e8ca_3415 : e8cert.CheckAt ⟨3415, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3415
def e8Ct_3416 : Fin 10 → Mat 10 := ![e8C_2145, e8C_4978, e8C_3720, e8C_3896, e8C_2319, e8C_3516, e8C_4979, e8C_4977, e8C_2136, e8C_2135]
def e8Kt_3416 : Fin 10 → Fin 10 → ℕ := ![e8K_2145, e8K_4978, e8K_3720, e8K_3896, e8K_2319, e8K_3516, e8K_4979, e8K_4977, e8K_2136, e8K_2135]
theorem e8ok_3416 : CheckData e8C_3416 e8K_3416 e8P_3416 e8G_3416 e8Ct_3416 e8Kt_3416 e8Q_3416 e8H_3416 := by
  decide +kernel
theorem e8ca_3416 : e8cert.CheckAt ⟨3416, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3416
def e8Ct_3417 : Fin 10 → Mat 10 := ![e8C_2146, e8C_2136, e8C_4980, e8C_3897, e8C_2320, e8C_4645, e8C_4878, e8C_4975, e8C_4978, e8C_3027]
def e8Kt_3417 : Fin 10 → Fin 10 → ℕ := ![e8K_2146, e8K_2136, e8K_4980, e8K_3897, e8K_2320, e8K_4645, e8K_4878, e8K_4975, e8K_4978, e8K_3027]
theorem e8ok_3417 : CheckData e8C_3417 e8K_3417 e8P_3417 e8G_3417 e8Ct_3417 e8Kt_3417 e8Q_3417 e8H_3417 := by
  decide +kernel
theorem e8ca_3417 : e8cert.CheckAt ⟨3417, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3417
def e8Ct_3418 : Fin 10 → Mat 10 := ![e8C_3442, e8C_4878, e8C_3744, e8C_3898, e8C_2321, e8C_3655, e8C_2136, e8C_4981, e8C_4979, e8C_3411]
def e8Kt_3418 : Fin 10 → Fin 10 → ℕ := ![e8K_3442, e8K_4878, e8K_3744, e8K_3898, e8K_2321, e8K_3655, e8K_2136, e8K_4981, e8K_4979, e8K_3411]
theorem e8ok_3418 : CheckData e8C_3418 e8K_3418 e8P_3418 e8G_3418 e8Ct_3418 e8Kt_3418 e8Q_3418 e8H_3418 := by
  decide +kernel
theorem e8ca_3418 : e8cert.CheckAt ⟨3418, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3418
def e8Ct_3419 : Fin 10 → Mat 10 := ![e8C_3422, e8C_4557, e8C_3750, e8C_4405, e8C_3462, e8C_3444, e8C_3409, e8C_2137, e8C_4982, e8C_4959]
def e8Kt_3419 : Fin 10 → Fin 10 → ℕ := ![e8K_3422, e8K_4557, e8K_3750, e8K_4405, e8K_3462, e8K_3444, e8K_3409, e8K_2137, e8K_4982, e8K_4959]
theorem e8ok_3419 : CheckData e8C_3419 e8K_3419 e8P_3419 e8G_3419 e8Ct_3419 e8Kt_3419 e8Q_3419 e8H_3419 := by
  decide +kernel
theorem e8ca_3419 : e8cert.CheckAt ⟨3419, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3419
def e8Ct_3420 : Fin 10 → Mat 10 := ![e8C_2139, e8C_4558, e8C_3724, e8C_4400, e8C_3463, e8C_3445, e8C_3410, e8C_4983, e8C_2137, e8C_4984]
def e8Kt_3420 : Fin 10 → Fin 10 → ℕ := ![e8K_2139, e8K_4558, e8K_3724, e8K_4400, e8K_3463, e8K_3445, e8K_3410, e8K_4983, e8K_2137, e8K_4984]
theorem e8ok_3420 : CheckData e8C_3420 e8K_3420 e8P_3420 e8G_3420 e8Ct_3420 e8Kt_3420 e8Q_3420 e8H_3420 := by
  decide +kernel
theorem e8ca_3420 : e8cert.CheckAt ⟨3420, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3420
def e8Ct_3421 : Fin 10 → Mat 10 := ![e8C_2140, e8C_3835, e8C_3749, e8C_4404, e8C_3464, e8C_3446, e8C_4970, e8C_3834, e8C_4984, e8C_2137]
def e8Kt_3421 : Fin 10 → Fin 10 → ℕ := ![e8K_2140, e8K_3835, e8K_3749, e8K_4404, e8K_3464, e8K_3446, e8K_4970, e8K_3834, e8K_4984, e8K_2137]
theorem e8ok_3421 : CheckData e8C_3421 e8K_3421 e8P_3421 e8G_3421 e8Ct_3421 e8Kt_3421 e8Q_3421 e8H_3421 := by
  decide +kernel
theorem e8ca_3421 : e8cert.CheckAt ⟨3421, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3421
def e8Ct_3422 : Fin 10 → Mat 10 := ![e8C_2138, e8C_4559, e8C_3753, e8C_4406, e8C_3465, e8C_3447, e8C_3429, e8C_3419, e8C_4985, e8C_4960]
def e8Kt_3422 : Fin 10 → Fin 10 → ℕ := ![e8K_2138, e8K_4559, e8K_3753, e8K_4406, e8K_3465, e8K_3447, e8K_3429, e8K_3419, e8K_4985, e8K_4960]
theorem e8ok_3422 : CheckData e8C_3422 e8K_3422 e8P_3422 e8G_3422 e8Ct_3422 e8Kt_3422 e8Q_3422 e8H_3422 := by
  decide +kernel
theorem e8ca_3422 : e8cert.CheckAt ⟨3422, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3422
def e8Ct_3423 : Fin 10 → Mat 10 := ![e8C_4986, e8C_4560, e8C_3755, e8C_4407, e8C_3466, e8C_3448, e8C_3430, e8C_3425, e8C_2138, e8C_4987]
def e8Kt_3423 : Fin 10 → Fin 10 → ℕ := ![e8K_4986, e8K_4560, e8K_3755, e8K_4407, e8K_3466, e8K_3448, e8K_3430, e8K_3425, e8K_2138, e8K_4987]
theorem e8ok_3423 : CheckData e8C_3423 e8K_3423 e8P_3423 e8G_3423 e8Ct_3423 e8Kt_3423 e8Q_3423 e8H_3423 := by
  decide +kernel
theorem e8ca_3423 : e8cert.CheckAt ⟨3423, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3423
def e8Ct_3424 : Fin 10 → Mat 10 := ![e8C_4960, e8C_4988, e8C_3754, e8C_4360, e8C_3467, e8C_3449, e8C_3431, e8C_3428, e8C_4989, e8C_2138]
def e8Kt_3424 : Fin 10 → Fin 10 → ℕ := ![e8K_4960, e8K_4988, e8K_3754, e8K_4360, e8K_3467, e8K_3449, e8K_3431, e8K_3428, e8K_4989, e8K_2138]
theorem e8ok_3424 : CheckData e8C_3424 e8K_3424 e8P_3424 e8G_3424 e8Ct_3424 e8Kt_3424 e8Q_3424 e8H_3424 := by
  decide +kernel
theorem e8ca_3424 : e8cert.CheckAt ⟨3424, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3424
def e8Ct_3425 : Fin 10 → Mat 10 := ![e8C_4134, e8C_4561, e8C_3726, e8C_4401, e8C_3468, e8C_3450, e8C_3436, e8C_2139, e8C_3423, e8C_3959]
def e8Kt_3425 : Fin 10 → Fin 10 → ℕ := ![e8K_4134, e8K_4561, e8K_3726, e8K_4401, e8K_3468, e8K_3450, e8K_3436, e8K_2139, e8K_3423, e8K_3959]
theorem e8ok_3425 : CheckData e8C_3425 e8K_3425 e8P_3425 e8G_3425 e8Ct_3425 e8Kt_3425 e8Q_3425 e8H_3425 := by
  decide +kernel
theorem e8ca_3425 : e8cert.CheckAt ⟨3425, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3425
def e8Ct_3426 : Fin 10 → Mat 10 := ![e8C_4984, e8C_4990, e8C_3725, e8C_4399, e8C_3469, e8C_3451, e8C_3439, e8C_4991, e8C_2140, e8C_2139]
def e8Kt_3426 : Fin 10 → Fin 10 → ℕ := ![e8K_4984, e8K_4990, e8K_3725, e8K_4399, e8K_3469, e8K_3451, e8K_3439, e8K_4991, e8K_2140, e8K_2139]
theorem e8ok_3426 : CheckData e8C_3426 e8K_3426 e8P_3426 e8G_3426 e8Ct_3426 e8Kt_3426 e8Q_3426 e8H_3426 := by
  decide +kernel
theorem e8ca_3426 : e8cert.CheckAt ⟨3426, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3426
def e8Ct_3427 : Fin 10 → Mat 10 := ![e8C_3835, e8C_2140, e8C_3478, e8C_3858, e8C_3470, e8C_3452, e8C_3831, e8C_2355, e8C_4990, e8C_3031]
def e8Kt_3427 : Fin 10 → Fin 10 → ℕ := ![e8K_3835, e8K_2140, e8K_3478, e8K_3858, e8K_3470, e8K_3452, e8K_3831, e8K_2355, e8K_4990, e8K_3031]
theorem e8ok_3427 : CheckData e8C_3427 e8K_3427 e8P_3427 e8G_3427 e8Ct_3427 e8Kt_3427 e8Q_3427 e8H_3427 := by
  decide +kernel
theorem e8ca_3427 : e8cert.CheckAt ⟨3427, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3427
def e8Ct_3428 : Fin 10 → Mat 10 := ![e8C_2354, e8C_2355, e8C_3752, e8C_3857, e8C_3471, e8C_3453, e8C_3443, e8C_2140, e8C_4992, e8C_3424]
def e8Kt_3428 : Fin 10 → Fin 10 → ℕ := ![e8K_2354, e8K_2355, e8K_3752, e8K_3857, e8K_3471, e8K_3453, e8K_3443, e8K_2140, e8K_4992, e8K_3424]
theorem e8ok_3428 : CheckData e8C_3428 e8K_3428 e8P_3428 e8G_3428 e8Ct_3428 e8Kt_3428 e8Q_3428 e8H_3428 := by
  decide +kernel
theorem e8ca_3428 : e8cert.CheckAt ⟨3428, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3428
def e8Ct_3429 : Fin 10 → Mat 10 := ![e8C_2141, e8C_4564, e8C_3702, e8C_4160, e8C_3472, e8C_2637, e8C_3412, e8C_3422, e8C_4033, e8C_3774]
def e8Kt_3429 : Fin 10 → Fin 10 → ℕ := ![e8K_2141, e8K_4564, e8K_3702, e8K_4160, e8K_3472, e8K_2637, e8K_3412, e8K_3422, e8K_4033, e8K_3774]
theorem e8ok_3429 : CheckData e8C_3429 e8K_3429 e8P_3429 e8G_3429 e8Ct_3429 e8Kt_3429 e8Q_3429 e8H_3429 := by
  decide +kernel
theorem e8ca_3429 : e8cert.CheckAt ⟨3429, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3429
def e8Ct_3430 : Fin 10 → Mat 10 := ![e8C_4993, e8C_4565, e8C_3704, e8C_4396, e8C_3473, e8C_3459, e8C_3432, e8C_3423, e8C_2141, e8C_4994]
def e8Kt_3430 : Fin 10 → Fin 10 → ℕ := ![e8K_4993, e8K_4565, e8K_3704, e8K_4396, e8K_3473, e8K_3459, e8K_3432, e8K_3423, e8K_2141, e8K_4994]
theorem e8ok_3430 : CheckData e8C_3430 e8K_3430 e8P_3430 e8G_3430 e8Ct_3430 e8Kt_3430 e8Q_3430 e8H_3430 := by
  decide +kernel
theorem e8ca_3430 : e8cert.CheckAt ⟨3430, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3430
def e8Ct_3431 : Fin 10 → Mat 10 := ![e8C_3774, e8C_4995, e8C_3703, e8C_4395, e8C_3474, e8C_2615, e8C_3435, e8C_3424, e8C_4467, e8C_2141]
def e8Kt_3431 : Fin 10 → Fin 10 → ℕ := ![e8K_3774, e8K_4995, e8K_3703, e8K_4395, e8K_3474, e8K_2615, e8K_3435, e8K_3424, e8K_4467, e8K_2141]
theorem e8ok_3431 : CheckData e8C_3431 e8K_3431 e8P_3431 e8G_3431 e8Ct_3431 e8Kt_3431 e8Q_3431 e8H_3431 := by
  decide +kernel
theorem e8ca_3431 : e8cert.CheckAt ⟨3431, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3431
def e8Ct_3432 : Fin 10 → Mat 10 := ![e8C_4114, e8C_4567, e8C_3690, e8C_4393, e8C_3475, e8C_3461, e8C_2142, e8C_3436, e8C_3430, e8C_3955]
def e8Kt_3432 : Fin 10 → Fin 10 → ℕ := ![e8K_4114, e8K_4567, e8K_3690, e8K_4393, e8K_3475, e8K_3461, e8K_2142, e8K_3436, e8K_3430, e8K_3955]
theorem e8ok_3432 : CheckData e8C_3432 e8K_3432 e8P_3432 e8G_3432 e8Ct_3432 e8Kt_3432 e8Q_3432 e8H_3432 := by
  decide +kernel
theorem e8ca_3432 : e8cert.CheckAt ⟨3432, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3432
def e8Ct_3433 : Fin 10 → Mat 10 := ![e8C_4974, e8C_4996, e8C_3689, e8C_4392, e8C_2863, e8C_2791, e8C_4997, e8C_3437, e8C_2143, e8C_2142]
def e8Kt_3433 : Fin 10 → Fin 10 → ℕ := ![e8K_4974, e8K_4996, e8K_3689, e8K_4392, e8K_2863, e8K_2791, e8K_4997, e8K_3437, e8K_2143, e8K_2142]
theorem e8ok_3433 : CheckData e8C_3433 e8K_3433 e8P_3433 e8G_3433 e8Ct_3433 e8Kt_3433 e8Q_3433 e8H_3433 := by
  decide +kernel
theorem e8ca_3433 : e8cert.CheckAt ⟨3433, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3433
def e8Ct_3434 : Fin 10 → Mat 10 := ![e8C_4975, e8C_2143, e8C_4998, e8C_4238, e8C_2857, e8C_4311, e8C_4962, e8C_2146, e8C_4996, e8C_3034]
def e8Kt_3434 : Fin 10 → Fin 10 → ℕ := ![e8K_4975, e8K_2143, e8K_4998, e8K_4238, e8K_2857, e8K_4311, e8K_4962, e8K_2146, e8K_4996, e8K_3034]
theorem e8ok_3434 : CheckData e8C_3434 e8K_3434 e8P_3434 e8G_3434 e8Ct_3434 e8Kt_3434 e8Q_3434 e8H_3434 := by
  decide +kernel
theorem e8ca_3434 : e8cert.CheckAt ⟨3434, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3434
def e8Ct_3435 : Fin 10 → Mat 10 := ![e8C_4804, e8C_4962, e8C_3701, e8C_4394, e8C_2862, e8C_2790, e8C_2143, e8C_3443, e8C_4999, e8C_3431]
def e8Kt_3435 : Fin 10 → Fin 10 → ℕ := ![e8K_4804, e8K_4962, e8K_3701, e8K_4394, e8K_2862, e8K_2790, e8K_2143, e8K_3443, e8K_4999, e8K_3431]
theorem e8ok_3435 : CheckData e8C_3435 e8K_3435 e8P_3435 e8G_3435 e8Ct_3435 e8Kt_3435 e8Q_3435 e8H_3435 := by
  decide +kernel
theorem e8ca_3435 : e8cert.CheckAt ⟨3435, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3435
def e8Ct_3436 : Fin 10 → Mat 10 := ![e8C_2596, e8C_4571, e8C_3712, e8C_4130, e8C_3476, e8C_2397, e8C_2144, e8C_3425, e8C_3432, e8C_2436]
def e8Kt_3436 : Fin 10 → Fin 10 → ℕ := ![e8K_2596, e8K_4571, e8K_3712, e8K_4130, e8K_3476, e8K_2397, e8K_2144, e8K_3425, e8K_3432, e8K_2436]
theorem e8ok_3436 : CheckData e8C_3436 e8K_3436 e8P_3436 e8G_3436 e8Ct_3436 e8Kt_3436 e8Q_3436 e8H_3436 := by
  decide +kernel
theorem e8ca_3436 : e8cert.CheckAt ⟨3436, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3436
def e8Ct_3437 : Fin 10 → Mat 10 := ![e8C_4977, e8C_5000, e8C_3711, e8C_4397, e8C_2864, e8C_2793, e8C_3958, e8C_2145, e8C_3433, e8C_2144]
def e8Kt_3437 : Fin 10 → Fin 10 → ℕ := ![e8K_4977, e8K_5000, e8K_3711, e8K_4397, e8K_2864, e8K_2793, e8K_3958, e8K_2145, e8K_3433, e8K_2144]
theorem e8ok_3437 : CheckData e8C_3437 e8K_3437 e8P_3437 e8G_3437 e8Ct_3437 e8Kt_3437 e8Q_3437 e8H_3437 := by
  decide +kernel
theorem e8ca_3437 : e8cert.CheckAt ⟨3437, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3437
def e8Ct_3438 : Fin 10 → Mat 10 := ![e8C_4978, e8C_2145, e8C_5001, e8C_4248, e8C_2858, e8C_4312, e8C_4662, e8C_5000, e8C_2146, e8C_3036]
def e8Kt_3438 : Fin 10 → Fin 10 → ℕ := ![e8K_4978, e8K_2145, e8K_5001, e8K_4248, e8K_2858, e8K_4312, e8K_4662, e8K_5000, e8K_2146, e8K_3036]
theorem e8ok_3438 : CheckData e8C_3438 e8K_3438 e8P_3438 e8G_3438 e8Ct_3438 e8Kt_3438 e8Q_3438 e8H_3438 := by
  decide +kernel
theorem e8ca_3438 : e8cert.CheckAt ⟨3438, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3438
def e8Ct_3439 : Fin 10 → Mat 10 := ![e8C_4540, e8C_4662, e8C_3723, e8C_4398, e8C_2860, e8C_2788, e8C_2145, e8C_5002, e8C_2147, e8C_3426]
def e8Kt_3439 : Fin 10 → Fin 10 → ℕ := ![e8K_4540, e8K_4662, e8K_3723, e8K_4398, e8K_2860, e8K_2788, e8K_2145, e8K_5002, e8K_2147, e8K_3426]
theorem e8ok_3439 : CheckData e8C_3439 e8K_3439 e8P_3439 e8G_3439 e8Ct_3439 e8Kt_3439 e8Q_3439 e8H_3439 := by
  decide +kernel
theorem e8ca_3439 : e8cert.CheckAt ⟨3439, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3439
def e8Ct_3440 : Fin 10 → Mat 10 := ![e8C_4980, e8C_2307, e8C_2146, e8C_4259, e8C_3350, e8C_3351, e8C_4900, e8C_4998, e8C_5001, e8C_3037]
def e8Kt_3440 : Fin 10 → Fin 10 → ℕ := ![e8K_4980, e8K_2307, e8K_2146, e8K_4259, e8K_3350, e8K_3351, e8K_4900, e8K_4998, e8K_5001, e8K_3037]
theorem e8ok_3440 : CheckData e8C_3440 e8K_3440 e8P_3440 e8G_3440 e8Ct_3440 e8Kt_3440 e8Q_3440 e8H_3440 := by
  decide +kernel
theorem e8ca_3440 : e8cert.CheckAt ⟨3440, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3440
def e8Ct_3441 : Fin 10 → Mat 10 := ![e8C_3279, e8C_2147, e8C_4900, e8C_4260, e8C_2856, e8C_4310, e8C_2146, e8C_3830, e8C_4662, e8C_3831]
def e8Kt_3441 : Fin 10 → Fin 10 → ℕ := ![e8K_3279, e8K_2147, e8K_4900, e8K_4260, e8K_2856, e8K_4310, e8K_2146, e8K_3830, e8K_4662, e8K_3831]
theorem e8ok_3441 : CheckData e8C_3441 e8K_3441 e8P_3441 e8G_3441 e8Ct_3441 e8Kt_3441 e8Q_3441 e8H_3441 := by
  decide +kernel
theorem e8ca_3441 : e8cert.CheckAt ⟨3441, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3441
def e8Ct_3442 : Fin 10 → Mat 10 := ![e8C_2147, e8C_3279, e8C_3742, e8C_4402, e8C_2861, e8C_2268, e8C_3418, e8C_3666, e8C_4540, e8C_4970]
def e8Kt_3442 : Fin 10 → Fin 10 → ℕ := ![e8K_2147, e8K_3279, e8K_3742, e8K_4402, e8K_2861, e8K_2268, e8K_3418, e8K_3666, e8K_4540, e8K_4970]
theorem e8ok_3442 : CheckData e8C_3442 e8K_3442 e8P_3442 e8G_3442 e8Ct_3442 e8Kt_3442 e8Q_3442 e8H_3442 := by
  decide +kernel
theorem e8ca_3442 : e8cert.CheckAt ⟨3442, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3442
def e8Ct_3443 : Fin 10 → Mat 10 := ![e8C_3224, e8C_3830, e8C_3748, e8C_4403, e8C_2859, e8C_2787, e8C_3435, e8C_2147, e8C_5003, e8C_3428]
def e8Kt_3443 : Fin 10 → Fin 10 → ℕ := ![e8K_3224, e8K_3830, e8K_3748, e8K_4403, e8K_2859, e8K_2787, e8K_3435, e8K_2147, e8K_5003, e8K_3428]
theorem e8ok_3443 : CheckData e8C_3443 e8K_3443 e8P_3443 e8G_3443 e8Ct_3443 e8Kt_3443 e8Q_3443 e8H_3443 := by
  decide +kernel
theorem e8ca_3443 : e8cert.CheckAt ⟨3443, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3443
def e8Ct_3444 : Fin 10 → Mat 10 := ![e8C_3447, e8C_4575, e8C_3665, e8C_3921, e8C_2363, e8C_2199, e8C_3419, e8C_2148, e8C_3986, e8C_4802]
def e8Kt_3444 : Fin 10 → Fin 10 → ℕ := ![e8K_3447, e8K_4575, e8K_3665, e8K_3921, e8K_2363, e8K_2199, e8K_3419, e8K_2148, e8K_3986, e8K_4802]
theorem e8ok_3444 : CheckData e8C_3444 e8K_3444 e8P_3444 e8G_3444 e8Ct_3444 e8Kt_3444 e8Q_3444 e8H_3444 := by
  decide +kernel
theorem e8ca_3444 : e8cert.CheckAt ⟨3444, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3444
def e8Ct_3445 : Fin 10 → Mat 10 := ![e8C_2150, e8C_4576, e8C_3656, e8C_3922, e8C_2364, e8C_2200, e8C_3420, e8C_4155, e8C_2148, e8C_3827]
def e8Kt_3445 : Fin 10 → Fin 10 → ℕ := ![e8K_2150, e8K_4576, e8K_3656, e8K_3922, e8K_2364, e8K_2200, e8K_3420, e8K_4155, e8K_2148, e8K_3827]
theorem e8ok_3445 : CheckData e8C_3445 e8K_3445 e8P_3445 e8G_3445 e8Ct_3445 e8Kt_3445 e8Q_3445 e8H_3445 := by
  decide +kernel
theorem e8ca_3445 : e8cert.CheckAt ⟨3445, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3445
def e8Ct_3446 : Fin 10 → Mat 10 := ![e8C_2151, e8C_5004, e8C_3664, e8C_3923, e8C_2365, e8C_3529, e8C_3421, e8C_5005, e8C_3827, e8C_2148]
def e8Kt_3446 : Fin 10 → Fin 10 → ℕ := ![e8K_2151, e8K_5004, e8K_3664, e8K_3923, e8K_2365, e8K_3529, e8K_3421, e8K_5005, e8K_3827, e8K_2148]
theorem e8ok_3446 : CheckData e8C_3446 e8K_3446 e8P_3446 e8G_3446 e8Ct_3446 e8Kt_3446 e8Q_3446 e8H_3446 := by
  decide +kernel
theorem e8ca_3446 : e8cert.CheckAt ⟨3446, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3446
def e8Ct_3447 : Fin 10 → Mat 10 := ![e8C_2149, e8C_4577, e8C_3668, e8C_4388, e8C_3487, e8C_3454, e8C_3422, e8C_3444, e8C_5006, e8C_5007]
def e8Kt_3447 : Fin 10 → Fin 10 → ℕ := ![e8K_2149, e8K_4577, e8K_3668, e8K_4388, e8K_3487, e8K_3454, e8K_3422, e8K_3444, e8K_5006, e8K_5007]
theorem e8ok_3447 : CheckData e8C_3447 e8K_3447 e8P_3447 e8G_3447 e8Ct_3447 e8Kt_3447 e8Q_3447 e8H_3447 := by
  decide +kernel
theorem e8ca_3447 : e8cert.CheckAt ⟨3447, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3447
def e8Ct_3448 : Fin 10 → Mat 10 := ![e8C_5008, e8C_4578, e8C_3670, e8C_4389, e8C_3488, e8C_3455, e8C_3423, e8C_3450, e8C_2149, e8C_5009]
def e8Kt_3448 : Fin 10 → Fin 10 → ℕ := ![e8K_5008, e8K_4578, e8K_3670, e8K_4389, e8K_3488, e8K_3455, e8K_3423, e8K_3450, e8K_2149, e8K_5009]
theorem e8ok_3448 : CheckData e8C_3448 e8K_3448 e8P_3448 e8G_3448 e8Ct_3448 e8Kt_3448 e8Q_3448 e8H_3448 := by
  decide +kernel
theorem e8ca_3448 : e8cert.CheckAt ⟨3448, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3448
def e8Ct_3449 : Fin 10 → Mat 10 := ![e8C_5007, e8C_5010, e8C_3669, e8C_4387, e8C_3489, e8C_3456, e8C_3424, e8C_3453, e8C_5011, e8C_2149]
def e8Kt_3449 : Fin 10 → Fin 10 → ℕ := ![e8K_5007, e8K_5010, e8K_3669, e8K_4387, e8K_3489, e8K_3456, e8K_3424, e8K_3453, e8K_5011, e8K_2149]
theorem e8ok_3449 : CheckData e8C_3449 e8K_3449 e8P_3449 e8G_3449 e8Ct_3449 e8Kt_3449 e8Q_3449 e8H_3449 := by
  decide +kernel
theorem e8ca_3449 : e8cert.CheckAt ⟨3449, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3449

theorem e8chunk68 : ∀ (i : ℕ) (h : i < 5739), 3400 ≤ i → i < 3450 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3400, e8ca_3401, e8ca_3402, e8ca_3403, e8ca_3404, e8ca_3405, e8ca_3406, e8ca_3407, e8ca_3408, e8ca_3409, e8ca_3410, e8ca_3411, e8ca_3412, e8ca_3413, e8ca_3414, e8ca_3415, e8ca_3416, e8ca_3417, e8ca_3418, e8ca_3419, e8ca_3420, e8ca_3421, e8ca_3422, e8ca_3423, e8ca_3424, e8ca_3425, e8ca_3426, e8ca_3427, e8ca_3428, e8ca_3429, e8ca_3430, e8ca_3431, e8ca_3432, e8ca_3433, e8ca_3434, e8ca_3435, e8ca_3436, e8ca_3437, e8ca_3438, e8ca_3439, e8ca_3440, e8ca_3441, e8ca_3442, e8ca_3443, e8ca_3444, e8ca_3445, e8ca_3446, e8ca_3447, e8ca_3448, e8ca_3449]

end QuiverMutation.COQ3
