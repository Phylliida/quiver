import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3300–3349 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3300 : Fin 10 → Mat 10 := ![e8C_2073, e8C_2444, e8C_3360, e8C_3354, e8C_3342, e8C_2498, e8C_3302, e8C_3294, e8C_2050, e8C_4906]
def e8Kt_3300 : Fin 10 → Fin 10 → ℕ := ![e8K_2073, e8K_2444, e8K_3360, e8K_3354, e8K_3342, e8K_2498, e8K_3302, e8K_3294, e8K_2050, e8K_4906]
theorem e8ok_3300 : CheckData e8C_3300 e8K_3300 e8P_3300 e8G_3300 e8Ct_3300 e8Kt_3300 e8Q_3300 e8H_3300 := by
  decide +kernel
theorem e8ca_3300 : e8cert.CheckAt ⟨3300, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3300
def e8Ct_3301 : Fin 10 → Mat 10 := ![e8C_2074, e8C_2113, e8C_2621, e8C_3355, e8C_3341, e8C_2104, e8C_3305, e8C_3295, e8C_3357, e8C_2050]
def e8Kt_3301 : Fin 10 → Fin 10 → ℕ := ![e8K_2074, e8K_2113, e8K_2621, e8K_3355, e8K_3341, e8K_2104, e8K_3305, e8K_3295, e8K_3357, e8K_2050]
theorem e8ok_3301 : CheckData e8C_3301 e8K_3301 e8P_3301 e8G_3301 e8Ct_3301 e8Kt_3301 e8Q_3301 e8H_3301 := by
  decide +kernel
theorem e8ca_3301 : e8cert.CheckAt ⟨3301, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3301
def e8Ct_3302 : Fin 10 → Mat 10 := ![e8C_2075, e8C_2445, e8C_3367, e8C_4862, e8C_3337, e8C_2577, e8C_2051, e8C_2591, e8C_3300, e8C_3308]
def e8Kt_3302 : Fin 10 → Fin 10 → ℕ := ![e8K_2075, e8K_2445, e8K_3367, e8K_4862, e8K_3337, e8K_2577, e8K_2051, e8K_2591, e8K_3300, e8K_3308]
theorem e8ok_3302 : CheckData e8C_3302 e8K_3302 e8P_3302 e8G_3302 e8Ct_3302 e8Kt_3302 e8Q_3302 e8H_3302 := by
  decide +kernel
theorem e8ca_3302 : e8cert.CheckAt ⟨3302, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3302
def e8Ct_3303 : Fin 10 → Mat 10 := ![e8C_2076, e8C_3404, e8C_3322, e8C_4907, e8C_2479, e8C_2554, e8C_4908, e8C_3306, e8C_2052, e8C_2051]
def e8Kt_3303 : Fin 10 → Fin 10 → ℕ := ![e8K_2076, e8K_3404, e8K_3322, e8K_4907, e8K_2479, e8K_2554, e8K_4908, e8K_3306, e8K_2052, e8K_2051]
theorem e8ok_3303 : CheckData e8C_3303 e8K_3303 e8P_3303 e8G_3303 e8Ct_3303 e8Kt_3303 e8Q_3303 e8H_3303 := by
  decide +kernel
theorem e8ca_3303 : e8cert.CheckAt ⟨3303, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3303
def e8Ct_3304 : Fin 10 → Mat 10 := ![e8C_3338, e8C_4909, e8C_4704, e8C_2052, e8C_3993, e8C_4091, e8C_4775, e8C_2055, e8C_4907, e8C_3265]
def e8Kt_3304 : Fin 10 → Fin 10 → ℕ := ![e8K_3338, e8K_4909, e8K_4704, e8K_2052, e8K_3993, e8K_4091, e8K_4775, e8K_2055, e8K_4907, e8K_3265]
theorem e8ok_3304 : CheckData e8C_3304 e8K_3304 e8P_3304 e8G_3304 e8Ct_3304 e8Kt_3304 e8Q_3304 e8H_3304 := by
  decide +kernel
theorem e8ca_3304 : e8cert.CheckAt ⟨3304, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3304
def e8Ct_3305 : Fin 10 → Mat 10 := ![e8C_2078, e8C_3392, e8C_3316, e8C_4775, e8C_2482, e8C_2562, e8C_2052, e8C_3313, e8C_4776, e8C_3301]
def e8Kt_3305 : Fin 10 → Fin 10 → ℕ := ![e8K_2078, e8K_3392, e8K_3316, e8K_4775, e8K_2482, e8K_2562, e8K_2052, e8K_3313, e8K_4776, e8K_3301]
theorem e8ok_3305 : CheckData e8C_3305 e8K_3305 e8P_3305 e8G_3305 e8Ct_3305 e8Kt_3305 e8Q_3305 e8H_3305 := by
  decide +kernel
theorem e8ca_3305 : e8cert.CheckAt ⟨3305, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3305
def e8Ct_3306 : Fin 10 → Mat 10 := ![e8C_2079, e8C_3408, e8C_3323, e8C_4910, e8C_2487, e8C_2570, e8C_3312, e8C_2054, e8C_3303, e8C_2053]
def e8Kt_3306 : Fin 10 → Fin 10 → ℕ := ![e8K_2079, e8K_3408, e8K_3323, e8K_4910, e8K_2487, e8K_2570, e8K_3312, e8K_2054, e8K_3303, e8K_2053]
theorem e8ok_3306 : CheckData e8C_3306 e8K_3306 e8P_3306 e8G_3306 e8Ct_3306 e8Kt_3306 e8Q_3306 e8H_3306 := by
  decide +kernel
theorem e8ca_3306 : e8cert.CheckAt ⟨3306, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3306
def e8Ct_3307 : Fin 10 → Mat 10 := ![e8C_3344, e8C_4911, e8C_4912, e8C_2054, e8C_4006, e8C_4110, e8C_4913, e8C_4910, e8C_2055, e8C_3267]
def e8Kt_3307 : Fin 10 → Fin 10 → ℕ := ![e8K_3344, e8K_4911, e8K_4912, e8K_2054, e8K_4006, e8K_4110, e8K_4913, e8K_4910, e8K_2055, e8K_3267]
theorem e8ok_3307 : CheckData e8C_3307 e8K_3307 e8P_3307 e8G_3307 e8Ct_3307 e8Kt_3307 e8Q_3307 e8H_3307 := by
  decide +kernel
theorem e8ca_3307 : e8cert.CheckAt ⟨3307, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3307
def e8Ct_3308 : Fin 10 → Mat 10 := ![e8C_2081, e8C_4908, e8C_3302, e8C_4913, e8C_2490, e8C_2578, e8C_2054, e8C_4906, e8C_2056, e8C_3297]
def e8Kt_3308 : Fin 10 → Fin 10 → ℕ := ![e8K_2081, e8K_4908, e8K_3302, e8K_4913, e8K_2490, e8K_2578, e8K_2054, e8K_4906, e8K_2056, e8K_3297]
theorem e8ok_3308 : CheckData e8C_3308 e8K_3308 e8P_3308 e8G_3308 e8Ct_3308 e8Kt_3308 e8Q_3308 e8H_3308 := by
  decide +kernel
theorem e8ca_3308 : e8cert.CheckAt ⟨3308, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3308
def e8Ct_3309 : Fin 10 → Mat 10 := ![e8C_3349, e8C_2055, e8C_4914, e8C_2455, e8C_4302, e8C_4127, e8C_4915, e8C_4909, e8C_4911, e8C_2410]
def e8Kt_3309 : Fin 10 → Fin 10 → ℕ := ![e8K_3349, e8K_2055, e8K_4914, e8K_2455, e8K_4302, e8K_4127, e8K_4915, e8K_4909, e8K_4911, e8K_2410]
theorem e8ok_3309 : CheckData e8C_3309 e8K_3309 e8P_3309 e8G_3309 e8Ct_3309 e8Kt_3309 e8Q_3309 e8H_3309 := by
  decide +kernel
theorem e8ca_3309 : e8cert.CheckAt ⟨3309, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3309
def e8Ct_3310 : Fin 10 → Mat 10 := ![e8C_2915, e8C_4914, e8C_2055, e8C_2590, e8C_4020, e8C_4286, e8C_4916, e8C_4704, e8C_4912, e8C_3268]
def e8Kt_3310 : Fin 10 → Fin 10 → ℕ := ![e8K_2915, e8K_4914, e8K_2055, e8K_2590, e8K_4020, e8K_4286, e8K_4916, e8K_4704, e8K_4912, e8K_3268]
theorem e8ok_3310 : CheckData e8C_3310 e8K_3310 e8P_3310 e8G_3310 e8Ct_3310 e8Kt_3310 e8Q_3310 e8H_3310 := by
  decide +kernel
theorem e8ca_3310 : e8cert.CheckAt ⟨3310, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3310
def e8Ct_3311 : Fin 10 → Mat 10 := ![e8C_3352, e8C_4864, e8C_4916, e8C_2056, e8C_4021, e8C_4126, e8C_2055, e8C_4813, e8C_4913, e8C_4814]
def e8Kt_3311 : Fin 10 → Fin 10 → ℕ := ![e8K_3352, e8K_4864, e8K_4916, e8K_2056, e8K_4021, e8K_4126, e8K_2055, e8K_4813, e8K_4913, e8K_4814]
theorem e8ok_3311 : CheckData e8C_3311 e8K_3311 e8P_3311 e8G_3311 e8Ct_3311 e8Kt_3311 e8Q_3311 e8H_3311 := by
  decide +kernel
theorem e8ca_3311 : e8cert.CheckAt ⟨3311, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3311
def e8Ct_3312 : Fin 10 → Mat 10 := ![e8C_2085, e8C_2056, e8C_3306, e8C_4746, e8C_2498, e8C_2592, e8C_2456, e8C_4906, e8C_4908, e8C_2441]
def e8Kt_3312 : Fin 10 → Fin 10 → ℕ := ![e8K_2085, e8K_2056, e8K_3306, e8K_4746, e8K_2498, e8K_2592, e8K_2456, e8K_4906, e8K_4908, e8K_2441]
theorem e8ok_3312 : CheckData e8C_3312 e8K_3312 e8P_3312 e8G_3312 e8Ct_3312 e8Kt_3312 e8Q_3312 e8H_3312 := by
  decide +kernel
theorem e8ca_3312 : e8cert.CheckAt ⟨3312, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3312
def e8Ct_3313 : Fin 10 → Mat 10 := ![e8C_2086, e8C_4904, e8C_3296, e8C_4813, e8C_2499, e8C_2593, e8C_3305, e8C_2056, e8C_4901, e8C_3299]
def e8Kt_3313 : Fin 10 → Fin 10 → ℕ := ![e8K_2086, e8K_4904, e8K_3296, e8K_4813, e8K_2499, e8K_2593, e8K_3305, e8K_2056, e8K_4901, e8K_3299]
theorem e8ok_3313 : CheckData e8C_3313 e8K_3313 e8P_3313 e8G_3313 e8Ct_3313 e8Kt_3313 e8Q_3313 e8H_3313 := by
  decide +kernel
theorem e8ca_3313 : e8cert.CheckAt ⟨3313, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3313
def e8Ct_3314 : Fin 10 → Mat 10 := ![e8C_2087, e8C_2460, e8C_3384, e8C_3196, e8C_2473, e8C_3320, e8C_3294, e8C_3316, e8C_2057, e8C_4776]
def e8Kt_3314 : Fin 10 → Fin 10 → ℕ := ![e8K_2087, e8K_2460, e8K_3384, e8K_3196, e8K_2473, e8K_3320, e8K_3294, e8K_3316, e8K_2057, e8K_4776]
theorem e8ok_3314 : CheckData e8C_3314 e8K_3314 e8P_3314 e8G_3314 e8Ct_3314 e8Kt_3314 e8Q_3314 e8H_3314 := by
  decide +kernel
theorem e8ca_3314 : e8cert.CheckAt ⟨3314, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3314
def e8Ct_3315 : Fin 10 → Mat 10 := ![e8C_2088, e8C_3388, e8C_3388, e8C_3187, e8C_3319, e8C_3321, e8C_3295, e8C_3319, e8C_4772, e8C_2057]
def e8Kt_3315 : Fin 10 → Fin 10 → ℕ := ![e8K_2088, e8K_3388, e8K_3388, e8K_3187, e8K_3319, e8K_3321, e8K_3295, e8K_3319, e8K_4772, e8K_2057]
theorem e8ok_3315 : CheckData e8C_3315 e8K_3315 e8P_3315 e8G_3315 e8Ct_3315 e8Kt_3315 e8Q_3315 e8H_3315 := by
  decide +kernel
theorem e8ca_3315 : e8cert.CheckAt ⟨3315, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3315
def e8Ct_3316 : Fin 10 → Mat 10 := ![e8C_2089, e8C_2462, e8C_3394, e8C_4779, e8C_2621, e8C_2561, e8C_3296, e8C_2058, e8C_3314, e8C_3305]
def e8Kt_3316 : Fin 10 → Fin 10 → ℕ := ![e8K_2089, e8K_2462, e8K_3394, e8K_4779, e8K_2621, e8K_2561, e8K_3296, e8K_2058, e8K_3314, e8K_3305]
theorem e8ok_3316 : CheckData e8C_3316 e8K_3316 e8P_3316 e8G_3316 e8Ct_3316 e8Kt_3316 e8Q_3316 e8H_3316 := by
  decide +kernel
theorem e8ca_3316 : e8cert.CheckAt ⟨3316, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3316
def e8Ct_3317 : Fin 10 → Mat 10 := ![e8C_2090, e8C_2121, e8C_2642, e8C_4917, e8C_2118, e8C_2529, e8C_3297, e8C_3392, e8C_2059, e8C_2058]
def e8Kt_3317 : Fin 10 → Fin 10 → ℕ := ![e8K_2090, e8K_2121, e8K_2642, e8K_4917, e8K_2118, e8K_2529, e8K_3297, e8K_3392, e8K_2059, e8K_2058]
theorem e8ok_3317 : CheckData e8C_3317 e8K_3317 e8P_3317 e8G_3317 e8Ct_3317 e8Kt_3317 e8Q_3317 e8H_3317 := by
  decide +kernel
theorem e8ca_3317 : e8cert.CheckAt ⟨3317, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3317
def e8Ct_3318 : Fin 10 → Mat 10 := ![e8C_3364, e8C_4782, e8C_4689, e8C_2059, e8C_4041, e8C_4066, e8C_3298, e8C_3198, e8C_4917, e8C_3272]
def e8Kt_3318 : Fin 10 → Fin 10 → ℕ := ![e8K_3364, e8K_4782, e8K_4689, e8K_2059, e8K_4041, e8K_4066, e8K_3298, e8K_3198, e8K_4917, e8K_3272]
theorem e8ok_3318 : CheckData e8C_3318 e8K_3318 e8P_3318 e8G_3318 e8Ct_3318 e8Kt_3318 e8Q_3318 e8H_3318 := by
  decide +kernel
theorem e8ca_3318 : e8cert.CheckAt ⟨3318, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3318
def e8Ct_3319 : Fin 10 → Mat 10 := ![e8C_2092, e8C_3315, e8C_2510, e8C_3198, e8C_2092, e8C_2537, e8C_3299, e8C_2059, e8C_3332, e8C_3315]
def e8Kt_3319 : Fin 10 → Fin 10 → ℕ := ![e8K_2092, e8K_3315, e8K_2510, e8K_3198, e8K_2092, e8K_2537, e8K_3299, e8K_2059, e8K_3332, e8K_3315]
theorem e8ok_3319 : CheckData e8C_3319 e8K_3319 e8P_3319 e8G_3319 e8Ct_3319 e8Kt_3319 e8Q_3319 e8H_3319 := by
  decide +kernel
theorem e8ca_3319 : e8cert.CheckAt ⟨3319, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3319
def e8Ct_3320 : Fin 10 → Mat 10 := ![e8C_2093, e8C_2464, e8C_3400, e8C_4556, e8C_2490, e8C_3322, e8C_2498, e8C_3314, e8C_2060, e8C_4908]
def e8Kt_3320 : Fin 10 → Fin 10 → ℕ := ![e8K_2093, e8K_2464, e8K_3400, e8K_4556, e8K_2490, e8K_3322, e8K_2498, e8K_3314, e8K_2060, e8K_4908]
theorem e8ok_3320 : CheckData e8C_3320 e8K_3320 e8P_3320 e8G_3320 e8Ct_3320 e8Kt_3320 e8Q_3320 e8H_3320 := by
  decide +kernel
theorem e8ca_3320 : e8cert.CheckAt ⟨3320, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3320
def e8Ct_3321 : Fin 10 → Mat 10 := ![e8C_2094, e8C_2111, e8C_2618, e8C_4548, e8C_2103, e8C_2521, e8C_2104, e8C_3315, e8C_3347, e8C_2060]
def e8Kt_3321 : Fin 10 → Fin 10 → ℕ := ![e8K_2094, e8K_2111, e8K_2618, e8K_4548, e8K_2103, e8K_2521, e8K_2104, e8K_3315, e8K_3347, e8K_2060]
theorem e8ok_3321 : CheckData e8C_3321 e8K_3321 e8P_3321 e8G_3321 e8Ct_3321 e8Kt_3321 e8Q_3321 e8H_3321 := by
  decide +kernel
theorem e8ca_3321 : e8cert.CheckAt ⟨3321, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3321
def e8Ct_3322 : Fin 10 → Mat 10 := ![e8C_2095, e8C_2465, e8C_3404, e8C_4873, e8C_2554, e8C_2061, e8C_3323, e8C_2561, e8C_3320, e8C_3303]
def e8Kt_3322 : Fin 10 → Fin 10 → ℕ := ![e8K_2095, e8K_2465, e8K_3404, e8K_4873, e8K_2554, e8K_2061, e8K_3323, e8K_2561, e8K_3320, e8K_3303]
theorem e8ok_3322 : CheckData e8C_3322 e8K_3322 e8P_3322 e8G_3322 e8Ct_3322 e8Kt_3322 e8Q_3322 e8H_3322 := by
  decide +kernel
theorem e8ca_3322 : e8cert.CheckAt ⟨3322, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3322
def e8Ct_3323 : Fin 10 → Mat 10 := ![e8C_2096, e8C_2466, e8C_3408, e8C_4881, e8C_2570, e8C_2064, e8C_2577, e8C_3322, e8C_2498, e8C_3306]
def e8Kt_3323 : Fin 10 → Fin 10 → ℕ := ![e8K_2096, e8K_2466, e8K_3408, e8K_4881, e8K_2570, e8K_2064, e8K_2577, e8K_3322, e8K_2498, e8K_3306]
theorem e8ok_3323 : CheckData e8C_3323 e8K_3323 e8P_3323 e8G_3323 e8Ct_3323 e8Kt_3323 e8Q_3323 e8H_3323 := by
  decide +kernel
theorem e8ca_3323 : e8cert.CheckAt ⟨3323, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3323
def e8Ct_3324 : Fin 10 → Mat 10 := ![e8C_4901, e8C_3294, e8C_2604, e8C_4918, e8C_3384, e8C_3360, e8C_3334, e8C_2593, e8C_3326, e8C_2067]
def e8Kt_3324 : Fin 10 → Fin 10 → ℕ := ![e8K_4901, e8K_3294, e8K_2604, e8K_4918, e8K_3384, e8K_3360, e8K_3334, e8K_2593, e8K_3326, e8K_2067]
theorem e8ok_3324 : CheckData e8C_3324 e8K_3324 e8P_3324 e8G_3324 e8Ct_3324 e8Kt_3324 e8Q_3324 e8H_3324 := by
  decide +kernel
theorem e8ca_3324 : e8cert.CheckAt ⟨3324, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3324
def e8Ct_3325 : Fin 10 → Mat 10 := ![e8C_3976, e8C_4276, e8C_2902, e8C_2068, e8C_3385, e8C_3361, e8C_3335, e8C_4426, e8C_4919, e8C_3121]
def e8Kt_3325 : Fin 10 → Fin 10 → ℕ := ![e8K_3976, e8K_4276, e8K_2902, e8K_2068, e8K_3385, e8K_3361, e8K_3335, e8K_4426, e8K_4919, e8K_3121]
theorem e8ok_3325 : CheckData e8C_3325 e8K_3325 e8P_3325 e8G_3325 e8Ct_3325 e8Kt_3325 e8Q_3325 e8H_3325 := by
  decide +kernel
theorem e8ca_3325 : e8cert.CheckAt ⟨3325, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3325
def e8Ct_3326 : Fin 10 → Mat 10 := ![e8C_4902, e8C_4901, e8C_2509, e8C_4919, e8C_3386, e8C_3362, e8C_2499, e8C_3333, e8C_2068, e8C_3324]
def e8Kt_3326 : Fin 10 → Fin 10 → ℕ := ![e8K_4902, e8K_4901, e8K_2509, e8K_4919, e8K_3386, e8K_3362, e8K_2499, e8K_3333, e8K_2068, e8K_3324]
theorem e8ok_3326 : CheckData e8C_3326 e8K_3326 e8P_3326 e8G_3326 e8Ct_3326 e8Kt_3326 e8Q_3326 e8H_3326 := by
  decide +kernel
theorem e8ca_3326 : e8cert.CheckAt ⟨3326, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3326
def e8Ct_3327 : Fin 10 → Mat 10 := ![e8C_3998, e8C_4920, e8C_2903, e8C_2070, e8C_3387, e8C_3363, e8C_3591, e8C_3594, e8C_2071, e8C_3123]
def e8Kt_3327 : Fin 10 → Fin 10 → ℕ := ![e8K_3998, e8K_4920, e8K_2903, e8K_2070, e8K_3387, e8K_3363, e8K_3591, e8K_3594, e8K_2071, e8K_3123]
theorem e8ok_3327 : CheckData e8C_3327 e8K_3327 e8P_3327 e8G_3327 e8Ct_3327 e8Kt_3327 e8Q_3327 e8H_3327 := by
  decide +kernel
theorem e8ca_3327 : e8cert.CheckAt ⟨3327, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3327
def e8Ct_3328 : Fin 10 → Mat 10 := ![e8C_4904, e8C_3295, e8C_2603, e8C_3594, e8C_3388, e8C_2621, e8C_3348, e8C_2070, e8C_3333, e8C_2593]
def e8Kt_3328 : Fin 10 → Fin 10 → ℕ := ![e8K_4904, e8K_3295, e8K_2603, e8K_3594, e8K_3388, e8K_2621, e8K_3348, e8K_2070, e8K_3333, e8K_2593]
theorem e8ok_3328 : CheckData e8C_3328 e8K_3328 e8P_3328 e8G_3328 e8Ct_3328 e8Kt_3328 e8Q_3328 e8H_3328 := by
  decide +kernel
theorem e8ca_3328 : e8cert.CheckAt ⟨3328, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3328
def e8Ct_3329 : Fin 10 → Mat 10 := ![e8C_2071, e8C_4424, e8C_4363, e8C_3298, e8C_4427, e8C_3364, e8C_3996, e8C_2872, e8C_3998, e8C_3124]
def e8Kt_3329 : Fin 10 → Fin 10 → ℕ := ![e8K_2071, e8K_4424, e8K_4363, e8K_3298, e8K_4427, e8K_3364, e8K_3996, e8K_2872, e8K_3998, e8K_3124]
theorem e8ok_3329 : CheckData e8C_3329 e8K_3329 e8P_3329 e8G_3329 e8Ct_3329 e8Kt_3329 e8Q_3329 e8H_3329 := by
  decide +kernel
theorem e8ca_3329 : e8cert.CheckAt ⟨3329, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3329
def e8Ct_3330 : Fin 10 → Mat 10 := ![e8C_4921, e8C_2071, e8C_4230, e8C_2472, e8C_3390, e8C_3365, e8C_3905, e8C_4422, e8C_4920, e8C_2228]
def e8Kt_3330 : Fin 10 → Fin 10 → ℕ := ![e8K_4921, e8K_2071, e8K_4230, e8K_2472, e8K_3390, e8K_3365, e8K_3905, e8K_4422, e8K_4920, e8K_2228]
theorem e8ok_3330 : CheckData e8C_3330 e8K_3330 e8P_3330 e8G_3330 e8Ct_3330 e8Kt_3330 e8Q_3330 e8H_3330 := by
  decide +kernel
theorem e8ca_3330 : e8cert.CheckAt ⟨3330, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3330
def e8Ct_3331 : Fin 10 → Mat 10 := ![e8C_2872, e8C_4416, e8C_2906, e8C_2072, e8C_3391, e8C_3366, e8C_3797, e8C_2071, e8C_3800, e8C_4426]
def e8Kt_3331 : Fin 10 → Fin 10 → ℕ := ![e8K_2872, e8K_4416, e8K_2906, e8K_2072, e8K_3391, e8K_3366, e8K_3797, e8K_2071, e8K_3800, e8K_4426]
theorem e8ok_3331 : CheckData e8C_3331 e8K_3331 e8P_3331 e8G_3331 e8Ct_3331 e8Kt_3331 e8Q_3331 e8H_3331 := by
  decide +kernel
theorem e8ca_3331 : e8cert.CheckAt ⟨3331, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3331
def e8Ct_3332 : Fin 10 → Mat 10 := ![e8C_4772, e8C_2072, e8C_3384, e8C_3385, e8C_3392, e8C_3319, e8C_3358, e8C_2473, e8C_4905, e8C_2467]
def e8Kt_3332 : Fin 10 → Fin 10 → ℕ := ![e8K_4772, e8K_2072, e8K_3384, e8K_3385, e8K_3392, e8K_3319, e8K_3358, e8K_2473, e8K_4905, e8K_2467]
theorem e8ok_3332 : CheckData e8C_3332 e8K_3332 e8P_3332 e8G_3332 e8Ct_3332 e8Kt_3332 e8Q_3332 e8H_3332 := by
  decide +kernel
theorem e8ca_3332 : e8cert.CheckAt ⟨3332, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3332
def e8Ct_3333 : Fin 10 → Mat 10 := ![e8C_4905, e8C_4902, e8C_2477, e8C_3800, e8C_3393, e8C_2473, e8C_3359, e8C_3328, e8C_2072, e8C_3326]
def e8Kt_3333 : Fin 10 → Fin 10 → ℕ := ![e8K_4905, e8K_4902, e8K_2477, e8K_3800, e8K_3393, e8K_2473, e8K_3359, e8K_3328, e8K_2072, e8K_3326]
theorem e8ok_3333 : CheckData e8C_3333 e8K_3333 e8P_3333 e8G_3333 e8Ct_3333 e8Kt_3333 e8Q_3333 e8H_3333 := by
  decide +kernel
theorem e8ca_3333 : e8cert.CheckAt ⟨3333, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3333
def e8Ct_3334 : Fin 10 → Mat 10 := ![e8C_4906, e8C_3296, e8C_2459, e8C_4922, e8C_3394, e8C_2456, e8C_2578, e8C_3324, e8C_2499, e8C_2073]
def e8Kt_3334 : Fin 10 → Fin 10 → ℕ := ![e8K_4906, e8K_3296, e8K_2459, e8K_4922, e8K_3394, e8K_2456, e8K_2578, e8K_3324, e8K_2499, e8K_2073]
theorem e8ok_3334 : CheckData e8C_3334 e8K_3334 e8P_3334 e8G_3334 e8Ct_3334 e8Kt_3334 e8Q_3334 e8H_3334 := by
  decide +kernel
theorem e8ca_3334 : e8cert.CheckAt ⟨3334, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3334
def e8Ct_3335 : Fin 10 → Mat 10 := ![e8C_3798, e8C_3790, e8C_2639, e8C_2074, e8C_3395, e8C_2635, e8C_3208, e8C_3325, e8C_4023, e8C_3127]
def e8Kt_3335 : Fin 10 → Fin 10 → ℕ := ![e8K_3798, e8K_3790, e8K_2639, e8K_2074, e8K_3395, e8K_2635, e8K_3208, e8K_3325, e8K_4023, e8K_3127]
theorem e8ok_3335 : CheckData e8C_3335 e8K_3335 e8P_3335 e8G_3335 e8Ct_3335 e8Kt_3335 e8Q_3335 e8H_3335 := by
  decide +kernel
theorem e8ca_3335 : e8cert.CheckAt ⟨3335, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3335
def e8Ct_3336 : Fin 10 → Mat 10 := ![e8C_4569, e8C_4923, e8C_2907, e8C_2076, e8C_3376, e8C_4741, e8C_4570, e8C_3343, e8C_2077, e8C_3129]
def e8Kt_3336 : Fin 10 → Fin 10 → ℕ := ![e8K_4569, e8K_4923, e8K_2907, e8K_2076, e8K_3376, e8K_4741, e8K_4570, e8K_3343, e8K_2077, e8K_3129]
theorem e8ok_3336 : CheckData e8C_3336 e8K_3336 e8P_3336 e8G_3336 e8Ct_3336 e8Kt_3336 e8Q_3336 e8H_3336 := by
  decide +kernel
theorem e8ca_3336 : e8cert.CheckAt ⟨3336, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3336
def e8Ct_3337 : Fin 10 → Mat 10 := ![e8C_4908, e8C_3297, e8C_2584, e8C_4570, e8C_2642, e8C_3302, e8C_2076, e8C_2592, e8C_3342, e8C_2578]
def e8Kt_3337 : Fin 10 → Fin 10 → ℕ := ![e8K_4908, e8K_3297, e8K_2584, e8K_4570, e8K_2642, e8K_3302, e8K_2076, e8K_2592, e8K_3342, e8K_2578]
theorem e8ok_3337 : CheckData e8C_3337 e8K_3337 e8P_3337 e8G_3337 e8Ct_3337 e8Kt_3337 e8Q_3337 e8H_3337 := by
  decide +kernel
theorem e8ca_3337 : e8cert.CheckAt ⟨3337, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3337
def e8Ct_3338 : Fin 10 → Mat 10 := ![e8C_2077, e8C_4640, e8C_3136, e8C_3304, e8C_4924, e8C_4925, e8C_3207, e8C_2082, e8C_4569, e8C_3130]
def e8Kt_3338 : Fin 10 → Fin 10 → ℕ := ![e8K_2077, e8K_4640, e8K_3136, e8K_3304, e8K_4924, e8K_4925, e8K_3207, e8K_2082, e8K_4569, e8K_3130]
theorem e8ok_3338 : CheckData e8C_3338 e8K_3338 e8P_3338 e8G_3338 e8Ct_3338 e8Kt_3338 e8Q_3338 e8H_3338 := by
  decide +kernel
theorem e8ca_3338 : e8cert.CheckAt ⟨3338, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3338
def e8Ct_3339 : Fin 10 → Mat 10 := ![e8C_4913, e8C_2077, e8C_4237, e8C_2481, e8C_3377, e8C_4746, e8C_4906, e8C_2083, e8C_4923, e8C_2235]
def e8Kt_3339 : Fin 10 → Fin 10 → ℕ := ![e8K_4913, e8K_2077, e8K_4237, e8K_2481, e8K_3377, e8K_4746, e8K_4906, e8K_2083, e8K_4923, e8K_2235]
theorem e8ok_3339 : CheckData e8C_3339 e8K_3339 e8P_3339 e8G_3339 e8Ct_3339 e8Kt_3339 e8Q_3339 e8H_3339 := by
  decide +kernel
theorem e8ca_3339 : e8cert.CheckAt ⟨3339, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3339
def e8Ct_3340 : Fin 10 → Mat 10 := ![e8C_3207, e8C_3357, e8C_2910, e8C_2078, e8C_3375, e8C_3356, e8C_2077, e8C_3355, e8C_4593, e8C_3208]
def e8Kt_3340 : Fin 10 → Fin 10 → ℕ := ![e8K_3207, e8K_3357, e8K_2910, e8K_2078, e8K_3375, e8K_3356, e8K_2077, e8K_3355, e8K_4593, e8K_3208]
theorem e8ok_3340 : CheckData e8C_3340 e8K_3340 e8P_3340 e8G_3340 e8Ct_3340 e8Kt_3340 e8Q_3340 e8H_3340 := by
  decide +kernel
theorem e8ca_3340 : e8cert.CheckAt ⟨3340, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3340
def e8Ct_3341 : Fin 10 → Mat 10 := ![e8C_3392, e8C_2078, e8C_2109, e8C_3358, e8C_3383, e8C_3301, e8C_2482, e8C_3358, e8C_3358, e8C_2102]
def e8Kt_3341 : Fin 10 → Fin 10 → ℕ := ![e8K_3392, e8K_2078, e8K_2109, e8K_3358, e8K_3383, e8K_3301, e8K_2482, e8K_3358, e8K_3358, e8K_2102]
theorem e8ok_3341 : CheckData e8C_3341 e8K_3341 e8P_3341 e8G_3341 e8Ct_3341 e8Kt_3341 e8Q_3341 e8H_3341 := by
  decide +kernel
theorem e8ca_3341 : e8cert.CheckAt ⟨3341, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3341
def e8Ct_3342 : Fin 10 → Mat 10 := ![e8C_4776, e8C_4904, e8C_2508, e8C_4593, e8C_2616, e8C_3300, e8C_3337, e8C_3359, e8C_2078, e8C_2499]
def e8Kt_3342 : Fin 10 → Fin 10 → ℕ := ![e8K_4776, e8K_4904, e8K_2508, e8K_4593, e8K_2616, e8K_3300, e8K_3337, e8K_3359, e8K_2078, e8K_2499]
theorem e8ok_3342 : CheckData e8C_3342 e8K_3342 e8P_3342 e8G_3342 e8Ct_3342 e8Kt_3342 e8Q_3342 e8H_3342 := by
  decide +kernel
theorem e8ca_3342 : e8cert.CheckAt ⟨3342, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3342
def e8Ct_3343 : Fin 10 → Mat 10 := ![e8C_4745, e8C_4926, e8C_2911, e8C_2079, e8C_3378, e8C_4752, e8C_4129, e8C_2080, e8C_3336, e8C_3132]
def e8Kt_3343 : Fin 10 → Fin 10 → ℕ := ![e8K_4745, e8K_4926, e8K_2911, e8K_2079, e8K_3378, e8K_4752, e8K_4129, e8K_2080, e8K_3336, e8K_3132]
theorem e8ok_3343 : CheckData e8C_3343 e8K_3343 e8P_3343 e8G_3343 e8Ct_3343 e8Kt_3343 e8Q_3343 e8H_3343 := by
  decide +kernel
theorem e8ca_3343 : e8cert.CheckAt ⟨3343, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3343
def e8Ct_3344 : Fin 10 → Mat 10 := ![e8C_2080, e8C_4927, e8C_3607, e8C_3307, e8C_4928, e8C_4929, e8C_3589, e8C_4745, e8C_2082, e8C_3133]
def e8Kt_3344 : Fin 10 → Fin 10 → ℕ := ![e8K_2080, e8K_4927, e8K_3607, e8K_3307, e8K_4928, e8K_4929, e8K_3589, e8K_4745, e8K_2082, e8K_3133]
theorem e8ok_3344 : CheckData e8C_3344 e8K_3344 e8P_3344 e8G_3344 e8Ct_3344 e8Kt_3344 e8Q_3344 e8H_3344 := by
  decide +kernel
theorem e8ca_3344 : e8cert.CheckAt ⟨3344, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3344
def e8Ct_3345 : Fin 10 → Mat 10 := ![e8C_4930, e8C_2080, e8C_4247, e8C_2489, e8C_3379, e8C_4758, e8C_4637, e8C_4926, e8C_2083, e8C_2239]
def e8Kt_3345 : Fin 10 → Fin 10 → ℕ := ![e8K_4930, e8K_2080, e8K_4247, e8K_2489, e8K_3379, e8K_4758, e8K_4637, e8K_4926, e8K_2083, e8K_2239]
theorem e8ok_3345 : CheckData e8C_3345 e8K_3345 e8P_3345 e8G_3345 e8Ct_3345 e8Kt_3345 e8Q_3345 e8H_3345 := by
  decide +kernel
theorem e8ca_3345 : e8cert.CheckAt ⟨3345, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3345
def e8Ct_3346 : Fin 10 → Mat 10 := ![e8C_3589, e8C_3087, e8C_2914, e8C_2081, e8C_3374, e8C_4663, e8C_2080, e8C_3592, e8C_2084, e8C_3591]
def e8Kt_3346 : Fin 10 → Fin 10 → ℕ := ![e8K_3589, e8K_3087, e8K_2914, e8K_2081, e8K_3374, e8K_4663, e8K_2080, e8K_3592, e8K_2084, e8K_3591]
theorem e8ok_3346 : CheckData e8C_3346 e8K_3346 e8P_3346 e8G_3346 e8Ct_3346 e8Kt_3346 e8Q_3346 e8H_3346 := by
  decide +kernel
theorem e8ca_3346 : e8cert.CheckAt ⟨3346, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3346
def e8Ct_3347 : Fin 10 → Mat 10 := ![e8C_4908, e8C_2081, e8C_3400, e8C_4550, e8C_3321, e8C_3297, e8C_2490, e8C_4772, e8C_2085, e8C_2470]
def e8Kt_3347 : Fin 10 → Fin 10 → ℕ := ![e8K_4908, e8K_2081, e8K_3400, e8K_4550, e8K_3321, e8K_3297, e8K_2490, e8K_4772, e8K_2085, e8K_2470]
theorem e8ok_3347 : CheckData e8C_3347 e8K_3347 e8P_3347 e8G_3347 e8Ct_3347 e8Kt_3347 e8Q_3347 e8H_3347 := by
  decide +kernel
theorem e8ca_3347 : e8cert.CheckAt ⟨3347, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3347
def e8Ct_3348 : Fin 10 → Mat 10 := ![e8C_4906, e8C_3299, e8C_2512, e8C_3592, e8C_2510, e8C_3296, e8C_2592, e8C_2081, e8C_3359, e8C_3328]
def e8Kt_3348 : Fin 10 → Fin 10 → ℕ := ![e8K_4906, e8K_3299, e8K_2512, e8K_3592, e8K_2510, e8K_3296, e8K_2592, e8K_2081, e8K_3359, e8K_3328]
theorem e8ok_3348 : CheckData e8C_3348 e8K_3348 e8P_3348 e8G_3348 e8Ct_3348 e8Kt_3348 e8Q_3348 e8H_3348 := by
  decide +kernel
theorem e8ca_3348 : e8cert.CheckAt ⟨3348, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3348
def e8Ct_3349 : Fin 10 → Mat 10 := ![e8C_3353, e8C_2082, e8C_4462, e8C_3309, e8C_4931, e8C_4932, e8C_4863, e8C_4640, e8C_4927, e8C_3135]
def e8Kt_3349 : Fin 10 → Fin 10 → ℕ := ![e8K_3353, e8K_2082, e8K_4462, e8K_3309, e8K_4931, e8K_4932, e8K_4863, e8K_4640, e8K_4927, e8K_3135]
theorem e8ok_3349 : CheckData e8C_3349 e8K_3349 e8P_3349 e8G_3349 e8Ct_3349 e8Kt_3349 e8Q_3349 e8H_3349 := by
  decide +kernel
theorem e8ca_3349 : e8cert.CheckAt ⟨3349, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3349

theorem e8chunk66 : ∀ (i : ℕ) (h : i < 5739), 3300 ≤ i → i < 3350 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3300, e8ca_3301, e8ca_3302, e8ca_3303, e8ca_3304, e8ca_3305, e8ca_3306, e8ca_3307, e8ca_3308, e8ca_3309, e8ca_3310, e8ca_3311, e8ca_3312, e8ca_3313, e8ca_3314, e8ca_3315, e8ca_3316, e8ca_3317, e8ca_3318, e8ca_3319, e8ca_3320, e8ca_3321, e8ca_3322, e8ca_3323, e8ca_3324, e8ca_3325, e8ca_3326, e8ca_3327, e8ca_3328, e8ca_3329, e8ca_3330, e8ca_3331, e8ca_3332, e8ca_3333, e8ca_3334, e8ca_3335, e8ca_3336, e8ca_3337, e8ca_3338, e8ca_3339, e8ca_3340, e8ca_3341, e8ca_3342, e8ca_3343, e8ca_3344, e8ca_3345, e8ca_3346, e8ca_3347, e8ca_3348, e8ca_3349]

end QuiverMutation.COQ3
