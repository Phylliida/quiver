import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3250–3299 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3250 : Fin 10 → Mat 10 := ![e8C_2781, e8C_3873, e8C_2036, e8C_2535, e8C_4727, e8C_2028, e8C_3246, e8C_3760, e8C_4843, e8C_4279]
def e8Kt_3250 : Fin 10 → Fin 10 → ℕ := ![e8K_2781, e8K_3873, e8K_2036, e8K_2535, e8K_4727, e8K_2028, e8K_3246, e8K_3760, e8K_4843, e8K_4279]
theorem e8ok_3250 : CheckData e8C_3250 e8K_3250 e8P_3250 e8G_3250 e8Ct_3250 e8Kt_3250 e8Q_3250 e8H_3250 := by
  decide +kernel
theorem e8ca_3250 : e8cert.CheckAt ⟨3250, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3250
def e8Ct_3251 : Fin 10 → Mat 10 := ![e8C_2782, e8C_3874, e8C_2037, e8C_2520, e8C_3149, e8C_4844, e8C_3254, e8C_2028, e8C_4845, e8C_4846]
def e8Kt_3251 : Fin 10 → Fin 10 → ℕ := ![e8K_2782, e8K_3874, e8K_2037, e8K_2520, e8K_3149, e8K_4844, e8K_3254, e8K_2028, e8K_4845, e8K_4846]
theorem e8ok_3251 : CheckData e8C_3251 e8K_3251 e8P_3251 e8G_3251 e8Ct_3251 e8Kt_3251 e8Q_3251 e8H_3251 := by
  decide +kernel
theorem e8ca_3251 : e8cert.CheckAt ⟨3251, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3251
def e8Ct_3252 : Fin 10 → Mat 10 := ![e8C_2783, e8C_3875, e8C_2038, e8C_2528, e8C_3152, e8C_4843, e8C_2030, e8C_4847, e8C_2028, e8C_4848]
def e8Kt_3252 : Fin 10 → Fin 10 → ℕ := ![e8K_2783, e8K_3875, e8K_2038, e8K_2528, e8K_3152, e8K_4843, e8K_2030, e8K_4847, e8K_2028, e8K_4848]
theorem e8ok_3252 : CheckData e8C_3252 e8K_3252 e8P_3252 e8G_3252 e8Ct_3252 e8Kt_3252 e8Q_3252 e8H_3252 := by
  decide +kernel
theorem e8ca_3252 : e8cert.CheckAt ⟨3252, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3252
def e8Ct_3253 : Fin 10 → Mat 10 := ![e8C_2207, e8C_3876, e8C_3278, e8C_2534, e8C_3103, e8C_4262, e8C_2031, e8C_4846, e8C_4848, e8C_2028]
def e8Kt_3253 : Fin 10 → Fin 10 → ℕ := ![e8K_2207, e8K_3876, e8K_3278, e8K_2534, e8K_3103, e8K_4262, e8K_2031, e8K_4846, e8K_4848, e8K_2028]
theorem e8ok_3253 : CheckData e8C_3253 e8K_3253 e8P_3253 e8G_3253 e8Ct_3253 e8Kt_3253 e8Q_3253 e8H_3253 := by
  decide +kernel
theorem e8ca_3253 : e8cert.CheckAt ⟨3253, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3253
def e8Ct_3254 : Fin 10 → Mat 10 := ![e8C_2784, e8C_3877, e8C_2040, e8C_2546, e8C_3161, e8C_4849, e8C_2029, e8C_3251, e8C_4850, e8C_4851]
def e8Kt_3254 : Fin 10 → Fin 10 → ℕ := ![e8K_2784, e8K_3877, e8K_2040, e8K_2546, e8K_3161, e8K_4849, e8K_2029, e8K_3251, e8K_4850, e8K_4851]
theorem e8ok_3254 : CheckData e8C_3254 e8K_3254 e8P_3254 e8G_3254 e8Ct_3254 e8Kt_3254 e8Q_3254 e8H_3254 := by
  decide +kernel
theorem e8ca_3254 : e8cert.CheckAt ⟨3254, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3254
def e8Ct_3255 : Fin 10 → Mat 10 := ![e8C_2785, e8C_3878, e8C_2041, e8C_2553, e8C_3164, e8C_4837, e8C_4852, e8C_3257, e8C_2029, e8C_4853]
def e8Kt_3255 : Fin 10 → Fin 10 → ℕ := ![e8K_2785, e8K_3878, e8K_2041, e8K_2553, e8K_3164, e8K_4837, e8K_4852, e8K_3257, e8K_2029, e8K_4853]
theorem e8ok_3255 : CheckData e8C_3255 e8K_3255 e8P_3255 e8G_3255 e8Ct_3255 e8Kt_3255 e8Q_3255 e8H_3255 := by
  decide +kernel
theorem e8ca_3255 : e8cert.CheckAt ⟨3255, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3255
def e8Ct_3256 : Fin 10 → Mat 10 := ![e8C_2214, e8C_3879, e8C_3285, e8C_2559, e8C_3110, e8C_4854, e8C_4851, e8C_2031, e8C_4853, e8C_2029]
def e8Kt_3256 : Fin 10 → Fin 10 → ℕ := ![e8K_2214, e8K_3879, e8K_3285, e8K_2559, e8K_3110, e8K_4854, e8K_4851, e8K_2031, e8K_4853, e8K_2029]
theorem e8ok_3256 : CheckData e8C_3256 e8K_3256 e8P_3256 e8G_3256 e8Ct_3256 e8Kt_3256 e8Q_3256 e8H_3256 := by
  decide +kernel
theorem e8ca_3256 : e8cert.CheckAt ⟨3256, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3256
def e8Ct_3257 : Fin 10 → Mat 10 := ![e8C_2786, e8C_3880, e8C_2043, e8C_2569, e8C_3171, e8C_4839, e8C_4855, e8C_2030, e8C_3255, e8C_4856]
def e8Kt_3257 : Fin 10 → Fin 10 → ℕ := ![e8K_2786, e8K_3880, e8K_2043, e8K_2569, e8K_3171, e8K_4839, e8K_4855, e8K_2030, e8K_3255, e8K_4856]
theorem e8ok_3257 : CheckData e8C_3257 e8K_3257 e8P_3257 e8G_3257 e8Ct_3257 e8Kt_3257 e8Q_3257 e8H_3257 := by
  decide +kernel
theorem e8ca_3257 : e8cert.CheckAt ⟨3257, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3257
def e8Ct_3258 : Fin 10 → Mat 10 := ![e8C_2218, e8C_3881, e8C_3289, e8C_2575, e8C_3114, e8C_4857, e8C_4848, e8C_4856, e8C_2031, e8C_2030]
def e8Kt_3258 : Fin 10 → Fin 10 → ℕ := ![e8K_2218, e8K_3881, e8K_3289, e8K_2575, e8K_3114, e8K_4857, e8K_4848, e8K_4856, e8K_2031, e8K_2030]
theorem e8ok_3258 : CheckData e8C_3258 e8K_3258 e8P_3258 e8G_3258 e8Ct_3258 e8Kt_3258 e8Q_3258 e8H_3258 := by
  decide +kernel
theorem e8ca_3258 : e8cert.CheckAt ⟨3258, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3258
def e8Ct_3259 : Fin 10 → Mat 10 := ![e8C_2220, e8C_3882, e8C_4858, e8C_2586, e8C_4682, e8C_2031, e8C_4859, e8C_4854, e8C_4857, e8C_3249]
def e8Kt_3259 : Fin 10 → Fin 10 → ℕ := ![e8K_2220, e8K_3882, e8K_4858, e8K_2586, e8K_4682, e8K_2031, e8K_4859, e8K_4854, e8K_4857, e8K_3249]
theorem e8ok_3259 : CheckData e8C_3259 e8K_3259 e8P_3259 e8G_3259 e8Ct_3259 e8Kt_3259 e8Q_3259 e8H_3259 := by
  decide +kernel
theorem e8ca_3259 : e8cert.CheckAt ⟨3259, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3259
def e8Ct_3260 : Fin 10 → Mat 10 := ![e8C_3084, e8C_2402, e8C_4142, e8C_2047, e8C_3382, e8C_3189, e8C_3263, e8C_2032, e8C_3381, e8C_2098]
def e8Kt_3260 : Fin 10 → Fin 10 → ℕ := ![e8K_3084, e8K_2402, e8K_4142, e8K_2047, e8K_3382, e8K_3189, e8K_3263, e8K_2032, e8K_3381, e8K_2098]
theorem e8ok_3260 : CheckData e8C_3260 e8K_3260 e8P_3260 e8G_3260 e8Ct_3260 e8Kt_3260 e8Q_3260 e8H_3260 := by
  decide +kernel
theorem e8ca_3260 : e8cert.CheckAt ⟨3260, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3260
def e8Ct_3261 : Fin 10 → Mat 10 := ![e8C_3085, e8C_2403, e8C_4836, e8C_2048, e8C_4663, e8C_3271, e8C_2034, e8C_4860, e8C_2032, e8C_4861]
def e8Kt_3261 : Fin 10 → Fin 10 → ℕ := ![e8K_3085, e8K_2403, e8K_4836, e8K_2048, e8K_4663, e8K_3271, e8K_2034, e8K_4860, e8K_2032, e8K_4861]
theorem e8ok_3261 : CheckData e8C_3261 e8K_3261 e8P_3261 e8G_3261 e8Ct_3261 e8Kt_3261 e8Q_3261 e8H_3261 := by
  decide +kernel
theorem e8ca_3261 : e8cert.CheckAt ⟨3261, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3261
def e8Ct_3262 : Fin 10 → Mat 10 := ![e8C_3086, e8C_3902, e8C_4735, e8C_3298, e8C_4158, e8C_3272, e8C_3270, e8C_3369, e8C_4861, e8C_2032]
def e8Kt_3262 : Fin 10 → Fin 10 → ℕ := ![e8K_3086, e8K_3902, e8K_4735, e8K_3298, e8K_4158, e8K_3272, e8K_3270, e8K_3369, e8K_4861, e8K_2032]
theorem e8ok_3262 : CheckData e8C_3262 e8K_3262 e8P_3262 e8G_3262 e8Ct_3262 e8Kt_3262 e8Q_3262 e8H_3262 := by
  decide +kernel
theorem e8ca_3262 : e8cert.CheckAt ⟨3262, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3262
def e8Ct_3263 : Fin 10 → Mat 10 := ![e8C_3087, e8C_2405, e8C_4468, e8C_2050, e8C_3356, e8C_3280, e8C_2033, e8C_3260, e8C_3354, e8C_2084]
def e8Kt_3263 : Fin 10 → Fin 10 → ℕ := ![e8K_3087, e8K_2405, e8K_4468, e8K_2050, e8K_3356, e8K_3280, e8K_2033, e8K_3260, e8K_3354, e8K_2084]
theorem e8ok_3263 : CheckData e8C_3263 e8K_3263 e8P_3263 e8G_3263 e8Ct_3263 e8Kt_3263 e8Q_3263 e8H_3263 := by
  decide +kernel
theorem e8ca_3263 : e8cert.CheckAt ⟨3263, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3263
def e8Ct_3264 : Fin 10 → Mat 10 := ![e8C_3088, e8C_2406, e8C_4837, e8C_2051, e8C_4741, e8C_2041, e8C_4862, e8C_3266, e8C_2033, e8C_4863]
def e8Kt_3264 : Fin 10 → Fin 10 → ℕ := ![e8K_3088, e8K_2406, e8K_4837, e8K_2051, e8K_4741, e8K_2041, e8K_4862, e8K_3266, e8K_2033, e8K_4863]
theorem e8ok_3264 : CheckData e8C_3264 e8K_3264 e8P_3264 e8G_3264 e8Ct_3264 e8Kt_3264 e8Q_3264 e8H_3264 := by
  decide +kernel
theorem e8ca_3264 : e8cert.CheckAt ⟨3264, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3264
def e8Ct_3265 : Fin 10 → Mat 10 := ![e8C_3089, e8C_3908, e8C_4703, e8C_3304, e8C_4864, e8C_3286, e8C_3352, e8C_2035, e8C_4863, e8C_2033]
def e8Kt_3265 : Fin 10 → Fin 10 → ℕ := ![e8K_3089, e8K_3908, e8K_4703, e8K_3304, e8K_4864, e8K_3286, e8K_3352, e8K_2035, e8K_4863, e8K_2033]
theorem e8ok_3265 : CheckData e8C_3265 e8K_3265 e8P_3265 e8G_3265 e8Ct_3265 e8Kt_3265 e8Q_3265 e8H_3265 := by
  decide +kernel
theorem e8ca_3265 : e8cert.CheckAt ⟨3265, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3265
def e8Ct_3266 : Fin 10 → Mat 10 := ![e8C_3090, e8C_2408, e8C_4839, e8C_2053, e8C_4752, e8C_2043, e8C_4128, e8C_2034, e8C_3264, e8C_4865]
def e8Kt_3266 : Fin 10 → Fin 10 → ℕ := ![e8K_3090, e8K_2408, e8K_4839, e8K_2053, e8K_4752, e8K_2043, e8K_4128, e8K_2034, e8K_3264, e8K_4865]
theorem e8ok_3266 : CheckData e8C_3266 e8K_3266 e8P_3266 e8G_3266 e8Ct_3266 e8Kt_3266 e8Q_3266 e8H_3266 := by
  decide +kernel
theorem e8ca_3266 : e8cert.CheckAt ⟨3266, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3266
def e8Ct_3267 : Fin 10 → Mat 10 := ![e8C_3091, e8C_3912, e8C_4866, e8C_3307, e8C_4867, e8C_3290, e8C_4868, e8C_4865, e8C_2035, e8C_2034]
def e8Kt_3267 : Fin 10 → Fin 10 → ℕ := ![e8K_3091, e8K_3912, e8K_4866, e8K_3307, e8K_4867, e8K_3290, e8K_4868, e8K_4865, e8K_2035, e8K_2034]
theorem e8ok_3267 : CheckData e8C_3267 e8K_3267 e8P_3267 e8G_3267 e8Ct_3267 e8Kt_3267 e8Q_3267 e8H_3267 := by
  decide +kernel
theorem e8ca_3267 : e8cert.CheckAt ⟨3267, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3267
def e8Ct_3268 : Fin 10 → Mat 10 := ![e8C_3092, e8C_3915, e8C_2035, e8C_3310, e8C_4869, e8C_4858, e8C_4304, e8C_4703, e8C_4866, e8C_3249]
def e8Kt_3268 : Fin 10 → Fin 10 → ℕ := ![e8K_3092, e8K_3915, e8K_2035, e8K_3310, e8K_4869, e8K_4858, e8K_4304, e8K_4703, e8K_4866, e8K_3249]
theorem e8ok_3268 : CheckData e8C_3268 e8K_3268 e8P_3268 e8G_3268 e8Ct_3268 e8Kt_3268 e8Q_3268 e8H_3268 := by
  decide +kernel
theorem e8ca_3268 : e8cert.CheckAt ⟨3268, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3268
def e8Ct_3269 : Fin 10 → Mat 10 := ![e8C_3093, e8C_4870, e8C_4869, e8C_2496, e8C_2035, e8C_2303, e8C_4871, e8C_4864, e8C_4867, e8C_3181]
def e8Kt_3269 : Fin 10 → Fin 10 → ℕ := ![e8K_3093, e8K_4870, e8K_4869, e8K_2496, e8K_2035, e8K_2303, e8K_4871, e8K_4864, e8K_4867, e8K_3181]
theorem e8ok_3269 : CheckData e8C_3269 e8K_3269 e8P_3269 e8G_3269 e8Ct_3269 e8Kt_3269 e8Q_3269 e8H_3269 := by
  decide +kernel
theorem e8ca_3269 : e8cert.CheckAt ⟨3269, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3269
def e8Ct_3270 : Fin 10 → Mat 10 := ![e8C_3094, e8C_4295, e8C_4304, e8C_4814, e8C_4871, e8C_3293, e8C_2035, e8C_4872, e8C_4868, e8C_3262]
def e8Kt_3270 : Fin 10 → Fin 10 → ℕ := ![e8K_3094, e8K_4295, e8K_4304, e8K_4814, e8K_4871, e8K_3293, e8K_2035, e8K_4872, e8K_4868, e8K_3262]
theorem e8ok_3270 : CheckData e8C_3270 e8K_3270 e8P_3270 e8G_3270 e8Ct_3270 e8Kt_3270 e8Q_3270 e8H_3270 := by
  decide +kernel
theorem e8ca_3270 : e8cert.CheckAt ⟨3270, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3270
def e8Ct_3271 : Fin 10 → Mat 10 := ![e8C_3096, e8C_2415, e8C_4843, e8C_2058, e8C_4724, e8C_2038, e8C_3261, e8C_4779, e8C_2036, e8C_3772]
def e8Kt_3271 : Fin 10 → Fin 10 → ℕ := ![e8K_3096, e8K_2415, e8K_4843, e8K_2058, e8K_4724, e8K_2038, e8K_3261, e8K_4779, e8K_2036, e8K_3772]
theorem e8ok_3271 : CheckData e8C_3271 e8K_3271 e8P_3271 e8G_3271 e8Ct_3271 e8Kt_3271 e8Q_3271 e8H_3271 := by
  decide +kernel
theorem e8ca_3271 : e8cert.CheckAt ⟨3271, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3271
def e8Ct_3272 : Fin 10 → Mat 10 := ![e8C_3097, e8C_3928, e8C_4275, e8C_3318, e8C_2861, e8C_3279, e8C_3262, e8C_2856, e8C_3772, e8C_2036]
def e8Kt_3272 : Fin 10 → Fin 10 → ℕ := ![e8K_3097, e8K_3928, e8K_4275, e8K_3318, e8K_2861, e8K_3279, e8K_3262, e8K_2856, e8K_3772, e8K_2036]
theorem e8ok_3272 : CheckData e8C_3272 e8K_3272 e8P_3272 e8G_3272 e8Ct_3272 e8Kt_3272 e8Q_3272 e8H_3272 := by
  decide +kernel
theorem e8ca_3272 : e8cert.CheckAt ⟨3272, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3272
def e8Ct_3273 : Fin 10 → Mat 10 := ![e8C_3098, e8C_2417, e8C_4844, e8C_2060, e8C_4635, e8C_2037, e8C_3280, e8C_3189, e8C_4556, e8C_3024]
def e8Kt_3273 : Fin 10 → Fin 10 → ℕ := ![e8K_3098, e8K_2417, e8K_4844, e8K_2060, e8K_4635, e8K_2037, e8K_3280, e8K_3189, e8K_4556, e8K_3024]
theorem e8ok_3273 : CheckData e8C_3273 e8K_3273 e8P_3273 e8G_3273 e8Ct_3273 e8Kt_3273 e8Q_3273 e8H_3273 := by
  decide +kernel
theorem e8ca_3273 : e8cert.CheckAt ⟨3273, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3273
def e8Ct_3274 : Fin 10 → Mat 10 := ![e8C_3099, e8C_2418, e8C_4845, e8C_2061, e8C_3148, e8C_4873, e8C_3281, e8C_3276, e8C_2037, e8C_4874]
def e8Kt_3274 : Fin 10 → Fin 10 → ℕ := ![e8K_3099, e8K_2418, e8K_4845, e8K_2061, e8K_3148, e8K_4873, e8K_3281, e8K_3276, e8K_2037, e8K_4874]
theorem e8ok_3274 : CheckData e8C_3274 e8K_3274 e8P_3274 e8G_3274 e8Ct_3274 e8Kt_3274 e8Q_3274 e8H_3274 := by
  decide +kernel
theorem e8ca_3274 : e8cert.CheckAt ⟨3274, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3274
def e8Ct_3275 : Fin 10 → Mat 10 := ![e8C_3100, e8C_3936, e8C_4875, e8C_2520, e8C_2260, e8C_4310, e8C_3282, e8C_2039, e8C_4874, e8C_2037]
def e8Kt_3275 : Fin 10 → Fin 10 → ℕ := ![e8K_3100, e8K_3936, e8K_4875, e8K_2520, e8K_2260, e8K_4310, e8K_3282, e8K_2039, e8K_4874, e8K_2037]
theorem e8ok_3275 : CheckData e8C_3275 e8K_3275 e8P_3275 e8G_3275 e8Ct_3275 e8Kt_3275 e8Q_3275 e8H_3275 := by
  decide +kernel
theorem e8ca_3275 : e8cert.CheckAt ⟨3275, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3275
def e8Ct_3276 : Fin 10 → Mat 10 := ![e8C_3101, e8C_2420, e8C_4847, e8C_2062, e8C_3151, e8C_4092, e8C_3287, e8C_2038, e8C_3274, e8C_4876]
def e8Kt_3276 : Fin 10 → Fin 10 → ℕ := ![e8K_3101, e8K_2420, e8K_4847, e8K_2062, e8K_3151, e8K_4092, e8K_3287, e8K_2038, e8K_3274, e8K_4876]
theorem e8ok_3276 : CheckData e8C_3276 e8K_3276 e8P_3276 e8G_3276 e8Ct_3276 e8Kt_3276 e8Q_3276 e8H_3276 := by
  decide +kernel
theorem e8ca_3276 : e8cert.CheckAt ⟨3276, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3276
def e8Ct_3277 : Fin 10 → Mat 10 := ![e8C_3102, e8C_3939, e8C_4877, e8C_2528, e8C_2264, e8C_4878, e8C_2044, e8C_4876, e8C_2039, e8C_2038]
def e8Kt_3277 : Fin 10 → Fin 10 → ℕ := ![e8K_3102, e8K_3939, e8K_4877, e8K_2528, e8K_2264, e8K_4878, e8K_2044, e8K_4876, e8K_2039, e8K_2038]
theorem e8ok_3277 : CheckData e8C_3277 e8K_3277 e8P_3277 e8G_3277 e8Ct_3277 e8Kt_3277 e8Q_3277 e8H_3277 := by
  decide +kernel
theorem e8ca_3277 : e8cert.CheckAt ⟨3277, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3277
def e8Ct_3278 : Fin 10 → Mat 10 := ![e8C_3103, e8C_3876, e8C_2039, e8C_2533, e8C_2266, e8C_4879, e8C_2045, e8C_4875, e8C_4877, e8C_3253]
def e8Kt_3278 : Fin 10 → Fin 10 → ℕ := ![e8K_3103, e8K_3876, e8K_2039, e8K_2533, e8K_2266, e8K_4879, e8K_2045, e8K_4875, e8K_4877, e8K_3253]
theorem e8ok_3278 : CheckData e8C_3278 e8K_3278 e8P_3278 e8G_3278 e8Ct_3278 e8Kt_3278 e8Q_3278 e8H_3278 := by
  decide +kernel
theorem e8ca_3278 : e8cert.CheckAt ⟨3278, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3278
def e8Ct_3279 : Fin 10 → Mat 10 := ![e8C_3104, e8C_4880, e8C_4879, e8C_4066, e8C_3442, e8C_2039, e8C_3293, e8C_3441, e8C_4878, e8C_3272]
def e8Kt_3279 : Fin 10 → Fin 10 → ℕ := ![e8K_3104, e8K_4880, e8K_4879, e8K_4066, e8K_3442, e8K_2039, e8K_3293, e8K_3441, e8K_4878, e8K_3272]
theorem e8ok_3279 : CheckData e8C_3279 e8K_3279 e8P_3279 e8G_3279 e8Ct_3279 e8Kt_3279 e8Q_3279 e8H_3279 := by
  decide +kernel
theorem e8ca_3279 : e8cert.CheckAt ⟨3279, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3279
def e8Ct_3280 : Fin 10 → Mat 10 := ![e8C_3105, e8C_2424, e8C_4849, e8C_2063, e8C_4158, e8C_2040, e8C_3263, e8C_3273, e8C_4025, e8C_3183]
def e8Kt_3280 : Fin 10 → Fin 10 → ℕ := ![e8K_3105, e8K_2424, e8K_4849, e8K_2063, e8K_4158, e8K_2040, e8K_3263, e8K_3273, e8K_4025, e8K_3183]
theorem e8ok_3280 : CheckData e8C_3280 e8K_3280 e8P_3280 e8G_3280 e8Ct_3280 e8Kt_3280 e8Q_3280 e8H_3280 := by
  decide +kernel
theorem e8ca_3280 : e8cert.CheckAt ⟨3280, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3280
def e8Ct_3281 : Fin 10 → Mat 10 := ![e8C_3106, e8C_2425, e8C_4850, e8C_2064, e8C_3160, e8C_4881, e8C_3283, e8C_3274, e8C_2040, e8C_4882]
def e8Kt_3281 : Fin 10 → Fin 10 → ℕ := ![e8K_3106, e8K_2425, e8K_4850, e8K_2064, e8K_3160, e8K_4881, e8K_3283, e8K_3274, e8K_2040, e8K_4882]
theorem e8ok_3281 : CheckData e8C_3281 e8K_3281 e8P_3281 e8G_3281 e8Ct_3281 e8Kt_3281 e8Q_3281 e8H_3281 := by
  decide +kernel
theorem e8ca_3281 : e8cert.CheckAt ⟨3281, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3281
def e8Ct_3282 : Fin 10 → Mat 10 := ![e8C_3107, e8C_3945, e8C_4883, e8C_2546, e8C_2276, e8C_4765, e8C_2042, e8C_3275, e8C_4882, e8C_2040]
def e8Kt_3282 : Fin 10 → Fin 10 → ℕ := ![e8K_3107, e8K_3945, e8K_4883, e8K_2546, e8K_2276, e8K_4765, e8K_2042, e8K_3275, e8K_4882, e8K_2040]
theorem e8ok_3282 : CheckData e8C_3282 e8K_3282 e8P_3282 e8G_3282 e8Ct_3282 e8Kt_3282 e8Q_3282 e8H_3282 := by
  decide +kernel
theorem e8ca_3282 : e8cert.CheckAt ⟨3282, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3282
def e8Ct_3283 : Fin 10 → Mat 10 := ![e8C_3108, e8C_2427, e8C_4852, e8C_2065, e8C_3163, e8C_4111, e8C_2041, e8C_3287, e8C_3281, e8C_4884]
def e8Kt_3283 : Fin 10 → Fin 10 → ℕ := ![e8K_3108, e8K_2427, e8K_4852, e8K_2065, e8K_3163, e8K_4111, e8K_2041, e8K_3287, e8K_3281, e8K_4884]
theorem e8ok_3283 : CheckData e8C_3283 e8K_3283 e8P_3283 e8G_3283 e8Ct_3283 e8Kt_3283 e8Q_3283 e8H_3283 := by
  decide +kernel
theorem e8ca_3283 : e8cert.CheckAt ⟨3283, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3283
def e8Ct_3284 : Fin 10 → Mat 10 := ![e8C_3109, e8C_3948, e8C_4885, e8C_2553, e8C_2280, e8C_4886, e8C_4884, e8C_3288, e8C_2042, e8C_2041]
def e8Kt_3284 : Fin 10 → Fin 10 → ℕ := ![e8K_3109, e8K_3948, e8K_4885, e8K_2553, e8K_2280, e8K_4886, e8K_4884, e8K_3288, e8K_2042, e8K_2041]
theorem e8ok_3284 : CheckData e8C_3284 e8K_3284 e8P_3284 e8G_3284 e8Ct_3284 e8Kt_3284 e8Q_3284 e8H_3284 := by
  decide +kernel
theorem e8ca_3284 : e8cert.CheckAt ⟨3284, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3284
def e8Ct_3285 : Fin 10 → Mat 10 := ![e8C_3110, e8C_3879, e8C_2042, e8C_2558, e8C_2282, e8C_4887, e8C_4883, e8C_2045, e8C_4885, e8C_3256]
def e8Kt_3285 : Fin 10 → Fin 10 → ℕ := ![e8K_3110, e8K_3879, e8K_2042, e8K_2558, e8K_2282, e8K_4887, e8K_4883, e8K_2045, e8K_4885, e8K_3256]
theorem e8ok_3285 : CheckData e8C_3285 e8K_3285 e8P_3285 e8G_3285 e8Ct_3285 e8Kt_3285 e8Q_3285 e8H_3285 := by
  decide +kernel
theorem e8ca_3285 : e8cert.CheckAt ⟨3285, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3285
def e8Ct_3286 : Fin 10 → Mat 10 := ![e8C_3111, e8C_4888, e8C_4887, e8C_4091, e8C_3696, e8C_2042, e8C_4889, e8C_2046, e8C_4886, e8C_3265]
def e8Kt_3286 : Fin 10 → Fin 10 → ℕ := ![e8K_3111, e8K_4888, e8K_4887, e8K_4091, e8K_3696, e8K_2042, e8K_4889, e8K_2046, e8K_4886, e8K_3265]
theorem e8ok_3286 : CheckData e8C_3286 e8K_3286 e8P_3286 e8G_3286 e8Ct_3286 e8Kt_3286 e8Q_3286 e8H_3286 := by
  decide +kernel
theorem e8ca_3286 : e8cert.CheckAt ⟨3286, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3286
def e8Ct_3287 : Fin 10 → Mat 10 := ![e8C_3112, e8C_2431, e8C_4855, e8C_2066, e8C_3170, e8C_2590, e8C_2043, e8C_3276, e8C_3283, e8C_4890]
def e8Kt_3287 : Fin 10 → Fin 10 → ℕ := ![e8K_3112, e8K_2431, e8K_4855, e8K_2066, e8K_3170, e8K_2590, e8K_2043, e8K_3276, e8K_3283, e8K_4890]
theorem e8ok_3287 : CheckData e8C_3287 e8K_3287 e8P_3287 e8G_3287 e8Ct_3287 e8Kt_3287 e8Q_3287 e8H_3287 := by
  decide +kernel
theorem e8ca_3287 : e8cert.CheckAt ⟨3287, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3287
def e8Ct_3288 : Fin 10 → Mat 10 := ![e8C_3113, e8C_3952, e8C_4891, e8C_2569, e8C_2290, e8C_4892, e8C_4890, e8C_2044, e8C_3284, e8C_2043]
def e8Kt_3288 : Fin 10 → Fin 10 → ℕ := ![e8K_3113, e8K_3952, e8K_4891, e8K_2569, e8K_2290, e8K_4892, e8K_4890, e8K_2044, e8K_3284, e8K_2043]
theorem e8ok_3288 : CheckData e8C_3288 e8K_3288 e8P_3288 e8G_3288 e8Ct_3288 e8Kt_3288 e8Q_3288 e8H_3288 := by
  decide +kernel
theorem e8ca_3288 : e8cert.CheckAt ⟨3288, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3288
def e8Ct_3289 : Fin 10 → Mat 10 := ![e8C_3114, e8C_3881, e8C_2044, e8C_2574, e8C_2292, e8C_4893, e8C_4877, e8C_4891, e8C_2045, e8C_3258]
def e8Kt_3289 : Fin 10 → Fin 10 → ℕ := ![e8K_3114, e8K_3881, e8K_2044, e8K_2574, e8K_2292, e8K_4893, e8K_4877, e8K_4891, e8K_2045, e8K_3258]
theorem e8ok_3289 : CheckData e8C_3289 e8K_3289 e8P_3289 e8G_3289 e8Ct_3289 e8Kt_3289 e8Q_3289 e8H_3289 := by
  decide +kernel
theorem e8ca_3289 : e8cert.CheckAt ⟨3289, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3289
def e8Ct_3290 : Fin 10 → Mat 10 := ![e8C_3115, e8C_4894, e8C_4893, e8C_4110, e8C_3718, e8C_2044, e8C_4895, e8C_4892, e8C_2046, e8C_3267]
def e8Kt_3290 : Fin 10 → Fin 10 → ℕ := ![e8K_3115, e8K_4894, e8K_4893, e8K_4110, e8K_3718, e8K_2044, e8K_4895, e8K_4892, e8K_2046, e8K_3267]
theorem e8ok_3290 : CheckData e8C_3290 e8K_3290 e8P_3290 e8G_3290 e8Ct_3290 e8Kt_3290 e8Q_3290 e8H_3290 := by
  decide +kernel
theorem e8ca_3290 : e8cert.CheckAt ⟨3290, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3290
def e8Ct_3291 : Fin 10 → Mat 10 := ![e8C_3116, e8C_4896, e8C_2046, e8C_4121, e8C_3728, e8C_2045, e8C_4897, e8C_4887, e8C_4893, e8C_4858]
def e8Kt_3291 : Fin 10 → Fin 10 → ℕ := ![e8K_3116, e8K_4896, e8K_2046, e8K_4121, e8K_3728, e8K_2045, e8K_4897, e8K_4887, e8K_4893, e8K_4858]
theorem e8ok_3291 : CheckData e8C_3291 e8K_3291 e8P_3291 e8G_3291 e8Ct_3291 e8Kt_3291 e8Q_3291 e8H_3291 := by
  decide +kernel
theorem e8ca_3291 : e8cert.CheckAt ⟨3291, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3291
def e8Ct_3292 : Fin 10 → Mat 10 := ![e8C_3118, e8C_2046, e8C_4896, e8C_4127, e8C_4172, e8C_2435, e8C_4898, e8C_4888, e8C_4894, e8C_2410]
def e8Kt_3292 : Fin 10 → Fin 10 → ℕ := ![e8K_3118, e8K_2046, e8K_4896, e8K_4127, e8K_4172, e8K_2435, e8K_4898, e8K_4888, e8K_4894, e8K_2410]
theorem e8ok_3292 : CheckData e8C_3292 e8K_3292 e8P_3292 e8G_3292 e8Ct_3292 e8Kt_3292 e8Q_3292 e8H_3292 := by
  decide +kernel
theorem e8ca_3292 : e8cert.CheckAt ⟨3292, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3292
def e8Ct_3293 : Fin 10 → Mat 10 := ![e8C_3119, e8C_4899, e8C_4897, e8C_4809, e8C_3740, e8C_3279, e8C_2046, e8C_4900, e8C_4895, e8C_3270]
def e8Kt_3293 : Fin 10 → Fin 10 → ℕ := ![e8K_3119, e8K_4899, e8K_4897, e8K_4809, e8K_3740, e8K_3279, e8K_2046, e8K_4900, e8K_4895, e8K_3270]
theorem e8ok_3293 : CheckData e8C_3293 e8K_3293 e8P_3293 e8G_3293 e8Ct_3293 e8Kt_3293 e8Q_3293 e8H_3293 := by
  decide +kernel
theorem e8ca_3293 : e8cert.CheckAt ⟨3293, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3293
def e8Ct_3294 : Fin 10 → Mat 10 := ![e8C_2067, e8C_2437, e8C_3324, e8C_3381, e8C_3359, e8C_3314, e8C_3300, e8C_3296, e8C_2047, e8C_4901]
def e8Kt_3294 : Fin 10 → Fin 10 → ℕ := ![e8K_2067, e8K_2437, e8K_3324, e8K_3381, e8K_3359, e8K_3314, e8K_3300, e8K_3296, e8K_2047, e8K_4901]
theorem e8ok_3294 : CheckData e8C_3294 e8K_3294 e8P_3294 e8G_3294 e8Ct_3294 e8Kt_3294 e8Q_3294 e8H_3294 := by
  decide +kernel
theorem e8ca_3294 : e8cert.CheckAt ⟨3294, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3294
def e8Ct_3295 : Fin 10 → Mat 10 := ![e8C_2068, e8C_3393, e8C_3328, e8C_3373, e8C_3358, e8C_3315, e8C_3301, e8C_3299, e8C_4902, e8C_2047]
def e8Kt_3295 : Fin 10 → Fin 10 → ℕ := ![e8K_2068, e8K_3393, e8K_3328, e8K_3373, e8K_3358, e8K_3315, e8K_3301, e8K_3299, e8K_4902, e8K_2047]
theorem e8ok_3295 : CheckData e8C_3295 e8K_3295 e8P_3295 e8G_3295 e8Ct_3295 e8Kt_3295 e8Q_3295 e8H_3295 := by
  decide +kernel
theorem e8ca_3295 : e8cert.CheckAt ⟨3295, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3295
def e8Ct_3296 : Fin 10 → Mat 10 := ![e8C_2069, e8C_2439, e8C_3334, e8C_4860, e8C_3348, e8C_3316, e8C_2591, e8C_2048, e8C_3294, e8C_3313]
def e8Kt_3296 : Fin 10 → Fin 10 → ℕ := ![e8K_2069, e8K_2439, e8K_3334, e8K_4860, e8K_3348, e8K_3316, e8K_2591, e8K_2048, e8K_3294, e8K_3313]
theorem e8ok_3296 : CheckData e8C_3296 e8K_3296 e8P_3296 e8G_3296 e8Ct_3296 e8Kt_3296 e8Q_3296 e8H_3296 := by
  decide +kernel
theorem e8ca_3296 : e8cert.CheckAt ⟨3296, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3296
def e8Ct_3297 : Fin 10 → Mat 10 := ![e8C_2070, e8C_3402, e8C_3337, e8C_4903, e8C_3347, e8C_3317, e8C_3308, e8C_4904, e8C_2049, e8C_2048]
def e8Kt_3297 : Fin 10 → Fin 10 → ℕ := ![e8K_2070, e8K_3402, e8K_3337, e8K_4903, e8K_3347, e8K_3317, e8K_3308, e8K_4904, e8K_2049, e8K_2048]
theorem e8ok_3297 : CheckData e8C_3297 e8K_3297 e8P_3297 e8G_3297 e8Ct_3297 e8Kt_3297 e8Q_3297 e8H_3297 := by
  decide +kernel
theorem e8ca_3297 : e8cert.CheckAt ⟨3297, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3297
def e8Ct_3298 : Fin 10 → Mat 10 := ![e8C_3329, e8C_4785, e8C_4695, e8C_2049, e8C_4747, e8C_3318, e8C_4814, e8C_3204, e8C_4903, e8C_3262]
def e8Kt_3298 : Fin 10 → Fin 10 → ℕ := ![e8K_3329, e8K_4785, e8K_4695, e8K_2049, e8K_4747, e8K_3318, e8K_4814, e8K_3204, e8K_4903, e8K_3262]
theorem e8ok_3298 : CheckData e8C_3298 e8K_3298 e8P_3298 e8G_3298 e8Ct_3298 e8Kt_3298 e8Q_3298 e8H_3298 := by
  decide +kernel
theorem e8ca_3298 : e8cert.CheckAt ⟨3298, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3298
def e8Ct_3299 : Fin 10 → Mat 10 := ![e8C_2072, e8C_4772, e8C_3348, e8C_3204, e8C_3357, e8C_3319, e8C_3313, e8C_2049, e8C_4905, e8C_3295]
def e8Kt_3299 : Fin 10 → Fin 10 → ℕ := ![e8K_2072, e8K_4772, e8K_3348, e8K_3204, e8K_3357, e8K_3319, e8K_3313, e8K_2049, e8K_4905, e8K_3295]
theorem e8ok_3299 : CheckData e8C_3299 e8K_3299 e8P_3299 e8G_3299 e8Ct_3299 e8Kt_3299 e8Q_3299 e8H_3299 := by
  decide +kernel
theorem e8ca_3299 : e8cert.CheckAt ⟨3299, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3299

theorem e8chunk65 : ∀ (i : ℕ) (h : i < 5739), 3250 ≤ i → i < 3300 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3250, e8ca_3251, e8ca_3252, e8ca_3253, e8ca_3254, e8ca_3255, e8ca_3256, e8ca_3257, e8ca_3258, e8ca_3259, e8ca_3260, e8ca_3261, e8ca_3262, e8ca_3263, e8ca_3264, e8ca_3265, e8ca_3266, e8ca_3267, e8ca_3268, e8ca_3269, e8ca_3270, e8ca_3271, e8ca_3272, e8ca_3273, e8ca_3274, e8ca_3275, e8ca_3276, e8ca_3277, e8ca_3278, e8ca_3279, e8ca_3280, e8ca_3281, e8ca_3282, e8ca_3283, e8ca_3284, e8ca_3285, e8ca_3286, e8ca_3287, e8ca_3288, e8ca_3289, e8ca_3290, e8ca_3291, e8ca_3292, e8ca_3293, e8ca_3294, e8ca_3295, e8ca_3296, e8ca_3297, e8ca_3298, e8ca_3299]

end QuiverMutation.COQ3
