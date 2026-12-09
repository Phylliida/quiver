import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3200–3249 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3200 : Fin 10 → Mat 10 := ![e8C_4575, e8C_3781, e8C_2868, e8C_3387, e8C_3222, e8C_3123, e8C_3211, e8C_4784, e8C_1994, e8C_1993]
def e8Kt_3200 : Fin 10 → Fin 10 → ℕ := ![e8K_4575, e8K_3781, e8K_2868, e8K_3387, e8K_3222, e8K_3123, e8K_3211, e8K_4784, e8K_1994, e8K_1993]
theorem e8ok_3200 : CheckData e8C_3200 e8K_3200 e8P_3200 e8G_3200 e8Ct_3200 e8Kt_3200 e8Q_3200 e8H_3200 := by
  decide +kernel
theorem e8ca_3200 : e8cert.CheckAt ⟨3200, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3200
def e8Ct_3201 : Fin 10 → Mat 10 := ![e8C_1994, e8C_4435, e8C_3156, e8C_3389, e8C_3921, e8C_4693, e8C_4780, e8C_3366, e8C_4575, e8C_3189]
def e8Kt_3201 : Fin 10 → Fin 10 → ℕ := ![e8K_1994, e8K_4435, e8K_3156, e8K_3389, e8K_3921, e8K_4693, e8K_4780, e8K_3366, e8K_4575, e8K_3189]
theorem e8ok_3201 : CheckData e8C_3201 e8K_3201 e8P_3201 e8G_3201 e8Ct_3201 e8Kt_3201 e8Q_3201 e8H_3201 := by
  decide +kernel
theorem e8ca_3201 : e8cert.CheckAt ⟨3201, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3201
def e8Ct_3202 : Fin 10 → Mat 10 := ![e8C_3366, e8C_2859, e8C_2870, e8C_4416, e8C_3224, e8C_3125, e8C_3215, e8C_1994, e8C_4041, e8C_3198]
def e8Kt_3202 : Fin 10 → Fin 10 → ℕ := ![e8K_3366, e8K_2859, e8K_2870, e8K_4416, e8K_3224, e8K_3125, e8K_3215, e8K_1994, e8K_4041, e8K_3198]
theorem e8ok_3202 : CheckData e8C_3202 e8K_3202 e8P_3202 e8G_3202 e8Ct_3202 e8Kt_3202 e8Q_3202 e8H_3202 := by
  decide +kernel
theorem e8ca_3202 : e8cert.CheckAt ⟨3202, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3202
def e8Ct_3203 : Fin 10 → Mat 10 := ![e8C_4771, e8C_2329, e8C_2871, e8C_2114, e8C_2762, e8C_3126, e8C_3205, e8C_3197, e8C_1995, e8C_4785]
def e8Kt_3203 : Fin 10 → Fin 10 → ℕ := ![e8K_4771, e8K_2329, e8K_2871, e8K_2114, e8K_2762, e8K_3126, e8K_3205, e8K_3197, e8K_1995, e8K_4785]
theorem e8ok_3203 : CheckData e8C_3203 e8K_3203 e8P_3203 e8G_3203 e8Ct_3203 e8Kt_3203 e8Q_3203 e8H_3203 := by
  decide +kernel
theorem e8ca_3203 : e8cert.CheckAt ⟨3203, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3203
def e8Ct_3204 : Fin 10 → Mat 10 := ![e8C_3299, e8C_3790, e8C_2872, e8C_3395, e8C_3230, e8C_3127, e8C_3208, e8C_3198, e8C_3298, e8C_1995]
def e8Kt_3204 : Fin 10 → Fin 10 → ℕ := ![e8K_3299, e8K_3790, e8K_2872, e8K_3395, e8K_3230, e8K_3127, e8K_3208, e8K_3198, e8K_3298, e8K_1995]
theorem e8ok_3204 : CheckData e8C_3204 e8K_3204 e8P_3204 e8G_3204 e8Ct_3204 e8Kt_3204 e8Q_3204 e8H_3204 := by
  decide +kernel
theorem e8ca_3204 : e8cert.CheckAt ⟨3204, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3204
def e8Ct_3205 : Fin 10 → Mat 10 := ![e8C_4773, e8C_2331, e8C_2873, e8C_2116, e8C_2750, e8C_3128, e8C_1996, e8C_2748, e8C_3203, e8C_4786]
def e8Kt_3205 : Fin 10 → Fin 10 → ℕ := ![e8K_4773, e8K_2331, e8K_2873, e8K_2116, e8K_2750, e8K_3128, e8K_1996, e8K_2748, e8K_3203, e8K_4786]
theorem e8ok_3205 : CheckData e8C_3205 e8K_3205 e8P_3205 e8G_3205 e8Ct_3205 e8Kt_3205 e8Q_3205 e8H_3205 := by
  decide +kernel
theorem e8ca_3205 : e8cert.CheckAt ⟨3205, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3205
def e8Ct_3206 : Fin 10 → Mat 10 := ![e8C_4787, e8C_3794, e8C_2874, e8C_3376, e8C_3058, e8C_3129, e8C_4788, e8C_3209, e8C_1997, e8C_1996]
def e8Kt_3206 : Fin 10 → Fin 10 → ℕ := ![e8K_4787, e8K_3794, e8K_2874, e8K_3376, e8K_3058, e8K_3129, e8K_4788, e8K_3209, e8K_1997, e8K_1996]
theorem e8ok_3206 : CheckData e8C_3206 e8K_3206 e8P_3206 e8G_3206 e8Ct_3206 e8Kt_3206 e8Q_3206 e8H_3206 := by
  decide +kernel
theorem e8ca_3206 : e8cert.CheckAt ⟨3206, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3206
def e8Ct_3207 : Fin 10 → Mat 10 := ![e8C_1997, e8C_4775, e8C_3796, e8C_3370, e8C_3051, e8C_3338, e8C_3340, e8C_2000, e8C_4787, e8C_3192]
def e8Kt_3207 : Fin 10 → Fin 10 → ℕ := ![e8K_1997, e8K_4775, e8K_3796, e8K_3370, e8K_3051, e8K_3338, e8K_3340, e8K_2000, e8K_4787, e8K_3192]
theorem e8ok_3207 : CheckData e8C_3207 e8K_3207 e8P_3207 e8G_3207 e8Ct_3207 e8Kt_3207 e8Q_3207 e8H_3207 := by
  decide +kernel
theorem e8ca_3207 : e8cert.CheckAt ⟨3207, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3207
def e8Ct_3208 : Fin 10 → Mat 10 := ![e8C_3340, e8C_3335, e8C_2875, e8C_4789, e8C_3057, e8C_3131, e8C_1997, e8C_3215, e8C_4747, e8C_3204]
def e8Kt_3208 : Fin 10 → Fin 10 → ℕ := ![e8K_3340, e8K_3335, e8K_2875, e8K_4789, e8K_3057, e8K_3131, e8K_1997, e8K_3215, e8K_4747, e8K_3204]
theorem e8ok_3208 : CheckData e8C_3208 e8K_3208 e8P_3208 e8G_3208 e8Ct_3208 e8Kt_3208 e8Q_3208 e8H_3208 := by
  decide +kernel
theorem e8ca_3208 : e8cert.CheckAt ⟨3208, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3208
def e8Ct_3209 : Fin 10 → Mat 10 := ![e8C_4790, e8C_3803, e8C_2876, e8C_3378, e8C_3059, e8C_3132, e8C_4791, e8C_1999, e8C_3206, e8C_1998]
def e8Kt_3209 : Fin 10 → Fin 10 → ℕ := ![e8K_4790, e8K_3803, e8K_2876, e8K_3378, e8K_3059, e8K_3132, e8K_4791, e8K_1999, e8K_3206, e8K_1998]
theorem e8ok_3209 : CheckData e8C_3209 e8K_3209 e8P_3209 e8G_3209 e8Ct_3209 e8Kt_3209 e8Q_3209 e8H_3209 := by
  decide +kernel
theorem e8ca_3209 : e8cert.CheckAt ⟨3209, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3209
def e8Ct_3210 : Fin 10 → Mat 10 := ![e8C_1999, e8C_4778, e8C_3805, e8C_3371, e8C_3052, e8C_4701, e8C_4792, e8C_4790, e8C_2000, e8C_3194]
def e8Kt_3210 : Fin 10 → Fin 10 → ℕ := ![e8K_1999, e8K_4778, e8K_3805, e8K_3371, e8K_3052, e8K_4701, e8K_4792, e8K_4790, e8K_2000, e8K_3194]
theorem e8ok_3210 : CheckData e8C_3210 e8K_3210 e8P_3210 e8G_3210 e8Ct_3210 e8Kt_3210 e8Q_3210 e8H_3210 := by
  decide +kernel
theorem e8ca_3210 : e8cert.CheckAt ⟨3210, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3210
def e8Ct_3211 : Fin 10 → Mat 10 := ![e8C_4792, e8C_4793, e8C_2877, e8C_4794, e8C_3055, e8C_3134, e8C_1999, e8C_4795, e8C_2001, e8C_3200]
def e8Kt_3211 : Fin 10 → Fin 10 → ℕ := ![e8K_4792, e8K_4793, e8K_2877, e8K_4794, e8K_3055, e8K_3134, e8K_1999, e8K_4795, e8K_2001, e8K_3200]
theorem e8ok_3211 : CheckData e8C_3211 e8K_3211 e8P_3211 e8G_3211 e8Ct_3211 e8Kt_3211 e8Q_3211 e8H_3211 := by
  decide +kernel
theorem e8ca_3211 : e8cert.CheckAt ⟨3211, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3211
def e8Ct_3212 : Fin 10 → Mat 10 := ![e8C_2001, e8C_3926, e8C_3811, e8C_3791, e8C_3050, e8C_2908, e8C_2000, e8C_2910, e8C_4792, e8C_4780]
def e8Kt_3212 : Fin 10 → Fin 10 → ℕ := ![e8K_2001, e8K_3926, e8K_3811, e8K_3791, e8K_3050, e8K_2908, e8K_2000, e8K_2910, e8K_4792, e8K_4780]
theorem e8ok_3212 : CheckData e8C_3212 e8K_3212 e8P_3212 e8G_3212 e8Ct_3212 e8Kt_3212 e8Q_3212 e8H_3212 := by
  decide +kernel
theorem e8ca_3212 : e8cert.CheckAt ⟨3212, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3212
def e8Ct_3213 : Fin 10 → Mat 10 := ![e8C_4156, e8C_2001, e8C_3580, e8C_3899, e8C_3056, e8C_3137, e8C_2342, e8C_3818, e8C_4793, e8C_2327]
def e8Kt_3213 : Fin 10 → Fin 10 → ℕ := ![e8K_4156, e8K_2001, e8K_3580, e8K_3899, e8K_3056, e8K_3137, e8K_2342, e8K_3818, e8K_4793, e8K_2327]
theorem e8ok_3213 : CheckData e8C_3213 e8K_3213 e8P_3213 e8G_3213 e8Ct_3213 e8Kt_3213 e8Q_3213 e8H_3213 := by
  decide +kernel
theorem e8ca_3213 : e8cert.CheckAt ⟨3213, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3213
def e8Ct_3214 : Fin 10 → Mat 10 := ![e8C_3791, e8C_3899, e8C_2607, e8C_2001, e8C_3053, e8C_3138, e8C_2098, e8C_3789, e8C_4794, e8C_2112]
def e8Kt_3214 : Fin 10 → Fin 10 → ℕ := ![e8K_3791, e8K_3899, e8K_2607, e8K_2001, e8K_3053, e8K_3138, e8K_2098, e8K_3789, e8K_4794, e8K_2112]
theorem e8ok_3214 : CheckData e8C_3214 e8K_3214 e8P_3214 e8G_3214 e8Ct_3214 e8Kt_3214 e8Q_3214 e8H_3214 := by
  decide +kernel
theorem e8ca_3214 : e8cert.CheckAt ⟨3214, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3214
def e8Ct_3215 : Fin 10 → Mat 10 := ![e8C_2910, e8C_2639, e8C_2879, e8C_4144, e8C_3054, e8C_2817, e8C_3208, e8C_2001, e8C_4160, e8C_3202]
def e8Kt_3215 : Fin 10 → Fin 10 → ℕ := ![e8K_2910, e8K_2639, e8K_2879, e8K_4144, e8K_3054, e8K_2817, e8K_3208, e8K_2001, e8K_4160, e8K_3202]
theorem e8ok_3215 : CheckData e8C_3215 e8K_3215 e8P_3215 e8G_3215 e8Ct_3215 e8Kt_3215 e8Q_3215 e8H_3215 := by
  decide +kernel
theorem e8ca_3215 : e8cert.CheckAt ⟨3215, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3215
def e8Ct_3216 : Fin 10 → Mat 10 := ![e8C_2003, e8C_2346, e8C_3785, e8C_3397, e8C_4604, e8C_3232, e8C_3776, e8C_2002, e8C_4796, e8C_3762]
def e8Kt_3216 : Fin 10 → Fin 10 → ℕ := ![e8K_2003, e8K_2346, e8K_3785, e8K_3397, e8K_4604, e8K_3232, e8K_3776, e8K_2002, e8K_4796, e8K_3762]
theorem e8ok_3216 : CheckData e8C_3216 e8K_3216 e8P_3216 e8G_3216 e8Ct_3216 e8Kt_3216 e8Q_3216 e8H_3216 := by
  decide +kernel
theorem e8ca_3216 : e8cert.CheckAt ⟨3216, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3216
def e8Ct_3217 : Fin 10 → Mat 10 := ![e8C_2004, e8C_2347, e8C_4431, e8C_3398, e8C_3062, e8C_3233, e8C_4596, e8C_4797, e8C_2002, e8C_4798]
def e8Kt_3217 : Fin 10 → Fin 10 → ℕ := ![e8K_2004, e8K_2347, e8K_4431, e8K_3398, e8K_3062, e8K_3233, e8K_4596, e8K_4797, e8K_2002, e8K_4798]
theorem e8ok_3217 : CheckData e8C_3217 e8K_3217 e8P_3217 e8G_3217 e8Ct_3217 e8Kt_3217 e8Q_3217 e8H_3217 := by
  decide +kernel
theorem e8ca_3217 : e8cert.CheckAt ⟨3217, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3217
def e8Ct_3218 : Fin 10 → Mat 10 := ![e8C_3223, e8C_3826, e8C_4799, e8C_3399, e8C_3060, e8C_3234, e8C_3925, e8C_4071, e8C_4798, e8C_2002]
def e8Kt_3218 : Fin 10 → Fin 10 → ℕ := ![e8K_3223, e8K_3826, e8K_4799, e8K_3399, e8K_3060, e8K_3234, e8K_3925, e8K_4071, e8K_4798, e8K_2002]
theorem e8ok_3218 : CheckData e8C_3218 e8K_3218 e8P_3218 e8G_3218 e8Ct_3218 e8Kt_3218 e8Q_3218 e8H_3218 := by
  decide +kernel
theorem e8ca_3218 : e8cert.CheckAt ⟨3218, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3218
def e8Ct_3219 : Fin 10 → Mat 10 := ![e8C_4796, e8C_2349, e8C_2883, e8C_2120, e8C_3226, e8C_2759, e8C_3197, e8C_3221, e8C_2003, e8C_4800]
def e8Kt_3219 : Fin 10 → Fin 10 → ℕ := ![e8K_4796, e8K_2349, e8K_2883, e8K_2120, e8K_3226, e8K_2759, e8K_3197, e8K_3221, e8K_2003, e8K_4800]
theorem e8ok_3219 : CheckData e8C_3219 e8K_3219 e8P_3219 e8G_3219 e8Ct_3219 e8Kt_3219 e8Q_3219 e8H_3219 := by
  decide +kernel
theorem e8ca_3219 : e8cert.CheckAt ⟨3219, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3219
def e8Ct_3220 : Fin 10 → Mat 10 := ![e8C_4065, e8C_3830, e8C_2884, e8C_3401, e8C_3227, e8C_3235, e8C_3198, e8C_3224, e8C_4066, e8C_2003]
def e8Kt_3220 : Fin 10 → Fin 10 → ℕ := ![e8K_4065, e8K_3830, e8K_2884, e8K_3401, e8K_3227, e8K_3235, e8K_3198, e8K_3224, e8K_4066, e8K_2003]
theorem e8ok_3220 : CheckData e8C_3220 e8K_3220 e8P_3220 e8G_3220 e8Ct_3220 e8Kt_3220 e8Q_3220 e8H_3220 := by
  decide +kernel
theorem e8ca_3220 : e8cert.CheckAt ⟨3220, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3220
def e8Ct_3221 : Fin 10 → Mat 10 := ![e8C_4797, e8C_2351, e8C_2885, e8C_2122, e8C_2749, e8C_2774, e8C_3199, e8C_2004, e8C_3219, e8C_4801]
def e8Kt_3221 : Fin 10 → Fin 10 → ℕ := ![e8K_4797, e8K_2351, e8K_2885, e8K_2122, e8K_2749, e8K_2774, e8K_3199, e8K_2004, e8K_3219, e8K_4801]
theorem e8ok_3221 : CheckData e8C_3221 e8K_3221 e8P_3221 e8G_3221 e8Ct_3221 e8Kt_3221 e8Q_3221 e8H_3221 := by
  decide +kernel
theorem e8ca_3221 : e8cert.CheckAt ⟨3221, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3221
def e8Ct_3222 : Fin 10 → Mat 10 := ![e8C_4802, e8C_3834, e8C_2886, e8C_3398, e8C_3062, e8C_3236, e8C_3200, e8C_4803, e8C_2005, e8C_2004]
def e8Kt_3222 : Fin 10 → Fin 10 → ℕ := ![e8K_4802, e8K_3834, e8K_2886, e8K_3398, e8K_3062, e8K_3236, e8K_3200, e8K_4803, e8K_2005, e8K_2004]
theorem e8ok_3222 : CheckData e8C_3222 e8K_3222 e8P_3222 e8G_3222 e8Ct_3222 e8Kt_3222 e8Q_3222 e8H_3222 := by
  decide +kernel
theorem e8ca_3222 : e8cert.CheckAt ⟨3222, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3222
def e8Ct_3223 : Fin 10 → Mat 10 := ![e8C_2005, e8C_4799, e8C_3836, e8C_3396, e8C_3060, e8C_3237, e8C_3921, e8C_3667, e8C_4802, e8C_3218]
def e8Kt_3223 : Fin 10 → Fin 10 → ℕ := ![e8K_2005, e8K_4799, e8K_3836, e8K_3396, e8K_3060, e8K_3237, e8K_3921, e8K_3667, e8K_4802, e8K_3218]
theorem e8ok_3223 : CheckData e8C_3223 e8K_3223 e8P_3223 e8G_3223 e8Ct_3223 e8Kt_3223 e8Q_3223 e8H_3223 := by
  decide +kernel
theorem e8ca_3223 : e8cert.CheckAt ⟨3223, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3223
def e8Ct_3224 : Fin 10 → Mat 10 := ![e8C_3667, e8C_3443, e8C_2887, e8C_4804, e8C_3061, e8C_3238, e8C_3202, e8C_2005, e8C_3666, e8C_3220]
def e8Kt_3224 : Fin 10 → Fin 10 → ℕ := ![e8K_3667, e8K_3443, e8K_2887, e8K_4804, e8K_3061, e8K_3238, e8K_3202, e8K_2005, e8K_3666, e8K_3220]
theorem e8ok_3224 : CheckData e8C_3224 e8K_3224 e8P_3224 e8G_3224 e8Ct_3224 e8Kt_3224 e8Q_3224 e8H_3224 := by
  decide +kernel
theorem e8ca_3224 : e8cert.CheckAt ⟨3224, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3224
def e8Ct_3225 : Fin 10 → Mat 10 := ![e8C_2006, e8C_2356, e8C_4440, e8C_3403, e8C_3063, e8C_3239, e8C_3229, e8C_4604, e8C_4805, e8C_4806]
def e8Kt_3225 : Fin 10 → Fin 10 → ℕ := ![e8K_2006, e8K_2356, e8K_4440, e8K_3403, e8K_3063, e8K_3239, e8K_3229, e8K_4604, e8K_4805, e8K_4806]
theorem e8ok_3225 : CheckData e8C_3225 e8K_3225 e8P_3225 e8G_3225 e8Ct_3225 e8Kt_3225 e8Q_3225 e8H_3225 := by
  decide +kernel
theorem e8ca_3225 : e8cert.CheckAt ⟨3225, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3225
def e8Ct_3226 : Fin 10 → Mat 10 := ![e8C_4805, e8C_2357, e8C_2889, e8C_2124, e8C_3228, e8C_3240, e8C_2762, e8C_3219, e8C_2006, e8C_4807]
def e8Kt_3226 : Fin 10 → Fin 10 → ℕ := ![e8K_4805, e8K_2357, e8K_2889, e8K_2124, e8K_3228, e8K_3240, e8K_2762, e8K_3219, e8K_2006, e8K_4807]
theorem e8ok_3226 : CheckData e8C_3226 e8K_3226 e8P_3226 e8G_3226 e8Ct_3226 e8Kt_3226 e8Q_3226 e8H_3226 := by
  decide +kernel
theorem e8ca_3226 : e8cert.CheckAt ⟨3226, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3226
def e8Ct_3227 : Fin 10 → Mat 10 := ![e8C_4808, e8C_3842, e8C_2890, e8C_3403, e8C_3063, e8C_3241, e8C_3230, e8C_3220, e8C_4809, e8C_2006]
def e8Kt_3227 : Fin 10 → Fin 10 → ℕ := ![e8K_4808, e8K_3842, e8K_2890, e8K_3403, e8K_3063, e8K_3241, e8K_3230, e8K_3220, e8K_4809, e8K_2006]
theorem e8ok_3227 : CheckData e8C_3227 e8K_3227 e8P_3227 e8G_3227 e8Ct_3227 e8Kt_3227 e8Q_3227 e8H_3227 := by
  decide +kernel
theorem e8ca_3227 : e8cert.CheckAt ⟨3227, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3227
def e8Ct_3228 : Fin 10 → Mat 10 := ![e8C_4810, e8C_2359, e8C_2891, e8C_2125, e8C_2007, e8C_3242, e8C_3231, e8C_2749, e8C_3226, e8C_4811]
def e8Kt_3228 : Fin 10 → Fin 10 → ℕ := ![e8K_4810, e8K_2359, e8K_2891, e8K_2125, e8K_2007, e8K_3242, e8K_3231, e8K_2749, e8K_3226, e8K_4811]
theorem e8ok_3228 : CheckData e8C_3228 e8K_3228 e8P_3228 e8G_3228 e8Ct_3228 e8Kt_3228 e8Q_3228 e8H_3228 := by
  decide +kernel
theorem e8ca_3228 : e8cert.CheckAt ⟨3228, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3228
def e8Ct_3229 : Fin 10 → Mat 10 := ![e8C_2009, e8C_2360, e8C_4145, e8C_2626, e8C_3066, e8C_2634, e8C_4599, e8C_3225, e8C_3992, e8C_4812]
def e8Kt_3229 : Fin 10 → Fin 10 → ℕ := ![e8K_2009, e8K_2360, e8K_4145, e8K_2626, e8K_3066, e8K_2634, e8K_4599, e8K_3225, e8K_3992, e8K_4812]
theorem e8ok_3229 : CheckData e8C_3229 e8K_3229 e8P_3229 e8G_3229 e8Ct_3229 e8Kt_3229 e8Q_3229 e8H_3229 := by
  decide +kernel
theorem e8ca_3229 : e8cert.CheckAt ⟨3229, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3229
def e8Ct_3230 : Fin 10 → Mat 10 := ![e8C_4813, e8C_3846, e8C_2627, e8C_2626, e8C_3066, e8C_2633, e8C_3204, e8C_3227, e8C_4814, e8C_2009]
def e8Kt_3230 : Fin 10 → Fin 10 → ℕ := ![e8K_4813, e8K_3846, e8K_2627, e8K_2626, e8K_3066, e8K_2633, e8K_3204, e8K_3227, e8K_4814, e8K_2009]
theorem e8ok_3230 : CheckData e8C_3230 e8K_3230 e8P_3230 e8G_3230 e8Ct_3230 e8Kt_3230 e8Q_3230 e8H_3230 := by
  decide +kernel
theorem e8ca_3230 : e8cert.CheckAt ⟨3230, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3230
def e8Ct_3231 : Fin 10 → Mat 10 := ![e8C_4815, e8C_2362, e8C_2892, e8C_2126, e8C_2010, e8C_2766, e8C_2750, e8C_3228, e8C_2762, e8C_4816]
def e8Kt_3231 : Fin 10 → Fin 10 → ℕ := ![e8K_4815, e8K_2362, e8K_2892, e8K_2126, e8K_2010, e8K_2766, e8K_2750, e8K_3228, e8K_2762, e8K_4816]
theorem e8ok_3231 : CheckData e8C_3231 e8K_3231 e8P_3231 e8G_3231 e8Ct_3231 e8Kt_3231 e8Q_3231 e8H_3231 := by
  decide +kernel
theorem e8ca_3231 : e8cert.CheckAt ⟨3231, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3231
def e8Ct_3232 : Fin 10 → Mat 10 := ![e8C_2014, e8C_2363, e8C_4271, e8C_2514, e8C_4616, e8C_4575, e8C_3216, e8C_2013, e8C_3980, e8C_4784]
def e8Kt_3232 : Fin 10 → Fin 10 → ℕ := ![e8K_2014, e8K_2363, e8K_4271, e8K_2514, e8K_4616, e8K_4575, e8K_3216, e8K_2013, e8K_3980, e8K_4784]
theorem e8ok_3232 : CheckData e8C_3232 e8K_3232 e8P_3232 e8G_3232 e8Ct_3232 e8Kt_3232 e8Q_3232 e8H_3232 := by
  decide +kernel
theorem e8ca_3232 : e8cert.CheckAt ⟨3232, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3232
def e8Ct_3233 : Fin 10 → Mat 10 := ![e8C_2015, e8C_2364, e8C_4162, e8C_2644, e8C_3072, e8C_4576, e8C_3217, e8C_4151, e8C_2013, e8C_4817]
def e8Kt_3233 : Fin 10 → Fin 10 → ℕ := ![e8K_2015, e8K_2364, e8K_4162, e8K_2644, e8K_3072, e8K_4576, e8K_3217, e8K_4151, e8K_2013, e8K_4817]
theorem e8ok_3233 : CheckData e8C_3233 e8K_3233 e8P_3233 e8G_3233 e8Ct_3233 e8Kt_3233 e8Q_3233 e8H_3233 := by
  decide +kernel
theorem e8ca_3233 : e8cert.CheckAt ⟨3233, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3233
def e8Ct_3234 : Fin 10 → Mat 10 := ![e8C_3237, e8C_3850, e8C_4818, e8C_3405, e8C_3070, e8C_4419, e8C_3218, e8C_4420, e8C_4817, e8C_2013]
def e8Kt_3234 : Fin 10 → Fin 10 → ℕ := ![e8K_3237, e8K_3850, e8K_4818, e8K_3405, e8K_3070, e8K_4419, e8K_3218, e8K_4420, e8K_4817, e8K_2013]
theorem e8ok_3234 : CheckData e8C_3234 e8K_3234 e8P_3234 e8G_3234 e8Ct_3234 e8Kt_3234 e8Q_3234 e8H_3234 := by
  decide +kernel
theorem e8ca_3234 : e8cert.CheckAt ⟨3234, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3234
def e8Ct_3235 : Fin 10 → Mat 10 := ![e8C_4783, e8C_3852, e8C_2895, e8C_3406, e8C_3241, e8C_3140, e8C_3220, e8C_3238, e8C_4819, e8C_2014]
def e8Kt_3235 : Fin 10 → Fin 10 → ℕ := ![e8K_4783, e8K_3852, e8K_2895, e8K_3406, e8K_3241, e8K_3140, e8K_3220, e8K_3238, e8K_4819, e8K_2014]
theorem e8ok_3235 : CheckData e8C_3235 e8K_3235 e8P_3235 e8G_3235 e8Ct_3235 e8Kt_3235 e8Q_3235 e8H_3235 := by
  decide +kernel
theorem e8ca_3235 : e8cert.CheckAt ⟨3235, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3235
def e8Ct_3236 : Fin 10 → Mat 10 := ![e8C_4820, e8C_3854, e8C_2645, e8C_2644, e8C_3072, e8C_3142, e8C_3222, e8C_4821, e8C_2016, e8C_2015]
def e8Kt_3236 : Fin 10 → Fin 10 → ℕ := ![e8K_4820, e8K_3854, e8K_2645, e8K_2644, e8K_3072, e8K_3142, e8K_3222, e8K_4821, e8K_2016, e8K_2015]
theorem e8ok_3236 : CheckData e8C_3236 e8K_3236 e8P_3236 e8G_3236 e8Ct_3236 e8Kt_3236 e8Q_3236 e8H_3236 := by
  decide +kernel
theorem e8ca_3236 : e8cert.CheckAt ⟨3236, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3236
def e8Ct_3237 : Fin 10 → Mat 10 := ![e8C_2016, e8C_4818, e8C_3856, e8C_3405, e8C_3070, e8C_4711, e8C_3223, e8C_4822, e8C_4820, e8C_3234]
def e8Kt_3237 : Fin 10 → Fin 10 → ℕ := ![e8K_2016, e8K_4818, e8K_3856, e8K_3405, e8K_3070, e8K_4711, e8K_3223, e8K_4822, e8K_4820, e8K_3234]
theorem e8ok_3237 : CheckData e8C_3237 e8K_3237 e8P_3237 e8G_3237 e8Ct_3237 e8Kt_3237 e8Q_3237 e8H_3237 := by
  decide +kernel
theorem e8ca_3237 : e8cert.CheckAt ⟨3237, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3237
def e8Ct_3238 : Fin 10 → Mat 10 := ![e8C_4822, e8C_4403, e8C_2896, e8C_4040, e8C_3071, e8C_3144, e8C_3224, e8C_2016, e8C_4823, e8C_3235]
def e8Kt_3238 : Fin 10 → Fin 10 → ℕ := ![e8K_4822, e8K_4403, e8K_2896, e8K_4040, e8K_3071, e8K_3144, e8K_3224, e8K_2016, e8K_4823, e8K_3235]
theorem e8ok_3238 : CheckData e8C_3238 e8K_3238 e8P_3238 e8G_3238 e8Ct_3238 e8Kt_3238 e8Q_3238 e8H_3238 := by
  decide +kernel
theorem e8ca_3238 : e8cert.CheckAt ⟨3238, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3238
def e8Ct_3239 : Fin 10 → Mat 10 := ![e8C_2017, e8C_2371, e8C_4446, e8C_3407, e8C_3073, e8C_3243, e8C_3225, e8C_4616, e8C_4824, e8C_4825]
def e8Kt_3239 : Fin 10 → Fin 10 → ℕ := ![e8K_2017, e8K_2371, e8K_4446, e8K_3407, e8K_3073, e8K_3243, e8K_3225, e8K_4616, e8K_4824, e8K_4825]
theorem e8ok_3239 : CheckData e8C_3239 e8K_3239 e8P_3239 e8G_3239 e8Ct_3239 e8Kt_3239 e8Q_3239 e8H_3239 := by
  decide +kernel
theorem e8ca_3239 : e8cert.CheckAt ⟨3239, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3239
def e8Ct_3240 : Fin 10 → Mat 10 := ![e8C_4824, e8C_2372, e8C_2898, e8C_2130, e8C_3242, e8C_2764, e8C_3226, e8C_2759, e8C_2017, e8C_4826]
def e8Kt_3240 : Fin 10 → Fin 10 → ℕ := ![e8K_4824, e8K_2372, e8K_2898, e8K_2130, e8K_3242, e8K_2764, e8K_3226, e8K_2759, e8K_2017, e8K_4826]
theorem e8ok_3240 : CheckData e8C_3240 e8K_3240 e8P_3240 e8G_3240 e8Ct_3240 e8Kt_3240 e8Q_3240 e8H_3240 := by
  decide +kernel
theorem e8ca_3240 : e8cert.CheckAt ⟨3240, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3240
def e8Ct_3241 : Fin 10 → Mat 10 := ![e8C_4827, e8C_3861, e8C_2899, e8C_3407, e8C_3073, e8C_3244, e8C_3227, e8C_3235, e8C_4828, e8C_2017]
def e8Kt_3241 : Fin 10 → Fin 10 → ℕ := ![e8K_4827, e8K_3861, e8K_2899, e8K_3407, e8K_3073, e8K_3244, e8K_3227, e8K_3235, e8K_4828, e8K_2017]
theorem e8ok_3241 : CheckData e8C_3241 e8K_3241 e8P_3241 e8G_3241 e8Ct_3241 e8Kt_3241 e8Q_3241 e8H_3241 := by
  decide +kernel
theorem e8ca_3241 : e8cert.CheckAt ⟨3241, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3241
def e8Ct_3242 : Fin 10 → Mat 10 := ![e8C_4829, e8C_2374, e8C_2900, e8C_2131, e8C_2018, e8C_3245, e8C_3228, e8C_2751, e8C_3240, e8C_4830]
def e8Kt_3242 : Fin 10 → Fin 10 → ℕ := ![e8K_4829, e8K_2374, e8K_2900, e8K_2131, e8K_2018, e8K_3245, e8K_3228, e8K_2751, e8K_3240, e8K_4830]
theorem e8ok_3242 : CheckData e8C_3242 e8K_3242 e8P_3242 e8G_3242 e8Ct_3242 e8Kt_3242 e8Q_3242 e8H_3242 := by
  decide +kernel
theorem e8ca_3242 : e8cert.CheckAt ⟨3242, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3242
def e8Ct_3243 : Fin 10 → Mat 10 := ![e8C_2020, e8C_2375, e8C_4146, e8C_2630, e8C_3076, e8C_4583, e8C_2634, e8C_3239, e8C_4005, e8C_4831]
def e8Kt_3243 : Fin 10 → Fin 10 → ℕ := ![e8K_2020, e8K_2375, e8K_4146, e8K_2630, e8K_3076, e8K_4583, e8K_2634, e8K_3239, e8K_4005, e8K_4831]
theorem e8ok_3243 : CheckData e8C_3243 e8K_3243 e8P_3243 e8G_3243 e8Ct_3243 e8Kt_3243 e8Q_3243 e8H_3243 := by
  decide +kernel
theorem e8ca_3243 : e8cert.CheckAt ⟨3243, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3243
def e8Ct_3244 : Fin 10 → Mat 10 := ![e8C_4832, e8C_3865, e8C_2631, e8C_2630, e8C_3076, e8C_3146, e8C_2633, e8C_3241, e8C_4833, e8C_2020]
def e8Kt_3244 : Fin 10 → Fin 10 → ℕ := ![e8K_4832, e8K_3865, e8K_2631, e8K_2630, e8K_3076, e8K_3146, e8K_2633, e8K_3241, e8K_4833, e8K_2020]
theorem e8ok_3244 : CheckData e8C_3244 e8K_3244 e8P_3244 e8G_3244 e8Ct_3244 e8Kt_3244 e8Q_3244 e8H_3244 := by
  decide +kernel
theorem e8ca_3244 : e8cert.CheckAt ⟨3244, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3244
def e8Ct_3245 : Fin 10 → Mat 10 := ![e8C_4834, e8C_2377, e8C_2901, e8C_2132, e8C_2021, e8C_2752, e8C_2766, e8C_3242, e8C_2764, e8C_4835]
def e8Kt_3245 : Fin 10 → Fin 10 → ℕ := ![e8K_4834, e8K_2377, e8K_2901, e8K_2132, e8K_2021, e8K_2752, e8K_2766, e8K_3242, e8K_2764, e8K_4835]
theorem e8ok_3245 : CheckData e8C_3245 e8K_3245 e8P_3245 e8G_3245 e8Ct_3245 e8Kt_3245 e8Q_3245 e8H_3245 := by
  decide +kernel
theorem e8ca_3245 : e8cert.CheckAt ⟨3245, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3245
def e8Ct_3246 : Fin 10 → Mat 10 := ![e8C_2777, e8C_3869, e8C_2032, e8C_2588, e8C_4765, e8C_3250, e8C_2027, e8C_4142, e8C_4836, e8C_3680]
def e8Kt_3246 : Fin 10 → Fin 10 → ℕ := ![e8K_2777, e8K_3869, e8K_2032, e8K_2588, e8K_4765, e8K_3250, e8K_2027, e8K_4142, e8K_4836, e8K_3680]
theorem e8ok_3246 : CheckData e8C_3246 e8K_3246 e8P_3246 e8G_3246 e8Ct_3246 e8Kt_3246 e8Q_3246 e8H_3246 := by
  decide +kernel
theorem e8ca_3246 : e8cert.CheckAt ⟨3246, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3246
def e8Ct_3247 : Fin 10 → Mat 10 := ![e8C_2778, e8C_3870, e8C_2033, e8C_2560, e8C_4744, e8C_2029, e8C_4468, e8C_2027, e8C_4837, e8C_4838]
def e8Kt_3247 : Fin 10 → Fin 10 → ℕ := ![e8K_2778, e8K_3870, e8K_2033, e8K_2560, e8K_4744, e8K_2029, e8K_4468, e8K_2027, e8K_4837, e8K_4838]
theorem e8ok_3247 : CheckData e8C_3247 e8K_3247 e8P_3247 e8G_3247 e8Ct_3247 e8Kt_3247 e8Q_3247 e8H_3247 := by
  decide +kernel
theorem e8ca_3247 : e8cert.CheckAt ⟨3247, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3247
def e8Ct_3248 : Fin 10 → Mat 10 := ![e8C_2779, e8C_3871, e8C_2034, e8C_2576, e8C_4755, e8C_2030, e8C_4836, e8C_4839, e8C_2027, e8C_4840]
def e8Kt_3248 : Fin 10 → Fin 10 → ℕ := ![e8K_2779, e8K_3871, e8K_2034, e8K_2576, e8K_4755, e8K_2030, e8K_4836, e8K_4839, e8K_2027, e8K_4840]
theorem e8ok_3248 : CheckData e8C_3248 e8K_3248 e8P_3248 e8G_3248 e8Ct_3248 e8Kt_3248 e8Q_3248 e8H_3248 := by
  decide +kernel
theorem e8ca_3248 : e8cert.CheckAt ⟨3248, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3248
def e8Ct_3249 : Fin 10 → Mat 10 := ![e8C_2780, e8C_3872, e8C_3268, e8C_2587, e8C_4841, e8C_3259, e8C_4842, e8C_4838, e8C_4840, e8C_2027]
def e8Kt_3249 : Fin 10 → Fin 10 → ℕ := ![e8K_2780, e8K_3872, e8K_3268, e8K_2587, e8K_4841, e8K_3259, e8K_4842, e8K_4838, e8K_4840, e8K_2027]
theorem e8ok_3249 : CheckData e8C_3249 e8K_3249 e8P_3249 e8G_3249 e8Ct_3249 e8Kt_3249 e8Q_3249 e8H_3249 := by
  decide +kernel
theorem e8ca_3249 : e8cert.CheckAt ⟨3249, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3249

theorem e8chunk64 : ∀ (i : ℕ) (h : i < 5739), 3200 ≤ i → i < 3250 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3200, e8ca_3201, e8ca_3202, e8ca_3203, e8ca_3204, e8ca_3205, e8ca_3206, e8ca_3207, e8ca_3208, e8ca_3209, e8ca_3210, e8ca_3211, e8ca_3212, e8ca_3213, e8ca_3214, e8ca_3215, e8ca_3216, e8ca_3217, e8ca_3218, e8ca_3219, e8ca_3220, e8ca_3221, e8ca_3222, e8ca_3223, e8ca_3224, e8ca_3225, e8ca_3226, e8ca_3227, e8ca_3228, e8ca_3229, e8ca_3230, e8ca_3231, e8ca_3232, e8ca_3233, e8ca_3234, e8ca_3235, e8ca_3236, e8ca_3237, e8ca_3238, e8ca_3239, e8ca_3240, e8ca_3241, e8ca_3242, e8ca_3243, e8ca_3244, e8ca_3245, e8ca_3246, e8ca_3247, e8ca_3248, e8ca_3249]

end QuiverMutation.COQ3
