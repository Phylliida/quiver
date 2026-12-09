import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3150–3199 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3150 : Fin 10 → Mat 10 := ![e8C_4718, e8C_4634, e8C_2836, e8C_4635, e8C_3043, e8C_1968, e8C_3162, e8C_3157, e8C_4719, e8C_3146]
def e8Kt_3150 : Fin 10 → Fin 10 → ℕ := ![e8K_4718, e8K_4634, e8K_2836, e8K_4635, e8K_3043, e8K_1968, e8K_3162, e8K_3157, e8K_4719, e8K_3146]
theorem e8ok_3150 : CheckData e8C_3150 e8K_3150 e8P_3150 e8G_3150 e8Ct_3150 e8Kt_3150 e8Q_3150 e8H_3150 := by
  decide +kernel
theorem e8ca_3150 : e8cert.CheckAt ⟨3150, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3150
def e8Ct_3151 : Fin 10 → Mat 10 := ![e8C_4720, e8C_3651, e8C_2837, e8C_3276, e8C_3045, e8C_4721, e8C_3170, e8C_1970, e8C_3148, e8C_1969]
def e8Kt_3151 : Fin 10 → Fin 10 → ℕ := ![e8K_4720, e8K_3651, e8K_2837, e8K_3276, e8K_3045, e8K_4721, e8K_3170, e8K_1970, e8K_3148, e8K_1969]
theorem e8ok_3151 : CheckData e8C_3151 e8K_3151 e8P_3151 e8G_3151 e8Ct_3151 e8Kt_3151 e8Q_3151 e8H_3151 := by
  decide +kernel
theorem e8ca_3151 : e8cert.CheckAt ⟨3151, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3151
def e8Ct_3152 : Fin 10 → Mat 10 := ![e8C_1970, e8C_4657, e8C_3653, e8C_3252, e8C_3020, e8C_4722, e8C_1982, e8C_4720, e8C_1971, e8C_3102]
def e8Kt_3152 : Fin 10 → Fin 10 → ℕ := ![e8K_1970, e8K_4657, e8K_3653, e8K_3252, e8K_3020, e8K_4722, e8K_1982, e8K_4720, e8K_1971, e8K_3102]
theorem e8ok_3152 : CheckData e8C_3152 e8K_3152 e8P_3152 e8G_3152 e8Ct_3152 e8Kt_3152 e8Q_3152 e8H_3152 := by
  decide +kernel
theorem e8ca_3152 : e8cert.CheckAt ⟨3152, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3152
def e8Ct_3153 : Fin 10 → Mat 10 := ![e8C_4722, e8C_4723, e8C_2838, e8C_4724, e8C_3041, e8C_1970, e8C_3176, e8C_4725, e8C_1972, e8C_3142]
def e8Kt_3153 : Fin 10 → Fin 10 → ℕ := ![e8K_4722, e8K_4723, e8K_2838, e8K_4724, e8K_3041, e8K_1970, e8K_3176, e8K_4725, e8K_1972, e8K_3142]
theorem e8ok_3153 : CheckData e8C_3153 e8K_3153 e8P_3153 e8G_3153 e8Ct_3153 e8Kt_3153 e8Q_3153 e8H_3153 := by
  decide +kernel
theorem e8ca_3153 : e8cert.CheckAt ⟨3153, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3153
def e8Ct_3154 : Fin 10 → Mat 10 := ![e8C_1972, e8C_4726, e8C_3659, e8C_4727, e8C_3018, e8C_1971, e8C_3179, e8C_4477, e8C_4722, e8C_4660]
def e8Kt_3154 : Fin 10 → Fin 10 → ℕ := ![e8K_1972, e8K_4726, e8K_3659, e8K_4727, e8K_3018, e8K_1971, e8K_3179, e8K_4477, e8K_4722, e8K_4660]
theorem e8ok_3154 : CheckData e8C_3154 e8K_3154 e8P_3154 e8G_3154 e8Ct_3154 e8Kt_3154 e8Q_3154 e8H_3154 := by
  decide +kernel
theorem e8ca_3154 : e8cert.CheckAt ⟨3154, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3154
def e8Ct_3155 : Fin 10 → Mat 10 := ![e8C_4505, e8C_1972, e8C_4272, e8C_2869, e8C_3042, e8C_2268, e8C_3184, e8C_2810, e8C_4723, e8C_2253]
def e8Kt_3155 : Fin 10 → Fin 10 → ℕ := ![e8K_4505, e8K_1972, e8K_4272, e8K_2869, e8K_3042, e8K_2268, e8K_3184, e8K_2810, e8K_4723, e8K_2253]
theorem e8ok_3155 : CheckData e8C_3155 e8K_3155 e8P_3155 e8G_3155 e8Ct_3155 e8Kt_3155 e8Q_3155 e8H_3155 := by
  decide +kernel
theorem e8ca_3155 : e8cert.CheckAt ⟨3155, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3155
def e8Ct_3156 : Fin 10 → Mat 10 := ![e8C_4727, e8C_2869, e8C_2413, e8C_1972, e8C_3039, e8C_2036, e8C_3185, e8C_3201, e8C_4724, e8C_2091]
def e8Kt_3156 : Fin 10 → Fin 10 → ℕ := ![e8K_4727, e8K_2869, e8K_2413, e8K_1972, e8K_3039, e8K_2036, e8K_3185, e8K_3201, e8K_4724, e8K_2091]
theorem e8ok_3156 : CheckData e8C_3156 e8K_3156 e8P_3156 e8G_3156 e8Ct_3156 e8Kt_3156 e8Q_3156 e8H_3156 := by
  decide +kernel
theorem e8ca_3156 : e8cert.CheckAt ⟨3156, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3156
def e8Ct_3157 : Fin 10 → Mat 10 := ![e8C_4477, e8C_4357, e8C_2840, e8C_4693, e8C_3040, e8C_3150, e8C_3186, e8C_1972, e8C_4728, e8C_3144]
def e8Kt_3157 : Fin 10 → Fin 10 → ℕ := ![e8K_4477, e8K_4357, e8K_2840, e8K_4693, e8K_3040, e8K_3150, e8K_3186, e8K_1972, e8K_4728, e8K_3144]
theorem e8ok_3157 : CheckData e8C_3157 e8K_3157 e8P_3157 e8G_3157 e8Ct_3157 e8Kt_3157 e8Q_3157 e8H_3157 := by
  decide +kernel
theorem e8ca_3157 : e8cert.CheckAt ⟨3157, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3157
def e8Ct_3158 : Fin 10 → Mat 10 := ![e8C_4729, e8C_3672, e8C_2636, e8C_2635, e8C_2633, e8C_3162, e8C_3127, e8C_3146, e8C_4730, e8C_1973]
def e8Kt_3158 : Fin 10 → Fin 10 → ℕ := ![e8K_4729, e8K_3672, e8K_2636, e8K_2635, e8K_2633, e8K_3162, e8K_3127, e8K_3146, e8K_4730, e8K_1973]
theorem e8ok_3158 : CheckData e8C_3158 e8K_3158 e8P_3158 e8G_3158 e8Ct_3158 e8Kt_3158 e8Q_3158 e8H_3158 := by
  decide +kernel
theorem e8ca_3158 : e8cert.CheckAt ⟨3158, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3158
def e8Ct_3159 : Fin 10 → Mat 10 := ![e8C_4664, e8C_2273, e8C_2841, e8C_2096, e8C_2753, e8C_1974, e8C_2747, e8C_3147, e8C_2770, e8C_4731]
def e8Kt_3159 : Fin 10 → Fin 10 → ℕ := ![e8K_4664, e8K_2273, e8K_2841, e8K_2096, e8K_2753, e8K_1974, e8K_2747, e8K_3147, e8K_2770, e8K_4731]
theorem e8ok_3159 : CheckData e8C_3159 e8K_3159 e8P_3159 e8G_3159 e8Ct_3159 e8Kt_3159 e8Q_3159 e8H_3159 := by
  decide +kernel
theorem e8ca_3159 : e8cert.CheckAt ⟨3159, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3159
def e8Ct_3160 : Fin 10 → Mat 10 := ![e8C_4732, e8C_3676, e8C_2842, e8C_3281, e8C_3047, e8C_4733, e8C_3163, e8C_3148, e8C_1975, e8C_1974]
def e8Kt_3160 : Fin 10 → Fin 10 → ℕ := ![e8K_4732, e8K_3676, e8K_2842, e8K_3281, e8K_3047, e8K_4733, e8K_3163, e8K_3148, e8K_1975, e8K_1974]
theorem e8ok_3160 : CheckData e8C_3160 e8K_3160 e8P_3160 e8G_3160 e8Ct_3160 e8Kt_3160 e8Q_3160 e8H_3160 := by
  decide +kernel
theorem e8ca_3160 : e8cert.CheckAt ⟨3160, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3160
def e8Ct_3161 : Fin 10 → Mat 10 := ![e8C_1975, e8C_4666, e8C_3678, e8C_3254, e8C_3021, e8C_4734, e8C_1978, e8C_3149, e8C_4732, e8C_3107]
def e8Kt_3161 : Fin 10 → Fin 10 → ℕ := ![e8K_1975, e8K_4666, e8K_3678, e8K_3254, e8K_3021, e8K_4734, e8K_1978, e8K_3149, e8K_4732, e8K_3107]
theorem e8ok_3161 : CheckData e8C_3161 e8K_3161 e8P_3161 e8G_3161 e8Ct_3161 e8Kt_3161 e8Q_3161 e8H_3161 := by
  decide +kernel
theorem e8ca_3161 : e8cert.CheckAt ⟨3161, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3161
def e8Ct_3162 : Fin 10 → Mat 10 := ![e8C_4734, e8C_4735, e8C_2843, e8C_4158, e8C_3046, e8C_1975, e8C_3169, e8C_3150, e8C_4736, e8C_3158]
def e8Kt_3162 : Fin 10 → Fin 10 → ℕ := ![e8K_4734, e8K_4735, e8K_2843, e8K_4158, e8K_3046, e8K_1975, e8K_3169, e8K_3150, e8K_4736, e8K_3158]
theorem e8ok_3162 : CheckData e8C_3162 e8K_3162 e8P_3162 e8G_3162 e8Ct_3162 e8Kt_3162 e8Q_3162 e8H_3162 := by
  decide +kernel
theorem e8ca_3162 : e8cert.CheckAt ⟨3162, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3162
def e8Ct_3163 : Fin 10 → Mat 10 := ![e8C_4737, e8C_3683, e8C_2844, e8C_3283, e8C_3048, e8C_4738, e8C_1977, e8C_3170, e8C_3160, e8C_1976]
def e8Kt_3163 : Fin 10 → Fin 10 → ℕ := ![e8K_4737, e8K_3683, e8K_2844, e8K_3283, e8K_3048, e8K_4738, e8K_1977, e8K_3170, e8K_3160, e8K_1976]
theorem e8ok_3163 : CheckData e8C_3163 e8K_3163 e8P_3163 e8G_3163 e8Ct_3163 e8Kt_3163 e8Q_3163 e8H_3163 := by
  decide +kernel
theorem e8ca_3163 : e8cert.CheckAt ⟨3163, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3163
def e8Ct_3164 : Fin 10 → Mat 10 := ![e8C_1977, e8C_4669, e8C_3685, e8C_3255, e8C_3022, e8C_4739, e8C_4737, e8C_3171, e8C_1978, e8C_3109]
def e8Kt_3164 : Fin 10 → Fin 10 → ℕ := ![e8K_1977, e8K_4669, e8K_3685, e8K_3255, e8K_3022, e8K_4739, e8K_4737, e8K_3171, e8K_1978, e8K_3109]
theorem e8ok_3164 : CheckData e8C_3164 e8K_3164 e8P_3164 e8G_3164 e8Ct_3164 e8Kt_3164 e8Q_3164 e8H_3164 := by
  decide +kernel
theorem e8ca_3164 : e8cert.CheckAt ⟨3164, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3164
def e8Ct_3165 : Fin 10 → Mat 10 := ![e8C_4739, e8C_4740, e8C_2845, e8C_4741, e8C_3033, e8C_1977, e8C_4742, e8C_3172, e8C_1979, e8C_3129]
def e8Kt_3165 : Fin 10 → Fin 10 → ℕ := ![e8K_4739, e8K_4740, e8K_2845, e8K_4741, e8K_3033, e8K_1977, e8K_4742, e8K_3172, e8K_1979, e8K_3129]
theorem e8ok_3165 : CheckData e8C_3165 e8K_3165 e8P_3165 e8G_3165 e8Ct_3165 e8Kt_3165 e8Q_3165 e8H_3165 := by
  decide +kernel
theorem e8ca_3165 : e8cert.CheckAt ⟨3165, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3165
def e8Ct_3166 : Fin 10 → Mat 10 := ![e8C_1979, e8C_4743, e8C_3691, e8C_4744, e8C_3015, e8C_1978, e8C_4697, e8C_1984, e8C_4739, e8C_4672]
def e8Kt_3166 : Fin 10 → Fin 10 → ℕ := ![e8K_1979, e8K_4743, e8K_3691, e8K_4744, e8K_3015, e8K_1978, e8K_4697, e8K_1984, e8K_4739, e8K_4672]
theorem e8ok_3166 : CheckData e8C_3166 e8K_3166 e8P_3166 e8G_3166 e8Ct_3166 e8Kt_3166 e8Q_3166 e8H_3166 := by
  decide +kernel
theorem e8ca_3166 : e8cert.CheckAt ⟨3166, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3166
def e8Ct_3167 : Fin 10 → Mat 10 := ![e8C_4745, e8C_1979, e8C_4238, e8C_4746, e8C_3034, e8C_2284, e8C_4129, e8C_1985, e8C_4740, e8C_2235]
def e8Kt_3167 : Fin 10 → Fin 10 → ℕ := ![e8K_4745, e8K_1979, e8K_4238, e8K_4746, e8K_3034, e8K_2284, e8K_4129, e8K_1985, e8K_4740, e8K_2235]
theorem e8ok_3167 : CheckData e8C_3167 e8K_3167 e8P_3167 e8G_3167 e8Ct_3167 e8Kt_3167 e8Q_3167 e8H_3167 := by
  decide +kernel
theorem e8ca_3167 : e8cert.CheckAt ⟨3167, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3167
def e8Ct_3168 : Fin 10 → Mat 10 := ![e8C_4744, e8C_4746, e8C_2399, e8C_1979, e8C_3025, e8C_2033, e8C_3356, e8C_1986, e8C_4741, e8C_2077]
def e8Kt_3168 : Fin 10 → Fin 10 → ℕ := ![e8K_4744, e8K_4746, e8K_2399, e8K_1979, e8K_3025, e8K_2033, e8K_3356, e8K_1986, e8K_4741, e8K_2077]
theorem e8ok_3168 : CheckData e8C_3168 e8K_3168 e8P_3168 e8G_3168 e8Ct_3168 e8Kt_3168 e8Q_3168 e8H_3168 := by
  decide +kernel
theorem e8ca_3168 : e8cert.CheckAt ⟨3168, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3168
def e8Ct_3169 : Fin 10 → Mat 10 := ![e8C_4697, e8C_4695, e8C_2847, e8C_4747, e8C_3032, e8C_3162, e8C_1979, e8C_3186, e8C_4748, e8C_3131]
def e8Kt_3169 : Fin 10 → Fin 10 → ℕ := ![e8K_4697, e8K_4695, e8K_2847, e8K_4747, e8K_3032, e8K_3162, e8K_1979, e8K_3186, e8K_4748, e8K_3131]
theorem e8ok_3169 : CheckData e8C_3169 e8K_3169 e8P_3169 e8G_3169 e8Ct_3169 e8Kt_3169 e8Q_3169 e8H_3169 := by
  decide +kernel
theorem e8ca_3169 : e8cert.CheckAt ⟨3169, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3169
def e8Ct_3170 : Fin 10 → Mat 10 := ![e8C_4749, e8C_3706, e8C_2848, e8C_3287, e8C_3049, e8C_4119, e8C_1981, e8C_3151, e8C_3163, e8C_1980]
def e8Kt_3170 : Fin 10 → Fin 10 → ℕ := ![e8K_4749, e8K_3706, e8K_2848, e8K_3287, e8K_3049, e8K_4119, e8K_1981, e8K_3151, e8K_3163, e8K_1980]
theorem e8ok_3170 : CheckData e8C_3170 e8K_3170 e8P_3170 e8G_3170 e8Ct_3170 e8Kt_3170 e8Q_3170 e8H_3170 := by
  decide +kernel
theorem e8ca_3170 : e8cert.CheckAt ⟨3170, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3170
def e8Ct_3171 : Fin 10 → Mat 10 := ![e8C_1981, e8C_4676, e8C_3707, e8C_3257, e8C_3023, e8C_4750, e8C_4749, e8C_1982, e8C_3164, e8C_3113]
def e8Kt_3171 : Fin 10 → Fin 10 → ℕ := ![e8K_1981, e8K_4676, e8K_3707, e8K_3257, e8K_3023, e8K_4750, e8K_4749, e8K_1982, e8K_3164, e8K_3113]
theorem e8ok_3171 : CheckData e8C_3171 e8K_3171 e8P_3171 e8G_3171 e8Ct_3171 e8Kt_3171 e8Q_3171 e8H_3171 := by
  decide +kernel
theorem e8ca_3171 : e8cert.CheckAt ⟨3171, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3171
def e8Ct_3172 : Fin 10 → Mat 10 := ![e8C_4750, e8C_4751, e8C_2849, e8C_4752, e8C_3035, e8C_1981, e8C_4753, e8C_1983, e8C_3165, e8C_3132]
def e8Kt_3172 : Fin 10 → Fin 10 → ℕ := ![e8K_4750, e8K_4751, e8K_2849, e8K_4752, e8K_3035, e8K_1981, e8K_4753, e8K_1983, e8K_3165, e8K_3132]
theorem e8ok_3172 : CheckData e8C_3172 e8K_3172 e8P_3172 e8G_3172 e8Ct_3172 e8Kt_3172 e8Q_3172 e8H_3172 := by
  decide +kernel
theorem e8ca_3172 : e8cert.CheckAt ⟨3172, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3172
def e8Ct_3173 : Fin 10 → Mat 10 := ![e8C_1983, e8C_4754, e8C_3713, e8C_4755, e8C_3016, e8C_1982, e8C_4756, e8C_4750, e8C_1984, e8C_4679]
def e8Kt_3173 : Fin 10 → Fin 10 → ℕ := ![e8K_1983, e8K_4754, e8K_3713, e8K_4755, e8K_3016, e8K_1982, e8K_4756, e8K_4750, e8K_1984, e8K_4679]
theorem e8ok_3173 : CheckData e8C_3173 e8K_3173 e8P_3173 e8G_3173 e8Ct_3173 e8Kt_3173 e8Q_3173 e8H_3173 := by
  decide +kernel
theorem e8ca_3173 : e8cert.CheckAt ⟨3173, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3173
def e8Ct_3174 : Fin 10 → Mat 10 := ![e8C_4757, e8C_1983, e8C_4248, e8C_4758, e8C_3036, e8C_2294, e8C_4307, e8C_4751, e8C_1985, e8C_2239]
def e8Kt_3174 : Fin 10 → Fin 10 → ℕ := ![e8K_4757, e8K_1983, e8K_4248, e8K_4758, e8K_3036, e8K_2294, e8K_4307, e8K_4751, e8K_1985, e8K_2239]
theorem e8ok_3174 : CheckData e8C_3174 e8K_3174 e8P_3174 e8G_3174 e8Ct_3174 e8Kt_3174 e8Q_3174 e8H_3174 := by
  decide +kernel
theorem e8ca_3174 : e8cert.CheckAt ⟨3174, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3174
def e8Ct_3175 : Fin 10 → Mat 10 := ![e8C_4755, e8C_4758, e8C_2400, e8C_1983, e8C_3026, e8C_2034, e8C_4663, e8C_4752, e8C_1986, e8C_2080]
def e8Kt_3175 : Fin 10 → Fin 10 → ℕ := ![e8K_4755, e8K_4758, e8K_2400, e8K_1983, e8K_3026, e8K_2034, e8K_4663, e8K_4752, e8K_1986, e8K_2080]
theorem e8ok_3175 : CheckData e8C_3175 e8K_3175 e8P_3175 e8G_3175 e8Ct_3175 e8Kt_3175 e8Q_3175 e8H_3175 := by
  decide +kernel
theorem e8ca_3175 : e8cert.CheckAt ⟨3175, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3175
def e8Ct_3176 : Fin 10 → Mat 10 := ![e8C_4756, e8C_4759, e8C_2851, e8C_4760, e8C_3030, e8C_3153, e8C_1983, e8C_4761, e8C_1987, e8C_3134]
def e8Kt_3176 : Fin 10 → Fin 10 → ℕ := ![e8K_4756, e8K_4759, e8K_2851, e8K_4760, e8K_3030, e8K_3153, e8K_1983, e8K_4761, e8K_1987, e8K_3134]
theorem e8ok_3176 : CheckData e8C_3176 e8K_3176 e8P_3176 e8G_3176 e8Ct_3176 e8Kt_3176 e8Q_3176 e8H_3176 := by
  decide +kernel
theorem e8ca_3176 : e8cert.CheckAt ⟨3176, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3176
def e8Ct_3177 : Fin 10 → Mat 10 := ![e8C_3180, e8C_1984, e8C_3728, e8C_4762, e8C_3017, e8C_3116, e8C_4763, e8C_4743, e8C_4754, e8C_4764]
def e8Kt_3177 : Fin 10 → Fin 10 → ℕ := ![e8K_3180, e8K_1984, e8K_3728, e8K_4762, e8K_3017, e8K_3116, e8K_4763, e8K_4743, e8K_4754, e8K_4764]
theorem e8ok_3177 : CheckData e8C_3177 e8K_3177 e8P_3177 e8G_3177 e8Ct_3177 e8Kt_3177 e8Q_3177 e8H_3177 := by
  decide +kernel
theorem e8ca_3177 : e8cert.CheckAt ⟨3177, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3177
def e8Ct_3178 : Fin 10 → Mat 10 := ![e8C_1986, e8C_4762, e8C_3727, e8C_1984, e8C_2776, e8C_2027, e8C_4765, e8C_4744, e8C_4755, e8C_3351]
def e8Kt_3178 : Fin 10 → Fin 10 → ℕ := ![e8K_1986, e8K_4762, e8K_3727, e8K_1984, e8K_2776, e8K_2027, e8K_4765, e8K_4744, e8K_4755, e8K_3351]
theorem e8ok_3178 : CheckData e8C_3178 e8K_3178 e8P_3178 e8G_3178 e8Ct_3178 e8Kt_3178 e8Q_3178 e8H_3178 := by
  decide +kernel
theorem e8ca_3178 : e8cert.CheckAt ⟨3178, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3178
def e8Ct_3179 : Fin 10 → Mat 10 := ![e8C_1987, e8C_4766, e8C_3729, e8C_4767, e8C_3014, e8C_3154, e8C_1984, e8C_4365, e8C_4756, e8C_4364]
def e8Kt_3179 : Fin 10 → Fin 10 → ℕ := ![e8K_1987, e8K_4766, e8K_3729, e8K_4767, e8K_3014, e8K_3154, e8K_1984, e8K_4365, e8K_4756, e8K_4364]
theorem e8ok_3179 : CheckData e8C_3179 e8K_3179 e8P_3179 e8G_3179 e8Ct_3179 e8Kt_3179 e8Q_3179 e8H_3179 := by
  decide +kernel
theorem e8ca_3179 : e8cert.CheckAt ⟨3179, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3179
def e8Ct_3180 : Fin 10 → Mat 10 := ![e8C_1985, e8C_3177, e8C_4259, e8C_4768, e8C_3037, e8C_3730, e8C_4458, e8C_4745, e8C_4757, e8C_3607]
def e8Kt_3180 : Fin 10 → Fin 10 → ℕ := ![e8K_1985, e8K_3177, e8K_4259, e8K_4768, e8K_3037, e8K_3730, e8K_4458, e8K_4745, e8K_4757, e8K_3607]
theorem e8ok_3180 : CheckData e8C_3180 e8K_3180 e8P_3180 e8G_3180 e8Ct_3180 e8Kt_3180 e8Q_3180 e8H_3180 := by
  decide +kernel
theorem e8ca_3180 : e8cert.CheckAt ⟨3180, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3180
def e8Ct_3181 : Fin 10 → Mat 10 := ![e8C_4768, e8C_1986, e8C_3897, e8C_1985, e8C_3027, e8C_3269, e8C_4025, e8C_4746, e8C_4758, e8C_2083]
def e8Kt_3181 : Fin 10 → Fin 10 → ℕ := ![e8K_4768, e8K_1986, e8K_3897, e8K_1985, e8K_3027, e8K_3269, e8K_4025, e8K_4746, e8K_4758, e8K_2083]
theorem e8ok_3181 : CheckData e8C_3181 e8K_3181 e8P_3181 e8G_3181 e8Ct_3181 e8Kt_3181 e8Q_3181 e8H_3181 := by
  decide +kernel
theorem e8ca_3181 : e8cert.CheckAt ⟨3181, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3181
def e8Ct_3182 : Fin 10 → Mat 10 := ![e8C_4458, e8C_3184, e8C_3853, e8C_2507, e8C_3038, e8C_2304, e8C_1985, e8C_2602, e8C_4307, e8C_2244]
def e8Kt_3182 : Fin 10 → Fin 10 → ℕ := ![e8K_4458, e8K_3184, e8K_3853, e8K_2507, e8K_3038, e8K_2304, e8K_1985, e8K_2602, e8K_4307, e8K_2244]
theorem e8ok_3182 : CheckData e8C_3182 e8K_3182 e8P_3182 e8G_3182 e8Ct_3182 e8Kt_3182 e8Q_3182 e8H_3182 := by
  decide +kernel
theorem e8ca_3182 : e8cert.CheckAt ⟨3182, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3182
def e8Ct_3183 : Fin 10 → Mat 10 := ![e8C_4765, e8C_3280, e8C_2398, e8C_3185, e8C_3024, e8C_2032, e8C_1986, e8C_3382, e8C_4663, e8C_2084]
def e8Kt_3183 : Fin 10 → Fin 10 → ℕ := ![e8K_4765, e8K_3280, e8K_2398, e8K_3185, e8K_3024, e8K_2032, e8K_1986, e8K_3382, e8K_4663, e8K_2084]
theorem e8ok_3183 : CheckData e8C_3183 e8K_3183 e8P_3183 e8G_3183 e8Ct_3183 e8Kt_3183 e8Q_3183 e8H_3183 := by
  decide +kernel
theorem e8ca_3183 : e8cert.CheckAt ⟨3183, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3183
def e8Ct_3184 : Fin 10 → Mat 10 := ![e8C_4769, e8C_1987, e8C_3858, e8C_2926, e8C_3031, e8C_3155, e8C_3182, e8C_2904, e8C_4759, e8C_3137]
def e8Kt_3184 : Fin 10 → Fin 10 → ℕ := ![e8K_4769, e8K_1987, e8K_3858, e8K_2926, e8K_3031, e8K_3155, e8K_3182, e8K_2904, e8K_4759, e8K_3137]
theorem e8ok_3184 : CheckData e8C_3184 e8K_3184 e8P_3184 e8G_3184 e8Ct_3184 e8Kt_3184 e8Q_3184 e8H_3184 := by
  decide +kernel
theorem e8ca_3184 : e8cert.CheckAt ⟨3184, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3184
def e8Ct_3185 : Fin 10 → Mat 10 := ![e8C_4767, e8C_2926, e8C_2854, e8C_1987, e8C_3028, e8C_3156, e8C_3183, e8C_3389, e8C_4760, e8C_3138]
def e8Kt_3185 : Fin 10 → Fin 10 → ℕ := ![e8K_4767, e8K_2926, e8K_2854, e8K_1987, e8K_3028, e8K_3156, e8K_3183, e8K_3389, e8K_4760, e8K_3138]
theorem e8ok_3185 : CheckData e8C_3185 e8K_3185 e8P_3185 e8G_3185 e8Ct_3185 e8Kt_3185 e8Q_3185 e8H_3185 := by
  decide +kernel
theorem e8ca_3185 : e8cert.CheckAt ⟨3185, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3185
def e8Ct_3186 : Fin 10 → Mat 10 := ![e8C_4365, e8C_4363, e8C_2855, e8C_4427, e8C_3029, e8C_3157, e8C_3169, e8C_1987, e8C_4396, e8C_2817]
def e8Kt_3186 : Fin 10 → Fin 10 → ℕ := ![e8K_4365, e8K_4363, e8K_2855, e8K_4427, e8K_3029, e8K_3157, e8K_3169, e8K_1987, e8K_4396, e8K_2817]
theorem e8ok_3186 : CheckData e8C_3186 e8K_3186 e8P_3186 e8G_3186 e8Ct_3186 e8Kt_3186 e8Q_3186 e8H_3186 := by
  decide +kernel
theorem e8ca_3186 : e8cert.CheckAt ⟨3186, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3186
def e8Ct_3187 : Fin 10 → Mat 10 := ![e8C_1992, e8C_2312, e8C_3777, e8C_3373, e8C_3776, e8C_4548, e8C_3190, e8C_1988, e8C_4770, e8C_3315]
def e8Kt_3187 : Fin 10 → Fin 10 → ℕ := ![e8K_1992, e8K_2312, e8K_3777, e8K_3373, e8K_3776, e8K_4548, e8K_3190, e8K_1988, e8K_4770, e8K_3315]
theorem e8ok_3187 : CheckData e8C_3187 e8K_3187 e8P_3187 e8G_3187 e8Ct_3187 e8Kt_3187 e8Q_3187 e8H_3187 := by
  decide +kernel
theorem e8ca_3187 : e8cert.CheckAt ⟨3187, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3187
def e8Ct_3188 : Fin 10 → Mat 10 := ![e8C_1993, e8C_2313, e8C_4408, e8C_3374, e8C_4596, e8C_4549, e8C_1990, e8C_4706, e8C_1988, e8C_3095]
def e8Kt_3188 : Fin 10 → Fin 10 → ℕ := ![e8K_1993, e8K_2313, e8K_4408, e8K_3374, e8K_4596, e8K_4549, e8K_1990, e8K_4706, e8K_1988, e8K_3095]
theorem e8ok_3188 : CheckData e8C_3188 e8K_3188 e8P_3188 e8G_3188 e8Ct_3188 e8Kt_3188 e8Q_3188 e8H_3188 := by
  decide +kernel
theorem e8ca_3188 : e8cert.CheckAt ⟨3188, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3188
def e8Ct_3189 : Fin 10 → Mat 10 := ![e8C_3201, e8C_3760, e8C_2036, e8C_3260, e8C_2414, e8C_3273, e8C_3196, e8C_2057, e8C_3095, e8C_1988]
def e8Kt_3189 : Fin 10 → Fin 10 → ℕ := ![e8K_3201, e8K_3760, e8K_2036, e8K_3260, e8K_2414, e8K_3273, e8K_3196, e8K_2057, e8K_3095, e8K_1988]
theorem e8ok_3189 : CheckData e8C_3189 e8K_3189 e8P_3189 e8G_3189 e8Ct_3189 e8Kt_3189 e8Q_3189 e8H_3189 := by
  decide +kernel
theorem e8ca_3189 : e8cert.CheckAt ⟨3189, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3189
def e8Ct_3190 : Fin 10 → Mat 10 := ![e8C_1995, e8C_2315, e8C_4409, e8C_3375, e8C_4599, e8C_4550, e8C_1989, e8C_3187, e8C_4771, e8C_4772]
def e8Kt_3190 : Fin 10 → Fin 10 → ℕ := ![e8K_1995, e8K_2315, e8K_4409, e8K_3375, e8K_4599, e8K_4550, e8K_1989, e8K_3187, e8K_4771, e8K_4772]
theorem e8ok_3190 : CheckData e8C_3190 e8K_3190 e8P_3190 e8G_3190 e8Ct_3190 e8Kt_3190 e8Q_3190 e8H_3190 := by
  decide +kernel
theorem e8ca_3190 : e8cert.CheckAt ⟨3190, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3190
def e8Ct_3191 : Fin 10 → Mat 10 := ![e8C_1996, e8C_2316, e8C_4410, e8C_3376, e8C_3058, e8C_4551, e8C_4773, e8C_3193, e8C_1989, e8C_4774]
def e8Kt_3191 : Fin 10 → Fin 10 → ℕ := ![e8K_1996, e8K_2316, e8K_4410, e8K_3376, e8K_3058, e8K_4551, e8K_4773, e8K_3193, e8K_1989, e8K_4774]
theorem e8ok_3191 : CheckData e8C_3191 e8K_3191 e8P_3191 e8G_3191 e8Ct_3191 e8Kt_3191 e8Q_3191 e8H_3191 := by
  decide +kernel
theorem e8ca_3191 : e8cert.CheckAt ⟨3191, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3191
def e8Ct_3192 : Fin 10 → Mat 10 := ![e8C_3207, e8C_3767, e8C_4775, e8C_3377, e8C_3051, e8C_4552, e8C_4776, e8C_1991, e8C_4774, e8C_1989]
def e8Kt_3192 : Fin 10 → Fin 10 → ℕ := ![e8K_3207, e8K_3767, e8K_4775, e8K_3377, e8K_3051, e8K_4552, e8K_4776, e8K_1991, e8K_4774, e8K_1989]
theorem e8ok_3192 : CheckData e8C_3192 e8K_3192 e8P_3192 e8G_3192 e8Ct_3192 e8Kt_3192 e8Q_3192 e8H_3192 := by
  decide +kernel
theorem e8ca_3192 : e8cert.CheckAt ⟨3192, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3192
def e8Ct_3193 : Fin 10 → Mat 10 := ![e8C_1998, e8C_2318, e8C_4411, e8C_3378, e8C_3059, e8C_4553, e8C_4290, e8C_1990, e8C_3191, e8C_4777]
def e8Kt_3193 : Fin 10 → Fin 10 → ℕ := ![e8K_1998, e8K_2318, e8K_4411, e8K_3378, e8K_3059, e8K_4553, e8K_4290, e8K_1990, e8K_3191, e8K_4777]
theorem e8ok_3193 : CheckData e8C_3193 e8K_3193 e8P_3193 e8G_3193 e8Ct_3193 e8Kt_3193 e8Q_3193 e8H_3193 := by
  decide +kernel
theorem e8ca_3193 : e8cert.CheckAt ⟨3193, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3193
def e8Ct_3194 : Fin 10 → Mat 10 := ![e8C_3210, e8C_3770, e8C_4778, e8C_3379, e8C_3052, e8C_4554, e8C_4647, e8C_4777, e8C_1991, e8C_1990]
def e8Kt_3194 : Fin 10 → Fin 10 → ℕ := ![e8K_3210, e8K_3770, e8K_4778, e8K_3379, e8K_3052, e8K_4554, e8K_4647, e8K_4777, e8K_1991, e8K_1990]
theorem e8ok_3194 : CheckData e8C_3194 e8K_3194 e8P_3194 e8G_3194 e8Ct_3194 e8Kt_3194 e8Q_3194 e8H_3194 := by
  decide +kernel
theorem e8ca_3194 : e8cert.CheckAt ⟨3194, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3194
def e8Ct_3195 : Fin 10 → Mat 10 := ![e8C_2340, e8C_3372, e8C_1991, e8C_3380, e8C_2000, e8C_4704, e8C_4779, e8C_4775, e8C_4778, e8C_2320]
def e8Kt_3195 : Fin 10 → Fin 10 → ℕ := ![e8K_2340, e8K_3372, e8K_1991, e8K_3380, e8K_2000, e8K_4704, e8K_4779, e8K_4775, e8K_4778, e8K_2320]
theorem e8ok_3195 : CheckData e8C_3195 e8K_3195 e8P_3195 e8G_3195 e8Ct_3195 e8Kt_3195 e8Q_3195 e8H_3195 := by
  decide +kernel
theorem e8ca_3195 : e8cert.CheckAt ⟨3195, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3195
def e8Ct_3196 : Fin 10 → Mat 10 := ![e8C_4780, e8C_4781, e8C_4779, e8C_3381, e8C_3924, e8C_4556, e8C_1991, e8C_3314, e8C_4647, e8C_3189]
def e8Kt_3196 : Fin 10 → Fin 10 → ℕ := ![e8K_4780, e8K_4781, e8K_4779, e8K_3381, e8K_3924, e8K_4556, e8K_1991, e8K_3314, e8K_4647, e8K_3189]
theorem e8ok_3196 : CheckData e8C_3196 e8K_3196 e8P_3196 e8G_3196 e8Ct_3196 e8Kt_3196 e8Q_3196 e8H_3196 := by
  decide +kernel
theorem e8ca_3196 : e8cert.CheckAt ⟨3196, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3196
def e8Ct_3197 : Fin 10 → Mat 10 := ![e8C_4770, e8C_2322, e8C_2865, e8C_2108, e8C_3219, e8C_3120, e8C_3203, e8C_3199, e8C_1992, e8C_4782]
def e8Kt_3197 : Fin 10 → Fin 10 → ℕ := ![e8K_4770, e8K_2322, e8K_2865, e8K_2108, e8K_3219, e8K_3120, e8K_3203, e8K_3199, e8K_1992, e8K_4782]
theorem e8ok_3197 : CheckData e8C_3197 e8K_3197 e8P_3197 e8G_3197 e8Ct_3197 e8Kt_3197 e8Q_3197 e8H_3197 := by
  decide +kernel
theorem e8ca_3197 : e8cert.CheckAt ⟨3197, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3197
def e8Ct_3198 : Fin 10 → Mat 10 := ![e8C_3319, e8C_3777, e8C_2866, e8C_3385, e8C_3220, e8C_3121, e8C_3204, e8C_3202, e8C_3318, e8C_1992]
def e8Kt_3198 : Fin 10 → Fin 10 → ℕ := ![e8K_3319, e8K_3777, e8K_2866, e8K_3385, e8K_3220, e8K_3121, e8K_3204, e8K_3202, e8K_3318, e8K_1992]
theorem e8ok_3198 : CheckData e8C_3198 e8K_3198 e8P_3198 e8G_3198 e8Ct_3198 e8Kt_3198 e8Q_3198 e8H_3198 := by
  decide +kernel
theorem e8ca_3198 : e8cert.CheckAt ⟨3198, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3198
def e8Ct_3199 : Fin 10 → Mat 10 := ![e8C_4706, e8C_2324, e8C_2867, e8C_2110, e8C_3221, e8C_3122, e8C_2748, e8C_1993, e8C_3197, e8C_4783]
def e8Kt_3199 : Fin 10 → Fin 10 → ℕ := ![e8K_4706, e8K_2324, e8K_2867, e8K_2110, e8K_3221, e8K_3122, e8K_2748, e8K_1993, e8K_3197, e8K_4783]
theorem e8ok_3199 : CheckData e8C_3199 e8K_3199 e8P_3199 e8G_3199 e8Ct_3199 e8Kt_3199 e8Q_3199 e8H_3199 := by
  decide +kernel
theorem e8ca_3199 : e8cert.CheckAt ⟨3199, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3199

theorem e8chunk63 : ∀ (i : ℕ) (h : i < 5739), 3150 ≤ i → i < 3200 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3150, e8ca_3151, e8ca_3152, e8ca_3153, e8ca_3154, e8ca_3155, e8ca_3156, e8ca_3157, e8ca_3158, e8ca_3159, e8ca_3160, e8ca_3161, e8ca_3162, e8ca_3163, e8ca_3164, e8ca_3165, e8ca_3166, e8ca_3167, e8ca_3168, e8ca_3169, e8ca_3170, e8ca_3171, e8ca_3172, e8ca_3173, e8ca_3174, e8ca_3175, e8ca_3176, e8ca_3177, e8ca_3178, e8ca_3179, e8ca_3180, e8ca_3181, e8ca_3182, e8ca_3183, e8ca_3184, e8ca_3185, e8ca_3186, e8ca_3187, e8ca_3188, e8ca_3189, e8ca_3190, e8ca_3191, e8ca_3192, e8ca_3193, e8ca_3194, e8ca_3195, e8ca_3196, e8ca_3197, e8ca_3198, e8ca_3199]

end QuiverMutation.COQ3
