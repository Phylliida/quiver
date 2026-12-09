import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4200–4249 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4200 : Fin 10 → Mat 10 := ![e8C_3523, e8C_2666, e8C_4190, e8C_3726, e8C_3726, e8C_4134, e8C_3523, e8C_2666, e8C_4134, e8C_4190]
def e8Kt_4200 : Fin 10 → Fin 10 → ℕ := ![e8K_3523, e8K_2666, e8K_4190, e8K_3726, e8K_3726, e8K_4134, e8K_3523, e8K_2666, e8K_4134, e8K_4190]
theorem e8ok_4200 : CheckData e8C_4200 e8K_4200 e8P_4200 e8G_4200 e8Ct_4200 e8Kt_4200 e8Q_4200 e8H_4200 := by
  decide +kernel
theorem e8ca_4200 : e8cert.CheckAt ⟨4200, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4200
def e8Ct_4201 : Fin 10 → Mat 10 := ![e8C_3524, e8C_3528, e8C_2692, e8C_3775, e8C_3530, e8C_4207, e8C_4184, e8C_4203, e8C_2667, e8C_5258]
def e8Kt_4201 : Fin 10 → Fin 10 → ℕ := ![e8K_3524, e8K_3528, e8K_2692, e8K_3775, e8K_3530, e8K_4207, e8K_4184, e8K_4203, e8K_2667, e8K_5258]
theorem e8ok_4201 : CheckData e8C_4201 e8K_4201 e8P_4201 e8G_4201 e8Ct_4201 e8Kt_4201 e8Q_4201 e8H_4201 := by
  decide +kernel
theorem e8ca_4201 : e8cert.CheckAt ⟨4201, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4201
def e8Ct_4202 : Fin 10 → Mat 10 := ![e8C_3525, e8C_5018, e8C_4219, e8C_3782, e8C_5269, e8C_4208, e8C_4185, e8C_4206, e8C_5021, e8C_2667]
def e8Kt_4202 : Fin 10 → Fin 10 → ℕ := ![e8K_3525, e8K_5018, e8K_4219, e8K_3782, e8K_5269, e8K_4208, e8K_4185, e8K_4206, e8K_5021, e8K_2667]
theorem e8ok_4202 : CheckData e8C_4202 e8K_4202 e8P_4202 e8G_4202 e8Ct_4202 e8Kt_4202 e8Q_4202 e8H_4202 := by
  decide +kernel
theorem e8ca_4202 : e8cert.CheckAt ⟨4202, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4202
def e8Ct_4203 : Fin 10 → Mat 10 := ![e8C_3526, e8C_3504, e8C_2687, e8C_3788, e8C_3506, e8C_2686, e8C_4186, e8C_2668, e8C_4201, e8C_4236]
def e8Kt_4203 : Fin 10 → Fin 10 → ℕ := ![e8K_3526, e8K_3504, e8K_2687, e8K_3788, e8K_3506, e8K_2686, e8K_4186, e8K_2668, e8K_4201, e8K_4236]
theorem e8ok_4203 : CheckData e8C_4203 e8K_4203 e8P_4203 e8G_4203 e8Ct_4203 e8Kt_4203 e8Q_4203 e8H_4203 := by
  decide +kernel
theorem e8ca_4203 : e8cert.CheckAt ⟨4203, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4203
def e8Ct_4204 : Fin 10 → Mat 10 := ![e8C_3527, e8C_5443, e8C_2742, e8C_3795, e8C_3829, e8C_4060, e8C_4187, e8C_5264, e8C_2669, e8C_2668]
def e8Kt_4204 : Fin 10 → Fin 10 → ℕ := ![e8K_3527, e8K_5443, e8K_2742, e8K_3795, e8K_3829, e8K_4060, e8K_4187, e8K_5264, e8K_2669, e8K_2668]
theorem e8ok_4204 : CheckData e8C_4204 e8K_4204 e8P_4204 e8G_4204 e8Ct_4204 e8Kt_4204 e8Q_4204 e8H_4204 := by
  decide +kernel
theorem e8ca_4204 : e8cert.CheckAt ⟨4204, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4204
def e8Ct_4205 : Fin 10 → Mat 10 := ![e8C_5062, e8C_2669, e8C_4220, e8C_5267, e8C_5246, e8C_5330, e8C_4188, e8C_5251, e8C_5443, e8C_4176]
def e8Kt_4205 : Fin 10 → Fin 10 → ℕ := ![e8K_5062, e8K_2669, e8K_4220, e8K_5267, e8K_5246, e8K_5330, e8K_4188, e8K_5251, e8K_5443, e8K_4176]
theorem e8ok_4205 : CheckData e8C_4205 e8K_4205 e8P_4205 e8G_4205 e8Ct_4205 e8Kt_4205 e8Q_4205 e8H_4205 := by
  decide +kernel
theorem e8ca_4205 : e8cert.CheckAt ⟨4205, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4205
def e8Ct_4206 : Fin 10 → Mat 10 := ![e8C_3530, e8C_5251, e8C_4266, e8C_3810, e8C_3750, e8C_4070, e8C_4190, e8C_2669, e8C_4982, e8C_4202]
def e8Kt_4206 : Fin 10 → Fin 10 → ℕ := ![e8K_3530, e8K_5251, e8K_4266, e8K_3810, e8K_3750, e8K_4070, e8K_4190, e8K_2669, e8K_4982, e8K_4202]
theorem e8ok_4206 : CheckData e8C_4206 e8K_4206 e8P_4206 e8G_4206 e8Ct_4206 e8Kt_4206 e8Q_4206 e8H_4206 := by
  decide +kernel
theorem e8ca_4206 : e8cert.CheckAt ⟨4206, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4206
def e8Ct_4207 : Fin 10 → Mat 10 := ![e8C_3531, e8C_4661, e8C_2695, e8C_3828, e8C_4250, e8C_4209, e8C_2721, e8C_4201, e8C_2670, e8C_5272]
def e8Kt_4207 : Fin 10 → Fin 10 → ℕ := ![e8K_3531, e8K_4661, e8K_2695, e8K_3828, e8K_4250, e8K_4209, e8K_2721, e8K_4201, e8K_2670, e8K_5272]
theorem e8ok_4207 : CheckData e8C_4207 e8K_4207 e8P_4207 e8G_4207 e8Ct_4207 e8Kt_4207 e8Q_4207 e8H_4207 := by
  decide +kernel
theorem e8ca_4207 : e8cert.CheckAt ⟨4207, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4207
def e8Ct_4208 : Fin 10 → Mat 10 := ![e8C_3532, e8C_4984, e8C_2736, e8C_3835, e8C_3780, e8C_4051, e8C_2737, e8C_4202, e8C_4990, e8C_2670]
def e8Kt_4208 : Fin 10 → Fin 10 → ℕ := ![e8K_3532, e8K_4984, e8K_2736, e8K_3835, e8K_3780, e8K_4051, e8K_2737, e8K_4202, e8K_4990, e8K_2670]
theorem e8ok_4208 : CheckData e8C_4208 e8K_4208 e8P_4208 e8G_4208 e8Ct_4208 e8Kt_4208 e8Q_4208 e8H_4208 := by
  decide +kernel
theorem e8ca_4208 : e8cert.CheckAt ⟨4208, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4208
def e8Ct_4209 : Fin 10 → Mat 10 := ![e8C_3533, e8C_4686, e8C_2685, e8C_3841, e8C_4194, e8C_2671, e8C_4210, e8C_2686, e8C_4207, e8C_4232]
def e8Kt_4209 : Fin 10 → Fin 10 → ℕ := ![e8K_3533, e8K_4686, e8K_2685, e8K_3841, e8K_4194, e8K_2671, e8K_4210, e8K_2686, e8K_4207, e8K_4232]
theorem e8ok_4209 : CheckData e8C_4209 e8K_4209 e8P_4209 e8G_4209 e8Ct_4209 e8Kt_4209 e8Q_4209 e8H_4209 := by
  decide +kernel
theorem e8ca_4209 : e8cert.CheckAt ⟨4209, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4209
def e8Ct_4210 : Fin 10 → Mat 10 := ![e8C_3544, e8C_5438, e8C_2688, e8C_3860, e8C_4195, e8C_2674, e8C_2689, e8C_4209, e8C_2721, e8C_4242]
def e8Kt_4210 : Fin 10 → Fin 10 → ℕ := ![e8K_3544, e8K_5438, e8K_2688, e8K_3860, e8K_4195, e8K_2674, e8K_2689, e8K_4209, e8K_2721, e8K_4242]
theorem e8ok_4210 : CheckData e8C_4210 e8K_4210 e8P_4210 e8G_4210 e8Ct_4210 e8Kt_4210 e8Q_4210 e8H_4210 := by
  decide +kernel
theorem e8ca_4210 : e8cert.CheckAt ⟨4210, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4210
def e8Ct_4211 : Fin 10 → Mat 10 := ![e8C_4221, e8C_5112, e8C_2678, e8C_2698, e8C_5260, e8C_4219, e8C_2739, e8C_5135, e8C_4231, e8C_4185]
def e8Kt_4211 : Fin 10 → Fin 10 → ℕ := ![e8K_4221, e8K_5112, e8K_2678, e8K_2698, e8K_5260, e8K_4219, e8K_2739, e8K_5135, e8K_4231, e8K_4185]
theorem e8ok_4211 : CheckData e8C_4211 e8K_4211 e8P_4211 e8G_4211 e8Ct_4211 e8Kt_4211 e8Q_4211 e8H_4211 := by
  decide +kernel
theorem e8ca_4211 : e8cert.CheckAt ⟨4211, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4211
def e8Ct_4212 : Fin 10 → Mat 10 := ![e8C_4224, e8C_5444, e8C_2680, e8C_2704, e8C_5272, e8C_2742, e8C_5186, e8C_4241, e8C_2681, e8C_4187]
def e8Kt_4212 : Fin 10 → Fin 10 → ℕ := ![e8K_4224, e8K_5444, e8K_2680, e8K_2704, e8K_5272, e8K_2742, e8K_5186, e8K_4241, e8K_2681, e8K_4187]
theorem e8ok_4212 : CheckData e8C_4212 e8K_4212 e8P_4212 e8G_4212 e8Ct_4212 e8Kt_4212 e8Q_4212 e8H_4212 := by
  decide +kernel
theorem e8ca_4212 : e8cert.CheckAt ⟨4212, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4212
def e8Ct_4213 : Fin 10 → Mat 10 := ![e8C_4504, e8C_2681, e8C_2953, e8C_4243, e8C_5445, e8C_4220, e8C_5446, e8C_5447, e8C_5444, e8C_4188]
def e8Kt_4213 : Fin 10 → Fin 10 → ℕ := ![e8K_4504, e8K_2681, e8K_2953, e8K_4243, e8K_5445, e8K_4220, e8K_5446, e8K_5447, e8K_5444, e8K_4188]
theorem e8ok_4213 : CheckData e8C_4213 e8K_4213 e8P_4213 e8G_4213 e8Ct_4213 e8Kt_4213 e8Q_4213 e8H_4213 := by
  decide +kernel
theorem e8ca_4213 : e8cert.CheckAt ⟨4213, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4213
def e8Ct_4214 : Fin 10 → Mat 10 := ![e8C_4227, e8C_5445, e8C_2721, e8C_4242, e8C_2681, e8C_3853, e8C_4307, e8C_5133, e8C_5272, e8C_4189]
def e8Kt_4214 : Fin 10 → Fin 10 → ℕ := ![e8K_4227, e8K_5445, e8K_2721, e8K_4242, e8K_2681, e8K_3853, e8K_4307, e8K_5133, e8K_5272, e8K_4189]
theorem e8ok_4214 : CheckData e8C_4214 e8K_4214 e8P_4214 e8G_4214 e8Ct_4214 e8Kt_4214 e8Q_4214 e8H_4214 := by
  decide +kernel
theorem e8ca_4214 : e8cert.CheckAt ⟨4214, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4214
def e8Ct_4215 : Fin 10 → Mat 10 := ![e8C_4229, e8C_5447, e8C_2682, e8C_2712, e8C_5133, e8C_2722, e8C_5225, e8C_2681, e8C_4223, e8C_5135]
def e8Kt_4215 : Fin 10 → Fin 10 → ℕ := ![e8K_4229, e8K_5447, e8K_2682, e8K_2712, e8K_5133, e8K_2722, e8K_5225, e8K_2681, e8K_4223, e8K_5135]
theorem e8ok_4215 : CheckData e8C_4215 e8K_4215 e8P_4215 e8G_4215 e8Ct_4215 e8Kt_4215 e8Q_4215 e8H_4215 := by
  decide +kernel
theorem e8ca_4215 : e8cert.CheckAt ⟨4215, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4215
def e8Ct_4216 : Fin 10 → Mat 10 := ![e8C_3094, e8C_2686, e8C_2958, e8C_4179, e8C_4295, e8C_4523, e8C_3504, e8C_2690, e8C_4686, e8C_3520]
def e8Kt_4216 : Fin 10 → Fin 10 → ℕ := ![e8K_3094, e8K_2686, e8K_2958, e8K_4179, e8K_4295, e8K_4523, e8K_3504, e8K_2690, e8K_4686, e8K_3520]
theorem e8ok_4216 : CheckData e8C_4216 e8K_4216 e8P_4216 e8G_4216 e8Ct_4216 e8Kt_4216 e8Q_4216 e8H_4216 := by
  decide +kernel
theorem e8ca_4216 : e8cert.CheckAt ⟨4216, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4216
def e8Ct_4217 : Fin 10 → Mat 10 := ![e8C_4513, e8C_2689, e8C_2961, e8C_4182, e8C_4297, e8C_4524, e8C_5428, e8C_5438, e8C_2690, e8C_4196]
def e8Kt_4217 : Fin 10 → Fin 10 → ℕ := ![e8K_4513, e8K_2689, e8K_2961, e8K_4182, e8K_4297, e8K_4524, e8K_5428, e8K_5438, e8K_2690, e8K_4196]
theorem e8ok_4217 : CheckData e8C_4217 e8K_4217 e8P_4217 e8G_4217 e8Ct_4217 e8Kt_4217 e8Q_4217 e8H_4217 := by
  decide +kernel
theorem e8ca_4217 : e8cert.CheckAt ⟨4217, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4217
def e8Ct_4218 : Fin 10 → Mat 10 := ![e8C_4516, e8C_2691, e8C_2962, e8C_4170, e8C_4305, e8C_4522, e8C_2690, e8C_5042, e8C_5428, e8C_5435]
def e8Kt_4218 : Fin 10 → Fin 10 → ℕ := ![e8K_4516, e8K_2691, e8K_2962, e8K_4170, e8K_4305, e8K_4522, e8K_2690, e8K_5042, e8K_5428, e8K_5435]
theorem e8ok_4218 : CheckData e8C_4218 e8K_4218 e8P_4218 e8G_4218 e8Ct_4218 e8Kt_4218 e8Q_4218 e8H_4218 := by
  decide +kernel
theorem e8ca_4218 : e8cert.CheckAt ⟨4218, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4218
def e8Ct_4219 : Fin 10 → Mat 10 := ![e8C_4266, e8C_5448, e8C_2693, e8C_2736, e8C_4202, e8C_2736, e8C_4211, e8C_4266, e8C_4211, e8C_4202]
def e8Kt_4219 : Fin 10 → Fin 10 → ℕ := ![e8K_4266, e8K_5448, e8K_2693, e8K_2736, e8K_4202, e8K_2736, e8K_4211, e8K_4266, e8K_4211, e8K_4202]
theorem e8ok_4219 : CheckData e8C_4219 e8K_4219 e8P_4219 e8G_4219 e8Ct_4219 e8Kt_4219 e8Q_4219 e8H_4219 := by
  decide +kernel
theorem e8ca_4219 : e8cert.CheckAt ⟨4219, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4219
def e8Ct_4220 : Fin 10 → Mat 10 := ![e8C_4520, e8C_2694, e8C_2965, e8C_4278, e8C_3852, e8C_4525, e8C_4213, e8C_4267, e8C_4285, e8C_4205]
def e8Kt_4220 : Fin 10 → Fin 10 → ℕ := ![e8K_4520, e8K_2694, e8K_2965, e8K_4278, e8K_3852, e8K_4525, e8K_4213, e8K_4267, e8K_4285, e8K_4205]
theorem e8ok_4220 : CheckData e8C_4220 e8K_4220 e8P_4220 e8G_4220 e8Ct_4220 e8Kt_4220 e8Q_4220 e8H_4220 := by
  decide +kernel
theorem e8ca_4220 : e8cert.CheckAt ⟨4220, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4220
def e8Ct_4221 : Fin 10 → Mat 10 := ![e8C_2696, e8C_2696, e8C_4211, e8C_5016, e8C_5016, e8C_4266, e8C_3567, e8C_4211, e8C_4266, e8C_3567]
def e8Kt_4221 : Fin 10 → Fin 10 → ℕ := ![e8K_2696, e8K_2696, e8K_4211, e8K_5016, e8K_5016, e8K_4266, e8K_3567, e8K_4211, e8K_4266, e8K_3567]
theorem e8ok_4221 : CheckData e8C_4221 e8K_4221 e8P_4221 e8G_4221 e8Ct_4221 e8Kt_4221 e8Q_4221 e8H_4221 := by
  decide +kernel
theorem e8ca_4221 : e8cert.CheckAt ⟨4221, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4221
def e8Ct_4222 : Fin 10 → Mat 10 := ![e8C_2696, e8C_2696, e8C_2967, e8C_4280, e8C_4280, e8C_4267, e8C_3568, e8C_2967, e8C_4267, e8C_3568]
def e8Kt_4222 : Fin 10 → Fin 10 → ℕ := ![e8K_2696, e8K_2696, e8K_2967, e8K_4280, e8K_4280, e8K_4267, e8K_3568, e8K_2967, e8K_4267, e8K_3568]
theorem e8ok_4222 : CheckData e8C_4222 e8K_4222 e8P_4222 e8G_4222 e8Ct_4222 e8Kt_4222 e8Q_4222 e8H_4222 := by
  decide +kernel
theorem e8ca_4222 : e8cert.CheckAt ⟨4222, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4222
def e8Ct_4223 : Fin 10 → Mat 10 := ![e8C_4266, e8C_4267, e8C_2697, e8C_5251, e8C_4241, e8C_4215, e8C_2720, e8C_5113, e8C_2696, e8C_5109]
def e8Kt_4223 : Fin 10 → Fin 10 → ℕ := ![e8K_4266, e8K_4267, e8K_2697, e8K_5251, e8K_4241, e8K_4215, e8K_2720, e8K_5113, e8K_2696, e8K_5109]
theorem e8ok_4223 : CheckData e8C_4223 e8K_4223 e8P_4223 e8G_4223 e8Ct_4223 e8Kt_4223 e8Q_4223 e8H_4223 := by
  decide +kernel
theorem e8ca_4223 : e8cert.CheckAt ⟨4223, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4223
def e8Ct_4224 : Fin 10 → Mat 10 := ![e8C_2698, e8C_4991, e8C_4212, e8C_5026, e8C_4990, e8C_3838, e8C_5449, e8C_5260, e8C_2699, e8C_3571]
def e8Kt_4224 : Fin 10 → Fin 10 → ℕ := ![e8K_2698, e8K_4991, e8K_4212, e8K_5026, e8K_4990, e8K_3838, e8K_5449, e8K_5260, e8K_2699, e8K_3571]
theorem e8ok_4224 : CheckData e8C_4224 e8K_4224 e8P_4224 e8G_4224 e8Ct_4224 e8Kt_4224 e8Q_4224 e8H_4224 := by
  decide +kernel
theorem e8ca_4224 : e8cert.CheckAt ⟨4224, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4224
def e8Ct_4225 : Fin 10 → Mat 10 := ![e8C_4991, e8C_2698, e8C_2969, e8C_5259, e8C_4281, e8C_4268, e8C_5106, e8C_5112, e8C_2700, e8C_3572]
def e8Kt_4225 : Fin 10 → Fin 10 → ℕ := ![e8K_4991, e8K_2698, e8K_2969, e8K_5259, e8K_4281, e8K_4268, e8K_5106, e8K_5112, e8K_2700, e8K_3572]
theorem e8ok_4225 : CheckData e8C_4225 e8K_4225 e8P_4225 e8G_4225 e8Ct_4225 e8Kt_4225 e8Q_4225 e8H_4225 := by
  decide +kernel
theorem e8ca_4225 : e8cert.CheckAt ⟨4225, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4225
def e8Ct_4226 : Fin 10 → Mat 10 := ![e8C_2700, e8C_2699, e8C_4504, e8C_5450, e8C_4399, e8C_4269, e8C_4486, e8C_5077, e8C_4991, e8C_3574]
def e8Kt_4226 : Fin 10 → Fin 10 → ℕ := ![e8K_2700, e8K_2699, e8K_4504, e8K_5450, e8K_4399, e8K_4269, e8K_4486, e8K_5077, e8K_4991, e8K_3574]
theorem e8ok_4226 : CheckData e8C_4226 e8K_4226 e8P_4226 e8G_4226 e8Ct_4226 e8Kt_4226 e8Q_4226 e8H_4226 := by
  decide +kernel
theorem e8ca_4226 : e8cert.CheckAt ⟨4226, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4226
def e8Ct_4227 : Fin 10 → Mat 10 := ![e8C_2737, e8C_4399, e8C_4214, e8C_5034, e8C_2699, e8C_3858, e8C_4759, e8C_5106, e8C_4990, e8C_3575]
def e8Kt_4227 : Fin 10 → Fin 10 → ℕ := ![e8K_2737, e8K_4399, e8K_4214, e8K_5034, e8K_2699, e8K_3858, e8K_4759, e8K_5106, e8K_4990, e8K_3575]
theorem e8ok_4227 : CheckData e8C_4227 e8K_4227 e8P_4227 e8G_4227 e8Ct_4227 e8Kt_4227 e8Q_4227 e8H_4227 := by
  decide +kernel
theorem e8ca_4227 : e8cert.CheckAt ⟨4227, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4227
def e8Ct_4228 : Fin 10 → Mat 10 := ![e8C_3610, e8C_5157, e8C_4199, e8C_5353, e8C_5451, e8C_5104, e8C_2699, e8C_5068, e8C_5449, e8C_3522]
def e8Kt_4228 : Fin 10 → Fin 10 → ℕ := ![e8K_3610, e8K_5157, e8K_4199, e8K_5353, e8K_5451, e8K_5104, e8K_2699, e8K_5068, e8K_5449, e8K_3522]
theorem e8ok_4228 : CheckData e8C_4228 e8K_4228 e8P_4228 e8G_4228 e8Ct_4228 e8Kt_4228 e8Q_4228 e8H_4228 := by
  decide +kernel
theorem e8ca_4228 : e8cert.CheckAt ⟨4228, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4228
def e8Ct_4229 : Fin 10 → Mat 10 := ![e8C_2701, e8C_5077, e8C_4215, e8C_3542, e8C_5106, e8C_3633, e8C_5068, e8C_2699, e8C_5113, e8C_5112]
def e8Kt_4229 : Fin 10 → Fin 10 → ℕ := ![e8K_2701, e8K_5077, e8K_4215, e8K_3542, e8K_5106, e8K_3633, e8K_5068, e8K_2699, e8K_5113, e8K_5112]
theorem e8ok_4229 : CheckData e8C_4229 e8K_4229 e8P_4229 e8G_4229 e8Ct_4229 e8Kt_4229 e8Q_4229 e8H_4229 := by
  decide +kernel
theorem e8ca_4229 : e8cert.CheckAt ⟨4229, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4229
def e8Ct_4230 : Fin 10 → Mat 10 := ![e8C_5450, e8C_3980, e8C_2905, e8C_2700, e8C_4283, e8C_4271, e8C_3628, e8C_3626, e8C_5259, e8C_3330]
def e8Kt_4230 : Fin 10 → Fin 10 → ℕ := ![e8K_5450, e8K_3980, e8K_2905, e8K_2700, e8K_4283, e8K_4271, e8K_3628, e8K_3626, e8K_5259, e8K_3330]
theorem e8ok_4230 : CheckData e8C_4230 e8K_4230 e8P_4230 e8G_4230 e8Ct_4230 e8Kt_4230 e8Q_4230 e8H_4230 := by
  decide +kernel
theorem e8ca_4230 : e8cert.CheckAt ⟨4230, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4230
def e8Ct_4231 : Fin 10 → Mat 10 := ![e8C_5113, e8C_5147, e8C_2702, e8C_4266, e8C_4211, e8C_2701, e8C_4266, e8C_4211, e8C_2701, e8C_5113]
def e8Kt_4231 : Fin 10 → Fin 10 → ℕ := ![e8K_5113, e8K_5147, e8K_2702, e8K_4266, e8K_4211, e8K_2701, e8K_4266, e8K_4211, e8K_2701, e8K_5113]
theorem e8ok_4231 : CheckData e8C_4231 e8K_4231 e8P_4231 e8G_4231 e8Ct_4231 e8Kt_4231 e8Q_4231 e8H_4231 := by
  decide +kernel
theorem e8ca_4231 : e8cert.CheckAt ⟨4231, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4231
def e8Ct_4232 : Fin 10 → Mat 10 := ![e8C_2704, e8C_4687, e8C_4209, e8C_5031, e8C_3843, e8C_5064, e8C_5272, e8C_4242, e8C_2705, e8C_3586]
def e8Kt_4232 : Fin 10 → Fin 10 → ℕ := ![e8K_2704, e8K_4687, e8K_4209, e8K_5031, e8K_3843, e8K_5064, e8K_5272, e8K_4242, e8K_2705, e8K_3586]
theorem e8ok_4232 : CheckData e8C_4232 e8K_4232 e8P_4232 e8G_4232 e8Ct_4232 e8Kt_4232 e8Q_4232 e8H_4232 := by
  decide +kernel
theorem e8ca_4232 : e8cert.CheckAt ⟨4232, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4232
def e8Ct_4233 : Fin 10 → Mat 10 := ![e8C_4687, e8C_2704, e8C_2974, e8C_5452, e8C_4277, e8C_5453, e8C_5444, e8C_4243, e8C_2706, e8C_3587]
def e8Kt_4233 : Fin 10 → Fin 10 → ℕ := ![e8K_4687, e8K_2704, e8K_2974, e8K_5452, e8K_4277, e8K_5453, e8K_5444, e8K_4243, e8K_2706, e8K_3587]
theorem e8ok_4233 : CheckData e8C_4233 e8K_4233 e8P_4233 e8G_4233 e8Ct_4233 e8Kt_4233 e8Q_4233 e8H_4233 := by
  decide +kernel
theorem e8ca_4233 : e8cert.CheckAt ⟨4233, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4233
def e8Ct_4234 : Fin 10 → Mat 10 := ![e8C_2706, e8C_2705, e8C_3094, e8C_5371, e8C_4872, e8C_4928, e8C_4636, e8C_2713, e8C_4687, e8C_3589]
def e8Kt_4234 : Fin 10 → Fin 10 → ℕ := ![e8K_2706, e8K_2705, e8K_3094, e8K_5371, e8K_4872, e8K_4928, e8K_4636, e8K_2713, e8K_4687, e8K_3589]
theorem e8ok_4234 : CheckData e8C_4234 e8K_4234 e8P_4234 e8G_4234 e8Ct_4234 e8Kt_4234 e8Q_4234 e8H_4234 := by
  decide +kernel
theorem e8ca_4234 : e8cert.CheckAt ⟨4234, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4234
def e8Ct_4235 : Fin 10 → Mat 10 := ![e8C_3692, e8C_4701, e8C_2756, e8C_5071, e8C_2908, e8C_2705, e8C_4792, e8C_2714, e8C_5064, e8C_3552]
def e8Kt_4235 : Fin 10 → Fin 10 → ℕ := ![e8K_3692, e8K_4701, e8K_2756, e8K_5071, e8K_2908, e8K_2705, e8K_4792, e8K_2714, e8K_5064, e8K_3552]
theorem e8ok_4235 : CheckData e8C_4235 e8K_4235 e8P_4235 e8G_4235 e8Ct_4235 e8Kt_4235 e8Q_4235 e8H_4235 := by
  decide +kernel
theorem e8ca_4235 : e8cert.CheckAt ⟨4235, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4235
def e8Ct_4236 : Fin 10 → Mat 10 := ![e8C_2707, e8C_4636, e8C_4203, e8C_5264, e8C_3791, e8C_4792, e8C_2705, e8C_4257, e8C_5258, e8C_4794]
def e8Kt_4236 : Fin 10 → Fin 10 → ℕ := ![e8K_2707, e8K_4636, e8K_4203, e8K_5264, e8K_3791, e8K_4792, e8K_2705, e8K_4257, e8K_5258, e8K_4794]
theorem e8ok_4236 : CheckData e8C_4236 e8K_4236 e8P_4236 e8G_4236 e8Ct_4236 e8Kt_4236 e8Q_4236 e8H_4236 := by
  decide +kernel
theorem e8ca_4236 : e8cert.CheckAt ⟨4236, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4236
def e8Ct_4237 : Fin 10 → Mat 10 := ![e8C_5371, e8C_3992, e8C_2909, e8C_2706, e8C_4145, e8C_5302, e8C_4939, e8C_2716, e8C_5452, e8C_3339]
def e8Kt_4237 : Fin 10 → Fin 10 → ℕ := ![e8K_5371, e8K_3992, e8K_2909, e8K_2706, e8K_4145, e8K_5302, e8K_4939, e8K_2716, e8K_5452, e8K_3339]
theorem e8ok_4237 : CheckData e8C_4237 e8K_4237 e8P_4237 e8G_4237 e8Ct_4237 e8Kt_4237 e8Q_4237 e8H_4237 := by
  decide +kernel
theorem e8ca_4237 : e8cert.CheckAt ⟨4237, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4237
def e8Ct_4238 : Fin 10 → Mat 10 := ![e8C_5454, e8C_3695, e8C_2846, e8C_5302, e8C_3434, e8C_2706, e8C_4965, e8C_2717, e8C_5453, e8C_3167]
def e8Kt_4238 : Fin 10 → Fin 10 → ℕ := ![e8K_5454, e8K_3695, e8K_2846, e8K_5302, e8K_3434, e8K_2706, e8K_4965, e8K_2717, e8K_5453, e8K_3167]
theorem e8ok_4238 : CheckData e8C_4238 e8K_4238 e8P_4238 e8G_4238 e8Ct_4238 e8Kt_4238 e8Q_4238 e8H_4238 := by
  decide +kernel
theorem e8ca_4238 : e8cert.CheckAt ⟨4238, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4238
def e8Ct_4239 : Fin 10 → Mat 10 := ![e8C_4636, e8C_2707, e8C_2976, e8C_3361, e8C_4276, e8C_4965, e8C_2706, e8C_3624, e8C_5455, e8C_4038]
def e8Kt_4239 : Fin 10 → Fin 10 → ℕ := ![e8K_4636, e8K_2707, e8K_2976, e8K_3361, e8K_4276, e8K_4965, e8K_2706, e8K_3624, e8K_5455, e8K_4038]
theorem e8ok_4239 : CheckData e8C_4239 e8K_4239 e8P_4239 e8G_4239 e8Ct_4239 e8Kt_4239 e8Q_4239 e8H_4239 := by
  decide +kernel
theorem e8ca_4239 : e8cert.CheckAt ⟨4239, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4239
def e8Ct_4240 : Fin 10 → Mat 10 := ![e8C_5264, e8C_4770, e8C_2735, e8C_2707, e8C_3799, e8C_4796, e8C_3999, e8C_4264, e8C_5016, e8C_3776]
def e8Kt_4240 : Fin 10 → Fin 10 → ℕ := ![e8K_5264, e8K_4770, e8K_2735, e8K_2707, e8K_3799, e8K_4796, e8K_3999, e8K_4264, e8K_5016, e8K_3776]
theorem e8ok_4240 : CheckData e8C_4240 e8K_4240 e8P_4240 e8G_4240 e8Ct_4240 e8Kt_4240 e8Q_4240 e8H_4240 := by
  decide +kernel
theorem e8ca_4240 : e8cert.CheckAt ⟨4240, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4240
def e8Ct_4241 : Fin 10 → Mat 10 := ![e8C_5258, e8C_5455, e8C_2708, e8C_5260, e8C_2735, e8C_5198, e8C_4212, e8C_4223, e8C_2707, e8C_4264]
def e8Kt_4241 : Fin 10 → Fin 10 → ℕ := ![e8K_5258, e8K_5455, e8K_2708, e8K_5260, e8K_2735, e8K_5198, e8K_4212, e8K_4223, e8K_2707, e8K_4264]
theorem e8ok_4241 : CheckData e8C_4241 e8K_4241 e8P_4241 e8G_4241 e8Ct_4241 e8Kt_4241 e8Q_4241 e8H_4241 := by
  decide +kernel
theorem e8ca_4241 : e8cert.CheckAt ⟨4241, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4241
def e8Ct_4242 : Fin 10 → Mat 10 := ![e8C_2709, e8C_5456, e8C_4210, e8C_5036, e8C_3862, e8C_5078, e8C_4214, e8C_2710, e8C_4232, e8C_3596]
def e8Kt_4242 : Fin 10 → Fin 10 → ℕ := ![e8K_2709, e8K_5456, e8K_4210, e8K_5036, e8K_3862, e8K_5078, e8K_4214, e8K_2710, e8K_4232, e8K_3596]
theorem e8ok_4242 : CheckData e8C_4242 e8K_4242 e8P_4242 e8G_4242 e8Ct_4242 e8Kt_4242 e8Q_4242 e8H_4242 := by
  decide +kernel
theorem e8ca_4242 : e8cert.CheckAt ⟨4242, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4242
def e8Ct_4243 : Fin 10 → Mat 10 := ![e8C_5456, e8C_2709, e8C_2978, e8C_5457, e8C_4278, e8C_5458, e8C_4213, e8C_2711, e8C_4233, e8C_3597]
def e8Kt_4243 : Fin 10 → Fin 10 → ℕ := ![e8K_5456, e8K_2709, e8K_2978, e8K_5457, e8K_4278, e8K_5458, e8K_4213, e8K_2711, e8K_4233, e8K_3597]
theorem e8ok_4243 : CheckData e8C_4243 e8K_4243 e8P_4243 e8G_4243 e8Ct_4243 e8Kt_4243 e8Q_4243 e8H_4243 := by
  decide +kernel
theorem e8ca_4243 : e8cert.CheckAt ⟨4243, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4243
def e8Ct_4244 : Fin 10 → Mat 10 := ![e8C_2711, e8C_2710, e8C_4513, e8C_5459, e8C_5281, e8C_5460, e8C_5461, e8C_5456, e8C_2713, e8C_3599]
def e8Kt_4244 : Fin 10 → Fin 10 → ℕ := ![e8K_2711, e8K_2710, e8K_4513, e8K_5459, e8K_5281, e8K_5460, e8K_5461, e8K_5456, e8K_2713, e8K_3599]
theorem e8ok_4244 : CheckData e8C_4244 e8K_4244 e8P_4244 e8G_4244 e8Ct_4244 e8Kt_4244 e8Q_4244 e8H_4244 := by
  decide +kernel
theorem e8ca_4244 : e8cert.CheckAt ⟨4244, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4244
def e8Ct_4245 : Fin 10 → Mat 10 := ![e8C_3714, e8C_5129, e8C_2757, e8C_5085, e8C_2912, e8C_2710, e8C_5043, e8C_5078, e8C_2714, e8C_3558]
def e8Kt_4245 : Fin 10 → Fin 10 → ℕ := ![e8K_3714, e8K_5129, e8K_2757, e8K_5085, e8K_2912, e8K_2710, e8K_5043, e8K_5078, e8K_2714, e8K_3558]
theorem e8ok_4245 : CheckData e8C_4245 e8K_4245 e8P_4245 e8G_4245 e8Ct_4245 e8Kt_4245 e8Q_4245 e8H_4245 := by
  decide +kernel
theorem e8ca_4245 : e8cert.CheckAt ⟨4245, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4245
def e8Ct_4246 : Fin 10 → Mat 10 := ![e8C_2712, e8C_5461, e8C_4193, e8C_5101, e8C_3639, e8C_5043, e8C_2710, e8C_5133, e8C_2715, e8C_5130]
def e8Kt_4246 : Fin 10 → Fin 10 → ℕ := ![e8K_2712, e8K_5461, e8K_4193, e8K_5101, e8K_3639, e8K_5043, e8K_2710, e8K_5133, e8K_2715, e8K_5130]
theorem e8ok_4246 : CheckData e8C_4246 e8K_4246 e8P_4246 e8G_4246 e8Ct_4246 e8Kt_4246 e8Q_4246 e8H_4246 := by
  decide +kernel
theorem e8ca_4246 : e8cert.CheckAt ⟨4246, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4246
def e8Ct_4247 : Fin 10 → Mat 10 := ![e8C_5459, e8C_4005, e8C_2913, e8C_2711, e8C_4146, e8C_5304, e8C_5462, e8C_5457, e8C_2716, e8C_3345]
def e8Kt_4247 : Fin 10 → Fin 10 → ℕ := ![e8K_5459, e8K_4005, e8K_2913, e8K_2711, e8K_4146, e8K_5304, e8K_5462, e8K_5457, e8K_2716, e8K_3345]
theorem e8ok_4247 : CheckData e8C_4247 e8K_4247 e8P_4247 e8G_4247 e8Ct_4247 e8Kt_4247 e8Q_4247 e8H_4247 := by
  decide +kernel
theorem e8ca_4247 : e8cert.CheckAt ⟨4247, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4247
def e8Ct_4248 : Fin 10 → Mat 10 := ![e8C_5463, e8C_3717, e8C_2850, e8C_5304, e8C_3438, e8C_2711, e8C_5445, e8C_5458, e8C_2717, e8C_3174]
def e8Kt_4248 : Fin 10 → Fin 10 → ℕ := ![e8K_5463, e8K_3717, e8K_2850, e8K_5304, e8K_3438, e8K_2711, e8K_5445, e8K_5458, e8K_2717, e8K_3174]
theorem e8ok_4248 : CheckData e8C_4248 e8K_4248 e8P_4248 e8G_4248 e8Ct_4248 e8Kt_4248 e8Q_4248 e8H_4248 := by
  decide +kernel
theorem e8ca_4248 : e8cert.CheckAt ⟨4248, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4248
def e8Ct_4249 : Fin 10 → Mat 10 := ![e8C_5461, e8C_2712, e8C_2980, e8C_5075, e8C_4274, e8C_5445, e8C_2711, e8C_5447, e8C_2718, e8C_5133]
def e8Kt_4249 : Fin 10 → Fin 10 → ℕ := ![e8K_5461, e8K_2712, e8K_2980, e8K_5075, e8K_4274, e8K_5445, e8K_2711, e8K_5447, e8K_2718, e8K_5133]
theorem e8ok_4249 : CheckData e8C_4249 e8K_4249 e8P_4249 e8G_4249 e8Ct_4249 e8Kt_4249 e8Q_4249 e8H_4249 := by
  decide +kernel
theorem e8ca_4249 : e8cert.CheckAt ⟨4249, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4249

theorem e8chunk84 : ∀ (i : ℕ) (h : i < 5739), 4200 ≤ i → i < 4250 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4200, e8ca_4201, e8ca_4202, e8ca_4203, e8ca_4204, e8ca_4205, e8ca_4206, e8ca_4207, e8ca_4208, e8ca_4209, e8ca_4210, e8ca_4211, e8ca_4212, e8ca_4213, e8ca_4214, e8ca_4215, e8ca_4216, e8ca_4217, e8ca_4218, e8ca_4219, e8ca_4220, e8ca_4221, e8ca_4222, e8ca_4223, e8ca_4224, e8ca_4225, e8ca_4226, e8ca_4227, e8ca_4228, e8ca_4229, e8ca_4230, e8ca_4231, e8ca_4232, e8ca_4233, e8ca_4234, e8ca_4235, e8ca_4236, e8ca_4237, e8ca_4238, e8ca_4239, e8ca_4240, e8ca_4241, e8ca_4242, e8ca_4243, e8ca_4244, e8ca_4245, e8ca_4246, e8ca_4247, e8ca_4248, e8ca_4249]

end QuiverMutation.COQ3
