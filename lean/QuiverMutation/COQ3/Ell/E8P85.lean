import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4250–4299 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4250 : Fin 10 → Mat 10 := ![e8C_5101, e8C_3540, e8C_4207, e8C_2712, e8C_3647, e8C_5067, e8C_4012, e8C_3542, e8C_2719, e8C_5270]
def e8Kt_4250 : Fin 10 → Fin 10 → ℕ := ![e8K_5101, e8K_3540, e8K_4207, e8K_2712, e8K_3647, e8K_5067, e8K_4012, e8K_3542, e8K_2719, e8K_5270]
theorem e8ok_4250 : CheckData e8C_4250 e8K_4250 e8P_4250 e8G_4250 e8Ct_4250 e8Kt_4250 e8Q_4250 e8H_4250 := by
  decide +kernel
theorem e8ca_4250 : e8cert.CheckAt ⟨4250, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4250
def e8Ct_4251 : Fin 10 → Mat 10 := ![e8C_2716, e8C_4014, e8C_4464, e8C_2713, e8C_5386, e8C_5370, e8C_5464, e8C_5371, e8C_5459, e8C_3353]
def e8Kt_4251 : Fin 10 → Fin 10 → ℕ := ![e8K_2716, e8K_4014, e8K_4464, e8K_2713, e8K_5386, e8K_5370, e8K_5464, e8K_5371, e8K_5459, e8K_3353]
theorem e8ok_4251 : CheckData e8C_4251 e8K_4251 e8P_4251 e8G_4251 e8Ct_4251 e8Kt_4251 e8Q_4251 e8H_4251 := by
  decide +kernel
theorem e8ca_4251 : e8cert.CheckAt ⟨4251, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4251
def e8Ct_4252 : Fin 10 → Mat 10 := ![e8C_4259, e8C_4254, e8C_5242, e8C_5370, e8C_4463, e8C_2713, e8C_5281, e8C_4928, e8C_5460, e8C_3607]
def e8Kt_4252 : Fin 10 → Fin 10 → ℕ := ![e8K_4259, e8K_4254, e8K_5242, e8K_5370, e8K_4463, e8K_2713, e8K_5281, e8K_4928, e8K_5460, e8K_3607]
theorem e8ok_4252 : CheckData e8C_4252 e8K_4252 e8P_4252 e8G_4252 e8Ct_4252 e8Kt_4252 e8Q_4252 e8H_4252 := by
  decide +kernel
theorem e8ca_4252 : e8cert.CheckAt ⟨4252, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4252
def e8Ct_4253 : Fin 10 → Mat 10 := ![e8C_2718, e8C_2715, e8C_4516, e8C_5465, e8C_5168, e8C_5281, e8C_2713, e8C_3638, e8C_5461, e8C_3639]
def e8Kt_4253 : Fin 10 → Fin 10 → ℕ := ![e8K_2718, e8K_2715, e8K_4516, e8K_5465, e8K_5168, e8K_5281, e8K_2713, e8K_3638, e8K_5461, e8K_3639]
theorem e8ok_4253 : CheckData e8C_4253 e8K_4253 e8P_4253 e8G_4253 e8Ct_4253 e8Kt_4253 e8Q_4253 e8H_4253 := by
  decide +kernel
theorem e8ca_4253 : e8cert.CheckAt ⟨4253, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4253
def e8Ct_4254 : Fin 10 → Mat 10 := ![e8C_4934, e8C_2714, e8C_4286, e8C_5466, e8C_2915, e8C_4252, e8C_5128, e8C_4701, e8C_5129, e8C_3562]
def e8Kt_4254 : Fin 10 → Fin 10 → ℕ := ![e8K_4934, e8K_2714, e8K_4286, e8K_5466, e8K_2915, e8K_4252, e8K_5128, e8K_4701, e8K_5129, e8K_3562]
theorem e8ok_4254 : CheckData e8C_4254 e8K_4254 e8P_4254 e8G_4254 e8Ct_4254 e8Kt_4254 e8Q_4254 e8H_4254 := by
  decide +kernel
theorem e8ca_4254 : e8cert.CheckAt ⟨4254, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4254
def e8Ct_4255 : Fin 10 → Mat 10 := ![e8C_3732, e8C_5128, e8C_2755, e8C_5048, e8C_2917, e8C_2715, e8C_2714, e8C_5038, e8C_5043, e8C_5102]
def e8Kt_4255 : Fin 10 → Fin 10 → ℕ := ![e8K_3732, e8K_5128, e8K_2755, e8K_5048, e8K_2917, e8K_2715, e8K_2714, e8K_5038, e8K_5043, e8K_5102]
theorem e8ok_4255 : CheckData e8C_4255 e8K_4255 e8P_4255 e8G_4255 e8Ct_4255 e8Kt_4255 e8Q_4255 e8H_4255 := by
  decide +kernel
theorem e8ca_4255 : e8cert.CheckAt ⟨4255, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4255
def e8Ct_4256 : Fin 10 → Mat 10 := ![e8C_2719, e8C_4859, e8C_4195, e8C_2715, e8C_3681, e8C_5048, e8C_4027, e8C_5200, e8C_5101, e8C_5393]
def e8Kt_4256 : Fin 10 → Fin 10 → ℕ := ![e8K_2719, e8K_4859, e8K_4195, e8K_2715, e8K_3681, e8K_5048, e8K_4027, e8K_5200, e8K_5101, e8K_5393]
theorem e8ok_4256 : CheckData e8C_4256 e8K_4256 e8P_4256 e8G_4256 e8Ct_4256 e8Kt_4256 e8Q_4256 e8H_4256 := by
  decide +kernel
theorem e8ca_4256 : e8cert.CheckAt ⟨4256, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4256
def e8Ct_4257 : Fin 10 → Mat 10 := ![e8C_2720, e8C_3638, e8C_4186, e8C_5122, e8C_3584, e8C_5038, e8C_4236, e8C_2715, e8C_5109, e8C_3637]
def e8Kt_4257 : Fin 10 → Fin 10 → ℕ := ![e8K_2720, e8K_3638, e8K_4186, e8K_5122, e8K_3584, e8K_5038, e8K_4236, e8K_2715, e8K_5109, e8K_3637]
theorem e8ok_4257 : CheckData e8C_4257 e8K_4257 e8P_4257 e8G_4257 e8Ct_4257 e8Kt_4257 e8Q_4257 e8H_4257 := by
  decide +kernel
theorem e8ca_4257 : e8cert.CheckAt ⟨4257, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4257
def e8Ct_4258 : Fin 10 → Mat 10 := ![e8C_5464, e8C_5385, e8C_2918, e8C_4261, e8C_4147, e8C_5307, e8C_2716, e8C_5467, e8C_5462, e8C_4935]
def e8Kt_4258 : Fin 10 → Fin 10 → ℕ := ![e8K_5464, e8K_5385, e8K_2918, e8K_4261, e8K_4147, e8K_5307, e8K_2716, e8K_5467, e8K_5462, e8K_4935]
theorem e8ok_4258 : CheckData e8C_4258 e8K_4258 e8P_4258 e8G_4258 e8Ct_4258 e8Kt_4258 e8Q_4258 e8H_4258 := by
  decide +kernel
theorem e8ca_4258 : e8cert.CheckAt ⟨4258, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4258
def e8Ct_4259 : Fin 10 → Mat 10 := ![e8C_2717, e8C_4934, e8C_3733, e8C_5306, e8C_3440, e8C_4252, e8C_5279, e8C_5454, e8C_5463, e8C_3180]
def e8Kt_4259 : Fin 10 → Fin 10 → ℕ := ![e8K_2717, e8K_4934, e8K_3733, e8K_5306, e8K_3440, e8K_4252, e8K_5279, e8K_5454, e8K_5463, e8K_3180]
theorem e8ok_4259 : CheckData e8C_4259 e8K_4259 e8P_4259 e8G_4259 e8Ct_4259 e8Kt_4259 e8Q_4259 e8H_4259 := by
  decide +kernel
theorem e8ca_4259 : e8cert.CheckAt ⟨4259, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4259
def e8Ct_4260 : Fin 10 → Mat 10 := ![e8C_5279, e8C_3739, e8C_2852, e8C_4879, e8C_3441, e8C_2718, e8C_2717, e8C_3852, e8C_5445, e8C_3853]
def e8Kt_4260 : Fin 10 → Fin 10 → ℕ := ![e8K_5279, e8K_3739, e8K_2852, e8K_4879, e8K_3441, e8K_2718, e8K_2717, e8K_3852, e8K_5445, e8K_3853]
theorem e8ok_4260 : CheckData e8C_4260 e8K_4260 e8P_4260 e8G_4260 e8Ct_4260 e8Kt_4260 e8Q_4260 e8H_4260 := by
  decide +kernel
theorem e8ca_4260 : e8cert.CheckAt ⟨4260, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4260
def e8Ct_4261 : Fin 10 → Mat 10 := ![e8C_5465, e8C_4262, e8C_2983, e8C_2718, e8C_4275, e8C_4879, e8C_4258, e8C_4707, e8C_5075, e8C_5143]
def e8Kt_4261 : Fin 10 → Fin 10 → ℕ := ![e8K_5465, e8K_4262, e8K_2983, e8K_2718, e8K_4275, e8K_4879, e8K_4258, e8K_4707, e8K_5075, e8K_5143]
theorem e8ok_4261 : CheckData e8C_4261 e8K_4261 e8P_4261 e8G_4261 e8Ct_4261 e8Kt_4261 e8Q_4261 e8H_4261 := by
  decide +kernel
theorem e8ca_4261 : e8cert.CheckAt ⟨4261, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4261
def e8Ct_4262 : Fin 10 → Mat 10 := ![e8C_4859, e8C_2719, e8C_4265, e8C_4261, e8C_4279, e8C_3253, e8C_5385, e8C_4063, e8C_3540, e8C_5290]
def e8Kt_4262 : Fin 10 → Fin 10 → ℕ := ![e8K_4859, e8K_2719, e8K_4265, e8K_4261, e8K_4279, e8K_3253, e8K_5385, e8K_4063, e8K_3540, e8K_5290]
theorem e8ok_4262 : CheckData e8C_4262 e8K_4262 e8P_4262 e8G_4262 e8Ct_4262 e8Kt_4262 e8Q_4262 e8H_4262 := by
  decide +kernel
theorem e8ca_4262 : e8cert.CheckAt ⟨4262, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4262
def e8Ct_4263 : Fin 10 → Mat 10 := ![e8C_5200, e8C_4063, e8C_5198, e8C_4264, e8C_3702, e8C_5250, e8C_4033, e8C_2719, e8C_4070, e8C_4597]
def e8Kt_4263 : Fin 10 → Fin 10 → ℕ := ![e8K_5200, e8K_4063, e8K_5198, e8K_4264, e8K_3702, e8K_5250, e8K_4033, e8K_2719, e8K_4070, e8K_4597]
theorem e8ok_4263 : CheckData e8C_4263 e8K_4263 e8P_4263 e8G_4263 e8Ct_4263 e8Kt_4263 e8Q_4263 e8H_4263 := by
  decide +kernel
theorem e8ca_4263 : e8cert.CheckAt ⟨4263, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4263
def e8Ct_4264 : Fin 10 → Mat 10 := ![e8C_5122, e8C_4706, e8C_4241, e8C_2720, e8C_3593, e8C_4797, e8C_4240, e8C_4263, e8C_5017, e8C_4596]
def e8Kt_4264 : Fin 10 → Fin 10 → ℕ := ![e8K_5122, e8K_4706, e8K_4241, e8K_2720, e8K_3593, e8K_4797, e8K_4240, e8K_4263, e8K_5017, e8K_4596]
theorem e8ok_4264 : CheckData e8C_4264 e8K_4264 e8P_4264 e8G_4264 e8Ct_4264 e8Kt_4264 e8Q_4264 e8H_4264 := by
  decide +kernel
theorem e8ca_4264 : e8cert.CheckAt ⟨4264, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4264
def e8Ct_4265 : Fin 10 → Mat 10 := ![e8C_5438, e8C_2721, e8C_2985, e8C_4262, e8C_4180, e8C_4659, e8C_4528, e8C_5426, e8C_4661, e8C_4293]
def e8Kt_4265 : Fin 10 → Fin 10 → ℕ := ![e8K_5438, e8K_2721, e8K_2985, e8K_4262, e8K_4180, e8K_4659, e8K_4528, e8K_5426, e8K_4661, e8K_4293]
theorem e8ok_4265 : CheckData e8C_4265 e8K_4265 e8P_4265 e8G_4265 e8Ct_4265 e8Kt_4265 e8Q_4265 e8H_4265 := by
  decide +kernel
theorem e8ca_4265 : e8cert.CheckAt ⟨4265, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4265
def e8Ct_4266 : Fin 10 → Mat 10 := ![e8C_2722, e8C_4223, e8C_4219, e8C_5017, e8C_4206, e8C_3808, e8C_4221, e8C_4231, e8C_5135, e8C_3617]
def e8Kt_4266 : Fin 10 → Fin 10 → ℕ := ![e8K_2722, e8K_4223, e8K_4219, e8K_5017, e8K_4206, e8K_3808, e8K_4221, e8K_4231, e8K_5135, e8K_3617]
theorem e8ok_4266 : CheckData e8C_4266 e8K_4266 e8P_4266 e8G_4266 e8Ct_4266 e8Kt_4266 e8Q_4266 e8H_4266 := by
  decide +kernel
theorem e8ca_4266 : e8cert.CheckAt ⟨4266, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4266
def e8Ct_4267 : Fin 10 → Mat 10 := ![e8C_4223, e8C_2722, e8C_2986, e8C_5455, e8C_4220, e8C_4274, e8C_4222, e8C_4502, e8C_5447, e8C_3624]
def e8Kt_4267 : Fin 10 → Fin 10 → ℕ := ![e8K_4223, e8K_2722, e8K_2986, e8K_5455, e8K_4220, e8K_4274, e8K_4222, e8K_4502, e8K_5447, e8K_3624]
theorem e8ok_4267 : CheckData e8C_4267 e8K_4267 e8P_4267 e8G_4267 e8Ct_4267 e8Kt_4267 e8Q_4267 e8H_4267 := by
  decide +kernel
theorem e8ca_4267 : e8cert.CheckAt ⟨4267, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4267
def e8Ct_4268 : Fin 10 → Mat 10 := ![e8C_4992, e8C_2723, e8C_2987, e8C_3785, e8C_2740, e8C_3575, e8C_4225, e8C_3576, e8C_2725, e8C_3627]
def e8Kt_4268 : Fin 10 → Fin 10 → ℕ := ![e8K_4992, e8K_2723, e8K_2987, e8K_3785, e8K_2740, e8K_3575, e8K_4225, e8K_3576, e8K_2725, e8K_3627]
theorem e8ok_4268 : CheckData e8C_4268 e8K_4268 e8P_4268 e8G_4268 e8Ct_4268 e8Kt_4268 e8Q_4268 e8H_4268 := by
  decide +kernel
theorem e8ca_4268 : e8cert.CheckAt ⟨4268, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4268
def e8Ct_4269 : Fin 10 → Mat 10 := ![e8C_2725, e8C_2724, e8C_4520, e8C_5468, e8C_3857, e8C_4377, e8C_4226, e8C_4375, e8C_4992, e8C_3629]
def e8Kt_4269 : Fin 10 → Fin 10 → ℕ := ![e8K_2725, e8K_2724, e8K_4520, e8K_5468, e8K_3857, e8K_4377, e8K_4226, e8K_4375, e8K_4992, e8K_3629]
theorem e8ok_4269 : CheckData e8C_4269 e8K_4269 e8P_4269 e8G_4269 e8Ct_4269 e8Kt_4269 e8Q_4269 e8H_4269 := by
  decide +kernel
theorem e8ca_4269 : e8cert.CheckAt ⟨4269, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4269
def e8Ct_4270 : Fin 10 → Mat 10 := ![e8C_3660, e8C_4371, e8C_2758, e8C_5033, e8C_2923, e8C_2724, e8C_5104, e8C_4370, e8C_5255, e8C_3541]
def e8Kt_4270 : Fin 10 → Fin 10 → ℕ := ![e8K_3660, e8K_4371, e8K_2758, e8K_5033, e8K_2923, e8K_2724, e8K_5104, e8K_4370, e8K_5255, e8K_3541]
theorem e8ok_4270 : CheckData e8C_4270 e8K_4270 e8P_4270 e8G_4270 e8Ct_4270 e8Kt_4270 e8Q_4270 e8H_4270 := by
  decide +kernel
theorem e8ca_4270 : e8cert.CheckAt ⟨4270, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4270
def e8Ct_4271 : Fin 10 → Mat 10 := ![e8C_5468, e8C_3232, e8C_2894, e8C_2725, e8C_2893, e8C_3784, e8C_4230, e8C_3837, e8C_3785, e8C_3365]
def e8Kt_4271 : Fin 10 → Fin 10 → ℕ := ![e8K_5468, e8K_3232, e8K_2894, e8K_2725, e8K_2893, e8K_3784, e8K_4230, e8K_3837, e8K_3785, e8K_3365]
theorem e8ok_4271 : CheckData e8C_4271 e8K_4271 e8P_4271 e8G_4271 e8Ct_4271 e8Kt_4271 e8Q_4271 e8H_4271 := by
  decide +kernel
theorem e8ca_4271 : e8cert.CheckAt ⟨4271, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4271
def e8Ct_4272 : Fin 10 → Mat 10 := ![e8C_4445, e8C_3663, e8C_2839, e8C_3784, e8C_3452, e8C_2725, e8C_3858, e8C_3630, e8C_3575, e8C_3155]
def e8Kt_4272 : Fin 10 → Fin 10 → ℕ := ![e8K_4445, e8K_3663, e8K_2839, e8K_3784, e8K_3452, e8K_2725, e8K_3858, e8K_3630, e8K_3575, e8K_3155]
theorem e8ok_4272 : CheckData e8C_4272 e8K_4272 e8P_4272 e8G_4272 e8Ct_4272 e8Kt_4272 e8Q_4272 e8H_4272 := by
  decide +kernel
theorem e8ca_4272 : e8cert.CheckAt ⟨4272, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4272
def e8Ct_4273 : Fin 10 → Mat 10 := ![e8C_4375, e8C_2726, e8C_2989, e8C_3630, e8C_2725, e8C_3630, e8C_3631, e8C_2725, e8C_3631, e8C_4375]
def e8Kt_4273 : Fin 10 → Fin 10 → ℕ := ![e8K_4375, e8K_2726, e8K_2989, e8K_3630, e8K_2725, e8K_3630, e8K_3631, e8K_2725, e8K_3631, e8K_4375]
theorem e8ok_4273 : CheckData e8C_4273 e8K_4273 e8P_4273 e8G_4273 e8Ct_4273 e8Kt_4273 e8Q_4273 e8H_4273 := by
  decide +kernel
theorem e8ca_4273 : e8cert.CheckAt ⟨4273, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4273
def e8Ct_4274 : Fin 10 → Mat 10 := ![e8C_5109, e8C_2727, e8C_2990, e8C_4408, e8C_2730, e8C_4650, e8C_2728, e8C_4267, e8C_4249, e8C_3638]
def e8Kt_4274 : Fin 10 → Fin 10 → ℕ := ![e8K_5109, e8K_2727, e8K_2990, e8K_4408, e8K_2730, e8K_4650, e8K_2728, e8K_4267, e8K_4249, e8K_3638]
theorem e8ok_4274 : CheckData e8C_4274 e8K_4274 e8P_4274 e8G_4274 e8Ct_4274 e8Kt_4274 e8Q_4274 e8H_4274 := by
  decide +kernel
theorem e8ca_4274 : e8cert.CheckAt ⟨4274, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4274
def e8Ct_4275 : Fin 10 → Mat 10 := ![e8C_3272, e8C_4279, e8C_2991, e8C_4735, e8C_5108, e8C_4261, e8C_4147, e8C_4689, e8C_4650, e8C_2728]
def e8Kt_4275 : Fin 10 → Fin 10 → ℕ := ![e8K_3272, e8K_4279, e8K_2991, e8K_4735, e8K_5108, e8K_4261, e8K_4147, e8K_4689, e8K_4650, e8K_2728]
theorem e8ok_4275 : CheckData e8C_4275 e8K_4275 e8P_4275 e8G_4275 e8Ct_4275 e8Kt_4275 e8Q_4275 e8H_4275 := by
  decide +kernel
theorem e8ca_4275 : e8cert.CheckAt ⟨4275, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4275
def e8Ct_4276 : Fin 10 → Mat 10 := ![e8C_4409, e8C_2732, e8C_2992, e8C_3790, e8C_3976, e8C_4239, e8C_2729, e8C_3568, e8C_4280, e8C_3325]
def e8Kt_4276 : Fin 10 → Fin 10 → ℕ := ![e8K_4409, e8K_2732, e8K_2992, e8K_3790, e8K_3976, e8K_4239, e8K_2729, e8K_3568, e8K_4280, e8K_3325]
theorem e8ok_4276 : CheckData e8C_4276 e8K_4276 e8P_4276 e8G_4276 e8Ct_4276 e8Kt_4276 e8Q_4276 e8H_4276 := by
  decide +kernel
theorem e8ca_4276 : e8cert.CheckAt ⟨4276, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4276
def e8Ct_4277 : Fin 10 → Mat 10 := ![e8C_4410, e8C_2733, e8C_2993, e8C_3842, e8C_3794, e8C_4233, e8C_4285, e8C_4278, e8C_2729, e8C_4440]
def e8Kt_4277 : Fin 10 → Fin 10 → ℕ := ![e8K_4410, e8K_2733, e8K_2993, e8K_3842, e8K_3794, e8K_4233, e8K_4285, e8K_4278, e8K_2729, e8K_4440]
theorem e8ok_4277 : CheckData e8C_4277 e8K_4277 e8P_4277 e8G_4277 e8Ct_4277 e8Kt_4277 e8Q_4277 e8H_4277 := by
  decide +kernel
theorem e8ca_4277 : e8cert.CheckAt ⟨4277, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4277
def e8Ct_4278 : Fin 10 → Mat 10 := ![e8C_4411, e8C_2734, e8C_2994, e8C_3861, e8C_3803, e8C_4243, e8C_4220, e8C_2730, e8C_4277, e8C_4446]
def e8Kt_4278 : Fin 10 → Fin 10 → ℕ := ![e8K_4411, e8K_2734, e8K_2994, e8K_3861, e8K_3803, e8K_4243, e8K_4220, e8K_2730, e8K_4277, e8K_4446]
theorem e8ok_4278 : CheckData e8C_4278 e8K_4278 e8P_4278 e8G_4278 e8Ct_4278 e8Kt_4278 e8Q_4278 e8H_4278 := by
  decide +kernel
theorem e8ca_4278 : e8cert.CheckAt ⟨4278, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4278
def e8Ct_4279 : Fin 10 → Mat 10 := ![e8C_3250, e8C_2731, e8C_4180, e8C_3680, e8C_5287, e8C_4262, e8C_5424, e8C_4064, e8C_4326, e8C_4275]
def e8Kt_4279 : Fin 10 → Fin 10 → ℕ := ![e8K_3250, e8K_2731, e8K_4180, e8K_3680, e8K_5287, e8K_4262, e8K_5424, e8K_4064, e8K_4326, e8K_4275]
theorem e8ok_4279 : CheckData e8C_4279 e8K_4279 e8P_4279 e8G_4279 e8Ct_4279 e8Kt_4279 e8Q_4279 e8H_4279 := by
  decide +kernel
theorem e8ca_4279 : e8cert.CheckAt ⟨4279, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4279
def e8Ct_4280 : Fin 10 → Mat 10 := ![e8C_4770, e8C_2735, e8C_2995, e8C_5469, e8C_4285, e8C_4222, e8C_4276, e8C_4412, e8C_5455, e8C_3777]
def e8Kt_4280 : Fin 10 → Fin 10 → ℕ := ![e8K_4770, e8K_2735, e8K_2995, e8K_5469, e8K_4285, e8K_4222, e8K_4276, e8K_4412, e8K_5455, e8K_3777]
theorem e8ok_4280 : CheckData e8C_4280 e8K_4280 e8P_4280 e8G_4280 e8Ct_4280 e8Kt_4280 e8Q_4280 e8H_4280 := by
  decide +kernel
theorem e8ca_4280 : e8cert.CheckAt ⟨4280, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4280
def e8Ct_4281 : Fin 10 → Mat 10 := ![e8C_4984, e8C_2736, e8C_2996, e8C_5439, e8C_4284, e8C_4225, e8C_5114, e8C_5448, e8C_2738, e8C_3781]
def e8Kt_4281 : Fin 10 → Fin 10 → ℕ := ![e8K_4984, e8K_2736, e8K_2996, e8K_5439, e8K_4284, e8K_4225, e8K_5114, e8K_5448, e8K_2738, e8K_3781]
theorem e8ok_4281 : CheckData e8C_4281 e8K_4281 e8P_4281 e8G_4281 e8Ct_4281 e8Kt_4281 e8Q_4281 e8H_4281 := by
  decide +kernel
theorem e8ca_4281 : e8cert.CheckAt ⟨4281, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4281
def e8Ct_4282 : Fin 10 → Mat 10 := ![e8C_2738, e8C_2737, e8C_4521, e8C_5470, e8C_4404, e8C_4399, e8C_4400, e8C_5058, e8C_4984, e8C_3783]
def e8Kt_4282 : Fin 10 → Fin 10 → ℕ := ![e8K_2738, e8K_2737, e8K_4521, e8K_5470, e8K_4404, e8K_4399, e8K_4400, e8K_5058, e8K_4984, e8K_3783]
theorem e8ok_4282 : CheckData e8C_4282 e8K_4282 e8P_4282 e8G_4282 e8Ct_4282 e8Kt_4282 e8Q_4282 e8H_4282 := by
  decide +kernel
theorem e8ca_4282 : e8cert.CheckAt ⟨4282, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4282
def e8Ct_4283 : Fin 10 → Mat 10 := ![e8C_5470, e8C_4151, e8C_2927, e8C_2738, e8C_4162, e8C_4230, e8C_3573, e8C_3571, e8C_5439, e8C_3390]
def e8Kt_4283 : Fin 10 → Fin 10 → ℕ := ![e8K_5470, e8K_4151, e8K_2927, e8K_2738, e8K_4162, e8K_4230, e8K_3573, e8K_3571, e8K_5439, e8K_3390]
theorem e8ok_4283 : CheckData e8C_4283 e8K_4283 e8P_4283 e8G_4283 e8Ct_4283 e8Kt_4283 e8Q_4283 e8H_4283 := by
  decide +kernel
theorem e8ca_4283 : e8cert.CheckAt ⟨4283, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4283
def e8Ct_4284 : Fin 10 → Mat 10 := ![e8C_4431, e8C_2741, e8C_2999, e8C_3834, e8C_3834, e8C_2740, e8C_4281, e8C_4281, e8C_2740, e8C_4431]
def e8Kt_4284 : Fin 10 → Fin 10 → ℕ := ![e8K_4431, e8K_2741, e8K_2999, e8K_3834, e8K_3834, e8K_2740, e8K_4281, e8K_4281, e8K_2740, e8K_4431]
theorem e8ok_4284 : CheckData e8C_4284 e8K_4284 e8P_4284 e8G_4284 e8Ct_4284 e8Kt_4284 e8Q_4284 e8H_4284 := by
  decide +kernel
theorem e8ca_4284 : e8cert.CheckAt ⟨4284, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4284
def e8Ct_4285 : Fin 10 → Mat 10 := ![e8C_5443, e8C_2742, e8C_3000, e8C_5471, e8C_4277, e8C_4220, e8C_4280, e8C_5003, e8C_5444, e8C_3830]
def e8Kt_4285 : Fin 10 → Fin 10 → ℕ := ![e8K_5443, e8K_2742, e8K_3000, e8K_5471, e8K_4277, e8K_4220, e8K_4280, e8K_5003, e8K_5444, e8K_3830]
theorem e8ok_4285 : CheckData e8C_4285 e8K_4285 e8P_4285 e8G_4285 e8Ct_4285 e8Kt_4285 e8Q_4285 e8H_4285 := by
  decide +kernel
theorem e8ca_4285 : e8cert.CheckAt ⟨4285, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4285
def e8Ct_4286 : Fin 10 → Mat 10 := ![e8C_2744, e8C_4254, e8C_5242, e8C_3310, e8C_4121, e8C_4858, e8C_5472, e8C_5473, e8C_5474, e8C_5475]
def e8Kt_4286 : Fin 10 → Fin 10 → ℕ := ![e8K_2744, e8K_4254, e8K_5242, e8K_3310, e8K_4121, e8K_4858, e8K_5472, e8K_5473, e8K_5474, e8K_5475]
theorem e8ok_4286 : CheckData e8C_4286 e8K_4286 e8P_4286 e8G_4286 e8Ct_4286 e8Kt_4286 e8Q_4286 e8H_4286 := by
  decide +kernel
theorem e8ca_4286 : e8cert.CheckAt ⟨4286, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4286
def e8Ct_4287 : Fin 10 → Mat 10 := ![e8C_5472, e8C_2755, e8C_4522, e8C_4128, e8C_2745, e8C_5422, e8C_2744, e8C_4632, e8C_4638, e8C_3090]
def e8Kt_4287 : Fin 10 → Fin 10 → ℕ := ![e8K_5472, e8K_2755, e8K_4522, e8K_4128, e8K_2745, e8K_5422, e8K_2744, e8K_4632, e8K_4638, e8K_3090]
theorem e8ok_4287 : CheckData e8C_4287 e8K_4287 e8P_4287 e8G_4287 e8Ct_4287 e8Kt_4287 e8Q_4287 e8H_4287 := by
  decide +kernel
theorem e8ca_4287 : e8cert.CheckAt ⟨4287, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4287
def e8Ct_4288 : Fin 10 → Mat 10 := ![e8C_5473, e8C_2756, e8C_4523, e8C_4092, e8C_2746, e8C_4088, e8C_4648, e8C_2744, e8C_4652, e8C_3101]
def e8Kt_4288 : Fin 10 → Fin 10 → ℕ := ![e8K_5473, e8K_2756, e8K_4523, e8K_4092, e8K_2746, e8K_4088, e8K_4648, e8K_2744, e8K_4652, e8K_3101]
theorem e8ok_4288 : CheckData e8C_4288 e8K_4288 e8P_4288 e8G_4288 e8Ct_4288 e8Kt_4288 e8Q_4288 e8H_4288 := by
  decide +kernel
theorem e8ca_4288 : e8cert.CheckAt ⟨4288, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4288
def e8Ct_4289 : Fin 10 → Mat 10 := ![e8C_5474, e8C_2757, e8C_4524, e8C_4111, e8C_2747, e8C_4107, e8C_4638, e8C_4664, e8C_2744, e8C_3108]
def e8Kt_4289 : Fin 10 → Fin 10 → ℕ := ![e8K_5474, e8K_2757, e8K_4524, e8K_4111, e8K_2747, e8K_4107, e8K_4638, e8K_4664, e8K_2744, e8K_3108]
theorem e8ok_4289 : CheckData e8C_4289 e8K_4289 e8P_4289 e8G_4289 e8Ct_4289 e8Kt_4289 e8Q_4289 e8H_4289 := by
  decide +kernel
theorem e8ca_4289 : e8cert.CheckAt ⟨4289, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4289
def e8Ct_4290 : Fin 10 → Mat 10 := ![e8C_4707, e8C_2758, e8C_4525, e8C_4067, e8C_2748, e8C_4063, e8C_5422, e8C_4706, e8C_4773, e8C_3193]
def e8Kt_4290 : Fin 10 → Fin 10 → ℕ := ![e8K_4707, e8K_2758, e8K_4525, e8K_4067, e8K_2748, e8K_4063, e8K_5422, e8K_4706, e8K_4773, e8K_3193]
theorem e8ok_4290 : CheckData e8C_4290 e8K_4290 e8P_4290 e8G_4290 e8Ct_4290 e8Kt_4290 e8Q_4290 e8H_4290 := by
  decide +kernel
theorem e8ca_4290 : e8cert.CheckAt ⟨4290, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4290
def e8Ct_4291 : Fin 10 → Mat 10 := ![e8C_4826, e8C_4293, e8C_3006, e8C_4292, e8C_4308, e8C_4819, e8C_2759, e8C_4705, e8C_4800, e8C_5476]
def e8Kt_4291 : Fin 10 → Fin 10 → ℕ := ![e8K_4826, e8K_4293, e8K_3006, e8K_4292, e8K_4308, e8K_4819, e8K_2759, e8K_4705, e8K_4800, e8K_5476]
theorem e8ok_4291 : CheckData e8C_4291 e8K_4291 e8P_4291 e8G_4291 e8Ct_4291 e8Kt_4291 e8Q_4291 e8H_4291 := by
  decide +kernel
theorem e8ca_4291 : e8cert.CheckAt ⟨4291, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4291
def e8Ct_4292 : Fin 10 → Mat 10 := ![e8C_4966, e8C_5389, e8C_2921, e8C_2760, e8C_4077, e8C_5344, e8C_4291, e8C_4938, e8C_4961, e8C_4936]
def e8Kt_4292 : Fin 10 → Fin 10 → ℕ := ![e8K_4966, e8K_5389, e8K_2921, e8K_2760, e8K_4077, e8K_5344, e8K_4291, e8K_4938, e8K_4961, e8K_4936]
theorem e8ok_4292 : CheckData e8C_4292 e8K_4292 e8P_4292 e8G_4292 e8Ct_4292 e8Kt_4292 e8Q_4292 e8H_4292 := by
  decide +kernel
theorem e8ca_4292 : e8cert.CheckAt ⟨4292, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4292
def e8Ct_4293 : Fin 10 → Mat 10 := ![e8C_5278, e8C_2761, e8C_4265, e8C_5389, e8C_4309, e8C_4879, e8C_4291, e8C_5143, e8C_4880, e8C_5290]
def e8Kt_4293 : Fin 10 → Fin 10 → ℕ := ![e8K_5278, e8K_2761, e8K_4265, e8K_5389, e8K_4309, e8K_4879, e8K_4291, e8K_5143, e8K_4880, e8K_5290]
theorem e8ok_4293 : CheckData e8C_4293 e8K_4293 e8P_4293 e8G_4293 e8Ct_4293 e8Kt_4293 e8Q_4293 e8H_4293 := by
  decide +kernel
theorem e8ca_4293 : e8cert.CheckAt ⟨4293, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4293
def e8Ct_4294 : Fin 10 → Mat 10 := ![e8C_4816, e8C_4295, e8C_3007, e8C_3966, e8C_4814, e8C_2762, e8C_4785, e8C_2769, e8C_4807, e8C_5477]
def e8Kt_4294 : Fin 10 → Fin 10 → ℕ := ![e8K_4816, e8K_4295, e8K_3007, e8K_3966, e8K_4814, e8K_2762, e8K_4785, e8K_2769, e8K_4807, e8K_5477]
theorem e8ok_4294 : CheckData e8C_4294 e8K_4294 e8P_4294 e8G_4294 e8Ct_4294 e8Kt_4294 e8Q_4294 e8H_4294 := by
  decide +kernel
theorem e8ca_4294 : e8cert.CheckAt ⟨4294, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4294
def e8Ct_4295 : Fin 10 → Mat 10 := ![e8C_5276, e8C_2763, e8C_4216, e8C_5346, e8C_3270, e8C_4294, e8C_3902, e8C_2771, e8C_4899, e8C_3917]
def e8Kt_4295 : Fin 10 → Fin 10 → ℕ := ![e8K_5276, e8K_2763, e8K_4216, e8K_5346, e8K_3270, e8K_4294, e8K_3902, e8K_2771, e8K_4899, e8K_3917]
theorem e8ok_4295 : CheckData e8C_4295 e8K_4295 e8P_4295 e8G_4295 e8Ct_4295 e8Kt_4295 e8Q_4295 e8H_4295 := by
  decide +kernel
theorem e8ca_4295 : e8cert.CheckAt ⟨4295, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4295
def e8Ct_4296 : Fin 10 → Mat 10 := ![e8C_4835, e8C_4297, e8C_3008, e8C_3969, e8C_4833, e8C_2764, e8C_4712, e8C_4826, e8C_2769, e8C_5478]
def e8Kt_4296 : Fin 10 → Fin 10 → ℕ := ![e8K_4835, e8K_4297, e8K_3008, e8K_3969, e8K_4833, e8K_2764, e8K_4712, e8K_4826, e8K_2769, e8K_5478]
theorem e8ok_4296 : CheckData e8C_4296 e8K_4296 e8P_4296 e8G_4296 e8Ct_4296 e8Kt_4296 e8Q_4296 e8H_4296 := by
  decide +kernel
theorem e8ca_4296 : e8cert.CheckAt ⟨4296, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4296
def e8Ct_4297 : Fin 10 → Mat 10 := ![e8C_5282, e8C_2765, e8C_4217, e8C_5347, e8C_5479, e8C_4296, e8C_5149, e8C_5278, e8C_2771, e8C_5418]
def e8Kt_4297 : Fin 10 → Fin 10 → ℕ := ![e8K_5282, e8K_2765, e8K_4217, e8K_5347, e8K_5479, e8K_4296, e8K_5149, e8K_5278, e8K_2771, e8K_5418]
theorem e8ok_4297 : CheckData e8C_4297 e8K_4297 e8P_4297 e8G_4297 e8Ct_4297 e8Kt_4297 e8Q_4297 e8H_4297 := by
  decide +kernel
theorem e8ca_4297 : e8cert.CheckAt ⟨4297, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4297
def e8Ct_4298 : Fin 10 → Mat 10 := ![e8C_2769, e8C_4300, e8C_3009, e8C_3971, e8C_4629, e8C_2766, e8C_4100, e8C_4816, e8C_4835, e8C_5480]
def e8Kt_4298 : Fin 10 → Fin 10 → ℕ := ![e8K_2769, e8K_4300, e8K_3009, e8K_3971, e8K_4629, e8K_2766, e8K_4100, e8K_4816, e8K_4835, e8K_5480]
theorem e8ok_4298 : CheckData e8C_4298 e8K_4298 e8P_4298 e8G_4298 e8Ct_4298 e8Kt_4298 e8Q_4298 e8H_4298 := by
  decide +kernel
theorem e8ca_4298 : e8cert.CheckAt ⟨4298, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4298
def e8Ct_4299 : Fin 10 → Mat 10 := ![e8C_4014, e8C_2768, e8C_4526, e8C_3971, e8C_4629, e8C_5481, e8C_4101, e8C_4815, e8C_4834, e8C_2766]
def e8Kt_4299 : Fin 10 → Fin 10 → ℕ := ![e8K_4014, e8K_2768, e8K_4526, e8K_3971, e8K_4629, e8K_5481, e8K_4101, e8K_4815, e8K_4834, e8K_2766]
theorem e8ok_4299 : CheckData e8C_4299 e8K_4299 e8P_4299 e8G_4299 e8Ct_4299 e8Kt_4299 e8Q_4299 e8H_4299 := by
  decide +kernel
theorem e8ca_4299 : e8cert.CheckAt ⟨4299, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4299

theorem e8chunk85 : ∀ (i : ℕ) (h : i < 5739), 4250 ≤ i → i < 4300 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4250, e8ca_4251, e8ca_4252, e8ca_4253, e8ca_4254, e8ca_4255, e8ca_4256, e8ca_4257, e8ca_4258, e8ca_4259, e8ca_4260, e8ca_4261, e8ca_4262, e8ca_4263, e8ca_4264, e8ca_4265, e8ca_4266, e8ca_4267, e8ca_4268, e8ca_4269, e8ca_4270, e8ca_4271, e8ca_4272, e8ca_4273, e8ca_4274, e8ca_4275, e8ca_4276, e8ca_4277, e8ca_4278, e8ca_4279, e8ca_4280, e8ca_4281, e8ca_4282, e8ca_4283, e8ca_4284, e8ca_4285, e8ca_4286, e8ca_4287, e8ca_4288, e8ca_4289, e8ca_4290, e8ca_4291, e8ca_4292, e8ca_4293, e8ca_4294, e8ca_4295, e8ca_4296, e8ca_4297, e8ca_4298, e8ca_4299]

end QuiverMutation.COQ3
