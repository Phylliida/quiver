import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 5250–5299 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_5250 : Fin 10 → Mat 10 := ![e8C_5401, e8C_4048, e8C_4605, e8C_4797, e8C_4971, e8C_5228, e8C_5229, e8C_3745, e8C_4051, e8C_4263]
def e8Kt_5250 : Fin 10 → Fin 10 → ℕ := ![e8K_5401, e8K_4048, e8K_4605, e8K_4797, e8K_4971, e8K_5228, e8K_5229, e8K_3745, e8K_4051, e8K_4263]
theorem e8ok_5250 : CheckData e8C_5250 e8K_5250 e8P_5250 e8G_5250 e8Ct_5250 e8Kt_5250 e8Q_5250 e8H_5250 := by
  decide +kernel
theorem e8ca_5250 : e8cert.CheckAt ⟨5250, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5250
def e8Ct_5251 : Fin 10 → Mat 10 := ![e8C_5107, e8C_4205, e8C_4206, e8C_5268, e8C_4967, e8C_4184, e8C_5198, e8C_5225, e8C_3746, e8C_4223]
def e8Kt_5251 : Fin 10 → Fin 10 → ℕ := ![e8K_5107, e8K_4205, e8K_4206, e8K_5268, e8K_4967, e8K_4184, e8K_5198, e8K_5225, e8K_3746, e8K_4223]
theorem e8ok_5251 : CheckData e8C_5251 e8K_5251 e8P_5251 e8G_5251 e8Ct_5251 e8Kt_5251 e8Q_5251 e8H_5251 := by
  decide +kernel
theorem e8ca_5251 : e8cert.CheckAt ⟨5251, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5251
def e8Ct_5252 : Fin 10 → Mat 10 := ![e8C_5468, e8C_4604, e8C_3785, e8C_4098, e8C_4992, e8C_4454, e8C_5029, e8C_5230, e8C_3752, e8C_3787]
def e8Kt_5252 : Fin 10 → Fin 10 → ℕ := ![e8K_5468, e8K_4604, e8K_3785, e8K_4098, e8K_4992, e8K_4454, e8K_5029, e8K_5230, e8K_3752, e8K_3787]
theorem e8ok_5252 : CheckData e8C_5252 e8K_5252 e8P_5252 e8G_5252 e8Ct_5252 e8Kt_5252 e8Q_5252 e8H_5252 := by
  decide +kernel
theorem e8ca_5252 : e8cert.CheckAt ⟨5252, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5252
def e8Ct_5253 : Fin 10 → Mat 10 := ![e8C_5004, e8C_4174, e8C_5155, e8C_5156, e8C_3759, e8C_5437, e8C_4414, e8C_4488, e8C_3761, e8C_5018]
def e8Kt_5253 : Fin 10 → Fin 10 → ℕ := ![e8K_5004, e8K_4174, e8K_5155, e8K_5156, e8K_3759, e8K_5437, e8K_4414, e8K_4488, e8K_3761, e8K_5018]
theorem e8ok_5253 : CheckData e8C_5253 e8K_5253 e8P_5253 e8G_5253 e8Ct_5253 e8Kt_5253 e8Q_5253 e8H_5253 := by
  decide +kernel
theorem e8ca_5253 : e8cert.CheckAt ⟨5253, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5253
def e8Ct_5254 : Fin 10 → Mat 10 := ![e8C_3929, e8C_3761, e8C_3873, e8C_5111, e8C_3760, e8C_5273, e8C_3928, e8C_4783, e8C_4174, e8C_3779]
def e8Kt_5254 : Fin 10 → Fin 10 → ℕ := ![e8K_3929, e8K_3761, e8K_3873, e8K_5111, e8K_3760, e8K_5273, e8K_3928, e8K_4783, e8K_4174, e8K_3779]
theorem e8ok_5254 : CheckData e8C_5254 e8K_5254 e8P_5254 e8G_5254 e8Ct_5254 e8Kt_5254 e8Q_5254 e8H_5254 := by
  decide +kernel
theorem e8ca_5254 : e8cert.CheckAt ⟨5254, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5254
def e8Ct_5255 : Fin 10 → Mat 10 := ![e8C_5161, e8C_5345, e8C_3838, e8C_3839, e8C_5073, e8C_5131, e8C_5027, e8C_4270, e8C_5136, e8C_3765]
def e8Kt_5255 : Fin 10 → Fin 10 → ℕ := ![e8K_5161, e8K_5345, e8K_3838, e8K_3839, e8K_5073, e8K_5131, e8K_5027, e8K_4270, e8K_5136, e8K_3765]
theorem e8ok_5255 : CheckData e8C_5255 e8K_5255 e8P_5255 e8G_5255 e8Ct_5255 e8Kt_5255 e8Q_5255 e8H_5255 := by
  decide +kernel
theorem e8ca_5255 : e8cert.CheckAt ⟨5255, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5255
def e8Ct_5256 : Fin 10 → Mat 10 := ![e8C_5406, e8C_3766, e8C_4806, e8C_4440, e8C_4410, e8C_5659, e8C_5199, e8C_5257, e8C_3767, e8C_4774]
def e8Kt_5256 : Fin 10 → Fin 10 → ℕ := ![e8K_5406, e8K_3766, e8K_4806, e8K_4440, e8K_4410, e8K_5659, e8K_5199, e8K_5257, e8K_3767, e8K_4774]
theorem e8ok_5256 : CheckData e8C_5256 e8K_5256 e8P_5256 e8G_5256 e8Ct_5256 e8Kt_5256 e8Q_5256 e8H_5256 := by
  decide +kernel
theorem e8ca_5256 : e8cert.CheckAt ⟨5256, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5256
def e8Ct_5257 : Fin 10 → Mat 10 := ![e8C_5596, e8C_3769, e8C_4825, e8C_4446, e8C_4411, e8C_5660, e8C_5513, e8C_3770, e8C_5256, e8C_4777]
def e8Kt_5257 : Fin 10 → Fin 10 → ℕ := ![e8K_5596, e8K_3769, e8K_4825, e8K_4446, e8K_4411, e8K_5660, e8K_5513, e8K_3770, e8K_5256, e8K_4777]
theorem e8ok_5257 : CheckData e8C_5257 e8K_5257 e8P_5257 e8G_5257 e8Ct_5257 e8Kt_5257 e8Q_5257 e8H_5257 := by
  decide +kernel
theorem e8ca_5257 : e8cert.CheckAt ⟨5257, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5257
def e8Ct_5258 : Fin 10 → Mat 10 := ![e8C_4596, e8C_4408, e8C_3778, e8C_4592, e8C_5272, e8C_5109, e8C_4236, e8C_5021, e8C_4241, e8C_4201]
def e8Kt_5258 : Fin 10 → Fin 10 → ℕ := ![e8K_4596, e8K_4408, e8K_3778, e8K_4592, e8K_5272, e8K_5109, e8K_4236, e8K_5021, e8K_4241, e8K_4201]
theorem e8ok_5258 : CheckData e8C_5258 e8K_5258 e8P_5258 e8G_5258 e8Ct_5258 e8Kt_5258 e8Q_5258 e8H_5258 := by
  decide +kernel
theorem e8ca_5258 : e8cert.CheckAt ⟨5258, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5258
def e8Ct_5259 : Fin 10 → Mat 10 := ![e8C_3786, e8C_4432, e8C_3785, e8C_5230, e8C_4230, e8C_4225, e8C_4920, e8C_4192, e8C_5439, e8C_4796]
def e8Kt_5259 : Fin 10 → Fin 10 → ℕ := ![e8K_3786, e8K_4432, e8K_3785, e8K_5230, e8K_4230, e8K_4225, e8K_4920, e8K_4192, e8K_5439, e8K_4796]
theorem e8ok_5259 : CheckData e8C_5259 e8K_5259 e8P_5259 e8G_5259 e8Ct_5259 e8Kt_5259 e8Q_5259 e8H_5259 := by
  decide +kernel
theorem e8ca_5259 : e8cert.CheckAt ⟨5259, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5259
def e8Ct_5260 : Fin 10 → Mat 10 := ![e8C_5439, e8C_5022, e8C_5021, e8C_5134, e8C_4224, e8C_5113, e8C_5016, e8C_4211, e8C_3786, e8C_4241]
def e8Kt_5260 : Fin 10 → Fin 10 → ℕ := ![e8K_5439, e8K_5022, e8K_5021, e8K_5134, e8K_4224, e8K_5113, e8K_5016, e8K_4211, e8K_3786, e8K_4241]
theorem e8ok_5260 : CheckData e8C_5260 e8K_5260 e8P_5260 e8G_5260 e8Ct_5260 e8Kt_5260 e8Q_5260 e8H_5260 := by
  decide +kernel
theorem e8ca_5260 : e8cert.CheckAt ⟨5260, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5260
def e8Ct_5261 : Fin 10 → Mat 10 := ![e8C_3903, e8C_3792, e8C_4175, e8C_4843, e8C_3875, e8C_5118, e8C_5425, e8C_3873, e8C_3902, e8C_4786]
def e8Kt_5261 : Fin 10 → Fin 10 → ℕ := ![e8K_3903, e8K_3792, e8K_4175, e8K_4843, e8K_3875, e8K_5118, e8K_5425, e8K_3873, e8K_3902, e8K_4786]
theorem e8ok_5261 : CheckData e8C_5261 e8K_5261 e8P_5261 e8G_5261 e8Ct_5261 e8Kt_5261 e8Q_5261 e8H_5261 := by
  decide +kernel
theorem e8ca_5261 : e8cert.CheckAt ⟨5261, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5261
def e8Ct_5262 : Fin 10 → Mat 10 := ![e8C_3794, e8C_3793, e8C_3842, e8C_4808, e8C_4787, e8C_4889, e8C_4951, e8C_5265, e8C_3796, e8C_5406]
def e8Kt_5262 : Fin 10 → Fin 10 → ℕ := ![e8K_3794, e8K_3793, e8K_3842, e8K_4808, e8K_4787, e8K_4889, e8K_4951, e8K_5265, e8K_3796, e8K_5406]
theorem e8ok_5262 : CheckData e8C_5262 e8K_5262 e8P_5262 e8G_5262 e8Ct_5262 e8Kt_5262 e8Q_5262 e8H_5262 := by
  decide +kernel
theorem e8ca_5262 : e8cert.CheckAt ⟨5262, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5262
def e8Ct_5263 : Fin 10 → Mat 10 := ![e8C_4951, e8C_3795, e8C_5443, e8C_4950, e8C_5388, e8C_5121, e8C_3794, e8C_5267, e8C_4159, e8C_5425]
def e8Kt_5263 : Fin 10 → Fin 10 → ℕ := ![e8K_4951, e8K_3795, e8K_5443, e8K_4950, e8K_5388, e8K_5121, e8K_3794, e8K_5267, e8K_4159, e8K_5425]
theorem e8ok_5263 : CheckData e8C_5263 e8K_5263 e8P_5263 e8G_5263 e8Ct_5263 e8Kt_5263 e8Q_5263 e8H_5263 := by
  decide +kernel
theorem e8ca_5263 : e8cert.CheckAt ⟨5263, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5263
def e8Ct_5264 : Fin 10 → Mat 10 := ![e8C_4557, e8C_4944, e8C_3801, e8C_5061, e8C_5024, e8C_5122, e8C_4204, e8C_4982, e8C_4240, e8C_4236]
def e8Kt_5264 : Fin 10 → Fin 10 → ℕ := ![e8K_4557, e8K_4944, e8K_3801, e8K_5061, e8K_5024, e8K_5122, e8K_4204, e8K_4982, e8K_4240, e8K_4236]
theorem e8ok_5264 : CheckData e8C_5264 e8K_5264 e8P_5264 e8G_5264 e8Ct_5264 e8Kt_5264 e8Q_5264 e8H_5264 := by
  decide +kernel
theorem e8ca_5264 : e8cert.CheckAt ⟨5264, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5264
def e8Ct_5265 : Fin 10 → Mat 10 := ![e8C_3803, e8C_3802, e8C_3861, e8C_4827, e8C_4790, e8C_5648, e8C_5489, e8C_3805, e8C_5262, e8C_5596]
def e8Kt_5265 : Fin 10 → Fin 10 → ℕ := ![e8K_3803, e8K_3802, e8K_3861, e8K_4827, e8K_4790, e8K_5648, e8K_5489, e8K_3805, e8K_5262, e8K_5596]
theorem e8ok_5265 : CheckData e8C_5265 e8K_5265 e8P_5265 e8G_5265 e8Ct_5265 e8Kt_5265 e8Q_5265 e8H_5265 := by
  decide +kernel
theorem e8ca_5265 : e8cert.CheckAt ⟨5265, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5265
def e8Ct_5266 : Fin 10 → Mat 10 := ![e8C_3804, e8C_5489, e8C_3851, e8C_3929, e8C_4068, e8C_5235, e8C_3802, e8C_5244, e8C_4955, e8C_5165]
def e8Kt_5266 : Fin 10 → Fin 10 → ℕ := ![e8K_3804, e8K_5489, e8K_3851, e8K_3929, e8K_4068, e8K_5235, e8K_3802, e8K_5244, e8K_4955, e8K_5165]
theorem e8ok_5266 : CheckData e8C_5266 e8K_5266 e8P_5266 e8G_5266 e8Ct_5266 e8Kt_5266 e8Q_5266 e8H_5266 := by
  decide +kernel
theorem e8ca_5266 : e8cert.CheckAt ⟨5266, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5266
def e8Ct_5267 : Fin 10 → Mat 10 := ![e8C_5489, e8C_3804, e8C_4205, e8C_5108, e8C_5555, e8C_5127, e8C_3803, e8C_5107, e8C_5263, e8C_5287]
def e8Kt_5267 : Fin 10 → Fin 10 → ℕ := ![e8K_5489, e8K_3804, e8K_4205, e8K_5108, e8K_5555, e8K_5127, e8K_3803, e8K_5107, e8K_5263, e8K_5287]
theorem e8ok_5267 : CheckData e8C_5267 e8K_5267 e8P_5267 e8G_5267 e8Ct_5267 e8Kt_5267 e8Q_5267 e8H_5267 := by
  decide +kernel
theorem e8ca_5267 : e8cert.CheckAt ⟨5267, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5267
def e8Ct_5268 : Fin 10 → Mat 10 := ![e8C_5068, e8C_5251, e8C_3809, e8C_3808, e8C_5018, e8C_5134, e8C_5155, e8C_5113, e8C_3816, e8C_3824]
def e8Kt_5268 : Fin 10 → Fin 10 → ℕ := ![e8K_5068, e8K_5251, e8K_3809, e8K_3808, e8K_5018, e8K_5134, e8K_5155, e8K_5113, e8K_3816, e8K_3824]
theorem e8ok_5268 : CheckData e8C_5268 e8K_5268 e8P_5268 e8G_5268 e8Ct_5268 e8Kt_5268 e8Q_5268 e8H_5268 := by
  decide +kernel
theorem e8ca_5268 : e8cert.CheckAt ⟨5268, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5268
def e8Ct_5269 : Fin 10 → Mat 10 := ![e8C_5167, e8C_3825, e8C_4798, e8C_4431, e8C_4431, e8C_3826, e8C_4202, e8C_4202, e8C_3826, e8C_4798]
def e8Kt_5269 : Fin 10 → Fin 10 → ℕ := ![e8K_5167, e8K_3825, e8K_4798, e8K_4431, e8K_4431, e8K_3826, e8K_4202, e8K_4202, e8K_3826, e8K_4798]
theorem e8ok_5269 : CheckData e8C_5269 e8K_5269 e8P_5269 e8G_5269 e8Ct_5269 e8Kt_5269 e8Q_5269 e8H_5269 := by
  decide +kernel
theorem e8ca_5269 : e8cert.CheckAt ⟨5269, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5269
def e8Ct_5270 : Fin 10 → Mat 10 := ![e8C_3828, e8C_3941, e8C_4250, e8C_4013, e8C_5341, e8C_4035, e8C_3942, e8C_5155, e8C_5327, e8C_5134]
def e8Kt_5270 : Fin 10 → Fin 10 → ℕ := ![e8K_3828, e8K_3941, e8K_4250, e8K_4013, e8K_5341, e8K_4035, e8K_3942, e8K_5155, e8K_5327, e8K_5134]
theorem e8ok_5270 : CheckData e8C_5270 e8K_5270 e8P_5270 e8G_5270 e8Ct_5270 e8Kt_5270 e8Q_5270 e8H_5270 := by
  decide +kernel
theorem e8ca_5270 : e8cert.CheckAt ⟨5270, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5270
def e8Ct_5271 : Fin 10 → Mat 10 := ![e8C_3830, e8C_3829, e8C_5443, e8C_5490, e8C_4951, e8C_5246, e8C_4548, e8C_4314, e8C_4310, e8C_4049]
def e8Kt_5271 : Fin 10 → Fin 10 → ℕ := ![e8K_3830, e8K_3829, e8K_5443, e8K_5490, e8K_4951, e8K_5246, e8K_4548, e8K_4314, e8K_4310, e8K_4049]
theorem e8ok_5271 : CheckData e8C_5271 e8K_5271 e8P_5271 e8G_5271 e8Ct_5271 e8Kt_5271 e8Q_5271 e8H_5271 := by
  decide +kernel
theorem e8ca_5271 : e8cert.CheckAt ⟨5271, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5271
def e8Ct_5272 : Fin 10 → Mat 10 := ![e8C_5441, e8C_4662, e8C_3831, e8C_4574, e8C_4232, e8C_4214, e8C_5258, e8C_4990, e8C_4212, e8C_4207]
def e8Kt_5272 : Fin 10 → Fin 10 → ℕ := ![e8K_5441, e8K_4662, e8K_3831, e8K_4574, e8K_4232, e8K_4214, e8K_5258, e8K_4990, e8K_4212, e8K_4207]
theorem e8ok_5272 : CheckData e8C_5272 e8K_5272 e8P_5272 e8G_5272 e8Ct_5272 e8Kt_5272 e8Q_5272 e8H_5272 := by
  decide +kernel
theorem e8ca_5272 : e8cert.CheckAt ⟨5272, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5272
def e8Ct_5273 : Fin 10 → Mat 10 := ![e8C_4176, e8C_3832, e8C_4177, e8C_4844, e8C_3874, e8C_4309, e8C_5254, e8C_4970, e8C_4880, e8C_4801]
def e8Kt_5273 : Fin 10 → Fin 10 → ℕ := ![e8K_4176, e8K_3832, e8K_4177, e8K_4844, e8K_3874, e8K_4309, e8K_5254, e8K_4970, e8K_4880, e8K_4801]
theorem e8ok_5273 : CheckData e8C_5273 e8K_5273 e8P_5273 e8G_5273 e8Ct_5273 e8Kt_5273 e8Q_5273 e8H_5273 := by
  decide +kernel
theorem e8ca_5273 : e8cert.CheckAt ⟨5273, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5273
def e8Ct_5274 : Fin 10 → Mat 10 := ![e8C_3841, e8C_4898, e8C_4194, e8C_4086, e8C_5153, e8C_5277, e8C_4097, e8C_5341, e8C_5044, e8C_5185]
def e8Kt_5274 : Fin 10 → Fin 10 → ℕ := ![e8K_3841, e8K_4898, e8K_4194, e8K_4086, e8K_5153, e8K_5277, e8K_4097, e8K_5341, e8K_5044, e8K_5185]
theorem e8ok_5274 : CheckData e8C_5274 e8K_5274 e8P_5274 e8G_5274 e8Ct_5274 e8Kt_5274 e8Q_5274 e8H_5274 := by
  decide +kernel
theorem e8ca_5274 : e8cert.CheckAt ⟨5274, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5274
def e8Ct_5275 : Fin 10 → Mat 10 := ![e8C_5152, e8C_3845, e8C_4178, e8C_4845, e8C_5247, e8C_5280, e8C_5276, e8C_3874, e8C_4899, e8C_4811]
def e8Kt_5275 : Fin 10 → Fin 10 → ℕ := ![e8K_5152, e8K_3845, e8K_4178, e8K_4845, e8K_5247, e8K_5280, e8K_5276, e8K_3874, e8K_4899, e8K_4811]
theorem e8ok_5275 : CheckData e8C_5275 e8K_5275 e8P_5275 e8G_5275 e8Ct_5275 e8Kt_5275 e8Q_5275 e8H_5275 := by
  decide +kernel
theorem e8ca_5275 : e8cert.CheckAt ⟨5275, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5275
def e8Ct_5276 : Fin 10 → Mat 10 := ![e8C_5158, e8C_3849, e8C_4179, e8C_4847, e8C_5557, e8C_4300, e8C_3875, e8C_5275, e8C_4295, e8C_4816]
def e8Kt_5276 : Fin 10 → Fin 10 → ℕ := ![e8K_5158, e8K_3849, e8K_4179, e8K_4847, e8K_5557, e8K_4300, e8K_3875, e8K_5275, e8K_4295, e8K_4816]
theorem e8ok_5276 : CheckData e8C_5276 e8K_5276 e8P_5276 e8G_5276 e8Ct_5276 e8Kt_5276 e8Q_5276 e8H_5276 := by
  decide +kernel
theorem e8ca_5276 : e8cert.CheckAt ⟨5276, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5276
def e8Ct_5277 : Fin 10 → Mat 10 := ![e8C_3860, e8C_5655, e8C_4195, e8C_4105, e8C_5172, e8C_4116, e8C_5274, e8C_5393, e8C_5047, e8C_5209]
def e8Kt_5277 : Fin 10 → Fin 10 → ℕ := ![e8K_3860, e8K_5655, e8K_4195, e8K_4105, e8K_5172, e8K_4116, e8K_5274, e8K_5393, e8K_5047, e8K_5209]
theorem e8ok_5277 : CheckData e8C_5277 e8K_5277 e8P_5277 e8G_5277 e8Ct_5277 e8Kt_5277 e8Q_5277 e8H_5277 := by
  decide +kernel
theorem e8ca_5277 : e8cert.CheckAt ⟨5277, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5277
def e8Ct_5278 : Fin 10 → Mat 10 := ![e8C_5655, e8C_3860, e8C_5438, e8C_5638, e8C_5280, e8C_4297, e8C_4899, e8C_4293, e8C_4897, e8C_4826]
def e8Kt_5278 : Fin 10 → Fin 10 → ℕ := ![e8K_5655, e8K_3860, e8K_5438, e8K_5638, e8K_5280, e8K_4297, e8K_4899, e8K_4293, e8K_4897, e8K_4826]
theorem e8ok_5278 : CheckData e8C_5278 e8K_5278 e8P_5278 e8G_5278 e8Ct_5278 e8Kt_5278 e8Q_5278 e8H_5278 := by
  decide +kernel
theorem e8ca_5278 : e8cert.CheckAt ⟨5278, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5278
def e8Ct_5279 : Fin 10 → Mat 10 := ![e8C_5648, e8C_3862, e8C_5456, e8C_4259, e8C_5241, e8C_5281, e8C_4900, e8C_4260, e8C_3861, e8C_4897]
def e8Kt_5279 : Fin 10 → Fin 10 → ℕ := ![e8K_5648, e8K_3862, e8K_5456, e8K_4259, e8K_5241, e8K_5281, e8K_4900, e8K_4260, e8K_3861, e8K_4897]
theorem e8ok_5279 : CheckData e8C_5279 e8K_5279 e8P_5279 e8G_5279 e8Ct_5279 e8Kt_5279 e8Q_5279 e8H_5279 := by
  decide +kernel
theorem e8ca_5279 : e8cert.CheckAt ⟨5279, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5279
def e8Ct_5280 : Fin 10 → Mat 10 := ![e8C_5171, e8C_3864, e8C_4181, e8C_4850, e8C_5561, e8C_5282, e8C_5275, e8C_3877, e8C_5278, e8C_4830]
def e8Kt_5280 : Fin 10 → Fin 10 → ℕ := ![e8K_5171, e8K_3864, e8K_4181, e8K_4850, e8K_5561, e8K_5282, e8K_5275, e8K_3877, e8K_5278, e8K_4830]
theorem e8ok_5280 : CheckData e8C_5280 e8K_5280 e8P_5280 e8G_5280 e8Ct_5280 e8Kt_5280 e8Q_5280 e8H_5280 := by
  decide +kernel
theorem e8ca_5280 : e8cert.CheckAt ⟨5280, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5280
def e8Ct_5281 : Fin 10 → Mat 10 := ![e8C_5128, e8C_3866, e8C_4244, e8C_4252, e8C_5562, e8C_4253, e8C_4139, e8C_5279, e8C_3865, e8C_5479]
def e8Kt_5281 : Fin 10 → Fin 10 → ℕ := ![e8K_5128, e8K_3866, e8K_4244, e8K_4252, e8K_5562, e8K_4253, e8K_4139, e8K_5279, e8K_3865, e8K_5479]
theorem e8ok_5281 : CheckData e8C_5281 e8K_5281 e8P_5281 e8G_5281 e8Ct_5281 e8Kt_5281 e8Q_5281 e8H_5281 := by
  decide +kernel
theorem e8ca_5281 : e8cert.CheckAt ⟨5281, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5281
def e8Ct_5282 : Fin 10 → Mat 10 := ![e8C_5176, e8C_3868, e8C_4182, e8C_4852, e8C_5564, e8C_3878, e8C_4300, e8C_5280, e8C_4297, e8C_4835]
def e8Kt_5282 : Fin 10 → Fin 10 → ℕ := ![e8K_5176, e8K_3868, e8K_4182, e8K_4852, e8K_5564, e8K_3878, e8K_4300, e8K_5280, e8K_4297, e8K_4835]
theorem e8ok_5282 : CheckData e8C_5282 e8K_5282 e8P_5282 e8G_5282 e8Ct_5282 e8Kt_5282 e8Q_5282 e8H_5282 := by
  decide +kernel
theorem e8ca_5282 : e8cert.CheckAt ⟨5282, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5282
def e8Ct_5283 : Fin 10 → Mat 10 := ![e8C_4169, e8C_5055, e8C_4838, e8C_4721, e8C_5700, e8C_5293, e8C_5521, e8C_3872, e8C_5599, e8C_3870]
def e8Kt_5283 : Fin 10 → Fin 10 → ℕ := ![e8K_4169, e8K_5055, e8K_4838, e8K_4721, e8K_5700, e8K_5293, e8K_5521, e8K_3872, e8K_5599, e8K_3870]
theorem e8ok_5283 : CheckData e8C_5283 e8K_5283 e8P_5283 e8G_5283 e8Ct_5283 e8Kt_5283 e8Q_5283 e8H_5283 := by
  decide +kernel
theorem e8ca_5283 : e8cert.CheckAt ⟨5283, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5283
def e8Ct_5284 : Fin 10 → Mat 10 := ![e8C_4171, e8C_5178, e8C_4840, e8C_4738, e8C_5701, e8C_5295, e8C_5605, e8C_5604, e8C_3872, e8C_3871]
def e8Kt_5284 : Fin 10 → Fin 10 → ℕ := ![e8K_4171, e8K_5178, e8K_4840, e8K_4738, e8K_5701, e8K_5295, e8K_5605, e8K_5604, e8K_3872, e8K_3871]
theorem e8ok_5284 : CheckData e8C_5284 e8K_5284 e8P_5284 e8G_5284 e8Ct_5284 e8Kt_5284 e8Q_5284 e8H_5284 := by
  decide +kernel
theorem e8ca_5284 : e8cert.CheckAt ⟨5284, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5284
def e8Ct_5285 : Fin 10 → Mat 10 := ![e8C_4172, e8C_5698, e8C_4841, e8C_5702, e8C_3872, e8C_4896, e8C_5680, e8C_5700, e8C_5701, e8C_5231]
def e8Kt_5285 : Fin 10 → Fin 10 → ℕ := ![e8K_4172, e8K_5698, e8K_4841, e8K_5702, e8K_3872, e8K_4896, e8K_5680, e8K_5700, e8K_5701, e8K_5231]
theorem e8ok_5285 : CheckData e8C_5285 e8K_5285 e8P_5285 e8G_5285 e8Ct_5285 e8Kt_5285 e8Q_5285 e8H_5285 := by
  decide +kernel
theorem e8ca_5285 : e8cert.CheckAt ⟨5285, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5285
def e8Ct_5286 : Fin 10 → Mat 10 := ![e8C_4173, e8C_5488, e8C_4842, e8C_4753, e8C_5680, e8C_5297, e8C_3872, e8C_5175, e8C_5605, e8C_5174]
def e8Kt_5286 : Fin 10 → Fin 10 → ℕ := ![e8K_4173, e8K_5488, e8K_4842, e8K_4753, e8K_5680, e8K_5297, e8K_3872, e8K_5175, e8K_5605, e8K_5174]
theorem e8ok_5286 : CheckData e8C_5286 e8K_5286 e8P_5286 e8G_5286 e8Ct_5286 e8Kt_5286 e8Q_5286 e8H_5286 := by
  decide +kernel
theorem e8ca_5286 : e8cert.CheckAt ⟨5286, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5286
def e8Ct_5287 : Fin 10 → Mat 10 := ![e8C_4176, e8C_5267, e8C_4279, e8C_4791, e8C_4309, e8C_5290, e8C_5174, e8C_4161, e8C_5425, e8C_3873]
def e8Kt_5287 : Fin 10 → Fin 10 → ℕ := ![e8K_4176, e8K_5267, e8K_4279, e8K_4791, e8K_4309, e8K_5290, e8K_5174, e8K_4161, e8K_5425, e8K_3873]
theorem e8ok_5287 : CheckData e8C_5287 e8K_5287 e8P_5287 e8G_5287 e8Ct_5287 e8Kt_5287 e8Q_5287 e8H_5287 := by
  decide +kernel
theorem e8ca_5287 : e8cert.CheckAt ⟨5287, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5287
def e8Ct_5288 : Fin 10 → Mat 10 := ![e8C_3936, e8C_4609, e8C_4846, e8C_4609, e8C_4875, e8C_5248, e8C_5291, e8C_3876, e8C_5247, e8C_3874]
def e8Kt_5288 : Fin 10 → Fin 10 → ℕ := ![e8K_3936, e8K_4609, e8K_4846, e8K_4609, e8K_4875, e8K_5248, e8K_5291, e8K_3876, e8K_5247, e8K_3874]
theorem e8ok_5288 : CheckData e8C_5288 e8K_5288 e8P_5288 e8G_5288 e8Ct_5288 e8Kt_5288 e8Q_5288 e8H_5288 := by
  decide +kernel
theorem e8ca_5288 : e8cert.CheckAt ⟨5288, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5288
def e8Ct_5289 : Fin 10 → Mat 10 := ![e8C_3939, e8C_4613, e8C_4848, e8C_4613, e8C_4877, e8C_5387, e8C_3881, e8C_5557, e8C_3876, e8C_3875]
def e8Kt_5289 : Fin 10 → Fin 10 → ℕ := ![e8K_3939, e8K_4613, e8K_4848, e8K_4613, e8K_4877, e8K_5387, e8K_3881, e8K_5557, e8K_3876, e8K_3875]
theorem e8ok_5289 : CheckData e8C_5289 e8K_5289 e8P_5289 e8G_5289 e8Ct_5289 e8Kt_5289 e8Q_5289 e8H_5289 := by
  decide +kernel
theorem e8ca_5289 : e8cert.CheckAt ⟨5289, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5289
def e8Ct_5290 : Fin 10 → Mat 10 := ![e8C_3941, e8C_5555, e8C_4262, e8C_4602, e8C_4293, e8C_3876, e8C_5297, e8C_4035, e8C_5387, e8C_5287]
def e8Kt_5290 : Fin 10 → Fin 10 → ℕ := ![e8K_3941, e8K_5555, e8K_4262, e8K_4602, e8K_4293, e8K_3876, e8K_5297, e8K_4035, e8K_5387, e8K_5287]
theorem e8ok_5290 : CheckData e8C_5290 e8K_5290 e8P_5290 e8G_5290 e8Ct_5290 e8Kt_5290 e8Q_5290 e8H_5290 := by
  decide +kernel
theorem e8ca_5290 : e8cert.CheckAt ⟨5290, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5290
def e8Ct_5291 : Fin 10 → Mat 10 := ![e8C_3945, e8C_4623, e8C_4851, e8C_4623, e8C_4883, e8C_5559, e8C_3879, e8C_5288, e8C_5561, e8C_3877]
def e8Kt_5291 : Fin 10 → Fin 10 → ℕ := ![e8K_3945, e8K_4623, e8K_4851, e8K_4623, e8K_4883, e8K_5559, e8K_3879, e8K_5288, e8K_5561, e8K_3877]
theorem e8ok_5291 : CheckData e8C_5291 e8K_5291 e8P_5291 e8G_5291 e8Ct_5291 e8Kt_5291 e8Q_5291 e8H_5291 := by
  decide +kernel
theorem e8ca_5291 : e8cert.CheckAt ⟨5291, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5291
def e8Ct_5292 : Fin 10 → Mat 10 := ![e8C_3948, e8C_4627, e8C_4853, e8C_4627, e8C_4885, e8C_5551, e8C_5564, e8C_5294, e8C_3879, e8C_3878]
def e8Kt_5292 : Fin 10 → Fin 10 → ℕ := ![e8K_3948, e8K_4627, e8K_4853, e8K_4627, e8K_4885, e8K_5551, e8K_5564, e8K_5294, e8K_3879, e8K_3878]
theorem e8ok_5292 : CheckData e8C_5292 e8K_5292 e8P_5292 e8G_5292 e8Ct_5292 e8Kt_5292 e8Q_5292 e8H_5292 := by
  decide +kernel
theorem e8ca_5292 : e8cert.CheckAt ⟨5292, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5292
def e8Ct_5293 : Fin 10 → Mat 10 := ![e8C_3950, e8C_5532, e8C_4854, e8C_4587, e8C_5647, e8C_3879, e8C_5547, e8C_3882, e8C_5551, e8C_5283]
def e8Kt_5293 : Fin 10 → Fin 10 → ℕ := ![e8K_3950, e8K_5532, e8K_4854, e8K_4587, e8K_5647, e8K_3879, e8K_5547, e8K_3882, e8K_5551, e8K_5283]
theorem e8ok_5293 : CheckData e8C_5293 e8K_5293 e8P_5293 e8G_5293 e8Ct_5293 e8Kt_5293 e8Q_5293 e8H_5293 := by
  decide +kernel
theorem e8ca_5293 : e8cert.CheckAt ⟨5293, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5293
def e8Ct_5294 : Fin 10 → Mat 10 := ![e8C_3952, e8C_4630, e8C_4856, e8C_4630, e8C_4891, e8C_5554, e8C_5482, e8C_3881, e8C_5292, e8C_3880]
def e8Kt_5294 : Fin 10 → Fin 10 → ℕ := ![e8K_3952, e8K_4630, e8K_4856, e8K_4630, e8K_4891, e8K_5554, e8K_5482, e8K_3881, e8K_5292, e8K_3880]
theorem e8ok_5294 : CheckData e8C_5294 e8K_5294 e8P_5294 e8G_5294 e8Ct_5294 e8Kt_5294 e8Q_5294 e8H_5294 := by
  decide +kernel
theorem e8ca_5294 : e8cert.CheckAt ⟨5294, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5294
def e8Ct_5295 : Fin 10 → Mat 10 := ![e8C_3954, e8C_5535, e8C_4857, e8C_4591, e8C_5652, e8C_3881, e8C_5542, e8C_5554, e8C_3882, e8C_5284]
def e8Kt_5295 : Fin 10 → Fin 10 → ℕ := ![e8K_3954, e8K_5535, e8K_4857, e8K_4591, e8K_5652, e8K_3881, e8K_5542, e8K_5554, e8K_3882, e8K_5284]
theorem e8ok_5295 : CheckData e8C_5295 e8K_5295 e8P_5295 e8G_5295 e8Ct_5295 e8Kt_5295 e8Q_5295 e8H_5295 := by
  decide +kernel
theorem e8ca_5295 : e8cert.CheckAt ⟨5295, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5295
def e8Ct_5296 : Fin 10 → Mat 10 := ![e8C_3956, e8C_3882, e8C_5322, e8C_4547, e8C_5419, e8C_3888, e8C_5528, e8C_5532, e8C_5535, e8C_3883]
def e8Kt_5296 : Fin 10 → Fin 10 → ℕ := ![e8K_3956, e8K_3882, e8K_5322, e8K_4547, e8K_5419, e8K_3888, e8K_5528, e8K_5532, e8K_5535, e8K_3883]
theorem e8ok_5296 : CheckData e8C_5296 e8K_5296 e8P_5296 e8G_5296 e8Ct_5296 e8Kt_5296 e8Q_5296 e8H_5296 := by
  decide +kernel
theorem e8ca_5296 : e8cert.CheckAt ⟨5296, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5296
def e8Ct_5297 : Fin 10 → Mat 10 := ![e8C_3957, e8C_5546, e8C_4859, e8C_4571, e8C_5655, e8C_5290, e8C_3882, e8C_5393, e8C_5542, e8C_5286]
def e8Kt_5297 : Fin 10 → Fin 10 → ℕ := ![e8K_3957, e8K_5546, e8K_4859, e8K_4571, e8K_5655, e8K_5290, e8K_3882, e8K_5393, e8K_5542, e8K_5286]
theorem e8ok_5297 : CheckData e8C_5297 e8K_5297 e8P_5297 e8G_5297 e8Ct_5297 e8Kt_5297 e8Q_5297 e8H_5297 := by
  decide +kernel
theorem e8ca_5297 : e8cert.CheckAt ⟨5297, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5297
def e8Ct_5298 : Fin 10 → Mat 10 := ![e8C_4137, e8C_3884, e8C_5321, e8C_5202, e8C_3883, e8C_5419, e8C_5686, e8C_5323, e8C_5681, e8C_5698]
def e8Kt_5298 : Fin 10 → Fin 10 → ℕ := ![e8K_4137, e8K_3884, e8K_5321, e8K_5202, e8K_3883, e8K_5419, e8K_5686, e8K_5323, e8K_5681, e8K_5698]
theorem e8ok_5298 : CheckData e8C_5298 e8K_5298 e8P_5298 e8G_5298 e8Ct_5298 e8Kt_5298 e8Q_5298 e8H_5298 := by
  decide +kernel
theorem e8ca_5298 : e8cert.CheckAt ⟨5298, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5298
def e8Ct_5299 : Fin 10 → Mat 10 := ![e8C_4969, e8C_4330, e8C_5081, e8C_4461, e8C_5310, e8C_4521, e8C_5305, e8C_4154, e8C_3891, e8C_3890]
def e8Kt_5299 : Fin 10 → Fin 10 → ℕ := ![e8K_4969, e8K_4330, e8K_5081, e8K_4461, e8K_5310, e8K_4521, e8K_5305, e8K_4154, e8K_3891, e8K_3890]
theorem e8ok_5299 : CheckData e8C_5299 e8K_5299 e8P_5299 e8G_5299 e8Ct_5299 e8Kt_5299 e8Q_5299 e8H_5299 := by
  decide +kernel
theorem e8ca_5299 : e8cert.CheckAt ⟨5299, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5299

theorem e8chunk105 : ∀ (i : ℕ) (h : i < 5739), 5250 ≤ i → i < 5300 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_5250, e8ca_5251, e8ca_5252, e8ca_5253, e8ca_5254, e8ca_5255, e8ca_5256, e8ca_5257, e8ca_5258, e8ca_5259, e8ca_5260, e8ca_5261, e8ca_5262, e8ca_5263, e8ca_5264, e8ca_5265, e8ca_5266, e8ca_5267, e8ca_5268, e8ca_5269, e8ca_5270, e8ca_5271, e8ca_5272, e8ca_5273, e8ca_5274, e8ca_5275, e8ca_5276, e8ca_5277, e8ca_5278, e8ca_5279, e8ca_5280, e8ca_5281, e8ca_5282, e8ca_5283, e8ca_5284, e8ca_5285, e8ca_5286, e8ca_5287, e8ca_5288, e8ca_5289, e8ca_5290, e8ca_5291, e8ca_5292, e8ca_5293, e8ca_5294, e8ca_5295, e8ca_5296, e8ca_5297, e8ca_5298, e8ca_5299]

end QuiverMutation.COQ3
