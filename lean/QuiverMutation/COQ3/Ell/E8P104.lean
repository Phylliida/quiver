import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 5200–5249 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_5200 : Fin 10 → Mat 10 := ![e8C_4561, e8C_4122, e8C_3704, e8C_5054, e8C_4993, e8C_4256, e8C_4197, e8C_4134, e8C_4263, e8C_5122]
def e8Kt_5200 : Fin 10 → Fin 10 → ℕ := ![e8K_4561, e8K_4122, e8K_3704, e8K_5054, e8K_4993, e8K_4256, e8K_4197, e8K_4134, e8K_4263, e8K_5122]
theorem e8ok_5200 : CheckData e8C_5200 e8K_5200 e8P_5200 e8G_5200 e8Ct_5200 e8Kt_5200 e8Q_5200 e8H_5200 := by
  decide +kernel
theorem e8ca_5200 : e8cert.CheckAt ⟨5200, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5200
def e8Ct_5201 : Fin 10 → Mat 10 := ![e8C_4725, e8C_4089, e8C_5054, e8C_3704, e8C_4994, e8C_4466, e8C_3914, e8C_4096, e8C_4469, e8C_5123]
def e8Kt_5201 : Fin 10 → Fin 10 → ℕ := ![e8K_4725, e8K_4089, e8K_5054, e8K_3704, e8K_4994, e8K_4466, e8K_3914, e8K_4096, e8K_4469, e8K_5123]
theorem e8ok_5201 : CheckData e8C_5201 e8K_5201 e8P_5201 e8G_5201 e8Ct_5201 e8Kt_5201 e8Q_5201 e8H_5201 := by
  decide +kernel
theorem e8ca_5201 : e8cert.CheckAt ⟨5201, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5201
def e8Ct_5202 : Fin 10 → Mat 10 := ![e8C_3706, e8C_3705, e8C_4300, e8C_5480, e8C_4749, e8C_5298, e8C_3707, e8C_5158, e8C_5176, e8C_5583]
def e8Kt_5202 : Fin 10 → Fin 10 → ℕ := ![e8K_3706, e8K_3705, e8K_4300, e8K_5480, e8K_4749, e8K_5298, e8K_3707, e8K_5158, e8K_5176, e8K_5583]
theorem e8ok_5202 : CheckData e8C_5202 e8K_5202 e8P_5202 e8G_5202 e8Ct_5202 e8Kt_5202 e8Q_5202 e8H_5202 := by
  decide +kernel
theorem e8ca_5202 : e8cert.CheckAt ⟨5202, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5202
def e8Ct_5203 : Fin 10 → Mat 10 := ![e8C_3709, e8C_3708, e8C_5679, e8C_5685, e8C_4750, e8C_3707, e8C_5686, e8C_3713, e8C_5179, e8C_5687]
def e8Kt_5203 : Fin 10 → Fin 10 → ℕ := ![e8K_3709, e8K_3708, e8K_5679, e8K_5685, e8K_4750, e8K_3707, e8K_5686, e8K_3713, e8K_5179, e8K_5687]
theorem e8ok_5203 : CheckData e8C_5203 e8K_5203 e8P_5203 e8G_5203 e8Ct_5203 e8Kt_5203 e8Q_5203 e8H_5203 := by
  decide +kernel
theorem e8ca_5203 : e8cert.CheckAt ⟨5203, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5203
def e8Ct_5204 : Fin 10 → Mat 10 := ![e8C_3711, e8C_5688, e8C_5670, e8C_3708, e8C_4397, e8C_4103, e8C_4527, e8C_3715, e8C_5180, e8C_5364]
def e8Kt_5204 : Fin 10 → Fin 10 → ℕ := ![e8K_3711, e8K_5688, e8K_5670, e8K_3708, e8K_4397, e8K_4103, e8K_4527, e8K_3715, e8K_5180, e8K_5364]
theorem e8ok_5204 : CheckData e8C_5204 e8K_5204 e8P_5204 e8G_5204 e8Ct_5204 e8Kt_5204 e8Q_5204 e8H_5204 := by
  decide +kernel
theorem e8ca_5204 : e8cert.CheckAt ⟨5204, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5204
def e8Ct_5205 : Fin 10 → Mat 10 := ![e8C_3712, e8C_5686, e8C_4136, e8C_3918, e8C_4130, e8C_3884, e8C_3708, e8C_5219, e8C_5181, e8C_5213]
def e8Kt_5205 : Fin 10 → Fin 10 → ℕ := ![e8K_3712, e8K_5686, e8K_4136, e8K_3918, e8K_4130, e8K_3884, e8K_3708, e8K_5219, e8K_5181, e8K_5213]
theorem e8ok_5205 : CheckData e8C_5205 e8K_5205 e8P_5205 e8G_5205 e8Ct_5205 e8Kt_5205 e8Q_5205 e8H_5205 := by
  decide +kernel
theorem e8ca_5205 : e8cert.CheckAt ⟨5205, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5205
def e8Ct_5206 : Fin 10 → Mat 10 := ![e8C_5679, e8C_3710, e8C_3709, e8C_5689, e8C_5493, e8C_4170, e8C_5435, e8C_3717, e8C_5182, e8C_5458]
def e8Kt_5206 : Fin 10 → Fin 10 → ℕ := ![e8K_5679, e8K_3710, e8K_3709, e8K_5689, e8K_5493, e8K_4170, e8K_5435, e8K_3717, e8K_5182, e8K_5458]
theorem e8ok_5206 : CheckData e8C_5206 e8K_5206 e8P_5206 e8G_5206 e8Ct_5206 e8Kt_5206 e8Q_5206 e8H_5206 := by
  decide +kernel
theorem e8ca_5206 : e8cert.CheckAt ⟨5206, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5206
def e8Ct_5207 : Fin 10 → Mat 10 := ![e8C_5685, e8C_5210, e8C_5689, e8C_3709, e8C_5529, e8C_4892, e8C_5249, e8C_3718, e8C_5183, e8C_5485]
def e8Kt_5207 : Fin 10 → Fin 10 → ℕ := ![e8K_5685, e8K_5210, e8K_5689, e8K_3709, e8K_5529, e8K_4892, e8K_5249, e8K_3718, e8K_5183, e8K_5485]
theorem e8ok_5207 : CheckData e8C_5207 e8K_5207 e8P_5207 e8G_5207 e8Ct_5207 e8Kt_5207 e8Q_5207 e8H_5207 := by
  decide +kernel
theorem e8ca_5207 : e8cert.CheckAt ⟨5207, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5207
def e8Ct_5208 : Fin 10 → Mat 10 := ![e8C_5686, e8C_3712, e8C_4198, e8C_4137, e8C_5528, e8C_3883, e8C_3709, e8C_4136, e8C_5184, e8C_5488]
def e8Kt_5208 : Fin 10 → Fin 10 → ℕ := ![e8K_5686, e8K_3712, e8K_4198, e8K_4137, e8K_5528, e8K_3883, e8K_3709, e8K_4136, e8K_5184, e8K_5488]
theorem e8ok_5208 : CheckData e8C_5208 e8K_5208 e8P_5208 e8G_5208 e8Ct_5208 e8Kt_5208 e8Q_5208 e8H_5208 := by
  decide +kernel
theorem e8ca_5208 : e8cert.CheckAt ⟨5208, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5208
def e8Ct_5209 : Fin 10 → Mat 10 := ![e8C_5670, e8C_5690, e8C_3711, e8C_3710, e8C_4977, e8C_5277, e8C_5353, e8C_3720, e8C_5185, e8C_3859]
def e8Kt_5209 : Fin 10 → Fin 10 → ℕ := ![e8K_5670, e8K_5690, e8K_3711, e8K_3710, e8K_4977, e8K_5277, e8K_5353, e8K_3720, e8K_5185, e8K_3859]
theorem e8ok_5209 : CheckData e8C_5209 e8K_5209 e8P_5209 e8G_5209 e8Ct_5209 e8Kt_5209 e8Q_5209 e8H_5209 := by
  decide +kernel
theorem e8ca_5209 : e8cert.CheckAt ⟨5209, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5209
def e8Ct_5210 : Fin 10 → Mat 10 := ![e8C_5688, e8C_3711, e8C_5690, e8C_5207, e8C_5665, e8C_5410, e8C_5325, e8C_3722, e8C_5187, e8C_5363]
def e8Kt_5210 : Fin 10 → Fin 10 → ℕ := ![e8K_5688, e8K_3711, e8K_5690, e8K_5207, e8K_5665, e8K_5410, e8K_5325, e8K_3722, e8K_5187, e8K_5363]
theorem e8ok_5210 : CheckData e8C_5210 e8K_5210 e8P_5210 e8G_5210 e8Ct_5210 e8Kt_5210 e8Q_5210 e8H_5210 := by
  decide +kernel
theorem e8ca_5210 : e8cert.CheckAt ⟨5210, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5210
def e8Ct_5211 : Fin 10 → Mat 10 := ![e8C_3717, e8C_3714, e8C_3713, e8C_5691, e8C_4755, e8C_3871, e8C_5576, e8C_5679, e8C_3727, e8C_5657]
def e8Kt_5211 : Fin 10 → Fin 10 → ℕ := ![e8K_3717, e8K_3714, e8K_3713, e8K_5691, e8K_4755, e8K_3871, e8K_5576, e8K_5679, e8K_3727, e8K_5657]
theorem e8ok_5211 : CheckData e8C_5211 e8K_5211 e8P_5211 e8G_5211 e8Ct_5211 e8Kt_5211 e8Q_5211 e8H_5211 := by
  decide +kernel
theorem e8ca_5211 : e8cert.CheckAt ⟨5211, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5211
def e8Ct_5212 : Fin 10 → Mat 10 := ![e8C_3718, e8C_5216, e8C_5691, e8C_3713, e8C_4754, e8C_4893, e8C_5692, e8C_5685, e8C_3728, e8C_5693]
def e8Kt_5212 : Fin 10 → Fin 10 → ℕ := ![e8K_3718, e8K_5216, e8K_5691, e8K_3713, e8K_4754, e8K_4893, e8K_5692, e8K_5685, e8K_3728, e8K_5693]
theorem e8ok_5212 : CheckData e8C_5212 e8K_5212 e8P_5212 e8G_5212 e8Ct_5212 e8Kt_5212 e8Q_5212 e8H_5212 := by
  decide +kernel
theorem e8ca_5212 : e8cert.CheckAt ⟨5212, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5212
def e8Ct_5213 : Fin 10 → Mat 10 := ![e8C_3719, e8C_3716, e8C_5126, e8C_5239, e8C_4756, e8C_5160, e8C_3713, e8C_5205, e8C_3729, e8C_5092]
def e8Kt_5213 : Fin 10 → Fin 10 → ℕ := ![e8K_3719, e8K_3716, e8K_5126, e8K_5239, e8K_4756, e8K_5160, e8K_3713, e8K_5205, e8K_3729, e8K_5092]
theorem e8ok_5213 : CheckData e8C_5213 e8K_5213 e8P_5213 e8G_5213 e8Ct_5213 e8Kt_5213 e8Q_5213 e8H_5213 := by
  decide +kernel
theorem e8ca_5213 : e8cert.CheckAt ⟨5213, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5213
def e8Ct_5214 : Fin 10 → Mat 10 := ![e8C_4757, e8C_5096, e8C_5657, e8C_5674, e8C_4679, e8C_4678, e8C_5092, e8C_5687, e8C_3730, e8C_3713]
def e8Kt_5214 : Fin 10 → Fin 10 → ℕ := ![e8K_4757, e8K_5096, e8K_5657, e8K_5674, e8K_4679, e8K_4678, e8K_5092, e8K_5687, e8K_3730, e8K_3713]
theorem e8ok_5214 : CheckData e8C_5214 e8K_5214 e8P_5214 e8G_5214 e8Ct_5214 e8Kt_5214 e8Q_5214 e8H_5214 := by
  decide +kernel
theorem e8ca_5214 : e8cert.CheckAt ⟨5214, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5214
def e8Ct_5215 : Fin 10 → Mat 10 := ![e8C_3720, e8C_5694, e8C_3715, e8C_3714, e8C_3896, e8C_5177, e8C_5620, e8C_5670, e8C_3731, e8C_5085]
def e8Kt_5215 : Fin 10 → Fin 10 → ℕ := ![e8K_3720, e8K_5694, e8K_3715, e8K_3714, e8K_3896, e8K_5177, e8K_5620, e8K_5670, e8K_3731, e8K_5085]
theorem e8ok_5215 : CheckData e8C_5215 e8K_5215 e8P_5215 e8G_5215 e8Ct_5215 e8Kt_5215 e8Q_5215 e8H_5215 := by
  decide +kernel
theorem e8ca_5215 : e8cert.CheckAt ⟨5215, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5215
def e8Ct_5216 : Fin 10 → Mat 10 := ![e8C_3722, e8C_3715, e8C_5694, e8C_5212, e8C_5463, e8C_5411, e8C_5622, e8C_5688, e8C_3733, e8C_5695]
def e8Kt_5216 : Fin 10 → Fin 10 → ℕ := ![e8K_3722, e8K_3715, e8K_5694, e8K_5212, e8K_5463, e8K_5411, e8K_5622, e8K_5688, e8K_3733, e8K_5695]
theorem e8ok_5216 : CheckData e8C_5216 e8K_5216 e8P_5216 e8G_5216 e8Ct_5216 e8Kt_5216 e8Q_5216 e8H_5216 := by
  decide +kernel
theorem e8ca_5216 : e8cert.CheckAt ⟨5216, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5216
def e8Ct_5217 : Fin 10 → Mat 10 := ![e8C_3723, e8C_5622, e8C_4766, e8C_5218, e8C_4398, e8C_4113, e8C_3715, e8C_5512, e8C_3734, e8C_5375]
def e8Kt_5217 : Fin 10 → Fin 10 → ℕ := ![e8K_3723, e8K_5622, e8K_4766, e8K_5218, e8K_4398, e8K_4113, e8K_3715, e8K_5512, e8K_3734, e8K_5375]
theorem e8ok_5217 : CheckData e8C_5217 e8K_5217 e8P_5217 e8G_5217 e8Ct_5217 e8Kt_5217 e8Q_5217 e8H_5217 := by
  decide +kernel
theorem e8ca_5217 : e8cert.CheckAt ⟨5217, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5217
def e8Ct_5218 : Fin 10 → Mat 10 := ![e8C_3725, e8C_5558, e8C_5470, e8C_3716, e8C_4399, e8C_5162, e8C_5217, e8C_5450, e8C_3736, e8C_5098]
def e8Kt_5218 : Fin 10 → Fin 10 → ℕ := ![e8K_3725, e8K_5558, e8K_5470, e8K_3716, e8K_4399, e8K_5162, e8K_5217, e8K_5450, e8K_3736, e8K_5098]
theorem e8ok_5218 : CheckData e8C_5218 e8K_5218 e8P_5218 e8G_5218 e8Ct_5218 e8Kt_5218 e8Q_5218 e8H_5218 := by
  decide +kernel
theorem e8ca_5218 : e8cert.CheckAt ⟨5218, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5218
def e8Ct_5219 : Fin 10 → Mat 10 := ![e8C_3726, e8C_5205, e8C_3726, e8C_5163, e8C_4401, e8C_5163, e8C_5205, e8C_3716, e8C_4401, e8C_3716]
def e8Kt_5219 : Fin 10 → Fin 10 → ℕ := ![e8K_3726, e8K_5205, e8K_3726, e8K_5163, e8K_4401, e8K_5163, e8K_5205, e8K_3716, e8K_4401, e8K_3716]
theorem e8ok_5219 : CheckData e8C_5219 e8K_5219 e8P_5219 e8G_5219 e8Ct_5219 e8Kt_5219 e8Q_5219 e8H_5219 := by
  decide +kernel
theorem e8ca_5219 : e8cert.CheckAt ⟨5219, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5219
def e8Ct_5220 : Fin 10 → Mat 10 := ![e8C_5691, e8C_5223, e8C_3718, e8C_3717, e8C_5494, e8C_5432, e8C_5571, e8C_5689, e8C_3738, e8C_5644]
def e8Kt_5220 : Fin 10 → Fin 10 → ℕ := ![e8K_5691, e8K_5223, e8K_3718, e8K_3717, e8K_5494, e8K_5432, e8K_5571, e8K_5689, e8K_3738, e8K_5644]
theorem e8ok_5220 : CheckData e8C_5220 e8K_5220 e8P_5220 e8G_5220 e8Ct_5220 e8Kt_5220 e8Q_5220 e8H_5220 := by
  decide +kernel
theorem e8ca_5220 : e8cert.CheckAt ⟨5220, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5220
def e8Ct_5221 : Fin 10 → Mat 10 := ![e8C_5576, e8C_3721, e8C_4189, e8C_4654, e8C_4655, e8C_4165, e8C_3717, e8C_4188, e8C_3739, e8C_5445]
def e8Kt_5221 : Fin 10 → Fin 10 → ℕ := ![e8K_5576, e8K_3721, e8K_4189, e8K_4654, e8K_4655, e8K_4165, e8K_3717, e8K_4188, e8K_3739, e8K_5445]
theorem e8ok_5221 : CheckData e8C_5221 e8K_5221 e8P_5221 e8G_5221 e8Ct_5221 e8Kt_5221 e8Q_5221 e8H_5221 := by
  decide +kernel
theorem e8ca_5221 : e8cert.CheckAt ⟨5221, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5221
def e8Ct_5222 : Fin 10 → Mat 10 := ![e8C_5692, e8C_5556, e8C_5624, e8C_3744, e8C_5530, e8C_4895, e8C_3718, e8C_3743, e8C_3740, e8C_5383]
def e8Kt_5222 : Fin 10 → Fin 10 → ℕ := ![e8K_5692, e8K_5556, e8K_5624, e8K_3744, e8K_5530, e8K_4895, e8K_3718, e8K_3743, e8K_3740, e8K_5383]
theorem e8ok_5222 : CheckData e8C_5222 e8K_5222 e8P_5222 e8G_5222 e8Ct_5222 e8Kt_5222 e8Q_5222 e8H_5222 := by
  decide +kernel
theorem e8ca_5222 : e8cert.CheckAt ⟨5222, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5222
def e8Ct_5223 : Fin 10 → Mat 10 := ![e8C_5694, e8C_3720, e8C_3722, e8C_5220, e8C_5592, e8C_5696, e8C_5530, e8C_5690, e8C_3743, e8C_5368]
def e8Kt_5223 : Fin 10 → Fin 10 → ℕ := ![e8K_5694, e8K_3720, e8K_3722, e8K_5220, e8K_5592, e8K_5696, e8K_5530, e8K_5690, e8K_3743, e8K_5368]
theorem e8ok_5223 : CheckData e8C_5223 e8K_5223 e8P_5223 e8G_5223 e8Ct_5223 e8Kt_5223 e8Q_5223 e8H_5223 := by
  decide +kernel
theorem e8ca_5223 : e8cert.CheckAt ⟨5223, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5223
def e8Ct_5224 : Fin 10 → Mat 10 := ![e8C_5620, e8C_5530, e8C_4532, e8C_5067, e8C_4979, e8C_4531, e8C_3720, e8C_5069, e8C_3744, e8C_4012]
def e8Kt_5224 : Fin 10 → Fin 10 → ℕ := ![e8K_5620, e8K_5530, e8K_4532, e8K_5067, e8K_4979, e8K_4531, e8K_3720, e8K_5069, e8K_3744, e8K_4012]
theorem e8ok_5224 : CheckData e8C_5224 e8K_5224 e8P_5224 e8G_5224 e8Ct_5224 e8Kt_5224 e8Q_5224 e8H_5224 := by
  decide +kernel
theorem e8ca_5224 : e8cert.CheckAt ⟨5224, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5224
def e8Ct_5225 : Fin 10 → Mat 10 := ![e8C_5115, e8C_4188, e8C_4190, e8C_5068, e8C_4968, e8C_4186, e8C_4199, e8C_3721, e8C_5251, e8C_4215]
def e8Kt_5225 : Fin 10 → Fin 10 → ℕ := ![e8K_5115, e8K_4188, e8K_4190, e8K_5068, e8K_4968, e8K_4186, e8K_4199, e8K_3721, e8K_5251, e8K_4215]
theorem e8ok_5225 : CheckData e8C_5225 e8K_5225 e8P_5225 e8G_5225 e8Ct_5225 e8Kt_5225 e8Q_5225 e8H_5225 := by
  decide +kernel
theorem e8ca_5225 : e8cert.CheckAt ⟨5225, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5225
def e8Ct_5226 : Fin 10 → Mat 10 := ![e8C_5622, e8C_3723, e8C_4538, e8C_5556, e8C_4687, e8C_5415, e8C_3722, e8C_5452, e8C_3747, e8C_5371]
def e8Kt_5226 : Fin 10 → Fin 10 → ℕ := ![e8K_5622, e8K_3723, e8K_4538, e8K_5556, e8K_4687, e8K_5415, e8K_3722, e8K_5452, e8K_3747, e8K_5371]
theorem e8ok_5226 : CheckData e8C_5226 e8K_5226 e8P_5226 e8G_5226 e8Ct_5226 e8Kt_5226 e8Q_5226 e8H_5226 := by
  decide +kernel
theorem e8ca_5226 : e8cert.CheckAt ⟨5226, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5226
def e8Ct_5227 : Fin 10 → Mat 10 := ![e8C_5512, e8C_5452, e8C_5030, e8C_5230, e8C_5002, e8C_3974, e8C_3919, e8C_3723, e8C_5029, e8C_3964]
def e8Kt_5227 : Fin 10 → Fin 10 → ℕ := ![e8K_5512, e8K_5452, e8K_5030, e8K_5230, e8K_5002, e8K_3974, e8K_3919, e8K_3723, e8K_5029, e8K_3964]
theorem e8ok_5227 : CheckData e8C_5227 e8K_5227 e8P_5227 e8G_5227 e8Ct_5227 e8Kt_5227 e8Q_5227 e8H_5227 := by
  decide +kernel
theorem e8ca_5227 : e8cert.CheckAt ⟨5227, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5227
def e8Ct_5228 : Fin 10 → Mat 10 := ![e8C_5470, e8C_5250, e8C_3725, e8C_3724, e8C_4984, e8C_3823, e8C_5327, e8C_5439, e8C_3749, e8C_5134]
def e8Kt_5228 : Fin 10 → Fin 10 → ℕ := ![e8K_5470, e8K_5250, e8K_3725, e8K_3724, e8K_4984, e8K_3823, e8K_5327, e8K_5439, e8K_3749, e8K_5134]
theorem e8ok_5228 : CheckData e8C_5228 e8K_5228 e8P_5228 e8G_5228 e8Ct_5228 e8Kt_5228 e8Q_5228 e8H_5228 := by
  decide +kernel
theorem e8ca_5228 : e8cert.CheckAt ⟨5228, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5228
def e8Ct_5229 : Fin 10 → Mat 10 := ![e8C_5558, e8C_3725, e8C_5250, e8C_3744, e8C_5028, e8C_4981, e8C_5556, e8C_5197, e8C_3751, e8C_4033]
def e8Kt_5229 : Fin 10 → Fin 10 → ℕ := ![e8K_5558, e8K_3725, e8K_5250, e8K_3744, e8K_5028, e8K_4981, e8K_5556, e8K_5197, e8K_3751, e8K_4033]
theorem e8ok_5229 : CheckData e8C_5229 e8K_5229 e8P_5229 e8G_5229 e8Ct_5229 e8Kt_5229 e8Q_5229 e8H_5229 := by
  decide +kernel
theorem e8ca_5229 : e8cert.CheckAt ⟨5229, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5229
def e8Ct_5230 : Fin 10 → Mat 10 := ![e8C_5450, e8C_5197, e8C_5259, e8C_3920, e8C_4991, e8C_4473, e8C_5227, e8C_3725, e8C_5252, e8C_5136]
def e8Kt_5230 : Fin 10 → Fin 10 → ℕ := ![e8K_5450, e8K_5197, e8K_5259, e8K_3920, e8K_4991, e8K_4473, e8K_5227, e8K_3725, e8K_5252, e8K_5136]
theorem e8ok_5230 : CheckData e8C_5230 e8K_5230 e8P_5230 e8G_5230 e8Ct_5230 e8Kt_5230 e8Q_5230 e8H_5230 := by
  decide +kernel
theorem e8ca_5230 : e8cert.CheckAt ⟨5230, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5230
def e8Ct_5231 : Fin 10 → Mat 10 := ![e8C_3738, e8C_5238, e8C_3728, e8C_3727, e8C_4762, e8C_5285, e8C_5630, e8C_5628, e8C_5691, e8C_5697]
def e8Kt_5231 : Fin 10 → Fin 10 → ℕ := ![e8K_3738, e8K_5238, e8K_3728, e8K_3727, e8K_4762, e8K_5285, e8K_5630, e8K_5628, e8K_5691, e8K_5697]
theorem e8ok_5231 : CheckData e8C_5231 e8K_5231 e8P_5231 e8G_5231 e8Ct_5231 e8Kt_5231 e8Q_5231 e8H_5231 := by
  decide +kernel
theorem e8ca_5231 : e8cert.CheckAt ⟨5231, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5231
def e8Ct_5232 : Fin 10 → Mat 10 := ![e8C_3739, e8C_3732, e8C_5235, e8C_4883, e8C_4765, e8C_3869, e8C_3727, e8C_5489, e8C_5576, e8C_5648]
def e8Kt_5232 : Fin 10 → Fin 10 → ℕ := ![e8K_3739, e8K_3732, e8K_5235, e8K_4883, e8K_4765, e8K_3869, e8K_3727, e8K_5489, e8K_5576, e8K_5648]
theorem e8ok_5232 : CheckData e8C_5232 e8K_5232 e8P_5232 e8G_5232 e8Ct_5232 e8Kt_5232 e8Q_5232 e8H_5232 := by
  decide +kernel
theorem e8ca_5232 : e8cert.CheckAt ⟨5232, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5232
def e8Ct_5233 : Fin 10 → Mat 10 := ![e8C_3740, e8C_4621, e8C_5561, e8C_5236, e8C_4763, e8C_4897, e8C_3728, e8C_5241, e8C_5692, e8C_5563]
def e8Kt_5233 : Fin 10 → Fin 10 → ℕ := ![e8K_3740, e8K_4621, e8K_5561, e8K_5236, e8K_4763, e8K_4897, e8K_3728, e8K_5241, e8K_5692, e8K_5563]
theorem e8ok_5233 : CheckData e8C_5233 e8K_5233 e8P_5233 e8G_5233 e8Ct_5233 e8Kt_5233 e8Q_5233 e8H_5233 := by
  decide +kernel
theorem e8ca_5233 : e8cert.CheckAt ⟨5233, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5233
def e8Ct_5234 : Fin 10 → Mat 10 := ![e8C_4869, e8C_5242, e8C_5697, e8C_5237, e8C_4764, e8C_4858, e8C_5563, e8C_5567, e8C_5693, e8C_3728]
def e8Kt_5234 : Fin 10 → Fin 10 → ℕ := ![e8K_4869, e8K_5242, e8K_5697, e8K_5237, e8K_4764, e8K_4858, e8K_5563, e8K_5567, e8K_5693, e8K_3728]
theorem e8ok_5234 : CheckData e8C_5234 e8K_5234 e8P_5234 e8G_5234 e8Ct_5234 e8Kt_5234 e8Q_5234 e8H_5234 := by
  decide +kernel
theorem e8ca_5234 : e8cert.CheckAt ⟨5234, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5234
def e8Ct_5235 : Fin 10 → Mat 10 := ![e8C_3741, e8C_3735, e8C_3729, e8C_5559, e8C_4767, e8C_5164, e8C_5232, e8C_5266, e8C_5126, e8C_5125]
def e8Kt_5235 : Fin 10 → Fin 10 → ℕ := ![e8K_3741, e8K_3735, e8K_3729, e8K_5559, e8K_4767, e8K_5164, e8K_5232, e8K_5266, e8K_5126, e8K_5125]
theorem e8ok_5235 : CheckData e8C_5235 e8K_5235 e8P_5235 e8G_5235 e8Ct_5235 e8Kt_5235 e8Q_5235 e8H_5235 := by
  decide +kernel
theorem e8ca_5235 : e8cert.CheckAt ⟨5235, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5235
def e8Ct_5236 : Fin 10 → Mat 10 := ![e8C_3742, e8C_4617, e8C_5559, e8C_3729, e8C_4766, e8C_4402, e8C_5233, e8C_3734, e8C_5239, e8C_5392]
def e8Kt_5236 : Fin 10 → Fin 10 → ℕ := ![e8K_3742, e8K_4617, e8K_5559, e8K_3729, e8K_4766, e8K_4402, e8K_5233, e8K_3734, e8K_5239, e8K_5392]
theorem e8ok_5236 : CheckData e8C_5236 e8K_5236 e8P_5236 e8G_5236 e8Ct_5236 e8Kt_5236 e8Q_5236 e8H_5236 := by
  decide +kernel
theorem e8ca_5236 : e8cert.CheckAt ⟨5236, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5236
def e8Ct_5237 : Fin 10 → Mat 10 := ![e8C_5623, e8C_4642, e8C_5658, e8C_3730, e8C_4684, e8C_4682, e8C_5500, e8C_4641, e8C_5674, e8C_5234]
def e8Kt_5237 : Fin 10 → Fin 10 → ℕ := ![e8K_5623, e8K_4642, e8K_5658, e8K_3730, e8K_4684, e8K_4682, e8K_5500, e8K_4641, e8K_5674, e8K_5234]
theorem e8ok_5237 : CheckData e8C_5237 e8K_5237 e8P_5237 e8G_5237 e8Ct_5237 e8Kt_5237 e8Q_5237 e8H_5237 := by
  decide +kernel
theorem e8ca_5237 : e8cert.CheckAt ⟨5237, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5237
def e8Ct_5238 : Fin 10 → Mat 10 := ![e8C_3743, e8C_3731, e8C_3733, e8C_5231, e8C_5306, e8C_5698, e8C_5692, e8C_5627, e8C_5694, e8C_5699]
def e8Kt_5238 : Fin 10 → Fin 10 → ℕ := ![e8K_3743, e8K_3731, e8K_3733, e8K_5231, e8K_5306, e8K_5698, e8K_5692, e8K_5627, e8K_5694, e8K_5699]
theorem e8ok_5238 : CheckData e8C_5238 e8K_5238 e8P_5238 e8G_5238 e8Ct_5238 e8Kt_5238 e8Q_5238 e8H_5238 := by
  decide +kernel
theorem e8ca_5238 : e8cert.CheckAt ⟨5238, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5238
def e8Ct_5239 : Fin 10 → Mat 10 := ![e8C_3744, e8C_5692, e8C_5236, e8C_5240, e8C_3898, e8C_5213, e8C_3731, e8C_5558, e8C_5620, e8C_5093]
def e8Kt_5239 : Fin 10 → Fin 10 → ℕ := ![e8K_3744, e8K_5692, e8K_5236, e8K_5240, e8K_3898, e8K_5213, e8K_3731, e8K_5558, e8K_5620, e8K_5093]
theorem e8ok_5239 : CheckData e8C_5239 e8K_5239 e8P_5239 e8G_5239 e8Ct_5239 e8Kt_5239 e8Q_5239 e8H_5239 := by
  decide +kernel
theorem e8ca_5239 : e8cert.CheckAt ⟨5239, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5239
def e8Ct_5240 : Fin 10 → Mat 10 := ![e8C_3745, e8C_4851, e8C_5559, e8C_3732, e8C_3891, e8C_5126, e8C_5239, e8C_5401, e8C_5081, e8C_5048]
def e8Kt_5240 : Fin 10 → Fin 10 → ℕ := ![e8K_3745, e8K_4851, e8K_5559, e8K_3732, e8K_3891, e8K_5126, e8K_5239, e8K_5401, e8K_5081, e8K_5048]
theorem e8ok_5240 : CheckData e8C_5240 e8K_5240 e8P_5240 e8G_5240 e8Ct_5240 e8Kt_5240 e8Q_5240 e8H_5240 := by
  decide +kernel
theorem e8ca_5240 : e8cert.CheckAt ⟨5240, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5240
def e8Ct_5241 : Fin 10 → Mat 10 := ![e8C_3747, e8C_3734, e8C_5233, e8C_4621, e8C_5279, e8C_5420, e8C_3733, e8C_4620, e8C_5622, e8C_5562]
def e8Kt_5241 : Fin 10 → Fin 10 → ℕ := ![e8K_3747, e8K_3734, e8K_5233, e8K_4621, e8K_5279, e8K_5420, e8K_3733, e8K_4620, e8K_5622, e8K_5562]
theorem e8ok_5241 : CheckData e8C_5241 e8K_5241 e8P_5241 e8G_5241 e8Ct_5241 e8Kt_5241 e8Q_5241 e8H_5241 := by
  decide +kernel
theorem e8ca_5241 : e8cert.CheckAt ⟨5241, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5241
def e8Ct_5242 : Fin 10 → Mat 10 := ![e8C_4020, e8C_4029, e8C_5699, e8C_5234, e8C_4252, e8C_4286, e8C_5562, e8C_5570, e8C_5695, e8C_3733]
def e8Kt_5242 : Fin 10 → Fin 10 → ℕ := ![e8K_4020, e8K_4029, e8K_5699, e8K_5234, e8K_4252, e8K_4286, e8K_5562, e8K_5570, e8K_5695, e8K_3733]
theorem e8ok_5242 : CheckData e8C_5242 e8K_5242 e8P_5242 e8G_5242 e8Ct_5242 e8Kt_5242 e8Q_5242 e8H_5242 := by
  decide +kernel
theorem e8ca_5242 : e8cert.CheckAt ⟨5242, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5242
def e8Ct_5243 : Fin 10 → Mat 10 := ![e8C_3749, e8C_4619, e8C_3736, e8C_3735, e8C_4404, e8C_5165, e8C_5559, e8C_4615, e8C_5470, e8C_5548]
def e8Kt_5243 : Fin 10 → Fin 10 → ℕ := ![e8K_3749, e8K_4619, e8K_3736, e8K_3735, e8K_4404, e8K_5165, e8K_5559, e8K_4615, e8K_5470, e8K_5548]
theorem e8ok_5243 : CheckData e8C_5243 e8K_5243 e8P_5243 e8G_5243 e8Ct_5243 e8Kt_5243 e8Q_5243 e8H_5243 := by
  decide +kernel
theorem e8ca_5243 : e8cert.CheckAt ⟨5243, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5243
def e8Ct_5244 : Fin 10 → Mat 10 := ![e8C_3750, e8C_5266, e8C_4429, e8C_4817, e8C_4405, e8C_5166, e8C_5110, e8C_3735, e8C_3810, e8C_3806]
def e8Kt_5244 : Fin 10 → Fin 10 → ℕ := ![e8K_3750, e8K_5266, e8K_4429, e8K_4817, e8K_4405, e8K_5166, e8K_5110, e8K_3735, e8K_3810, e8K_3806]
theorem e8ok_5244 : CheckData e8C_5244 e8K_5244 e8P_5244 e8G_5244 e8Ct_5244 e8Kt_5244 e8Q_5244 e8H_5244 := by
  decide +kernel
theorem e8ca_5244 : e8cert.CheckAt ⟨5244, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5244
def e8Ct_5245 : Fin 10 → Mat 10 := ![e8C_5630, e8C_5624, e8C_5247, e8C_4875, e8C_4874, e8C_5152, e8C_3738, e8C_4811, e8C_5571, e8C_5626]
def e8Kt_5245 : Fin 10 → Fin 10 → ℕ := ![e8K_5630, e8K_5624, e8K_5247, e8K_4875, e8K_4874, e8K_5152, e8K_3738, e8K_4811, e8K_5571, e8K_5626]
theorem e8ok_5245 : CheckData e8C_5245 e8K_5245 e8P_5245 e8G_5245 e8Ct_5245 e8Kt_5245 e8Q_5245 e8H_5245 := by
  decide +kernel
theorem e8ca_5245 : e8cert.CheckAt ⟨5245, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5245
def e8Ct_5246 : Fin 10 → Mat 10 := ![e8C_5489, e8C_3746, e8C_3851, e8C_4801, e8C_5271, e8C_4164, e8C_5195, e8C_3739, e8C_4205, e8C_3852]
def e8Kt_5246 : Fin 10 → Fin 10 → ℕ := ![e8K_5489, e8K_3746, e8K_3851, e8K_4801, e8K_5271, e8K_4164, e8K_5195, e8K_3739, e8K_4205, e8K_3852]
theorem e8ok_5246 : CheckData e8C_5246 e8K_5246 e8P_5246 e8G_5246 e8Ct_5246 e8Kt_5246 e8Q_5246 e8H_5246 := by
  decide +kernel
theorem e8ca_5246 : e8cert.CheckAt ⟨5246, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5246
def e8Ct_5247 : Fin 10 → Mat 10 := ![e8C_5561, e8C_4608, e8C_3740, e8C_5288, e8C_5326, e8C_5275, e8C_5245, e8C_4608, e8C_5624, e8C_5557]
def e8Kt_5247 : Fin 10 → Fin 10 → ℕ := ![e8K_5561, e8K_4608, e8K_3740, e8K_5288, e8K_5326, e8K_5275, e8K_5245, e8K_4608, e8K_5624, e8K_5557]
theorem e8ok_5247 : CheckData e8C_5247 e8K_5247 e8P_5247 e8G_5247 e8Ct_5247 e8Kt_5247 e8Q_5247 e8H_5247 := by
  decide +kernel
theorem e8ca_5247 : e8cert.CheckAt ⟨5247, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5247
def e8Ct_5248 : Fin 10 → Mat 10 := ![e8C_5559, e8C_4605, e8C_3742, e8C_3741, e8C_5327, e8C_4970, e8C_5288, e8C_3749, e8C_3745, e8C_4035]
def e8Kt_5248 : Fin 10 → Fin 10 → ℕ := ![e8K_5559, e8K_4605, e8K_3742, e8K_3741, e8K_5327, e8K_4970, e8K_5288, e8K_3749, e8K_3745, e8K_4035]
theorem e8ok_5248 : CheckData e8C_5248 e8K_5248 e8P_5248 e8G_5248 e8Ct_5248 e8Kt_5248 e8Q_5248 e8H_5248 := by
  decide +kernel
theorem e8ca_5248 : e8cert.CheckAt ⟨5248, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5248
def e8Ct_5249 : Fin 10 → Mat 10 := ![e8C_5698, e8C_4137, e8C_4127, e8C_4172, e8C_5651, e8C_3743, e8C_5207, e8C_5324, e8C_5696, e8C_4302]
def e8Kt_5249 : Fin 10 → Fin 10 → ℕ := ![e8K_5698, e8K_4137, e8K_4127, e8K_4172, e8K_5651, e8K_3743, e8K_5207, e8K_5324, e8K_5696, e8K_4302]
theorem e8ok_5249 : CheckData e8C_5249 e8K_5249 e8P_5249 e8G_5249 e8Ct_5249 e8Kt_5249 e8Q_5249 e8H_5249 := by
  decide +kernel
theorem e8ca_5249 : e8cert.CheckAt ⟨5249, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5249

theorem e8chunk104 : ∀ (i : ℕ) (h : i < 5739), 5200 ≤ i → i < 5250 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_5200, e8ca_5201, e8ca_5202, e8ca_5203, e8ca_5204, e8ca_5205, e8ca_5206, e8ca_5207, e8ca_5208, e8ca_5209, e8ca_5210, e8ca_5211, e8ca_5212, e8ca_5213, e8ca_5214, e8ca_5215, e8ca_5216, e8ca_5217, e8ca_5218, e8ca_5219, e8ca_5220, e8ca_5221, e8ca_5222, e8ca_5223, e8ca_5224, e8ca_5225, e8ca_5226, e8ca_5227, e8ca_5228, e8ca_5229, e8ca_5230, e8ca_5231, e8ca_5232, e8ca_5233, e8ca_5234, e8ca_5235, e8ca_5236, e8ca_5237, e8ca_5238, e8ca_5239, e8ca_5240, e8ca_5241, e8ca_5242, e8ca_5243, e8ca_5244, e8ca_5245, e8ca_5246, e8ca_5247, e8ca_5248, e8ca_5249]

end QuiverMutation.COQ3
