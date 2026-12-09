import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 5400–5449 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_5400 : Fin 10 → Mat 10 := ![e8C_5344, e8C_4981, e8C_4961, e8C_4917, e8C_5343, e8C_4878, e8C_5356, e8C_4963, e8C_4066, e8C_4058]
def e8Kt_5400 : Fin 10 → Fin 10 → ℕ := ![e8K_5344, e8K_4981, e8K_4961, e8K_4917, e8K_5343, e8K_4878, e8K_5356, e8K_4963, e8K_4066, e8K_4058]
theorem e8ok_5400 : CheckData e8C_5400 e8K_5400 e8P_5400 e8G_5400 e8Ct_5400 e8Kt_5400 e8Q_5400 e8H_5400 := by
  decide +kernel
theorem e8ca_5400 : e8cert.CheckAt ⟨5400, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5400
def e8Ct_5401 : Fin 10 → Mat 10 := ![e8C_4619, e8C_4078, e8C_4150, e8C_4151, e8C_5240, e8C_4076, e8C_5054, e8C_5250, e8C_5558, e8C_5470]
def e8Kt_5401 : Fin 10 → Fin 10 → ℕ := ![e8K_4619, e8K_4078, e8K_4150, e8K_4151, e8K_5240, e8K_4076, e8K_5054, e8K_5250, e8K_5558, e8K_5470]
theorem e8ok_5401 : CheckData e8C_5401 e8K_5401 e8P_5401 e8G_5401 e8Ct_5401 e8Kt_5401 e8Q_5401 e8H_5401 := by
  decide +kernel
theorem e8ca_5401 : e8cert.CheckAt ⟨5401, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5401
def e8Ct_5402 : Fin 10 → Mat 10 := ![e8C_4586, e8C_4085, e8C_5403, e8C_4652, e8C_5639, e8C_4082, e8C_5549, e8C_5408, e8C_4088, e8C_5591]
def e8Kt_5402 : Fin 10 → Fin 10 → ℕ := ![e8K_4586, e8K_4085, e8K_5403, e8K_4652, e8K_5639, e8K_4082, e8K_5549, e8K_5408, e8K_4088, e8K_5591]
theorem e8ok_5402 : CheckData e8C_5402 e8K_5402 e8P_5402 e8G_5402 e8Ct_5402 e8Kt_5402 e8Q_5402 e8H_5402 := by
  decide +kernel
theorem e8ca_5402 : e8cert.CheckAt ⟨5402, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5402
def e8Ct_5403 : Fin 10 → Mat 10 := ![e8C_4717, e8C_4086, e8C_4083, e8C_4873, e8C_5634, e8C_5402, e8C_5600, e8C_5409, e8C_4089, e8C_5654]
def e8Kt_5403 : Fin 10 → Fin 10 → ℕ := ![e8K_4717, e8K_4086, e8K_4083, e8K_4873, e8K_5634, e8K_5402, e8K_5600, e8K_5409, e8K_4089, e8K_5654]
theorem e8ok_5403 : CheckData e8C_5403 e8K_5403 e8P_5403 e8G_5403 e8Ct_5403 e8Kt_5403 e8Q_5403 e8H_5403 := by
  decide +kernel
theorem e8ca_5403 : e8cert.CheckAt ⟨5403, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5403
def e8Ct_5404 : Fin 10 → Mat 10 := ![e8C_5597, e8C_5187, e8C_5713, e8C_4907, e8C_5543, e8C_4886, e8C_5537, e8C_5410, e8C_4091, e8C_4083]
def e8Kt_5404 : Fin 10 → Fin 10 → ℕ := ![e8K_5597, e8K_5187, e8K_5713, e8K_4907, e8K_5543, e8K_4886, e8K_5537, e8K_5410, e8K_4091, e8K_4083]
theorem e8ok_5404 : CheckData e8C_5404 e8K_5404 e8P_5404 e8G_5404 e8Ct_5404 e8Kt_5404 e8Q_5404 e8H_5404 := by
  decide +kernel
theorem e8ca_5404 : e8cert.CheckAt ⟨5404, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5404
def e8Ct_5405 : Fin 10 → Mat 10 := ![e8C_4091, e8C_5192, e8C_5714, e8C_5473, e8C_5594, e8C_4887, e8C_5596, e8C_4121, e8C_5597, e8C_4087]
def e8Kt_5405 : Fin 10 → Fin 10 → ℕ := ![e8K_4091, e8K_5192, e8K_5714, e8K_5473, e8K_5594, e8K_4887, e8K_5596, e8K_4121, e8K_5597, e8K_4087]
theorem e8ok_5405 : CheckData e8C_5405 e8K_5405 e8P_5405 e8G_5405 e8Ct_5405 e8Kt_5405 e8Q_5405 e8H_5405 := by
  decide +kernel
theorem e8ca_5405 : e8cert.CheckAt ⟨5405, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5405
def e8Ct_5406 : Fin 10 → Mat 10 := ![e8C_5596, e8C_4806, e8C_5256, e8C_4775, e8C_4787, e8C_5262, e8C_4091, e8C_4808, e8C_4774, e8C_4090]
def e8Kt_5406 : Fin 10 → Fin 10 → ℕ := ![e8K_5596, e8K_4806, e8K_5256, e8K_4775, e8K_4787, e8K_5262, e8K_4091, e8K_4808, e8K_4774, e8K_4090]
theorem e8ok_5406 : CheckData e8C_5406 e8K_5406 e8P_5406 e8G_5406 e8Ct_5406 e8Kt_5406 e8Q_5406 e8H_5406 := by
  decide +kernel
theorem e8ca_5406 : e8cert.CheckAt ⟨5406, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5406
def e8Ct_5407 : Fin 10 → Mat 10 := ![e8C_5714, e8C_5324, e8C_4091, e8C_4909, e8C_5565, e8C_4888, e8C_5659, e8C_4127, e8C_5713, e8C_5319]
def e8Kt_5407 : Fin 10 → Fin 10 → ℕ := ![e8K_5714, e8K_5324, e8K_4091, e8K_4909, e8K_5565, e8K_4888, e8K_5659, e8K_4127, e8K_5713, e8K_5319]
theorem e8ok_5407 : CheckData e8C_5407 e8K_5407 e8P_5407 e8G_5407 e8Ct_5407 e8Kt_5407 e8Q_5407 e8H_5407 := by
  decide +kernel
theorem e8ca_5407 : e8cert.CheckAt ⟨5407, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5407
def e8Ct_5408 : Fin 10 → Mat 10 := ![e8C_4590, e8C_4104, e8C_5409, e8C_4664, e8C_5640, e8C_4101, e8C_5378, e8C_4107, e8C_5402, e8C_5708]
def e8Kt_5408 : Fin 10 → Fin 10 → ℕ := ![e8K_4590, e8K_4104, e8K_5409, e8K_4664, e8K_5640, e8K_4101, e8K_5378, e8K_4107, e8K_5402, e8K_5708]
theorem e8ok_5408 : CheckData e8C_5408 e8K_5408 e8P_5408 e8G_5408 e8Ct_5408 e8Kt_5408 e8Q_5408 e8H_5408 := by
  decide +kernel
theorem e8ca_5408 : e8cert.CheckAt ⟨5408, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5408
def e8Ct_5409 : Fin 10 → Mat 10 := ![e8C_4733, e8C_4105, e8C_4102, e8C_4881, e8C_5635, e8C_5408, e8C_5380, e8C_4108, e8C_5403, e8C_5715]
def e8Kt_5409 : Fin 10 → Fin 10 → ℕ := ![e8K_4733, e8K_4105, e8K_4102, e8K_4881, e8K_5635, e8K_5408, e8K_5380, e8K_4108, e8K_5403, e8K_5715]
theorem e8ok_5409 : CheckData e8C_5409 e8K_5409 e8P_5409 e8G_5409 e8Ct_5409 e8Kt_5409 e8Q_5409 e8H_5409 := by
  decide +kernel
theorem e8ca_5409 : e8cert.CheckAt ⟨5409, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5409
def e8Ct_5410 : Fin 10 → Mat 10 := ![e8C_5602, e8C_5210, e8C_5716, e8C_4910, e8C_5611, e8C_4892, e8C_5349, e8C_4110, e8C_5404, e8C_4102]
def e8Kt_5410 : Fin 10 → Fin 10 → ℕ := ![e8K_5602, e8K_5210, e8K_5716, e8K_4910, e8K_5611, e8K_4892, e8K_5349, e8K_4110, e8K_5404, e8K_4102]
theorem e8ok_5410 : CheckData e8C_5410 e8K_5410 e8P_5410 e8G_5410 e8Ct_5410 e8Kt_5410 e8Q_5410 e8H_5410 := by
  decide +kernel
theorem e8ca_5410 : e8cert.CheckAt ⟨5410, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5410
def e8Ct_5411 : Fin 10 → Mat 10 := ![e8C_4110, e8C_5216, e8C_5717, e8C_5474, e8C_5657, e8C_4893, e8C_5593, e8C_5602, e8C_4121, e8C_4106]
def e8Kt_5411 : Fin 10 → Fin 10 → ℕ := ![e8K_4110, e8K_5216, e8K_5717, e8K_5474, e8K_5657, e8K_4893, e8K_5593, e8K_5602, e8K_4121, e8K_4106]
theorem e8ok_5411 : CheckData e8C_5411 e8K_5411 e8P_5411 e8G_5411 e8Ct_5411 e8Kt_5411 e8Q_5411 e8H_5411 := by
  decide +kernel
theorem e8ca_5411 : e8cert.CheckAt ⟨5411, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5411
def e8Ct_5412 : Fin 10 → Mat 10 := ![e8C_4567, e8C_4114, e8C_5413, e8C_5536, e8C_5642, e8C_5398, e8C_4107, e8C_5541, e8C_4122, e8C_5709]
def e8Kt_5412 : Fin 10 → Fin 10 → ℕ := ![e8K_4567, e8K_4114, e8K_5413, e8K_5536, e8K_5642, e8K_5398, e8K_4107, e8K_5541, e8K_4122, e8K_5709]
theorem e8ok_5412 : CheckData e8C_5412 e8K_5412 e8P_5412 e8G_5412 e8Ct_5412 e8Kt_5412 e8Q_5412 e8H_5412 := by
  decide +kernel
theorem e8ca_5412 : e8cert.CheckAt ⟨5412, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5412
def e8Ct_5413 : Fin 10 → Mat 10 := ![e8C_4742, e8C_4115, e8C_4533, e8C_5381, e8C_5533, e8C_5412, e8C_4108, e8C_4565, e8C_4123, e8C_5526]
def e8Kt_5413 : Fin 10 → Fin 10 → ℕ := ![e8K_4742, e8K_4115, e8K_4533, e8K_5381, e8K_5533, e8K_5412, e8K_4108, e8K_4565, e8K_4123, e8K_5526]
theorem e8ok_5413 : CheckData e8C_5413 e8K_5413 e8P_5413 e8G_5413 e8Ct_5413 e8Kt_5413 e8Q_5413 e8H_5413 := by
  decide +kernel
theorem e8ca_5413 : e8cert.CheckAt ⟨5413, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5413
def e8Ct_5414 : Fin 10 → Mat 10 := ![e8C_5607, e8C_5418, e8C_5416, e8C_5347, e8C_5705, e8C_5337, e8C_5526, e8C_5715, e8C_4124, e8C_4108]
def e8Kt_5414 : Fin 10 → Fin 10 → ℕ := ![e8K_5607, e8K_5418, e8K_5416, e8K_5347, e8K_5705, e8K_5337, e8K_5526, e8K_5715, e8K_4124, e8K_4108]
theorem e8ok_5414 : CheckData e8C_5414 e8K_5414 e8P_5414 e8G_5414 e8Ct_5414 e8Kt_5414 e8Q_5414 e8H_5414 := by
  decide +kernel
theorem e8ca_5414 : e8cert.CheckAt ⟨5414, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5414
def e8Ct_5415 : Fin 10 → Mat 10 := ![e8C_5593, e8C_5226, e8C_4535, e8C_4913, e8C_4674, e8C_5356, e8C_4110, e8C_4923, e8C_4126, e8C_4109]
def e8Kt_5415 : Fin 10 → Fin 10 → ℕ := ![e8K_5593, e8K_5226, e8K_4535, e8K_4913, e8K_4674, e8K_5356, e8K_4110, e8K_4923, e8K_4126, e8K_4109]
theorem e8ok_5415 : CheckData e8C_5415 e8K_5415 e8P_5415 e8G_5415 e8Ct_5415 e8Kt_5415 e8Q_5415 e8H_5415 := by
  decide +kernel
theorem e8ca_5415 : e8cert.CheckAt ⟨5415, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5415
def e8Ct_5416 : Fin 10 → Mat 10 := ![e8C_5717, e8C_5696, e8C_4110, e8C_4911, e8C_5582, e8C_4894, e8C_5527, e8C_5716, e8C_4127, e8C_5414]
def e8Kt_5416 : Fin 10 → Fin 10 → ℕ := ![e8K_5717, e8K_5696, e8K_4110, e8K_4911, e8K_5582, e8K_4894, e8K_5527, e8K_5716, e8K_4127, e8K_5414]
theorem e8ok_5416 : CheckData e8C_5416 e8K_5416 e8P_5416 e8G_5416 e8Ct_5416 e8Kt_5416 e8Q_5416 e8H_5416 := by
  decide +kernel
theorem e8ca_5416 : e8cert.CheckAt ⟨5416, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5416
def e8Ct_5417 : Fin 10 → Mat 10 := ![e8C_5181, e8C_5528, e8C_4531, e8C_5148, e8C_5052, e8C_4197, e8C_4116, e8C_4561, e8C_4136, e8C_4115]
def e8Kt_5417 : Fin 10 → Fin 10 → ℕ := ![e8K_5181, e8K_5528, e8K_4531, e8K_5148, e8K_5052, e8K_4197, e8K_4116, e8K_4561, e8K_4136, e8K_4115]
theorem e8ok_5417 : CheckData e8C_5417 e8K_5417 e8P_5417 e8G_5417 e8Ct_5417 e8Kt_5417 e8Q_5417 e8H_5417 := by
  decide +kernel
theorem e8ca_5417 : e8cert.CheckAt ⟨5417, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5417
def e8Ct_5418 : Fin 10 → Mat 10 := ![e8C_5681, e8C_4116, e8C_5696, e8C_4297, e8C_5322, e8C_4196, e8C_5528, e8C_5655, e8C_4137, e8C_5414]
def e8Kt_5418 : Fin 10 → Fin 10 → ℕ := ![e8K_5681, e8K_4116, e8K_5696, e8K_4297, e8K_5322, e8K_4196, e8K_5528, e8K_5655, e8K_4137, e8K_5414]
theorem e8ok_5418 : CheckData e8C_5418 e8K_5418 e8P_5418 e8G_5418 e8Ct_5418 e8Kt_5418 e8Q_5418 e8H_5418 := by
  decide +kernel
theorem e8ca_5418 : e8cert.CheckAt ⟨5418, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5418
def e8Ct_5419 : Fin 10 → Mat 10 := ![e8C_4124, e8C_5298, e8C_5421, e8C_4749, e8C_5702, e8C_5296, e8C_5616, e8C_5601, e8C_5607, e8C_4119]
def e8Kt_5419 : Fin 10 → Fin 10 → ℕ := ![e8K_4124, e8K_5298, e8K_5421, e8K_4749, e8K_5702, e8K_5296, e8K_5616, e8K_5601, e8K_5607, e8K_4119]
theorem e8ok_5419 : CheckData e8C_5419 e8K_5419 e8P_5419 e8G_5419 e8Ct_5419 e8Kt_5419 e8Q_5419 e8H_5419 := by
  decide +kernel
theorem e8ca_5419 : e8cert.CheckAt ⟨5419, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5419
def e8Ct_5420 : Fin 10 → Mat 10 := ![e8C_4126, e8C_5241, e8C_5190, e8C_5472, e8C_5648, e8C_4828, e8C_4121, e8C_4827, e8C_5593, e8C_4120]
def e8Kt_5420 : Fin 10 → Fin 10 → ℕ := ![e8K_4126, e8K_5241, e8K_5190, e8K_5472, e8K_5648, e8K_4828, e8K_4121, e8K_4827, e8K_5593, e8K_4120]
theorem e8ok_5420 : CheckData e8C_5420 e8K_5420 e8P_5420 e8G_5420 e8Ct_5420 e8Kt_5420 e8Q_5420 e8H_5420 := by
  decide +kernel
theorem e8ca_5420 : e8cert.CheckAt ⟨5420, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5420
def e8Ct_5421 : Fin 10 → Mat 10 := ![e8C_4127, e8C_5698, e8C_4121, e8C_5475, e8C_5658, e8C_4896, e8C_5682, e8C_5714, e8C_5717, e8C_5419]
def e8Kt_5421 : Fin 10 → Fin 10 → ℕ := ![e8K_4127, e8K_5698, e8K_4121, e8K_5475, e8K_5658, e8K_4896, e8K_5682, e8K_5714, e8K_5717, e8K_5419]
theorem e8ok_5421 : CheckData e8C_5421 e8K_5421 e8P_5421 e8G_5421 e8Ct_5421 e8Kt_5421 e8Q_5421 e8H_5421 := by
  decide +kernel
theorem e8ca_5421 : e8cert.CheckAt ⟨5421, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5421
def e8Ct_5422 : Fin 10 → Mat 10 := ![e8C_4553, e8C_4133, e8C_5423, e8C_4122, e8C_4714, e8C_4290, e8C_4287, e8C_4713, e8C_5536, e8C_5523]
def e8Kt_5422 : Fin 10 → Fin 10 → ℕ := ![e8K_4553, e8K_4133, e8K_5423, e8K_4122, e8K_4714, e8K_4290, e8K_4287, e8K_4713, e8K_5536, e8K_5523]
theorem e8ok_5422 : CheckData e8C_5422 e8K_5422 e8P_5422 e8G_5422 e8Ct_5422 e8Kt_5422 e8Q_5422 e8H_5422 := by
  decide +kernel
theorem e8ca_5422 : e8cert.CheckAt ⟨5422, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5422
def e8Ct_5423 : Fin 10 → Mat 10 := ![e8C_4752, e8C_4135, e8C_4129, e8C_4123, e8C_4730, e8C_5422, e8C_4128, e8C_4729, e8C_5381, e8C_5612]
def e8Kt_5423 : Fin 10 → Fin 10 → ℕ := ![e8K_4752, e8K_4135, e8K_4129, e8K_4123, e8K_4730, e8K_5422, e8K_4128, e8K_4729, e8K_5381, e8K_5612]
theorem e8ok_5423 : CheckData e8C_5423 e8K_5423 e8P_5423 e8G_5423 e8Ct_5423 e8Kt_5423 e8Q_5423 e8H_5423 := by
  decide +kernel
theorem e8ca_5423 : e8cert.CheckAt ⟨5423, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5423
def e8Ct_5424 : Fin 10 → Mat 10 := ![e8C_4843, e8C_4330, e8C_4544, e8C_4147, e8C_4279, e8C_5385, e8C_4157, e8C_5399, e8C_5504, e8C_5425]
def e8Kt_5424 : Fin 10 → Fin 10 → ℕ := ![e8K_4843, e8K_4330, e8K_4544, e8K_4147, e8K_4279, e8K_5385, e8K_4157, e8K_5399, e8K_5504, e8K_5425]
theorem e8ok_5424 : CheckData e8C_5424 e8K_5424 e8P_5424 e8G_5424 e8Ct_5424 e8Kt_5424 e8Q_5424 e8H_5424 := by
  decide +kernel
theorem e8ca_5424 : e8cert.CheckAt ⟨5424, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5424
def e8Ct_5425 : Fin 10 → Mat 10 := ![e8C_4734, e8C_5287, e8C_5263, e8C_4849, e8C_5261, e8C_5387, e8C_5424, e8C_4788, e8C_5436, e8C_4158]
def e8Kt_5425 : Fin 10 → Fin 10 → ℕ := ![e8K_4734, e8K_5287, e8K_5263, e8K_4849, e8K_5261, e8K_5387, e8K_5424, e8K_4788, e8K_5436, e8K_4158]
theorem e8ok_5425 : CheckData e8C_5425 e8K_5425 e8P_5425 e8G_5425 e8Ct_5425 e8Kt_5425 e8Q_5425 e8H_5425 := by
  decide +kernel
theorem e8ca_5425 : e8cert.CheckAt ⟨5425, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5425
def e8Ct_5426 : Fin 10 → Mat 10 := ![e8C_5497, e8C_4191, e8C_4478, e8C_5143, e8C_5330, e8C_4265, e8C_5428, e8C_5062, e8C_4167, e8C_5075]
def e8Kt_5426 : Fin 10 → Fin 10 → ℕ := ![e8K_5497, e8K_4191, e8K_4478, e8K_5143, e8K_5330, e8K_4265, e8K_5428, e8K_5062, e8K_4167, e8K_5075]
theorem e8ok_5426 : CheckData e8C_5426 e8K_5426 e8P_5426 e8G_5426 e8Ct_5426 e8Kt_5426 e8Q_5426 e8H_5426 := by
  decide +kernel
theorem e8ca_5426 : e8cert.CheckAt ⟨5426, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5426
def e8Ct_5427 : Fin 10 → Mat 10 := ![e8C_4461, e8C_5058, e8C_4479, e8C_4470, e8C_4434, e8C_4521, e8C_5057, e8C_5156, e8C_4515, e8C_4167]
def e8Kt_5427 : Fin 10 → Fin 10 → ℕ := ![e8K_4461, e8K_5058, e8K_4479, e8K_4470, e8K_4434, e8K_4521, e8K_5057, e8K_5156, e8K_4515, e8K_4167]
theorem e8ok_5427 : CheckData e8C_5427 e8K_5427 e8P_5427 e8G_5427 e8Ct_5427 e8Kt_5427 e8Q_5427 e8H_5427 := by
  decide +kernel
theorem e8ca_5427 : e8cert.CheckAt ⟨5427, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5427
def e8Ct_5428 : Fin 10 → Mat 10 := ![e8C_5498, e8C_4193, e8C_4480, e8C_5149, e8C_5340, e8C_4217, e8C_4168, e8C_4218, e8C_5426, e8C_5100]
def e8Kt_5428 : Fin 10 → Fin 10 → ℕ := ![e8K_5498, e8K_4193, e8K_4480, e8K_5149, e8K_5340, e8K_4217, e8K_4168, e8K_4218, e8K_5426, e8K_5100]
theorem e8ok_5428 : CheckData e8C_5428 e8K_5428 e8P_5428 e8G_5428 e8Ct_5428 e8Kt_5428 e8Q_5428 e8H_5428 := by
  decide +kernel
theorem e8ca_5428 : e8cert.CheckAt ⟨5428, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5428
def e8Ct_5429 : Fin 10 → Mat 10 := ![e8C_5499, e8C_4685, e8C_4481, e8C_5599, e8C_5718, e8C_5334, e8C_5677, e8C_5431, e8C_4169, e8C_4168]
def e8Kt_5429 : Fin 10 → Fin 10 → ℕ := ![e8K_5499, e8K_4685, e8K_4481, e8K_5599, e8K_5718, e8K_5334, e8K_5677, e8K_5431, e8K_4169, e8K_4168]
theorem e8ok_5429 : CheckData e8C_5429 e8K_5429 e8P_5429 e8G_5429 e8Ct_5429 e8Kt_5429 e8Q_5429 e8H_5429 := by
  decide +kernel
theorem e8ca_5429 : e8cert.CheckAt ⟨5429, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5429
def e8Ct_5430 : Fin 10 → Mat 10 := ![e8C_5311, e8C_5324, e8C_5313, e8C_5700, e8C_4169, e8C_4888, e8C_5312, e8C_4172, e8C_5718, e8C_5194]
def e8Kt_5430 : Fin 10 → Fin 10 → ℕ := ![e8K_5311, e8K_5324, e8K_5313, e8K_5700, e8K_4169, e8K_4888, e8K_5312, e8K_4172, e8K_5718, e8K_5194]
theorem e8ok_5430 : CheckData e8C_5430 e8K_5430 e8P_5430 e8G_5430 e8Ct_5430 e8Kt_5430 e8Q_5430 e8H_5430 := by
  decide +kernel
theorem e8ca_5430 : e8cert.CheckAt ⟨5430, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5430
def e8Ct_5431 : Fin 10 → Mat 10 := ![e8C_5500, e8C_5442, e8C_4483, e8C_5604, e8C_5719, e8C_5336, e8C_5522, e8C_4171, e8C_5429, e8C_4170]
def e8Kt_5431 : Fin 10 → Fin 10 → ℕ := ![e8K_5500, e8K_5442, e8K_4483, e8K_5604, e8K_5719, e8K_5336, e8K_5522, e8K_4171, e8K_5429, e8K_4170]
theorem e8ok_5431 : CheckData e8C_5431 e8K_5431 e8P_5431 e8G_5431 e8Ct_5431 e8Kt_5431 e8Q_5431 e8H_5431 := by
  decide +kernel
theorem e8ca_5431 : e8cert.CheckAt ⟨5431, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5431
def e8Ct_5432 : Fin 10 → Mat 10 := ![e8C_5501, e8C_5696, e8C_5318, e8C_5701, e8C_4171, e8C_4894, e8C_5598, e8C_5719, e8C_4172, e8C_5220]
def e8Kt_5432 : Fin 10 → Fin 10 → ℕ := ![e8K_5501, e8K_5696, e8K_5318, e8K_5701, e8K_4171, e8K_4894, e8K_5598, e8K_5719, e8K_4172, e8K_5220]
theorem e8ok_5432 : CheckData e8C_5432 e8K_5432 e8P_5432 e8G_5432 e8Ct_5432 e8Kt_5432 e8Q_5432 e8H_5432 := by
  decide +kernel
theorem e8ca_5432 : e8cert.CheckAt ⟨5432, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5432
def e8Ct_5433 : Fin 10 → Mat 10 := ![e8C_5502, e8C_5523, e8C_4484, e8C_5605, e8C_5598, e8C_5338, e8C_4171, e8C_4719, e8C_4173, e8C_4718]
def e8Kt_5433 : Fin 10 → Fin 10 → ℕ := ![e8K_5502, e8K_5523, e8K_4484, e8K_5605, e8K_5598, e8K_5338, e8K_4171, e8K_4719, e8K_4173, e8K_4718]
theorem e8ok_5433 : CheckData e8C_5433 e8K_5433 e8P_5433 e8G_5433 e8Ct_5433 e8Kt_5433 e8Q_5433 e8H_5433 := by
  decide +kernel
theorem e8ca_5433 : e8cert.CheckAt ⟨5433, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5433
def e8Ct_5434 : Fin 10 → Mat 10 := ![e8C_5154, e8C_5689, e8C_5323, e8C_5680, e8C_4173, e8C_4898, e8C_4172, e8C_5153, e8C_5598, e8C_5152]
def e8Kt_5434 : Fin 10 → Fin 10 → ℕ := ![e8K_5154, e8K_5689, e8K_5323, e8K_5680, e8K_4173, e8K_4898, e8K_4172, e8K_5153, e8K_5598, e8K_5152]
theorem e8ok_5434 : CheckData e8C_5434 e8K_5434 e8P_5434 e8G_5434 e8Ct_5434 e8Kt_5434 e8Q_5434 e8H_5434 := by
  decide +kernel
theorem e8ca_5434 : e8cert.CheckAt ⟨5434, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5434
def e8Ct_5435 : Fin 10 → Mat 10 := ![e8C_4218, e8C_4173, e8C_5446, e8C_5488, e8C_5206, e8C_5340, e8C_4198, e8C_4199, e8C_5523, e8C_4188]
def e8Kt_5435 : Fin 10 → Fin 10 → ℕ := ![e8K_4218, e8K_4173, e8K_5446, e8K_5488, e8K_5206, e8K_5340, e8K_4198, e8K_4199, e8K_5523, e8K_4188]
theorem e8ok_5435 : CheckData e8C_5435 e8K_5435 e8P_5435 e8G_5435 e8Ct_5435 e8Kt_5435 e8Q_5435 e8H_5435 := by
  decide +kernel
theorem e8ca_5435 : e8cert.CheckAt ⟨5435, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5435
def e8Ct_5436 : Fin 10 → Mat 10 := ![e8C_5504, e8C_5443, e8C_4490, e8C_5425, e8C_4844, e8C_5329, e8C_4718, e8C_4635, e8C_4176, e8C_4175]
def e8Kt_5436 : Fin 10 → Fin 10 → ℕ := ![e8K_5504, e8K_5443, e8K_4490, e8K_5425, e8K_4844, e8K_5329, e8K_4718, e8K_4635, e8K_4176, e8K_4175]
theorem e8ok_5436 : CheckData e8C_5436 e8K_5436 e8P_5436 e8G_5436 e8Ct_5436 e8Kt_5436 e8Q_5436 e8H_5436 := by
  decide +kernel
theorem e8ca_5436 : e8cert.CheckAt ⟨5436, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5436
def e8Ct_5437 : Fin 10 → Mat 10 := ![e8C_4969, e8C_4984, e8C_4493, e8C_4970, e8C_4323, e8C_5327, e8C_4521, e8C_5253, e8C_4540, e8C_4177]
def e8Kt_5437 : Fin 10 → Fin 10 → ℕ := ![e8K_4969, e8K_4984, e8K_4493, e8K_4970, e8K_4323, e8K_5327, e8K_4521, e8K_5253, e8K_4540, e8K_4177]
theorem e8ok_5437 : CheckData e8C_5437 e8K_5437 e8P_5437 e8G_5437 e8Ct_5437 e8Kt_5437 e8Q_5437 e8H_5437 := by
  decide +kernel
theorem e8ca_5437 : e8cert.CheckAt ⟨5437, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5437
def e8Ct_5438 : Fin 10 → Mat 10 := ![e8C_5507, e8C_4210, e8C_4495, e8C_5278, e8C_5442, e8C_4181, e8C_4217, e8C_4686, e8C_4265, e8C_4683]
def e8Kt_5438 : Fin 10 → Fin 10 → ℕ := ![e8K_5507, e8K_4210, e8K_4495, e8K_5278, e8K_5442, e8K_4181, e8K_4217, e8K_4686, e8K_4265, e8K_4683]
theorem e8ok_5438 : CheckData e8C_5438 e8K_5438 e8P_5438 e8G_5438 e8Ct_5438 e8Kt_5438 e8Q_5438 e8H_5438 := by
  decide +kernel
theorem e8ca_5438 : e8cert.CheckAt ⟨5438, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5438
def e8Ct_5439 : Fin 10 → Mat 10 := ![e8C_4954, e8C_4433, e8C_5260, e8C_4283, e8C_4185, e8C_4431, e8C_5259, e8C_5228, e8C_4281, e8C_4797]
def e8Kt_5439 : Fin 10 → Fin 10 → ℕ := ![e8K_4954, e8K_4433, e8K_5260, e8K_4283, e8K_4185, e8K_4431, e8K_5259, e8K_5228, e8K_4281, e8K_4797]
theorem e8ok_5439 : CheckData e8C_5439 e8K_5439 e8P_5439 e8G_5439 e8Ct_5439 e8Kt_5439 e8Q_5439 e8H_5439 := by
  decide +kernel
theorem e8ca_5439 : e8cert.CheckAt ⟨5439, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5439
def e8Ct_5440 : Fin 10 → Mat 10 := ![e8C_5496, e8C_4187, e8C_5444, e8C_5121, e8C_4655, e8C_5443, e8C_5523, e8C_4713, e8C_4188, e8C_4718]
def e8Kt_5440 : Fin 10 → Fin 10 → ℕ := ![e8K_5496, e8K_4187, e8K_5444, e8K_5121, e8K_4655, e8K_5443, e8K_5523, e8K_4713, e8K_4188, e8K_4718]
theorem e8ok_5440 : CheckData e8C_5440 e8K_5440 e8P_5440 e8G_5440 e8Ct_5440 e8Kt_5440 e8Q_5440 e8H_5440 := by
  decide +kernel
theorem e8ca_5440 : e8cert.CheckAt ⟨5440, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5440
def e8Ct_5441 : Fin 10 → Mat 10 := ![e8C_5040, e8C_4655, e8C_5272, e8C_5120, e8C_4187, e8C_4530, e8C_4531, e8C_4558, e8C_4189, e8C_5067]
def e8Kt_5441 : Fin 10 → Fin 10 → ℕ := ![e8K_5040, e8K_4655, e8K_5272, e8K_5120, e8K_4187, e8K_4530, e8K_4531, e8K_4558, e8K_4189, e8K_5067]
theorem e8ok_5441 : CheckData e8C_5441 e8K_5441 e8P_5441 e8G_5441 e8Ct_5441 e8Kt_5441 e8Q_5441 e8H_5441 := by
  decide +kernel
theorem e8ca_5441 : e8cert.CheckAt ⟨5441, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5441
def e8Ct_5442 : Fin 10 → Mat 10 := ![e8C_4682, e8C_4195, e8C_5438, e8C_5173, e8C_5655, e8C_5708, e8C_4859, e8C_4196, e8C_4685, e8C_5431]
def e8Kt_5442 : Fin 10 → Fin 10 → ℕ := ![e8K_4682, e8K_4195, e8K_5438, e8K_5173, e8K_5655, e8K_5708, e8K_4859, e8K_4196, e8K_4685, e8K_5431]
theorem e8ok_5442 : CheckData e8C_5442 e8K_5442 e8P_5442 e8G_5442 e8Ct_5442 e8Kt_5442 e8Q_5442 e8H_5442 := by
  decide +kernel
theorem e8ca_5442 : e8cert.CheckAt ⟨5442, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5442
def e8Ct_5443 : Fin 10 → Mat 10 := ![e8C_5495, e8C_4204, e8C_4285, e8C_5263, e8C_5271, e8C_5707, e8C_5440, e8C_4944, e8C_4205, e8C_5436]
def e8Kt_5443 : Fin 10 → Fin 10 → ℕ := ![e8K_5495, e8K_4204, e8K_4285, e8K_5263, e8K_5271, e8K_5707, e8K_5440, e8K_4944, e8K_4205, e8K_5436]
theorem e8ok_5443 : CheckData e8C_5443 e8K_5443 e8P_5443 e8G_5443 e8Ct_5443 e8Kt_5443 e8Q_5443 e8H_5443 := by
  decide +kernel
theorem e8ca_5443 : e8cert.CheckAt ⟨5443, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5443
def e8Ct_5444 : Fin 10 → Mat 10 := ![e8C_5002, e8C_4212, e8C_4497, e8C_4233, e8C_4662, e8C_4285, e8C_5342, e8C_5455, e8C_4213, e8C_5440]
def e8Kt_5444 : Fin 10 → Fin 10 → ℕ := ![e8K_5002, e8K_4212, e8K_4497, e8K_4233, e8K_4662, e8K_4285, e8K_5342, e8K_5455, e8K_4213, e8K_5440]
theorem e8ok_5444 : CheckData e8C_5444 e8K_5444 e8P_5444 e8G_5444 e8Ct_5444 e8Kt_5444 e8Q_5444 e8H_5444 := by
  decide +kernel
theorem e8ca_5444 : e8cert.CheckAt ⟨5444, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5444
def e8Ct_5445 : Fin 10 → Mat 10 := ![e8C_4398, e8C_4214, e8C_4659, e8C_5456, e8C_4213, e8C_4260, e8C_4248, e8C_4249, e8C_4662, e8C_5221]
def e8Kt_5445 : Fin 10 → Fin 10 → ℕ := ![e8K_4398, e8K_4214, e8K_4659, e8K_5456, e8K_4213, e8K_4260, e8K_4248, e8K_4249, e8K_4662, e8K_5221]
theorem e8ok_5445 : CheckData e8C_5445 e8K_5445 e8P_5445 e8G_5445 e8Ct_5445 e8Kt_5445 e8Q_5445 e8H_5445 := by
  decide +kernel
theorem e8ca_5445 : e8cert.CheckAt ⟨5445, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5445
def e8Ct_5446 : Fin 10 → Mat 10 := ![e8C_4485, e8C_5435, e8C_4485, e8C_5458, e8C_5458, e8C_5342, e8C_4213, e8C_4213, e8C_5342, e8C_5435]
def e8Kt_5446 : Fin 10 → Fin 10 → ℕ := ![e8K_4485, e8K_5435, e8K_4485, e8K_5458, e8K_5458, e8K_5342, e8K_4213, e8K_4213, e8K_5342, e8K_5435]
theorem e8ok_5446 : CheckData e8C_5446 e8K_5446 e8P_5446 e8G_5446 e8Ct_5446 e8Kt_5446 e8Q_5446 e8H_5446 := by
  decide +kernel
theorem e8ca_5446 : e8cert.CheckAt ⟨5446, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5446
def e8Ct_5447 : Fin 10 → Mat 10 := ![e8C_4499, e8C_4215, e8C_4499, e8C_4249, e8C_4249, e8C_4267, e8C_4213, e8C_4213, e8C_4267, e8C_4215]
def e8Kt_5447 : Fin 10 → Fin 10 → ℕ := ![e8K_4499, e8K_4215, e8K_4499, e8K_4249, e8K_4249, e8K_4267, e8K_4213, e8K_4213, e8K_4267, e8K_4215]
theorem e8ok_5447 : CheckData e8C_5447 e8K_5447 e8P_5447 e8G_5447 e8Ct_5447 e8Kt_5447 e8Q_5447 e8H_5447 := by
  decide +kernel
theorem e8ca_5447 : e8cert.CheckAt ⟨5447, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5447
def e8Ct_5448 : Fin 10 → Mat 10 := ![e8C_5113, e8C_4219, e8C_4500, e8C_4281, e8C_5018, e8C_4281, e8C_5112, e8C_5113, e8C_5112, e8C_5018]
def e8Kt_5448 : Fin 10 → Fin 10 → ℕ := ![e8K_5113, e8K_4219, e8K_4500, e8K_4281, e8K_5018, e8K_4281, e8K_5112, e8K_5113, e8K_5112, e8K_5018]
theorem e8ok_5448 : CheckData e8C_5448 e8K_5448 e8P_5448 e8G_5448 e8Ct_5448 e8Kt_5448 e8Q_5448 e8H_5448 := by
  decide +kernel
theorem e8ca_5448 : e8cert.CheckAt ⟨5448, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5448
def e8Ct_5449 : Fin 10 → Mat 10 := ![e8C_5130, e8C_5341, e8C_5186, e8C_5667, e8C_5139, e8C_5131, e8C_4224, e8C_5134, e8C_4228, e8C_5053]
def e8Kt_5449 : Fin 10 → Fin 10 → ℕ := ![e8K_5130, e8K_5341, e8K_5186, e8K_5667, e8K_5139, e8K_5131, e8K_4224, e8K_5134, e8K_4228, e8K_5053]
theorem e8ok_5449 : CheckData e8C_5449 e8K_5449 e8P_5449 e8G_5449 e8Ct_5449 e8Kt_5449 e8Q_5449 e8H_5449 := by
  decide +kernel
theorem e8ca_5449 : e8cert.CheckAt ⟨5449, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5449

theorem e8chunk108 : ∀ (i : ℕ) (h : i < 5739), 5400 ≤ i → i < 5450 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_5400, e8ca_5401, e8ca_5402, e8ca_5403, e8ca_5404, e8ca_5405, e8ca_5406, e8ca_5407, e8ca_5408, e8ca_5409, e8ca_5410, e8ca_5411, e8ca_5412, e8ca_5413, e8ca_5414, e8ca_5415, e8ca_5416, e8ca_5417, e8ca_5418, e8ca_5419, e8ca_5420, e8ca_5421, e8ca_5422, e8ca_5423, e8ca_5424, e8ca_5425, e8ca_5426, e8ca_5427, e8ca_5428, e8ca_5429, e8ca_5430, e8ca_5431, e8ca_5432, e8ca_5433, e8ca_5434, e8ca_5435, e8ca_5436, e8ca_5437, e8ca_5438, e8ca_5439, e8ca_5440, e8ca_5441, e8ca_5442, e8ca_5443, e8ca_5444, e8ca_5445, e8ca_5446, e8ca_5447, e8ca_5448, e8ca_5449]

end QuiverMutation.COQ3
