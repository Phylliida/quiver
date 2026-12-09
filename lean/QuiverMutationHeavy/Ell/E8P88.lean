import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4400–4449 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4400 : Fin 10 → Mat 10 := ![e8C_5132, e8C_4760, e8C_4282, e8C_2851, e8C_3420, e8C_3922, e8C_3890, e8C_3622, e8C_2854, e8C_3612]
def e8Kt_4400 : Fin 10 → Fin 10 → ℕ := ![e8K_5132, e8K_4760, e8K_4282, e8K_2851, e8K_3420, e8K_3922, e8K_3890, e8K_3622, e8K_2854, e8K_3612]
theorem e8ok_4400 : CheckData e8C_4400 e8K_4400 e8P_4400 e8G_4400 e8Ct_4400 e8Kt_4400 e8Q_4400 e8H_4400 := by
  decide +kernel
theorem e8ca_4400 : e8cert.CheckAt ⟨4400, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4400
def e8Ct_4401 : Fin 10 → Mat 10 := ![e8C_5219, e8C_4761, e8C_4486, e8C_3755, e8C_3425, e8C_4385, e8C_4130, e8C_2851, e8C_4407, e8C_3737]
def e8Kt_4401 : Fin 10 → Fin 10 → ℕ := ![e8K_5219, e8K_4761, e8K_4486, e8K_3755, e8K_3425, e8K_4385, e8K_4130, e8K_2851, e8K_4407, e8K_3737]
theorem e8ok_4401 : CheckData e8C_4401 e8K_4401 e8P_4401 e8G_4401 e8Ct_4401 e8Kt_4401 e8Q_4401 e8H_4401 := by
  decide +kernel
theorem e8ca_4401 : e8cert.CheckAt ⟨4401, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4401
def e8Ct_4402 : Fin 10 → Mat 10 := ![e8C_5236, e8C_4879, e8C_5300, e8C_2852, e8C_3442, e8C_3659, e8C_3898, e8C_4823, e8C_4726, e8C_2983]
def e8Kt_4402 : Fin 10 → Fin 10 → ℕ := ![e8K_5236, e8K_4879, e8K_5300, e8K_2852, e8K_3442, e8K_3659, e8K_3898, e8K_4823, e8K_4726, e8K_2983]
theorem e8ok_4402 : CheckData e8C_4402 e8K_4402 e8P_4402 e8G_4402 e8Ct_4402 e8Kt_4402 e8Q_4402 e8H_4402 := by
  decide +kernel
theorem e8ca_4402 : e8cert.CheckAt ⟨4402, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4402
def e8Ct_4403 : Fin 10 → Mat 10 := ![e8C_4618, e8C_3852, e8C_3857, e8C_3238, e8C_3443, e8C_2930, e8C_4394, e8C_2852, e8C_4520, e8C_2984]
def e8Kt_4403 : Fin 10 → Fin 10 → ℕ := ![e8K_4618, e8K_3852, e8K_3857, e8K_3238, e8K_3443, e8K_2930, e8K_4394, e8K_2852, e8K_4520, e8K_2984]
theorem e8ok_4403 : CheckData e8C_4403 e8K_4403 e8P_4403 e8G_4403 e8Ct_4403 e8Kt_4403 e8Q_4403 e8H_4403 := by
  decide +kernel
theorem e8ca_4403 : e8cert.CheckAt ⟨4403, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4403
def e8Ct_4404 : Fin 10 → Mat 10 := ![e8C_5243, e8C_3855, e8C_2854, e8C_2853, e8C_3421, e8C_3923, e8C_5300, e8C_3854, e8C_4282, e8C_4368]
def e8Kt_4404 : Fin 10 → Fin 10 → ℕ := ![e8K_5243, e8K_3855, e8K_2854, e8K_2853, e8K_3421, e8K_3923, e8K_5300, e8K_3854, e8K_4282, e8K_4368]
theorem e8ok_4404 : CheckData e8C_4404 e8K_4404 e8P_4404 e8G_4404 e8Ct_4404 e8Kt_4404 e8Q_4404 e8H_4404 := by
  decide +kernel
theorem e8ca_4404 : e8cert.CheckAt ⟨4404, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4404
def e8Ct_4405 : Fin 10 → Mat 10 := ![e8C_5244, e8C_3389, e8C_3396, e8C_4406, e8C_3419, e8C_3921, e8C_3889, e8C_2854, e8C_3821, e8C_3813]
def e8Kt_4405 : Fin 10 → Fin 10 → ℕ := ![e8K_5244, e8K_3389, e8K_3396, e8K_4406, e8K_3419, e8K_3921, e8K_3889, e8K_2854, e8K_3821, e8K_3813]
theorem e8ok_4405 : CheckData e8C_4405 e8K_4405 e8P_4405 e8G_4405 e8Ct_4405 e8Kt_4405 e8Q_4405 e8H_4405 := by
  decide +kernel
theorem e8ca_4405 : e8cert.CheckAt ⟨4405, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4405
def e8Ct_4406 : Fin 10 → Mat 10 := ![e8C_4429, e8C_4427, e8C_4423, e8C_2855, e8C_3422, e8C_4388, e8C_4160, e8C_4405, e8C_3466, e8C_2879]
def e8Kt_4406 : Fin 10 → Fin 10 → ℕ := ![e8K_4429, e8K_4427, e8K_4423, e8K_2855, e8K_3422, e8K_4388, e8K_4160, e8K_4405, e8K_3466, e8K_2879]
theorem e8ok_4406 : CheckData e8C_4406 e8K_4406 e8P_4406 e8G_4406 e8Ct_4406 e8Kt_4406 e8Q_4406 e8H_4406 := by
  decide +kernel
theorem e8ca_4406 : e8cert.CheckAt ⟨4406, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4406
def e8Ct_4407 : Fin 10 → Mat 10 := ![e8C_4401, e8C_4396, e8C_4389, e8C_3423, e8C_3423, e8C_4389, e8C_4396, e8C_4401, e8C_2855, e8C_2855]
def e8Kt_4407 : Fin 10 → Fin 10 → ℕ := ![e8K_4401, e8K_4396, e8K_4389, e8K_3423, e8K_3423, e8K_4389, e8K_4396, e8K_4401, e8K_2855, e8K_2855]
theorem e8ok_4407 : CheckData e8C_4407 e8K_4407 e8P_4407 e8G_4407 e8Ct_4407 e8Kt_4407 e8Q_4407 e8H_4407 := by
  decide +kernel
theorem e8ca_4407 : e8cert.CheckAt ⟨4407, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4407
def e8Ct_4408 : Fin 10 → Mat 10 := ![e8C_3188, e8C_2860, e8C_4274, e8C_4636, e8C_5258, e8C_4662, e8C_2858, e8C_5455, e8C_2856, e8C_3097]
def e8Kt_4408 : Fin 10 → Fin 10 → ℕ := ![e8K_3188, e8K_2860, e8K_4274, e8K_4636, e8K_5258, e8K_4662, e8K_2858, e8K_5455, e8K_2856, e8K_3097]
theorem e8ok_4408 : CheckData e8C_4408 e8K_4408 e8P_4408 e8G_4408 e8Ct_4408 e8Kt_4408 e8Q_4408 e8H_4408 := by
  decide +kernel
theorem e8ca_4408 : e8cert.CheckAt ⟨4408, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4408
def e8Ct_4409 : Fin 10 → Mat 10 := ![e8C_3190, e8C_2862, e8C_4276, e8C_4945, e8C_4148, e8C_4962, e8C_2857, e8C_3777, e8C_5469, e8C_3385]
def e8Kt_4409 : Fin 10 → Fin 10 → ℕ := ![e8K_3190, e8K_2862, e8K_4276, e8K_4945, e8K_4148, e8K_4962, e8K_2857, e8K_3777, e8K_5469, e8K_3385]
theorem e8ok_4409 : CheckData e8C_4409 e8K_4409 e8P_4409 e8G_4409 e8Ct_4409 e8Kt_4409 e8Q_4409 e8H_4409 := by
  decide +kernel
theorem e8ca_4409 : e8cert.CheckAt ⟨4409, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4409
def e8Ct_4410 : Fin 10 → Mat 10 := ![e8C_3191, e8C_2863, e8C_4277, e8C_4946, e8C_4594, e8C_4996, e8C_5471, e8C_4411, e8C_2857, e8C_5256]
def e8Kt_4410 : Fin 10 → Fin 10 → ℕ := ![e8K_3191, e8K_2863, e8K_4277, e8K_4946, e8K_4594, e8K_4996, e8K_5471, e8K_4411, e8K_2857, e8K_5256]
theorem e8ok_4410 : CheckData e8C_4410 e8K_4410 e8P_4410 e8G_4410 e8Ct_4410 e8Kt_4410 e8Q_4410 e8H_4410 := by
  decide +kernel
theorem e8ca_4410 : e8cert.CheckAt ⟨4410, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4410
def e8Ct_4411 : Fin 10 → Mat 10 := ![e8C_3193, e8C_2864, e8C_4278, e8C_4947, e8C_4595, e8C_5000, e8C_4525, e8C_2858, e8C_4410, e8C_5257]
def e8Kt_4411 : Fin 10 → Fin 10 → ℕ := ![e8K_3193, e8K_2864, e8K_4278, e8K_4947, e8K_4595, e8K_5000, e8K_4525, e8K_2858, e8K_4410, e8K_5257]
theorem e8ok_4411 : CheckData e8C_4411 e8K_4411 e8P_4411 e8G_4411 e8Ct_4411 e8Kt_4411 e8Q_4411 e8H_4411 := by
  decide +kernel
theorem e8ca_4411 : e8cert.CheckAt ⟨4411, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4411
def e8Ct_4412 : Fin 10 → Mat 10 := ![e8C_2865, e8C_4280, e8C_2967, e8C_2902, e8C_5023, e8C_5003, e8C_4415, e8C_4413, e8C_2859, e8C_4421]
def e8Kt_4412 : Fin 10 → Fin 10 → ℕ := ![e8K_2865, e8K_4280, e8K_2967, e8K_2902, e8K_5023, e8K_5003, e8K_4415, e8K_4413, e8K_2859, e8K_4421]
theorem e8ok_4412 : CheckData e8C_4412 e8K_4412 e8P_4412 e8G_4412 e8Ct_4412 e8Kt_4412 e8Q_4412 e8H_4412 := by
  decide +kernel
theorem e8ca_4412 : e8cert.CheckAt ⟨4412, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4412
def e8Ct_4413 : Fin 10 → Mat 10 := ![e8C_2867, e8C_5455, e8C_2986, e8C_2922, e8C_5022, e8C_5002, e8C_3005, e8C_2860, e8C_4412, e8C_5396]
def e8Kt_4413 : Fin 10 → Fin 10 → ℕ := ![e8K_2867, e8K_5455, e8K_2986, e8K_2922, e8K_5022, e8K_5002, e8K_3005, e8K_2860, e8K_4412, e8K_5396]
theorem e8ok_4413 : CheckData e8C_4413 e8K_4413 e8P_4413 e8G_4413 e8Ct_4413 e8Kt_4413 e8Q_4413 e8H_4413 := by
  decide +kernel
theorem e8ca_4413 : e8cert.CheckAt ⟨4413, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4413
def e8Ct_4414 : Fin 10 → Mat 10 := ![e8C_4419, e8C_3097, e8C_4382, e8C_3931, e8C_5253, e8C_4540, e8C_3771, e8C_4711, e8C_2861, e8C_2860]
def e8Kt_4414 : Fin 10 → Fin 10 → ℕ := ![e8K_4419, e8K_3097, e8K_4382, e8K_3931, e8K_5253, e8K_4540, e8K_3771, e8K_4711, e8K_2861, e8K_2860]
theorem e8ok_4414 : CheckData e8C_4414 e8K_4414 e8P_4414 e8G_4414 e8Ct_4414 e8Kt_4414 e8Q_4414 e8H_4414 := by
  decide +kernel
theorem e8ca_4414 : e8cert.CheckAt ⟨4414, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4414
def e8Ct_4415 : Fin 10 → Mat 10 := ![e8C_2871, e8C_5469, e8C_2995, e8C_2924, e8C_4457, e8C_4999, e8C_4417, e8C_4412, e8C_2862, e8C_5518]
def e8Kt_4415 : Fin 10 → Fin 10 → ℕ := ![e8K_2871, e8K_5469, e8K_2995, e8K_2924, e8K_4457, e8K_4999, e8K_4417, e8K_4412, e8K_2862, e8K_5518]
theorem e8ok_4415 : CheckData e8C_4415 e8K_4415 e8P_4415 e8G_4415 e8Ct_4415 e8Kt_4415 e8Q_4415 e8H_4415 := by
  decide +kernel
theorem e8ca_4415 : e8cert.CheckAt ⟨4415, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4415
def e8Ct_4416 : Fin 10 → Mat 10 := ![e8C_3331, e8C_3385, e8C_4426, e8C_4144, e8C_3391, e8C_4804, e8C_3768, e8C_3202, e8C_4422, e8C_2862]
def e8Kt_4416 : Fin 10 → Fin 10 → ℕ := ![e8K_3331, e8K_3385, e8K_4426, e8K_4144, e8K_3391, e8K_4804, e8K_3768, e8K_3202, e8K_4422, e8K_2862]
theorem e8ok_4416 : CheckData e8C_4416 e8K_4416 e8P_4416 e8G_4416 e8Ct_4416 e8Kt_4416 e8Q_4416 e8H_4416 := by
  decide +kernel
theorem e8ca_4416 : e8cert.CheckAt ⟨4416, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4416
def e8Ct_4417 : Fin 10 → Mat 10 := ![e8C_2873, e8C_5471, e8C_3000, e8C_2929, e8C_3940, e8C_4997, e8C_2863, e8C_3005, e8C_4415, e8C_5394]
def e8Kt_4417 : Fin 10 → Fin 10 → ℕ := ![e8K_2873, e8K_5471, e8K_3000, e8K_2929, e8K_3940, e8K_4997, e8K_2863, e8K_3005, e8K_4415, e8K_5394]
theorem e8ok_4417 : CheckData e8C_4417 e8K_4417 e8P_4417 e8G_4417 e8Ct_4417 e8Kt_4417 e8Q_4417 e8H_4417 := by
  decide +kernel
theorem e8ca_4417 : e8cert.CheckAt ⟨4417, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4417
def e8Ct_4418 : Fin 10 → Mat 10 := ![e8C_4942, e8C_4782, e8C_4487, e8C_4072, e8C_4434, e8C_4353, e8C_4424, e8C_4069, e8C_3364, e8C_2865]
def e8Kt_4418 : Fin 10 → Fin 10 → ℕ := ![e8K_4942, e8K_4782, e8K_4487, e8K_4072, e8K_4434, e8K_4353, e8K_4424, e8K_4069, e8K_3364, e8K_2865]
theorem e8ok_4418 : CheckData e8C_4418 e8K_4418 e8P_4418 e8G_4418 e8Ct_4418 e8Kt_4418 e8Q_4418 e8H_4418 := by
  decide +kernel
theorem e8ca_4418 : e8cert.CheckAt ⟨4418, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4418
def e8Ct_4419 : Fin 10 → Mat 10 := ![e8C_2868, e8C_3039, e8C_4493, e8C_3933, e8C_5004, e8C_3042, e8C_5063, e8C_3234, e8C_2869, e8C_4414]
def e8Kt_4419 : Fin 10 → Fin 10 → ℕ := ![e8K_2868, e8K_3039, e8K_4493, e8K_3933, e8K_5004, e8K_3042, e8K_5063, e8K_3234, e8K_2869, e8K_4414]
theorem e8ok_4419 : CheckData e8C_4419 e8K_4419 e8P_4419 e8G_4419 e8Ct_4419 e8Kt_4419 e8Q_4419 e8H_4419 := by
  decide +kernel
theorem e8ca_4419 : e8cert.CheckAt ⟨4419, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4419
def e8Ct_4420 : Fin 10 → Mat 10 := ![e8C_3234, e8C_4784, e8C_4488, e8C_4071, e8C_4437, e8C_4356, e8C_4429, e8C_2868, e8C_4423, e8C_4069]
def e8Kt_4420 : Fin 10 → Fin 10 → ℕ := ![e8K_3234, e8K_4784, e8K_4488, e8K_4071, e8K_4437, e8K_4356, e8K_4429, e8K_2868, e8K_4423, e8K_4069]
theorem e8ok_4420 : CheckData e8C_4420 e8K_4420 e8P_4420 e8G_4420 e8Ct_4420 e8Kt_4420 e8Q_4420 e8H_4420 := by
  decide +kernel
theorem e8ca_4420 : e8cert.CheckAt ⟨4420, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4420
def e8Ct_4421 : Fin 10 → Mat 10 := ![e8C_4942, e8C_4412, e8C_2870, e8C_5518, e8C_4438, e8C_4358, e8C_4359, e8C_2998, e8C_5396, e8C_2995]
def e8Kt_4421 : Fin 10 → Fin 10 → ℕ := ![e8K_4942, e8K_4412, e8K_2870, e8K_5518, e8K_4438, e8K_4358, e8K_4359, e8K_2998, e8K_5396, e8K_2995]
theorem e8ok_4421 : CheckData e8C_4421 e8K_4421 e8P_4421 e8G_4421 e8Ct_4421 e8Kt_4421 e8Q_4421 e8H_4421 := by
  decide +kernel
theorem e8ca_4421 : e8cert.CheckAt ⟨4421, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4421
def e8Ct_4422 : Fin 10 → Mat 10 := ![e8C_3330, e8C_4416, e8C_5518, e8C_2870, e8C_4039, e8C_4359, e8C_4430, e8C_2928, e8C_4957, e8C_2924]
def e8Kt_4422 : Fin 10 → Fin 10 → ℕ := ![e8K_3330, e8K_4416, e8K_5518, e8K_2870, e8K_4039, e8K_4359, e8K_4430, e8K_2928, e8K_4957, e8K_2924]
theorem e8ok_4422 : CheckData e8C_4422 e8K_4422 e8P_4422 e8G_4422 e8Ct_4422 e8Kt_4422 e8Q_4422 e8H_4422 := by
  decide +kernel
theorem e8ca_4422 : e8cert.CheckAt ⟨4422, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4422
def e8Ct_4423 : Fin 10 → Mat 10 := ![e8C_3405, e8C_4041, e8C_4711, e8C_4960, e8C_4439, e8C_4360, e8C_4406, e8C_4420, e8C_2870, e8C_3364]
def e8Kt_4423 : Fin 10 → Fin 10 → ℕ := ![e8K_3405, e8K_4041, e8K_4711, e8K_4960, e8K_4439, e8K_4360, e8K_4406, e8K_4420, e8K_2870, e8K_3364]
theorem e8ok_4423 : CheckData e8C_4423 e8K_4423 e8P_4423 e8G_4423 e8Ct_4423 e8Kt_4423 e8Q_4423 e8H_4423 := by
  decide +kernel
theorem e8ca_4423 : e8cert.CheckAt ⟨4423, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4423
def e8Ct_4424 : Fin 10 → Mat 10 := ![e8C_4921, e8C_4785, e8C_4489, e8C_3967, e8C_3007, e8C_4361, e8C_4059, e8C_4418, e8C_3329, e8C_2871]
def e8Kt_4424 : Fin 10 → Fin 10 → ℕ := ![e8K_4921, e8K_4785, e8K_4489, e8K_3967, e8K_3007, e8K_4361, e8K_4059, e8K_4418, e8K_3329, e8K_2871]
theorem e8ok_4424 : CheckData e8C_4424 e8K_4424 e8P_4424 e8G_4424 e8Ct_4424 e8Kt_4424 e8Q_4424 e8H_4424 := by
  decide +kernel
theorem e8ca_4424 : e8cert.CheckAt ⟨4424, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4424
def e8Ct_4425 : Fin 10 → Mat 10 := ![e8C_4955, e8C_4788, e8C_4490, e8C_4061, e8C_3475, e8C_4365, e8C_2874, e8C_4068, e8C_4427, e8C_4059]
def e8Kt_4425 : Fin 10 → Fin 10 → ℕ := ![e8K_4955, e8K_4788, e8K_4490, e8K_4061, e8K_3475, e8K_4365, e8K_2874, e8K_4068, e8K_4427, e8K_4059]
theorem e8ok_4425 : CheckData e8C_4425 e8K_4425 e8P_4425 e8G_4425 e8Ct_4425 e8Kt_4425 e8Q_4425 e8H_4425 := by
  decide +kernel
theorem e8ca_4425 : e8cert.CheckAt ⟨4425, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4425
def e8Ct_4426 : Fin 10 → Mat 10 := ![e8C_3331, e8C_3325, e8C_2875, e8C_4416, e8C_3474, e8C_3125, e8C_2992, e8C_4359, e8C_4510, e8C_2992]
def e8Kt_4426 : Fin 10 → Fin 10 → ℕ := ![e8K_3331, e8K_3325, e8K_2875, e8K_4416, e8K_3474, e8K_3125, e8K_2992, e8K_4359, e8K_4510, e8K_2992]
theorem e8ok_4426 : CheckData e8C_4426 e8K_4426 e8P_4426 e8G_4426 e8Ct_4426 e8Kt_4426 e8Q_4426 e8H_4426 := by
  decide +kernel
theorem e8ca_4426 : e8cert.CheckAt ⟨4426, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4426
def e8Ct_4427 : Fin 10 → Mat 10 := ![e8C_3389, e8C_4747, e8C_4693, e8C_4559, e8C_3473, e8C_3186, e8C_4425, e8C_4406, e8C_2875, e8C_3329]
def e8Kt_4427 : Fin 10 → Fin 10 → ℕ := ![e8K_3389, e8K_4747, e8K_4693, e8K_4559, e8K_3473, e8K_3186, e8K_4425, e8K_4406, e8K_2875, e8K_3329]
theorem e8ok_4427 : CheckData e8C_4427 e8K_4427 e8P_4427 e8G_4427 e8Ct_4427 e8Kt_4427 e8Q_4427 e8H_4427 := by
  decide +kernel
theorem e8ca_4427 : e8cert.CheckAt ⟨4427, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4427
def e8Ct_4428 : Fin 10 → Mat 10 := ![e8C_4379, e8C_5114, e8C_2877, e8C_5397, e8C_3469, e8C_4367, e8C_2990, e8C_4519, e8C_2878, e8C_2996]
def e8Kt_4428 : Fin 10 → Fin 10 → ℕ := ![e8K_4379, e8K_5114, e8K_2877, e8K_5397, e8K_3469, e8K_4367, e8K_2990, e8K_4519, e8K_2878, e8K_2996]
theorem e8ok_4428 : CheckData e8C_4428 e8K_4428 e8P_4428 e8G_4428 e8Ct_4428 e8Kt_4428 e8Q_4428 e8H_4428 := by
  decide +kernel
theorem e8ca_4428 : e8cert.CheckAt ⟨4428, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4428
def e8Ct_4429 : Fin 10 → Mat 10 := ![e8C_5244, e8C_4795, e8C_4491, e8C_3753, e8C_3468, e8C_3737, e8C_4068, e8C_2877, e8C_4406, e8C_4420]
def e8Kt_4429 : Fin 10 → Fin 10 → ℕ := ![e8K_5244, e8K_4795, e8K_4491, e8K_3753, e8K_3468, e8K_3737, e8K_4068, e8K_2877, e8K_4406, e8K_4420]
theorem e8ok_4429 : CheckData e8C_4429 e8K_4429 e8P_4429 e8G_4429 e8Ct_4429 e8Kt_4429 e8Q_4429 e8H_4429 := by
  decide +kernel
theorem e8ca_4429 : e8cert.CheckAt ⟨4429, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4429
def e8Ct_4430 : Fin 10 → Mat 10 := ![e8C_3988, e8C_4144, e8C_4422, e8C_2879, e8C_3465, e8C_2879, e8C_4144, e8C_3988, e8C_3465, e8C_4422]
def e8Kt_4430 : Fin 10 → Fin 10 → ℕ := ![e8K_3988, e8K_4144, e8K_4422, e8K_2879, e8K_3465, e8K_2879, e8K_4144, e8K_3988, e8K_3465, e8K_4422]
theorem e8ok_4430 : CheckData e8C_4430 e8K_4430 e8P_4430 e8G_4430 e8Ct_4430 e8Kt_4430 e8Q_4430 e8H_4430 := by
  decide +kernel
theorem e8ca_4430 : e8cert.CheckAt ⟨4430, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4430
def e8Ct_4431 : Fin 10 → Mat 10 := ![e8C_3217, e8C_2882, e8C_4284, e8C_4959, e8C_4603, e8C_4162, e8C_5021, e8C_5439, e8C_2880, e8C_5269]
def e8Kt_4431 : Fin 10 → Fin 10 → ℕ := ![e8K_3217, e8K_2882, e8K_4284, e8K_4959, e8K_4603, e8K_4162, e8K_5021, e8K_5439, e8K_2880, e8K_5269]
theorem e8ok_4431 : CheckData e8C_4431 e8K_4431 e8P_4431 e8G_4431 e8Ct_4431 e8Kt_4431 e8Q_4431 e8H_4431 := by
  decide +kernel
theorem e8ca_4431 : e8cert.CheckAt ⟨4431, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4431
def e8Ct_4432 : Fin 10 → Mat 10 := ![e8C_2883, e8C_5259, e8C_2969, e8C_2903, e8C_5030, e8C_2905, e8C_5023, e8C_4433, e8C_2881, e8C_5058]
def e8Kt_4432 : Fin 10 → Fin 10 → ℕ := ![e8K_2883, e8K_5259, e8K_2969, e8K_2903, e8K_5030, e8K_2905, e8K_5023, e8K_4433, e8K_2881, e8K_5058]
theorem e8ok_4432 : CheckData e8C_4432 e8K_4432 e8P_4432 e8G_4432 e8Ct_4432 e8Kt_4432 e8Q_4432 e8H_4432 := by
  decide +kernel
theorem e8ca_4432 : e8cert.CheckAt ⟨4432, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4432
def e8Ct_4433 : Fin 10 → Mat 10 := ![e8C_2885, e8C_5439, e8C_2996, e8C_2925, e8C_3937, e8C_2927, e8C_5022, e8C_2882, e8C_4432, e8C_5397]
def e8Kt_4433 : Fin 10 → Fin 10 → ℕ := ![e8K_2885, e8K_5439, e8K_2996, e8K_2925, e8K_3937, e8K_2927, e8K_5022, e8K_2882, e8K_4432, e8K_5397]
theorem e8ok_4433 : CheckData e8C_4433 e8K_4433 e8P_4433 e8G_4433 e8Ct_4433 e8Kt_4433 e8Q_4433 e8H_4433 := by
  decide +kernel
theorem e8ca_4433 : e8cert.CheckAt ⟨4433, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4433
def e8Ct_4434 : Fin 10 → Mat 10 := ![e8C_5427, e8C_4800, e8C_4492, e8C_4053, e8C_4442, e8C_3006, e8C_4418, e8C_4050, e8C_4436, e8C_2883]
def e8Kt_4434 : Fin 10 → Fin 10 → ℕ := ![e8K_5427, e8K_4800, e8K_4492, e8K_4053, e8K_4442, e8K_3006, e8K_4418, e8K_4050, e8K_4436, e8K_2883]
theorem e8ok_4434 : CheckData e8C_4434 e8K_4434 e8P_4434 e8G_4434 e8Ct_4434 e8Kt_4434 e8Q_4434 e8H_4434 := by
  decide +kernel
theorem e8ca_4434 : e8cert.CheckAt ⟨4434, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4434
def e8Ct_4435 : Fin 10 → Mat 10 := ![e8C_2884, e8C_3760, e8C_4490, e8C_3927, e8C_4955, e8C_3929, e8C_3201, e8C_5060, e8C_4727, e8C_3783]
def e8Kt_4435 : Fin 10 → Fin 10 → ℕ := ![e8K_2884, e8K_3760, e8K_4490, e8K_3927, e8K_4955, e8K_3929, e8K_3201, e8K_5060, e8K_4727, e8K_3783]
theorem e8ok_4435 : CheckData e8C_4435 e8K_4435 e8P_4435 e8G_4435 e8Ct_4435 e8Kt_4435 e8Q_4435 e8H_4435 := by
  decide +kernel
theorem e8ca_4435 : e8cert.CheckAt ⟨4435, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4435
def e8Ct_4436 : Fin 10 → Mat 10 := ![e8C_4727, e8C_4066, e8C_4660, e8C_5343, e8C_4443, e8C_4444, e8C_3364, e8C_4439, e8C_2884, e8C_4434]
def e8Kt_4436 : Fin 10 → Fin 10 → ℕ := ![e8K_4727, e8K_4066, e8K_4660, e8K_5343, e8K_4443, e8K_4444, e8K_3364, e8K_4439, e8K_2884, e8K_4434]
theorem e8ok_4436 : CheckData e8C_4436 e8K_4436 e8P_4436 e8G_4436 e8Ct_4436 e8Kt_4436 e8Q_4436 e8H_4436 := by
  decide +kernel
theorem e8ca_4436 : e8cert.CheckAt ⟨4436, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4436
def e8Ct_4437 : Fin 10 → Mat 10 := ![e8C_5004, e8C_4803, e8C_4493, e8C_4052, e8C_3480, e8C_4153, e8C_4420, e8C_2886, e8C_4439, e8C_4050]
def e8Kt_4437 : Fin 10 → Fin 10 → ℕ := ![e8K_5004, e8K_4803, e8K_4493, e8K_4052, e8K_3480, e8K_4153, e8K_4420, e8K_2886, e8K_4439, e8K_4050]
theorem e8ok_4437 : CheckData e8C_4437 e8K_4437 e8P_4437 e8G_4437 e8Ct_4437 e8Kt_4437 e8Q_4437 e8H_4437 := by
  decide +kernel
theorem e8ca_4437 : e8cert.CheckAt ⟨4437, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4437
def e8Ct_4438 : Fin 10 → Mat 10 := ![e8C_4372, e8C_5003, e8C_2887, e8C_5394, e8C_3479, e8C_2988, e8C_4421, e8C_2987, e8C_4503, e8C_3000]
def e8Kt_4438 : Fin 10 → Fin 10 → ℕ := ![e8K_4372, e8K_5003, e8K_2887, e8K_5394, e8K_3479, e8K_2988, e8K_4421, e8K_2987, e8K_4503, e8K_3000]
theorem e8ok_4438 : CheckData e8C_4438 e8K_4438 e8P_4438 e8G_4438 e8Ct_4438 e8Kt_4438 e8Q_4438 e8H_4438 := by
  decide +kernel
theorem e8ca_4438 : e8cert.CheckAt ⟨4438, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4438
def e8Ct_4439 : Fin 10 → Mat 10 := ![e8C_3452, e8C_3666, e8C_4582, e8C_5350, e8C_3478, e8C_4445, e8C_4423, e8C_4437, e8C_2887, e8C_4436]
def e8Kt_4439 : Fin 10 → Fin 10 → ℕ := ![e8K_3452, e8K_3666, e8K_4582, e8K_5350, e8K_3478, e8K_4445, e8K_4423, e8K_4437, e8K_2887, e8K_4436]
theorem e8ok_4439 : CheckData e8C_4439 e8K_4439 e8P_4439 e8G_4439 e8Ct_4439 e8Kt_4439 e8Q_4439 e8H_4439 := by
  decide +kernel
theorem e8ca_4439 : e8cert.CheckAt ⟨4439, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4439
def e8Ct_4440 : Fin 10 → Mat 10 := ![e8C_3225, e8C_2888, e8C_4277, e8C_4948, e8C_4606, e8C_4446, e8C_4145, e8C_5029, e8C_5452, e8C_5256]
def e8Kt_4440 : Fin 10 → Fin 10 → ℕ := ![e8K_3225, e8K_2888, e8K_4277, e8K_4948, e8K_4606, e8K_4446, e8K_4145, e8K_5029, e8K_5452, e8K_5256]
theorem e8ok_4440 : CheckData e8C_4440 e8K_4440 e8P_4440 e8G_4440 e8Ct_4440 e8Kt_4440 e8Q_4440 e8H_4440 := by
  decide +kernel
theorem e8ca_4440 : e8cert.CheckAt ⟨4440, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4440
def e8Ct_4441 : Fin 10 → Mat 10 := ![e8C_2889, e8C_5452, e8C_2974, e8C_2907, e8C_5032, e8C_4447, e8C_2909, e8C_5030, e8C_2888, e8C_5301]
def e8Kt_4441 : Fin 10 → Fin 10 → ℕ := ![e8K_2889, e8K_5452, e8K_2974, e8K_2907, e8K_5032, e8K_4447, e8K_2909, e8K_5030, e8K_2888, e8K_5301]
theorem e8ok_4441 : CheckData e8C_4441 e8K_4441 e8P_4441 e8G_4441 e8Ct_4441 e8Kt_4441 e8Q_4441 e8H_4441 := by
  decide +kernel
theorem e8ca_4441 : e8cert.CheckAt ⟨4441, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4441
def e8Ct_4442 : Fin 10 → Mat 10 := ![e8C_5312, e8C_4807, e8C_4494, e8C_3965, e8C_4046, e8C_4448, e8C_3007, e8C_4434, e8C_4443, e8C_2889]
def e8Kt_4442 : Fin 10 → Fin 10 → ℕ := ![e8K_5312, e8K_4807, e8K_4494, e8K_3965, e8K_4046, e8K_4448, e8K_3007, e8K_4434, e8K_4443, e8K_2889]
theorem e8ok_4442 : CheckData e8C_4442 e8K_4442 e8P_4442 e8G_4442 e8Ct_4442 e8Kt_4442 e8Q_4442 e8H_4442 := by
  decide +kernel
theorem e8ca_4442 : e8cert.CheckAt ⟨4442, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4442
def e8Ct_4443 : Fin 10 → Mat 10 := ![e8C_5119, e8C_4809, e8C_4509, e8C_3990, e8C_3481, e8C_4449, e8C_3996, e8C_4436, e8C_2890, e8C_4442]
def e8Kt_4443 : Fin 10 → Fin 10 → ℕ := ![e8K_5119, e8K_4809, e8K_4509, e8K_3990, e8K_3481, e8K_4449, e8K_3996, e8K_4436, e8K_2890, e8K_4442]
theorem e8ok_4443 : CheckData e8C_4443 e8K_4443 e8P_4443 e8G_4443 e8Ct_4443 e8Kt_4443 e8Q_4443 e8H_4443 := by
  decide +kernel
theorem e8ca_4443 : e8cert.CheckAt ⟨4443, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4443
def e8Ct_4444 : Fin 10 → Mat 10 := ![e8C_5164, e8C_4819, e8C_4498, e8C_3963, e8C_4449, e8C_4371, e8C_4436, e8C_4445, e8C_2895, e8C_3006]
def e8Kt_4444 : Fin 10 → Fin 10 → ℕ := ![e8K_5164, e8K_4819, e8K_4498, e8K_3963, e8K_4449, e8K_4371, e8K_4436, e8K_4445, e8K_2895, e8K_3006]
theorem e8ok_4444 : CheckData e8C_4444 e8K_4444 e8P_4444 e8G_4444 e8Ct_4444 e8Kt_4444 e8Q_4444 e8H_4444 := by
  decide +kernel
theorem e8ca_4444 : e8cert.CheckAt ⟨4444, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4444
def e8Ct_4445 : Fin 10 → Mat 10 := ![e8C_4272, e8C_4823, e8C_4505, e8C_3983, e8C_3488, e8C_4377, e8C_4439, e8C_4153, e8C_2896, e8C_4444]
def e8Kt_4445 : Fin 10 → Fin 10 → ℕ := ![e8K_4272, e8K_4823, e8K_4505, e8K_3983, e8K_3488, e8K_4377, e8K_4439, e8K_4153, e8K_2896, e8K_4444]
theorem e8ok_4445 : CheckData e8C_4445 e8K_4445 e8P_4445 e8G_4445 e8Ct_4445 e8Kt_4445 e8Q_4445 e8H_4445 := by
  decide +kernel
theorem e8ca_4445 : e8cert.CheckAt ⟨4445, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4445
def e8Ct_4446 : Fin 10 → Mat 10 := ![e8C_3239, e8C_2897, e8C_4278, e8C_4949, e8C_4620, e8C_4146, e8C_4440, e8C_5035, e8C_5457, e8C_5257]
def e8Kt_4446 : Fin 10 → Fin 10 → ℕ := ![e8K_3239, e8K_2897, e8K_4278, e8K_4949, e8K_4620, e8K_4146, e8K_4440, e8K_5035, e8K_5457, e8K_5257]
theorem e8ok_4446 : CheckData e8C_4446 e8K_4446 e8P_4446 e8G_4446 e8Ct_4446 e8Kt_4446 e8Q_4446 e8H_4446 := by
  decide +kernel
theorem e8ca_4446 : e8cert.CheckAt ⟨4446, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4446
def e8Ct_4447 : Fin 10 → Mat 10 := ![e8C_2898, e8C_5457, e8C_2978, e8C_2911, e8C_5037, e8C_2913, e8C_4441, e8C_4451, e8C_2897, e8C_5303]
def e8Kt_4447 : Fin 10 → Fin 10 → ℕ := ![e8K_2898, e8K_5457, e8K_2978, e8K_2911, e8K_5037, e8K_2913, e8K_4441, e8K_4451, e8K_2897, e8K_5303]
theorem e8ok_4447 : CheckData e8C_4447 e8K_4447 e8P_4447 e8G_4447 e8Ct_4447 e8Kt_4447 e8Q_4447 e8H_4447 := by
  decide +kernel
theorem e8ca_4447 : e8cert.CheckAt ⟨4447, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4447
def e8Ct_4448 : Fin 10 → Mat 10 := ![e8C_5316, e8C_4826, e8C_4495, e8C_3968, e8C_4074, e8C_3008, e8C_4442, e8C_3006, e8C_4449, e8C_2898]
def e8Kt_4448 : Fin 10 → Fin 10 → ℕ := ![e8K_5316, e8K_4826, e8K_4495, e8K_3968, e8K_4074, e8K_3008, e8K_4442, e8K_3006, e8K_4449, e8K_2898]
theorem e8ok_4448 : CheckData e8C_4448 e8K_4448 e8P_4448 e8G_4448 e8Ct_4448 e8Kt_4448 e8Q_4448 e8H_4448 := by
  decide +kernel
theorem e8ca_4448 : e8cert.CheckAt ⟨4448, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4448
def e8Ct_4449 : Fin 10 → Mat 10 := ![e8C_5125, e8C_4828, e8C_4512, e8C_4003, e8C_3491, e8C_4009, e8C_4443, e8C_4444, e8C_2899, e8C_4448]
def e8Kt_4449 : Fin 10 → Fin 10 → ℕ := ![e8K_5125, e8K_4828, e8K_4512, e8K_4003, e8K_3491, e8K_4009, e8K_4443, e8K_4444, e8K_2899, e8K_4448]
theorem e8ok_4449 : CheckData e8C_4449 e8K_4449 e8P_4449 e8G_4449 e8Ct_4449 e8Kt_4449 e8Q_4449 e8H_4449 := by
  decide +kernel
theorem e8ca_4449 : e8cert.CheckAt ⟨4449, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4449

theorem e8chunk88 : ∀ (i : ℕ) (h : i < 5739), 4400 ≤ i → i < 4450 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4400, e8ca_4401, e8ca_4402, e8ca_4403, e8ca_4404, e8ca_4405, e8ca_4406, e8ca_4407, e8ca_4408, e8ca_4409, e8ca_4410, e8ca_4411, e8ca_4412, e8ca_4413, e8ca_4414, e8ca_4415, e8ca_4416, e8ca_4417, e8ca_4418, e8ca_4419, e8ca_4420, e8ca_4421, e8ca_4422, e8ca_4423, e8ca_4424, e8ca_4425, e8ca_4426, e8ca_4427, e8ca_4428, e8ca_4429, e8ca_4430, e8ca_4431, e8ca_4432, e8ca_4433, e8ca_4434, e8ca_4435, e8ca_4436, e8ca_4437, e8ca_4438, e8ca_4439, e8ca_4440, e8ca_4441, e8ca_4442, e8ca_4443, e8ca_4444, e8ca_4445, e8ca_4446, e8ca_4447, e8ca_4448, e8ca_4449]

end QuiverMutation.COQ3
