import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4500–4549 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4500 : Fin 10 → Mat 10 := ![e8C_4519, e8C_5448, e8C_2964, e8C_2996, e8C_4488, e8C_2996, e8C_4496, e8C_4519, e8C_4496, e8C_4488]
def e8Kt_4500 : Fin 10 → Fin 10 → ℕ := ![e8K_4519, e8K_5448, e8K_2964, e8K_2996, e8K_4488, e8K_2996, e8K_4496, e8K_4519, e8K_4496, e8K_4488]
theorem e8ok_4500 : CheckData e8C_4500 e8K_4500 e8P_4500 e8G_4500 e8Ct_4500 e8Kt_4500 e8Q_4500 e8H_4500 := by
  decide +kernel
theorem e8ca_4500 : e8cert.CheckAt ⟨4500, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4500
def e8Ct_4501 : Fin 10 → Mat 10 := ![e8C_2967, e8C_3578, e8C_4496, e8C_5023, e8C_4043, e8C_4519, e8C_3577, e8C_3631, e8C_4375, e8C_3634]
def e8Kt_4501 : Fin 10 → Fin 10 → ℕ := ![e8K_2967, e8K_3578, e8K_4496, e8K_5023, e8K_4043, e8K_4519, e8K_3577, e8K_3631, e8K_4375, e8K_3634]
theorem e8ok_4501 : CheckData e8C_4501 e8K_4501 e8P_4501 e8G_4501 e8Ct_4501 e8Kt_4501 e8Q_4501 e8H_4501 := by
  decide +kernel
theorem e8ca_4501 : e8cert.CheckAt ⟨4501, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4501
def e8Ct_4502 : Fin 10 → Mat 10 := ![e8C_4375, e8C_4267, e8C_2968, e8C_4520, e8C_4511, e8C_4499, e8C_2984, e8C_4376, e8C_2967, e8C_4374]
def e8Kt_4502 : Fin 10 → Fin 10 → ℕ := ![e8K_4375, e8K_4267, e8K_2968, e8K_4520, e8K_4511, e8K_4499, e8K_2984, e8K_4376, e8K_2967, e8K_4374]
theorem e8ok_4502 : CheckData e8C_4502 e8K_4502 e8P_4502 e8G_4502 e8Ct_4502 e8Kt_4502 e8Q_4502 e8H_4502 := by
  decide +kernel
theorem e8ca_4502 : e8cert.CheckAt ⟨4502, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4502
def e8Ct_4503 : Fin 10 → Mat 10 := ![e8C_2969, e8C_5002, e8C_4497, e8C_5030, e8C_4582, e8C_4438, e8C_5105, e8C_5396, e8C_2970, e8C_4355]
def e8Kt_4503 : Fin 10 → Fin 10 → ℕ := ![e8K_2969, e8K_5002, e8K_4497, e8K_5030, e8K_4582, e8K_4438, e8K_5105, e8K_5396, e8K_2970, e8K_4355]
theorem e8ok_4503 : CheckData e8C_4503 e8K_4503 e8P_4503 e8G_4503 e8Ct_4503 e8Kt_4503 e8Q_4503 e8H_4503 := by
  decide +kernel
theorem e8ca_4503 : e8cert.CheckAt ⟨4503, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4503
def e8Ct_4504 : Fin 10 → Mat 10 := ![e8C_4226, e8C_2970, e8C_4213, e8C_5512, e8C_4398, e8C_4520, e8C_4485, e8C_4499, e8C_5002, e8C_4476]
def e8Kt_4504 : Fin 10 → Fin 10 → ℕ := ![e8K_4226, e8K_2970, e8K_4213, e8K_5512, e8K_4398, e8K_4520, e8K_4485, e8K_4499, e8K_5002, e8K_4476]
theorem e8ok_4504 : CheckData e8C_4504 e8K_4504 e8P_4504 e8G_4504 e8Ct_4504 e8Kt_4504 e8Q_4504 e8H_4504 := by
  decide +kernel
theorem e8ca_4504 : e8cert.CheckAt ⟨4504, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4504
def e8Ct_4505 : Fin 10 → Mat 10 := ![e8C_2997, e8C_4726, e8C_4498, e8C_4769, e8C_2970, e8C_4445, e8C_5354, e8C_5146, e8C_4582, e8C_3155]
def e8Kt_4505 : Fin 10 → Fin 10 → ℕ := ![e8K_2997, e8K_4726, e8K_4498, e8K_4769, e8K_2970, e8K_4445, e8K_5354, e8K_5146, e8K_4582, e8K_3155]
theorem e8ok_4505 : CheckData e8C_4505 e8K_4505 e8P_4505 e8G_4505 e8Ct_4505 e8Kt_4505 e8Q_4505 e8H_4505 := by
  decide +kernel
theorem e8ca_4505 : e8cert.CheckAt ⟨4505, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4505
def e8Ct_4506 : Fin 10 → Mat 10 := ![e8C_4344, e8C_4485, e8C_4485, e8C_5355, e8C_5355, e8C_5105, e8C_2970, e8C_2970, e8C_5105, e8C_4344]
def e8Kt_4506 : Fin 10 → Fin 10 → ℕ := ![e8K_4344, e8K_4485, e8K_4485, e8K_5355, e8K_5355, e8K_5105, e8K_2970, e8K_2970, e8K_5105, e8K_4344]
theorem e8ok_4506 : CheckData e8C_4506 e8K_4506 e8P_4506 e8G_4506 e8Ct_4506 e8Kt_4506 e8Q_4506 e8H_4506 := by
  decide +kernel
theorem e8ca_4506 : e8cert.CheckAt ⟨4506, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4506
def e8Ct_4507 : Fin 10 → Mat 10 := ![e8C_2971, e8C_4499, e8C_4499, e8C_5146, e8C_5146, e8C_4376, e8C_2970, e8C_2970, e8C_4376, e8C_2971]
def e8Kt_4507 : Fin 10 → Fin 10 → ℕ := ![e8K_2971, e8K_4499, e8K_4499, e8K_5146, e8K_5146, e8K_4376, e8K_2970, e8K_2970, e8K_4376, e8K_2971]
theorem e8ok_4507 : CheckData e8C_4507 e8K_4507 e8P_4507 e8G_4507 e8Ct_4507 e8Kt_4507 e8Q_4507 e8H_4507 := by
  decide +kernel
theorem e8ca_4507 : e8cert.CheckAt ⟨4507, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4507
def e8Ct_4508 : Fin 10 → Mat 10 := ![e8C_4376, e8C_5147, e8C_2972, e8C_4375, e8C_4496, e8C_2971, e8C_4375, e8C_4496, e8C_2971, e8C_4376]
def e8Kt_4508 : Fin 10 → Fin 10 → ℕ := ![e8K_4376, e8K_5147, e8K_2972, e8K_4375, e8K_4496, e8K_2971, e8K_4375, e8K_4496, e8K_2971, e8K_4376]
theorem e8ok_4508 : CheckData e8C_4508 e8K_4508 e8P_4508 e8G_4508 e8Ct_4508 e8Kt_4508 e8Q_4508 e8H_4508 := by
  decide +kernel
theorem e8ca_4508 : e8cert.CheckAt ⟨4508, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4508
def e8Ct_4509 : Fin 10 → Mat 10 := ![e8C_2974, e8C_3119, e8C_4494, e8C_5032, e8C_4443, e8C_5358, e8C_4660, e8C_4512, e8C_2975, e8C_4364]
def e8Kt_4509 : Fin 10 → Fin 10 → ℕ := ![e8K_2974, e8K_3119, e8K_4494, e8K_5032, e8K_4443, e8K_5358, e8K_4660, e8K_4512, e8K_2975, e8K_4364]
theorem e8ok_4509 : CheckData e8C_4509 e8K_4509 e8P_4509 e8G_4509 e8Ct_4509 e8Kt_4509 e8Q_4509 e8H_4509 := by
  decide +kernel
theorem e8ca_4509 : e8cert.CheckAt ⟨4509, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4509
def e8Ct_4510 : Fin 10 → Mat 10 := ![e8C_4693, e8C_3361, e8C_2995, e8C_2976, e8C_4426, e8C_4040, e8C_4457, e8C_3144, e8C_4043, e8C_3366]
def e8Kt_4510 : Fin 10 → Fin 10 → ℕ := ![e8K_4693, e8K_3361, e8K_2995, e8K_2976, e8K_4426, e8K_4040, e8K_4457, e8K_3144, e8K_4043, e8K_3366]
theorem e8ok_4510 : CheckData e8C_4510 e8K_4510 e8P_4510 e8G_4510 e8Ct_4510 e8Kt_4510 e8Q_4510 e8H_4510 := by
  decide +kernel
theorem e8ca_4510 : e8cert.CheckAt ⟨4510, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4510
def e8Ct_4511 : Fin 10 → Mat 10 := ![e8C_3143, e8C_5455, e8C_2977, e8C_5396, e8C_2995, e8C_5395, e8C_4497, e8C_4502, e8C_2976, e8C_3144]
def e8Kt_4511 : Fin 10 → Fin 10 → ℕ := ![e8K_3143, e8K_5455, e8K_2977, e8K_5396, e8K_2995, e8K_5395, e8K_4497, e8K_4502, e8K_2976, e8K_3144]
theorem e8ok_4511 : CheckData e8C_4511 e8K_4511 e8P_4511 e8G_4511 e8Ct_4511 e8Kt_4511 e8Q_4511 e8H_4511 := by
  decide +kernel
theorem e8ca_4511 : e8cert.CheckAt ⟨4511, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4511
def e8Ct_4512 : Fin 10 → Mat 10 := ![e8C_2978, e8C_4683, e8C_4495, e8C_5037, e8C_4449, e8C_5364, e8C_4498, e8C_2979, e8C_4509, e8C_4366]
def e8Kt_4512 : Fin 10 → Fin 10 → ℕ := ![e8K_2978, e8K_4683, e8K_4495, e8K_5037, e8K_4449, e8K_5364, e8K_4498, e8K_2979, e8K_4509, e8K_4366]
theorem e8ok_4512 : CheckData e8C_4512 e8K_4512 e8P_4512 e8G_4512 e8Ct_4512 e8Kt_4512 e8Q_4512 e8H_4512 := by
  decide +kernel
theorem e8ca_4512 : e8cert.CheckAt ⟨4512, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4512
def e8Ct_4513 : Fin 10 → Mat 10 := ![e8C_4244, e8C_2979, e8C_4217, e8C_5519, e8C_5479, e8C_5374, e8C_5100, e8C_4683, e8C_2981, e8C_3560]
def e8Kt_4513 : Fin 10 → Fin 10 → ℕ := ![e8K_4244, e8K_2979, e8K_4217, e8K_5519, e8K_5479, e8K_5374, e8K_5100, e8K_4683, e8K_2981, e8K_3560]
theorem e8ok_4513 : CheckData e8C_4513 e8K_4513 e8P_4513 e8G_4513 e8Ct_4513 e8Kt_4513 e8Q_4513 e8H_4513 := by
  decide +kernel
theorem e8ca_4513 : e8cert.CheckAt ⟨4513, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4513
def e8Ct_4514 : Fin 10 → Mat 10 := ![e8C_2980, e8C_5100, e8C_4480, e8C_5515, e8C_4380, e8C_5375, e8C_2979, e8C_5076, e8C_2982, e8C_3564]
def e8Kt_4514 : Fin 10 → Fin 10 → ℕ := ![e8K_2980, e8K_5100, e8K_4480, e8K_5515, e8K_4380, e8K_5375, e8K_2979, e8K_5076, e8K_2982, e8K_3564]
theorem e8ok_4514 : CheckData e8C_4514 e8K_4514 e8P_4514 e8G_4514 e8Ct_4514 e8Kt_4514 e8Q_4514 e8H_4514 := by
  decide +kernel
theorem e8ca_4514 : e8cert.CheckAt ⟨4514, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4514
def e8Ct_4515 : Fin 10 → Mat 10 := ![e8C_5515, e8C_5075, e8C_4492, e8C_2980, e8C_4382, e8C_4726, e8C_4460, e8C_5146, e8C_2983, e8C_5427]
def e8Kt_4515 : Fin 10 → Fin 10 → ℕ := ![e8K_5515, e8K_5075, e8K_4492, e8K_2980, e8K_4382, e8K_4726, e8K_4460, e8K_5146, e8K_2983, e8K_5427]
theorem e8ok_4515 : CheckData e8C_4515 e8K_4515 e8P_4515 e8G_4515 e8Ct_4515 e8Kt_4515 e8Q_4515 e8H_4515 := by
  decide +kernel
theorem e8ca_4515 : e8cert.CheckAt ⟨4515, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4515
def e8Ct_4516 : Fin 10 → Mat 10 := ![e8C_4253, e8C_2982, e8C_4218, e8C_5522, e8C_5487, e8C_5391, e8C_2981, e8C_4634, e8C_5100, e8C_4322]
def e8Kt_4516 : Fin 10 → Fin 10 → ℕ := ![e8K_4253, e8K_2982, e8K_4218, e8K_5522, e8K_5487, e8K_5391, e8K_2981, e8K_4634, e8K_5100, e8K_4322]
theorem e8ok_4516 : CheckData e8C_4516 e8K_4516 e8P_4516 e8G_4516 e8Ct_4516 e8Kt_4516 e8Q_4516 e8H_4516 := by
  decide +kernel
theorem e8ca_4516 : e8cert.CheckAt ⟨4516, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4516
def e8Ct_4517 : Fin 10 → Mat 10 := ![e8C_2983, e8C_5522, e8C_4483, e8C_2982, e8C_4391, e8C_5392, e8C_4465, e8C_4728, e8C_5515, e8C_5521]
def e8Kt_4517 : Fin 10 → Fin 10 → ℕ := ![e8K_2983, e8K_5522, e8K_4483, e8K_2982, e8K_4391, e8K_5392, e8K_4465, e8K_4728, e8K_5515, e8K_5521]
theorem e8ok_4517 : CheckData e8C_4517 e8K_4517 e8P_4517 e8G_4517 e8Ct_4517 e8Kt_4517 e8Q_4517 e8H_4517 := by
  decide +kernel
theorem e8ca_4517 : e8cert.CheckAt ⟨4517, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4517
def e8Ct_4518 : Fin 10 → Mat 10 := ![e8C_4728, e8C_4707, e8C_5395, e8C_3144, e8C_4395, e8C_4823, e8C_4467, e8C_2983, e8C_4377, e8C_4710]
def e8Kt_4518 : Fin 10 → Fin 10 → ℕ := ![e8K_4728, e8K_4707, e8K_5395, e8K_3144, e8K_4395, e8K_4823, e8K_4467, e8K_2983, e8K_4377, e8K_4710]
theorem e8ok_4518 : CheckData e8C_4518 e8K_4518 e8P_4518 e8G_4518 e8Ct_4518 e8Kt_4518 e8Q_4518 e8H_4518 := by
  decide +kernel
theorem e8ca_4518 : e8cert.CheckAt ⟨4518, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4518
def e8Ct_4519 : Fin 10 → Mat 10 := ![e8C_2986, e8C_5113, e8C_4500, e8C_5022, e8C_4491, e8C_4428, e8C_4501, e8C_5147, e8C_5077, e8C_4370]
def e8Kt_4519 : Fin 10 → Fin 10 → ℕ := ![e8K_2986, e8K_5113, e8K_4500, e8K_5022, e8K_4491, e8K_4428, e8K_4501, e8K_5147, e8K_5077, e8K_4370]
theorem e8ok_4519 : CheckData e8C_4519 e8K_4519 e8P_4519 e8G_4519 e8Ct_4519 e8Kt_4519 e8Q_4519 e8H_4519 := by
  decide +kernel
theorem e8ca_4519 : e8cert.CheckAt ⟨4519, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4519
def e8Ct_4520 : Fin 10 → Mat 10 := ![e8C_4269, e8C_2988, e8C_4220, e8C_5035, e8C_4403, e8C_5395, e8C_4504, e8C_4502, e8C_5003, e8C_4474]
def e8Kt_4520 : Fin 10 → Fin 10 → ℕ := ![e8K_4269, e8K_2988, e8K_4220, e8K_5035, e8K_4403, e8K_5395, e8K_4504, e8K_4502, e8K_5003, e8K_4474]
theorem e8ok_4520 : CheckData e8C_4520 e8K_4520 e8P_4520 e8G_4520 e8Ct_4520 e8Kt_4520 e8Q_4520 e8H_4520 := by
  decide +kernel
theorem e8ca_4520 : e8cert.CheckAt ⟨4520, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4520
def e8Ct_4521 : Fin 10 → Mat 10 := ![e8C_4282, e8C_2997, e8C_4180, e8C_5332, e8C_5300, e8C_4726, e8C_5299, e8C_5427, e8C_5437, e8C_4727]
def e8Kt_4521 : Fin 10 → Fin 10 → ℕ := ![e8K_4282, e8K_2997, e8K_4180, e8K_5332, e8K_5300, e8K_4726, e8K_5299, e8K_5427, e8K_5437, e8K_4727]
theorem e8ok_4521 : CheckData e8C_4521 e8K_4521 e8P_4521 e8G_4521 e8Ct_4521 e8Kt_4521 e8Q_4521 e8H_4521 := by
  decide +kernel
theorem e8ca_4521 : e8cert.CheckAt ⟨4521, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4521
def e8Ct_4522 : Fin 10 → Mat 10 := ![e8C_5391, e8C_3002, e8C_4218, e8C_5348, e8C_4287, e8C_5523, e8C_3001, e8C_5496, e8C_5498, e8C_4319]
def e8Kt_4522 : Fin 10 → Fin 10 → ℕ := ![e8K_5391, e8K_3002, e8K_4218, e8K_5348, e8K_4287, e8K_5523, e8K_3001, e8K_5496, e8K_5498, e8K_4319]
theorem e8ok_4522 : CheckData e8C_4522 e8K_4522 e8P_4522 e8G_4522 e8Ct_4522 e8Kt_4522 e8Q_4522 e8H_4522 := by
  decide +kernel
theorem e8ca_4522 : e8cert.CheckAt ⟨4522, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4522
def e8Ct_4523 : Fin 10 → Mat 10 := ![e8C_4644, e8C_3003, e8C_4216, e8C_5346, e8C_4288, e8C_5051, e8C_5039, e8C_3001, e8C_5506, e8C_4329]
def e8Kt_4523 : Fin 10 → Fin 10 → ℕ := ![e8K_4644, e8K_3003, e8K_4216, e8K_5346, e8K_4288, e8K_5051, e8K_5039, e8K_3001, e8K_5506, e8K_4329]
theorem e8ok_4523 : CheckData e8C_4523 e8K_4523 e8P_4523 e8G_4523 e8Ct_4523 e8Kt_4523 e8Q_4523 e8H_4523 := by
  decide +kernel
theorem e8ca_4523 : e8cert.CheckAt ⟨4523, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4523
def e8Ct_4524 : Fin 10 → Mat 10 := ![e8C_5374, e8C_3004, e8C_4217, e8C_5347, e8C_4289, e8C_5337, e8C_5498, e8C_5507, e8C_3001, e8C_4332]
def e8Kt_4524 : Fin 10 → Fin 10 → ℕ := ![e8K_5374, e8K_3004, e8K_4217, e8K_5347, e8K_4289, e8K_5337, e8K_5498, e8K_5507, e8K_3001, e8K_4332]
theorem e8ok_4524 : CheckData e8C_4524 e8K_4524 e8P_4524 e8G_4524 e8Ct_4524 e8Kt_4524 e8Q_4524 e8H_4524 := by
  decide +kernel
theorem e8ca_4524 : e8cert.CheckAt ⟨4524, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4524
def e8Ct_4525 : Fin 10 → Mat 10 := ![e8C_5395, e8C_3005, e8C_4220, e8C_4965, e8C_4290, e8C_5330, e8C_5342, e8C_5455, e8C_5471, e8C_4411]
def e8Kt_4525 : Fin 10 → Fin 10 → ℕ := ![e8K_5395, e8K_3005, e8K_4220, e8K_4965, e8K_4290, e8K_5330, e8K_5342, e8K_5455, e8K_5471, e8K_4411]
theorem e8ok_4525 : CheckData e8C_4525 e8K_4525 e8P_4525 e8G_4525 e8Ct_4525 e8Kt_4525 e8Q_4525 e8H_4525 := by
  decide +kernel
theorem e8ca_4525 : e8cert.CheckAt ⟨4525, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4525
def e8Ct_4526 : Fin 10 → Mat 10 := ![e8C_4464, e8C_3010, e8C_4183, e8C_4890, e8C_5482, e8C_5090, e8C_3952, e8C_5328, e8C_5333, e8C_4299]
def e8Kt_4526 : Fin 10 → Fin 10 → ℕ := ![e8K_4464, e8K_3010, e8K_4183, e8K_4890, e8K_5482, e8K_5090, e8K_3952, e8K_5328, e8K_5333, e8K_4299]
theorem e8ok_4526 : CheckData e8C_4526 e8K_4526 e8P_4526 e8G_4526 e8Ct_4526 e8Kt_4526 e8Q_4526 e8H_4526 := by
  decide +kernel
theorem e8ca_4526 : e8cert.CheckAt ⟨4526, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4526
def e8Ct_4527 : Fin 10 → Mat 10 := ![e8C_5204, e8C_5524, e8C_4485, e8C_3919, e8C_5355, e8C_4529, e8C_3918, e8C_5512, e8C_5514, e8C_3011]
def e8Kt_4527 : Fin 10 → Fin 10 → ℕ := ![e8K_5204, e8K_5524, e8K_4485, e8K_3919, e8K_5355, e8K_4529, e8K_3918, e8K_5512, e8K_5514, e8K_3011]
theorem e8ok_4527 : CheckData e8C_4527 e8K_4527 e8P_4527 e8G_4527 e8Ct_4527 e8Kt_4527 e8Q_4527 e8H_4527 := by
  decide +kernel
theorem e8ca_4527 : e8cert.CheckAt ⟨4527, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4527
def e8Ct_4528 : Fin 10 → Mat 10 := ![e8C_5507, e8C_3012, e8C_4265, e8C_5389, e8C_4330, e8C_5525, e8C_5385, e8C_5497, e8C_5505, e8C_4303]
def e8Kt_4528 : Fin 10 → Fin 10 → ℕ := ![e8K_5507, e8K_3012, e8K_4265, e8K_5389, e8K_4330, e8K_5525, e8K_5385, e8K_5497, e8K_5505, e8K_4303]
theorem e8ok_4528 : CheckData e8C_4528 e8K_4528 e8P_4528 e8G_4528 e8Ct_4528 e8Kt_4528 e8Q_4528 e8H_4528 := by
  decide +kernel
theorem e8ca_4528 : e8cert.CheckAt ⟨4528, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4528
def e8Ct_4529 : Fin 10 → Mat 10 := ![e8C_5364, e8C_5525, e8C_4498, e8C_3963, e8C_5354, e8C_3012, e8C_5160, e8C_5508, e8C_5510, e8C_4527]
def e8Kt_4529 : Fin 10 → Fin 10 → ℕ := ![e8K_5364, e8K_5525, e8K_4498, e8K_3963, e8K_5354, e8K_3012, e8K_5160, e8K_5508, e8K_5510, e8K_4527]
theorem e8ok_4529 : CheckData e8C_4529 e8K_4529 e8P_4529 e8G_4529 e8Ct_4529 e8Kt_4529 e8Q_4529 e8H_4529 := by
  decide +kernel
theorem e8ca_4529 : e8cert.CheckAt ⟨4529, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4529
def e8Ct_4530 : Fin 10 → Mat 10 := ![e8C_3014, e8C_3741, e8C_3028, e8C_4767, e8C_3831, e8C_4323, e8C_4310, e8C_3829, e8C_5441, e8C_5327]
def e8Kt_4530 : Fin 10 → Fin 10 → ℕ := ![e8K_3014, e8K_3741, e8K_3028, e8K_4767, e8K_3831, e8K_4323, e8K_4310, e8K_3829, e8K_5441, e8K_5327]
theorem e8ok_4530 : CheckData e8C_4530 e8K_4530 e8P_4530 e8G_4530 e8Ct_4530 e8Kt_4530 e8Q_4530 e8H_4530 := by
  decide +kernel
theorem e8ca_4530 : e8cert.CheckAt ⟨4530, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4530
def e8Ct_4531 : Fin 10 → Mat 10 := ![e8C_5441, e8C_3719, e8C_3030, e8C_4756, e8C_4574, e8C_4539, e8C_3016, e8C_5417, e8C_3014, e8C_5224]
def e8Kt_4531 : Fin 10 → Fin 10 → ℕ := ![e8K_5441, e8K_3719, e8K_3030, e8K_4756, e8K_4574, e8K_4539, e8K_3016, e8K_5417, e8K_3014, e8K_5224]
theorem e8ok_4531 : CheckData e8C_4531 e8K_4531 e8P_4531 e8G_4531 e8Ct_4531 e8Kt_4531 e8Q_4531 e8H_4531 := by
  decide +kernel
theorem e8ca_4531 : e8cert.CheckAt ⟨4531, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4531
def e8Ct_4532 : Fin 10 → Mat 10 := ![e8C_5327, e8C_3742, e8C_4563, e8C_4766, e8C_4013, e8C_4540, e8C_4538, e8C_3723, e8C_5224, e8C_3014]
def e8Kt_4532 : Fin 10 → Fin 10 → ℕ := ![e8K_5327, e8K_3742, e8K_4563, e8K_4766, e8K_4013, e8K_4540, e8K_4538, e8K_3723, e8K_5224, e8K_3014]
theorem e8ok_4532 : CheckData e8C_4532 e8K_4532 e8P_4532 e8G_4532 e8Ct_4532 e8Kt_4532 e8Q_4532 e8H_4532 := by
  decide +kernel
theorem e8ca_4532 : e8cert.CheckAt ⟨4532, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4532
def e8Ct_4533 : Fin 10 → Mat 10 := ![e8C_5399, e8C_3697, e8C_3032, e8C_4697, e8C_4570, e8C_4544, e8C_3015, e8C_4117, e8C_5413, e8C_4109]
def e8Kt_4533 : Fin 10 → Fin 10 → ℕ := ![e8K_5399, e8K_3697, e8K_3032, e8K_4697, e8K_4570, e8K_4544, e8K_3015, e8K_4117, e8K_5413, e8K_4109]
theorem e8ok_4533 : CheckData e8C_4533 e8K_4533 e8P_4533 e8G_4533 e8Ct_4533 e8Kt_4533 e8Q_4533 e8H_4533 := by
  decide +kernel
theorem e8ca_4533 : e8cert.CheckAt ⟨4533, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4533
def e8Ct_4534 : Fin 10 → Mat 10 := ![e8C_5491, e8C_3687, e8C_3033, e8C_4739, e8C_4568, e8C_3022, e8C_5526, e8C_4536, e8C_3015, e8C_5527]
def e8Kt_4534 : Fin 10 → Fin 10 → ℕ := ![e8K_5491, e8K_3687, e8K_3033, e8K_4739, e8K_4568, e8K_3022, e8K_5526, e8K_4536, e8K_3015, e8K_5527]
theorem e8ok_4534 : CheckData e8C_4534 e8K_4534 e8P_4534 e8G_4534 e8Ct_4534 e8Kt_4534 e8Q_4534 e8H_4534 := by
  decide +kernel
theorem e8ca_4534 : e8cert.CheckAt ⟨4534, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4534
def e8Ct_4535 : Fin 10 → Mat 10 := ![e8C_5492, e8C_3696, e8C_4569, e8C_4743, e8C_4640, e8C_3111, e8C_5415, e8C_3017, e8C_5527, e8C_3015]
def e8Kt_4535 : Fin 10 → Fin 10 → ℕ := ![e8K_5492, e8K_3696, e8K_4569, e8K_4743, e8K_4640, e8K_3111, e8K_5415, e8K_3017, e8K_5527, e8K_3015]
theorem e8ok_4535 : CheckData e8C_4535 e8K_4535 e8P_4535 e8G_4535 e8Ct_4535 e8Kt_4535 e8Q_4535 e8H_4535 := by
  decide +kernel
theorem e8ca_4535 : e8cert.CheckAt ⟨4535, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4535
def e8Ct_4536 : Fin 10 → Mat 10 := ![e8C_5493, e8C_3709, e8C_3035, e8C_4750, e8C_4572, e8C_3023, e8C_5528, e8C_3016, e8C_4534, e8C_5529]
def e8Kt_4536 : Fin 10 → Fin 10 → ℕ := ![e8K_5493, e8K_3709, e8K_3035, e8K_4750, e8K_4572, e8K_3023, e8K_5528, e8K_3016, e8K_4534, e8K_5529]
theorem e8ok_4536 : CheckData e8C_4536 e8K_4536 e8P_4536 e8G_4536 e8Ct_4536 e8Kt_4536 e8Q_4536 e8H_4536 := by
  decide +kernel
theorem e8ca_4536 : e8cert.CheckAt ⟨4536, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4536
def e8Ct_4537 : Fin 10 → Mat 10 := ![e8C_5494, e8C_3718, e8C_4573, e8C_4754, e8C_4643, e8C_3115, e8C_5530, e8C_5529, e8C_3017, e8C_3016]
def e8Kt_4537 : Fin 10 → Fin 10 → ℕ := ![e8K_5494, e8K_3718, e8K_4573, e8K_4754, e8K_4643, e8K_3115, e8K_5530, e8K_5529, e8K_3017, e8K_3016]
theorem e8ok_4537 : CheckData e8C_4537 e8K_4537 e8P_4537 e8G_4537 e8Ct_4537 e8Kt_4537 e8Q_4537 e8H_4537 := by
  decide +kernel
theorem e8ca_4537 : e8cert.CheckAt ⟨4537, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4537
def e8Ct_4538 : Fin 10 → Mat 10 := ![e8C_5326, e8C_3740, e8C_5032, e8C_4763, e8C_4646, e8C_3119, e8C_3017, e8C_5226, e8C_5530, e8C_4532]
def e8Kt_4538 : Fin 10 → Fin 10 → ℕ := ![e8K_5326, e8K_3740, e8K_5032, e8K_4763, e8K_4646, e8K_3119, e8K_3017, e8K_5226, e8K_5530, e8K_4532]
theorem e8ok_4538 : CheckData e8C_4538 e8K_4538 e8P_4538 e8G_4538 e8Ct_4538 e8Kt_4538 e8Q_4538 e8H_4538 := by
  decide +kernel
theorem e8ca_4538 : e8cert.CheckAt ⟨4538, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4538
def e8Ct_4539 : Fin 10 → Mat 10 := ![e8C_5040, e8C_3655, e8C_3041, e8C_4722, e8C_4581, e8C_3020, e8C_4531, e8C_5052, e8C_3018, e8C_4979]
def e8Kt_4539 : Fin 10 → Fin 10 → ℕ := ![e8K_5040, e8K_3655, e8K_3041, e8K_4722, e8K_4581, e8K_3020, e8K_4531, e8K_5052, e8K_3018, e8K_4979]
theorem e8ok_4539 : CheckData e8C_4539 e8K_4539 e8P_4539 e8G_4539 e8Ct_4539 e8Kt_4539 e8Q_4539 e8H_4539 := by
  decide +kernel
theorem e8ca_4539 : e8cert.CheckAt ⟨4539, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4539
def e8Ct_4540 : Fin 10 → Mat 10 := ![e8C_5437, e8C_3442, e8C_4582, e8C_4726, e8C_4414, e8C_3104, e8C_4532, e8C_3439, e8C_4979, e8C_3018]
def e8Kt_4540 : Fin 10 → Fin 10 → ℕ := ![e8K_5437, e8K_3442, e8K_4582, e8K_4726, e8K_4414, e8K_3104, e8K_4532, e8K_3439, e8K_4979, e8K_3018]
theorem e8ok_4540 : CheckData e8C_4540 e8K_4540 e8P_4540 e8G_4540 e8Ct_4540 e8Kt_4540 e8Q_4540 e8H_4540 := by
  decide +kernel
theorem e8ca_4540 : e8cert.CheckAt ⟨4540, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4540
def e8Ct_4541 : Fin 10 → Mat 10 := ![e8C_5504, e8C_3646, e8C_3043, e8C_4718, e8C_4585, e8C_3019, e8C_4544, e8C_4336, e8C_5502, e8C_4315]
def e8Kt_4541 : Fin 10 → Fin 10 → ℕ := ![e8K_5504, e8K_3646, e8K_3043, e8K_4718, e8K_4585, e8K_3019, e8K_4544, e8K_4336, e8K_5502, e8K_4315]
theorem e8ok_4541 : CheckData e8C_4541 e8K_4541 e8P_4541 e8G_4541 e8Ct_4541 e8Kt_4541 e8Q_4541 e8H_4541 := by
  decide +kernel
theorem e8ca_4541 : e8cert.CheckAt ⟨4541, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4541
def e8Ct_4542 : Fin 10 → Mat 10 := ![e8C_4328, e8C_3642, e8C_3044, e8C_4716, e8C_3044, e8C_5531, e8C_4545, e8C_4543, e8C_3019, e8C_4653]
def e8Kt_4542 : Fin 10 → Fin 10 → ℕ := ![e8K_4328, e8K_3642, e8K_3044, e8K_4716, e8K_3044, e8K_5531, e8K_4545, e8K_4543, e8K_3019, e8K_4653]
theorem e8ok_4542 : CheckData e8C_4542 e8K_4542 e8P_4542 e8G_4542 e8Ct_4542 e8Kt_4542 e8Q_4542 e8H_4542 := by
  decide +kernel
theorem e8ca_4542 : e8cert.CheckAt ⟨4542, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4542
def e8Ct_4543 : Fin 10 → Mat 10 := ![e8C_4329, e8C_3651, e8C_3045, e8C_4720, e8C_3045, e8C_5532, e8C_4547, e8C_3020, e8C_4542, e8C_4656]
def e8Kt_4543 : Fin 10 → Fin 10 → ℕ := ![e8K_4329, e8K_3651, e8K_3045, e8K_4720, e8K_3045, e8K_5532, e8K_4547, e8K_3020, e8K_4542, e8K_4656]
theorem e8ok_4543 : CheckData e8C_4543 e8K_4543 e8P_4543 e8G_4543 e8Ct_4543 e8Kt_4543 e8Q_4543 e8H_4543 := by
  decide +kernel
theorem e8ca_4543 : e8cert.CheckAt ⟨4543, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4543
def e8Ct_4544 : Fin 10 → Mat 10 := ![e8C_5424, e8C_3680, e8C_3046, e8C_4734, e8C_4589, e8C_3021, e8C_4533, e8C_4541, e8C_5533, e8C_4836]
def e8Kt_4544 : Fin 10 → Fin 10 → ℕ := ![e8K_5424, e8K_3680, e8K_3046, e8K_4734, e8K_4589, e8K_3021, e8K_4533, e8K_4541, e8K_5533, e8K_4836]
theorem e8ok_4544 : CheckData e8C_4544 e8K_4544 e8P_4544 e8G_4544 e8Ct_4544 e8Kt_4544 e8Q_4544 e8H_4544 := by
  decide +kernel
theorem e8ca_4544 : e8cert.CheckAt ⟨4544, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4544
def e8Ct_4545 : Fin 10 → Mat 10 := ![e8C_4331, e8C_3676, e8C_3047, e8C_4732, e8C_3047, e8C_5534, e8C_4546, e8C_4542, e8C_3021, e8C_4665]
def e8Kt_4545 : Fin 10 → Fin 10 → ℕ := ![e8K_4331, e8K_3676, e8K_3047, e8K_4732, e8K_3047, e8K_5534, e8K_4546, e8K_4542, e8K_3021, e8K_4665]
theorem e8ok_4545 : CheckData e8C_4545 e8K_4545 e8P_4545 e8G_4545 e8Ct_4545 e8Kt_4545 e8Q_4545 e8H_4545 := by
  decide +kernel
theorem e8ca_4545 : e8cert.CheckAt ⟨4545, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4545
def e8Ct_4546 : Fin 10 → Mat 10 := ![e8C_4332, e8C_3683, e8C_3048, e8C_4737, e8C_3048, e8C_5535, e8C_3022, e8C_4547, e8C_4545, e8C_4668]
def e8Kt_4546 : Fin 10 → Fin 10 → ℕ := ![e8K_4332, e8K_3683, e8K_3048, e8K_4737, e8K_3048, e8K_5535, e8K_3022, e8K_4547, e8K_4545, e8K_4668]
theorem e8ok_4546 : CheckData e8C_4546 e8K_4546 e8P_4546 e8G_4546 e8Ct_4546 e8Kt_4546 e8Q_4546 e8H_4546 := by
  decide +kernel
theorem e8ca_4546 : e8cert.CheckAt ⟨4546, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4546
def e8Ct_4547 : Fin 10 → Mat 10 := ![e8C_4333, e8C_3706, e8C_3049, e8C_4749, e8C_3049, e8C_5296, e8C_3023, e8C_4543, e8C_4546, e8C_4675]
def e8Kt_4547 : Fin 10 → Fin 10 → ℕ := ![e8K_4333, e8K_3706, e8K_3049, e8K_4749, e8K_3049, e8K_5296, e8K_3023, e8K_4543, e8K_4546, e8K_4675]
theorem e8ok_4547 : CheckData e8C_4547 e8K_4547 e8P_4547 e8G_4547 e8Ct_4547 e8Kt_4547 e8Q_4547 e8H_4547 := by
  decide +kernel
theorem e8ca_4547 : e8cert.CheckAt ⟨4547, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4547
def e8Ct_4548 : Fin 10 → Mat 10 := ![e8C_4557, e8C_3409, e8C_5271, e8C_3382, e8C_3187, e8C_3084, e8C_4550, e8C_3024, e8C_4944, e8C_3321]
def e8Kt_4548 : Fin 10 → Fin 10 → ℕ := ![e8K_4557, e8K_3409, e8K_5271, e8K_3382, e8K_3187, e8K_3084, e8K_4550, e8K_3024, e8K_4944, e8K_3321]
theorem e8ok_4548 : CheckData e8C_4548 e8K_4548 e8P_4548 e8G_4548 e8Ct_4548 e8Kt_4548 e8Q_4548 e8H_4548 := by
  decide +kernel
theorem e8ca_4548 : e8cert.CheckAt ⟨4548, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4548
def e8Ct_4549 : Fin 10 → Mat 10 := ![e8C_4558, e8C_3410, e8C_4655, e8C_4663, e8C_3188, e8C_3085, e8C_3026, e8C_4713, e8C_3024, e8C_3098]
def e8Kt_4549 : Fin 10 → Fin 10 → ℕ := ![e8K_4558, e8K_3410, e8K_4655, e8K_4663, e8K_3188, e8K_3085, e8K_3026, e8K_4713, e8K_3024, e8K_3098]
theorem e8ok_4549 : CheckData e8C_4549 e8K_4549 e8P_4549 e8G_4549 e8Ct_4549 e8Kt_4549 e8Q_4549 e8H_4549 := by
  decide +kernel
theorem e8ca_4549 : e8cert.CheckAt ⟨4549, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4549

theorem e8chunk90 : ∀ (i : ℕ) (h : i < 5739), 4500 ≤ i → i < 4550 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4500, e8ca_4501, e8ca_4502, e8ca_4503, e8ca_4504, e8ca_4505, e8ca_4506, e8ca_4507, e8ca_4508, e8ca_4509, e8ca_4510, e8ca_4511, e8ca_4512, e8ca_4513, e8ca_4514, e8ca_4515, e8ca_4516, e8ca_4517, e8ca_4518, e8ca_4519, e8ca_4520, e8ca_4521, e8ca_4522, e8ca_4523, e8ca_4524, e8ca_4525, e8ca_4526, e8ca_4527, e8ca_4528, e8ca_4529, e8ca_4530, e8ca_4531, e8ca_4532, e8ca_4533, e8ca_4534, e8ca_4535, e8ca_4536, e8ca_4537, e8ca_4538, e8ca_4539, e8ca_4540, e8ca_4541, e8ca_4542, e8ca_4543, e8ca_4544, e8ca_4545, e8ca_4546, e8ca_4547, e8ca_4548, e8ca_4549]

end QuiverMutation.COQ3
