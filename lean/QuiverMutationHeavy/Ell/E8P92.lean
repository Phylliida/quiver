import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4600–4649 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4600 : Fin 10 → Mat 10 := ![e8C_5384, e8C_3473, e8C_4024, e8C_4747, e8C_4611, e8C_4565, e8C_4601, e8C_4034, e8C_3057, e8C_4022]
def e8Kt_4600 : Fin 10 → Fin 10 → ℕ := ![e8K_5384, e8K_3473, e8K_4024, e8K_4747, e8K_4611, e8K_4565, e8K_4601, e8K_4034, e8K_3057, e8K_4022]
theorem e8ok_4600 : CheckData e8C_4600 e8K_4600 e8P_4600 e8G_4600 e8Ct_4600 e8Kt_4600 e8Q_4600 e8H_4600 := by
  decide +kernel
theorem e8ca_4600 : e8cert.CheckAt ⟨4600, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4600
def e8Ct_4601 : Fin 10 → Mat 10 := ![e8C_5398, e8C_3475, e8C_5388, e8C_4788, e8C_4613, e8C_4567, e8C_3058, e8C_4602, e8C_4600, e8C_5387]
def e8Kt_4601 : Fin 10 → Fin 10 → ℕ := ![e8K_5398, e8K_3475, e8K_5388, e8K_4788, e8K_4613, e8K_4567, e8K_3058, e8K_4602, e8K_4600, e8K_5387]
theorem e8ok_4601 : CheckData e8C_4601 e8K_4601 e8P_4601 e8G_4601 e8Ct_4601 e8Kt_4601 e8Q_4601 e8H_4601 := by
  decide +kernel
theorem e8ca_4601 : e8cert.CheckAt ⟨4601, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4601
def e8Ct_4602 : Fin 10 → Mat 10 := ![e8C_4063, e8C_3476, e8C_5555, e8C_4791, e8C_3885, e8C_4571, e8C_3059, e8C_4597, e8C_4601, e8C_5290]
def e8Kt_4602 : Fin 10 → Fin 10 → ℕ := ![e8K_4063, e8K_3476, e8K_5555, e8K_4791, e8K_3885, e8K_4571, e8K_3059, e8K_4597, e8K_4601, e8K_5290]
theorem e8ok_4602 : CheckData e8C_4602 e8K_4602 e8P_4602 e8G_4602 e8Ct_4602 e8Kt_4602 e8Q_4602 e8H_4602 := by
  decide +kernel
theorem e8ca_4602 : e8cert.CheckAt ⟨4602, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4602
def e8Ct_4603 : Fin 10 → Mat 10 := ![e8C_4431, e8C_3834, e8C_3062, e8C_4802, e8C_3062, e8C_4615, e8C_4598, e8C_3749, e8C_3060, e8C_4798]
def e8Kt_4603 : Fin 10 → Fin 10 → ℕ := ![e8K_4431, e8K_3834, e8K_3062, e8K_4802, e8K_3062, e8K_4615, e8K_4598, e8K_3749, e8K_3060, e8K_4798]
theorem e8ok_4603 : CheckData e8C_4603 e8K_4603 e8P_4603 e8G_4603 e8Ct_4603 e8Kt_4603 e8Q_4603 e8H_4603 := by
  decide +kernel
theorem e8ca_4603 : e8cert.CheckAt ⟨4603, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4603
def e8Ct_4604 : Fin 10 → Mat 10 := ![e8C_3061, e8C_3477, e8C_5252, e8C_4804, e8C_3225, e8C_4616, e8C_4000, e8C_3216, e8C_5197, e8C_3701]
def e8Kt_4604 : Fin 10 → Fin 10 → ℕ := ![e8K_3061, e8K_3477, e8K_5252, e8K_4804, e8K_3225, e8K_4616, e8K_4000, e8K_3216, e8K_5197, e8K_3701]
theorem e8ok_4604 : CheckData e8C_4604 e8K_4604 e8P_4604 e8G_4604 e8Ct_4604 e8Kt_4604 e8Q_4604 e8H_4604 := by
  decide +kernel
theorem e8ca_4604 : e8cert.CheckAt ⟨4604, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4604
def e8Ct_4605 : Fin 10 → Mat 10 := ![e8C_5250, e8C_3480, e8C_3749, e8C_4803, e8C_4609, e8C_4619, e8C_4597, e8C_3062, e8C_3751, e8C_5248]
def e8Kt_4605 : Fin 10 → Fin 10 → ℕ := ![e8K_5250, e8K_3480, e8K_3749, e8K_4803, e8K_4609, e8K_4619, e8K_4597, e8K_3062, e8K_3751, e8K_5248]
theorem e8ok_4605 : CheckData e8C_4605 e8K_4605 e8P_4605 e8G_4605 e8Ct_4605 e8Kt_4605 e8Q_4605 e8H_4605 := by
  decide +kernel
theorem e8ca_4605 : e8cert.CheckAt ⟨4605, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4605
def e8Ct_4606 : Fin 10 → Mat 10 := ![e8C_4440, e8C_3842, e8C_3063, e8C_4808, e8C_3063, e8C_4620, e8C_4610, e8C_3748, e8C_3747, e8C_4806]
def e8Kt_4606 : Fin 10 → Fin 10 → ℕ := ![e8K_4440, e8K_3842, e8K_3063, e8K_4808, e8K_3063, e8K_4620, e8K_4610, e8K_3748, e8K_3747, e8K_4806]
theorem e8ok_4606 : CheckData e8C_4606 e8K_4606 e8P_4606 e8G_4606 e8Ct_4606 e8Kt_4606 e8Q_4606 e8H_4606 := by
  decide +kernel
theorem e8ca_4606 : e8cert.CheckAt ⟨4606, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4606
def e8Ct_4607 : Fin 10 → Mat 10 := ![e8C_5556, e8C_3481, e8C_3747, e8C_4809, e8C_4608, e8C_4621, e8C_4611, e8C_3751, e8C_3063, e8C_3740]
def e8Kt_4607 : Fin 10 → Fin 10 → ℕ := ![e8K_5556, e8K_3481, e8K_3747, e8K_4809, e8K_4608, e8K_4621, e8K_4611, e8K_3751, e8K_3063, e8K_3740]
theorem e8ok_4607 : CheckData e8C_4607 e8K_4607 e8P_4607 e8G_4607 e8Ct_4607 e8Kt_4607 e8Q_4607 e8H_4607 := by
  decide +kernel
theorem e8ca_4607 : e8cert.CheckAt ⟨4607, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4607
def e8Ct_4608 : Fin 10 → Mat 10 := ![e8C_4810, e8C_3482, e8C_5247, e8C_4811, e8C_3064, e8C_4622, e8C_4612, e8C_4609, e8C_4607, e8C_5247]
def e8Kt_4608 : Fin 10 → Fin 10 → ℕ := ![e8K_4810, e8K_3482, e8K_5247, e8K_4811, e8K_3064, e8K_4622, e8K_4612, e8K_4609, e8K_4607, e8K_5247]
theorem e8ok_4608 : CheckData e8C_4608 e8K_4608 e8P_4608 e8G_4608 e8Ct_4608 e8Kt_4608 e8Q_4608 e8H_4608 := by
  decide +kernel
theorem e8ca_4608 : e8cert.CheckAt ⟨4608, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4608
def e8Ct_4609 : Fin 10 → Mat 10 := ![e8C_4048, e8C_3483, e8C_5288, e8C_4047, e8C_3065, e8C_4623, e8C_3885, e8C_4605, e8C_4608, e8C_5288]
def e8Kt_4609 : Fin 10 → Fin 10 → ℕ := ![e8K_4048, e8K_3483, e8K_5288, e8K_4047, e8K_3065, e8K_4623, e8K_3885, e8K_4605, e8K_4608, e8K_5288]
theorem e8ok_4609 : CheckData e8C_4609 e8K_4609 e8P_4609 e8G_4609 e8Ct_4609 e8Kt_4609 e8Q_4609 e8H_4609 := by
  decide +kernel
theorem e8ca_4609 : e8cert.CheckAt ⟨4609, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4609
def e8Ct_4610 : Fin 10 → Mat 10 := ![e8C_4145, e8C_3846, e8C_3066, e8C_4813, e8C_3066, e8C_4140, e8C_4023, e8C_4606, e8C_4021, e8C_4812]
def e8Kt_4610 : Fin 10 → Fin 10 → ℕ := ![e8K_4145, e8K_3846, e8K_3066, e8K_4813, e8K_3066, e8K_4140, e8K_4023, e8K_4606, e8K_4021, e8K_4812]
theorem e8ok_4610 : CheckData e8C_4610 e8K_4610 e8P_4610 e8G_4610 e8Ct_4610 e8Kt_4610 e8Q_4610 e8H_4610 := by
  decide +kernel
theorem e8ca_4610 : e8cert.CheckAt ⟨4610, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4610
def e8Ct_4611 : Fin 10 → Mat 10 := ![e8C_5359, e8C_3484, e8C_4021, e8C_4814, e8C_4612, e8C_4628, e8C_4600, e8C_4607, e8C_3066, e8C_4871]
def e8Kt_4611 : Fin 10 → Fin 10 → ℕ := ![e8K_5359, e8K_3484, e8K_4021, e8K_4814, e8K_4612, e8K_4628, e8K_4600, e8K_4607, e8K_3066, e8K_4871]
theorem e8ok_4611 : CheckData e8C_4611 e8K_4611 e8P_4611 e8G_4611 e8Ct_4611 e8Kt_4611 e8Q_4611 e8H_4611 := by
  decide +kernel
theorem e8ca_4611 : e8cert.CheckAt ⟨4611, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4611
def e8Ct_4612 : Fin 10 → Mat 10 := ![e8C_4815, e8C_3485, e8C_5557, e8C_4816, e8C_3067, e8C_4629, e8C_4613, e8C_4608, e8C_4611, e8C_5557]
def e8Kt_4612 : Fin 10 → Fin 10 → ℕ := ![e8K_4815, e8K_3485, e8K_5557, e8K_4816, e8K_3067, e8K_4629, e8K_4613, e8K_4608, e8K_4611, e8K_5557]
theorem e8ok_4612 : CheckData e8C_4612 e8K_4612 e8P_4612 e8G_4612 e8Ct_4612 e8Kt_4612 e8Q_4612 e8H_4612 := by
  decide +kernel
theorem e8ca_4612 : e8cert.CheckAt ⟨4612, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4612
def e8Ct_4613 : Fin 10 → Mat 10 := ![e8C_4057, e8C_3486, e8C_5289, e8C_4056, e8C_3068, e8C_3887, e8C_4601, e8C_3885, e8C_4612, e8C_5289]
def e8Kt_4613 : Fin 10 → Fin 10 → ℕ := ![e8K_4057, e8K_3486, e8K_5289, e8K_4056, e8K_3068, e8K_3887, e8K_4601, e8K_3885, e8K_4612, e8K_5289]
theorem e8ok_4613 : CheckData e8C_4613 e8K_4613 e8P_4613 e8G_4613 e8Ct_4613 e8Kt_4613 e8Q_4613 e8H_4613 := by
  decide +kernel
theorem e8ca_4613 : e8cert.CheckAt ⟨4613, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4613
def e8Ct_4614 : Fin 10 → Mat 10 := ![e8C_5468, e8C_3857, e8C_3071, e8C_4822, e8C_4618, e8C_4355, e8C_3752, e8C_3070, e8C_3736, e8C_4356]
def e8Kt_4614 : Fin 10 → Fin 10 → ℕ := ![e8K_5468, e8K_3857, e8K_3071, e8K_4822, e8K_4618, e8K_4355, e8K_3752, e8K_3070, e8K_3736, e8K_4356]
theorem e8ok_4614 : CheckData e8C_4614 e8K_4614 e8P_4614 e8G_4614 e8Ct_4614 e8Kt_4614 e8Q_4614 e8H_4614 := by
  decide +kernel
theorem e8ca_4614 : e8cert.CheckAt ⟨4614, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4614
def e8Ct_4615 : Fin 10 → Mat 10 := ![e8C_4162, e8C_3854, e8C_3072, e8C_4820, e8C_3072, e8C_4581, e8C_4603, e8C_5243, e8C_3070, e8C_4817]
def e8Kt_4615 : Fin 10 → Fin 10 → ℕ := ![e8K_4162, e8K_3854, e8K_3072, e8K_4820, e8K_3072, e8K_4581, e8K_4603, e8K_5243, e8K_3070, e8K_4817]
theorem e8ok_4615 : CheckData e8C_4615 e8K_4615 e8P_4615 e8G_4615 e8Ct_4615 e8Kt_4615 e8Q_4615 e8H_4615 := by
  decide +kernel
theorem e8ca_4615 : e8cert.CheckAt ⟨4615, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4615
def e8Ct_4616 : Fin 10 → Mat 10 := ![e8C_3071, e8C_3487, e8C_5468, e8C_4040, e8C_3239, e8C_4577, e8C_4604, e8C_3232, e8C_5352, e8C_5193]
def e8Kt_4616 : Fin 10 → Fin 10 → ℕ := ![e8K_3071, e8K_3487, e8K_5468, e8K_4040, e8K_3239, e8K_4577, e8K_4604, e8K_3232, e8K_5352, e8K_5193]
theorem e8ok_4616 : CheckData e8C_4616 e8K_4616 e8P_4616 e8G_4616 e8Ct_4616 e8Kt_4616 e8Q_4616 e8H_4616 := by
  decide +kernel
theorem e8ca_4616 : e8cert.CheckAt ⟨4616, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4616
def e8Ct_4617 : Fin 10 → Mat 10 := ![e8C_5558, e8C_3488, e8C_3736, e8C_4823, e8C_4621, e8C_4578, e8C_3751, e8C_4619, e8C_3071, e8C_5236]
def e8Kt_4617 : Fin 10 → Fin 10 → ℕ := ![e8K_5558, e8K_3488, e8K_3736, e8K_4823, e8K_4621, e8K_4578, e8K_3751, e8K_4619, e8K_3071, e8K_5236]
theorem e8ok_4617 : CheckData e8C_4617 e8K_4617 e8P_4617 e8G_4617 e8Ct_4617 e8Kt_4617 e8Q_4617 e8H_4617 := by
  decide +kernel
theorem e8ca_4617 : e8cert.CheckAt ⟨4617, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4617
def e8Ct_4618 : Fin 10 → Mat 10 := ![e8C_5193, e8C_5035, e8C_4132, e8C_4403, e8C_4620, e8C_4579, e8C_3748, e8C_4614, e8C_3734, e8C_3071]
def e8Kt_4618 : Fin 10 → Fin 10 → ℕ := ![e8K_5193, e8K_5035, e8K_4132, e8K_4403, e8K_4620, e8K_4579, e8K_3748, e8K_4614, e8K_3734, e8K_3071]
theorem e8ok_4618 : CheckData e8C_4618 e8K_4618 e8P_4618 e8G_4618 e8Ct_4618 e8Kt_4618 e8Q_4618 e8H_4618 := by
  decide +kernel
theorem e8ca_4618 : e8cert.CheckAt ⟨4618, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4618
def e8Ct_4619 : Fin 10 → Mat 10 := ![e8C_5401, e8C_3490, e8C_5243, e8C_4821, e8C_4623, e8C_4580, e8C_4605, e8C_3072, e8C_4617, e8C_5559]
def e8Kt_4619 : Fin 10 → Fin 10 → ℕ := ![e8K_5401, e8K_3490, e8K_5243, e8K_4821, e8K_4623, e8K_4580, e8K_4605, e8K_3072, e8K_4617, e8K_5559]
theorem e8ok_4619 : CheckData e8C_4619 e8K_4619 e8P_4619 e8G_4619 e8Ct_4619 e8Kt_4619 e8Q_4619 e8H_4619 := by
  decide +kernel
theorem e8ca_4619 : e8cert.CheckAt ⟨4619, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4619
def e8Ct_4620 : Fin 10 → Mat 10 := ![e8C_4446, e8C_3861, e8C_3073, e8C_4827, e8C_3073, e8C_4624, e8C_4606, e8C_4618, e8C_5241, e8C_4825]
def e8Kt_4620 : Fin 10 → Fin 10 → ℕ := ![e8K_4446, e8K_3861, e8K_3073, e8K_4827, e8K_3073, e8K_4624, e8K_4606, e8K_4618, e8K_5241, e8K_4825]
theorem e8ok_4620 : CheckData e8C_4620 e8K_4620 e8P_4620 e8G_4620 e8Ct_4620 e8Kt_4620 e8Q_4620 e8H_4620 := by
  decide +kernel
theorem e8ca_4620 : e8cert.CheckAt ⟨4620, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4620
def e8Ct_4621 : Fin 10 → Mat 10 := ![e8C_5560, e8C_3491, e8C_5241, e8C_4828, e8C_4622, e8C_4625, e8C_4607, e8C_4617, e8C_3073, e8C_5233]
def e8Kt_4621 : Fin 10 → Fin 10 → ℕ := ![e8K_5560, e8K_3491, e8K_5241, e8K_4828, e8K_4622, e8K_4625, e8K_4607, e8K_4617, e8K_3073, e8K_5233]
theorem e8ok_4621 : CheckData e8C_4621 e8K_4621 e8P_4621 e8G_4621 e8Ct_4621 e8Kt_4621 e8Q_4621 e8H_4621 := by
  decide +kernel
theorem e8ca_4621 : e8cert.CheckAt ⟨4621, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4621
def e8Ct_4622 : Fin 10 → Mat 10 := ![e8C_4829, e8C_3492, e8C_5561, e8C_4830, e8C_3074, e8C_4626, e8C_4608, e8C_4623, e8C_4621, e8C_5561]
def e8Kt_4622 : Fin 10 → Fin 10 → ℕ := ![e8K_4829, e8K_3492, e8K_5561, e8K_4830, e8K_3074, e8K_4626, e8K_4608, e8K_4623, e8K_4621, e8K_5561]
theorem e8ok_4622 : CheckData e8C_4622 e8K_4622 e8P_4622 e8G_4622 e8Ct_4622 e8Kt_4622 e8Q_4622 e8H_4622 := by
  decide +kernel
theorem e8ca_4622 : e8cert.CheckAt ⟨4622, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4622
def e8Ct_4623 : Fin 10 → Mat 10 := ![e8C_4076, e8C_3493, e8C_5291, e8C_4075, e8C_3075, e8C_3886, e8C_4609, e8C_4619, e8C_4622, e8C_5291]
def e8Kt_4623 : Fin 10 → Fin 10 → ℕ := ![e8K_4076, e8K_3493, e8K_5291, e8K_4075, e8K_3075, e8K_3886, e8K_4609, e8K_4619, e8K_4622, e8K_5291]
theorem e8ok_4623 : CheckData e8C_4623 e8K_4623 e8P_4623 e8G_4623 e8Ct_4623 e8Kt_4623 e8Q_4623 e8H_4623 := by
  decide +kernel
theorem e8ca_4623 : e8cert.CheckAt ⟨4623, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4623
def e8Ct_4624 : Fin 10 → Mat 10 := ![e8C_4146, e8C_3865, e8C_3076, e8C_4832, e8C_3076, e8C_4585, e8C_4140, e8C_4620, e8C_5562, e8C_4831]
def e8Kt_4624 : Fin 10 → Fin 10 → ℕ := ![e8K_4146, e8K_3865, e8K_3076, e8K_4832, e8K_3076, e8K_4585, e8K_4140, e8K_4620, e8K_5562, e8K_4831]
theorem e8ok_4624 : CheckData e8C_4624 e8K_4624 e8P_4624 e8G_4624 e8Ct_4624 e8Kt_4624 e8Q_4624 e8H_4624 := by
  decide +kernel
theorem e8ca_4624 : e8cert.CheckAt ⟨4624, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4624
def e8Ct_4625 : Fin 10 → Mat 10 := ![e8C_5365, e8C_3494, e8C_5562, e8C_4833, e8C_4626, e8C_4584, e8C_4628, e8C_4621, e8C_3076, e8C_5563]
def e8Kt_4625 : Fin 10 → Fin 10 → ℕ := ![e8K_5365, e8K_3494, e8K_5562, e8K_4833, e8K_4626, e8K_4584, e8K_4628, e8K_4621, e8K_3076, e8K_5563]
theorem e8ok_4625 : CheckData e8C_4625 e8K_4625 e8P_4625 e8G_4625 e8Ct_4625 e8Kt_4625 e8Q_4625 e8H_4625 := by
  decide +kernel
theorem e8ca_4625 : e8cert.CheckAt ⟨4625, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4625
def e8Ct_4626 : Fin 10 → Mat 10 := ![e8C_4834, e8C_3495, e8C_5564, e8C_4835, e8C_3077, e8C_4627, e8C_4629, e8C_4622, e8C_4625, e8C_5564]
def e8Kt_4626 : Fin 10 → Fin 10 → ℕ := ![e8K_4834, e8K_3495, e8K_5564, e8K_4835, e8K_3077, e8K_4627, e8K_4629, e8K_4622, e8K_4625, e8K_5564]
theorem e8ok_4626 : CheckData e8C_4626 e8K_4626 e8P_4626 e8G_4626 e8Ct_4626 e8Kt_4626 e8Q_4626 e8H_4626 := by
  decide +kernel
theorem e8ca_4626 : e8cert.CheckAt ⟨4626, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4626
def e8Ct_4627 : Fin 10 → Mat 10 := ![e8C_4082, e8C_3496, e8C_5292, e8C_4081, e8C_3078, e8C_4586, e8C_4630, e8C_3886, e8C_4626, e8C_5292]
def e8Kt_4627 : Fin 10 → Fin 10 → ℕ := ![e8K_4082, e8K_3496, e8K_5292, e8K_4081, e8K_3078, e8K_4586, e8K_4630, e8K_3886, e8K_4626, e8K_5292]
theorem e8ok_4627 : CheckData e8C_4627 e8K_4627 e8P_4627 e8G_4627 e8Ct_4627 e8Kt_4627 e8Q_4627 e8H_4627 := by
  decide +kernel
theorem e8ca_4627 : e8cert.CheckAt ⟨4627, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4627
def e8Ct_4628 : Fin 10 → Mat 10 := ![e8C_4014, e8C_3497, e8C_5386, e8C_4015, e8C_4629, e8C_4588, e8C_4611, e8C_4625, e8C_3080, e8C_5486]
def e8Kt_4628 : Fin 10 → Fin 10 → ℕ := ![e8K_4014, e8K_3497, e8K_5386, e8K_4015, e8K_4629, e8K_4588, e8K_4611, e8K_4625, e8K_3080, e8K_5486]
theorem e8ok_4628 : CheckData e8C_4628 e8K_4628 e8P_4628 e8G_4628 e8Ct_4628 e8Kt_4628 e8Q_4628 e8H_4628 := by
  decide +kernel
theorem e8ca_4628 : e8cert.CheckAt ⟨4628, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4628
def e8Ct_4629 : Fin 10 → Mat 10 := ![e8C_4299, e8C_3498, e8C_5482, e8C_4298, e8C_3081, e8C_4630, e8C_4612, e8C_4626, e8C_4628, e8C_5482]
def e8Kt_4629 : Fin 10 → Fin 10 → ℕ := ![e8K_4299, e8K_3498, e8K_5482, e8K_4298, e8K_3081, e8K_4630, e8K_4612, e8K_4626, e8K_4628, e8K_5482]
theorem e8ok_4629 : CheckData e8C_4629 e8K_4629 e8P_4629 e8G_4629 e8Ct_4629 e8Kt_4629 e8Q_4629 e8H_4629 := by
  decide +kernel
theorem e8ca_4629 : e8cert.CheckAt ⟨4629, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4629
def e8Ct_4630 : Fin 10 → Mat 10 := ![e8C_4101, e8C_3499, e8C_5294, e8C_4100, e8C_3082, e8C_4590, e8C_3887, e8C_4627, e8C_4629, e8C_5294]
def e8Kt_4630 : Fin 10 → Fin 10 → ℕ := ![e8K_4101, e8K_3499, e8K_5294, e8K_4100, e8K_3082, e8K_4590, e8K_3887, e8K_4627, e8K_4629, e8K_5294]
theorem e8ok_4630 : CheckData e8C_4630 e8K_4630 e8P_4630 e8G_4630 e8Ct_4630 e8Kt_4630 e8Q_4630 e8H_4630 := by
  decide +kernel
theorem e8ca_4630 : e8cert.CheckAt ⟨4630, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4630
def e8Ct_4631 : Fin 10 → Mat 10 := ![e8C_3120, e8C_3500, e8C_5495, e8C_3381, e8C_4944, e8C_4647, e8C_4637, e8C_4632, e8C_3084, e8C_3379]
def e8Kt_4631 : Fin 10 → Fin 10 → ℕ := ![e8K_3120, e8K_3500, e8K_5495, e8K_3381, e8K_4944, e8K_4647, e8K_4637, e8K_4632, e8K_3084, e8K_3379]
theorem e8ok_4631 : CheckData e8C_4631 e8K_4631 e8P_4631 e8G_4631 e8Ct_4631 e8Kt_4631 e8Q_4631 e8H_4631 := by
  decide +kernel
theorem e8ca_4631 : e8cert.CheckAt ⟨4631, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4631
def e8Ct_4632 : Fin 10 → Mat 10 := ![e8C_3122, e8C_3502, e8C_5496, e8C_4860, e8C_4713, e8C_4648, e8C_4287, e8C_3085, e8C_4631, e8C_4832]
def e8Kt_4632 : Fin 10 → Fin 10 → ℕ := ![e8K_3122, e8K_3502, e8K_5496, e8K_4860, e8K_4713, e8K_4648, e8K_4287, e8K_3085, e8K_4631, e8K_4832]
theorem e8ok_4632 : CheckData e8C_4632 e8K_4632 e8P_4632 e8G_4632 e8Ct_4632 e8Kt_4632 e8Q_4632 e8H_4632 := by
  decide +kernel
theorem e8ca_4632 : e8cert.CheckAt ⟨4632, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4632
def e8Ct_4633 : Fin 10 → Mat 10 := ![e8C_4691, e8C_5039, e8C_4585, e8C_4861, e8C_4583, e8C_4649, e8C_4644, e8C_4831, e8C_3086, e8C_3085]
def e8Kt_4633 : Fin 10 → Fin 10 → ℕ := ![e8K_4691, e8K_5039, e8K_4585, e8K_4861, e8K_4583, e8K_4649, e8K_4644, e8K_4831, e8K_3086, e8K_3085]
theorem e8ok_4633 : CheckData e8C_4633 e8K_4633 e8P_4633 e8G_4633 e8Ct_4633 e8Kt_4633 e8Q_4633 e8H_4633 := by
  decide +kernel
theorem e8ca_4633 : e8cert.CheckAt ⟨4633, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4633
def e8Ct_4634 : Fin 10 → Mat 10 := ![e8C_4357, e8C_5042, e8C_3086, e8C_4735, e8C_3150, e8C_4650, e8C_4516, e8C_3638, e8C_4585, e8C_3646]
def e8Kt_4634 : Fin 10 → Fin 10 → ℕ := ![e8K_4357, e8K_5042, e8K_3086, e8K_4735, e8K_3150, e8K_4650, e8K_4516, e8K_3638, e8K_4585, e8K_3646]
theorem e8ok_4634 : CheckData e8C_4634 e8K_4634 e8P_4634 e8G_4634 e8Ct_4634 e8Kt_4634 e8Q_4634 e8H_4634 := by
  decide +kernel
theorem e8ca_4634 : e8cert.CheckAt ⟨4634, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4634
def e8Ct_4635 : Fin 10 → Mat 10 := ![e8C_4693, e8C_5436, e8C_3150, e8C_4158, e8C_3086, e8C_3931, e8C_5372, e8C_3368, e8C_4583, e8C_3273]
def e8Kt_4635 : Fin 10 → Fin 10 → ℕ := ![e8K_4693, e8K_5436, e8K_3150, e8K_4158, e8K_3086, e8K_3931, e8K_5372, e8K_3368, e8K_4583, e8K_3273]
theorem e8ok_4635 : CheckData e8C_4635 e8K_4635 e8P_4635 e8G_4635 e8Ct_4635 e8Kt_4635 e8Q_4635 e8H_4635 := by
  decide +kernel
theorem e8ca_4635 : e8cert.CheckAt ⟨4635, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4635
def e8Ct_4636 : Fin 10 → Mat 10 := ![e8C_4239, e8C_4236, e8C_3638, e8C_3369, e8C_3368, e8C_4408, e8C_4234, e8C_3086, e8C_3371, e8C_3374]
def e8Kt_4636 : Fin 10 → Fin 10 → ℕ := ![e8K_4239, e8K_4236, e8K_3638, e8K_3369, e8K_3368, e8K_4408, e8K_4234, e8K_3086, e8K_3371, e8K_3374]
theorem e8ok_4636 : CheckData e8C_4636 e8K_4636 e8P_4636 e8G_4636 e8Ct_4636 e8Kt_4636 e8Q_4636 e8H_4636 := by
  decide +kernel
theorem e8ca_4636 : e8cert.CheckAt ⟨4636, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4636
def e8Ct_4637 : Fin 10 → Mat 10 := ![e8C_3126, e8C_3507, e8C_5497, e8C_3354, e8C_5373, e8C_4303, e8C_4638, e8C_4631, e8C_3087, e8C_3345]
def e8Kt_4637 : Fin 10 → Fin 10 → ℕ := ![e8K_3126, e8K_3507, e8K_5497, e8K_3354, e8K_5373, e8K_4303, e8K_4638, e8K_4631, e8K_3087, e8K_3345]
theorem e8ok_4637 : CheckData e8C_4637 e8K_4637 e8P_4637 e8G_4637 e8Ct_4637 e8Kt_4637 e8Q_4637 e8H_4637 := by
  decide +kernel
theorem e8ca_4637 : e8cert.CheckAt ⟨4637, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4637
def e8Ct_4638 : Fin 10 → Mat 10 := ![e8C_3128, e8C_3509, e8C_5498, e8C_4862, e8C_5536, e8C_4289, e8C_3088, e8C_4287, e8C_4637, e8C_4930]
def e8Kt_4638 : Fin 10 → Fin 10 → ℕ := ![e8K_3128, e8K_3509, e8K_5498, e8K_4862, e8K_5536, e8K_4289, e8K_3088, e8K_4287, e8K_4637, e8K_4930]
theorem e8ok_4638 : CheckData e8C_4638 e8K_4638 e8P_4638 e8G_4638 e8Ct_4638 e8Kt_4638 e8Q_4638 e8H_4638 := by
  decide +kernel
theorem e8ca_4638 : e8cert.CheckAt ⟨4638, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4638
def e8Ct_4639 : Fin 10 → Mat 10 := ![e8C_4672, e8C_4673, e8C_4684, e8C_4863, e8C_5565, e8C_4670, e8C_4927, e8C_4641, e8C_3089, e8C_3088]
def e8Kt_4639 : Fin 10 → Fin 10 → ℕ := ![e8K_4672, e8K_4673, e8K_4684, e8K_4863, e8K_5565, e8K_4670, e8K_4927, e8K_4641, e8K_3089, e8K_3088]
theorem e8ok_4639 : CheckData e8C_4639 e8K_4639 e8P_4639 e8G_4639 e8Ct_4639 e8Kt_4639 e8Q_4639 e8H_4639 := by
  decide +kernel
theorem e8ca_4639 : e8cert.CheckAt ⟨4639, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4639
def e8Ct_4640 : Fin 10 → Mat 10 := ![e8C_3338, e8C_4909, e8C_3349, e8C_4864, e8C_3089, e8C_4535, e8C_4913, e8C_3093, e8C_5565, e8C_4552]
def e8Kt_4640 : Fin 10 → Fin 10 → ℕ := ![e8K_3338, e8K_4909, e8K_3349, e8K_4864, e8K_3089, e8K_4535, e8K_4913, e8K_3093, e8K_5565, e8K_4552]
theorem e8ok_4640 : CheckData e8C_4640 e8K_4640 e8P_4640 e8G_4640 e8Ct_4640 e8Kt_4640 e8Q_4640 e8H_4640 := by
  decide +kernel
theorem e8ca_4640 : e8cert.CheckAt ⟨4640, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4640
def e8Ct_4641 : Fin 10 → Mat 10 := ![e8C_4698, e8C_5046, e8C_5237, e8C_4865, e8C_5566, e8C_4677, e8C_5567, e8C_3091, e8C_4639, e8C_3090]
def e8Kt_4641 : Fin 10 → Fin 10 → ℕ := ![e8K_4698, e8K_5046, e8K_5237, e8K_4865, e8K_5566, e8K_4677, e8K_5567, e8K_3091, e8K_4639, e8K_3090]
theorem e8ok_4641 : CheckData e8C_4641 e8K_4641 e8P_4641 e8G_4641 e8Ct_4641 e8Kt_4641 e8Q_4641 e8H_4641 := by
  decide +kernel
theorem e8ca_4641 : e8cert.CheckAt ⟨4641, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4641
def e8Ct_4642 : Fin 10 → Mat 10 := ![e8C_3562, e8C_5049, e8C_3091, e8C_4866, e8C_5466, e8C_5094, e8C_4029, e8C_5237, e8C_3092, e8C_4320]
def e8Kt_4642 : Fin 10 → Fin 10 → ℕ := ![e8K_3562, e8K_5049, e8K_3091, e8K_4866, e8K_5466, e8K_5094, e8K_4029, e8K_5237, e8K_3092, e8K_4320]
theorem e8ok_4642 : CheckData e8C_4642 e8K_4642 e8P_4642 e8G_4642 e8Ct_4642 e8Kt_4642 e8Q_4642 e8H_4642 := by
  decide +kernel
theorem e8ca_4642 : e8cert.CheckAt ⟨4642, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4642
def e8Ct_4643 : Fin 10 → Mat 10 := ![e8C_4701, e8C_5568, e8C_5466, e8C_4867, e8C_3091, e8C_4537, e8C_5569, e8C_5566, e8C_3093, e8C_4554]
def e8Kt_4643 : Fin 10 → Fin 10 → ℕ := ![e8K_4701, e8K_5568, e8K_5466, e8K_4867, e8K_3091, e8K_4537, e8K_5569, e8K_5566, e8K_3093, e8K_4554]
theorem e8ok_4643 : CheckData e8C_4643 e8K_4643 e8P_4643 e8G_4643 e8Ct_4643 e8Kt_4643 e8Q_4643 e8H_4643 := by
  decide +kernel
theorem e8ca_4643 : e8cert.CheckAt ⟨4643, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4643
def e8Ct_4644 : Fin 10 → Mat 10 := ![e8C_3997, e8C_4523, e8C_4029, e8C_4868, e8C_5569, e8C_4681, e8C_3091, e8C_5570, e8C_3094, e8C_4633]
def e8Kt_4644 : Fin 10 → Fin 10 → ℕ := ![e8K_3997, e8K_4523, e8K_4029, e8K_4868, e8K_5569, e8K_4681, e8K_3091, e8K_5570, e8K_3094, e8K_4633]
theorem e8ok_4644 : CheckData e8C_4644 e8K_4644 e8P_4644 e8G_4644 e8Ct_4644 e8Kt_4644 e8Q_4644 e8H_4644 := by
  decide +kernel
theorem e8ca_4644 : e8cert.CheckAt ⟨4644, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4644
def e8Ct_4645 : Fin 10 → Mat 10 := ![e8C_4704, e8C_3093, e8C_4914, e8C_4870, e8C_3519, e8C_4313, e8C_4876, e8C_4909, e8C_5568, e8C_3417]
def e8Kt_4645 : Fin 10 → Fin 10 → ℕ := ![e8K_4704, e8K_3093, e8K_4914, e8K_4870, e8K_3519, e8K_4313, e8K_4876, e8K_4909, e8K_5568, e8K_3417]
theorem e8ok_4645 : CheckData e8C_4645 e8K_4645 e8P_4645 e8G_4645 e8Ct_4645 e8Kt_4645 e8Q_4645 e8H_4645 := by
  decide +kernel
theorem e8ca_4645 : e8cert.CheckAt ⟨4645, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4645
def e8Ct_4646 : Fin 10 → Mat 10 := ![e8C_4456, e8C_5328, e8C_4464, e8C_4871, e8C_3094, e8C_4538, e8C_3093, e8C_5371, e8C_5569, e8C_5372]
def e8Kt_4646 : Fin 10 → Fin 10 → ℕ := ![e8K_4456, e8K_5328, e8K_4464, e8K_4871, e8K_3094, e8K_4538, e8K_3093, e8K_5371, e8K_5569, e8K_5372]
theorem e8ok_4646 : CheckData e8C_4646 e8K_4646 e8P_4646 e8G_4646 e8Ct_4646 e8Kt_4646 e8Q_4646 e8H_4646 := by
  decide +kernel
theorem e8ca_4646 : e8cert.CheckAt ⟨4646, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4646
def e8Ct_4647 : Fin 10 → Mat 10 := ![e8C_3139, e8C_3524, e8C_5059, e8C_3196, e8C_5061, e8C_4651, e8C_4631, e8C_4648, e8C_3095, e8C_3194]
def e8Kt_4647 : Fin 10 → Fin 10 → ℕ := ![e8K_3139, e8K_3524, e8K_5059, e8K_3196, e8K_5061, e8K_4651, e8K_4631, e8K_4648, e8K_3095, e8K_3194]
theorem e8ok_4647 : CheckData e8C_4647 e8K_4647 e8P_4647 e8G_4647 e8Ct_4647 e8Kt_4647 e8Q_4647 e8H_4647 := by
  decide +kernel
theorem e8ca_4647 : e8cert.CheckAt ⟨4647, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4647
def e8Ct_4648 : Fin 10 → Mat 10 := ![e8C_3141, e8C_3526, e8C_5039, e8C_4779, e8C_5041, e8C_4288, e8C_4632, e8C_3096, e8C_4647, e8C_4778]
def e8Kt_4648 : Fin 10 → Fin 10 → ℕ := ![e8K_3141, e8K_3526, e8K_5039, e8K_4779, e8K_5041, e8K_4288, e8K_4632, e8K_3096, e8K_4647, e8K_4778]
theorem e8ok_4648 : CheckData e8C_4648 e8K_4648 e8P_4648 e8G_4648 e8Ct_4648 e8Kt_4648 e8Q_4648 e8H_4648 := by
  decide +kernel
theorem e8ca_4648 : e8cert.CheckAt ⟨4648, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4648
def e8Ct_4649 : Fin 10 → Mat 10 := ![e8C_4709, e8C_5059, e8C_5015, e8C_3772, e8C_3771, e8C_4658, e8C_4633, e8C_3770, e8C_3097, e8C_3096]
def e8Kt_4649 : Fin 10 → Fin 10 → ℕ := ![e8K_4709, e8K_5059, e8K_5015, e8K_3772, e8K_3771, e8K_4658, e8K_4633, e8K_3770, e8K_3097, e8K_3096]
theorem e8ok_4649 : CheckData e8C_4649 e8K_4649 e8P_4649 e8G_4649 e8Ct_4649 e8Kt_4649 e8Q_4649 e8H_4649 := by
  decide +kernel
theorem e8ca_4649 : e8cert.CheckAt ⟨4649, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4649

theorem e8chunk92 : ∀ (i : ℕ) (h : i < 5739), 4600 ≤ i → i < 4650 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4600, e8ca_4601, e8ca_4602, e8ca_4603, e8ca_4604, e8ca_4605, e8ca_4606, e8ca_4607, e8ca_4608, e8ca_4609, e8ca_4610, e8ca_4611, e8ca_4612, e8ca_4613, e8ca_4614, e8ca_4615, e8ca_4616, e8ca_4617, e8ca_4618, e8ca_4619, e8ca_4620, e8ca_4621, e8ca_4622, e8ca_4623, e8ca_4624, e8ca_4625, e8ca_4626, e8ca_4627, e8ca_4628, e8ca_4629, e8ca_4630, e8ca_4631, e8ca_4632, e8ca_4633, e8ca_4634, e8ca_4635, e8ca_4636, e8ca_4637, e8ca_4638, e8ca_4639, e8ca_4640, e8ca_4641, e8ca_4642, e8ca_4643, e8ca_4644, e8ca_4645, e8ca_4646, e8ca_4647, e8ca_4648, e8ca_4649]

end QuiverMutation.COQ3
