import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4700–4749 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4700 : Fin 10 → Mat 10 := ![e8C_3599, e8C_3133, e8C_3560, e8C_4927, e8C_5595, e8C_5590, e8C_3551, e8C_4671, e8C_3135, e8C_3515]
def e8Kt_4700 : Fin 10 → Fin 10 → ℕ := ![e8K_3599, e8K_3133, e8K_3560, e8K_4927, e8K_5595, e8K_5590, e8K_3551, e8K_4671, e8K_3135, e8K_3515]
theorem e8ok_4700 : CheckData e8C_4700 e8K_4700 e8P_4700 e8G_4700 e8Ct_4700 e8Kt_4700 e8Q_4700 e8H_4700 := by
  decide +kernel
theorem e8ca_4700 : e8cert.CheckAt ⟨4700, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4700
def e8Ct_4701 : Fin 10 → Mat 10 := ![e8C_3210, e8C_5473, e8C_4254, e8C_4928, e8C_3133, e8C_4573, e8C_4235, e8C_5594, e8C_3136, e8C_4643]
def e8Kt_4701 : Fin 10 → Fin 10 → ℕ := ![e8K_3210, e8K_5473, e8K_4254, e8K_4928, e8K_3133, e8K_4573, e8K_4235, e8K_5594, e8K_3136, e8K_4643]
theorem e8ok_4701 : CheckData e8C_4701 e8K_4701 e8P_4701 e8G_4701 e8Ct_4701 e8Kt_4701 e8Q_4701 e8H_4701 := by
  decide +kernel
theorem e8ca_4701 : e8cert.CheckAt ⟨4701, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4701
def e8Ct_4702 : Fin 10 → Mat 10 := ![e8C_3553, e8C_3134, e8C_5106, e8C_3508, e8C_4793, e8C_4759, e8C_3602, e8C_5082, e8C_3137, e8C_3572]
def e8Kt_4702 : Fin 10 → Fin 10 → ℕ := ![e8K_3553, e8K_3134, e8K_5106, e8K_3508, e8K_4793, e8K_4759, e8K_3602, e8K_5082, e8K_3137, e8K_3572]
theorem e8ok_4702 : CheckData e8C_4702 e8K_4702 e8P_4702 e8G_4702 e8Ct_4702 e8Kt_4702 e8Q_4702 e8H_4702 := by
  decide +kernel
theorem e8ca_4702 : e8cert.CheckAt ⟨4702, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4702
def e8Ct_4703 : Fin 10 → Mat 10 := ![e8C_3606, e8C_4704, e8C_3268, e8C_4931, e8C_3135, e8C_5503, e8C_4838, e8C_3265, e8C_5595, e8C_3519]
def e8Kt_4703 : Fin 10 → Fin 10 → ℕ := ![e8K_3606, e8K_4704, e8K_3268, e8K_4931, e8K_3135, e8K_5503, e8K_4838, e8K_3265, e8K_5595, e8K_3519]
theorem e8ok_4703 : CheckData e8C_4703 e8K_4703 e8P_4703 e8G_4703 e8Ct_4703 e8Kt_4703 e8Q_4703 e8H_4703 := by
  decide +kernel
theorem e8ca_4703 : e8cert.CheckAt ⟨4703, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4703
def e8Ct_4704 : Fin 10 → Mat 10 := ![e8C_3195, e8C_3136, e8C_3310, e8C_4933, e8C_4703, e8C_4555, e8C_4092, e8C_3304, e8C_5473, e8C_4645]
def e8Kt_4704 : Fin 10 → Fin 10 → ℕ := ![e8K_3195, e8K_3136, e8K_3310, e8K_4933, e8K_4703, e8K_4555, e8K_4092, e8K_3304, e8K_5473, e8K_4645]
theorem e8ok_4704 : CheckData e8C_4704 e8K_4704 e8P_4704 e8G_4704 e8Ct_4704 e8Kt_4704 e8Q_4704 e8H_4704 := by
  decide +kernel
theorem e8ca_4704 : e8cert.CheckAt ⟨4704, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4704
def e8Ct_4705 : Fin 10 → Mat 10 := ![e8C_4777, e8C_5143, e8C_4369, e8C_4938, e8C_4291, e8C_4712, e8C_4688, e8C_4708, e8C_4707, e8C_3139]
def e8Kt_4705 : Fin 10 → Fin 10 → ℕ := ![e8K_4777, e8K_5143, e8K_4369, e8K_4938, e8K_4291, e8K_4712, e8K_4688, e8K_4708, e8K_4707, e8K_3139]
theorem e8ok_4705 : CheckData e8C_4705 e8K_4705 e8P_4705 e8G_4705 e8Ct_4705 e8Kt_4705 e8Q_4705 e8H_4705 := by
  decide +kernel
theorem e8ca_4705 : e8cert.CheckAt ⟨4705, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4705
def e8Ct_4706 : Fin 10 → Mat 10 := ![e8C_3140, e8C_4264, e8C_3758, e8C_4770, e8C_3199, e8C_4713, e8C_4038, e8C_5455, e8C_4290, e8C_3188]
def e8Kt_4706 : Fin 10 → Fin 10 → ℕ := ![e8K_3140, e8K_4264, e8K_3758, e8K_4770, e8K_3199, e8K_4713, e8K_4038, e8K_5455, e8K_4290, e8K_3188]
theorem e8ok_4706 : CheckData e8C_4706 e8K_4706 e8P_4706 e8G_4706 e8Ct_4706 e8Kt_4706 e8Q_4706 e8H_4706 := by
  decide +kernel
theorem e8ca_4706 : e8cert.CheckAt ⟨4706, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4706
def e8Ct_4707 : Fin 10 → Mat 10 := ![e8C_4290, e8C_4261, e8C_4371, e8C_5467, e8C_4819, e8C_4714, e8C_4689, e8C_4518, e8C_3140, e8C_4705]
def e8Kt_4707 : Fin 10 → Fin 10 → ℕ := ![e8K_4290, e8K_4261, e8K_4371, e8K_5467, e8K_4819, e8K_4714, e8K_4689, e8K_4518, e8K_3140, e8K_4705]
theorem e8ok_4707 : CheckData e8C_4707 e8K_4707 e8P_4707 e8G_4707 e8Ct_4707 e8Kt_4707 e8Q_4707 e8H_4707 := by
  decide +kernel
theorem e8ca_4707 : e8cert.CheckAt ⟨4707, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4707
def e8Ct_4708 : Fin 10 → Mat 10 := ![e8C_5596, e8C_5145, e8C_4094, e8C_4090, e8C_4308, e8C_4087, e8C_4690, e8C_4710, e8C_4705, e8C_3141]
def e8Kt_4708 : Fin 10 → Fin 10 → ℕ := ![e8K_5596, e8K_5145, e8K_4094, e8K_4090, e8K_4308, e8K_4087, e8K_4690, e8K_4710, e8K_4705, e8K_3141]
theorem e8ok_4708 : CheckData e8C_4708 e8K_4708 e8P_4708 e8G_4708 e8Ct_4708 e8Kt_4708 e8Q_4708 e8H_4708 := by
  decide +kernel
theorem e8ca_4708 : e8cert.CheckAt ⟨4708, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4708
def e8Ct_4709 : Fin 10 → Mat 10 := ![e8C_3142, e8C_4345, e8C_5010, e8C_4940, e8C_5007, e8C_5510, e8C_4691, e8C_5513, e8C_3143, e8C_4649]
def e8Kt_4709 : Fin 10 → Fin 10 → ℕ := ![e8K_3142, e8K_4345, e8K_5010, e8K_4940, e8K_5007, e8K_5510, e8K_4691, e8K_5513, e8K_3143, e8K_4649]
theorem e8ok_4709 : CheckData e8C_4709 e8K_4709 e8P_4709 e8G_4709 e8Ct_4709 e8Kt_4709 e8Q_4709 e8H_4709 := by
  decide +kernel
theorem e8ca_4709 : e8cert.CheckAt ⟨4709, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4709
def e8Ct_4710 : Fin 10 → Mat 10 := ![e8C_5513, e8C_4470, e8C_4373, e8C_4469, e8C_4821, e8C_4725, e8C_4692, e8C_3142, e8C_4518, e8C_4708]
def e8Kt_4710 : Fin 10 → Fin 10 → ℕ := ![e8K_5513, e8K_4470, e8K_4373, e8K_4469, e8K_4821, e8K_4725, e8K_4692, e8K_3142, e8K_4518, e8K_4708]
theorem e8ok_4710 : CheckData e8C_4710 e8K_4710 e8P_4710 e8G_4710 e8Ct_4710 e8Kt_4710 e8Q_4710 e8H_4710 := by
  decide +kernel
theorem e8ca_4710 : e8cert.CheckAt ⟨4710, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4710
def e8Ct_4711 : Fin 10 → Mat 10 := ![e8C_3237, e8C_4488, e8C_4387, e8C_4423, e8C_3143, e8C_4582, e8C_4388, e8C_5396, e8C_5007, e8C_4414]
def e8Kt_4711 : Fin 10 → Fin 10 → ℕ := ![e8K_3237, e8K_4488, e8K_4387, e8K_4423, e8K_3143, e8K_4582, e8K_4388, e8K_5396, e8K_5007, e8K_4414]
theorem e8ok_4711 : CheckData e8C_4711 e8K_4711 e8P_4711 e8G_4711 e8Ct_4711 e8Kt_4711 e8Q_4711 e8H_4711 := by
  decide +kernel
theorem e8ca_4711 : e8cert.CheckAt ⟨4711, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4711
def e8Ct_4712 : Fin 10 → Mat 10 := ![e8C_5538, e8C_5149, e8C_4378, e8C_4943, e8C_4296, e8C_4715, e8C_4301, e8C_4705, e8C_4714, e8C_3145]
def e8Kt_4712 : Fin 10 → Fin 10 → ℕ := ![e8K_5538, e8K_5149, e8K_4378, e8K_4943, e8K_4296, e8K_4715, e8K_4301, e8K_4705, e8K_4714, e8K_3145]
theorem e8ok_4712 : CheckData e8C_4712 e8K_4712 e8P_4712 e8G_4712 e8Ct_4712 e8Kt_4712 e8Q_4712 e8H_4712 := by
  decide +kernel
theorem e8ca_4712 : e8cert.CheckAt ⟨4712, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4712
def e8Ct_4713 : Fin 10 → Mat 10 := ![e8C_3146, e8C_5122, e8C_4968, e8C_4944, e8C_4632, e8C_5440, e8C_4729, e8C_4706, e8C_5422, e8C_4549]
def e8Kt_4713 : Fin 10 → Fin 10 → ℕ := ![e8K_3146, e8K_5122, e8K_4968, e8K_4944, e8K_4632, e8K_5440, e8K_4729, e8K_4706, e8K_5422, e8K_4549]
theorem e8ok_4713 : CheckData e8C_4713 e8K_4713 e8P_4713 e8G_4713 e8Ct_4713 e8Kt_4713 e8Q_4713 e8H_4713 := by
  decide +kernel
theorem e8ca_4713 : e8cert.CheckAt ⟨4713, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4713
def e8Ct_4714 : Fin 10 → Mat 10 := ![e8C_5422, e8C_5465, e8C_4380, e8C_5367, e8C_4833, e8C_4719, e8C_4730, e8C_4707, e8C_3146, e8C_4712]
def e8Kt_4714 : Fin 10 → Fin 10 → ℕ := ![e8K_5422, e8K_5465, e8K_4380, e8K_5367, e8K_4833, e8K_4719, e8K_4730, e8K_4707, e8K_3146, e8K_4712]
theorem e8ok_4714 : CheckData e8C_4714 e8K_4714 e8P_4714 e8G_4714 e8Ct_4714 e8Kt_4714 e8Q_4714 e8H_4714 := by
  decide +kernel
theorem e8ca_4714 : e8cert.CheckAt ⟨4714, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4714
def e8Ct_4715 : Fin 10 → Mat 10 := ![e8C_5597, e8C_5151, e8C_4084, e8C_4083, e8C_4081, e8C_4717, e8C_4731, e8C_4087, e8C_4712, e8C_3147]
def e8Kt_4715 : Fin 10 → Fin 10 → ℕ := ![e8K_5597, e8K_5151, e8K_4084, e8K_4083, e8K_4081, e8K_4717, e8K_4731, e8K_4087, e8K_4712, e8K_3147]
theorem e8ok_4715 : CheckData e8C_4715 e8K_4715 e8P_4715 e8G_4715 e8Ct_4715 e8Kt_4715 e8Q_4715 e8H_4715 := by
  decide +kernel
theorem e8ca_4715 : e8cert.CheckAt ⟨4715, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4715
def e8Ct_4716 : Fin 10 → Mat 10 := ![e8C_3148, e8C_5571, e8C_5152, e8C_4845, e8C_4542, e8C_5598, e8C_4732, e8C_4720, e8C_3149, e8C_4653]
def e8Kt_4716 : Fin 10 → Fin 10 → ℕ := ![e8K_3148, e8K_5571, e8K_5152, e8K_4845, e8K_4542, e8K_5598, e8K_4732, e8K_4720, e8K_3149, e8K_4653]
theorem e8ok_4716 : CheckData e8C_4716 e8K_4716 e8P_4716 e8G_4716 e8Ct_4716 e8Kt_4716 e8Q_4716 e8H_4716 := by
  decide +kernel
theorem e8ca_4716 : e8cert.CheckAt ⟨4716, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4716
def e8Ct_4717 : Fin 10 → Mat 10 := ![e8C_5598, e8C_5599, e8C_4381, e8C_5403, e8C_4586, e8C_3148, e8C_4733, e8C_4721, e8C_4719, e8C_4715]
def e8Kt_4717 : Fin 10 → Fin 10 → ℕ := ![e8K_5598, e8K_5599, e8K_4381, e8K_5403, e8K_4586, e8K_3148, e8K_4733, e8K_4721, e8K_4719, e8K_4715]
theorem e8ok_4717 : CheckData e8C_4717 e8K_4717 e8P_4717 e8G_4717 e8Ct_4717 e8Kt_4717 e8Q_4717 e8H_4717 := by
  decide +kernel
theorem e8ca_4717 : e8cert.CheckAt ⟨4717, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4717
def e8Ct_4718 : Fin 10 → Mat 10 := ![e8C_3150, e8C_4165, e8C_4166, e8C_5436, e8C_4541, e8C_3149, e8C_4734, e8C_4477, e8C_5433, e8C_5440]
def e8Kt_4718 : Fin 10 → Fin 10 → ℕ := ![e8K_3150, e8K_4165, e8K_4166, e8K_5436, e8K_4541, e8K_3149, e8K_4734, e8K_4477, e8K_5433, e8K_5440]
theorem e8ok_4718 : CheckData e8C_4718 e8K_4718 e8P_4718 e8G_4718 e8Ct_4718 e8Kt_4718 e8Q_4718 e8H_4718 := by
  decide +kernel
theorem e8ca_4718 : e8cert.CheckAt ⟨4718, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4718
def e8Ct_4719 : Fin 10 → Mat 10 := ![e8C_5433, e8C_5522, e8C_4383, e8C_5600, e8C_4584, e8C_4717, e8C_4736, e8C_4728, e8C_3150, e8C_4714]
def e8Kt_4719 : Fin 10 → Fin 10 → ℕ := ![e8K_5433, e8K_5522, e8K_4383, e8K_5600, e8K_4584, e8K_4717, e8K_4736, e8K_4728, e8K_3150, e8K_4714]
theorem e8ok_4719 : CheckData e8C_4719 e8K_4719 e8P_4719 e8G_4719 e8Ct_4719 e8Kt_4719 e8Q_4719 e8H_4719 := by
  decide +kernel
theorem e8ca_4719 : e8cert.CheckAt ⟨4719, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4719
def e8Ct_4720 : Fin 10 → Mat 10 := ![e8C_3151, e8C_5572, e8C_5158, e8C_4847, e8C_4543, e8C_5601, e8C_4749, e8C_3152, e8C_4716, e8C_4656]
def e8Kt_4720 : Fin 10 → Fin 10 → ℕ := ![e8K_3151, e8K_5572, e8K_5158, e8K_4847, e8K_4543, e8K_5601, e8K_4749, e8K_3152, e8K_4716, e8K_4656]
theorem e8ok_4720 : CheckData e8C_4720 e8K_4720 e8P_4720 e8G_4720 e8Ct_4720 e8Kt_4720 e8Q_4720 e8H_4720 := by
  decide +kernel
theorem e8ca_4720 : e8cert.CheckAt ⟨4720, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4720
def e8Ct_4721 : Fin 10 → Mat 10 := ![e8C_5601, e8C_5283, e8C_4093, e8C_4089, e8C_4587, e8C_3151, e8C_4119, e8C_4725, e8C_4717, e8C_4087]
def e8Kt_4721 : Fin 10 → Fin 10 → ℕ := ![e8K_5601, e8K_5283, e8K_4093, e8K_4089, e8K_4587, e8K_3151, e8K_4119, e8K_4725, e8K_4717, e8K_4087]
theorem e8ok_4721 : CheckData e8C_4721 e8K_4721 e8P_4721 e8G_4721 e8Ct_4721 e8Kt_4721 e8Q_4721 e8H_4721 := by
  decide +kernel
theorem e8ca_4721 : e8cert.CheckAt ⟨4721, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4721
def e8Ct_4722 : Fin 10 → Mat 10 := ![e8C_3153, e8C_5305, e8C_5160, e8C_5310, e8C_4539, e8C_3152, e8C_4756, e8C_5320, e8C_3154, e8C_5510]
def e8Kt_4722 : Fin 10 → Fin 10 → ℕ := ![e8K_3153, e8K_5305, e8K_5160, e8K_5310, e8K_4539, e8K_3152, e8K_4756, e8K_5320, e8K_3154, e8K_5510]
theorem e8ok_4722 : CheckData e8C_4722 e8K_4722 e8P_4722 e8G_4722 e8Ct_4722 e8Kt_4722 e8Q_4722 e8H_4722 := by
  decide +kernel
theorem e8ca_4722 : e8cert.CheckAt ⟨4722, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4722
def e8Ct_4723 : Fin 10 → Mat 10 := ![e8C_5354, e8C_3153, e8C_3575, e8C_3773, e8C_4581, e8C_3655, e8C_4759, e8C_5056, e8C_3155, e8C_3627]
def e8Kt_4723 : Fin 10 → Fin 10 → ℕ := ![e8K_5354, e8K_3153, e8K_3575, e8K_3773, e8K_4581, e8K_3655, e8K_4759, e8K_5056, e8K_3155, e8K_3627]
theorem e8ok_4723 : CheckData e8C_4723 e8K_4723 e8P_4723 e8G_4723 e8Ct_4723 e8Kt_4723 e8Q_4723 e8H_4723 := by
  decide +kernel
theorem e8ca_4723 : e8cert.CheckAt ⟨4723, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4723
def e8Ct_4724 : Fin 10 → Mat 10 := ![e8C_5310, e8C_3773, e8C_3922, e8C_3153, e8C_4576, e8C_3271, e8C_4760, e8C_5123, e8C_3156, e8C_3363]
def e8Kt_4724 : Fin 10 → Fin 10 → ℕ := ![e8K_5310, e8K_3773, e8K_3922, e8K_3153, e8K_4576, e8K_3271, e8K_4760, e8K_5123, e8K_3156, e8K_3363]
theorem e8ok_4724 : CheckData e8C_4724 e8K_4724 e8P_4724 e8G_4724 e8Ct_4724 e8Kt_4724 e8Q_4724 e8H_4724 := by
  decide +kernel
theorem e8ca_4724 : e8cert.CheckAt ⟨4724, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4724
def e8Ct_4725 : Fin 10 → Mat 10 := ![e8C_5320, e8C_5521, e8C_4385, e8C_5201, e8C_4580, e8C_4721, e8C_4761, e8C_3153, e8C_4728, e8C_4710]
def e8Kt_4725 : Fin 10 → Fin 10 → ℕ := ![e8K_5320, e8K_5521, e8K_4385, e8K_5201, e8K_4580, e8K_4721, e8K_4761, e8K_3153, e8K_4728, e8K_4710]
theorem e8ok_4725 : CheckData e8C_4725 e8K_4725 e8P_4725 e8G_4725 e8Ct_4725 e8Kt_4725 e8Q_4725 e8H_4725 := by
  decide +kernel
theorem e8ca_4725 : e8cert.CheckAt ⟨4725, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4725
def e8Ct_4726 : Fin 10 → Mat 10 := ![e8C_4505, e8C_3154, e8C_4402, e8C_4521, e8C_4540, e8C_4659, e8C_4766, e8C_4398, e8C_5305, e8C_4515]
def e8Kt_4726 : Fin 10 → Fin 10 → ℕ := ![e8K_4505, e8K_3154, e8K_4402, e8K_4521, e8K_4540, e8K_4659, e8K_4766, e8K_4398, e8K_5305, e8K_4515]
theorem e8ok_4726 : CheckData e8C_4726 e8K_4726 e8P_4726 e8G_4726 e8Ct_4726 e8Kt_4726 e8Q_4726 e8H_4726 := by
  decide +kernel
theorem e8ca_4726 : e8cert.CheckAt ⟨4726, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4726
def e8Ct_4727 : Fin 10 → Mat 10 := ![e8C_3156, e8C_4521, e8C_5164, e8C_3154, e8C_4323, e8C_3250, e8C_4767, e8C_4435, e8C_5310, e8C_4436]
def e8Kt_4727 : Fin 10 → Fin 10 → ℕ := ![e8K_3156, e8K_4521, e8K_5164, e8K_3154, e8K_4323, e8K_3250, e8K_4767, e8K_4435, e8K_5310, e8K_4436]
theorem e8ok_4727 : CheckData e8C_4727 e8K_4727 e8P_4727 e8G_4727 e8Ct_4727 e8Kt_4727 e8Q_4727 e8H_4727 := by
  decide +kernel
theorem e8ca_4727 : e8cert.CheckAt ⟨4727, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4727
def e8Ct_4728 : Fin 10 → Mat 10 := ![e8C_4484, e8C_4517, e8C_4389, e8C_4994, e8C_4578, e8C_4719, e8C_4396, e8C_4725, e8C_3157, e8C_4518]
def e8Kt_4728 : Fin 10 → Fin 10 → ℕ := ![e8K_4484, e8K_4517, e8K_4389, e8K_4994, e8K_4578, e8K_4719, e8K_4396, e8K_4725, e8K_3157, e8K_4518]
theorem e8ok_4728 : CheckData e8C_4728 e8K_4728 e8P_4728 e8G_4728 e8Ct_4728 e8Kt_4728 e8Q_4728 e8H_4728 := by
  decide +kernel
theorem e8ca_4728 : e8cert.CheckAt ⟨4728, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4728
def e8Ct_4729 : Fin 10 → Mat 10 := ![e8C_3158, e8C_3595, e8C_5141, e8C_4159, e8C_4860, e8C_5121, e8C_3592, e8C_4713, e8C_5423, e8C_4663]
def e8Kt_4729 : Fin 10 → Fin 10 → ℕ := ![e8K_3158, e8K_3595, e8K_5141, e8K_4159, e8K_4860, e8K_5121, e8K_3592, e8K_4713, e8K_5423, e8K_4663]
theorem e8ok_4729 : CheckData e8C_4729 e8K_4729 e8P_4729 e8G_4729 e8Ct_4729 e8Kt_4729 e8Q_4729 e8H_4729 := by
  decide +kernel
theorem e8ca_4729 : e8cert.CheckAt ⟨4729, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4729
def e8Ct_4730 : Fin 10 → Mat 10 := ![e8C_5423, e8C_5487, e8C_4028, e8C_4017, e8C_4015, e8C_4736, e8C_4695, e8C_4714, e8C_3158, e8C_4301]
def e8Kt_4730 : Fin 10 → Fin 10 → ℕ := ![e8K_5423, e8K_5487, e8K_4028, e8K_4017, e8K_4015, e8K_4736, e8K_4695, e8K_4714, e8K_3158, e8K_4301]
theorem e8ok_4730 : CheckData e8C_4730 e8K_4730 e8P_4730 e8G_4730 e8Ct_4730 e8Kt_4730 e8Q_4730 e8H_4730 := by
  decide +kernel
theorem e8ca_4730 : e8cert.CheckAt ⟨4730, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4730
def e8Ct_4731 : Fin 10 → Mat 10 := ![e8C_5602, e8C_5170, e8C_4103, e8C_4102, e8C_4100, e8C_4733, e8C_4106, e8C_4715, e8C_4301, e8C_3159]
def e8Kt_4731 : Fin 10 → Fin 10 → ℕ := ![e8K_5602, e8K_5170, e8K_4103, e8K_4102, e8K_4100, e8K_4733, e8K_4106, e8K_4715, e8K_4301, e8K_3159]
theorem e8ok_4731 : CheckData e8C_4731 e8K_4731 e8P_4731 e8G_4731 e8Ct_4731 e8Kt_4731 e8Q_4731 e8H_4731 := by
  decide +kernel
theorem e8ca_4731 : e8cert.CheckAt ⟨4731, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4731
def e8Ct_4732 : Fin 10 → Mat 10 := ![e8C_3160, e8C_5574, e8C_5171, e8C_4850, e8C_4545, e8C_5603, e8C_4737, e8C_4716, e8C_3161, e8C_4665]
def e8Kt_4732 : Fin 10 → Fin 10 → ℕ := ![e8K_3160, e8K_5574, e8K_5171, e8K_4850, e8K_4545, e8K_5603, e8K_4737, e8K_4716, e8K_3161, e8K_4665]
theorem e8ok_4732 : CheckData e8C_4732 e8K_4732 e8P_4732 e8G_4732 e8Ct_4732 e8Kt_4732 e8Q_4732 e8H_4732 := by
  decide +kernel
theorem e8ca_4732 : e8cert.CheckAt ⟨4732, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4732
def e8Ct_4733 : Fin 10 → Mat 10 := ![e8C_5603, e8C_5604, e8C_4390, e8C_5409, e8C_4590, e8C_3160, e8C_4738, e8C_4717, e8C_4736, e8C_4731]
def e8Kt_4733 : Fin 10 → Fin 10 → ℕ := ![e8K_5603, e8K_5604, e8K_4390, e8K_5409, e8K_4590, e8K_3160, e8K_4738, e8K_4717, e8K_4736, e8K_4731]
theorem e8ok_4733 : CheckData e8C_4733 e8K_4733 e8P_4733 e8G_4733 e8Ct_4733 e8Kt_4733 e8Q_4733 e8H_4733 := by
  decide +kernel
theorem e8ca_4733 : e8cert.CheckAt ⟨4733, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4733
def e8Ct_4734 : Fin 10 → Mat 10 := ![e8C_3162, e8C_5118, e8C_5174, e8C_5425, e8C_4544, e8C_3161, e8C_4697, e8C_4718, e8C_5605, e8C_5121]
def e8Kt_4734 : Fin 10 → Fin 10 → ℕ := ![e8K_3162, e8K_5118, e8K_5174, e8K_5425, e8K_4544, e8K_3161, e8K_4697, e8K_4718, e8K_5605, e8K_5121]
theorem e8ok_4734 : CheckData e8C_4734 e8K_4734 e8P_4734 e8G_4734 e8Ct_4734 e8Kt_4734 e8Q_4734 e8H_4734 := by
  decide +kernel
theorem e8ca_4734 : e8cert.CheckAt ⟨4734, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4734
def e8Ct_4735 : Fin 10 → Mat 10 := ![e8C_5116, e8C_3162, e8C_4275, e8C_3262, e8C_4589, e8C_3680, e8C_4695, e8C_4634, e8C_5487, e8C_3672]
def e8Kt_4735 : Fin 10 → Fin 10 → ℕ := ![e8K_5116, e8K_3162, e8K_4275, e8K_3262, e8K_4589, e8K_3680, e8K_4695, e8K_4634, e8K_5487, e8K_3672]
theorem e8ok_4735 : CheckData e8C_4735 e8K_4735 e8P_4735 e8G_4735 e8Ct_4735 e8Kt_4735 e8Q_4735 e8H_4735 := by
  decide +kernel
theorem e8ca_4735 : e8cert.CheckAt ⟨4735, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4735
def e8Ct_4736 : Fin 10 → Mat 10 := ![e8C_5605, e8C_5606, e8C_4391, e8C_5380, e8C_4588, e8C_4733, e8C_4748, e8C_4719, e8C_3162, e8C_4730]
def e8Kt_4736 : Fin 10 → Fin 10 → ℕ := ![e8K_5605, e8K_5606, e8K_4391, e8K_5380, e8K_4588, e8K_4733, e8K_4748, e8K_4719, e8K_3162, e8K_4730]
theorem e8ok_4736 : CheckData e8C_4736 e8K_4736 e8P_4736 e8G_4736 e8Ct_4736 e8Kt_4736 e8Q_4736 e8H_4736 := by
  decide +kernel
theorem e8ca_4736 : e8cert.CheckAt ⟨4736, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4736
def e8Ct_4737 : Fin 10 → Mat 10 := ![e8C_3163, e8C_5577, e8C_5176, e8C_4852, e8C_4546, e8C_5607, e8C_3164, e8C_4749, e8C_4732, e8C_4668]
def e8Kt_4737 : Fin 10 → Fin 10 → ℕ := ![e8K_3163, e8K_5577, e8K_5176, e8K_4852, e8K_4546, e8K_5607, e8K_3164, e8K_4749, e8K_4732, e8K_4668]
theorem e8ok_4737 : CheckData e8C_4737 e8K_4737 e8P_4737 e8G_4737 e8Ct_4737 e8Kt_4737 e8Q_4737 e8H_4737 := by
  decide +kernel
theorem e8ca_4737 : e8cert.CheckAt ⟨4737, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4737
def e8Ct_4738 : Fin 10 → Mat 10 := ![e8C_5607, e8C_5284, e8C_4112, e8C_4108, e8C_4591, e8C_3163, e8C_4742, e8C_4119, e8C_4733, e8C_4106]
def e8Kt_4738 : Fin 10 → Fin 10 → ℕ := ![e8K_5607, e8K_5284, e8K_4112, e8K_4108, e8K_4591, e8K_3163, e8K_4742, e8K_4119, e8K_4733, e8K_4106]
theorem e8ok_4738 : CheckData e8C_4738 e8K_4738 e8P_4738 e8G_4738 e8Ct_4738 e8Kt_4738 e8Q_4738 e8H_4738 := by
  decide +kernel
theorem e8ca_4738 : e8cert.CheckAt ⟨4738, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4738
def e8Ct_4739 : Fin 10 → Mat 10 := ![e8C_3165, e8C_5608, e8C_5179, e8C_5609, e8C_4534, e8C_3164, e8C_5610, e8C_4750, e8C_3166, e8C_5580]
def e8Kt_4739 : Fin 10 → Fin 10 → ℕ := ![e8K_3165, e8K_5608, e8K_5179, e8K_5609, e8K_4534, e8K_3164, e8K_5610, e8K_4750, e8K_3166, e8K_5580]
theorem e8ok_4739 : CheckData e8C_4739 e8K_4739 e8P_4739 e8G_4739 e8Ct_4739 e8Kt_4739 e8Q_4739 e8H_4739 := by
  decide +kernel
theorem e8ca_4739 : e8cert.CheckAt ⟨4739, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4739
def e8Ct_4740 : Fin 10 → Mat 10 := ![e8C_5611, e8C_3165, e8C_5453, e8C_5349, e8C_4568, e8C_3687, e8C_5612, e8C_4751, e8C_3167, e8C_3587]
def e8Kt_4740 : Fin 10 → Fin 10 → ℕ := ![e8K_5611, e8K_3165, e8K_5453, e8K_5349, e8K_4568, e8K_3687, e8K_5612, e8K_4751, e8K_3167, e8K_3587]
theorem e8ok_4740 : CheckData e8C_4740 e8K_4740 e8P_4740 e8G_4740 e8Ct_4740 e8Kt_4740 e8Q_4740 e8H_4740 := by
  decide +kernel
theorem e8ca_4740 : e8cert.CheckAt ⟨4740, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4740
def e8Ct_4741 : Fin 10 → Mat 10 := ![e8C_5609, e8C_5349, e8C_3893, e8C_3165, e8C_4551, e8C_3264, e8C_5381, e8C_4752, e8C_3168, e8C_3336]
def e8Kt_4741 : Fin 10 → Fin 10 → ℕ := ![e8K_5609, e8K_5349, e8K_3893, e8K_3165, e8K_4551, e8K_3264, e8K_5381, e8K_4752, e8K_3168, e8K_3336]
theorem e8ok_4741 : CheckData e8C_4741 e8K_4741 e8P_4741 e8G_4741 e8Ct_4741 e8Kt_4741 e8Q_4741 e8H_4741 := by
  decide +kernel
theorem e8ca_4741 : e8cert.CheckAt ⟨4741, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4741
def e8Ct_4742 : Fin 10 → Mat 10 := ![e8C_5610, e8C_5605, e8C_4393, e8C_5413, e8C_4567, e8C_4738, e8C_3165, e8C_4753, e8C_4748, e8C_4697]
def e8Kt_4742 : Fin 10 → Fin 10 → ℕ := ![e8K_5610, e8K_5605, e8K_4393, e8K_5413, e8K_4567, e8K_4738, e8K_3165, e8K_4753, e8K_4748, e8K_4697]
theorem e8ok_4742 : CheckData e8C_4742 e8K_4742 e8P_4742 e8G_4742 e8Ct_4742 e8Kt_4742 e8Q_4742 e8H_4742 := by
  decide +kernel
theorem e8ca_4742 : e8cert.CheckAt ⟨4742, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4742
def e8Ct_4743 : Fin 10 → Mat 10 := ![e8C_4745, e8C_3166, e8C_5190, e8C_5613, e8C_4535, e8C_4671, e8C_5593, e8C_3177, e8C_5608, e8C_4927]
def e8Kt_4743 : Fin 10 → Fin 10 → ℕ := ![e8K_4745, e8K_3166, e8K_5190, e8K_5613, e8K_4535, e8K_4671, e8K_5593, e8K_3177, e8K_5608, e8K_4927]
theorem e8ok_4743 : CheckData e8C_4743 e8K_4743 e8P_4743 e8G_4743 e8Ct_4743 e8Kt_4743 e8Q_4743 e8H_4743 := by
  decide +kernel
theorem e8ca_4743 : e8cert.CheckAt ⟨4743, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4743
def e8Ct_4744 : Fin 10 → Mat 10 := ![e8C_3168, e8C_5613, e8C_5189, e8C_3166, e8C_4311, e8C_3247, e8C_4936, e8C_3178, e8C_5609, e8C_4925]
def e8Kt_4744 : Fin 10 → Fin 10 → ℕ := ![e8K_3168, e8K_5613, e8K_5189, e8K_3166, e8K_4311, e8K_3247, e8K_4936, e8K_3178, e8K_5609, e8K_4925]
theorem e8ok_4744 : CheckData e8C_4744 e8K_4744 e8P_4744 e8G_4744 e8Ct_4744 e8Kt_4744 e8Q_4744 e8H_4744 := by
  decide +kernel
theorem e8ca_4744 : e8cert.CheckAt ⟨4744, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4744
def e8Ct_4745 : Fin 10 → Mat 10 := ![e8C_3167, e8C_4743, e8C_5454, e8C_4910, e8C_4569, e8C_4698, e8C_3343, e8C_3180, e8C_5611, e8C_3344]
def e8Kt_4745 : Fin 10 → Fin 10 → ℕ := ![e8K_3167, e8K_4743, e8K_5454, e8K_4910, e8K_4569, e8K_4698, e8K_3343, e8K_3180, e8K_5611, e8K_3344]
theorem e8ok_4745 : CheckData e8C_4745 e8K_4745 e8P_4745 e8G_4745 e8Ct_4745 e8Kt_4745 e8Q_4745 e8H_4745 := by
  decide +kernel
theorem e8ca_4745 : e8cert.CheckAt ⟨4745, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4745
def e8Ct_4746 : Fin 10 → Mat 10 := ![e8C_4910, e8C_3168, e8C_5302, e8C_3167, e8C_4552, e8C_4864, e8C_3312, e8C_3181, e8C_5349, e8C_3339]
def e8Kt_4746 : Fin 10 → Fin 10 → ℕ := ![e8K_4910, e8K_3168, e8K_5302, e8K_3167, e8K_4552, e8K_4864, e8K_3312, e8K_3181, e8K_5349, e8K_3339]
theorem e8ok_4746 : CheckData e8C_4746 e8K_4746 e8P_4746 e8G_4746 e8Ct_4746 e8Kt_4746 e8Q_4746 e8H_4746 := by
  decide +kernel
theorem e8ca_4746 : e8cert.CheckAt ⟨4746, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4746
def e8Ct_4747 : Fin 10 → Mat 10 := ![e8C_4788, e8C_3298, e8C_4160, e8C_3169, e8C_4564, e8C_4158, e8C_3356, e8C_4427, e8C_4600, e8C_3208]
def e8Kt_4747 : Fin 10 → Fin 10 → ℕ := ![e8K_4788, e8K_3298, e8K_4160, e8K_3169, e8K_4564, e8K_4158, e8K_3356, e8K_4427, e8K_4600, e8K_3208]
theorem e8ok_4747 : CheckData e8C_4747 e8K_4747 e8P_4747 e8G_4747 e8Ct_4747 e8Kt_4747 e8Q_4747 e8H_4747 := by
  decide +kernel
theorem e8ca_4747 : e8cert.CheckAt ⟨4747, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4747
def e8Ct_4748 : Fin 10 → Mat 10 := ![e8C_4742, e8C_4736, e8C_4396, e8C_4565, e8C_4565, e8C_4736, e8C_4742, e8C_4396, e8C_3169, e8C_3169]
def e8Kt_4748 : Fin 10 → Fin 10 → ℕ := ![e8K_4742, e8K_4736, e8K_4396, e8K_4565, e8K_4565, e8K_4736, e8K_4742, e8K_4396, e8K_3169, e8K_3169]
theorem e8ok_4748 : CheckData e8C_4748 e8K_4748 e8P_4748 e8G_4748 e8Ct_4748 e8Kt_4748 e8Q_4748 e8H_4748 := by
  decide +kernel
theorem e8ca_4748 : e8cert.CheckAt ⟨4748, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4748
def e8Ct_4749 : Fin 10 → Mat 10 := ![e8C_3170, e8C_5583, e8C_5202, e8C_4855, e8C_4547, e8C_5419, e8C_3171, e8C_4720, e8C_4737, e8C_4675]
def e8Kt_4749 : Fin 10 → Fin 10 → ℕ := ![e8K_3170, e8K_5583, e8K_5202, e8K_4855, e8K_4547, e8K_5419, e8K_3171, e8K_4720, e8K_4737, e8K_4675]
theorem e8ok_4749 : CheckData e8C_4749 e8K_4749 e8P_4749 e8G_4749 e8Ct_4749 e8Kt_4749 e8Q_4749 e8H_4749 := by
  decide +kernel
theorem e8ca_4749 : e8cert.CheckAt ⟨4749, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4749

theorem e8chunk94 : ∀ (i : ℕ) (h : i < 5739), 4700 ≤ i → i < 4750 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4700, e8ca_4701, e8ca_4702, e8ca_4703, e8ca_4704, e8ca_4705, e8ca_4706, e8ca_4707, e8ca_4708, e8ca_4709, e8ca_4710, e8ca_4711, e8ca_4712, e8ca_4713, e8ca_4714, e8ca_4715, e8ca_4716, e8ca_4717, e8ca_4718, e8ca_4719, e8ca_4720, e8ca_4721, e8ca_4722, e8ca_4723, e8ca_4724, e8ca_4725, e8ca_4726, e8ca_4727, e8ca_4728, e8ca_4729, e8ca_4730, e8ca_4731, e8ca_4732, e8ca_4733, e8ca_4734, e8ca_4735, e8ca_4736, e8ca_4737, e8ca_4738, e8ca_4739, e8ca_4740, e8ca_4741, e8ca_4742, e8ca_4743, e8ca_4744, e8ca_4745, e8ca_4746, e8ca_4747, e8ca_4748, e8ca_4749]

end QuiverMutation.COQ3
