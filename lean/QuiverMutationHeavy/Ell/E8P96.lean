import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4800–4849 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4800 : Fin 10 → Mat 10 := ![e8C_5195, e8C_4880, e8C_4434, e8C_4961, e8C_4807, e8C_4291, e8C_4782, e8C_4801, e8C_4066, e8C_3219]
def e8Kt_4800 : Fin 10 → Fin 10 → ℕ := ![e8K_5195, e8K_4880, e8K_4434, e8K_4961, e8K_4807, e8K_4291, e8K_4782, e8K_4801, e8K_4066, e8K_3219]
theorem e8ok_4800 : CheckData e8C_4800 e8K_4800 e8P_4800 e8G_4800 e8Ct_4800 e8Kt_4800 e8Q_4800 e8H_4800 := by
  decide +kernel
theorem e8ca_4800 : e8cert.CheckAt ⟨4800, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4800
def e8Ct_4801 : Fin 10 → Mat 10 := ![e8C_5246, e8C_5273, e8C_4050, e8C_4049, e8C_4047, e8C_4308, e8C_4783, e8C_4803, e8C_4800, e8C_3221]
def e8Kt_4801 : Fin 10 → Fin 10 → ℕ := ![e8K_5246, e8K_5273, e8K_4050, e8K_4049, e8K_4047, e8K_4308, e8K_4783, e8K_4803, e8K_4800, e8K_3221]
theorem e8ok_4801 : CheckData e8C_4801 e8K_4801 e8P_4801 e8G_4801 e8Ct_4801 e8Kt_4801 e8Q_4801 e8H_4801 := by
  decide +kernel
theorem e8ca_4801 : e8cert.CheckAt ⟨4801, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4801
def e8Ct_4802 : Fin 10 → Mat 10 := ![e8C_3222, e8C_5167, e8C_5005, e8C_4959, e8C_4603, e8C_4820, e8C_3444, e8C_3664, e8C_3223, e8C_4798]
def e8Kt_4802 : Fin 10 → Fin 10 → ℕ := ![e8K_3222, e8K_5167, e8K_5005, e8K_4959, e8K_4603, e8K_4820, e8K_3444, e8K_3664, e8K_3223, e8K_4798]
theorem e8ok_4802 : CheckData e8C_4802 e8K_4802 e8P_4802 e8G_4802 e8Ct_4802 e8Kt_4802 e8Q_4802 e8H_4802 := by
  decide +kernel
theorem e8ca_4802 : e8cert.CheckAt ⟨4802, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4802
def e8Ct_4803 : Fin 10 → Mat 10 := ![e8C_3664, e8C_4970, e8C_4437, e8C_4971, e8C_4605, e8C_4821, e8C_4784, e8C_3222, e8C_3666, e8C_4801]
def e8Kt_4803 : Fin 10 → Fin 10 → ℕ := ![e8K_3664, e8K_4970, e8K_4437, e8K_4971, e8K_4605, e8K_4821, e8K_4784, e8K_3222, e8K_3666, e8K_4801]
theorem e8ok_4803 : CheckData e8C_4803 e8K_4803 e8P_4803 e8G_4803 e8Ct_4803 e8Kt_4803 e8Q_4803 e8H_4803 := by
  decide +kernel
theorem e8ca_4803 : e8cert.CheckAt ⟨4803, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4803
def e8Ct_4804 : Fin 10 → Mat 10 := ![e8C_4454, e8C_3435, e8C_4039, e8C_3224, e8C_4604, e8C_4040, e8C_4416, e8C_3397, e8C_4976, e8C_3401]
def e8Kt_4804 : Fin 10 → Fin 10 → ℕ := ![e8K_4454, e8K_3435, e8K_4039, e8K_3224, e8K_4604, e8K_4040, e8K_4416, e8K_3397, e8K_4976, e8K_3401]
theorem e8ok_4804 : CheckData e8C_4804 e8K_4804 e8P_4804 e8G_4804 e8Ct_4804 e8Kt_4804 e8Q_4804 e8H_4804 := by
  decide +kernel
theorem e8ca_4804 : e8cert.CheckAt ⟨4804, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4804
def e8Ct_4805 : Fin 10 → Mat 10 := ![e8C_3226, e8C_3840, e8C_5452, e8C_3989, e8C_5556, e8C_4824, e8C_3992, e8C_5197, e8C_3225, e8C_5196]
def e8Kt_4805 : Fin 10 → Fin 10 → ℕ := ![e8K_3226, e8K_3840, e8K_5452, e8K_3989, e8K_5556, e8K_4824, e8K_3992, e8K_5197, e8K_3225, e8K_5196]
theorem e8ok_4805 : CheckData e8C_4805 e8K_4805 e8P_4805 e8G_4805 e8Ct_4805 e8Kt_4805 e8Q_4805 e8H_4805 := by
  decide +kernel
theorem e8ca_4805 : e8cert.CheckAt ⟨4805, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4805
def e8Ct_4806 : Fin 10 → Mat 10 := ![e8C_4808, e8C_5256, e8C_5406, e8C_4946, e8C_4606, e8C_4825, e8C_4812, e8C_3701, e8C_3700, e8C_3225]
def e8Kt_4806 : Fin 10 → Fin 10 → ℕ := ![e8K_4808, e8K_5256, e8K_5406, e8K_4946, e8K_4606, e8K_4825, e8K_4812, e8K_3701, e8K_3700, e8K_3225]
theorem e8ok_4806 : CheckData e8C_4806 e8K_4806 e8P_4806 e8G_4806 e8Ct_4806 e8Kt_4806 e8Q_4806 e8H_4806 := by
  decide +kernel
theorem e8ca_4806 : e8cert.CheckAt ⟨4806, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4806
def e8Ct_4807 : Fin 10 → Mat 10 := ![e8C_5194, e8C_4899, e8C_4442, e8C_4964, e8C_4811, e8C_4826, e8C_4294, e8C_4800, e8C_4809, e8C_3226]
def e8Kt_4807 : Fin 10 → Fin 10 → ℕ := ![e8K_5194, e8K_4899, e8K_4442, e8K_4964, e8K_4811, e8K_4826, e8K_4294, e8K_4800, e8K_4809, e8K_3226]
theorem e8ok_4807 : CheckData e8C_4807 e8K_4807 e8P_4807 e8G_4807 e8Ct_4807 e8Kt_4807 e8Q_4807 e8H_4807 := by
  decide +kernel
theorem e8ca_4807 : e8cert.CheckAt ⟨4807, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4807
def e8Ct_4808 : Fin 10 → Mat 10 := ![e8C_3227, e8C_5406, e8C_5262, e8C_4948, e8C_4606, e8C_4827, e8C_4813, e8C_4125, e8C_4126, e8C_4806]
def e8Kt_4808 : Fin 10 → Fin 10 → ℕ := ![e8K_3227, e8K_5406, e8K_5262, e8K_4948, e8K_4606, e8K_4827, e8K_4813, e8K_4125, e8K_4126, e8K_4806]
theorem e8ok_4808 : CheckData e8C_4808 e8K_4808 e8P_4808 e8G_4808 e8Ct_4808 e8Kt_4808 e8Q_4808 e8H_4808 := by
  decide +kernel
theorem e8ca_4808 : e8cert.CheckAt ⟨4808, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4808
def e8Ct_4809 : Fin 10 → Mat 10 := ![e8C_4126, e8C_3293, e8C_4443, e8C_5356, e8C_4607, e8C_4828, e8C_4814, e8C_4066, e8C_3227, e8C_4807]
def e8Kt_4809 : Fin 10 → Fin 10 → ℕ := ![e8K_4126, e8K_3293, e8K_4443, e8K_5356, e8K_4607, e8K_4828, e8K_4814, e8K_4066, e8K_3227, e8K_4807]
theorem e8ok_4809 : CheckData e8C_4809 e8K_4809 e8P_4809 e8G_4809 e8Ct_4809 e8Kt_4809 e8Q_4809 e8H_4809 := by
  decide +kernel
theorem e8ca_4809 : e8cert.CheckAt ⟨4809, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4809
def e8Ct_4810 : Fin 10 → Mat 10 := ![e8C_3228, e8C_3844, e8C_5326, e8C_4045, e8C_4608, e8C_4829, e8C_4815, e8C_4048, e8C_5556, e8C_5624]
def e8Kt_4810 : Fin 10 → Fin 10 → ℕ := ![e8K_3228, e8K_3844, e8K_5326, e8K_4045, e8K_4608, e8K_4829, e8K_4815, e8K_4048, e8K_5556, e8K_5624]
theorem e8ok_4810 : CheckData e8C_4810 e8K_4810 e8P_4810 e8G_4810 e8Ct_4810 e8Kt_4810 e8Q_4810 e8H_4810 := by
  decide +kernel
theorem e8ca_4810 : e8cert.CheckAt ⟨4810, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4810
def e8Ct_4811 : Fin 10 → Mat 10 := ![e8C_5245, e8C_5275, e8C_4046, e8C_4045, e8C_4608, e8C_4830, e8C_4816, e8C_4047, e8C_4807, e8C_3228]
def e8Kt_4811 : Fin 10 → Fin 10 → ℕ := ![e8K_5245, e8K_5275, e8K_4046, e8K_4045, e8K_4608, e8K_4830, e8K_4816, e8K_4047, e8K_4807, e8K_3228]
theorem e8ok_4811 : CheckData e8C_4811 e8K_4811 e8P_4811 e8G_4811 e8Ct_4811 e8Kt_4811 e8Q_4811 e8H_4811 := by
  decide +kernel
theorem e8ca_4811 : e8cert.CheckAt ⟨4811, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4811
def e8Ct_4812 : Fin 10 → Mat 10 := ![e8C_4813, e8C_3767, e8C_4775, e8C_3370, e8C_4610, e8C_3372, e8C_3994, e8C_4806, e8C_3993, e8C_3229]
def e8Kt_4812 : Fin 10 → Fin 10 → ℕ := ![e8K_4813, e8K_3767, e8K_4775, e8K_3370, e8K_4610, e8K_3372, e8K_3994, e8K_4806, e8K_3993, e8K_3229]
theorem e8ok_4812 : CheckData e8C_4812 e8K_4812 e8P_4812 e8G_4812 e8Ct_4812 e8Kt_4812 e8Q_4812 e8H_4812 := by
  decide +kernel
theorem e8ca_4812 : e8cert.CheckAt ⟨4812, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4812
def e8Ct_4813 : Fin 10 → Mat 10 := ![e8C_3230, e8C_4775, e8C_3796, e8C_3377, e8C_4610, e8C_3380, e8C_3313, e8C_4808, e8C_3311, e8C_4812]
def e8Kt_4813 : Fin 10 → Fin 10 → ℕ := ![e8K_3230, e8K_4775, e8K_3796, e8K_3377, e8K_4610, e8K_3380, e8K_3313, e8K_4808, e8K_3311, e8K_4812]
theorem e8ok_4813 : CheckData e8C_4813 e8K_4813 e8P_4813 e8G_4813 e8Ct_4813 e8Kt_4813 e8Q_4813 e8H_4813 := by
  decide +kernel
theorem e8ca_4813 : e8cert.CheckAt ⟨4813, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4813
def e8Ct_4814 : Fin 10 → Mat 10 := ![e8C_3311, e8C_3270, e8C_3996, e8C_3991, e8C_4611, e8C_4015, e8C_3298, e8C_4809, e8C_3230, e8C_4294]
def e8Kt_4814 : Fin 10 → Fin 10 → ℕ := ![e8K_3311, e8K_3270, e8K_3996, e8K_3991, e8K_4611, e8K_4015, e8K_3298, e8K_4809, e8K_3230, e8K_4294]
theorem e8ok_4814 : CheckData e8C_4814 e8K_4814 e8P_4814 e8G_4814 e8Ct_4814 e8Kt_4814 e8Q_4814 e8H_4814 := by
  decide +kernel
theorem e8ca_4814 : e8cert.CheckAt ⟨4814, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4814
def e8Ct_4815 : Fin 10 → Mat 10 := ![e8C_3231, e8C_3848, e8C_5328, e8C_4054, e8C_4612, e8C_4299, e8C_4057, e8C_4810, e8C_5359, e8C_5625]
def e8Kt_4815 : Fin 10 → Fin 10 → ℕ := ![e8K_3231, e8K_3848, e8K_5328, e8K_4054, e8K_4612, e8K_4299, e8K_4057, e8K_4810, e8K_5359, e8K_5625]
theorem e8ok_4815 : CheckData e8C_4815 e8K_4815 e8P_4815 e8G_4815 e8Ct_4815 e8Kt_4815 e8Q_4815 e8H_4815 := by
  decide +kernel
theorem e8ca_4815 : e8cert.CheckAt ⟨4815, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4815
def e8Ct_4816 : Fin 10 → Mat 10 := ![e8C_5626, e8C_5276, e8C_4055, e8C_4054, e8C_4612, e8C_4298, e8C_4056, e8C_4811, e8C_4294, e8C_3231]
def e8Kt_4816 : Fin 10 → Fin 10 → ℕ := ![e8K_5626, e8K_5276, e8K_4055, e8K_4054, e8K_4612, e8K_4298, e8K_4056, e8K_4811, e8K_4294, e8K_3231]
theorem e8ok_4816 : CheckData e8C_4816 e8K_4816 e8P_4816 e8G_4816 e8Ct_4816 e8Kt_4816 e8Q_4816 e8H_4816 := by
  decide +kernel
theorem e8ca_4816 : e8cert.CheckAt ⟨4816, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4816
def e8Ct_4817 : Fin 10 → Mat 10 := ![e8C_4820, e8C_3826, e8C_4799, e8C_3396, e8C_4615, e8C_5063, e8C_4798, e8C_5244, e8C_3234, e8C_3233]
def e8Kt_4817 : Fin 10 → Fin 10 → ℕ := ![e8K_4820, e8K_3826, e8K_4799, e8K_3396, e8K_4615, e8K_5063, e8K_4798, e8K_5244, e8K_3234, e8K_3233]
theorem e8ok_4817 : CheckData e8C_4817 e8K_4817 e8P_4817 e8G_4817 e8Ct_4817 e8Kt_4817 e8Q_4817 e8H_4817 := by
  decide +kernel
theorem e8ca_4817 : e8cert.CheckAt ⟨4817, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4817
def e8Ct_4818 : Fin 10 → Mat 10 := ![e8C_3856, e8C_3234, e8C_3234, e8C_3237, e8C_3237, e8C_4488, e8C_4799, e8C_4488, e8C_4799, e8C_3850]
def e8Kt_4818 : Fin 10 → Fin 10 → ℕ := ![e8K_3856, e8K_3234, e8K_3234, e8K_3237, e8K_3237, e8K_4488, e8K_4799, e8K_4488, e8K_4799, e8K_3850]
theorem e8ok_4818 : CheckData e8C_4818 e8K_4818 e8P_4818 e8G_4818 e8Ct_4818 e8Kt_4818 e8Q_4818 e8H_4818 := by
  decide +kernel
theorem e8ca_4818 : e8cert.CheckAt ⟨4818, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4818
def e8Ct_4819 : Fin 10 → Mat 10 := ![e8C_4062, e8C_4879, e8C_4444, e8C_5344, e8C_4828, e8C_4707, e8C_4066, e8C_4823, e8C_3235, e8C_4291]
def e8Kt_4819 : Fin 10 → Fin 10 → ℕ := ![e8K_4062, e8K_4879, e8K_4444, e8K_5344, e8K_4828, e8K_4707, e8K_4066, e8K_4823, e8K_3235, e8K_4291]
theorem e8ok_4819 : CheckData e8C_4819 e8K_4819 e8P_4819 e8G_4819 e8Ct_4819 e8Kt_4819 e8Q_4819 e8H_4819 := by
  decide +kernel
theorem e8ca_4819 : e8cert.CheckAt ⟨4819, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4819
def e8Ct_4820 : Fin 10 → Mat 10 := ![e8C_3236, e8C_4799, e8C_3836, e8C_3399, e8C_4615, e8C_5007, e8C_4802, e8C_5165, e8C_3237, e8C_4817]
def e8Kt_4820 : Fin 10 → Fin 10 → ℕ := ![e8K_3236, e8K_4799, e8K_3836, e8K_3399, e8K_4615, e8K_5007, e8K_4802, e8K_5165, e8K_3237, e8K_4817]
theorem e8ok_4820 : CheckData e8C_4820 e8K_4820 e8P_4820 e8G_4820 e8Ct_4820 e8Kt_4820 e8Q_4820 e8H_4820 := by
  decide +kernel
theorem e8ca_4820 : e8cert.CheckAt ⟨4820, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4820
def e8Ct_4821 : Fin 10 → Mat 10 := ![e8C_5165, e8C_5300, e8C_4153, e8C_4150, e8C_4619, e8C_4710, e8C_4803, e8C_3236, e8C_4823, e8C_4308]
def e8Kt_4821 : Fin 10 → Fin 10 → ℕ := ![e8K_5165, e8K_5300, e8K_4153, e8K_4150, e8K_4619, e8K_4710, e8K_4803, e8K_3236, e8K_4823, e8K_4308]
theorem e8ok_4821 : CheckData e8C_4821 e8K_4821 e8P_4821 e8G_4821 e8Ct_4821 e8Kt_4821 e8Q_4821 e8H_4821 := by
  decide +kernel
theorem e8ca_4821 : e8cert.CheckAt ⟨4821, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4821
def e8Ct_4822 : Fin 10 → Mat 10 := ![e8C_3238, e8C_4475, e8C_4386, e8C_4942, e8C_4614, e8C_5396, e8C_3667, e8C_3237, e8C_3661, e8C_4069]
def e8Kt_4822 : Fin 10 → Fin 10 → ℕ := ![e8K_3238, e8K_4475, e8K_4386, e8K_4942, e8K_4614, e8K_5396, e8K_3667, e8K_3237, e8K_3661, e8K_4069]
theorem e8ok_4822 : CheckData e8C_4822 e8K_4822 e8P_4822 e8G_4822 e8Ct_4822 e8Kt_4822 e8Q_4822 e8H_4822 := by
  decide +kernel
theorem e8ca_4822 : e8cert.CheckAt ⟨4822, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4822
def e8Ct_4823 : Fin 10 → Mat 10 := ![e8C_3661, e8C_4402, e8C_4445, e8C_5308, e8C_4617, e8C_4518, e8C_3666, e8C_4821, e8C_3238, e8C_4819]
def e8Kt_4823 : Fin 10 → Fin 10 → ℕ := ![e8K_3661, e8K_4402, e8K_4445, e8K_5308, e8K_4617, e8K_4518, e8K_3666, e8K_4821, e8K_3238, e8K_4819]
theorem e8ok_4823 : CheckData e8C_4823 e8K_4823 e8P_4823 e8G_4823 e8Ct_4823 e8Kt_4823 e8Q_4823 e8H_4823 := by
  decide +kernel
theorem e8ca_4823 : e8cert.CheckAt ⟨4823, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4823
def e8Ct_4824 : Fin 10 → Mat 10 := ![e8C_3240, e8C_3859, e8C_5457, e8C_4002, e8C_5560, e8C_4005, e8C_4805, e8C_5352, e8C_3239, e8C_5627]
def e8Kt_4824 : Fin 10 → Fin 10 → ℕ := ![e8K_3240, e8K_3859, e8K_5457, e8K_4002, e8K_5560, e8K_4005, e8K_4805, e8K_5352, e8K_3239, e8K_5627]
theorem e8ok_4824 : CheckData e8C_4824 e8K_4824 e8P_4824 e8G_4824 e8Ct_4824 e8Kt_4824 e8Q_4824 e8H_4824 := by
  decide +kernel
theorem e8ca_4824 : e8cert.CheckAt ⟨4824, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4824
def e8Ct_4825 : Fin 10 → Mat 10 := ![e8C_4827, e8C_5257, e8C_5596, e8C_4947, e8C_4620, e8C_4831, e8C_4806, e8C_5193, e8C_5192, e8C_3239]
def e8Kt_4825 : Fin 10 → Fin 10 → ℕ := ![e8K_4827, e8K_5257, e8K_5596, e8K_4947, e8K_4620, e8K_4831, e8K_4806, e8K_5193, e8K_5192, e8K_3239]
theorem e8ok_4825 : CheckData e8C_4825 e8K_4825 e8P_4825 e8G_4825 e8Ct_4825 e8Kt_4825 e8Q_4825 e8H_4825 := by
  decide +kernel
theorem e8ca_4825 : e8cert.CheckAt ⟨4825, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4825
def e8Ct_4826 : Fin 10 → Mat 10 := ![e8C_5628, e8C_5278, e8C_4448, e8C_4966, e8C_4830, e8C_4296, e8C_4807, e8C_4291, e8C_4828, e8C_3240]
def e8Kt_4826 : Fin 10 → Fin 10 → ℕ := ![e8K_5628, e8K_5278, e8K_4448, e8K_4966, e8K_4830, e8K_4296, e8K_4807, e8K_4291, e8K_4828, e8K_3240]
theorem e8ok_4826 : CheckData e8C_4826 e8K_4826 e8P_4826 e8G_4826 e8Ct_4826 e8Kt_4826 e8Q_4826 e8H_4826 := by
  decide +kernel
theorem e8ca_4826 : e8cert.CheckAt ⟨4826, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4826
def e8Ct_4827 : Fin 10 → Mat 10 := ![e8C_3241, e8C_5596, e8C_5265, e8C_4949, e8C_4620, e8C_4832, e8C_4808, e8C_4690, e8C_5420, e8C_4825]
def e8Kt_4827 : Fin 10 → Fin 10 → ℕ := ![e8K_3241, e8K_5596, e8K_5265, e8K_4949, e8K_4620, e8K_4832, e8K_4808, e8K_4690, e8K_5420, e8K_4825]
theorem e8ok_4827 : CheckData e8C_4827 e8K_4827 e8P_4827 e8G_4827 e8Ct_4827 e8Kt_4827 e8Q_4827 e8H_4827 := by
  decide +kernel
theorem e8ca_4827 : e8cert.CheckAt ⟨4827, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4827
def e8Ct_4828 : Fin 10 → Mat 10 := ![e8C_5420, e8C_4897, e8C_4449, e8C_5362, e8C_4621, e8C_4833, e8C_4809, e8C_4819, e8C_3241, e8C_4826]
def e8Kt_4828 : Fin 10 → Fin 10 → ℕ := ![e8K_5420, e8K_4897, e8K_4449, e8K_5362, e8K_4621, e8K_4833, e8K_4809, e8K_4819, e8K_3241, e8K_4826]
theorem e8ok_4828 : CheckData e8C_4828 e8K_4828 e8P_4828 e8G_4828 e8Ct_4828 e8Kt_4828 e8Q_4828 e8H_4828 := by
  decide +kernel
theorem e8ca_4828 : e8cert.CheckAt ⟨4828, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4828
def e8Ct_4829 : Fin 10 → Mat 10 := ![e8C_3242, e8C_3863, e8C_5331, e8C_4073, e8C_4622, e8C_4834, e8C_4810, e8C_4076, e8C_5560, e8C_5629]
def e8Kt_4829 : Fin 10 → Fin 10 → ℕ := ![e8K_3242, e8K_3863, e8K_5331, e8K_4073, e8K_4622, e8K_4834, e8K_4810, e8K_4076, e8K_5560, e8K_5629]
theorem e8ok_4829 : CheckData e8C_4829 e8K_4829 e8P_4829 e8G_4829 e8Ct_4829 e8Kt_4829 e8Q_4829 e8H_4829 := by
  decide +kernel
theorem e8ca_4829 : e8cert.CheckAt ⟨4829, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4829
def e8Ct_4830 : Fin 10 → Mat 10 := ![e8C_5630, e8C_5280, e8C_4074, e8C_4073, e8C_4622, e8C_4835, e8C_4811, e8C_4075, e8C_4826, e8C_3242]
def e8Kt_4830 : Fin 10 → Fin 10 → ℕ := ![e8K_5630, e8K_5280, e8K_4074, e8K_4073, e8K_4622, e8K_4835, e8K_4811, e8K_4075, e8K_4826, e8K_3242]
theorem e8ok_4830 : CheckData e8C_4830 e8K_4830 e8P_4830 e8G_4830 e8Ct_4830 e8Kt_4830 e8Q_4830 e8H_4830 := by
  decide +kernel
theorem e8ca_4830 : e8cert.CheckAt ⟨4830, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4830
def e8Ct_4831 : Fin 10 → Mat 10 := ![e8C_4832, e8C_3770, e8C_4778, e8C_3371, e8C_4624, e8C_4633, e8C_3372, e8C_4825, e8C_5570, e8C_3243]
def e8Kt_4831 : Fin 10 → Fin 10 → ℕ := ![e8K_4832, e8K_3770, e8K_4778, e8K_3371, e8K_4624, e8K_4633, e8K_3372, e8K_4825, e8K_5570, e8K_3243]
theorem e8ok_4831 : CheckData e8C_4831 e8K_4831 e8P_4831 e8G_4831 e8Ct_4831 e8Kt_4831 e8Q_4831 e8H_4831 := by
  decide +kernel
theorem e8ca_4831 : e8cert.CheckAt ⟨4831, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4831
def e8Ct_4832 : Fin 10 → Mat 10 := ![e8C_3244, e8C_4778, e8C_3805, e8C_3379, e8C_4624, e8C_4632, e8C_3380, e8C_4827, e8C_5472, e8C_4831]
def e8Kt_4832 : Fin 10 → Fin 10 → ℕ := ![e8K_3244, e8K_4778, e8K_3805, e8K_3379, e8K_4624, e8K_4632, e8K_3380, e8K_4827, e8K_5472, e8K_4831]
theorem e8ok_4832 : CheckData e8C_4832 e8K_4832 e8P_4832 e8G_4832 e8Ct_4832 e8Kt_4832 e8Q_4832 e8H_4832 := by
  decide +kernel
theorem e8ca_4832 : e8cert.CheckAt ⟨4832, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4832
def e8Ct_4833 : Fin 10 → Mat 10 := ![e8C_5472, e8C_5479, e8C_4009, e8C_4004, e8C_4625, e8C_4714, e8C_4015, e8C_4828, e8C_3244, e8C_4296]
def e8Kt_4833 : Fin 10 → Fin 10 → ℕ := ![e8K_5472, e8K_5479, e8K_4009, e8K_4004, e8K_4625, e8K_4714, e8K_4015, e8K_4828, e8K_3244, e8K_4296]
theorem e8ok_4833 : CheckData e8C_4833 e8K_4833 e8P_4833 e8G_4833 e8Ct_4833 e8Kt_4833 e8Q_4833 e8H_4833 := by
  decide +kernel
theorem e8ca_4833 : e8cert.CheckAt ⟨4833, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4833
def e8Ct_4834 : Fin 10 → Mat 10 := ![e8C_3245, e8C_3867, e8C_5333, e8C_4079, e8C_4626, e8C_4082, e8C_4299, e8C_4829, e8C_5365, e8C_5631]
def e8Kt_4834 : Fin 10 → Fin 10 → ℕ := ![e8K_3245, e8K_3867, e8K_5333, e8K_4079, e8K_4626, e8K_4082, e8K_4299, e8K_4829, e8K_5365, e8K_5631]
theorem e8ok_4834 : CheckData e8C_4834 e8K_4834 e8P_4834 e8G_4834 e8Ct_4834 e8Kt_4834 e8Q_4834 e8H_4834 := by
  decide +kernel
theorem e8ca_4834 : e8cert.CheckAt ⟨4834, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4834
def e8Ct_4835 : Fin 10 → Mat 10 := ![e8C_5632, e8C_5282, e8C_4080, e8C_4079, e8C_4626, e8C_4081, e8C_4298, e8C_4830, e8C_4296, e8C_3245]
def e8Kt_4835 : Fin 10 → Fin 10 → ℕ := ![e8K_5632, e8K_5282, e8K_4080, e8K_4079, e8K_4626, e8K_4081, e8K_4298, e8K_4830, e8K_4296, e8K_3245]
theorem e8ok_4835 : CheckData e8C_4835 e8K_4835 e8P_4835 e8G_4835 e8Ct_4835 e8Kt_4835 e8Q_4835 e8H_4835 := by
  decide +kernel
theorem e8ca_4835 : e8cert.CheckAt ⟨4835, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4835
def e8Ct_4836 : Fin 10 → Mat 10 := ![e8C_4315, e8C_5118, e8C_3261, e8C_4109, e8C_4667, e8C_4843, e8C_3248, e8C_5553, e8C_3246, e8C_4544]
def e8Kt_4836 : Fin 10 → Fin 10 → ℕ := ![e8K_4315, e8K_5118, e8K_3261, e8K_4109, e8K_4667, e8K_4843, e8K_3248, e8K_5553, e8K_3246, e8K_4544]
theorem e8ok_4836 : CheckData e8C_4836 e8K_4836 e8P_4836 e8G_4836 e8Ct_4836 e8Kt_4836 e8Q_4836 e8H_4836 := by
  decide +kernel
theorem e8ca_4836 : e8cert.CheckAt ⟨4836, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4836
def e8Ct_4837 : Fin 10 → Mat 10 := ![e8C_4317, e8C_5151, e8C_3264, e8C_4083, e8C_5609, e8C_3255, e8C_5633, e8C_4839, e8C_3247, e8C_5634]
def e8Kt_4837 : Fin 10 → Fin 10 → ℕ := ![e8K_4317, e8K_5151, e8K_3264, e8K_4083, e8K_5609, e8K_3255, e8K_5633, e8K_4839, e8K_3247, e8K_5634]
theorem e8ok_4837 : CheckData e8C_4837 e8K_4837 e8P_4837 e8G_4837 e8Ct_4837 e8Kt_4837 e8Q_4837 e8H_4837 := by
  decide +kernel
theorem e8ca_4837 : e8cert.CheckAt ⟨4837, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4837
def e8Ct_4838 : Fin 10 → Mat 10 := ![e8C_4318, e8C_5283, e8C_4703, e8C_4089, e8C_5315, e8C_4854, e8C_4466, e8C_3249, e8C_5634, e8C_3247]
def e8Kt_4838 : Fin 10 → Fin 10 → ℕ := ![e8K_4318, e8K_5283, e8K_4703, e8K_4089, e8K_5315, e8K_4854, e8K_4466, e8K_3249, e8K_5634, e8K_3247]
theorem e8ok_4838 : CheckData e8C_4838 e8K_4838 e8P_4838 e8G_4838 e8Ct_4838 e8Kt_4838 e8Q_4838 e8H_4838 := by
  decide +kernel
theorem e8ca_4838 : e8cert.CheckAt ⟨4838, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4838
def e8Ct_4839 : Fin 10 → Mat 10 := ![e8C_4319, e8C_5170, e8C_3266, e8C_4102, e8C_5615, e8C_3257, e8C_5348, e8C_3248, e8C_4837, e8C_5635]
def e8Kt_4839 : Fin 10 → Fin 10 → ℕ := ![e8K_4319, e8K_5170, e8K_3266, e8K_4102, e8K_5615, e8K_3257, e8K_5348, e8K_3248, e8K_4837, e8K_5635]
theorem e8ok_4839 : CheckData e8C_4839 e8K_4839 e8P_4839 e8G_4839 e8Ct_4839 e8Kt_4839 e8Q_4839 e8H_4839 := by
  decide +kernel
theorem e8ca_4839 : e8cert.CheckAt ⟨4839, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4839
def e8Ct_4840 : Fin 10 → Mat 10 := ![e8C_4320, e8C_5284, e8C_4866, e8C_4108, e8C_5636, e8C_4857, e8C_5533, e8C_5635, e8C_3249, e8C_3248]
def e8Kt_4840 : Fin 10 → Fin 10 → ℕ := ![e8K_4320, e8K_5284, e8K_4866, e8K_4108, e8K_5636, e8K_4857, e8K_5533, e8K_5635, e8K_3249, e8K_3248]
theorem e8ok_4840 : CheckData e8C_4840 e8K_4840 e8P_4840 e8G_4840 e8Ct_4840 e8Kt_4840 e8Q_4840 e8H_4840 := by
  decide +kernel
theorem e8ca_4840 : e8cert.CheckAt ⟨4840, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4840
def e8Ct_4841 : Fin 10 → Mat 10 := ![e8C_4321, e8C_5285, e8C_5623, e8C_5317, e8C_3249, e8C_4682, e8C_5173, e8C_5315, e8C_5636, e8C_4762]
def e8Kt_4841 : Fin 10 → Fin 10 → ℕ := ![e8K_4321, e8K_5285, e8K_5623, e8K_5317, e8K_3249, e8K_4682, e8K_5173, e8K_5315, e8K_5636, e8K_4762]
theorem e8ok_4841 : CheckData e8C_4841 e8K_4841 e8P_4841 e8G_4841 e8Ct_4841 e8Kt_4841 e8Q_4841 e8H_4841 := by
  decide +kernel
theorem e8ca_4841 : e8cert.CheckAt ⟨4841, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4841
def e8Ct_4842 : Fin 10 → Mat 10 := ![e8C_4322, e8C_5286, e8C_5487, e8C_4123, e8C_5173, e8C_4859, e8C_3249, e8C_3681, e8C_5533, e8C_3680]
def e8Kt_4842 : Fin 10 → Fin 10 → ℕ := ![e8K_4322, e8K_5286, e8K_5487, e8K_4123, e8K_5173, e8K_4859, e8K_3249, e8K_3681, e8K_5533, e8K_3680]
theorem e8ok_4842 : CheckData e8C_4842 e8K_4842 e8P_4842 e8G_4842 e8Ct_4842 e8Kt_4842 e8Q_4842 e8H_4842 := by
  decide +kernel
theorem e8ca_4842 : e8cert.CheckAt ⟨4842, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4842
def e8Ct_4843 : Fin 10 → Mat 10 := ![e8C_4325, e8C_5261, e8C_3271, e8C_4058, e8C_5310, e8C_3252, e8C_4836, e8C_5309, e8C_3250, e8C_5424]
def e8Kt_4843 : Fin 10 → Fin 10 → ℕ := ![e8K_4325, e8K_5261, e8K_3271, e8K_4058, e8K_5310, e8K_3252, e8K_4836, e8K_5309, e8K_3250, e8K_5424]
theorem e8ok_4843 : CheckData e8C_4843 e8K_4843 e8P_4843 e8G_4843 e8Ct_4843 e8Kt_4843 e8Q_4843 e8H_4843 := by
  decide +kernel
theorem e8ca_4843 : e8cert.CheckAt ⟨4843, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4843
def e8Ct_4844 : Fin 10 → Mat 10 := ![e8C_4327, e8C_5273, e8C_3273, e8C_4049, e8C_5436, e8C_3251, e8C_4849, e8C_3760, e8C_5540, e8C_3411]
def e8Kt_4844 : Fin 10 → Fin 10 → ℕ := ![e8K_4327, e8K_5273, e8K_3273, e8K_4049, e8K_5436, e8K_3251, e8K_4849, e8K_3760, e8K_5540, e8K_3411]
theorem e8ok_4844 : CheckData e8C_4844 e8K_4844 e8P_4844 e8G_4844 e8Ct_4844 e8Kt_4844 e8Q_4844 e8H_4844 := by
  decide +kernel
theorem e8ca_4844 : e8cert.CheckAt ⟨4844, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4844
def e8Ct_4845 : Fin 10 → Mat 10 := ![e8C_4328, e8C_5275, e8C_3274, e8C_4045, e8C_4716, e8C_5637, e8C_4850, e8C_4847, e8C_3251, e8C_5624]
def e8Kt_4845 : Fin 10 → Fin 10 → ℕ := ![e8K_4328, e8K_5275, e8K_3274, e8K_4045, e8K_4716, e8K_5637, e8K_4850, e8K_4847, e8K_3251, e8K_5624]
theorem e8ok_4845 : CheckData e8C_4845 e8K_4845 e8P_4845 e8G_4845 e8Ct_4845 e8Kt_4845 e8Q_4845 e8H_4845 := by
  decide +kernel
theorem e8ca_4845 : e8cert.CheckAt ⟨4845, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4845
def e8Ct_4846 : Fin 10 → Mat 10 := ![e8C_3535, e8C_5288, e8C_4875, e8C_4048, e8C_4654, e8C_3745, e8C_4851, e8C_3253, e8C_5624, e8C_3251]
def e8Kt_4846 : Fin 10 → Fin 10 → ℕ := ![e8K_3535, e8K_5288, e8K_4875, e8K_4048, e8K_4654, e8K_3745, e8K_4851, e8K_3253, e8K_5624, e8K_3251]
theorem e8ok_4846 : CheckData e8C_4846 e8K_4846 e8P_4846 e8G_4846 e8Ct_4846 e8Kt_4846 e8Q_4846 e8H_4846 := by
  decide +kernel
theorem e8ca_4846 : e8cert.CheckAt ⟨4846, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4846
def e8Ct_4847 : Fin 10 → Mat 10 := ![e8C_4329, e8C_5276, e8C_3276, e8C_4054, e8C_4720, e8C_5346, e8C_4855, e8C_3252, e8C_4845, e8C_5625]
def e8Kt_4847 : Fin 10 → Fin 10 → ℕ := ![e8K_4329, e8K_5276, e8K_3276, e8K_4054, e8K_4720, e8K_5346, e8K_4855, e8K_3252, e8K_4845, e8K_5625]
theorem e8ok_4847 : CheckData e8C_4847 e8K_4847 e8P_4847 e8G_4847 e8Ct_4847 e8Kt_4847 e8Q_4847 e8H_4847 := by
  decide +kernel
theorem e8ca_4847 : e8cert.CheckAt ⟨4847, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4847
def e8Ct_4848 : Fin 10 → Mat 10 := ![e8C_3538, e8C_5289, e8C_4877, e8C_4057, e8C_4657, e8C_5385, e8C_3258, e8C_5625, e8C_3253, e8C_3252]
def e8Kt_4848 : Fin 10 → Fin 10 → ℕ := ![e8K_3538, e8K_5289, e8K_4877, e8K_4057, e8K_4657, e8K_5385, e8K_3258, e8K_5625, e8K_3253, e8K_3252]
theorem e8ok_4848 : CheckData e8C_4848 e8K_4848 e8P_4848 e8G_4848 e8Ct_4848 e8Kt_4848 e8Q_4848 e8H_4848 := by
  decide +kernel
theorem e8ca_4848 : e8cert.CheckAt ⟨4848, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4848
def e8Ct_4849 : Fin 10 → Mat 10 := ![e8C_4330, e8C_4309, e8C_3280, e8C_4077, e8C_5425, e8C_3254, e8C_4468, e8C_4844, e8C_5389, e8C_3891]
def e8Kt_4849 : Fin 10 → Fin 10 → ℕ := ![e8K_4330, e8K_4309, e8K_3280, e8K_4077, e8K_5425, e8K_3254, e8K_4468, e8K_4844, e8K_5389, e8K_3891]
theorem e8ok_4849 : CheckData e8C_4849 e8K_4849 e8P_4849 e8G_4849 e8Ct_4849 e8Kt_4849 e8Q_4849 e8H_4849 := by
  decide +kernel
theorem e8ca_4849 : e8cert.CheckAt ⟨4849, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4849

theorem e8chunk96 : ∀ (i : ℕ) (h : i < 5739), 4800 ≤ i → i < 4850 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4800, e8ca_4801, e8ca_4802, e8ca_4803, e8ca_4804, e8ca_4805, e8ca_4806, e8ca_4807, e8ca_4808, e8ca_4809, e8ca_4810, e8ca_4811, e8ca_4812, e8ca_4813, e8ca_4814, e8ca_4815, e8ca_4816, e8ca_4817, e8ca_4818, e8ca_4819, e8ca_4820, e8ca_4821, e8ca_4822, e8ca_4823, e8ca_4824, e8ca_4825, e8ca_4826, e8ca_4827, e8ca_4828, e8ca_4829, e8ca_4830, e8ca_4831, e8ca_4832, e8ca_4833, e8ca_4834, e8ca_4835, e8ca_4836, e8ca_4837, e8ca_4838, e8ca_4839, e8ca_4840, e8ca_4841, e8ca_4842, e8ca_4843, e8ca_4844, e8ca_4845, e8ca_4846, e8ca_4847, e8ca_4848, e8ca_4849]

end QuiverMutation.COQ3
