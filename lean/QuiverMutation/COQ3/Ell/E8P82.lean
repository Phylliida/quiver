import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4100–4149 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4100 : Fin 10 → Mat 10 := ![e8C_2569, e8C_2571, e8C_4630, e8C_2753, e8C_3880, e8C_4731, e8C_4298, e8C_2574, e8C_4081, e8C_4891]
def e8Kt_4100 : Fin 10 → Fin 10 → ℕ := ![e8K_2569, e8K_2571, e8K_4630, e8K_2753, e8K_3880, e8K_4731, e8K_4298, e8K_2574, e8K_4081, e8K_4891]
theorem e8ok_4100 : CheckData e8C_4100 e8K_4100 e8P_4100 e8G_4100 e8Ct_4100 e8Kt_4100 e8Q_4100 e8H_4100 := by
  decide +kernel
theorem e8ca_4100 : e8cert.CheckAt ⟨4100, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4100
def e8Ct_4101 : Fin 10 → Mat 10 := ![e8C_4630, e8C_2572, e8C_2569, e8C_2753, e8C_4856, e8C_5408, e8C_4299, e8C_2575, e8C_4082, e8C_3952]
def e8Kt_4101 : Fin 10 → Fin 10 → ℕ := ![e8K_4630, e8K_2572, e8K_2569, e8K_2753, e8K_4856, e8K_5408, e8K_4299, e8K_2575, e8K_4082, e8K_3952]
theorem e8ok_4101 : CheckData e8C_4101 e8K_4101 e8P_4101 e8G_4101 e8Ct_4101 e8Kt_4101 e8Q_4101 e8H_4101 := by
  decide +kernel
theorem e8ca_4101 : e8cert.CheckAt ⟨4101, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4101
def e8Ct_4102 : Fin 10 → Mat 10 := ![e8C_4731, e8C_2573, e8C_5409, e8C_2570, e8C_4839, e8C_2569, e8C_3973, e8C_2576, e8C_4083, e8C_5410]
def e8Kt_4102 : Fin 10 → Fin 10 → ℕ := ![e8K_4731, e8K_2573, e8K_5409, e8K_2570, e8K_4839, e8K_2569, e8K_3973, e8K_2576, e8K_4083, e8K_5410]
theorem e8ok_4102 : CheckData e8C_4102 e8K_4102 e8P_4102 e8G_4102 e8Ct_4102 e8Kt_4102 e8Q_4102 e8H_4102 := by
  decide +kernel
theorem e8ca_4102 : e8cert.CheckAt ⟨4102, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4102
def e8Ct_4103 : Fin 10 → Mat 10 := ![e8C_2573, e8C_4731, e8C_4390, e8C_2841, e8C_2936, e8C_2571, e8C_3011, e8C_2579, e8C_4084, e8C_5204]
def e8Kt_4103 : Fin 10 → Fin 10 → ℕ := ![e8K_2573, e8K_4731, e8K_4390, e8K_2841, e8K_2936, e8K_2571, e8K_3011, e8K_2579, e8K_4084, e8K_5204]
theorem e8ok_4103 : CheckData e8C_4103 e8K_4103 e8P_4103 e8G_4103 e8Ct_4103 e8Kt_4103 e8Q_4103 e8H_4103 := by
  decide +kernel
theorem e8ca_4103 : e8cert.CheckAt ⟨4103, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4103
def e8Ct_4104 : Fin 10 → Mat 10 := ![e8C_3460, e8C_5408, e8C_4105, e8C_3544, e8C_3556, e8C_2572, e8C_4027, e8C_2580, e8C_4085, e8C_4195]
def e8Kt_4104 : Fin 10 → Fin 10 → ℕ := ![e8K_3460, e8K_5408, e8K_4105, e8K_3544, e8K_3556, e8K_2572, e8K_4027, e8K_2580, e8K_4085, e8K_4195]
theorem e8ok_4104 : CheckData e8C_4104 e8K_4104 e8P_4104 e8G_4104 e8Ct_4104 e8Kt_4104 e8Q_4104 e8H_4104 := by
  decide +kernel
theorem e8ca_4104 : e8cert.CheckAt ⟨4104, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4104
def e8Ct_4105 : Fin 10 → Mat 10 := ![e8C_4390, e8C_5409, e8C_2573, e8C_3943, e8C_4342, e8C_4104, e8C_4031, e8C_2581, e8C_4086, e8C_5277]
def e8Kt_4105 : Fin 10 → Fin 10 → ℕ := ![e8K_4390, e8K_5409, e8K_2573, e8K_3943, e8K_4342, e8K_4104, e8K_4031, e8K_2581, e8K_4086, e8K_5277]
theorem e8ok_4105 : CheckData e8C_4105 e8K_4105 e8P_4105 e8G_4105 e8Ct_4105 e8Kt_4105 e8Q_4105 e8H_4105 := by
  decide +kernel
theorem e8ca_4105 : e8cert.CheckAt ⟨4105, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4105
def e8Ct_4106 : Fin 10 → Mat 10 := ![e8C_2576, e8C_2579, e8C_4738, e8C_2747, e8C_3871, e8C_2574, e8C_4696, e8C_4731, e8C_2585, e8C_5411]
def e8Kt_4106 : Fin 10 → Fin 10 → ℕ := ![e8K_2576, e8K_2579, e8K_4738, e8K_2747, e8K_3871, e8K_2574, e8K_4696, e8K_4731, e8K_2585, e8K_5411]
theorem e8ok_4106 : CheckData e8C_4106 e8K_4106 e8P_4106 e8G_4106 e8Ct_4106 e8Kt_4106 e8Q_4106 e8H_4106 := by
  decide +kernel
theorem e8ca_4106 : e8cert.CheckAt ⟨4106, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4106
def e8Ct_4107 : Fin 10 → Mat 10 := ![e8C_4591, e8C_2580, e8C_4108, e8C_4289, e8C_4857, e8C_2575, e8C_5412, e8C_5408, e8C_2586, e8C_5337]
def e8Kt_4107 : Fin 10 → Fin 10 → ℕ := ![e8K_4591, e8K_2580, e8K_4108, e8K_4289, e8K_4857, e8K_2575, e8K_5412, e8K_5408, e8K_2586, e8K_5337]
theorem e8ok_4107 : CheckData e8C_4107 e8K_4107 e8P_4107 e8G_4107 e8Ct_4107 e8Kt_4107 e8Q_4107 e8H_4107 := by
  decide +kernel
theorem e8ca_4107 : e8cert.CheckAt ⟨4107, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4107
def e8Ct_4108 : Fin 10 → Mat 10 := ![e8C_4738, e8C_2581, e8C_2576, e8C_4111, e8C_4840, e8C_4107, e8C_5413, e8C_5409, e8C_2587, e8C_5414]
def e8Kt_4108 : Fin 10 → Fin 10 → ℕ := ![e8K_4738, e8K_2581, e8K_2576, e8K_4111, e8K_4840, e8K_4107, e8K_5413, e8K_5409, e8K_2587, e8K_5414]
theorem e8ok_4108 : CheckData e8C_4108 e8K_4108 e8P_4108 e8G_4108 e8Ct_4108 e8Kt_4108 e8Q_4108 e8H_4108 := by
  decide +kernel
theorem e8ca_4108 : e8cert.CheckAt ⟨4108, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4108
def e8Ct_4109 : Fin 10 → Mat 10 := ![e8C_4696, e8C_2582, e8C_4533, e8C_2578, e8C_4836, e8C_4058, e8C_2576, e8C_4922, e8C_2588, e8C_5415]
def e8Kt_4109 : Fin 10 → Fin 10 → ℕ := ![e8K_4696, e8K_2582, e8K_4533, e8K_2578, e8K_4836, e8K_4058, e8K_2576, e8K_4922, e8K_2588, e8K_5415]
theorem e8ok_4109 : CheckData e8C_4109 e8K_4109 e8P_4109 e8G_4109 e8Ct_4109 e8Kt_4109 e8Q_4109 e8H_4109 := by
  decide +kernel
theorem e8ca_4109 : e8cert.CheckAt ⟨4109, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4109
def e8Ct_4110 : Fin 10 → Mat 10 := ![e8C_5411, e8C_3722, e8C_5416, e8C_3307, e8C_4929, e8C_3290, e8C_5415, e8C_5410, e8C_2589, e8C_2576]
def e8Kt_4110 : Fin 10 → Fin 10 → ℕ := ![e8K_5411, e8K_3722, e8K_5416, e8K_3307, e8K_4929, e8K_3290, e8K_5415, e8K_5410, e8K_2589, e8K_2576]
theorem e8ok_4110 : CheckData e8C_4110 e8K_4110 e8P_4110 e8G_4110 e8Ct_4110 e8Kt_4110 e8Q_4110 e8H_4110 := by
  decide +kernel
theorem e8ca_4110 : e8cert.CheckAt ⟨4110, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4110
def e8Ct_4111 : Fin 10 → Mat 10 := ![e8C_3283, e8C_2583, e8C_4108, e8C_2577, e8C_4912, e8C_4289, e8C_4862, e8C_4881, e8C_2590, e8C_5347]
def e8Kt_4111 : Fin 10 → Fin 10 → ℕ := ![e8K_3283, e8K_2583, e8K_4108, e8K_2577, e8K_4912, e8K_4289, e8K_4862, e8K_4881, e8K_2590, e8K_5347]
theorem e8ok_4111 : CheckData e8C_4111 e8K_4111 e8P_4111 e8G_4111 e8Ct_4111 e8Kt_4111 e8Q_4111 e8H_4111 := by
  decide +kernel
theorem e8ca_4111 : e8cert.CheckAt ⟨4111, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4111
def e8Ct_4112 : Fin 10 → Mat 10 := ![e8C_2581, e8C_4738, e8C_2579, e8C_2844, e8C_2937, e8C_3461, e8C_4393, e8C_4390, e8C_2594, e8C_5177]
def e8Kt_4112 : Fin 10 → Fin 10 → ℕ := ![e8K_2581, e8K_4738, e8K_2579, e8K_2844, e8K_2937, e8K_3461, e8K_4393, e8K_4390, e8K_2594, e8K_5177]
theorem e8ok_4112 : CheckData e8C_4112 e8K_4112 e8P_4112 e8G_4112 e8Ct_4112 e8Kt_4112 e8Q_4112 e8H_4112 := by
  decide +kernel
theorem e8ca_4112 : e8cert.CheckAt ⟨4112, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4112
def e8Ct_4113 : Fin 10 → Mat 10 := ![e8C_2582, e8C_4696, e8C_4365, e8C_2814, e8C_2931, e8C_4059, e8C_2579, e8C_4361, e8C_2595, e8C_5217]
def e8Kt_4113 : Fin 10 → Fin 10 → ℕ := ![e8K_2582, e8K_4696, e8K_4365, e8K_2814, e8K_2931, e8K_4059, e8K_2579, e8K_4361, e8K_2595, e8K_5217]
theorem e8ok_4113 : CheckData e8C_4113 e8K_4113 e8P_4113 e8G_4113 e8Ct_4113 e8Kt_4113 e8Q_4113 e8H_4113 := by
  decide +kernel
theorem e8ca_4113 : e8cert.CheckAt ⟨4113, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4113
def e8Ct_4114 : Fin 10 → Mat 10 := ![e8C_3432, e8C_5412, e8C_4115, e8C_4973, e8C_3559, e8C_4060, e8C_2580, e8C_4993, e8C_2596, e8C_4197]
def e8Kt_4114 : Fin 10 → Fin 10 → ℕ := ![e8K_3432, e8K_5412, e8K_4115, e8K_4973, e8K_3559, e8K_4060, e8K_2580, e8K_4993, e8K_2596, e8K_4197]
theorem e8ok_4114 : CheckData e8C_4114 e8K_4114 e8P_4114 e8G_4114 e8Ct_4114 e8Kt_4114 e8Q_4114 e8H_4114 := by
  decide +kernel
theorem e8ca_4114 : e8cert.CheckAt ⟨4114, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4114
def e8Ct_4115 : Fin 10 → Mat 10 := ![e8C_4393, e8C_5413, e8C_4117, e8C_5140, e8C_4343, e8C_4114, e8C_2581, e8C_4560, e8C_2597, e8C_5417]
def e8Kt_4115 : Fin 10 → Fin 10 → ℕ := ![e8K_4393, e8K_5413, e8K_4117, e8K_5140, e8K_4343, e8K_4114, e8K_2581, e8K_4560, e8K_2597, e8K_5417]
theorem e8ok_4115 : CheckData e8C_4115 e8K_4115 e8P_4115 e8G_4115 e8Ct_4115 e8Kt_4115 e8Q_4115 e8H_4115 := by
  decide +kernel
theorem e8ca_4115 : e8cert.CheckAt ⟨4115, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4115
def e8Ct_4116 : Fin 10 → Mat 10 := ![e8C_5177, e8C_5418, e8C_3720, e8C_2765, e8C_3516, e8C_2664, e8C_5417, e8C_5277, e8C_2598, e8C_2581]
def e8Kt_4116 : Fin 10 → Fin 10 → ℕ := ![e8K_5177, e8K_5418, e8K_3720, e8K_2765, e8K_3516, e8K_2664, e8K_5417, e8K_5277, e8K_2598, e8K_2581]
theorem e8ok_4116 : CheckData e8C_4116 e8K_4116 e8P_4116 e8G_4116 e8Ct_4116 e8Kt_4116 e8Q_4116 e8H_4116 := by
  decide +kernel
theorem e8ca_4116 : e8cert.CheckAt ⟨4116, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4116
def e8Ct_4117 : Fin 10 → Mat 10 := ![e8C_4365, e8C_4533, e8C_2582, e8C_4118, e8C_4336, e8C_4061, e8C_4115, e8C_3029, e8C_2599, e8C_3014]
def e8Kt_4117 : Fin 10 → Fin 10 → ℕ := ![e8K_4365, e8K_4533, e8K_2582, e8K_4118, e8K_4336, e8K_4061, e8K_4115, e8K_3029, e8K_2599, e8K_3014]
theorem e8ok_4117 : CheckData e8C_4117 e8K_4117 e8P_4117 e8G_4117 e8Ct_4117 e8Kt_4117 e8Q_4117 e8H_4117 := by
  decide +kernel
theorem e8ca_4117 : e8cert.CheckAt ⟨4117, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4117
def e8Ct_4118 : Fin 10 → Mat 10 := ![e8C_2907, e8C_4570, e8C_4117, e8C_2584, e8C_4450, e8C_2643, e8C_5140, e8C_4037, e8C_2602, e8C_3038]
def e8Kt_4118 : Fin 10 → Fin 10 → ℕ := ![e8K_2907, e8K_4570, e8K_4117, e8K_2584, e8K_4450, e8K_2643, e8K_5140, e8K_4037, e8K_2602, e8K_3038]
theorem e8ok_4118 : CheckData e8C_4118 e8K_4118 e8P_4118 e8G_4118 e8Ct_4118 e8Kt_4118 e8Q_4118 e8H_4118 := by
  decide +kernel
theorem e8ca_4118 : e8cert.CheckAt ⟨4118, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4118
def e8Ct_4119 : Fin 10 → Mat 10 := ![e8C_2587, e8C_2594, e8C_2585, e8C_3170, e8C_3872, e8C_3888, e8C_4753, e8C_4721, e8C_4738, e8C_5419]
def e8Kt_4119 : Fin 10 → Fin 10 → ℕ := ![e8K_2587, e8K_2594, e8K_2585, e8K_3170, e8K_3872, e8K_3888, e8K_4753, e8K_4721, e8K_4738, e8K_5419]
theorem e8ok_4119 : CheckData e8C_4119 e8K_4119 e8P_4119 e8G_4119 e8Ct_4119 e8Kt_4119 e8Q_4119 e8H_4119 := by
  decide +kernel
theorem e8ca_4119 : e8cert.CheckAt ⟨4119, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4119
def e8Ct_4120 : Fin 10 → Mat 10 := ![e8C_2588, e8C_2595, e8C_4699, e8C_2745, e8C_3869, e8C_4062, e8C_2585, e8C_4690, e8C_4696, e8C_5420]
def e8Kt_4120 : Fin 10 → Fin 10 → ℕ := ![e8K_2588, e8K_2595, e8K_4699, e8K_2745, e8K_3869, e8K_4062, e8K_2585, e8K_4690, e8K_4696, e8K_5420]
theorem e8ok_4120 : CheckData e8C_4120 e8K_4120 e8P_4120 e8G_4120 e8Ct_4120 e8Kt_4120 e8Q_4120 e8H_4120 := by
  decide +kernel
theorem e8ca_4120 : e8cert.CheckAt ⟨4120, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4120
def e8Ct_4121 : Fin 10 → Mat 10 := ![e8C_2589, e8C_3733, e8C_5421, e8C_4286, e8C_4934, e8C_3291, e8C_5420, e8C_5405, e8C_5411, e8C_2585]
def e8Kt_4121 : Fin 10 → Fin 10 → ℕ := ![e8K_2589, e8K_3733, e8K_5421, e8K_4286, e8K_4934, e8K_3291, e8K_5420, e8K_5405, e8K_5411, e8K_2585]
theorem e8ok_4121 : CheckData e8C_4121 e8K_4121 e8P_4121 e8G_4121 e8Ct_4121 e8Kt_4121 e8Q_4121 e8H_4121 := by
  decide +kernel
theorem e8ca_4121 : e8cert.CheckAt ⟨4121, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4121
def e8Ct_4122 : Fin 10 → Mat 10 := ![e8C_4571, e8C_2596, e8C_4123, e8C_5422, e8C_4859, e8C_4063, e8C_2586, e8C_5200, e8C_5412, e8C_5339]
def e8Kt_4122 : Fin 10 → Fin 10 → ℕ := ![e8K_4571, e8K_2596, e8K_4123, e8K_5422, e8K_4859, e8K_4063, e8K_2586, e8K_5200, e8K_5412, e8K_5339]
theorem e8ok_4122 : CheckData e8C_4122 e8K_4122 e8P_4122 e8G_4122 e8Ct_4122 e8Kt_4122 e8Q_4122 e8H_4122 := by
  decide +kernel
theorem e8ca_4122 : e8cert.CheckAt ⟨4122, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4122
def e8Ct_4123 : Fin 10 → Mat 10 := ![e8C_4753, e8C_2597, e8C_3697, e8C_5423, e8C_4842, e8C_4122, e8C_2587, e8C_3704, e8C_5413, e8C_5184]
def e8Kt_4123 : Fin 10 → Fin 10 → ℕ := ![e8K_4753, e8K_2597, e8K_3697, e8K_5423, e8K_4842, e8K_4122, e8K_2587, e8K_3704, e8K_5413, e8K_5184]
theorem e8ok_4123 : CheckData e8C_4123 e8K_4123 e8P_4123 e8G_4123 e8Ct_4123 e8Kt_4123 e8Q_4123 e8H_4123 := by
  decide +kernel
theorem e8ca_4123 : e8cert.CheckAt ⟨4123, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4123
def e8Ct_4124 : Fin 10 → Mat 10 := ![e8C_5419, e8C_4137, e8C_4127, e8C_3972, e8C_5317, e8C_3956, e8C_5184, e8C_5319, e8C_5414, e8C_2587]
def e8Kt_4124 : Fin 10 → Fin 10 → ℕ := ![e8K_5419, e8K_4137, e8K_4127, e8K_3972, e8K_5317, e8K_3956, e8K_5184, e8K_5319, e8K_5414, e8K_2587]
theorem e8ok_4124 : CheckData e8C_4124 e8K_4124 e8P_4124 e8G_4124 e8Ct_4124 e8Kt_4124 e8Q_4124 e8H_4124 := by
  decide +kernel
theorem e8ca_4124 : e8cert.CheckAt ⟨4124, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4124
def e8Ct_4125 : Fin 10 → Mat 10 := ![e8C_4690, e8C_2600, e8C_3703, e8C_2593, e8C_4142, e8C_4065, e8C_4090, e8C_2588, e8C_4918, e8C_4808]
def e8Kt_4125 : Fin 10 → Fin 10 → ℕ := ![e8K_4690, e8K_2600, e8K_3703, e8K_2593, e8K_4142, e8K_4065, e8K_4090, e8K_2588, e8K_4918, e8K_4808]
theorem e8ok_4125 : CheckData e8C_4125 e8K_4125 e8P_4125 e8G_4125 e8Ct_4125 e8Kt_4125 e8Q_4125 e8H_4125 := by
  decide +kernel
theorem e8ca_4125 : e8cert.CheckAt ⟨4125, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4125
def e8Ct_4126 : Fin 10 → Mat 10 := ![e8C_5420, e8C_3747, e8C_3696, e8C_3311, e8C_4889, e8C_4809, e8C_2589, e8C_4808, e8C_5415, e8C_2588]
def e8Kt_4126 : Fin 10 → Fin 10 → ℕ := ![e8K_5420, e8K_3747, e8K_3696, e8K_3311, e8K_4889, e8K_4809, e8K_2589, e8K_4808, e8K_5415, e8K_2588]
theorem e8ok_4126 : CheckData e8C_4126 e8K_4126 e8P_4126 e8G_4126 e8Ct_4126 e8Kt_4126 e8Q_4126 e8H_4126 := by
  decide +kernel
theorem e8ca_4126 : e8cert.CheckAt ⟨4126, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4126
def e8Ct_4127 : Fin 10 → Mat 10 := ![e8C_5421, e8C_5249, e8C_2589, e8C_3309, e8C_4932, e8C_3292, e8C_5183, e8C_5407, e8C_5416, e8C_4124]
def e8Kt_4127 : Fin 10 → Fin 10 → ℕ := ![e8K_5421, e8K_5249, e8K_2589, e8K_3309, e8K_4932, e8K_3292, e8K_5183, e8K_5407, e8K_5416, e8K_4124]
theorem e8ok_4127 : CheckData e8C_4127 e8K_4127 e8P_4127 e8G_4127 e8Ct_4127 e8Kt_4127 e8Q_4127 e8H_4127 := by
  decide +kernel
theorem e8ca_4127 : e8cert.CheckAt ⟨4127, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4127
def e8Ct_4128 : Fin 10 → Mat 10 := ![e8C_3266, e8C_2601, e8C_5423, e8C_2591, e8C_4916, e8C_4287, e8C_2590, e8C_4860, e8C_4862, e8C_5348]
def e8Kt_4128 : Fin 10 → Fin 10 → ℕ := ![e8K_3266, e8K_2601, e8K_5423, e8K_2591, e8K_4916, e8K_4287, e8K_2590, e8K_4860, e8K_4862, e8K_5348]
theorem e8ok_4128 : CheckData e8C_4128 e8K_4128 e8P_4128 e8G_4128 e8Ct_4128 e8Kt_4128 e8Q_4128 e8H_4128 := by
  decide +kernel
theorem e8ca_4128 : e8cert.CheckAt ⟨4128, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4128
def e8Ct_4129 : Fin 10 → Mat 10 := ![e8C_3343, e8C_2602, e8C_3697, e8C_2592, e8C_4695, e8C_4067, e8C_5423, e8C_3592, e8C_4570, e8C_3167]
def e8Kt_4129 : Fin 10 → Fin 10 → ℕ := ![e8K_3343, e8K_2602, e8K_3697, e8K_2592, e8K_4695, e8K_4067, e8K_5423, e8K_3592, e8K_4570, e8K_3167]
theorem e8ok_4129 : CheckData e8C_4129 e8K_4129 e8P_4129 e8G_4129 e8Ct_4129 e8Kt_4129 e8Q_4129 e8H_4129 := by
  decide +kernel
theorem e8ca_4129 : e8cert.CheckAt ⟨4129, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4129
def e8Ct_4130 : Fin 10 → Mat 10 := ![e8C_2597, e8C_4753, e8C_4131, e8C_2849, e8C_2938, e8C_3436, e8C_2594, e8C_4401, e8C_4393, e8C_5205]
def e8Kt_4130 : Fin 10 → Fin 10 → ℕ := ![e8K_2597, e8K_4753, e8K_4131, e8K_2849, e8K_2938, e8K_3436, e8K_2594, e8K_4401, e8K_4393, e8K_5205]
theorem e8ok_4130 : CheckData e8C_4130 e8K_4130 e8P_4130 e8G_4130 e8Ct_4130 e8Kt_4130 e8Q_4130 e8H_4130 := by
  decide +kernel
theorem e8ca_4130 : e8cert.CheckAt ⟨4130, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4130
def e8Ct_4131 : Fin 10 → Mat 10 := ![e8C_2599, e8C_4699, e8C_2595, e8C_2818, e8C_2932, e8C_4068, e8C_4130, e8C_3737, e8C_4365, e8C_3729]
def e8Kt_4131 : Fin 10 → Fin 10 → ℕ := ![e8K_2599, e8K_4699, e8K_2595, e8K_2818, e8K_2932, e8K_4068, e8K_4130, e8K_3737, e8K_4365, e8K_3729]
theorem e8ok_4131 : CheckData e8C_4131 e8K_4131 e8P_4131 e8G_4131 e8Ct_4131 e8Kt_4131 e8Q_4131 e8H_4131 := by
  decide +kernel
theorem e8ca_4131 : e8cert.CheckAt ⟨4131, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4131
def e8Ct_4132 : Fin 10 → Mat 10 := ![e8C_2600, e8C_4690, e8C_4356, e8C_2808, e8C_2930, e8C_4069, e8C_4094, e8C_2595, e8C_4353, e8C_4618]
def e8Kt_4132 : Fin 10 → Fin 10 → ℕ := ![e8K_2600, e8K_4690, e8K_4356, e8K_2808, e8K_2930, e8K_4069, e8K_4094, e8K_2595, e8K_4353, e8K_4618]
theorem e8ok_4132 : CheckData e8C_4132 e8K_4132 e8P_4132 e8G_4132 e8Ct_4132 e8Kt_4132 e8Q_4132 e8H_4132 := by
  decide +kernel
theorem e8ca_4132 : e8cert.CheckAt ⟨4132, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4132
def e8Ct_4133 : Fin 10 → Mat 10 := ![e8C_3415, e8C_5422, e8C_4135, e8C_2596, e8C_5104, e8C_2758, e8C_2755, e8C_4968, e8C_4973, e8C_4199]
def e8Kt_4133 : Fin 10 → Fin 10 → ℕ := ![e8K_3415, e8K_5422, e8K_4135, e8K_2596, e8K_5104, e8K_2758, e8K_2755, e8K_4968, e8K_4973, e8K_4199]
theorem e8ok_4133 : CheckData e8C_4133 e8K_4133 e8P_4133 e8G_4133 e8Ct_4133 e8Kt_4133 e8Q_4133 e8H_4133 := by
  decide +kernel
theorem e8ca_4133 : e8cert.CheckAt ⟨4133, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4133
def e8Ct_4134 : Fin 10 → Mat 10 := ![e8C_3425, e8C_5200, e8C_3755, e8C_4983, e8C_3565, e8C_4070, e8C_4095, e8C_2596, e8C_4986, e8C_4200]
def e8Kt_4134 : Fin 10 → Fin 10 → ℕ := ![e8K_3425, e8K_5200, e8K_3755, e8K_4983, e8K_3565, e8K_4070, e8K_4095, e8K_2596, e8K_4986, e8K_4200]
theorem e8ok_4134 : CheckData e8C_4134 e8K_4134 e8P_4134 e8G_4134 e8Ct_4134 e8Kt_4134 e8Q_4134 e8H_4134 := by
  decide +kernel
theorem e8ca_4134 : e8cert.CheckAt ⟨4134, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4134
def e8Ct_4135 : Fin 10 → Mat 10 := ![e8C_3895, e8C_5423, e8C_2602, e8C_2597, e8C_4452, e8C_4133, e8C_2601, e8C_5141, e8C_5140, e8C_4306]
def e8Kt_4135 : Fin 10 → Fin 10 → ℕ := ![e8K_3895, e8K_5423, e8K_2602, e8K_2597, e8K_4452, e8K_4133, e8K_2601, e8K_5141, e8K_5140, e8K_4306]
theorem e8ok_4135 : CheckData e8C_4135 e8K_4135 e8P_4135 e8G_4135 e8Ct_4135 e8Kt_4135 e8Q_4135 e8H_4135 := by
  decide +kernel
theorem e8ca_4135 : e8cert.CheckAt ⟨4135, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4135
def e8Ct_4136 : Fin 10 → Mat 10 := ![e8C_5205, e8C_5208, e8C_3719, e8C_4306, e8C_3521, e8C_2666, e8C_2598, e8C_3726, e8C_5417, e8C_2597]
def e8Kt_4136 : Fin 10 → Fin 10 → ℕ := ![e8K_5205, e8K_5208, e8K_3719, e8K_4306, e8K_3521, e8K_2666, e8K_2598, e8K_3726, e8K_5417, e8K_2597]
theorem e8ok_4136 : CheckData e8C_4136 e8K_4136 e8P_4136 e8G_4136 e8Ct_4136 e8Kt_4136 e8Q_4136 e8H_4136 := by
  decide +kernel
theorem e8ca_4136 : e8cert.CheckAt ⟨4136, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4136
def e8Ct_4137 : Fin 10 → Mat 10 := ![e8C_5298, e8C_2598, e8C_5249, e8C_2771, e8C_3915, e8C_2665, e8C_5208, e8C_3917, e8C_5418, e8C_4124]
def e8Kt_4137 : Fin 10 → Fin 10 → ℕ := ![e8K_5298, e8K_2598, e8K_5249, e8K_2771, e8K_3915, e8K_2665, e8K_5208, e8K_3917, e8K_5418, e8K_4124]
theorem e8ok_4137 : CheckData e8C_4137 e8K_4137 e8P_4137 e8G_4137 e8Ct_4137 e8Kt_4137 e8Q_4137 e8H_4137 := by
  decide +kernel
theorem e8ca_4137 : e8cert.CheckAt ⟨4137, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4137
def e8Ct_4138 : Fin 10 → Mat 10 := ![e8C_4353, e8C_4918, e8C_4988, e8C_2604, e8C_4334, e8C_4072, e8C_4099, e8C_3974, e8C_2600, e8C_5029]
def e8Kt_4138 : Fin 10 → Fin 10 → ℕ := ![e8K_4353, e8K_4918, e8K_4988, e8K_2604, e8K_4334, e8K_4072, e8K_4099, e8K_3974, e8K_2600, e8K_5029]
theorem e8ok_4138 : CheckData e8C_4138 e8K_4138 e8P_4138 e8G_4138 e8Ct_4138 e8Kt_4138 e8Q_4138 e8H_4138 := by
  decide +kernel
theorem e8ca_4138 : e8cert.CheckAt ⟨4138, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4138
def e8Ct_4139 : Fin 10 → Mat 10 := ![e8C_2713, e8C_2606, e8C_4463, e8C_4304, e8C_3606, e8C_2605, e8C_5168, e8C_4872, e8C_5281, e8C_5386]
def e8Kt_4139 : Fin 10 → Fin 10 → ℕ := ![e8K_2713, e8K_2606, e8K_4463, e8K_4304, e8K_3606, e8K_2605, e8K_5168, e8K_4872, e8K_5281, e8K_5386]
theorem e8ok_4139 : CheckData e8C_4139 e8K_4139 e8P_4139 e8G_4139 e8Ct_4139 e8Kt_4139 e8Q_4139 e8H_4139 := by
  decide +kernel
theorem e8ca_4139 : e8cert.CheckAt ⟨4139, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4139
def e8Ct_4140 : Fin 10 → Mat 10 := ![e8C_2614, e8C_3080, e8C_3372, e8C_3080, e8C_3380, e8C_5386, e8C_4589, e8C_4610, e8C_4624, e8C_2605]
def e8Kt_4140 : Fin 10 → Fin 10 → ℕ := ![e8K_2614, e8K_3080, e8K_3372, e8K_3080, e8K_3380, e8K_5386, e8K_4589, e8K_4610, e8K_4624, e8K_2605]
theorem e8ok_4140 : CheckData e8C_4140 e8K_4140 e8P_4140 e8G_4140 e8Ct_4140 e8Kt_4140 e8Q_4140 e8H_4140 := by
  decide +kernel
theorem e8ca_4140 : e8cert.CheckAt ⟨4140, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4140
def e8Ct_4141 : Fin 10 → Mat 10 := ![e8C_3464, e8C_3573, e8C_5082, e8C_2927, e8C_4143, e8C_4368, e8C_2878, e8C_3572, e8C_5397, e8C_2607]
def e8Kt_4141 : Fin 10 → Fin 10 → ℕ := ![e8K_3464, e8K_3573, e8K_5082, e8K_2927, e8K_4143, e8K_4368, e8K_2878, e8K_3572, e8K_5397, e8K_2607]
theorem e8ok_4141 : CheckData e8C_4141 e8K_4141 e8P_4141 e8G_4141 e8Ct_4141 e8Kt_4141 e8Q_4141 e8H_4141 := by
  decide +kernel
theorem e8ca_4141 : e8cert.CheckAt ⟨4141, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4141
def e8Ct_4142 : Fin 10 → Mat 10 := ![e8C_3760, e8C_2608, e8C_3246, e8C_4951, e8C_5111, e8C_4468, e8C_4950, e8C_4125, e8C_4314, e8C_3260]
def e8Kt_4142 : Fin 10 → Fin 10 → ℕ := ![e8K_3760, e8K_2608, e8K_3246, e8K_4951, e8K_5111, e8K_4468, e8K_4950, e8K_4125, e8K_4314, e8K_3260]
theorem e8ok_4142 : CheckData e8C_4142 e8K_4142 e8P_4142 e8G_4142 e8Ct_4142 e8Kt_4142 e8Q_4142 e8H_4142 := by
  decide +kernel
theorem e8ca_4142 : e8cert.CheckAt ⟨4142, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4142
def e8Ct_4143 : Fin 10 → Mat 10 := ![e8C_3761, e8C_5111, e8C_3679, e8C_3013, e8C_2608, e8C_4470, e8C_2991, e8C_4692, e8C_5156, e8C_4141]
def e8Kt_4143 : Fin 10 → Fin 10 → ℕ := ![e8K_3761, e8K_5111, e8K_3679, e8K_3013, e8K_2608, e8K_4470, e8K_2991, e8K_4692, e8K_5156, e8K_4141]
theorem e8ok_4143 : CheckData e8C_4143 e8K_4143 e8P_4143 e8G_4143 e8Ct_4143 e8Kt_4143 e8Q_4143 e8H_4143 := by
  decide +kernel
theorem e8ca_4143 : e8cert.CheckAt ⟨4143, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4143
def e8Ct_4144 : Fin 10 → Mat 10 := ![e8C_3472, e8C_4789, e8C_3789, e8C_2628, e8C_2609, e8C_3215, e8C_2875, e8C_4430, e8C_4000, e8C_4416]
def e8Kt_4144 : Fin 10 → Fin 10 → ℕ := ![e8K_3472, e8K_4789, e8K_3789, e8K_2628, e8K_2609, e8K_3215, e8K_2875, e8K_4430, e8K_4000, e8K_4416]
theorem e8ok_4144 : CheckData e8C_4144 e8K_4144 e8P_4144 e8G_4144 e8Ct_4144 e8Kt_4144 e8Q_4144 e8H_4144 := by
  decide +kernel
theorem e8ca_4144 : e8cert.CheckAt ⟨4144, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4144
def e8Ct_4145 : Fin 10 → Mat 10 := ![e8C_3767, e8C_2611, e8C_4610, e8C_3229, e8C_2729, e8C_4237, e8C_4919, e8C_2614, e8C_4440, e8C_3377]
def e8Kt_4145 : Fin 10 → Fin 10 → ℕ := ![e8K_3767, e8K_2611, e8K_4610, e8K_3229, e8K_2729, e8K_4237, e8K_4919, e8K_2614, e8K_4440, e8K_3377]
theorem e8ok_4145 : CheckData e8C_4145 e8K_4145 e8P_4145 e8G_4145 e8Ct_4145 e8Kt_4145 e8Q_4145 e8H_4145 := by
  decide +kernel
theorem e8ca_4145 : e8cert.CheckAt ⟨4145, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4145
def e8Ct_4146 : Fin 10 → Mat 10 := ![e8C_3770, e8C_2613, e8C_4624, e8C_3243, e8C_2730, e8C_4247, e8C_5015, e8C_4446, e8C_2614, e8C_3379]
def e8Kt_4146 : Fin 10 → Fin 10 → ℕ := ![e8K_3770, e8K_2613, e8K_4624, e8K_3243, e8K_2730, e8K_4247, e8K_5015, e8K_4446, e8K_2614, e8K_3379]
theorem e8ok_4146 : CheckData e8C_4146 e8K_4146 e8P_4146 e8G_4146 e8Ct_4146 e8Kt_4146 e8Q_4146 e8H_4146 := by
  decide +kernel
theorem e8ca_4146 : e8cert.CheckAt ⟨4146, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4146
def e8Ct_4147 : Fin 10 → Mat 10 := ![e8C_3772, e8C_2615, e8C_4589, e8C_5424, e8C_4275, e8C_4258, e8C_2614, e8C_4995, e8C_5015, e8C_4950]
def e8Kt_4147 : Fin 10 → Fin 10 → ℕ := ![e8K_3772, e8K_2615, e8K_4589, e8K_5424, e8K_4275, e8K_4258, e8K_2614, e8K_4995, e8K_5015, e8K_4950]
theorem e8ok_4147 : CheckData e8C_4147 e8K_4147 e8P_4147 e8G_4147 e8Ct_4147 e8Kt_4147 e8Q_4147 e8H_4147 := by
  decide +kernel
theorem e8ca_4147 : e8cert.CheckAt ⟨4147, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4147
def e8Ct_4148 : Fin 10 → Mat 10 := ![e8C_4599, e8C_2617, e8C_4771, e8C_2616, e8C_4163, e8C_3976, e8C_3375, e8C_4919, e8C_4593, e8C_4409]
def e8Kt_4148 : Fin 10 → Fin 10 → ℕ := ![e8K_4599, e8K_2617, e8K_4771, e8K_2616, e8K_4163, e8K_3976, e8K_3375, e8K_4919, e8K_4593, e8K_4409]
theorem e8ok_4148 : CheckData e8C_4148 e8K_4148 e8P_4148 e8G_4148 e8Ct_4148 e8Kt_4148 e8Q_4148 e8H_4148 := by
  decide +kernel
theorem e8ca_4148 : e8cert.CheckAt ⟨4148, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4148
def e8Ct_4149 : Fin 10 → Mat 10 := ![e8C_4971, e8C_2619, e8C_4797, e8C_2618, e8C_3398, e8C_3977, e8C_3409, e8C_3757, e8C_2620, e8C_4954]
def e8Kt_4149 : Fin 10 → Fin 10 → ℕ := ![e8K_4971, e8K_2619, e8K_4797, e8K_2618, e8K_3398, e8K_3977, e8K_3409, e8K_3757, e8K_2620, e8K_4954]
theorem e8ok_4149 : CheckData e8C_4149 e8K_4149 e8P_4149 e8G_4149 e8Ct_4149 e8Kt_4149 e8Q_4149 e8H_4149 := by
  decide +kernel
theorem e8ca_4149 : e8cert.CheckAt ⟨4149, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4149

theorem e8chunk82 : ∀ (i : ℕ) (h : i < 5739), 4100 ≤ i → i < 4150 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4100, e8ca_4101, e8ca_4102, e8ca_4103, e8ca_4104, e8ca_4105, e8ca_4106, e8ca_4107, e8ca_4108, e8ca_4109, e8ca_4110, e8ca_4111, e8ca_4112, e8ca_4113, e8ca_4114, e8ca_4115, e8ca_4116, e8ca_4117, e8ca_4118, e8ca_4119, e8ca_4120, e8ca_4121, e8ca_4122, e8ca_4123, e8ca_4124, e8ca_4125, e8ca_4126, e8ca_4127, e8ca_4128, e8ca_4129, e8ca_4130, e8ca_4131, e8ca_4132, e8ca_4133, e8ca_4134, e8ca_4135, e8ca_4136, e8ca_4137, e8ca_4138, e8ca_4139, e8ca_4140, e8ca_4141, e8ca_4142, e8ca_4143, e8ca_4144, e8ca_4145, e8ca_4146, e8ca_4147, e8ca_4148, e8ca_4149]

end QuiverMutation.COQ3
