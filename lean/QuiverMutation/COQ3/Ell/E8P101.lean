import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 5050–5099 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_5050 : Fin 10 → Mat 10 := ![e8C_5595, e8C_3516, e8C_5322, e8C_5318, e8C_3515, e8C_5501, e8C_5532, e8C_5647, e8C_3519, e8C_5568]
def e8Kt_5050 : Fin 10 → Fin 10 → ℕ := ![e8K_5595, e8K_3516, e8K_5322, e8K_5318, e8K_3515, e8K_5501, e8K_5532, e8K_5647, e8K_3519, e8K_5568]
theorem e8ok_5050 : CheckData e8C_5050 e8K_5050 e8P_5050 e8G_5050 e8Ct_5050 e8Kt_5050 e8Q_5050 e8H_5050 := by
  decide +kernel
theorem e8ca_5050 : e8cert.CheckAt ⟨5050, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5050
def e8Ct_5051 : Fin 10 → Mat 10 := ![e8C_3950, e8C_3517, e8C_3956, e8C_5319, e8C_5532, e8C_5591, e8C_3515, e8C_4088, e8C_3520, e8C_4523]
def e8Kt_5051 : Fin 10 → Fin 10 → ℕ := ![e8K_3950, e8K_3517, e8K_3956, e8K_5319, e8K_5532, e8K_5591, e8K_3515, e8K_4088, e8K_3520, e8K_4523]
theorem e8ok_5051 : CheckData e8C_5051 e8K_5051 e8P_5051 e8G_5051 e8Ct_5051 e8Kt_5051 e8Q_5051 e8H_5051 := by
  decide +kernel
theorem e8ca_5051 : e8cert.CheckAt ⟨5051, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5051
def e8Ct_5052 : Fin 10 → Mat 10 := ![e8C_5548, e8C_5532, e8C_5417, e8C_5320, e8C_3517, e8C_4343, e8C_3516, e8C_4580, e8C_3521, e8C_4539]
def e8Kt_5052 : Fin 10 → Fin 10 → ℕ := ![e8K_5548, e8K_5532, e8K_5417, e8K_5320, e8K_3517, e8K_4343, e8K_3516, e8K_4580, e8K_3521, e8K_4539]
theorem e8ok_5052 : CheckData e8C_5052 e8K_5052 e8P_5052 e8G_5052 e8Ct_5052 e8Kt_5052 e8Q_5052 e8H_5052 := by
  decide +kernel
theorem e8ca_5052 : e8cert.CheckAt ⟨5052, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5052
def e8Ct_5053 : Fin 10 → Mat 10 := ![e8C_3517, e8C_5335, e8C_5449, e8C_5351, e8C_5548, e8C_5098, e8C_3601, e8C_5470, e8C_3522, e8C_3571]
def e8Kt_5053 : Fin 10 → Fin 10 → ℕ := ![e8K_3517, e8K_5335, e8K_5449, e8K_5351, e8K_5548, e8K_5098, e8K_3601, e8K_5470, e8K_3522, e8K_3571]
theorem e8ok_5053 : CheckData e8C_5053 e8K_5053 e8P_5053 e8G_5053 e8Ct_5053 e8Kt_5053 e8Q_5053 e8H_5053 := by
  decide +kernel
theorem e8ca_5053 : e8cert.CheckAt ⟨5053, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5053
def e8Ct_5054 : Fin 10 → Mat 10 := ![e8C_5401, e8C_4088, e8C_5200, e8C_5201, e8C_4580, e8C_5099, e8C_5048, e8C_3517, e8C_4095, e8C_5041]
def e8Kt_5054 : Fin 10 → Fin 10 → ℕ := ![e8K_5401, e8K_4088, e8K_5200, e8K_5201, e8K_4580, e8K_5099, e8K_5048, e8K_3517, e8K_4095, e8K_5041]
theorem e8ok_5054 : CheckData e8C_5054 e8K_5054 e8P_5054 e8G_5054 e8Ct_5054 e8Kt_5054 e8Q_5054 e8H_5054 := by
  decide +kernel
theorem e8ca_5054 : e8cert.CheckAt ⟨5054, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5054
def e8Ct_5055 : Fin 10 → Mat 10 := ![e8C_5283, e8C_3521, e8C_3883, e8C_5323, e8C_3520, e8C_5154, e8C_3519, e8C_3652, e8C_5532, e8C_3651]
def e8Kt_5055 : Fin 10 → Fin 10 → ℕ := ![e8K_5283, e8K_3521, e8K_3883, e8K_5323, e8K_3520, e8K_5154, e8K_3519, e8K_3652, e8K_5532, e8K_3651]
theorem e8ok_5055 : CheckData e8C_5055 e8K_5055 e8P_5055 e8G_5055 e8Ct_5055 e8Kt_5055 e8Q_5055 e8H_5055 := by
  decide +kernel
theorem e8ca_5055 : e8cert.CheckAt ⟨5055, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5055
def e8Ct_5056 : Fin 10 → Mat 10 := ![e8C_3521, e8C_5521, e8C_5451, e8C_5355, e8C_3522, e8C_4344, e8C_3609, e8C_4368, e8C_5548, e8C_4723]
def e8Kt_5056 : Fin 10 → Fin 10 → ℕ := ![e8K_3521, e8K_5521, e8K_5451, e8K_5355, e8K_3522, e8K_4344, e8K_3609, e8K_4368, e8K_5548, e8K_4723]
theorem e8ok_5056 : CheckData e8C_5056 e8K_5056 e8P_5056 e8G_5056 e8Ct_5056 e8Kt_5056 e8Q_5056 e8H_5056 := by
  decide +kernel
theorem e8ca_5056 : e8cert.CheckAt ⟨5056, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5056
def e8Ct_5057 : Fin 10 → Mat 10 := ![e8C_4169, e8C_3522, e8C_5157, e8C_5312, e8C_5521, e8C_5515, e8C_5137, e8C_5427, e8C_5335, e8C_4482]
def e8Kt_5057 : Fin 10 → Fin 10 → ℕ := ![e8K_4169, e8K_3522, e8K_5157, e8K_5312, e8K_5521, e8K_5515, e8K_5137, e8K_5427, e8K_5335, e8K_4482]
theorem e8ok_5057 : CheckData e8C_5057 e8K_5057 e8P_5057 e8G_5057 e8Ct_5057 e8Kt_5057 e8Q_5057 e8H_5057 := by
  decide +kernel
theorem e8ca_5057 : e8cert.CheckAt ⟨5057, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5057
def e8Ct_5058 : Fin 10 → Mat 10 := ![e8C_4192, e8C_5427, e8C_5397, e8C_4432, e8C_4368, e8C_4367, e8C_3612, e8C_3522, e8C_4282, e8C_3576]
def e8Kt_5058 : Fin 10 → Fin 10 → ℕ := ![e8K_4192, e8K_5427, e8K_5397, e8K_4432, e8K_4368, e8K_4367, e8K_3612, e8K_3522, e8K_4282, e8K_3576]
theorem e8ok_5058 : CheckData e8C_5058 e8K_5058 e8P_5058 e8G_5058 e8Ct_5058 e8Kt_5058 e8Q_5058 e8H_5058 := by
  decide +kernel
theorem e8ca_5058 : e8cert.CheckAt ⟨5058, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5058
def e8Ct_5059 : Fin 10 → Mat 10 := ![e8C_4345, e8C_3527, e8C_5495, e8C_4781, e8C_4324, e8C_5505, e8C_5039, e8C_4647, e8C_3528, e8C_4649]
def e8Kt_5059 : Fin 10 → Fin 10 → ℕ := ![e8K_4345, e8K_3527, e8K_5495, e8K_4781, e8K_4324, e8K_5505, e8K_5039, e8K_4647, e8K_3528, e8K_4649]
theorem e8ok_5059 : CheckData e8C_5059 e8K_5059 e8P_5059 e8G_5059 e8Ct_5059 e8Kt_5059 e8Q_5059 e8H_5059 := by
  decide +kernel
theorem e8ca_5059 : e8cert.CheckAt ⟨5059, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5059
def e8Ct_5060 : Fin 10 → Mat 10 := ![e8C_3837, e8C_4324, e8C_3829, e8C_4435, e8C_3527, e8C_4348, e8C_4323, e8C_4575, e8C_3529, e8C_3827]
def e8Kt_5060 : Fin 10 → Fin 10 → ℕ := ![e8K_3837, e8K_4324, e8K_3829, e8K_4435, e8K_3527, e8K_4348, e8K_4323, e8K_4575, e8K_3529, e8K_3827]
theorem e8ok_5060 : CheckData e8C_5060 e8K_5060 e8P_5060 e8G_5060 e8Ct_5060 e8Kt_5060 e8Q_5060 e8H_5060 := by
  decide +kernel
theorem e8ca_5060 : e8cert.CheckAt ⟨5060, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5060
def e8Ct_5061 : Fin 10 → Mat 10 := ![e8C_3980, e8C_4647, e8C_5264, e8C_4780, e8C_4575, e8C_5074, e8C_5041, e8C_3527, e8C_3986, e8C_4792]
def e8Kt_5061 : Fin 10 → Fin 10 → ℕ := ![e8K_3980, e8K_4647, e8K_5264, e8K_4780, e8K_4575, e8K_5074, e8K_5041, e8K_3527, e8K_3986, e8K_4792]
theorem e8ok_5061 : CheckData e8C_5061 e8K_5061 e8P_5061 e8G_5061 e8Ct_5061 e8Kt_5061 e8Q_5061 e8H_5061 := by
  decide +kernel
theorem e8ca_5061 : e8cert.CheckAt ⟨5061, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5061
def e8Ct_5062 : Fin 10 → Mat 10 := ![e8C_4474, e8C_4205, e8C_3528, e8C_5108, e8C_4164, e8C_5426, e8C_5042, e8C_4184, e8C_5495, e8C_4650]
def e8Kt_5062 : Fin 10 → Fin 10 → ℕ := ![e8K_4474, e8K_4205, e8K_3528, e8K_5108, e8K_4164, e8K_5426, e8K_5042, e8K_4184, e8K_5495, e8K_4650]
theorem e8ok_5062 : CheckData e8C_5062 e8K_5062 e8P_5062 e8G_5062 e8Ct_5062 e8Kt_5062 e8Q_5062 e8H_5062 := by
  decide +kernel
theorem e8ca_5062 : e8cert.CheckAt ⟨5062, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5062
def e8Ct_5063 : Fin 10 → Mat 10 := ![e8C_3806, e8C_4576, e8C_3780, e8C_4419, e8C_3532, e8C_4350, e8C_3773, e8C_4817, e8C_4581, e8C_3771]
def e8Kt_5063 : Fin 10 → Fin 10 → ℕ := ![e8K_3806, e8K_4576, e8K_3780, e8K_4419, e8K_3532, e8K_4350, e8K_3773, e8K_4817, e8K_4581, e8K_3771]
theorem e8ok_5063 : CheckData e8C_5063 e8K_5063 e8P_5063 e8G_5063 e8Ct_5063 e8Kt_5063 e8Q_5063 e8H_5063 := by
  decide +kernel
theorem e8ca_5063 : e8cert.CheckAt ⟨5063, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5063
def e8Ct_5064 : Fin 10 → Mat 10 := ![e8C_5150, e8C_4573, e8C_4232, e8C_4455, e8C_5087, e8C_5066, e8C_5078, e8C_4235, e8C_4574, e8C_3533]
def e8Kt_5064 : Fin 10 → Fin 10 → ℕ := ![e8K_5150, e8K_4573, e8K_4232, e8K_4455, e8K_5087, e8K_5066, e8K_5078, e8K_4235, e8K_4574, e8K_3533]
theorem e8ok_5064 : CheckData e8C_5064 e8K_5064 e8P_5064 e8G_5064 e8Ct_5064 e8Kt_5064 e8Q_5064 e8H_5064 := by
  decide +kernel
theorem e8ca_5064 : e8cert.CheckAt ⟨5064, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5064
def e8Ct_5065 : Fin 10 → Mat 10 := ![e8C_5571, e8C_3534, e8C_5624, e8C_5326, e8C_4328, e8C_5530, e8C_5079, e8C_5070, e8C_3535, e8C_4653]
def e8Kt_5065 : Fin 10 → Fin 10 → ℕ := ![e8K_5571, e8K_3534, e8K_5624, e8K_5326, e8K_4328, e8K_5530, e8K_5079, e8K_5070, e8K_3535, e8K_4653]
theorem e8ok_5065 : CheckData e8C_5065 e8K_5065 e8P_5065 e8G_5065 e8Ct_5065 e8Kt_5065 e8Q_5065 e8H_5065 := by
  decide +kernel
theorem e8ca_5065 : e8cert.CheckAt ⟨5065, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5065
def e8Ct_5066 : Fin 10 → Mat 10 := ![e8C_5669, e8C_5530, e8C_5031, e8C_5032, e8C_5358, e8C_3534, e8C_5080, e8C_5071, e8C_5069, e8C_5064]
def e8Kt_5066 : Fin 10 → Fin 10 → ℕ := ![e8K_5669, e8K_5530, e8K_5031, e8K_5032, e8K_5358, e8K_3534, e8K_5080, e8K_5071, e8K_5069, e8K_5064]
theorem e8ok_5066 : CheckData e8C_5066 e8K_5066 e8P_5066 e8G_5066 e8Ct_5066 e8Kt_5066 e8Q_5066 e8H_5066 := by
  decide +kernel
theorem e8ca_5066 : e8cert.CheckAt ⟨5066, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5066
def e8Ct_5067 : Fin 10 → Mat 10 := ![e8C_3721, e8C_3536, e8C_3745, e8C_5327, e8C_4969, e8C_3535, e8C_5081, e8C_4250, e8C_5224, e8C_5441]
def e8Kt_5067 : Fin 10 → Fin 10 → ℕ := ![e8K_3721, e8K_3536, e8K_3745, e8K_5327, e8K_4969, e8K_3535, e8K_5081, e8K_4250, e8K_5224, e8K_5441]
theorem e8ok_5067 : CheckData e8C_5067 e8K_5067 e8P_5067 e8G_5067 e8Ct_5067 e8Kt_5067 e8Q_5067 e8H_5067 := by
  decide +kernel
theorem e8ca_5067 : e8cert.CheckAt ⟨5067, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5067
def e8Ct_5068 : Fin 10 → Mat 10 := ![e8C_3536, e8C_5225, e8C_5268, e8C_5397, e8C_4379, e8C_3645, e8C_5082, e8C_4229, e8C_4228, e8C_3637]
def e8Kt_5068 : Fin 10 → Fin 10 → ℕ := ![e8K_3536, e8K_5225, e8K_5268, e8K_5397, e8K_4379, e8K_3645, e8K_5082, e8K_4229, e8K_4228, e8K_3637]
theorem e8ok_5068 : CheckData e8C_5068 e8K_5068 e8P_5068 e8G_5068 e8Ct_5068 e8Kt_5068 e8Q_5068 e8H_5068 := by
  decide +kernel
theorem e8ca_5068 : e8cert.CheckAt ⟨5068, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5068
def e8Ct_5069 : Fin 10 → Mat 10 := ![e8C_5353, e8C_5224, e8C_5028, e8C_4563, e8C_5511, e8C_5066, e8C_5083, e8C_5006, e8C_3536, e8C_4562]
def e8Kt_5069 : Fin 10 → Fin 10 → ℕ := ![e8K_5353, e8K_5224, e8K_5028, e8K_4563, e8K_5511, e8K_5066, e8K_5083, e8K_5006, e8K_3536, e8K_4562]
theorem e8ok_5069 : CheckData e8C_5069 e8K_5069 e8P_5069 e8G_5069 e8Ct_5069 e8Kt_5069 e8Q_5069 e8H_5069 := by
  decide +kernel
theorem e8ca_5069 : e8cert.CheckAt ⟨5069, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5069
def e8Ct_5070 : Fin 10 → Mat 10 := ![e8C_5572, e8C_3537, e8C_5625, e8C_5328, e8C_4329, e8C_5569, e8C_5090, e8C_3538, e8C_5065, e8C_4656]
def e8Kt_5070 : Fin 10 → Fin 10 → ℕ := ![e8K_5572, e8K_3537, e8K_5625, e8K_5328, e8K_4329, e8K_5569, e8K_5090, e8K_3538, e8K_5065, e8K_4656]
theorem e8ok_5070 : CheckData e8C_5070 e8K_5070 e8P_5070 e8G_5070 e8Ct_5070 e8Kt_5070 e8Q_5070 e8H_5070 := by
  decide +kernel
theorem e8ca_5070 : e8cert.CheckAt ⟨5070, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5070
def e8Ct_5071 : Fin 10 → Mat 10 := ![e8C_5191, e8C_5569, e8C_3995, e8C_4456, e8C_3997, e8C_3537, e8C_4026, e8C_5074, e8C_5066, e8C_4235]
def e8Kt_5071 : Fin 10 → Fin 10 → ℕ := ![e8K_5191, e8K_5569, e8K_3995, e8K_4456, e8K_3997, e8K_3537, e8K_4026, e8K_5074, e8K_5066, e8K_4235]
theorem e8ok_5071 : CheckData e8C_5071 e8K_5071 e8P_5071 e8G_5071 e8Ct_5071 e8Kt_5071 e8Q_5071 e8H_5071 := by
  decide +kernel
theorem e8ca_5071 : e8cert.CheckAt ⟨5071, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5071
def e8Ct_5072 : Fin 10 → Mat 10 := ![e8C_5462, e8C_3539, e8C_5385, e8C_5329, e8C_5504, e8C_3538, e8C_5095, e8C_5369, e8C_3540, e8C_5505]
def e8Kt_5072 : Fin 10 → Fin 10 → ℕ := ![e8K_5462, e8K_3539, e8K_5385, e8K_5329, e8K_5504, e8K_3538, e8K_5095, e8K_5369, e8K_3540, e8K_5505]
theorem e8ok_5072 : CheckData e8C_5072 e8K_5072 e8P_5072 e8G_5072 e8Ct_5072 e8Kt_5072 e8Q_5072 e8H_5072 := by
  decide +kernel
theorem e8ca_5072 : e8cert.CheckAt ⟨5072, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5072
def e8Ct_5073 : Fin 10 → Mat 10 := ![e8C_3539, e8C_5508, e8C_5255, e8C_5394, e8C_4372, e8C_3654, e8C_5098, e8C_5450, e8C_3541, e8C_3626]
def e8Kt_5073 : Fin 10 → Fin 10 → ℕ := ![e8K_3539, e8K_5508, e8K_5255, e8K_5394, e8K_4372, e8K_3654, e8K_5098, e8K_5450, e8K_3541, e8K_3626]
theorem e8ok_5073 : CheckData e8C_5073 e8K_5073 e8P_5073 e8G_5073 e8Ct_5073 e8Kt_5073 e8Q_5073 e8H_5073 := by
  decide +kernel
theorem e8ca_5073 : e8cert.CheckAt ⟨5073, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5073
def e8Ct_5074 : Fin 10 → Mat 10 := ![e8C_5352, e8C_5369, e8C_5024, e8C_5025, e8C_4577, e8C_5071, e8C_5099, e8C_3539, e8C_5006, e8C_5061]
def e8Kt_5074 : Fin 10 → Fin 10 → ℕ := ![e8K_5352, e8K_5369, e8K_5024, e8K_5025, e8K_4577, e8K_5071, e8K_5099, e8K_3539, e8K_5006, e8K_5061]
theorem e8ok_5074 : CheckData e8C_5074 e8K_5074 e8P_5074 e8G_5074 e8Ct_5074 e8Kt_5074 e8Q_5074 e8H_5074 := by
  decide +kernel
theorem e8ca_5074 : e8cert.CheckAt ⟨5074, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5074
def e8Ct_5075 : Fin 10 → Mat 10 := ![e8C_3540, e8C_5076, e8C_4261, e8C_5426, e8C_4650, e8C_4659, e8C_5100, e8C_4249, e8C_5462, e8C_4515]
def e8Kt_5075 : Fin 10 → Fin 10 → ℕ := ![e8K_3540, e8K_5076, e8K_4261, e8K_5426, e8K_4650, e8K_4659, e8K_5100, e8K_4249, e8K_5462, e8K_4515]
theorem e8ok_5075 : CheckData e8C_5075 e8K_5075 e8P_5075 e8G_5075 e8Ct_5075 e8Kt_5075 e8Q_5075 e8H_5075 := by
  decide +kernel
theorem e8ca_5075 : e8cert.CheckAt ⟨5075, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5075
def e8Ct_5076 : Fin 10 → Mat 10 := ![e8C_5075, e8C_3541, e8C_4371, e8C_4478, e8C_4374, e8C_4498, e8C_4514, e8C_4499, e8C_5508, e8C_5146]
def e8Kt_5076 : Fin 10 → Fin 10 → ℕ := ![e8K_5075, e8K_3541, e8K_4371, e8K_4478, e8K_4374, e8K_4498, e8K_4514, e8K_4499, e8K_5508, e8K_5146]
theorem e8ok_5076 : CheckData e8C_5076 e8K_5076 e8P_5076 e8G_5076 e8Ct_5076 e8Kt_5076 e8Q_5076 e8H_5076 := by
  decide +kernel
theorem e8ca_5076 : e8cert.CheckAt ⟨5076, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5076
def e8Ct_5077 : Fin 10 → Mat 10 := ![e8C_4229, e8C_4499, e8C_4519, e8C_4496, e8C_4375, e8C_3662, e8C_4367, e8C_3541, e8C_4226, e8C_3631]
def e8Kt_5077 : Fin 10 → Fin 10 → ℕ := ![e8K_4229, e8K_4499, e8K_4519, e8K_4496, e8K_4375, e8K_3662, e8K_4367, e8K_3541, e8K_4226, e8K_3631]
theorem e8ok_5077 : CheckData e8C_5077 e8K_5077 e8P_5077 e8G_5077 e8Ct_5077 e8Kt_5077 e8Q_5077 e8H_5077 := by
  decide +kernel
theorem e8ca_5077 : e8cert.CheckAt ⟨5077, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5077
def e8Ct_5078 : Fin 10 → Mat 10 := ![e8C_5169, e8C_4757, e8C_4242, e8C_4458, e8C_5092, e8C_5080, e8C_4245, e8C_5064, e8C_4307, e8C_3544]
def e8Kt_5078 : Fin 10 → Fin 10 → ℕ := ![e8K_5169, e8K_4757, e8K_4242, e8K_4458, e8K_5092, e8K_5080, e8K_4245, e8K_5064, e8K_4307, e8K_3544]
theorem e8ok_5078 : CheckData e8C_5078 e8K_5078 e8P_5078 e8G_5078 e8Ct_5078 e8Kt_5078 e8Q_5078 e8H_5078 := by
  decide +kernel
theorem e8ca_5078 : e8cert.CheckAt ⟨5078, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5078
def e8Ct_5079 : Fin 10 → Mat 10 := ![e8C_5574, e8C_3545, e8C_5629, e8C_5331, e8C_4331, e8C_5618, e8C_5084, e8C_5065, e8C_3546, e8C_4665]
def e8Kt_5079 : Fin 10 → Fin 10 → ℕ := ![e8K_5574, e8K_3545, e8K_5629, e8K_5331, e8K_4331, e8K_5618, e8K_5084, e8K_5065, e8K_3546, e8K_4665]
theorem e8ok_5079 : CheckData e8C_5079 e8K_5079 e8P_5079 e8G_5079 e8Ct_5079 e8Kt_5079 e8Q_5079 e8H_5079 := by
  decide +kernel
theorem e8ca_5079 : e8cert.CheckAt ⟨5079, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5079
def e8Ct_5080 : Fin 10 → Mat 10 := ![e8C_5670, e8C_5618, e8C_5036, e8C_5037, e8C_5364, e8C_3545, e8C_5085, e8C_5066, e8C_5083, e8C_5078]
def e8Kt_5080 : Fin 10 → Fin 10 → ℕ := ![e8K_5670, e8K_5618, e8K_5036, e8K_5037, e8K_5364, e8K_3545, e8K_5085, e8K_5066, e8K_5083, e8K_5078]
theorem e8ok_5080 : CheckData e8C_5080 e8K_5080 e8P_5080 e8G_5080 e8Ct_5080 e8Kt_5080 e8Q_5080 e8H_5080 := by
  decide +kernel
theorem e8ca_5080 : e8cert.CheckAt ⟨5080, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5080
def e8Ct_5081 : Fin 10 → Mat 10 := ![e8C_5117, e8C_3547, e8C_5240, e8C_5332, e8C_5299, e8C_3546, e8C_5045, e8C_5067, e8C_5620, e8C_5120]
def e8Kt_5081 : Fin 10 → Fin 10 → ℕ := ![e8K_5117, e8K_3547, e8K_5240, e8K_5332, e8K_5299, e8K_3546, e8K_5045, e8K_5067, e8K_5620, e8K_5120]
theorem e8ok_5081 : CheckData e8C_5081 e8K_5081 e8P_5081 e8G_5081 e8Ct_5081 e8Kt_5081 e8Q_5081 e8H_5081 := by
  decide +kernel
theorem e8ca_5081 : e8cert.CheckAt ⟨5081, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5081
def e8Ct_5082 : Fin 10 → Mat 10 := ![e8C_3547, e8C_5115, e8C_3816, e8C_4141, e8C_3812, e8C_3679, e8C_4702, e8C_5068, e8C_5451, e8C_3671]
def e8Kt_5082 : Fin 10 → Fin 10 → ℕ := ![e8K_3547, e8K_5115, e8K_3816, e8K_4141, e8K_3812, e8K_3679, e8K_4702, e8K_5068, e8K_5451, e8K_3671]
theorem e8ok_5082 : CheckData e8C_5082 e8K_5082 e8P_5082 e8G_5082 e8Ct_5082 e8Kt_5082 e8Q_5082 e8H_5082 := by
  decide +kernel
theorem e8ca_5082 : e8cert.CheckAt ⟨5082, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5082
def e8Ct_5083 : Fin 10 → Mat 10 := ![e8C_5671, e8C_5620, e8C_5034, e8C_4769, e8C_5354, e8C_5080, e8C_5089, e8C_5069, e8C_3547, e8C_4759]
def e8Kt_5083 : Fin 10 → Fin 10 → ℕ := ![e8K_5671, e8K_5620, e8K_5034, e8K_4769, e8K_5354, e8K_5080, e8K_5089, e8K_5069, e8K_3547, e8K_4759]
theorem e8ok_5083 : CheckData e8C_5083 e8K_5083 e8P_5083 e8G_5083 e8Ct_5083 e8Kt_5083 e8Q_5083 e8H_5083 := by
  decide +kernel
theorem e8ca_5083 : e8cert.CheckAt ⟨5083, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5083
def e8Ct_5084 : Fin 10 → Mat 10 := ![e8C_5577, e8C_3548, e8C_5631, e8C_5333, e8C_4332, e8C_5672, e8C_3549, e8C_5090, e8C_5079, e8C_4668]
def e8Kt_5084 : Fin 10 → Fin 10 → ℕ := ![e8K_5577, e8K_3548, e8K_5631, e8K_5333, e8K_4332, e8K_5672, e8K_3549, e8K_5090, e8K_5079, e8K_4668]
theorem e8ok_5084 : CheckData e8C_5084 e8K_5084 e8P_5084 e8G_5084 e8Ct_5084 e8Kt_5084 e8Q_5084 e8H_5084 := by
  decide +kernel
theorem e8ca_5084 : e8cert.CheckAt ⟨5084, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5084
def e8Ct_5085 : Fin 10 → Mat 10 := ![e8C_5215, e8C_5672, e8C_4008, e8C_4459, e8C_4010, e8C_3548, e8C_5088, e8C_4026, e8C_5080, e8C_4245]
def e8Kt_5085 : Fin 10 → Fin 10 → ℕ := ![e8K_5215, e8K_5672, e8K_4008, e8K_4459, e8K_4010, e8K_3548, e8K_5088, e8K_4026, e8K_5080, e8K_4245]
theorem e8ok_5085 : CheckData e8C_5085 e8K_5085 e8P_5085 e8G_5085 e8Ct_5085 e8Kt_5085 e8Q_5085 e8H_5085 := by
  decide +kernel
theorem e8ca_5085 : e8cert.CheckAt ⟨5085, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5085
def e8Ct_5086 : Fin 10 → Mat 10 := ![e8C_5590, e8C_3550, e8C_5639, e8C_5334, e8C_5499, e8C_3549, e8C_5673, e8C_5091, e8C_3551, e8C_5581]
def e8Kt_5086 : Fin 10 → Fin 10 → ℕ := ![e8K_5590, e8K_3550, e8K_5639, e8K_5334, e8K_5499, e8K_3549, e8K_5673, e8K_5091, e8K_3551, e8K_5581]
theorem e8ok_5086 : CheckData e8C_5086 e8K_5086 e8P_5086 e8G_5086 e8Ct_5086 e8Kt_5086 e8Q_5086 e8H_5086 := by
  decide +kernel
theorem e8ca_5086 : e8cert.CheckAt ⟨5086, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5086
def e8Ct_5087 : Fin 10 → Mat 10 := ![e8C_3550, e8C_4679, e8C_5064, e8C_5358, e8C_4364, e8C_3686, e8C_4756, e8C_5092, e8C_3552, e8C_3586]
def e8Kt_5087 : Fin 10 → Fin 10 → ℕ := ![e8K_3550, e8K_4679, e8K_5064, e8K_5358, e8K_4364, e8K_3686, e8K_4756, e8K_5092, e8K_3552, e8K_3586]
theorem e8ok_5087 : CheckData e8C_5087 e8K_5087 e8P_5087 e8G_5087 e8Ct_5087 e8Kt_5087 e8Q_5087 e8H_5087 := by
  decide +kernel
theorem e8ca_5087 : e8cert.CheckAt ⟨5087, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5087
def e8Ct_5088 : Fin 10 → Mat 10 := ![e8C_5620, e8C_5673, e8C_5013, e8C_5014, e8C_5509, e8C_5085, e8C_3550, e8C_5093, e8C_5089, e8C_5045]
def e8Kt_5088 : Fin 10 → Fin 10 → ℕ := ![e8K_5620, e8K_5673, e8K_5013, e8K_5014, e8K_5509, e8K_5085, e8K_3550, e8K_5093, e8K_5089, e8K_5045]
theorem e8ok_5088 : CheckData e8C_5088 e8K_5088 e8P_5088 e8G_5088 e8Ct_5088 e8Kt_5088 e8Q_5088 e8H_5088 := by
  decide +kernel
theorem e8ca_5088 : e8cert.CheckAt ⟨5088, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5088
def e8Ct_5089 : Fin 10 → Mat 10 := ![e8C_5083, e8C_5088, e8C_5008, e8C_5009, e8C_5009, e8C_5083, e8C_5088, e8C_5008, e8C_3553, e8C_3553]
def e8Kt_5089 : Fin 10 → Fin 10 → ℕ := ![e8K_5083, e8K_5088, e8K_5008, e8K_5009, e8K_5009, e8K_5083, e8K_5088, e8K_5008, e8K_3553, e8K_3553]
theorem e8ok_5089 : CheckData e8C_5089 e8K_5089 e8P_5089 e8G_5089 e8Ct_5089 e8Kt_5089 e8Q_5089 e8H_5089 := by
  decide +kernel
theorem e8ca_5089 : e8cert.CheckAt ⟨5089, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5089
def e8Ct_5090 : Fin 10 → Mat 10 := ![e8C_5583, e8C_3554, e8C_5481, e8C_4526, e8C_4333, e8C_5390, e8C_3555, e8C_5070, e8C_5084, e8C_4675]
def e8Kt_5090 : Fin 10 → Fin 10 → ℕ := ![e8K_5583, e8K_3554, e8K_5481, e8K_4526, e8K_4333, e8K_5390, e8K_3555, e8K_5070, e8K_5084, e8K_4675]
theorem e8ok_5090 : CheckData e8C_5090 e8K_5090 e8P_5090 e8G_5090 e8Ct_5090 e8Kt_5090 e8Q_5090 e8H_5090 := by
  decide +kernel
theorem e8ca_5090 : e8cert.CheckAt ⟨5090, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5090
def e8Ct_5091 : Fin 10 → Mat 10 := ![e8C_5674, e8C_3556, e8C_5640, e8C_5336, e8C_5500, e8C_3555, e8C_5675, e8C_3557, e8C_5086, e8C_5586]
def e8Kt_5091 : Fin 10 → Fin 10 → ℕ := ![e8K_5674, e8K_3556, e8K_5640, e8K_5336, e8K_5500, e8K_3555, e8K_5675, e8K_3557, e8K_5086, e8K_5586]
theorem e8ok_5091 : CheckData e8C_5091 e8K_5091 e8P_5091 e8G_5091 e8Ct_5091 e8Kt_5091 e8Q_5091 e8H_5091 := by
  decide +kernel
theorem e8ca_5091 : e8cert.CheckAt ⟨5091, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5091
def e8Ct_5092 : Fin 10 → Mat 10 := ![e8C_3556, e8C_5214, e8C_5078, e8C_5364, e8C_4366, e8C_3708, e8C_5213, e8C_3558, e8C_5087, e8C_3596]
def e8Kt_5092 : Fin 10 → Fin 10 → ℕ := ![e8K_3556, e8K_5214, e8K_5078, e8K_5364, e8K_4366, e8K_3708, e8K_5213, e8K_3558, e8K_5087, e8K_3596]
theorem e8ok_5092 : CheckData e8C_5092 e8K_5092 e8P_5092 e8G_5092 e8Ct_5092 e8Kt_5092 e8Q_5092 e8H_5092 := by
  decide +kernel
theorem e8ca_5092 : e8cert.CheckAt ⟨5092, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5092
def e8Ct_5093 : Fin 10 → Mat 10 := ![e8C_5239, e8C_5675, e8C_4027, e8C_4465, e8C_5392, e8C_4026, e8C_3556, e8C_5099, e8C_5088, e8C_5048]
def e8Kt_5093 : Fin 10 → Fin 10 → ℕ := ![e8K_5239, e8K_5675, e8K_4027, e8K_4465, e8K_5392, e8K_4026, e8K_3556, e8K_5099, e8K_5088, e8K_5048]
theorem e8ok_5093 : CheckData e8C_5093 e8K_5093 e8P_5093 e8G_5093 e8Ct_5093 e8Kt_5093 e8Q_5093 e8H_5093 := by
  decide +kernel
theorem e8ca_5093 : e8cert.CheckAt ⟨5093, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5093
def e8Ct_5094 : Fin 10 → Mat 10 := ![e8C_3557, e8C_5096, e8C_5641, e8C_5668, e8C_4642, e8C_4678, e8C_5374, e8C_5674, e8C_3560, e8C_5619]
def e8Kt_5094 : Fin 10 → Fin 10 → ℕ := ![e8K_3557, e8K_5096, e8K_5641, e8K_5668, e8K_4642, e8K_4678, e8K_5374, e8K_5674, e8K_3560, e8K_5619]
theorem e8ok_5094 : CheckData e8C_5094 e8K_5094 e8P_5094 e8G_5094 e8Ct_5094 e8Kt_5094 e8Q_5094 e8H_5094 := by
  decide +kernel
theorem e8ca_5094 : e8cert.CheckAt ⟨5094, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5094
def e8Ct_5095 : Fin 10 → Mat 10 := ![e8C_5676, e8C_3559, e8C_5642, e8C_5338, e8C_5502, e8C_5072, e8C_3557, e8C_5549, e8C_3561, e8C_5591]
def e8Kt_5095 : Fin 10 → Fin 10 → ℕ := ![e8K_5676, e8K_3559, e8K_5642, e8K_5338, e8K_5502, e8K_5072, e8K_3557, e8K_5549, e8K_3561, e8K_5591]
theorem e8ok_5095 : CheckData e8C_5095 e8K_5095 e8P_5095 e8G_5095 e8Ct_5095 e8Kt_5095 e8Q_5095 e8H_5095 := by
  decide +kernel
theorem e8ca_5095 : e8cert.CheckAt ⟨5095, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5095
def e8Ct_5096 : Fin 10 → Mat 10 := ![e8C_5094, e8C_3558, e8C_5129, e8C_5094, e8C_3562, e8C_5214, e8C_3558, e8C_5214, e8C_3562, e8C_5129]
def e8Kt_5096 : Fin 10 → Fin 10 → ℕ := ![e8K_5094, e8K_3558, e8K_5129, e8K_5094, e8K_3562, e8K_5214, e8K_3558, e8K_5214, e8K_3562, e8K_5129]
theorem e8ok_5096 : CheckData e8C_5096 e8K_5096 e8P_5096 e8G_5096 e8Ct_5096 e8Kt_5096 e8Q_5096 e8H_5096 := by
  decide +kernel
theorem e8ca_5096 : e8cert.CheckAt ⟨5096, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5096
def e8Ct_5097 : Fin 10 → Mat 10 := ![e8C_5098, e8C_3558, e8C_3601, e8C_5098, e8C_3563, e8C_3716, e8C_3558, e8C_3716, e8C_3563, e8C_3601]
def e8Kt_5097 : Fin 10 → Fin 10 → ℕ := ![e8K_5098, e8K_3558, e8K_3601, e8K_5098, e8K_3563, e8K_3716, e8K_3558, e8K_3716, e8K_3563, e8K_3601]
theorem e8ok_5097 : CheckData e8C_5097 e8K_5097 e8P_5097 e8G_5097 e8Ct_5097 e8Kt_5097 e8Q_5097 e8H_5097 := by
  decide +kernel
theorem e8ca_5097 : e8cert.CheckAt ⟨5097, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5097
def e8Ct_5098 : Fin 10 → Mat 10 := ![e8C_3559, e8C_5375, e8C_5131, e8C_5664, e8C_5103, e8C_5073, e8C_5097, e8C_5218, e8C_3564, e8C_5053]
def e8Kt_5098 : Fin 10 → Fin 10 → ℕ := ![e8K_3559, e8K_5375, e8K_5131, e8K_5664, e8K_5103, e8K_5073, e8K_5097, e8K_5218, e8K_3564, e8K_5053]
theorem e8ok_5098 : CheckData e8C_5098 e8K_5098 e8P_5098 e8G_5098 e8Ct_5098 e8Kt_5098 e8Q_5098 e8H_5098 := by
  decide +kernel
theorem e8ca_5098 : e8cert.CheckAt ⟨5098, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5098
def e8Ct_5099 : Fin 10 → Mat 10 := ![e8C_5558, e8C_5549, e8C_4993, e8C_4994, e8C_4578, e8C_5074, e8C_5093, e8C_3559, e8C_5008, e8C_5054]
def e8Kt_5099 : Fin 10 → Fin 10 → ℕ := ![e8K_5558, e8K_5549, e8K_4993, e8K_4994, e8K_4578, e8K_5074, e8K_5093, e8K_3559, e8K_5008, e8K_5054]
theorem e8ok_5099 : CheckData e8C_5099 e8K_5099 e8P_5099 e8G_5099 e8Ct_5099 e8Kt_5099 e8Q_5099 e8H_5099 := by
  decide +kernel
theorem e8ca_5099 : e8cert.CheckAt ⟨5099, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5099

theorem e8chunk101 : ∀ (i : ℕ) (h : i < 5739), 5050 ≤ i → i < 5100 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_5050, e8ca_5051, e8ca_5052, e8ca_5053, e8ca_5054, e8ca_5055, e8ca_5056, e8ca_5057, e8ca_5058, e8ca_5059, e8ca_5060, e8ca_5061, e8ca_5062, e8ca_5063, e8ca_5064, e8ca_5065, e8ca_5066, e8ca_5067, e8ca_5068, e8ca_5069, e8ca_5070, e8ca_5071, e8ca_5072, e8ca_5073, e8ca_5074, e8ca_5075, e8ca_5076, e8ca_5077, e8ca_5078, e8ca_5079, e8ca_5080, e8ca_5081, e8ca_5082, e8ca_5083, e8ca_5084, e8ca_5085, e8ca_5086, e8ca_5087, e8ca_5088, e8ca_5089, e8ca_5090, e8ca_5091, e8ca_5092, e8ca_5093, e8ca_5094, e8ca_5095, e8ca_5096, e8ca_5097, e8ca_5098, e8ca_5099]

end QuiverMutation.COQ3
