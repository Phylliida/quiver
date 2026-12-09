import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 5000–5049 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_5000 : Fin 10 → Mat 10 := ![e8C_5660, e8C_3437, e8C_5665, e8C_5458, e8C_4411, e8C_5493, e8C_5342, e8C_3438, e8C_4996, e8C_4572]
def e8Kt_5000 : Fin 10 → Fin 10 → ℕ := ![e8K_5660, e8K_3437, e8K_5665, e8K_5458, e8K_4411, e8K_5493, e8K_5342, e8K_3438, e8K_4996, e8K_4572]
theorem e8ok_5000 : CheckData e8C_5000 e8K_5000 e8P_5000 e8G_5000 e8Ct_5000 e8Kt_5000 e8Q_5000 e8H_5000 := by
  decide +kernel
theorem e8ca_5000 : e8cert.CheckAt ⟨5000, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5000
def e8Ct_5001 : Fin 10 → Mat 10 := ![e8C_5592, e8C_3722, e8C_3438, e8C_5463, e8C_4928, e8C_4929, e8C_4687, e8C_5665, e8C_3440, e8C_4573]
def e8Kt_5001 : Fin 10 → Fin 10 → ℕ := ![e8K_5592, e8K_3722, e8K_3438, e8K_5463, e8K_4928, e8K_4929, e8K_4687, e8K_5665, e8K_3440, e8K_4573]
theorem e8ok_5001 : CheckData e8C_5001 e8K_5001 e8P_5001 e8G_5001 e8Ct_5001 e8Kt_5001 e8Q_5001 e8H_5001 := by
  decide +kernel
theorem e8ca_5001 : e8cert.CheckAt ⟨5001, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5001
def e8Ct_5002 : Fin 10 → Mat 10 := ![e8C_4503, e8C_5444, e8C_5227, e8C_4504, e8C_4413, e8C_4335, e8C_3958, e8C_3439, e8C_5003, e8C_4991]
def e8Kt_5002 : Fin 10 → Fin 10 → ℕ := ![e8K_4503, e8K_5444, e8K_5227, e8K_4504, e8K_4413, e8K_4335, e8K_3958, e8K_3439, e8K_5003, e8K_4991]
theorem e8ok_5002 : CheckData e8C_5002 e8K_5002 e8P_5002 e8G_5002 e8Ct_5002 e8Kt_5002 e8Q_5002 e8H_5002 := by
  decide +kernel
theorem e8ca_5002 : e8cert.CheckAt ⟨5002, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5002
def e8Ct_5003 : Fin 10 → Mat 10 := ![e8C_4438, e8C_4285, e8C_5029, e8C_4520, e8C_4412, e8C_4334, e8C_4999, e8C_5002, e8C_3443, e8C_4992]
def e8Kt_5003 : Fin 10 → Fin 10 → ℕ := ![e8K_4438, e8K_4285, e8K_5029, e8K_4520, e8K_4412, e8K_4334, e8K_4999, e8K_5002, e8K_3443, e8K_4992]
theorem e8ok_5003 : CheckData e8C_5003 e8K_5003 e8P_5003 e8G_5003 e8Ct_5003 e8Kt_5003 e8Q_5003 e8H_5003 := by
  decide +kernel
theorem e8ca_5003 : e8cert.CheckAt ⟨5003, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5003
def e8Ct_5004 : Fin 10 → Mat 10 := ![e8C_3452, e8C_3446, e8C_4437, e8C_3784, e8C_3850, e8C_5253, e8C_3835, e8C_3833, e8C_3780, e8C_4419]
def e8Kt_5004 : Fin 10 → Fin 10 → ℕ := ![e8K_3452, e8K_3446, e8K_4437, e8K_3784, e8K_3850, e8K_5253, e8K_3835, e8K_3833, e8K_3780, e8K_4419]
theorem e8ok_5004 : CheckData e8C_5004 e8K_5004 e8P_5004 e8G_5004 e8Ct_5004 e8Kt_5004 e8Q_5004 e8H_5004 := by
  decide +kernel
theorem e8ca_5004 : e8cert.CheckAt ⟨5004, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5004
def e8Ct_5005 : Fin 10 → Mat 10 := ![e8C_3836, e8C_3833, e8C_4802, e8C_3836, e8C_3446, e8C_5167, e8C_3834, e8C_3446, e8C_3834, e8C_4802]
def e8Kt_5005 : Fin 10 → Fin 10 → ℕ := ![e8K_3836, e8K_3833, e8K_4802, e8K_3836, e8K_3446, e8K_5167, e8K_3834, e8K_3446, e8K_3834, e8K_4802]
theorem e8ok_5005 : CheckData e8C_5005 e8K_5005 e8P_5005 e8G_5005 e8Ct_5005 e8Kt_5005 e8Q_5005 e8H_5005 := by
  decide +kernel
theorem e8ca_5005 : e8cert.CheckAt ⟨5005, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5005
def e8Ct_5006 : Fin 10 → Mat 10 := ![e8C_5008, e8C_5074, e8C_3542, e8C_5020, e8C_3982, e8C_4012, e8C_4985, e8C_3986, e8C_3447, e8C_5069]
def e8Kt_5006 : Fin 10 → Fin 10 → ℕ := ![e8K_5008, e8K_5074, e8K_3542, e8K_5020, e8K_3982, e8K_4012, e8K_4985, e8K_3986, e8K_3447, e8K_5069]
theorem e8ok_5006 : CheckData e8C_5006 e8K_5006 e8P_5006 e8G_5006 e8Ct_5006 e8Kt_5006 e8Q_5006 e8H_5006 := by
  decide +kernel
theorem e8ca_5006 : e8cert.CheckAt ⟨5006, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5006
def e8Ct_5007 : Fin 10 → Mat 10 := ![e8C_3449, e8C_4709, e8C_4346, e8C_4711, e8C_5033, e8C_3771, e8C_4960, e8C_4820, e8C_5511, e8C_3447]
def e8Kt_5007 : Fin 10 → Fin 10 → ℕ := ![e8K_3449, e8K_4709, e8K_4346, e8K_4711, e8K_5033, e8K_3771, e8K_4960, e8K_4820, e8K_5511, e8K_3447]
theorem e8ok_5007 : CheckData e8C_5007 e8K_5007 e8P_5007 e8G_5007 e8Ct_5007 e8Kt_5007 e8Q_5007 e8H_5007 := by
  decide +kernel
theorem e8ca_5007 : e8cert.CheckAt ⟨5007, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5007
def e8Ct_5008 : Fin 10 → Mat 10 := ![e8C_3448, e8C_5099, e8C_3565, e8C_4987, e8C_5034, e8C_5013, e8C_4986, e8C_4095, e8C_5006, e8C_5089]
def e8Kt_5008 : Fin 10 → Fin 10 → ℕ := ![e8K_3448, e8K_5099, e8K_3565, e8K_4987, e8K_5034, e8K_5013, e8K_4986, e8K_4095, e8K_5006, e8K_5089]
theorem e8ok_5008 : CheckData e8C_5008 e8K_5008 e8P_5008 e8G_5008 e8Ct_5008 e8Kt_5008 e8Q_5008 e8H_5008 := by
  decide +kernel
theorem e8ca_5008 : e8cert.CheckAt ⟨5008, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5008
def e8Ct_5009 : Fin 10 → Mat 10 := ![e8C_5089, e8C_5509, e8C_4341, e8C_5516, e8C_4769, e8C_5014, e8C_4987, e8C_3951, e8C_5011, e8C_3448]
def e8Kt_5009 : Fin 10 → Fin 10 → ℕ := ![e8K_5089, e8K_5509, e8K_4341, e8K_5516, e8K_4769, e8K_5014, e8K_4987, e8K_3951, e8K_5011, e8K_3448]
theorem e8ok_5009 : CheckData e8C_5009 e8K_5009 e8P_5009 e8G_5009 e8Ct_5009 e8Kt_5009 e8Q_5009 e8H_5009 := by
  decide +kernel
theorem e8ca_5009 : e8cert.CheckAt ⟨5009, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5009
def e8Ct_5010 : Fin 10 → Mat 10 := ![e8C_4709, e8C_3449, e8C_4334, e8C_4374, e8C_5035, e8C_5015, e8C_4988, e8C_4372, e8C_5508, e8C_4579]
def e8Kt_5010 : Fin 10 → Fin 10 → ℕ := ![e8K_4709, e8K_3449, e8K_4334, e8K_4374, e8K_5035, e8K_5015, e8K_4988, e8K_4372, e8K_5508, e8K_4579]
theorem e8ok_5010 : CheckData e8C_5010 e8K_5010 e8P_5010 e8G_5010 e8Ct_5010 e8Kt_5010 e8Q_5010 e8H_5010 := by
  decide +kernel
theorem e8ca_5010 : e8cert.CheckAt ⟨5010, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5010
def e8Ct_5011 : Fin 10 → Mat 10 := ![e8C_5354, e8C_5508, e8C_4338, e8C_5146, e8C_4451, e8C_4460, e8C_4989, e8C_4453, e8C_3449, e8C_5009]
def e8Kt_5011 : Fin 10 → Fin 10 → ℕ := ![e8K_5354, e8K_5508, e8K_4338, e8K_5146, e8K_4451, e8K_4460, e8K_4989, e8K_4453, e8K_3449, e8K_5009]
theorem e8ok_5011 : CheckData e8C_5011 e8K_5011 e8P_5011 e8G_5011 e8Ct_5011 e8Kt_5011 e8Q_5011 e8H_5011 := by
  decide +kernel
theorem e8ca_5011 : e8cert.CheckAt ⟨5011, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5011
def e8Ct_5012 : Fin 10 → Mat 10 := ![e8C_3780, e8C_3451, e8C_5350, e8C_3575, e8C_4162, e8C_5040, e8C_4990, e8C_3571, e8C_3452, e8C_4581]
def e8Kt_5012 : Fin 10 → Fin 10 → ℕ := ![e8K_3780, e8K_3451, e8K_5350, e8K_3575, e8K_4162, e8K_5040, e8K_4990, e8K_3571, e8K_3452, e8K_4581]
theorem e8ok_5012 : CheckData e8C_5012 e8K_5012 e8P_5012 e8G_5012 e8Ct_5012 e8Kt_5012 e8Q_5012 e8H_5012 := by
  decide +kernel
theorem e8ca_5012 : e8cert.CheckAt ⟨5012, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5012
def e8Ct_5013 : Fin 10 → Mat 10 := ![e8C_3455, e8C_5549, e8C_5101, e8C_5376, e8C_4008, e8C_4085, e8C_4027, e8C_5008, e8C_4012, e8C_5088]
def e8Kt_5013 : Fin 10 → Fin 10 → ℕ := ![e8K_3455, e8K_5549, e8K_5101, e8K_5376, e8K_4008, e8K_4085, e8K_4027, e8K_5008, e8K_4012, e8K_5088]
theorem e8ok_5013 : CheckData e8C_5013 e8K_5013 e8P_5013 e8G_5013 e8Ct_5013 e8Kt_5013 e8Q_5013 e8H_5013 := by
  decide +kernel
theorem e8ca_5013 : e8cert.CheckAt ⟨5013, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5013
def e8Ct_5014 : Fin 10 → Mat 10 := ![e8C_5088, e8C_5666, e8C_5137, e8C_5515, e8C_4459, e8C_3949, e8C_4465, e8C_5009, e8C_4460, e8C_3455]
def e8Kt_5014 : Fin 10 → Fin 10 → ℕ := ![e8K_5088, e8K_5666, e8K_5137, e8K_5515, e8K_4459, e8K_3949, e8K_4465, e8K_5009, e8K_4460, e8K_3455]
theorem e8ok_5014 : CheckData e8C_5014 e8K_5014 e8P_5014 e8G_5014 e8Ct_5014 e8Kt_5014 e8Q_5014 e8H_5014 := by
  decide +kernel
theorem e8ca_5014 : e8cert.CheckAt ⟨5014, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5014
def e8Ct_5015 : Fin 10 → Mat 10 := ![e8C_4649, e8C_3456, e8C_5495, e8C_4650, e8C_4146, e8C_5504, e8C_4147, e8C_5010, e8C_5462, e8C_4585]
def e8Kt_5015 : Fin 10 → Fin 10 → ℕ := ![e8K_4649, e8K_3456, e8K_5495, e8K_4650, e8K_4146, e8K_5504, e8K_4147, e8K_5010, e8K_5462, e8K_4585]
theorem e8ok_5015 : CheckData e8C_5015 e8K_5015 e8P_5015 e8G_5015 e8Ct_5015 e8Kt_5015 e8Q_5015 e8H_5015 := by
  decide +kernel
theorem e8ca_5015 : e8cert.CheckAt ⟨5015, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5015
def e8Ct_5016 : Fin 10 → Mat 10 := ![e8C_5019, e8C_4240, e8C_4221, e8C_3819, e8C_3822, e8C_4982, e8C_3756, e8C_5017, e8C_3462, e8C_5260]
def e8Kt_5016 : Fin 10 → Fin 10 → ℕ := ![e8K_5019, e8K_4240, e8K_4221, e8K_3819, e8K_3822, e8K_4982, e8K_3756, e8K_5017, e8K_3462, e8K_5260]
theorem e8ok_5016 : CheckData e8C_5016 e8K_5016 e8P_5016 e8G_5016 e8Ct_5016 e8Kt_5016 e8Q_5016 e8H_5016 := by
  decide +kernel
theorem e8ca_5016 : e8cert.CheckAt ⟨5016, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5016
def e8Ct_5017 : Fin 10 → Mat 10 := ![e8C_4070, e8C_4264, e8C_4266, e8C_3620, e8C_3824, e8C_4983, e8C_3758, e8C_3463, e8C_5016, e8C_5113]
def e8Kt_5017 : Fin 10 → Fin 10 → ℕ := ![e8K_4070, e8K_4264, e8K_4266, e8K_3620, e8K_3824, e8K_4983, e8K_3758, e8K_3463, e8K_5016, e8K_5113]
theorem e8ok_5017 : CheckData e8C_5017 e8K_5017 e8P_5017 e8G_5017 e8Ct_5017 e8Kt_5017 e8Q_5017 e8H_5017 := by
  decide +kernel
theorem e8ca_5017 : e8cert.CheckAt ⟨5017, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5017
def e8Ct_5018 : Fin 10 → Mat 10 := ![e8C_3469, e8C_4202, e8C_5268, e8C_5397, e8C_3825, e8C_4984, e8C_5253, e8C_5448, e8C_3464, e8C_3463]
def e8Kt_5018 : Fin 10 → Fin 10 → ℕ := ![e8K_3469, e8K_4202, e8K_5268, e8K_5397, e8K_3825, e8K_4984, e8K_5253, e8K_5448, e8K_3464, e8K_3463]
theorem e8ok_5018 : CheckData e8C_5018 e8K_5018 e8P_5018 e8G_5018 e8Ct_5018 e8Kt_5018 e8Q_5018 e8H_5018 := by
  decide +kernel
theorem e8ca_5018 : e8cert.CheckAt ⟨5018, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5018
def e8Ct_5019 : Fin 10 → Mat 10 := ![e8C_4985, e8C_3999, e8C_5016, e8C_3465, e8C_5026, e8C_4985, e8C_3999, e8C_5016, e8C_3465, e8C_5026]
def e8Kt_5019 : Fin 10 → Fin 10 → ℕ := ![e8K_4985, e8K_3999, e8K_5016, e8K_3465, e8K_5026, e8K_4985, e8K_3999, e8K_5016, e8K_3465, e8K_5026]
theorem e8ok_5019 : CheckData e8C_5019 e8K_5019 e8P_5019 e8G_5019 e8Ct_5019 e8Kt_5019 e8Q_5019 e8H_5019 := by
  decide +kernel
theorem e8ca_5019 : e8cert.CheckAt ⟨5019, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5019
def e8Ct_5020 : Fin 10 → Mat 10 := ![e8C_5006, e8C_4013, e8C_3987, e8C_4388, e8C_4563, e8C_4987, e8C_5025, e8C_3942, e8C_3985, e8C_3466]
def e8Kt_5020 : Fin 10 → Fin 10 → ℕ := ![e8K_5006, e8K_4013, e8K_3987, e8K_4388, e8K_4563, e8K_4987, e8K_5025, e8K_3942, e8K_3985, e8K_3466]
theorem e8ok_5020 : CheckData e8C_5020 e8K_5020 e8P_5020 e8G_5020 e8Ct_5020 e8Kt_5020 e8Q_5020 e8H_5020 := by
  decide +kernel
theorem e8ca_5020 : e8cert.CheckAt ⟨5020, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5020
def e8Ct_5021 : Fin 10 → Mat 10 := ![e8C_4202, e8C_3469, e8C_4982, e8C_5114, e8C_4431, e8C_4990, e8C_5258, e8C_5260, e8C_3470, e8C_4598]
def e8Kt_5021 : Fin 10 → Fin 10 → ℕ := ![e8K_4202, e8K_3469, e8K_4982, e8K_5114, e8K_4431, e8K_4990, e8K_5258, e8K_5260, e8K_3470, e8K_4598]
theorem e8ok_5021 : CheckData e8C_5021 e8K_5021 e8P_5021 e8G_5021 e8Ct_5021 e8Kt_5021 e8Q_5021 e8H_5021 := by
  decide +kernel
theorem e8ca_5021 : e8cert.CheckAt ⟨5021, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5021
def e8Ct_5022 : Fin 10 → Mat 10 := ![e8C_5112, e8C_5260, e8C_4471, e8C_4519, e8C_4433, e8C_4991, e8C_4413, e8C_3469, e8C_5023, e8C_3942]
def e8Kt_5022 : Fin 10 → Fin 10 → ℕ := ![e8K_5112, e8K_5260, e8K_4471, e8K_4519, e8K_4433, e8K_4991, e8K_4413, e8K_3469, e8K_5023, e8K_3942]
theorem e8ok_5022 : CheckData e8C_5022 e8K_5022 e8P_5022 e8G_5022 e8Ct_5022 e8Kt_5022 e8Q_5022 e8H_5022 := by
  decide +kernel
theorem e8ca_5022 : e8cert.CheckAt ⟨5022, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5022
def e8Ct_5023 : Fin 10 → Mat 10 := ![e8C_3576, e8C_3786, e8C_3579, e8C_4501, e8C_4432, e8C_4992, e8C_4412, e8C_5022, e8C_3471, e8C_3985]
def e8Kt_5023 : Fin 10 → Fin 10 → ℕ := ![e8K_3576, e8K_3786, e8K_3579, e8K_4501, e8K_4432, e8K_4992, e8K_4412, e8K_5022, e8K_3471, e8K_3985]
theorem e8ok_5023 : CheckData e8C_5023 e8K_5023 e8P_5023 e8G_5023 e8Ct_5023 e8Kt_5023 e8Q_5023 e8H_5023 := by
  decide +kernel
theorem e8ca_5023 : e8cert.CheckAt ⟨5023, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5023
def e8Ct_5024 : Fin 10 → Mat 10 := ![e8C_3473, e8C_5384, e8C_5264, e8C_4559, e8C_3995, e8C_4993, e8C_4060, e8C_4985, e8C_3999, e8C_5074]
def e8Kt_5024 : Fin 10 → Fin 10 → ℕ := ![e8K_3473, e8K_5384, e8K_5264, e8K_4559, e8K_3995, e8K_4993, e8K_4060, e8K_4985, e8K_3999, e8K_5074]
theorem e8ok_5024 : CheckData e8C_5024 e8K_5024 e8P_5024 e8G_5024 e8Ct_5024 e8Kt_5024 e8Q_5024 e8H_5024 := by
  decide +kernel
theorem e8ca_5024 : e8cert.CheckAt ⟨5024, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5024
def e8Ct_5025 : Fin 10 → Mat 10 := ![e8C_5074, e8C_5372, e8C_4780, e8C_4693, e8C_4456, e8C_4994, e8C_3940, e8C_5020, e8C_4457, e8C_3473]
def e8Kt_5025 : Fin 10 → Fin 10 → ℕ := ![e8K_5074, e8K_5372, e8K_4780, e8K_4693, e8K_4456, e8K_4994, e8K_3940, e8K_5020, e8K_4457, e8K_3473]
theorem e8ok_5025 : CheckData e8C_5025 e8K_5025 e8P_5025 e8G_5025 e8Ct_5025 e8Kt_5025 e8Q_5025 e8H_5025 := by
  decide +kernel
theorem e8ca_5025 : e8cert.CheckAt ⟨5025, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5025
def e8Ct_5026 : Fin 10 → Mat 10 := ![e8C_5028, e8C_5197, e8C_4224, e8C_3978, e8C_3840, e8C_3982, e8C_5019, e8C_3822, e8C_3477, e8C_5667]
def e8Kt_5026 : Fin 10 → Fin 10 → ℕ := ![e8K_5028, e8K_5197, e8K_4224, e8K_3978, e8K_3840, e8K_3982, e8K_5019, e8K_3822, e8K_3477, e8K_5667]
theorem e8ok_5026 : CheckData e8C_5026 e8K_5026 e8P_5026 e8G_5026 e8Ct_5026 e8Kt_5026 e8Q_5026 e8H_5026 := by
  decide +kernel
theorem e8ca_5026 : e8cert.CheckAt ⟨5026, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5026
def e8Ct_5027 : Fin 10 → Mat 10 := ![e8C_3479, e8C_5199, e8C_5255, e8C_5394, e8C_3766, e8C_5033, e8C_4957, e8C_4956, e8C_5351, e8C_3477]
def e8Kt_5027 : Fin 10 → Fin 10 → ℕ := ![e8K_3479, e8K_5199, e8K_5255, e8K_5394, e8K_3766, e8K_5033, e8K_4957, e8K_4956, e8K_5351, e8K_3477]
theorem e8ok_5027 : CheckData e8C_5027 e8K_5027 e8P_5027 e8G_5027 e8Ct_5027 e8Kt_5027 e8Q_5027 e8H_5027 := by
  decide +kernel
theorem e8ca_5027 : e8cert.CheckAt ⟨5027, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5027
def e8Ct_5028 : Fin 10 → Mat 10 := ![e8C_3478, e8C_5229, e8C_4990, e8C_5350, e8C_5031, e8C_5034, e8C_4985, e8C_4051, e8C_5026, e8C_5069]
def e8Kt_5028 : Fin 10 → Fin 10 → ℕ := ![e8K_3478, e8K_5229, e8K_4990, e8K_5350, e8K_5031, e8K_5034, e8K_4985, e8K_4051, e8K_5026, e8K_5069]
theorem e8ok_5028 : CheckData e8C_5028 e8K_5028 e8P_5028 e8G_5028 e8Ct_5028 e8Kt_5028 e8Q_5028 e8H_5028 := by
  decide +kernel
theorem e8ca_5028 : e8cert.CheckAt ⟨5028, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5028
def e8Ct_5029 : Fin 10 → Mat 10 := ![e8C_5199, e8C_3479, e8C_4138, e8C_5003, e8C_4440, e8C_5035, e8C_4036, e8C_5252, e8C_5227, e8C_3748]
def e8Kt_5029 : Fin 10 → Fin 10 → ℕ := ![e8K_5199, e8K_3479, e8K_4138, e8K_5003, e8K_4440, e8K_5035, e8K_4036, e8K_5252, e8K_5227, e8K_3748]
theorem e8ok_5029 : CheckData e8C_5029 e8K_5029 e8P_5029 e8G_5029 e8Ct_5029 e8Kt_5029 e8Q_5029 e8H_5029 := by
  decide +kernel
theorem e8ca_5029 : e8cert.CheckAt ⟨5029, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5029
def e8Ct_5030 : Fin 10 → Mat 10 := ![e8C_3984, e8C_5227, e8C_4450, e8C_4503, e8C_4441, e8C_4451, e8C_3985, e8C_4432, e8C_3479, e8C_4563]
def e8Kt_5030 : Fin 10 → Fin 10 → ℕ := ![e8K_3984, e8K_5227, e8K_4450, e8K_4503, e8K_4441, e8K_4451, e8K_3985, e8K_4432, e8K_3479, e8K_4563]
theorem e8ok_5030 : CheckData e8C_5030 e8K_5030 e8P_5030 e8G_5030 e8Ct_5030 e8Kt_5030 e8Q_5030 e8H_5030 := by
  decide +kernel
theorem e8ca_5030 : e8cert.CheckAt ⟨5030, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5030
def e8Ct_5031 : Fin 10 → Mat 10 := ![e8C_3481, e8C_5556, e8C_4232, e8C_3990, e8C_3844, e8C_5036, e8C_3995, e8C_5028, e8C_3840, e8C_5066]
def e8Kt_5031 : Fin 10 → Fin 10 → ℕ := ![e8K_3481, e8K_5556, e8K_4232, e8K_3990, e8K_3844, e8K_5036, e8K_3995, e8K_5028, e8K_3840, e8K_5066]
theorem e8ok_5031 : CheckData e8C_5031 e8K_5031 e8P_5031 e8G_5031 e8Ct_5031 e8Kt_5031 e8Q_5031 e8H_5031 := by
  decide +kernel
theorem e8ca_5031 : e8cert.CheckAt ⟨5031, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5031
def e8Ct_5032 : Fin 10 → Mat 10 := ![e8C_5066, e8C_4538, e8C_4455, e8C_4509, e8C_3935, e8C_5037, e8C_4456, e8C_4563, e8C_4441, e8C_3481]
def e8Kt_5032 : Fin 10 → Fin 10 → ℕ := ![e8K_5066, e8K_4538, e8K_4455, e8K_4509, e8K_3935, e8K_5037, e8K_4456, e8K_4563, e8K_4441, e8K_3481]
theorem e8ok_5032 : CheckData e8C_5032 e8K_5032 e8P_5032 e8G_5032 e8Ct_5032 e8Kt_5032 e8Q_5032 e8H_5032 := by
  decide +kernel
theorem e8ca_5032 : e8cert.CheckAt ⟨5032, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5032
def e8Ct_5033 : Fin 10 → Mat 10 := ![e8C_3489, e8C_5513, e8C_4270, e8C_4042, e8C_3769, e8C_5007, e8C_5027, e8C_5165, e8C_5661, e8C_3487]
def e8Kt_5033 : Fin 10 → Fin 10 → ℕ := ![e8K_3489, e8K_5513, e8K_4270, e8K_4042, e8K_3769, e8K_5007, e8K_5027, e8K_5165, e8K_5661, e8K_3487]
theorem e8ok_5033 : CheckData e8C_5033 e8K_5033 e8P_5033 e8G_5033 e8Ct_5033 e8Kt_5033 e8Q_5033 e8H_5033 := by
  decide +kernel
theorem e8ca_5033 : e8cert.CheckAt ⟨5033, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5033
def e8Ct_5034 : Fin 10 → Mat 10 := ![e8C_3488, e8C_5558, e8C_4227, e8C_3983, e8C_5036, e8C_5008, e8C_5028, e8C_4078, e8C_3982, e8C_5083]
def e8Kt_5034 : Fin 10 → Fin 10 → ℕ := ![e8K_3488, e8K_5558, e8K_4227, e8K_3983, e8K_5036, e8K_5008, e8K_5028, e8K_4078, e8K_3982, e8K_5083]
theorem e8ok_5034 : CheckData e8C_5034 e8K_5034 e8P_5034 e8G_5034 e8Ct_5034 e8Kt_5034 e8Q_5034 e8H_5034 := by
  decide +kernel
theorem e8ca_5034 : e8cert.CheckAt ⟨5034, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5034
def e8Ct_5035 : Fin 10 → Mat 10 := ![e8C_5513, e8C_3489, e8C_4353, e8C_4520, e8C_4446, e8C_5010, e8C_5029, e8C_5468, e8C_5512, e8C_4618]
def e8Kt_5035 : Fin 10 → Fin 10 → ℕ := ![e8K_5513, e8K_3489, e8K_4353, e8K_4520, e8K_4446, e8K_5010, e8K_5029, e8K_5468, e8K_5512, e8K_4618]
theorem e8ok_5035 : CheckData e8C_5035 e8K_5035 e8P_5035 e8G_5035 e8Ct_5035 e8Kt_5035 e8Q_5035 e8H_5035 := by
  decide +kernel
theorem e8ca_5035 : e8cert.CheckAt ⟨5035, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5035
def e8Ct_5036 : Fin 10 → Mat 10 := ![e8C_3491, e8C_5560, e8C_4242, e8C_4003, e8C_3863, e8C_4008, e8C_5031, e8C_5034, e8C_3859, e8C_5080]
def e8Kt_5036 : Fin 10 → Fin 10 → ℕ := ![e8K_3491, e8K_5560, e8K_4242, e8K_4003, e8K_3863, e8K_4008, e8K_5031, e8K_5034, e8K_3859, e8K_5080]
theorem e8ok_5036 : CheckData e8C_5036 e8K_5036 e8P_5036 e8G_5036 e8Ct_5036 e8Kt_5036 e8Q_5036 e8H_5036 := by
  decide +kernel
theorem e8ca_5036 : e8cert.CheckAt ⟨5036, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5036
def e8Ct_5037 : Fin 10 → Mat 10 := ![e8C_5080, e8C_4763, e8C_4458, e8C_4512, e8C_3944, e8C_4459, e8C_5032, e8C_4769, e8C_4447, e8C_3491]
def e8Kt_5037 : Fin 10 → Fin 10 → ℕ := ![e8K_5080, e8K_4763, e8K_4458, e8K_4512, e8K_3944, e8K_4459, e8K_5032, e8K_4769, e8K_4447, e8K_3491]
theorem e8ok_5037 : CheckData e8C_5037 e8K_5037 e8P_5037 e8G_5037 e8Ct_5037 e8Kt_5037 e8Q_5037 e8H_5037 := by
  decide +kernel
theorem e8ca_5037 : e8cert.CheckAt ⟨5037, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5037
def e8Ct_5038 : Fin 10 → Mat 10 := ![e8C_5110, e8C_3805, e8C_4257, e8C_3811, e8C_3806, e8C_4792, e8C_4255, e8C_5041, e8C_3807, e8C_3502]
def e8Kt_5038 : Fin 10 → Fin 10 → ℕ := ![e8K_5110, e8K_3805, e8K_4257, e8K_3811, e8K_3806, e8K_4792, e8K_4255, e8K_5041, e8K_3807, e8K_3502]
theorem e8ok_5038 : CheckData e8C_5038 e8K_5038 e8P_5038 e8G_5038 e8Ct_5038 e8Kt_5038 e8Q_5038 e8H_5038 := by
  decide +kernel
theorem e8ca_5038 : e8cert.CheckAt ⟨5038, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5038
def e8Ct_5039 : Fin 10 → Mat 10 := ![e8C_4347, e8C_3503, e8C_5496, e8C_5309, e8C_4325, e8C_5059, e8C_4523, e8C_4648, e8C_3504, e8C_4633]
def e8Kt_5039 : Fin 10 → Fin 10 → ℕ := ![e8K_4347, e8K_3503, e8K_5496, e8K_5309, e8K_4325, e8K_5059, e8K_4523, e8K_4648, e8K_3504, e8K_4633]
theorem e8ok_5039 : CheckData e8C_5039 e8K_5039 e8P_5039 e8G_5039 e8Ct_5039 e8Kt_5039 e8Q_5039 e8H_5039 := by
  decide +kernel
theorem e8ca_5039 : e8cert.CheckAt ⟨5039, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5039
def e8Ct_5040 : Fin 10 → Mat 10 := ![e8C_5012, e8C_4325, e8C_5441, e8C_5310, e8C_3503, e8C_4323, e8C_4539, e8C_4576, e8C_3505, e8C_4969]
def e8Kt_5040 : Fin 10 → Fin 10 → ℕ := ![e8K_5012, e8K_4325, e8K_5441, e8K_5310, e8K_3503, e8K_4323, e8K_4539, e8K_4576, e8K_3505, e8K_4969]
theorem e8ok_5040 : CheckData e8C_5040 e8K_5040 e8P_5040 e8G_5040 e8Ct_5040 e8Kt_5040 e8Q_5040 e8H_5040 := by
  decide +kernel
theorem e8ca_5040 : e8cert.CheckAt ⟨5040, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5040
def e8Ct_5041 : Fin 10 → Mat 10 := ![e8C_4151, e8C_4648, e8C_5122, e8C_5123, e8C_4576, e8C_5061, e8C_5054, e8C_3503, e8C_4155, e8C_5038]
def e8Kt_5041 : Fin 10 → Fin 10 → ℕ := ![e8K_4151, e8K_4648, e8K_5122, e8K_5123, e8K_4576, e8K_5061, e8K_5054, e8K_3503, e8K_4155, e8K_5038]
theorem e8ok_5041 : CheckData e8C_5041 e8K_5041 e8P_5041 e8G_5041 e8Ct_5041 e8Kt_5041 e8Q_5041 e8H_5041 := by
  decide +kernel
theorem e8ca_5041 : e8cert.CheckAt ⟨5041, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5041
def e8Ct_5042 : Fin 10 → Mat 10 := ![e8C_4476, e8C_4188, e8C_3504, e8C_5116, e8C_4165, e8C_5062, e8C_4218, e8C_4186, e8C_5496, e8C_4634]
def e8Kt_5042 : Fin 10 → Fin 10 → ℕ := ![e8K_4476, e8K_4188, e8K_3504, e8K_5116, e8K_4165, e8K_5062, e8K_4218, e8K_4186, e8K_5496, e8K_4634]
theorem e8ok_5042 : CheckData e8C_5042 e8K_5042 e8P_5042 e8G_5042 e8Ct_5042 e8Kt_5042 e8Q_5042 e8H_5042 := by
  decide +kernel
theorem e8ca_5042 : e8cert.CheckAt ⟨5042, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5042
def e8Ct_5043 : Fin 10 → Mat 10 := ![e8C_5117, e8C_3599, e8C_4246, e8C_3608, e8C_3601, e8C_4245, e8C_5045, e8C_4255, e8C_3602, e8C_3509]
def e8Kt_5043 : Fin 10 → Fin 10 → ℕ := ![e8K_5117, e8K_3599, e8K_4246, e8K_3608, e8K_3601, e8K_4245, e8K_5045, e8K_4255, e8K_3602, e8K_3509]
theorem e8ok_5043 : CheckData e8C_5043 e8K_5043 e8P_5043 e8G_5043 e8Ct_5043 e8Kt_5043 e8Q_5043 e8H_5043 := by
  decide +kernel
theorem e8ca_5043 : e8cert.CheckAt ⟨5043, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5043
def e8Ct_5044 : Fin 10 → Mat 10 := ![e8C_5119, e8C_4888, e8C_5274, e8C_5312, e8C_3510, e8C_4340, e8C_5335, e8C_5047, e8C_3512, e8C_4974]
def e8Kt_5044 : Fin 10 → Fin 10 → ℕ := ![e8K_5119, e8K_4888, e8K_5274, e8K_5312, e8K_3510, e8K_4340, e8K_5335, e8K_5047, e8K_3512, e8K_4974]
theorem e8ok_5044 : CheckData e8C_5044 e8K_5044 e8P_5044 e8G_5044 e8Ct_5044 e8Kt_5044 e8Q_5044 e8H_5044 := by
  decide +kernel
theorem e8ca_5044 : e8cert.CheckAt ⟨5044, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5044
def e8Ct_5045 : Fin 10 → Mat 10 := ![e8C_5081, e8C_3551, e8C_5101, e8C_5137, e8C_5335, e8C_5088, e8C_3510, e8C_5048, e8C_3553, e8C_5043]
def e8Kt_5045 : Fin 10 → Fin 10 → ℕ := ![e8K_5081, e8K_3551, e8K_5101, e8K_5137, e8K_5335, e8K_5088, e8K_3510, e8K_5048, e8K_3553, e8K_5043]
theorem e8ok_5045 : CheckData e8C_5045 e8K_5045 e8P_5045 e8G_5045 e8Ct_5045 e8Kt_5045 e8Q_5045 e8H_5045 := by
  decide +kernel
theorem e8ca_5045 : e8cert.CheckAt ⟨5045, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5045
def e8Ct_5046 : Fin 10 → Mat 10 := ![e8C_4671, e8C_3514, e8C_4682, e8C_5315, e8C_5647, e8C_5586, e8C_4854, e8C_3515, e8C_4673, e8C_4641]
def e8Kt_5046 : Fin 10 → Fin 10 → ℕ := ![e8K_4671, e8K_3514, e8K_4682, e8K_5315, e8K_5647, e8K_5586, e8K_4854, e8K_3515, e8K_4673, e8K_4641]
theorem e8ok_5046 : CheckData e8C_5046 e8K_5046 e8P_5046 e8G_5046 e8Ct_5046 e8Kt_5046 e8Q_5046 e8H_5046 := by
  decide +kernel
theorem e8ca_5046 : e8cert.CheckAt ⟨5046, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5046
def e8Ct_5047 : Fin 10 → Mat 10 := ![e8C_5125, e8C_5647, e8C_5277, e8C_5316, e8C_3514, e8C_4342, e8C_5547, e8C_3516, e8C_5044, e8C_4977]
def e8Kt_5047 : Fin 10 → Fin 10 → ℕ := ![e8K_5125, e8K_5647, e8K_5277, e8K_5316, e8K_3514, e8K_4342, e8K_5547, e8K_3516, e8K_5044, e8K_4977]
theorem e8ok_5047 : CheckData e8C_5047 e8K_5047 e8P_5047 e8G_5047 e8Ct_5047 e8Kt_5047 e8Q_5047 e8H_5047 := by
  decide +kernel
theorem e8ca_5047 : e8cert.CheckAt ⟨5047, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5047
def e8Ct_5048 : Fin 10 → Mat 10 := ![e8C_5240, e8C_4854, e8C_4256, e8C_4466, e8C_5547, e8C_5093, e8C_3514, e8C_5054, e8C_5045, e8C_4255]
def e8Kt_5048 : Fin 10 → Fin 10 → ℕ := ![e8K_5240, e8K_4854, e8K_4256, e8K_4466, e8K_5547, e8K_5093, e8K_3514, e8K_5054, e8K_5045, e8K_4255]
theorem e8ok_5048 : CheckData e8C_5048 e8K_5048 e8P_5048 e8G_5048 e8Ct_5048 e8Kt_5048 e8Q_5048 e8H_5048 := by
  decide +kernel
theorem e8ca_5048 : e8cert.CheckAt ⟨5048, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5048
def e8Ct_5049 : Fin 10 → Mat 10 := ![e8C_3560, e8C_4196, e8C_3515, e8C_5317, e8C_5322, e8C_5668, e8C_3956, e8C_4682, e8C_3518, e8C_4642]
def e8Kt_5049 : Fin 10 → Fin 10 → ℕ := ![e8K_3560, e8K_4196, e8K_3515, e8K_5317, e8K_5322, e8K_5668, e8K_3956, e8K_4682, e8K_3518, e8K_4642]
theorem e8ok_5049 : CheckData e8C_5049 e8K_5049 e8P_5049 e8G_5049 e8Ct_5049 e8Kt_5049 e8Q_5049 e8H_5049 := by
  decide +kernel
theorem e8ca_5049 : e8cert.CheckAt ⟨5049, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5049

theorem e8chunk100 : ∀ (i : ℕ) (h : i < 5739), 5000 ≤ i → i < 5050 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_5000, e8ca_5001, e8ca_5002, e8ca_5003, e8ca_5004, e8ca_5005, e8ca_5006, e8ca_5007, e8ca_5008, e8ca_5009, e8ca_5010, e8ca_5011, e8ca_5012, e8ca_5013, e8ca_5014, e8ca_5015, e8ca_5016, e8ca_5017, e8ca_5018, e8ca_5019, e8ca_5020, e8ca_5021, e8ca_5022, e8ca_5023, e8ca_5024, e8ca_5025, e8ca_5026, e8ca_5027, e8ca_5028, e8ca_5029, e8ca_5030, e8ca_5031, e8ca_5032, e8ca_5033, e8ca_5034, e8ca_5035, e8ca_5036, e8ca_5037, e8ca_5038, e8ca_5039, e8ca_5040, e8ca_5041, e8ca_5042, e8ca_5043, e8ca_5044, e8ca_5045, e8ca_5046, e8ca_5047, e8ca_5048, e8ca_5049]

end QuiverMutation.COQ3
