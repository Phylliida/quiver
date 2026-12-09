import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4000–4049 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4000 : Fin 10 → Mat 10 := ![e8C_4559, e8C_4599, e8C_2485, e8C_2617, e8C_4144, e8C_4604, e8C_3999, e8C_3054, e8C_3465, e8C_3776]
def e8Kt_4000 : Fin 10 → Fin 10 → ℕ := ![e8K_4559, e8K_4599, e8K_2485, e8K_2617, e8K_4144, e8K_4604, e8K_3999, e8K_3054, e8K_3465, e8K_3776]
theorem e8ok_4000 : CheckData e8C_4000 e8K_4000 e8P_4000 e8G_4000 e8Ct_4000 e8Kt_4000 e8Q_4000 e8H_4000 := by
  decide +kernel
theorem e8ca_4000 : e8cert.CheckAt ⟨4000, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4000
def e8Ct_4001 : Fin 10 → Mat 10 := ![e8C_4940, e8C_4953, e8C_4957, e8C_2486, e8C_2924, e8C_5199, e8C_3961, e8C_4036, e8C_2485, e8C_4152]
def e8Kt_4001 : Fin 10 → Fin 10 → ℕ := ![e8K_4940, e8K_4953, e8K_4957, e8K_2486, e8K_2924, e8K_5199, e8K_3961, e8K_4036, e8K_2485, e8K_4152]
theorem e8ok_4001 : CheckData e8C_4001 e8K_4001 e8P_4001 e8G_4001 e8Ct_4001 e8Kt_4001 e8Q_4001 e8H_4001 := by
  decide +kernel
theorem e8ca_4001 : e8cert.CheckAt ⟨4001, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4001
def e8Ct_4002 : Fin 10 → Mat 10 := ![e8C_5362, e8C_2488, e8C_4824, e8C_2487, e8C_3407, e8C_5363, e8C_3962, e8C_2489, e8C_3989, e8C_4926]
def e8Kt_4002 : Fin 10 → Fin 10 → ℕ := ![e8K_5362, e8K_2488, e8K_4824, e8K_2487, e8K_3407, e8K_5363, e8K_3962, e8K_2489, e8K_3989, e8K_4926]
theorem e8ok_4002 : CheckData e8C_4002 e8K_4002 e8P_4002 e8G_4002 e8Ct_4002 e8Kt_4002 e8Q_4002 e8H_4002 := by
  decide +kernel
theorem e8ca_4002 : e8cert.CheckAt ⟨4002, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4002
def e8Ct_4003 : Fin 10 → Mat 10 := ![e8C_2488, e8C_5362, e8C_5036, e8C_3968, e8C_4449, e8C_5364, e8C_3963, e8C_2491, e8C_3990, e8C_3596]
def e8Kt_4003 : Fin 10 → Fin 10 → ℕ := ![e8K_2488, e8K_5362, e8K_5036, e8K_3968, e8K_4449, e8K_5364, e8K_3963, e8K_2491, e8K_3990, e8K_3596]
theorem e8ok_4003 : CheckData e8C_4003 e8K_4003 e8P_4003 e8G_4003 e8Ct_4003 e8Kt_4003 e8Q_4003 e8H_4003 := by
  decide +kernel
theorem e8ca_4003 : e8cert.CheckAt ⟨4003, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4003
def e8Ct_4004 : Fin 10 → Mat 10 := ![e8C_2489, e8C_2491, e8C_5365, e8C_3969, e8C_4833, e8C_5366, e8C_5367, e8C_5362, e8C_2494, e8C_4930]
def e8Kt_4004 : Fin 10 → Fin 10 → ℕ := ![e8K_2489, e8K_2491, e8K_5365, e8K_3969, e8K_4833, e8K_5366, e8K_5367, e8K_5362, e8K_2494, e8K_4930]
theorem e8ok_4004 : CheckData e8C_4004 e8K_4004 e8P_4004 e8G_4004 e8Ct_4004 e8Kt_4004 e8Q_4004 e8H_4004 := by
  decide +kernel
theorem e8ca_4004 : e8cert.CheckAt ⟨4004, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4004
def e8Ct_4005 : Fin 10 → Mat 10 := ![e8C_5365, e8C_2492, e8C_2489, e8C_2764, e8C_3243, e8C_5368, e8C_5369, e8C_4824, e8C_2495, e8C_4247]
def e8Kt_4005 : Fin 10 → Fin 10 → ℕ := ![e8K_5365, e8K_2492, e8K_2489, e8K_2764, e8K_3243, e8K_5368, e8K_5369, e8K_4824, e8K_2495, e8K_4247]
theorem e8ok_4005 : CheckData e8C_4005 e8K_4005 e8P_4005 e8G_4005 e8Ct_4005 e8Kt_4005 e8Q_4005 e8H_4005 := by
  decide +kernel
theorem e8ca_4005 : e8cert.CheckAt ⟨4005, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4005
def e8Ct_4006 : Fin 10 → Mat 10 := ![e8C_5370, e8C_3722, e8C_5368, e8C_3307, e8C_4928, e8C_2489, e8C_5371, e8C_5363, e8C_2496, e8C_4867]
def e8Kt_4006 : Fin 10 → Fin 10 → ℕ := ![e8K_5370, e8K_3722, e8K_5368, e8K_3307, e8K_4928, e8K_2489, e8K_5371, e8K_5363, e8K_2496, e8K_4867]
theorem e8ok_4006 : CheckData e8C_4006 e8K_4006 e8P_4006 e8G_4006 e8Ct_4006 e8Kt_4006 e8Q_4006 e8H_4006 := by
  decide +kernel
theorem e8ca_4006 : e8cert.CheckAt ⟨4006, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4006
def e8Ct_4007 : Fin 10 → Mat 10 := ![e8C_5367, e8C_2493, e8C_5372, e8C_2490, e8C_3368, e8C_5371, e8C_2489, e8C_4939, e8C_2497, e8C_5373]
def e8Kt_4007 : Fin 10 → Fin 10 → ℕ := ![e8K_5367, e8K_2493, e8K_5372, e8K_2490, e8K_3368, e8K_5371, e8K_2489, e8K_4939, e8K_2497, e8K_5373]
theorem e8ok_4007 : CheckData e8C_4007 e8K_4007 e8P_4007 e8G_4007 e8Ct_4007 e8Kt_4007 e8Q_4007 e8H_4007 := by
  decide +kernel
theorem e8ca_4007 : e8cert.CheckAt ⟨4007, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4007
def e8Ct_4008 : Fin 10 → Mat 10 := ![e8C_2492, e8C_5365, e8C_2491, e8C_3867, e8C_3494, e8C_5085, e8C_5013, e8C_5036, e8C_2500, e8C_2710]
def e8Kt_4008 : Fin 10 → Fin 10 → ℕ := ![e8K_2492, e8K_5365, e8K_2491, e8K_3867, e8K_3494, e8K_5085, e8K_5013, e8K_5036, e8K_2500, e8K_2710]
theorem e8ok_4008 : CheckData e8C_4008 e8K_4008 e8P_4008 e8G_4008 e8Ct_4008 e8Kt_4008 e8Q_4008 e8H_4008 := by
  decide +kernel
theorem e8ca_4008 : e8cert.CheckAt ⟨4008, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4008
def e8Ct_4009 : Fin 10 → Mat 10 := ![e8C_2631, e8C_4833, e8C_3494, e8C_3008, e8C_2491, e8C_2979, e8C_4380, e8C_4449, e8C_2501, e8C_3600]
def e8Kt_4009 : Fin 10 → Fin 10 → ℕ := ![e8K_2631, e8K_4833, e8K_3494, e8K_3008, e8K_2491, e8K_2979, e8K_4380, e8K_4449, e8K_2501, e8K_3600]
theorem e8ok_4009 : CheckData e8C_4009 e8K_4009 e8P_4009 e8G_4009 e8Ct_4009 e8Kt_4009 e8Q_4009 e8H_4009 := by
  decide +kernel
theorem e8ca_4009 : e8cert.CheckAt ⟨4009, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4009
def e8Ct_4010 : Fin 10 → Mat 10 := ![e8C_3715, e8C_5374, e8C_5085, e8C_3004, e8C_2979, e8C_2491, e8C_5375, e8C_5364, e8C_2502, e8C_3558]
def e8Kt_4010 : Fin 10 → Fin 10 → ℕ := ![e8K_3715, e8K_5374, e8K_5085, e8K_3004, e8K_2979, e8K_2491, e8K_5375, e8K_5364, e8K_2502, e8K_3558]
theorem e8ok_4010 : CheckData e8C_4010 e8K_4010 e8P_4010 e8G_4010 e8Ct_4010 e8Kt_4010 e8Q_4010 e8H_4010 := by
  decide +kernel
theorem e8ca_4010 : e8cert.CheckAt ⟨4010, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4010
def e8Ct_4011 : Fin 10 → Mat 10 := ![e8C_2493, e8C_5367, e8C_5376, e8C_3970, e8C_4380, e8C_5375, e8C_2491, e8C_5345, e8C_2503, e8C_5131]
def e8Kt_4011 : Fin 10 → Fin 10 → ℕ := ![e8K_2493, e8K_5367, e8K_5376, e8K_3970, e8K_4380, e8K_5375, e8K_2491, e8K_5345, e8K_2503, e8K_5131]
theorem e8ok_4011 : CheckData e8C_4011 e8K_4011 e8P_4011 e8G_4011 e8Ct_4011 e8Kt_4011 e8Q_4011 e8H_4011 := by
  decide +kernel
theorem e8ca_4011 : e8cert.CheckAt ⟨4011, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4011
def e8Ct_4012 : Fin 10 → Mat 10 := ![e8C_5013, e8C_5369, e8C_4013, e8C_3531, e8C_3454, e8C_5224, e8C_2492, e8C_5006, e8C_2504, e8C_4250]
def e8Kt_4012 : Fin 10 → Fin 10 → ℕ := ![e8K_5013, e8K_5369, e8K_4013, e8K_3531, e8K_3454, e8K_5224, e8K_2492, e8K_5006, e8K_2504, e8K_4250]
theorem e8ok_4012 : CheckData e8C_4012 e8K_4012 e8P_4012 e8G_4012 e8Ct_4012 e8Kt_4012 e8Q_4012 e8H_4012 := by
  decide +kernel
theorem e8ca_4012 : e8cert.CheckAt ⟨4012, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4012
def e8Ct_4013 : Fin 10 → Mat 10 := ![e8C_5376, e8C_5372, e8C_2493, e8C_3932, e8C_3931, e8C_4532, e8C_4012, e8C_5020, e8C_2505, e8C_5270]
def e8Kt_4013 : Fin 10 → Fin 10 → ℕ := ![e8K_5376, e8K_5372, e8K_2493, e8K_3932, e8K_3931, e8K_4532, e8K_4012, e8K_5020, e8K_2505, e8K_5270]
theorem e8ok_4013 : CheckData e8C_4013 e8K_4013 e8P_4013 e8G_4013 e8Ct_4013 e8Kt_4013 e8Q_4013 e8H_4013 := by
  decide +kernel
theorem e8ca_4013 : e8cert.CheckAt ⟨4013, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4013
def e8Ct_4014 : Fin 10 → Mat 10 := ![e8C_2495, e8C_2500, e8C_2494, e8C_4299, e8C_4628, e8C_5377, e8C_5378, e8C_5359, e8C_5365, e8C_4251]
def e8Kt_4014 : Fin 10 → Fin 10 → ℕ := ![e8K_2495, e8K_2500, e8K_2494, e8K_4299, e8K_4628, e8K_5377, e8K_5378, e8K_5359, e8K_5365, e8K_4251]
theorem e8ok_4014 : CheckData e8C_4014 e8K_4014 e8P_4014 e8G_4014 e8Ct_4014 e8Kt_4014 e8Q_4014 e8H_4014 := by
  decide +kernel
theorem e8ca_4014 : e8cert.CheckAt ⟨4014, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4014
def e8Ct_4015 : Fin 10 → Mat 10 := ![e8C_2633, e8C_2501, e8C_4628, e8C_2769, e8C_2494, e8C_4304, e8C_4730, e8C_4814, e8C_4833, e8C_4916]
def e8Kt_4015 : Fin 10 → Fin 10 → ℕ := ![e8K_2633, e8K_2501, e8K_4628, e8K_2769, e8K_2494, e8K_4304, e8K_4730, e8K_4814, e8K_4833, e8K_4916]
theorem e8ok_4015 : CheckData e8C_4015 e8K_4015 e8P_4015 e8G_4015 e8Ct_4015 e8Kt_4015 e8Q_4015 e8H_4015 := by
  decide +kernel
theorem e8ca_4015 : e8cert.CheckAt ⟨4015, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4015
def e8Ct_4016 : Fin 10 → Mat 10 := ![e8C_4020, e8C_4029, e8C_5377, e8C_3972, e8C_4304, e8C_2494, e8C_5379, e8C_4868, e8C_5366, e8C_4866]
def e8Kt_4016 : Fin 10 → Fin 10 → ℕ := ![e8K_4020, e8K_4029, e8K_5377, e8K_3972, e8K_4304, e8K_2494, e8K_5379, e8K_4868, e8K_5366, e8K_4866]
theorem e8ok_4016 : CheckData e8C_4016 e8K_4016 e8P_4016 e8G_4016 e8Ct_4016 e8Kt_4016 e8Q_4016 e8H_4016 := by
  decide +kernel
theorem e8ca_4016 : e8cert.CheckAt ⟨4016, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4016
def e8Ct_4017 : Fin 10 → Mat 10 := ![e8C_2497, e8C_2503, e8C_5380, e8C_3973, e8C_4730, e8C_5379, e8C_2494, e8C_4566, e8C_5367, e8C_5381]
def e8Kt_4017 : Fin 10 → Fin 10 → ℕ := ![e8K_2497, e8K_2503, e8K_5380, e8K_3973, e8K_4730, e8K_5379, e8K_2494, e8K_4566, e8K_5367, e8K_5381]
theorem e8ok_4017 : CheckData e8C_4017 e8K_4017 e8P_4017 e8G_4017 e8Ct_4017 e8Kt_4017 e8Q_4017 e8H_4017 := by
  decide +kernel
theorem e8ca_4017 : e8cert.CheckAt ⟨4017, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4017
def e8Ct_4018 : Fin 10 → Mat 10 := ![e8C_5382, e8C_3743, e8C_2496, e8C_4302, e8C_4933, e8C_2495, e8C_5383, e8C_5360, e8C_5368, e8C_4870]
def e8Kt_4018 : Fin 10 → Fin 10 → ℕ := ![e8K_5382, e8K_3743, e8K_2496, e8K_4302, e8K_4933, e8K_2495, e8K_5383, e8K_5360, e8K_5368, e8K_4870]
theorem e8ok_4018 : CheckData e8C_4018 e8K_4018 e8P_4018 e8G_4018 e8Ct_4018 e8Kt_4018 e8Q_4018 e8H_4018 := by
  decide +kernel
theorem e8ca_4018 : e8cert.CheckAt ⟨4018, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4018
def e8Ct_4019 : Fin 10 → Mat 10 := ![e8C_5378, e8C_2504, e8C_4022, e8C_4303, e8C_4157, e8C_5383, e8C_2495, e8C_5384, e8C_5369, e8C_5385]
def e8Kt_4019 : Fin 10 → Fin 10 → ℕ := ![e8K_5378, e8K_2504, e8K_4022, e8K_4303, e8K_4157, e8K_5383, e8K_2495, e8K_5384, e8K_5369, e8K_5385]
theorem e8ok_4019 : CheckData e8C_4019 e8K_4019 e8P_4019 e8G_4019 e8Ct_4019 e8Kt_4019 e8Q_4019 e8H_4019 := by
  decide +kernel
theorem e8ca_4019 : e8cert.CheckAt ⟨4019, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4019
def e8Ct_4020 : Fin 10 → Mat 10 := ![e8C_2496, e8C_5242, e8C_5382, e8C_3310, e8C_4463, e8C_4016, e8C_5386, e8C_4933, e8C_5370, e8C_4869]
def e8Kt_4020 : Fin 10 → Fin 10 → ℕ := ![e8K_2496, e8K_5242, e8K_5382, e8K_3310, e8K_4463, e8K_4016, e8K_5386, e8K_4933, e8K_5370, e8K_4869]
theorem e8ok_4020 : CheckData e8C_4020 e8K_4020 e8P_4020 e8G_4020 e8Ct_4020 e8Kt_4020 e8Q_4020 e8H_4020 := by
  decide +kernel
theorem e8ca_4020 : e8cert.CheckAt ⟨4020, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4020
def e8Ct_4021 : Fin 10 → Mat 10 := ![e8C_5386, e8C_3747, e8C_4871, e8C_3311, e8C_4872, e8C_2497, e8C_2496, e8C_4610, e8C_5371, e8C_4611]
def e8Kt_4021 : Fin 10 → Fin 10 → ℕ := ![e8K_5386, e8K_3747, e8K_4871, e8K_3311, e8K_4872, e8K_2497, e8K_2496, e8K_4610, e8K_5371, e8K_4611]
theorem e8ok_4021 : CheckData e8C_4021 e8K_4021 e8P_4021 e8G_4021 e8Ct_4021 e8Kt_4021 e8Q_4021 e8H_4021 := by
  decide +kernel
theorem e8ca_4021 : e8cert.CheckAt ⟨4021, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4021
def e8Ct_4022 : Fin 10 → Mat 10 := ![e8C_5380, e8C_2505, e8C_2497, e8C_4025, e8C_4158, e8C_4871, e8C_4019, e8C_4600, e8C_5372, e8C_5387]
def e8Kt_4022 : Fin 10 → Fin 10 → ℕ := ![e8K_5380, e8K_2505, e8K_2497, e8K_4025, e8K_4158, e8K_4871, e8K_4019, e8K_4600, e8K_5372, e8K_5387]
theorem e8ok_4022 : CheckData e8C_4022 e8K_4022 e8P_4022 e8G_4022 e8Ct_4022 e8Kt_4022 e8Q_4022 e8H_4022 := by
  decide +kernel
theorem e8ca_4022 : e8cert.CheckAt ⟨4022, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4022
def e8Ct_4023 : Fin 10 → Mat 10 := ![e8C_4566, e8C_2506, e8C_3057, e8C_2499, e8C_3335, e8C_4610, e8C_3994, e8C_2497, e8C_4919, e8C_4593]
def e8Kt_4023 : Fin 10 → Fin 10 → ℕ := ![e8K_4566, e8K_2506, e8K_3057, e8K_2499, e8K_3335, e8K_4610, e8K_3994, e8K_2497, e8K_4919, e8K_4593]
theorem e8ok_4023 : CheckData e8C_4023 e8K_4023 e8P_4023 e8G_4023 e8Ct_4023 e8Kt_4023 e8Q_4023 e8H_4023 := by
  decide +kernel
theorem e8ca_4023 : e8cert.CheckAt ⟨4023, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4023
def e8Ct_4024 : Fin 10 → Mat 10 := ![e8C_5381, e8C_3618, e8C_5388, e8C_3356, e8C_4159, e8C_4600, e8C_3354, e8C_4593, e8C_5373, e8C_2497]
def e8Kt_4024 : Fin 10 → Fin 10 → ℕ := ![e8K_5381, e8K_3618, e8K_5388, e8K_3356, e8K_4159, e8K_4600, e8K_3354, e8K_4593, e8K_5373, e8K_2497]
theorem e8ok_4024 : CheckData e8C_4024 e8K_4024 e8P_4024 e8G_4024 e8Ct_4024 e8Kt_4024 e8Q_4024 e8H_4024 := by
  decide +kernel
theorem e8ca_4024 : e8cert.CheckAt ⟨4024, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4024
def e8Ct_4025 : Fin 10 → Mat 10 := ![e8C_4881, e8C_2507, e8C_4022, e8C_2498, e8C_3280, e8C_3181, e8C_4303, e8C_3354, e8C_4556, e8C_5389]
def e8Kt_4025 : Fin 10 → Fin 10 → ℕ := ![e8K_4881, e8K_2507, e8K_4022, e8K_2498, e8K_3280, e8K_3181, e8K_4303, e8K_3354, e8K_4556, e8K_5389]
theorem e8ok_4025 : CheckData e8C_4025 e8K_4025 e8P_4025 e8G_4025 e8Ct_4025 e8Kt_4025 e8Q_4025 e8H_4025 := by
  decide +kernel
theorem e8ca_4025 : e8cert.CheckAt ⟨4025, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4025
def e8Ct_4026 : Fin 10 → Mat 10 := ![e8C_3731, e8C_5390, e8C_2502, e8C_3554, e8C_2916, e8C_2500, e8C_5093, e8C_5071, e8C_5085, e8C_2714]
def e8Kt_4026 : Fin 10 → Fin 10 → ℕ := ![e8K_3731, e8K_5390, e8K_2502, e8K_3554, e8K_2916, e8K_2500, e8K_5093, e8K_5071, e8K_5085, e8K_2714]
theorem e8ok_4026 : CheckData e8C_4026 e8K_4026 e8P_4026 e8G_4026 e8Ct_4026 e8Kt_4026 e8Q_4026 e8H_4026 := by
  decide +kernel
theorem e8ca_4026 : e8cert.CheckAt ⟨4026, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4026
def e8Ct_4027 : Fin 10 → Mat 10 := ![e8C_2504, e8C_5378, e8C_4031, e8C_4104, e8C_3459, e8C_5093, e8C_2500, e8C_4993, e8C_5013, e8C_4256]
def e8Kt_4027 : Fin 10 → Fin 10 → ℕ := ![e8K_2504, e8K_5378, e8K_4031, e8K_4104, e8K_3459, e8K_5093, e8K_2500, e8K_4993, e8K_5013, e8K_4256]
theorem e8ok_4027 : CheckData e8C_4027 e8K_4027 e8P_4027 e8G_4027 e8Ct_4027 e8Kt_4027 e8Q_4027 e8H_4027 := by
  decide +kernel
theorem e8ca_4027 : e8cert.CheckAt ⟨4027, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4027
def e8Ct_4028 : Fin 10 → Mat 10 := ![e8C_2636, e8C_4730, e8C_4391, e8C_3011, e8C_2503, e8C_2982, e8C_2501, e8C_4363, e8C_4380, e8C_4452]
def e8Kt_4028 : Fin 10 → Fin 10 → ℕ := ![e8K_2636, e8K_4730, e8K_4391, e8K_3011, e8K_2503, e8K_2982, e8K_2501, e8K_4363, e8K_4380, e8K_4452]
theorem e8ok_4028 : CheckData e8C_4028 e8K_4028 e8P_4028 e8G_4028 e8Ct_4028 e8Kt_4028 e8Q_4028 e8H_4028 := by
  decide +kernel
theorem e8ca_4028 : e8cert.CheckAt ⟨4028, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4028
def e8Ct_4029 : Fin 10 → Mat 10 := ![e8C_5242, e8C_2502, e8C_5390, e8C_3001, e8C_2981, e8C_4016, e8C_5391, e8C_4644, e8C_5374, e8C_4642]
def e8Kt_4029 : Fin 10 → Fin 10 → ℕ := ![e8K_5242, e8K_2502, e8K_5390, e8K_3001, e8K_2981, e8K_4016, e8K_5391, e8K_4644, e8K_5374, e8K_4642]
theorem e8ok_4029 : CheckData e8C_4029 e8K_4029 e8P_4029 e8G_4029 e8Ct_4029 e8Kt_4029 e8Q_4029 e8H_4029 := by
  decide +kernel
theorem e8ca_4029 : e8cert.CheckAt ⟨4029, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4029
def e8Ct_4030 : Fin 10 → Mat 10 := ![e8C_3734, e8C_5391, e8C_5392, e8C_3002, e8C_2982, e8C_2503, e8C_2502, e8C_4579, e8C_5375, e8C_5103]
def e8Kt_4030 : Fin 10 → Fin 10 → ℕ := ![e8K_3734, e8K_5391, e8K_5392, e8K_3002, e8K_2982, e8K_2503, e8K_2502, e8K_4579, e8K_5375, e8K_5103]
theorem e8ok_4030 : CheckData e8C_4030 e8K_4030 e8P_4030 e8G_4030 e8Ct_4030 e8Kt_4030 e8Q_4030 e8H_4030 := by
  decide +kernel
theorem e8ca_4030 : e8cert.CheckAt ⟨4030, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4030
def e8Ct_4031 : Fin 10 → Mat 10 := ![e8C_2505, e8C_5380, e8C_2503, e8C_4105, e8C_4391, e8C_5392, e8C_4027, e8C_4560, e8C_5376, e8C_5393]
def e8Kt_4031 : Fin 10 → Fin 10 → ℕ := ![e8K_2505, e8K_5380, e8K_2503, e8K_4105, e8K_4391, e8K_5392, e8K_4027, e8K_4560, e8K_5376, e8K_5393]
theorem e8ok_4031 : CheckData e8C_4031 e8K_4031 e8P_4031 e8G_4031 e8Ct_4031 e8Kt_4031 e8Q_4031 e8H_4031 := by
  decide +kernel
theorem e8ca_4031 : e8cert.CheckAt ⟨4031, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4031
def e8Ct_4032 : Fin 10 → Mat 10 := ![e8C_2506, e8C_4566, e8C_3029, e8C_3974, e8C_4363, e8C_4579, e8C_3998, e8C_2503, e8C_4988, e8C_4450]
def e8Kt_4032 : Fin 10 → Fin 10 → ℕ := ![e8K_2506, e8K_4566, e8K_3029, e8K_3974, e8K_4363, e8K_4579, e8K_3998, e8K_2503, e8K_4988, e8K_4450]
theorem e8ok_4032 : CheckData e8C_4032 e8K_4032 e8P_4032 e8G_4032 e8Ct_4032 e8Kt_4032 e8Q_4032 e8H_4032 := by
  decide +kernel
theorem e8ca_4032 : e8cert.CheckAt ⟨4032, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4032
def e8Ct_4033 : Fin 10 → Mat 10 := ![e8C_4993, e8C_5384, e8C_4034, e8C_4972, e8C_3429, e8C_5229, e8C_3999, e8C_2504, e8C_4985, e8C_4263]
def e8Kt_4033 : Fin 10 → Fin 10 → ℕ := ![e8K_4993, e8K_5384, e8K_4034, e8K_4972, e8K_3429, e8K_5229, e8K_3999, e8K_2504, e8K_4985, e8K_4263]
theorem e8ok_4033 : CheckData e8C_4033 e8K_4033 e8P_4033 e8G_4033 e8Ct_4033 e8Kt_4033 e8Q_4033 e8H_4033 := by
  decide +kernel
theorem e8ca_4033 : e8cert.CheckAt ⟨4033, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4033
def e8Ct_4034 : Fin 10 → Mat 10 := ![e8C_4560, e8C_4600, e8C_3054, e8C_3618, e8C_4160, e8C_3751, e8C_4033, e8C_2505, e8C_3466, e8C_4597]
def e8Kt_4034 : Fin 10 → Fin 10 → ℕ := ![e8K_4560, e8K_4600, e8K_3054, e8K_3618, e8K_4160, e8K_3751, e8K_4033, e8K_2505, e8K_3466, e8K_4597]
theorem e8ok_4034 : CheckData e8C_4034 e8K_4034 e8P_4034 e8G_4034 e8Ct_4034 e8Kt_4034 e8Q_4034 e8H_4034 := by
  decide +kernel
theorem e8ca_4034 : e8cert.CheckAt ⟨4034, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4034
def e8Ct_4035 : Fin 10 → Mat 10 := ![e8C_5393, e8C_5290, e8C_3616, e8C_2761, e8C_4161, e8C_5248, e8C_2719, e8C_4597, e8C_5270, e8C_2505]
def e8Kt_4035 : Fin 10 → Fin 10 → ℕ := ![e8K_5393, e8K_5290, e8K_3616, e8K_2761, e8K_4161, e8K_5248, e8K_2719, e8K_4597, e8K_5270, e8K_2505]
theorem e8ok_4035 : CheckData e8C_4035 e8K_4035 e8P_4035 e8G_4035 e8Ct_4035 e8Kt_4035 e8Q_4035 e8H_4035 := by
  decide +kernel
theorem e8ca_4035 : e8cert.CheckAt ⟨4035, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4035
def e8Ct_4036 : Fin 10 → Mat 10 := ![e8C_4988, e8C_4919, e8C_3467, e8C_2509, e8C_2902, e8C_5029, e8C_4001, e8C_3964, e8C_2506, e8C_3787]
def e8Kt_4036 : Fin 10 → Fin 10 → ℕ := ![e8K_4988, e8K_4919, e8K_3467, e8K_2509, e8K_2902, e8K_5029, e8K_4001, e8K_3964, e8K_2506, e8K_3787]
theorem e8ok_4036 : CheckData e8C_4036 e8K_4036 e8P_4036 e8G_4036 e8Ct_4036 e8Kt_4036 e8Q_4036 e8H_4036 := by
  decide +kernel
theorem e8ca_4036 : e8cert.CheckAt ⟨4036, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4036
def e8Ct_4037 : Fin 10 → Mat 10 := ![e8C_4118, e8C_4593, e8C_3054, e8C_2508, e8C_2910, e8C_3619, e8C_2617, e8C_3618, e8C_3815, e8C_3050]
def e8Kt_4037 : Fin 10 → Fin 10 → ℕ := ![e8K_4118, e8K_4593, e8K_3054, e8K_2508, e8K_2910, e8K_3619, e8K_2617, e8K_3618, e8K_3815, e8K_3050]
theorem e8ok_4037 : CheckData e8C_4037 e8K_4037 e8P_4037 e8G_4037 e8Ct_4037 e8Kt_4037 e8Q_4037 e8H_4037 := by
  decide +kernel
theorem e8ca_4037 : e8cert.CheckAt ⟨4037, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4037
def e8Ct_4038 : Fin 10 → Mat 10 := ![e8C_3593, e8C_2511, e8C_4706, e8C_2510, e8C_4067, e8C_3374, e8C_3976, e8C_3121, e8C_3592, e8C_4239]
def e8Kt_4038 : Fin 10 → Fin 10 → ℕ := ![e8K_3593, e8K_2511, e8K_4706, e8K_2510, e8K_4067, e8K_3374, e8K_3976, e8K_3121, e8K_3592, e8K_4239]
theorem e8ok_4038 : CheckData e8C_4038 e8K_4038 e8P_4038 e8G_4038 e8Ct_4038 e8Kt_4038 e8Q_4038 e8H_4038 := by
  decide +kernel
theorem e8ca_4038 : e8cert.CheckAt ⟨4038, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4038
def e8Ct_4039 : Fin 10 → Mat 10 := ![e8C_2513, e8C_4804, e8C_3477, e8C_2929, e8C_2887, e8C_5394, e8C_3978, e8C_4422, e8C_2515, e8C_3626]
def e8Kt_4039 : Fin 10 → Fin 10 → ℕ := ![e8K_2513, e8K_4804, e8K_3477, e8K_2929, e8K_2887, e8K_5394, e8K_3978, e8K_4422, e8K_2515, e8K_3626]
theorem e8ok_4039 : CheckData e8C_4039 e8K_4039 e8P_4039 e8G_4039 e8Ct_4039 e8Kt_4039 e8Q_4039 e8H_4039 := by
  decide +kernel
theorem e8ca_4039 : e8cert.CheckAt ⟨4039, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4039
def e8Ct_4040 : Fin 10 → Mat 10 := ![e8C_2514, e8C_2515, e8C_4616, e8C_3406, e8C_3238, e8C_4394, e8C_3979, e8C_4510, e8C_4804, e8C_4942]
def e8Kt_4040 : Fin 10 → Fin 10 → ℕ := ![e8K_2514, e8K_2515, e8K_4616, e8K_3406, e8K_3238, e8K_4394, e8K_3979, e8K_4510, e8K_4804, e8K_4942]
theorem e8ok_4040 : CheckData e8C_4040 e8K_4040 e8P_4040 e8G_4040 e8Ct_4040 e8Kt_4040 e8Q_4040 e8H_4040 := by
  decide +kernel
theorem e8ca_4040 : e8cert.CheckAt ⟨4040, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4040
def e8Ct_4041 : Fin 10 → Mat 10 := ![e8C_4395, e8C_3666, e8C_4784, e8C_3318, e8C_4423, e8C_2514, e8C_4160, e8C_3202, e8C_3774, e8C_2861]
def e8Kt_4041 : Fin 10 → Fin 10 → ℕ := ![e8K_4395, e8K_3666, e8K_4784, e8K_3318, e8K_4423, e8K_2514, e8K_4160, e8K_3202, e8K_3774, e8K_2861]
theorem e8ok_4041 : CheckData e8C_4041 e8K_4041 e8P_4041 e8G_4041 e8Ct_4041 e8Kt_4041 e8Q_4041 e8H_4041 := by
  decide +kernel
theorem e8ca_4041 : e8cert.CheckAt ⟨4041, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4041
def e8Ct_4042 : Fin 10 → Mat 10 := ![e8C_3661, e8C_5395, e8C_5033, e8C_3005, e8C_2988, e8C_2515, e8C_5105, e8C_5396, e8C_5394, e8C_3541]
def e8Kt_4042 : Fin 10 → Fin 10 → ℕ := ![e8K_3661, e8K_5395, e8K_5033, e8K_3005, e8K_2988, e8K_2515, e8K_5105, e8K_5396, e8K_5394, e8K_3541]
theorem e8ok_4042 : CheckData e8C_4042 e8K_4042 e8P_4042 e8G_4042 e8Ct_4042 e8Kt_4042 e8Q_4042 e8H_4042 := by
  decide +kernel
theorem e8ca_4042 : e8cert.CheckAt ⟨4042, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4042
def e8Ct_4043 : Fin 10 → Mat 10 := ![e8C_2516, e8C_4510, e8C_4388, e8C_2922, e8C_2831, e8C_5396, e8C_3985, e8C_2515, e8C_4359, e8C_4501]
def e8Kt_4043 : Fin 10 → Fin 10 → ℕ := ![e8K_2516, e8K_4510, e8K_4388, e8K_2922, e8K_2831, e8K_5396, e8K_3985, e8K_2515, e8K_4359, e8K_4501]
theorem e8ok_4043 : CheckData e8C_4043 e8K_4043 e8P_4043 e8G_4043 e8Ct_4043 e8Kt_4043 e8Q_4043 e8H_4043 := by
  decide +kernel
theorem e8ca_4043 : e8cert.CheckAt ⟨4043, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4043
def e8Ct_4044 : Fin 10 → Mat 10 := ![e8C_2517, e8C_4794, e8C_3463, e8C_2925, e8C_2877, e8C_5397, e8C_2607, e8C_3620, e8C_3612, e8C_3637]
def e8Kt_4044 : Fin 10 → Fin 10 → ℕ := ![e8K_2517, e8K_4794, e8K_3463, e8K_2925, e8K_2877, e8K_5397, e8K_2607, e8K_3620, e8K_3612, e8K_3637]
theorem e8ok_4044 : CheckData e8C_4044 e8K_4044 e8P_4044 e8G_4044 e8Ct_4044 e8Kt_4044 e8Q_4044 e8H_4044 := by
  decide +kernel
theorem e8ca_4044 : e8cert.CheckAt ⟨4044, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4044
def e8Ct_4045 : Fin 10 → Mat 10 := ![e8C_4811, e8C_2519, e8C_4810, e8C_2518, e8C_4845, e8C_4964, e8C_4073, e8C_4054, e8C_2520, e8C_4874]
def e8Kt_4045 : Fin 10 → Fin 10 → ℕ := ![e8K_4811, e8K_2519, e8K_4810, e8K_2518, e8K_4845, e8K_4964, e8K_4073, e8K_4054, e8K_2520, e8K_4874]
theorem e8ok_4045 : CheckData e8C_4045 e8K_4045 e8P_4045 e8G_4045 e8Ct_4045 e8Kt_4045 e8Q_4045 e8H_4045 := by
  decide +kernel
theorem e8ca_4045 : e8cert.CheckAt ⟨4045, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4045
def e8Ct_4046 : Fin 10 → Mat 10 := ![e8C_2519, e8C_4811, e8C_3482, e8C_2891, e8C_2943, e8C_4442, e8C_4074, e8C_4055, e8C_2522, e8C_3641]
def e8Kt_4046 : Fin 10 → Fin 10 → ℕ := ![e8K_2519, e8K_4811, e8K_3482, e8K_2891, e8K_2943, e8K_4442, e8K_4074, e8K_4055, e8K_2522, e8K_3641]
theorem e8ok_4046 : CheckData e8C_4046 e8K_4046 e8P_4046 e8G_4046 e8Ct_4046 e8Kt_4046 e8Q_4046 e8H_4046 := by
  decide +kernel
theorem e8ca_4046 : e8cert.CheckAt ⟨4046, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4046
def e8Ct_4047 : Fin 10 → Mat 10 := ![e8C_2520, e8C_2522, e8C_4609, e8C_2749, e8C_3874, e8C_4801, e8C_4075, e8C_2533, e8C_4811, e8C_4875]
def e8Kt_4047 : Fin 10 → Fin 10 → ℕ := ![e8K_2520, e8K_2522, e8K_4609, e8K_2749, e8K_3874, e8K_4801, e8K_4075, e8K_2533, e8K_4811, e8K_4875]
theorem e8ok_4047 : CheckData e8C_4047 e8K_4047 e8P_4047 e8G_4047 e8Ct_4047 e8Kt_4047 e8Q_4047 e8H_4047 := by
  decide +kernel
theorem e8ca_4047 : e8cert.CheckAt ⟨4047, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4047
def e8Ct_4048 : Fin 10 → Mat 10 := ![e8C_4609, e8C_2523, e8C_2520, e8C_2749, e8C_4846, e8C_5250, e8C_4076, e8C_2534, e8C_4810, e8C_3936]
def e8Kt_4048 : Fin 10 → Fin 10 → ℕ := ![e8K_4609, e8K_2523, e8K_2520, e8K_2749, e8K_4846, e8K_5250, e8K_4076, e8K_2534, e8K_4810, e8K_3936]
theorem e8ok_4048 : CheckData e8C_4048 e8K_4048 e8P_4048 e8G_4048 e8Ct_4048 e8Kt_4048 e8Q_4048 e8H_4048 := by
  decide +kernel
theorem e8ca_4048 : e8cert.CheckAt ⟨4048, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4048
def e8Ct_4049 : Fin 10 → Mat 10 := ![e8C_4801, e8C_2524, e8C_4971, e8C_2521, e8C_4844, e8C_2520, e8C_4077, e8C_4065, e8C_4961, e8C_5271]
def e8Kt_4049 : Fin 10 → Fin 10 → ℕ := ![e8K_4801, e8K_2524, e8K_4971, e8K_2521, e8K_4844, e8K_2520, e8K_4077, e8K_4065, e8K_4961, e8K_5271]
theorem e8ok_4049 : CheckData e8C_4049 e8K_4049 e8P_4049 e8G_4049 e8Ct_4049 e8Kt_4049 e8Q_4049 e8H_4049 := by
  decide +kernel
theorem e8ca_4049 : e8cert.CheckAt ⟨4049, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4049

theorem e8chunk80 : ∀ (i : ℕ) (h : i < 5739), 4000 ≤ i → i < 4050 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4000, e8ca_4001, e8ca_4002, e8ca_4003, e8ca_4004, e8ca_4005, e8ca_4006, e8ca_4007, e8ca_4008, e8ca_4009, e8ca_4010, e8ca_4011, e8ca_4012, e8ca_4013, e8ca_4014, e8ca_4015, e8ca_4016, e8ca_4017, e8ca_4018, e8ca_4019, e8ca_4020, e8ca_4021, e8ca_4022, e8ca_4023, e8ca_4024, e8ca_4025, e8ca_4026, e8ca_4027, e8ca_4028, e8ca_4029, e8ca_4030, e8ca_4031, e8ca_4032, e8ca_4033, e8ca_4034, e8ca_4035, e8ca_4036, e8ca_4037, e8ca_4038, e8ca_4039, e8ca_4040, e8ca_4041, e8ca_4042, e8ca_4043, e8ca_4044, e8ca_4045, e8ca_4046, e8ca_4047, e8ca_4048, e8ca_4049]

end QuiverMutation.COQ3
