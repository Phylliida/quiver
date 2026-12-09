import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3000–3049 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3000 : Fin 10 → Mat 10 := ![e8C_4490, e8C_4285, e8C_1877, e8C_4417, e8C_2993, e8C_2965, e8C_2995, e8C_4438, e8C_4497, e8C_2884]
def e8Kt_3000 : Fin 10 → Fin 10 → ℕ := ![e8K_4490, e8K_4285, e8K_1877, e8K_4417, e8K_2993, e8K_2965, e8K_2995, e8K_4438, e8K_4497, e8K_2884]
theorem e8ok_3000 : CheckData e8C_3000 e8K_3000 e8P_3000 e8G_3000 e8Ct_3000 e8Kt_3000 e8Q_3000 e8H_3000 := by
  decide +kernel
theorem e8ca_3000 : e8cert.CheckAt ⟨3000, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3000
def e8Ct_3001 : Fin 10 → Mat 10 := ![e8C_4029, e8C_1886, e8C_2690, e8C_3972, e8C_2744, e8C_3956, e8C_4522, e8C_4523, e8C_4524, e8C_4333]
def e8Kt_3001 : Fin 10 → Fin 10 → ℕ := ![e8K_4029, e8K_1886, e8K_2690, e8K_3972, e8K_2744, e8K_3956, e8K_4522, e8K_4523, e8K_4524, e8K_4333]
theorem e8ok_3001 : CheckData e8C_3001 e8K_3001 e8P_3001 e8G_3001 e8Ct_3001 e8Kt_3001 e8Q_3001 e8H_3001 := by
  decide +kernel
theorem e8ca_3001 : e8cert.CheckAt ⟨3001, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3001
def e8Ct_3002 : Fin 10 → Mat 10 := ![e8C_4030, e8C_4522, e8C_2962, e8C_2458, e8C_1887, e8C_3958, e8C_1886, e8C_4335, e8C_4339, e8C_2793]
def e8Kt_3002 : Fin 10 → Fin 10 → ℕ := ![e8K_4030, e8K_4522, e8K_2962, e8K_2458, e8K_1887, e8K_3958, e8K_1886, e8K_4335, e8K_4339, e8K_2793]
theorem e8ok_3002 : CheckData e8C_3002 e8K_3002 e8P_3002 e8G_3002 e8Ct_3002 e8Kt_3002 e8Q_3002 e8H_3002 := by
  decide +kernel
theorem e8ca_3002 : e8cert.CheckAt ⟨3002, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3002
def e8Ct_3003 : Fin 10 → Mat 10 := ![e8C_3997, e8C_4523, e8C_2958, e8C_2448, e8C_1888, e8C_2430, e8C_4347, e8C_1886, e8C_4351, e8C_2801]
def e8Kt_3003 : Fin 10 → Fin 10 → ℕ := ![e8K_3997, e8K_4523, e8K_2958, e8K_2448, e8K_1888, e8K_2430, e8K_4347, e8K_1886, e8K_4351, e8K_2801]
theorem e8ok_3003 : CheckData e8C_3003 e8K_3003 e8P_3003 e8G_3003 e8Ct_3003 e8Kt_3003 e8Q_3003 e8H_3003 := by
  decide +kernel
theorem e8ca_3003 : e8cert.CheckAt ⟨3003, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3003
def e8Ct_3004 : Fin 10 → Mat 10 := ![e8C_4010, e8C_4524, e8C_2961, e8C_2452, e8C_1889, e8C_2434, e8C_4339, e8C_4352, e8C_1886, e8C_2804]
def e8Kt_3004 : Fin 10 → Fin 10 → ℕ := ![e8K_4010, e8K_4524, e8K_2961, e8K_2452, e8K_1889, e8K_2434, e8K_4339, e8K_4352, e8K_1886, e8K_2804]
theorem e8ok_3004 : CheckData e8C_3004 e8K_3004 e8P_3004 e8G_3004 e8Ct_3004 e8Kt_3004 e8Q_3004 e8H_3004 := by
  decide +kernel
theorem e8ca_3004 : e8cert.CheckAt ⟨3004, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3004
def e8Ct_3005 : Fin 10 → Mat 10 := ![e8C_4042, e8C_4525, e8C_2965, e8C_2463, e8C_1890, e8C_2423, e8C_3958, e8C_4413, e8C_4417, e8C_2864]
def e8Kt_3005 : Fin 10 → Fin 10 → ℕ := ![e8K_4042, e8K_4525, e8K_2965, e8K_2463, e8K_1890, e8K_2423, e8K_3958, e8K_4413, e8K_4417, e8K_2864]
theorem e8ok_3005 : CheckData e8C_3005 e8K_3005 e8P_3005 e8G_3005 e8Ct_3005 e8Kt_3005 e8Q_3005 e8H_3005 := by
  decide +kernel
theorem e8ca_3005 : e8cert.CheckAt ⟨3005, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3005
def e8Ct_3006 : Fin 10 → Mat 10 := ![e8C_4448, e8C_4291, e8C_2985, e8C_2921, e8C_3013, e8C_4444, e8C_1896, e8C_4369, e8C_4434, e8C_4470]
def e8Kt_3006 : Fin 10 → Fin 10 → ℕ := ![e8K_4448, e8K_4291, e8K_2985, e8K_2921, e8K_3013, e8K_4444, e8K_1896, e8K_4369, e8K_4434, e8K_4470]
theorem e8ok_3006 : CheckData e8C_3006 e8K_3006 e8P_3006 e8G_3006 e8Ct_3006 e8Kt_3006 e8Q_3006 e8H_3006 := by
  decide +kernel
theorem e8ca_3006 : e8cert.CheckAt ⟨3006, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3006
def e8Ct_3007 : Fin 10 → Mat 10 := ![e8C_4055, e8C_4294, e8C_2958, e8C_2448, e8C_3996, e8C_1897, e8C_4424, e8C_1900, e8C_4442, e8C_3909]
def e8Kt_3007 : Fin 10 → Fin 10 → ℕ := ![e8K_4055, e8K_4294, e8K_2958, e8K_2448, e8K_3996, e8K_1897, e8K_4424, e8K_1900, e8K_4442, e8K_3909]
theorem e8ok_3007 : CheckData e8C_3007 e8K_3007 e8P_3007 e8G_3007 e8Ct_3007 e8Kt_3007 e8Q_3007 e8H_3007 := by
  decide +kernel
theorem e8ca_3007 : e8cert.CheckAt ⟨3007, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3007
def e8Ct_3008 : Fin 10 → Mat 10 := ![e8C_4080, e8C_4296, e8C_2961, e8C_2452, e8C_4009, e8C_1898, e8C_4378, e8C_4448, e8C_1900, e8C_3913]
def e8Kt_3008 : Fin 10 → Fin 10 → ℕ := ![e8K_4080, e8K_4296, e8K_2961, e8K_2452, e8K_4009, e8K_1898, e8K_4378, e8K_4448, e8K_1900, e8K_3913]
theorem e8ok_3008 : CheckData e8C_3008 e8K_3008 e8P_3008 e8G_3008 e8Ct_3008 e8Kt_3008 e8Q_3008 e8H_3008 := by
  decide +kernel
theorem e8ca_3008 : e8cert.CheckAt ⟨3008, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3008
def e8Ct_3009 : Fin 10 → Mat 10 := ![e8C_1900, e8C_4298, e8C_2948, e8C_2457, e8C_3498, e8C_1899, e8C_2571, e8C_4055, e8C_4080, e8C_3705]
def e8Kt_3009 : Fin 10 → Fin 10 → ℕ := ![e8K_1900, e8K_4298, e8K_2948, e8K_2457, e8K_3498, e8K_1899, e8K_2571, e8K_4055, e8K_4080, e8K_3705]
theorem e8ok_3009 : CheckData e8C_3009 e8K_3009 e8P_3009 e8G_3009 e8Ct_3009 e8Kt_3009 e8Q_3009 e8H_3009 := by
  decide +kernel
theorem e8ca_3009 : e8cert.CheckAt ⟨3009, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3009
def e8Ct_3010 : Fin 10 → Mat 10 := ![e8C_2916, e8C_4526, e8C_2948, e8C_2431, e8C_3498, e8C_3554, e8C_2432, e8C_3938, e8C_3947, e8C_1899]
def e8Kt_3010 : Fin 10 → Fin 10 → ℕ := ![e8K_2916, e8K_4526, e8K_2948, e8K_2431, e8K_3498, e8K_3554, e8K_2432, e8K_3938, e8K_3947, e8K_1899]
theorem e8ok_3010 : CheckData e8C_3010 e8K_3010 e8P_3010 e8G_3010 e8Ct_3010 e8Kt_3010 e8Q_3010 e8H_3010 := by
  decide +kernel
theorem e8ca_3010 : e8cert.CheckAt ⟨3010, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3010
def e8Ct_3011 : Fin 10 → Mat 10 := ![e8C_4103, e8C_4301, e8C_2962, e8C_2458, e8C_4028, e8C_1901, e8C_1900, e8C_4361, e8C_4378, e8C_4527]
def e8Kt_3011 : Fin 10 → Fin 10 → ℕ := ![e8K_4103, e8K_4301, e8K_2962, e8K_2458, e8K_4028, e8K_1901, e8K_1900, e8K_4361, e8K_4378, e8K_4527]
theorem e8ok_3011 : CheckData e8C_3011 e8K_3011 e8P_3011 e8G_3011 e8Ct_3011 e8Kt_3011 e8Q_3011 e8H_3011 := by
  decide +kernel
theorem e8ca_3011 : e8cert.CheckAt ⟨3011, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3011
def e8Ct_3012 : Fin 10 → Mat 10 := ![e8C_4352, e8C_4528, e8C_2985, e8C_2921, e8C_2802, e8C_4529, e8C_2918, e8C_4337, e8C_4349, e8C_1901]
def e8Kt_3012 : Fin 10 → Fin 10 → ℕ := ![e8K_4352, e8K_4528, e8K_2985, e8K_2921, e8K_2802, e8K_4529, e8K_2918, e8K_4337, e8K_4349, e8K_1901]
theorem e8ok_3012 : CheckData e8C_3012 e8K_3012 e8P_3012 e8G_3012 e8Ct_3012 e8Kt_3012 e8Q_3012 e8H_3012 := by
  decide +kernel
theorem e8ca_3012 : e8cert.CheckAt ⟨3012, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3012
def e8Ct_3013 : Fin 10 → Mat 10 := ![e8C_2548, e8C_4308, e8C_2945, e8C_2550, e8C_4153, e8C_3006, e8C_1902, e8C_4094, e8C_4050, e8C_4143]
def e8Kt_3013 : Fin 10 → Fin 10 → ℕ := ![e8K_2548, e8K_4308, e8K_2945, e8K_2550, e8K_4153, e8K_3006, e8K_1902, e8K_4094, e8K_4050, e8K_4143]
theorem e8ok_3013 : CheckData e8C_3013 e8K_3013 e8P_3013 e8G_3013 e8Ct_3013 e8Kt_3013 e8Q_3013 e8H_3013 := by
  decide +kernel
theorem e8ca_3013 : e8cert.CheckAt ⟨3013, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3013
def e8Ct_3014 : Fin 10 → Mat 10 := ![e8C_4530, e8C_2304, e8C_1908, e8C_3179, e8C_3038, e8C_3018, e8C_1903, e8C_4117, e8C_4531, e8C_4532]
def e8Kt_3014 : Fin 10 → Fin 10 → ℕ := ![e8K_4530, e8K_2304, e8K_1908, e8K_3179, e8K_3038, e8K_3018, e8K_1903, e8K_4117, e8K_4531, e8K_4532]
theorem e8ok_3014 : CheckData e8C_3014 e8K_3014 e8P_3014 e8G_3014 e8Ct_3014 e8Kt_3014 e8Q_3014 e8H_3014 := by
  decide +kernel
theorem e8ca_3014 : e8cert.CheckAt ⟨3014, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3014
def e8Ct_3015 : Fin 10 → Mat 10 := ![e8C_4311, e8C_2284, e8C_1909, e8C_3166, e8C_3034, e8C_1905, e8C_4533, e8C_1903, e8C_4534, e8C_4535]
def e8Kt_3015 : Fin 10 → Fin 10 → ℕ := ![e8K_4311, e8K_2284, e8K_1909, e8K_3166, e8K_3034, e8K_1905, e8K_4533, e8K_1903, e8K_4534, e8K_4535]
theorem e8ok_3015 : CheckData e8C_3015 e8K_3015 e8P_3015 e8G_3015 e8Ct_3015 e8Kt_3015 e8Q_3015 e8H_3015 := by
  decide +kernel
theorem e8ca_3015 : e8cert.CheckAt ⟨3015, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3015
def e8Ct_3016 : Fin 10 → Mat 10 := ![e8C_4312, e8C_2294, e8C_1910, e8C_3173, e8C_3036, e8C_1906, e8C_4531, e8C_4536, e8C_1903, e8C_4537]
def e8Kt_3016 : Fin 10 → Fin 10 → ℕ := ![e8K_4312, e8K_2294, e8K_1910, e8K_3173, e8K_3036, e8K_1906, e8K_4531, e8K_4536, e8K_1903, e8K_4537]
theorem e8ok_3016 : CheckData e8C_3016 e8K_3016 e8P_3016 e8G_3016 e8Ct_3016 e8Kt_3016 e8Q_3016 e8H_3016 := by
  decide +kernel
theorem e8ca_3016 : e8cert.CheckAt ⟨3016, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3016
def e8Ct_3017 : Fin 10 → Mat 10 := ![e8C_4313, e8C_2303, e8C_3037, e8C_3177, e8C_3093, e8C_1952, e8C_4538, e8C_4535, e8C_4537, e8C_1903]
def e8Kt_3017 : Fin 10 → Fin 10 → ℕ := ![e8K_4313, e8K_2303, e8K_3037, e8K_3177, e8K_3093, e8K_1952, e8K_4538, e8K_4535, e8K_4537, e8K_1903]
theorem e8ok_3017 : CheckData e8C_3017 e8K_3017 e8P_3017 e8G_3017 e8Ct_3017 e8Kt_3017 e8Q_3017 e8H_3017 := by
  decide +kernel
theorem e8ca_3017 : e8cert.CheckAt ⟨3017, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3017
def e8Ct_3018 : Fin 10 → Mat 10 := ![e8C_4323, e8C_2268, e8C_1912, e8C_3154, e8C_3042, e8C_1904, e8C_3014, e8C_4336, e8C_4539, e8C_4540]
def e8Kt_3018 : Fin 10 → Fin 10 → ℕ := ![e8K_4323, e8K_2268, e8K_1912, e8K_3154, e8K_3042, e8K_1904, e8K_3014, e8K_4336, e8K_4539, e8K_4540]
theorem e8ok_3018 : CheckData e8C_3018 e8K_3018 e8P_3018 e8G_3018 e8Ct_3018 e8Kt_3018 e8Q_3018 e8H_3018 := by
  decide +kernel
theorem e8ca_3018 : e8cert.CheckAt ⟨3018, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3018
def e8Ct_3019 : Fin 10 → Mat 10 := ![e8C_2782, e8C_2260, e8C_1913, e8C_3149, e8C_1913, e8C_4541, e8C_3021, e8C_1904, e8C_4542, e8C_3100]
def e8Kt_3019 : Fin 10 → Fin 10 → ℕ := ![e8K_2782, e8K_2260, e8K_1913, e8K_3149, e8K_1913, e8K_4541, e8K_3021, e8K_1904, e8K_4542, e8K_3100]
theorem e8ok_3019 : CheckData e8C_3019 e8K_3019 e8P_3019 e8G_3019 e8Ct_3019 e8Kt_3019 e8Q_3019 e8H_3019 := by
  decide +kernel
theorem e8ca_3019 : e8cert.CheckAt ⟨3019, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3019
def e8Ct_3020 : Fin 10 → Mat 10 := ![e8C_2783, e8C_2264, e8C_1914, e8C_3152, e8C_1914, e8C_4539, e8C_1906, e8C_4543, e8C_1904, e8C_3102]
def e8Kt_3020 : Fin 10 → Fin 10 → ℕ := ![e8K_2783, e8K_2264, e8K_1914, e8K_3152, e8K_1914, e8K_4539, e8K_1906, e8K_4543, e8K_1904, e8K_3102]
theorem e8ok_3020 : CheckData e8C_3020 e8K_3020 e8P_3020 e8G_3020 e8Ct_3020 e8Kt_3020 e8Q_3020 e8H_3020 := by
  decide +kernel
theorem e8ca_3020 : e8cert.CheckAt ⟨3020, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3020
def e8Ct_3021 : Fin 10 → Mat 10 := ![e8C_2784, e8C_2276, e8C_1915, e8C_3161, e8C_1915, e8C_4544, e8C_1905, e8C_3019, e8C_4545, e8C_3107]
def e8Kt_3021 : Fin 10 → Fin 10 → ℕ := ![e8K_2784, e8K_2276, e8K_1915, e8K_3161, e8K_1915, e8K_4544, e8K_1905, e8K_3019, e8K_4545, e8K_3107]
theorem e8ok_3021 : CheckData e8C_3021 e8K_3021 e8P_3021 e8G_3021 e8Ct_3021 e8Kt_3021 e8Q_3021 e8H_3021 := by
  decide +kernel
theorem e8ca_3021 : e8cert.CheckAt ⟨3021, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3021
def e8Ct_3022 : Fin 10 → Mat 10 := ![e8C_2785, e8C_2280, e8C_1916, e8C_3164, e8C_1916, e8C_4534, e8C_4546, e8C_3023, e8C_1905, e8C_3109]
def e8Kt_3022 : Fin 10 → Fin 10 → ℕ := ![e8K_2785, e8K_2280, e8K_1916, e8K_3164, e8K_1916, e8K_4534, e8K_4546, e8K_3023, e8K_1905, e8K_3109]
theorem e8ok_3022 : CheckData e8C_3022 e8K_3022 e8P_3022 e8G_3022 e8Ct_3022 e8Kt_3022 e8Q_3022 e8H_3022 := by
  decide +kernel
theorem e8ca_3022 : e8cert.CheckAt ⟨3022, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3022
def e8Ct_3023 : Fin 10 → Mat 10 := ![e8C_2786, e8C_2290, e8C_1917, e8C_3171, e8C_1917, e8C_4536, e8C_4547, e8C_1906, e8C_3022, e8C_3113]
def e8Kt_3023 : Fin 10 → Fin 10 → ℕ := ![e8K_2786, e8K_2290, e8K_1917, e8K_3171, e8K_1917, e8K_4536, e8K_4547, e8K_1906, e8K_3022, e8K_3113]
theorem e8ok_3023 : CheckData e8C_3023 e8K_3023 e8P_3023 e8G_3023 e8Ct_3023 e8Kt_3023 e8Q_3023 e8H_3023 := by
  decide +kernel
theorem e8ca_3023 : e8cert.CheckAt ⟨3023, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3023
def e8Ct_3024 : Fin 10 → Mat 10 := ![e8C_3028, e8C_2133, e8C_4310, e8C_3183, e8C_1988, e8C_1938, e8C_1907, e8C_4548, e8C_4549, e8C_3273]
def e8Kt_3024 : Fin 10 → Fin 10 → ℕ := ![e8K_3028, e8K_2133, e8K_4310, e8K_3183, e8K_1988, e8K_1938, e8K_1907, e8K_4548, e8K_4549, e8K_3273]
theorem e8ok_3024 : CheckData e8C_3024 e8K_3024 e8P_3024 e8G_3024 e8Ct_3024 e8Kt_3024 e8Q_3024 e8H_3024 := by
  decide +kernel
theorem e8ca_3024 : e8cert.CheckAt ⟨3024, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3024
def e8Ct_3025 : Fin 10 → Mat 10 := ![e8C_1909, e8C_2134, e8C_4311, e8C_3168, e8C_1989, e8C_1939, e8C_4550, e8C_1907, e8C_4551, e8C_4552]
def e8Kt_3025 : Fin 10 → Fin 10 → ℕ := ![e8K_1909, e8K_2134, e8K_4311, e8K_3168, e8K_1989, e8K_1939, e8K_4550, e8K_1907, e8K_4551, e8K_4552]
theorem e8ok_3025 : CheckData e8C_3025 e8K_3025 e8P_3025 e8G_3025 e8Ct_3025 e8Kt_3025 e8Q_3025 e8H_3025 := by
  decide +kernel
theorem e8ca_3025 : e8cert.CheckAt ⟨3025, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3025
def e8Ct_3026 : Fin 10 → Mat 10 := ![e8C_1910, e8C_2135, e8C_4312, e8C_3175, e8C_1990, e8C_1940, e8C_4549, e8C_4553, e8C_1907, e8C_4554]
def e8Kt_3026 : Fin 10 → Fin 10 → ℕ := ![e8K_1910, e8K_2135, e8K_4312, e8K_3175, e8K_1990, e8K_1940, e8K_4549, e8K_4553, e8K_1907, e8K_4554]
theorem e8ok_3026 : CheckData e8C_3026 e8K_3026 e8P_3026 e8G_3026 e8Ct_3026 e8Kt_3026 e8Q_3026 e8H_3026 := by
  decide +kernel
theorem e8ca_3026 : e8cert.CheckAt ⟨3026, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3026
def e8Ct_3027 : Fin 10 → Mat 10 := ![e8C_1911, e8C_3417, e8C_4555, e8C_3181, e8C_1991, e8C_3093, e8C_4556, e8C_4552, e8C_4554, e8C_1907]
def e8Kt_3027 : Fin 10 → Fin 10 → ℕ := ![e8K_1911, e8K_3417, e8K_4555, e8K_3181, e8K_1991, e8K_3093, e8K_4556, e8K_4552, e8K_4554, e8K_1907]
theorem e8ok_3027 : CheckData e8C_3027 e8K_3027 e8P_3027 e8G_3027 e8Ct_3027 e8Kt_3027 e8Q_3027 e8H_3027 := by
  decide +kernel
theorem e8ca_3027 : e8cert.CheckAt ⟨3027, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3027
def e8Ct_3028 : Fin 10 → Mat 10 := ![e8C_1908, e8C_2137, e8C_4530, e8C_3185, e8C_3053, e8C_3039, e8C_3024, e8C_4557, e8C_4558, e8C_3933]
def e8Kt_3028 : Fin 10 → Fin 10 → ℕ := ![e8K_1908, e8K_2137, e8K_4530, e8K_3185, e8K_3053, e8K_3039, e8K_3024, e8K_4557, e8K_4558, e8K_3933]
theorem e8ok_3028 : CheckData e8C_3028 e8K_3028 e8P_3028 e8G_3028 e8Ct_3028 e8Kt_3028 e8Q_3028 e8H_3028 := by
  decide +kernel
theorem e8ca_3028 : e8cert.CheckAt ⟨3028, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3028
def e8Ct_3029 : Fin 10 → Mat 10 := ![e8C_4559, e8C_2138, e8C_4117, e8C_3186, e8C_3054, e8C_3040, e8C_3032, e8C_1908, e8C_4560, e8C_4032]
def e8Kt_3029 : Fin 10 → Fin 10 → ℕ := ![e8K_4559, e8K_2138, e8K_4117, e8K_3186, e8K_3054, e8K_3040, e8K_3032, e8K_1908, e8K_4560, e8K_4032]
theorem e8ok_3029 : CheckData e8C_3029 e8K_3029 e8P_3029 e8G_3029 e8Ct_3029 e8Kt_3029 e8Q_3029 e8H_3029 := by
  decide +kernel
theorem e8ca_3029 : e8cert.CheckAt ⟨3029, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3029
def e8Ct_3030 : Fin 10 → Mat 10 := ![e8C_4558, e8C_2139, e8C_4531, e8C_3176, e8C_3055, e8C_3041, e8C_1910, e8C_4561, e8C_1908, e8C_4562]
def e8Kt_3030 : Fin 10 → Fin 10 → ℕ := ![e8K_4558, e8K_2139, e8K_4531, e8K_3176, e8K_3055, e8K_3041, e8K_1910, e8K_4561, e8K_1908, e8K_4562]
theorem e8ok_3030 : CheckData e8C_3030 e8K_3030 e8P_3030 e8G_3030 e8Ct_3030 e8Kt_3030 e8Q_3030 e8H_3030 := by
  decide +kernel
theorem e8ca_3030 : e8cert.CheckAt ⟨3030, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3030
def e8Ct_3031 : Fin 10 → Mat 10 := ![e8C_3933, e8C_3427, e8C_4563, e8C_3184, e8C_3056, e8C_3042, e8C_3038, e8C_4450, e8C_4562, e8C_1908]
def e8Kt_3031 : Fin 10 → Fin 10 → ℕ := ![e8K_3933, e8K_3427, e8K_4563, e8K_3184, e8K_3056, e8K_3042, e8K_3038, e8K_4450, e8K_4562, e8K_1908]
theorem e8ok_3031 : CheckData e8C_3031 e8K_3031 e8P_3031 e8G_3031 e8Ct_3031 e8Kt_3031 e8Q_3031 e8H_3031 := by
  decide +kernel
theorem e8ca_3031 : e8cert.CheckAt ⟨3031, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3031
def e8Ct_3032 : Fin 10 → Mat 10 := ![e8C_4564, e8C_2141, e8C_4533, e8C_3169, e8C_3057, e8C_3046, e8C_1909, e8C_3029, e8C_4565, e8C_4566]
def e8Kt_3032 : Fin 10 → Fin 10 → ℕ := ![e8K_4564, e8K_2141, e8K_4533, e8K_3169, e8K_3057, e8K_3046, e8K_1909, e8K_3029, e8K_4565, e8K_4566]
theorem e8ok_3032 : CheckData e8C_3032 e8K_3032 e8P_3032 e8G_3032 e8Ct_3032 e8Kt_3032 e8Q_3032 e8H_3032 := by
  decide +kernel
theorem e8ca_3032 : e8cert.CheckAt ⟨3032, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3032
def e8Ct_3033 : Fin 10 → Mat 10 := ![e8C_4551, e8C_2142, e8C_4534, e8C_3165, e8C_3058, e8C_1916, e8C_4567, e8C_3035, e8C_1909, e8C_4568]
def e8Kt_3033 : Fin 10 → Fin 10 → ℕ := ![e8K_4551, e8K_2142, e8K_4534, e8K_3165, e8K_3058, e8K_1916, e8K_4567, e8K_3035, e8K_1909, e8K_4568]
theorem e8ok_3033 : CheckData e8C_3033 e8K_3033 e8P_3033 e8G_3033 e8Ct_3033 e8Kt_3033 e8Q_3033 e8H_3033 := by
  decide +kernel
theorem e8ca_3033 : e8cert.CheckAt ⟨3033, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3033
def e8Ct_3034 : Fin 10 → Mat 10 := ![e8C_4552, e8C_3434, e8C_4569, e8C_3167, e8C_3051, e8C_3015, e8C_4570, e8C_1911, e8C_4568, e8C_1909]
def e8Kt_3034 : Fin 10 → Fin 10 → ℕ := ![e8K_4552, e8K_3434, e8K_4569, e8K_3167, e8K_3051, e8K_3015, e8K_4570, e8K_1911, e8K_4568, e8K_1909]
theorem e8ok_3034 : CheckData e8C_3034 e8K_3034 e8P_3034 e8G_3034 e8Ct_3034 e8Kt_3034 e8Q_3034 e8H_3034 := by
  decide +kernel
theorem e8ca_3034 : e8cert.CheckAt ⟨3034, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3034
def e8Ct_3035 : Fin 10 → Mat 10 := ![e8C_4553, e8C_2144, e8C_4536, e8C_3172, e8C_3059, e8C_1917, e8C_4571, e8C_1910, e8C_3033, e8C_4572]
def e8Kt_3035 : Fin 10 → Fin 10 → ℕ := ![e8K_4553, e8K_2144, e8K_4536, e8K_3172, e8K_3059, e8K_1917, e8K_4571, e8K_1910, e8K_3033, e8K_4572]
theorem e8ok_3035 : CheckData e8C_3035 e8K_3035 e8P_3035 e8G_3035 e8Ct_3035 e8Kt_3035 e8Q_3035 e8H_3035 := by
  decide +kernel
theorem e8ca_3035 : e8cert.CheckAt ⟨3035, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3035
def e8Ct_3036 : Fin 10 → Mat 10 := ![e8C_4554, e8C_3438, e8C_4573, e8C_3174, e8C_3052, e8C_3016, e8C_4574, e8C_4572, e8C_1911, e8C_1910]
def e8Kt_3036 : Fin 10 → Fin 10 → ℕ := ![e8K_4554, e8K_3438, e8K_4573, e8K_3174, e8K_3052, e8K_3016, e8K_4574, e8K_4572, e8K_1911, e8K_1910]
theorem e8ok_3036 : CheckData e8C_3036 e8K_3036 e8P_3036 e8G_3036 e8Ct_3036 e8Kt_3036 e8Q_3036 e8H_3036 := by
  decide +kernel
theorem e8ca_3036 : e8cert.CheckAt ⟨3036, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3036
def e8Ct_3037 : Fin 10 → Mat 10 := ![e8C_4555, e8C_3440, e8C_1911, e8C_3180, e8C_3136, e8C_3117, e8C_4455, e8C_4569, e8C_4573, e8C_3017]
def e8Kt_3037 : Fin 10 → Fin 10 → ℕ := ![e8K_4555, e8K_3440, e8K_1911, e8K_3180, e8K_3136, e8K_3117, e8K_4455, e8K_4569, e8K_4573, e8K_3017]
theorem e8ok_3037 : CheckData e8C_3037 e8K_3037 e8P_3037 e8G_3037 e8Ct_3037 e8Kt_3037 e8Q_3037 e8H_3037 := by
  decide +kernel
theorem e8ca_3037 : e8cert.CheckAt ⟨3037, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3037
def e8Ct_3038 : Fin 10 → Mat 10 := ![e8C_3932, e8C_3831, e8C_4455, e8C_3182, e8C_3050, e8C_3014, e8C_1911, e8C_4118, e8C_4574, e8C_3031]
def e8Kt_3038 : Fin 10 → Fin 10 → ℕ := ![e8K_3932, e8K_3831, e8K_4455, e8K_3182, e8K_3050, e8K_3014, e8K_1911, e8K_4118, e8K_4574, e8K_3031]
theorem e8ok_3038 : CheckData e8C_3038 e8K_3038 e8P_3038 e8G_3038 e8Ct_3038 e8Kt_3038 e8Q_3038 e8H_3038 := by
  decide +kernel
theorem e8ca_3038 : e8cert.CheckAt ⟨3038, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3038
def e8Ct_3039 : Fin 10 → Mat 10 := ![e8C_1912, e8C_2148, e8C_4323, e8C_3156, e8C_2013, e8C_1942, e8C_3028, e8C_4575, e8C_4576, e8C_4419]
def e8Kt_3039 : Fin 10 → Fin 10 → ℕ := ![e8K_1912, e8K_2148, e8K_4323, e8K_3156, e8K_2013, e8K_1942, e8K_3028, e8K_4575, e8K_4576, e8K_4419]
theorem e8ok_3039 : CheckData e8C_3039 e8K_3039 e8P_3039 e8G_3039 e8Ct_3039 e8Kt_3039 e8Q_3039 e8H_3039 := by
  decide +kernel
theorem e8ca_3039 : e8cert.CheckAt ⟨3039, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3039
def e8Ct_3040 : Fin 10 → Mat 10 := ![e8C_4577, e8C_2149, e8C_4336, e8C_3157, e8C_3071, e8C_3043, e8C_3029, e8C_1912, e8C_4578, e8C_4579]
def e8Kt_3040 : Fin 10 → Fin 10 → ℕ := ![e8K_4577, e8K_2149, e8K_4336, e8K_3157, e8K_3071, e8K_3043, e8K_3029, e8K_1912, e8K_4578, e8K_4579]
theorem e8ok_3040 : CheckData e8C_3040 e8K_3040 e8P_3040 e8G_3040 e8Ct_3040 e8Kt_3040 e8Q_3040 e8H_3040 := by
  decide +kernel
theorem e8ca_3040 : e8cert.CheckAt ⟨3040, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3040
def e8Ct_3041 : Fin 10 → Mat 10 := ![e8C_4576, e8C_2150, e8C_4539, e8C_3153, e8C_3072, e8C_1914, e8C_3030, e8C_4580, e8C_1912, e8C_4581]
def e8Kt_3041 : Fin 10 → Fin 10 → ℕ := ![e8K_4576, e8K_2150, e8K_4539, e8K_3153, e8K_3072, e8K_1914, e8K_3030, e8K_4580, e8K_1912, e8K_4581]
theorem e8ok_3041 : CheckData e8C_3041 e8K_3041 e8P_3041 e8G_3041 e8Ct_3041 e8Kt_3041 e8Q_3041 e8H_3041 := by
  decide +kernel
theorem e8ca_3041 : e8cert.CheckAt ⟨3041, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3041
def e8Ct_3042 : Fin 10 → Mat 10 := ![e8C_4419, e8C_3452, e8C_4582, e8C_3155, e8C_3070, e8C_3018, e8C_3031, e8C_4355, e8C_4581, e8C_1912]
def e8Kt_3042 : Fin 10 → Fin 10 → ℕ := ![e8K_4419, e8K_3452, e8K_4582, e8K_3155, e8K_3070, e8K_3018, e8K_3031, e8K_4355, e8K_4581, e8K_1912]
theorem e8ok_3042 : CheckData e8C_3042 e8K_3042 e8P_3042 e8G_3042 e8Ct_3042 e8Kt_3042 e8Q_3042 e8H_3042 := by
  decide +kernel
theorem e8ca_3042 : e8cert.CheckAt ⟨3042, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3042
def e8Ct_3043 : Fin 10 → Mat 10 := ![e8C_4583, e8C_2152, e8C_4541, e8C_3150, e8C_3076, e8C_1913, e8C_3046, e8C_3040, e8C_4584, e8C_4585]
def e8Kt_3043 : Fin 10 → Fin 10 → ℕ := ![e8K_4583, e8K_2152, e8K_4541, e8K_3150, e8K_3076, e8K_1913, e8K_3046, e8K_3040, e8K_4584, e8K_4585]
theorem e8ok_3043 : CheckData e8C_3043 e8K_3043 e8P_3043 e8G_3043 e8Ct_3043 e8Kt_3043 e8Q_3043 e8H_3043 := by
  decide +kernel
theorem e8ca_3043 : e8cert.CheckAt ⟨3043, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3043
def e8Ct_3044 : Fin 10 → Mat 10 := ![e8C_3099, e8C_2153, e8C_4542, e8C_3148, e8C_1932, e8C_4586, e8C_3047, e8C_3045, e8C_1913, e8C_4542]
def e8Kt_3044 : Fin 10 → Fin 10 → ℕ := ![e8K_3099, e8K_2153, e8K_4542, e8K_3148, e8K_1932, e8K_4586, e8K_3047, e8K_3045, e8K_1913, e8K_4542]
theorem e8ok_3044 : CheckData e8C_3044 e8K_3044 e8P_3044 e8G_3044 e8Ct_3044 e8Kt_3044 e8Q_3044 e8H_3044 := by
  decide +kernel
theorem e8ca_3044 : e8cert.CheckAt ⟨3044, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3044
def e8Ct_3045 : Fin 10 → Mat 10 := ![e8C_3101, e8C_2154, e8C_4543, e8C_3151, e8C_1933, e8C_4587, e8C_3049, e8C_1914, e8C_3044, e8C_4543]
def e8Kt_3045 : Fin 10 → Fin 10 → ℕ := ![e8K_3101, e8K_2154, e8K_4543, e8K_3151, e8K_1933, e8K_4587, e8K_3049, e8K_1914, e8K_3044, e8K_4543]
theorem e8ok_3045 : CheckData e8C_3045 e8K_3045 e8P_3045 e8G_3045 e8Ct_3045 e8Kt_3045 e8Q_3045 e8H_3045 := by
  decide +kernel
theorem e8ca_3045 : e8cert.CheckAt ⟨3045, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3045
def e8Ct_3046 : Fin 10 → Mat 10 := ![e8C_4157, e8C_2155, e8C_4544, e8C_3162, e8C_3080, e8C_1915, e8C_3032, e8C_3043, e8C_4588, e8C_4589]
def e8Kt_3046 : Fin 10 → Fin 10 → ℕ := ![e8K_4157, e8K_2155, e8K_4544, e8K_3162, e8K_3080, e8K_1915, e8K_3032, e8K_3043, e8K_4588, e8K_4589]
theorem e8ok_3046 : CheckData e8C_3046 e8K_3046 e8P_3046 e8G_3046 e8Ct_3046 e8Kt_3046 e8Q_3046 e8H_3046 := by
  decide +kernel
theorem e8ca_3046 : e8cert.CheckAt ⟨3046, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3046
def e8Ct_3047 : Fin 10 → Mat 10 := ![e8C_3106, e8C_2156, e8C_4545, e8C_3160, e8C_1935, e8C_4590, e8C_3048, e8C_3044, e8C_1915, e8C_4545]
def e8Kt_3047 : Fin 10 → Fin 10 → ℕ := ![e8K_3106, e8K_2156, e8K_4545, e8K_3160, e8K_1935, e8K_4590, e8K_3048, e8K_3044, e8K_1915, e8K_4545]
theorem e8ok_3047 : CheckData e8C_3047 e8K_3047 e8P_3047 e8G_3047 e8Ct_3047 e8Kt_3047 e8Q_3047 e8H_3047 := by
  decide +kernel
theorem e8ca_3047 : e8cert.CheckAt ⟨3047, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3047
def e8Ct_3048 : Fin 10 → Mat 10 := ![e8C_3108, e8C_2157, e8C_4546, e8C_3163, e8C_1936, e8C_4591, e8C_1916, e8C_3049, e8C_3047, e8C_4546]
def e8Kt_3048 : Fin 10 → Fin 10 → ℕ := ![e8K_3108, e8K_2157, e8K_4546, e8K_3163, e8K_1936, e8K_4591, e8K_1916, e8K_3049, e8K_3047, e8K_4546]
theorem e8ok_3048 : CheckData e8C_3048 e8K_3048 e8P_3048 e8G_3048 e8Ct_3048 e8Kt_3048 e8Q_3048 e8H_3048 := by
  decide +kernel
theorem e8ca_3048 : e8cert.CheckAt ⟨3048, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3048
def e8Ct_3049 : Fin 10 → Mat 10 := ![e8C_3112, e8C_2158, e8C_4547, e8C_3170, e8C_1937, e8C_3888, e8C_1917, e8C_3045, e8C_3048, e8C_4547]
def e8Kt_3049 : Fin 10 → Fin 10 → ℕ := ![e8K_3112, e8K_2158, e8K_4547, e8K_3170, e8K_1937, e8K_3888, e8K_1917, e8K_3045, e8K_3048, e8K_4547]
theorem e8ok_3049 : CheckData e8C_3049 e8K_3049 e8P_3049 e8G_3049 e8Ct_3049 e8Kt_3049 e8Q_3049 e8H_3049 := by
  decide +kernel
theorem e8ca_3049 : e8cert.CheckAt ⟨3049, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3049

theorem e8chunk60 : ∀ (i : ℕ) (h : i < 5739), 3000 ≤ i → i < 3050 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3000, e8ca_3001, e8ca_3002, e8ca_3003, e8ca_3004, e8ca_3005, e8ca_3006, e8ca_3007, e8ca_3008, e8ca_3009, e8ca_3010, e8ca_3011, e8ca_3012, e8ca_3013, e8ca_3014, e8ca_3015, e8ca_3016, e8ca_3017, e8ca_3018, e8ca_3019, e8ca_3020, e8ca_3021, e8ca_3022, e8ca_3023, e8ca_3024, e8ca_3025, e8ca_3026, e8ca_3027, e8ca_3028, e8ca_3029, e8ca_3030, e8ca_3031, e8ca_3032, e8ca_3033, e8ca_3034, e8ca_3035, e8ca_3036, e8ca_3037, e8ca_3038, e8ca_3039, e8ca_3040, e8ca_3041, e8ca_3042, e8ca_3043, e8ca_3044, e8ca_3045, e8ca_3046, e8ca_3047, e8ca_3048, e8ca_3049]

end QuiverMutation.COQ3
