import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3500–3549 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3500 : Fin 10 → Mat 10 := ![e8C_2223, e8C_4631, e8C_4184, e8C_3814, e8C_4967, e8C_3524, e8C_3507, e8C_3502, e8C_2188, e8C_3807]
def e8Kt_3500 : Fin 10 → Fin 10 → ℕ := ![e8K_2223, e8K_4631, e8K_4184, e8K_3814, e8K_4967, e8K_3524, e8K_3507, e8K_3502, e8K_2188, e8K_3807]
theorem e8ok_3500 : CheckData e8C_3500 e8K_3500 e8P_3500 e8G_3500 e8Ct_3500 e8Kt_3500 e8Q_3500 e8H_3500 := by
  decide +kernel
theorem e8ca_3500 : e8cert.CheckAt ⟨3500, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3500
def e8Ct_3501 : Fin 10 → Mat 10 := ![e8C_3567, e8C_4794, e8C_4185, e8C_3899, e8C_4954, e8C_3525, e8C_3508, e8C_3506, e8C_4793, e8C_2188]
def e8Kt_3501 : Fin 10 → Fin 10 → ℕ := ![e8K_3567, e8K_4794, e8K_4185, e8K_3899, e8K_4954, e8K_3525, e8K_3508, e8K_3506, e8K_4793, e8K_2188]
theorem e8ok_3501 : CheckData e8C_3501 e8K_3501 e8P_3501 e8G_3501 e8Ct_3501 e8Kt_3501 e8Q_3501 e8H_3501 := by
  decide +kernel
theorem e8ca_3501 : e8cert.CheckAt ⟨3501, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3501
def e8Ct_3502 : Fin 10 → Mat 10 := ![e8C_2225, e8C_4632, e8C_4186, e8C_3900, e8C_4968, e8C_3526, e8C_2755, e8C_2189, e8C_3500, e8C_5038]
def e8Kt_3502 : Fin 10 → Fin 10 → ℕ := ![e8K_2225, e8K_4632, e8K_4186, e8K_3900, e8K_4968, e8K_3526, e8K_2755, e8K_2189, e8K_3500, e8K_5038]
theorem e8ok_3502 : CheckData e8C_3502 e8K_3502 e8P_3502 e8G_3502 e8Ct_3502 e8Kt_3502 e8Q_3502 e8H_3502 := by
  decide +kernel
theorem e8ca_3502 : e8cert.CheckAt ⟨3502, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3502
def e8Ct_3503 : Fin 10 → Mat 10 := ![e8C_3571, e8C_5039, e8C_4187, e8C_3901, e8C_5040, e8C_3527, e8C_3517, e8C_5041, e8C_2190, e8C_2189]
def e8Kt_3503 : Fin 10 → Fin 10 → ℕ := ![e8K_3571, e8K_5039, e8K_4187, e8K_3901, e8K_5040, e8K_3527, e8K_3517, e8K_5041, e8K_2190, e8K_2189]
theorem e8ok_3503 : CheckData e8C_3503 e8K_3503 e8P_3503 e8G_3503 e8Ct_3503 e8Kt_3503 e8Q_3503 e8H_3503 := by
  decide +kernel
theorem e8ca_3503 : e8cert.CheckAt ⟨3503, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3503
def e8Ct_3504 : Fin 10 → Mat 10 := ![e8C_4489, e8C_2190, e8C_5042, e8C_3902, e8C_4175, e8C_3528, e8C_4216, e8C_4203, e8C_5039, e8C_3086]
def e8Kt_3504 : Fin 10 → Fin 10 → ℕ := ![e8K_4489, e8K_2190, e8K_5042, e8K_3902, e8K_4175, e8K_3528, e8K_4216, e8K_4203, e8K_5039, e8K_3086]
theorem e8ok_3504 : CheckData e8C_3504 e8K_3504 e8P_3504 e8G_3504 e8Ct_3504 e8Kt_3504 e8Q_3504 e8H_3504 := by
  decide +kernel
theorem e8ca_3504 : e8cert.CheckAt ⟨3504, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3504
def e8Ct_3505 : Fin 10 → Mat 10 := ![e8C_3575, e8C_4175, e8C_4189, e8C_3903, e8C_2190, e8C_3663, e8C_3655, e8C_3656, e8C_5040, e8C_3411]
def e8Kt_3505 : Fin 10 → Fin 10 → ℕ := ![e8K_3575, e8K_4175, e8K_4189, e8K_3903, e8K_2190, e8K_3663, e8K_3655, e8K_3656, e8K_5040, e8K_3411]
theorem e8ok_3505 : CheckData e8C_3505 e8K_3505 e8P_3505 e8G_3505 e8Ct_3505 e8Kt_3505 e8Q_3505 e8H_3505 := by
  decide +kernel
theorem e8ca_3505 : e8cert.CheckAt ⟨3505, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3505
def e8Ct_3506 : Fin 10 → Mat 10 := ![e8C_2739, e8C_4203, e8C_4190, e8C_3904, e8C_3656, e8C_3530, e8C_3523, e8C_2190, e8C_4155, e8C_3501]
def e8Kt_3506 : Fin 10 → Fin 10 → ℕ := ![e8K_2739, e8K_4203, e8K_4190, e8K_3904, e8K_3656, e8K_3530, e8K_3523, e8K_2190, e8K_4155, e8K_3501]
theorem e8ok_3506 : CheckData e8C_3506 e8K_3506 e8P_3506 e8G_3506 e8Ct_3506 e8Kt_3506 e8Q_3506 e8H_3506 := by
  decide +kernel
theorem e8ca_3506 : e8cert.CheckAt ⟨3506, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3506
def e8Ct_3507 : Fin 10 → Mat 10 := ![e8C_2230, e8C_4637, e8C_4191, e8C_3614, e8C_4972, e8C_2773, e8C_3509, e8C_3500, e8C_2191, e8C_3602]
def e8Kt_3507 : Fin 10 → Fin 10 → ℕ := ![e8K_2230, e8K_4637, e8K_4191, e8K_3614, e8K_4972, e8K_2773, e8K_3509, e8K_3500, e8K_2191, e8K_3602]
theorem e8ok_3507 : CheckData e8C_3507 e8K_3507 e8P_3507 e8G_3507 e8Ct_3507 e8Kt_3507 e8Q_3507 e8H_3507 := by
  decide +kernel
theorem e8ca_3507 : e8cert.CheckAt ⟨3507, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3507
def e8Ct_3508 : Fin 10 → Mat 10 := ![e8C_3582, e8C_3591, e8C_4192, e8C_3905, e8C_4920, e8C_3543, e8C_3513, e8C_3501, e8C_4702, e8C_2191]
def e8Kt_3508 : Fin 10 → Fin 10 → ℕ := ![e8K_3582, e8K_3591, e8K_4192, e8K_3905, e8K_4920, e8K_3543, e8K_3513, e8K_3501, e8K_4702, e8K_2191]
theorem e8ok_3508 : CheckData e8C_3508 e8K_3508 e8P_3508 e8G_3508 e8Ct_3508 e8Kt_3508 e8Q_3508 e8H_3508 := by
  decide +kernel
theorem e8ca_3508 : e8cert.CheckAt ⟨3508, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3508
def e8Ct_3509 : Fin 10 → Mat 10 := ![e8C_2232, e8C_4638, e8C_4193, e8C_3906, e8C_4973, e8C_2757, e8C_2192, e8C_2755, e8C_3507, e8C_5043]
def e8Kt_3509 : Fin 10 → Fin 10 → ℕ := ![e8K_2232, e8K_4638, e8K_4193, e8K_3906, e8K_4973, e8K_2757, e8K_2192, e8K_2755, e8K_3507, e8K_5043]
theorem e8ok_3509 : CheckData e8C_3509 e8K_3509 e8P_3509 e8G_3509 e8Ct_3509 e8Kt_3509 e8Q_3509 e8H_3509 := by
  decide +kernel
theorem e8ca_3509 : e8cert.CheckAt ⟨3509, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3509
def e8Ct_3510 : Fin 10 → Mat 10 := ![e8C_3586, e8C_4673, e8C_4194, e8C_3907, e8C_5044, e8C_3550, e8C_5045, e8C_3514, e8C_2193, e8C_2192]
def e8Kt_3510 : Fin 10 → Fin 10 → ℕ := ![e8K_3586, e8K_4673, e8K_4194, e8K_3907, e8K_5044, e8K_3550, e8K_5045, e8K_3514, e8K_2193, e8K_2192]
theorem e8ok_3510 : CheckData e8C_3510 e8K_3510 e8P_3510 e8G_3510 e8Ct_3510 e8Kt_3510 e8Q_3510 e8H_3510 := by
  decide +kernel
theorem e8ca_3510 : e8cert.CheckAt ⟨3510, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3510
def e8Ct_3511 : Fin 10 → Mat 10 := ![e8C_3089, e8C_2193, e8C_2196, e8C_3908, e8C_3908, e8C_4673, e8C_2193, e8C_2196, e8C_4673, e8C_3089]
def e8Kt_3511 : Fin 10 → Fin 10 → ℕ := ![e8K_3089, e8K_2193, e8K_2196, e8K_3908, e8K_3908, e8K_4673, e8K_2193, e8K_2196, e8K_4673, e8K_3089]
theorem e8ok_3511 : CheckData e8C_3511 e8K_3511 e8P_3511 e8G_3511 e8Ct_3511 e8Kt_3511 e8Q_3511 e8H_3511 := by
  decide +kernel
theorem e8ca_3511 : e8cert.CheckAt ⟨3511, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3511
def e8Ct_3512 : Fin 10 → Mat 10 := ![e8C_3590, e8C_3908, e8C_4097, e8C_3909, e8C_2193, e8C_2792, e8C_3910, e8C_2197, e8C_5044, e8C_3414]
def e8Kt_3512 : Fin 10 → Fin 10 → ℕ := ![e8K_3590, e8K_3908, e8K_4097, e8K_3909, e8K_2193, e8K_2792, e8K_3910, e8K_2197, e8K_5044, e8K_3414]
theorem e8ok_3512 : CheckData e8C_3512 e8K_3512 e8P_3512 e8G_3512 e8Ct_3512 e8Kt_3512 e8Q_3512 e8H_3512 := by
  decide +kernel
theorem e8ca_3512 : e8cert.CheckAt ⟨3512, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3512
def e8Ct_3513 : Fin 10 → Mat 10 := ![e8C_3508, e8C_2193, e8C_3523, e8C_3910, e8C_3910, e8C_3553, e8C_2193, e8C_3523, e8C_3553, e8C_3508]
def e8Kt_3513 : Fin 10 → Fin 10 → ℕ := ![e8K_3508, e8K_2193, e8K_3523, e8K_3910, e8K_3910, e8K_3553, e8K_2193, e8K_3523, e8K_3553, e8K_3508]
theorem e8ok_3513 : CheckData e8C_3513 e8K_3513 e8P_3513 e8G_3513 e8Ct_3513 e8Kt_3513 e8Q_3513 e8H_3513 := by
  decide +kernel
theorem e8ca_3513 : e8cert.CheckAt ⟨3513, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3513
def e8Ct_3514 : Fin 10 → Mat 10 := ![e8C_3596, e8C_5046, e8C_4195, e8C_3911, e8C_5047, e8C_3556, e8C_5048, e8C_2195, e8C_3510, e8C_2194]
def e8Kt_3514 : Fin 10 → Fin 10 → ℕ := ![e8K_3596, e8K_5046, e8K_4195, e8K_3911, e8K_5047, e8K_3556, e8K_5048, e8K_2195, e8K_3510, e8K_2194]
theorem e8ok_3514 : CheckData e8C_3514 e8K_3514 e8P_3514 e8G_3514 e8Ct_3514 e8Kt_3514 e8Q_3514 e8H_3514 := by
  decide +kernel
theorem e8ca_3514 : e8cert.CheckAt ⟨3514, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3514
def e8Ct_3515 : Fin 10 → Mat 10 := ![e8C_4700, e8C_2195, e8C_5049, e8C_3912, e8C_5050, e8C_4680, e8C_5051, e8C_5046, e8C_2196, e8C_3091]
def e8Kt_3515 : Fin 10 → Fin 10 → ℕ := ![e8K_4700, e8K_2195, e8K_5049, e8K_3912, e8K_5050, e8K_4680, e8K_5051, e8K_5046, e8K_2196, e8K_3091]
theorem e8ok_3515 : CheckData e8C_3515 e8K_3515 e8P_3515 e8G_3515 e8Ct_3515 e8Kt_3515 e8Q_3515 e8H_3515 := by
  decide +kernel
theorem e8ca_3515 : e8cert.CheckAt ⟨3515, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3515
def e8Ct_3516 : Fin 10 → Mat 10 := ![e8C_3600, e8C_5050, e8C_4116, e8C_3913, e8C_2195, e8C_2794, e8C_5052, e8C_5047, e8C_2197, e8C_3416]
def e8Kt_3516 : Fin 10 → Fin 10 → ℕ := ![e8K_3600, e8K_5050, e8K_4116, e8K_3913, e8K_2195, e8K_2794, e8K_5052, e8K_5047, e8K_2197, e8K_3416]
theorem e8ok_3516 : CheckData e8C_3516 e8K_3516 e8P_3516 e8G_3516 e8Ct_3516 e8Kt_3516 e8Q_3516 e8H_3516 := by
  decide +kernel
theorem e8ca_3516 : e8cert.CheckAt ⟨3516, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3516
def e8Ct_3517 : Fin 10 → Mat 10 := ![e8C_5053, e8C_5051, e8C_4197, e8C_3914, e8C_5052, e8C_3559, e8C_2195, e8C_5054, e8C_2198, e8C_3503]
def e8Kt_3517 : Fin 10 → Fin 10 → ℕ := ![e8K_5053, e8K_5051, e8K_4197, e8K_3914, e8K_5052, e8K_3559, e8K_2195, e8K_5054, e8K_2198, e8K_3503]
theorem e8ok_3517 : CheckData e8C_3517 e8K_3517 e8P_3517 e8G_3517 e8Ct_3517 e8Kt_3517 e8Q_3517 e8H_3517 := by
  decide +kernel
theorem e8ca_3517 : e8cert.CheckAt ⟨3517, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3517
def e8Ct_3518 : Fin 10 → Mat 10 := ![e8C_3092, e8C_2665, e8C_2196, e8C_3915, e8C_3915, e8C_5049, e8C_2665, e8C_2196, e8C_5049, e8C_3092]
def e8Kt_3518 : Fin 10 → Fin 10 → ℕ := ![e8K_3092, e8K_2665, e8K_2196, e8K_3915, e8K_3915, e8K_5049, e8K_2665, e8K_2196, e8K_5049, e8K_3092]
theorem e8ok_3518 : CheckData e8C_3518 e8K_3518 e8P_3518 e8G_3518 e8Ct_3518 e8Kt_3518 e8Q_3518 e8H_3518 := by
  decide +kernel
theorem e8ca_3518 : e8cert.CheckAt ⟨3518, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3518
def e8Ct_3519 : Fin 10 → Mat 10 := ![e8C_4703, e8C_2197, e8C_3915, e8C_3916, e8C_2196, e8C_4321, e8C_5055, e8C_3908, e8C_5050, e8C_4645]
def e8Kt_3519 : Fin 10 → Fin 10 → ℕ := ![e8K_4703, e8K_2197, e8K_3915, e8K_3916, e8K_2196, e8K_4321, e8K_5055, e8K_3908, e8K_5050, e8K_4645]
theorem e8ok_3519 : CheckData e8C_3519 e8K_3519 e8P_3519 e8G_3519 e8Ct_3519 e8Kt_3519 e8Q_3519 e8H_3519 := by
  decide +kernel
theorem e8ca_3519 : e8cert.CheckAt ⟨3519, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3519
def e8Ct_3520 : Fin 10 → Mat 10 := ![e8C_4169, e8C_2198, e8C_2665, e8C_3917, e8C_5055, e8C_4685, e8C_2196, e8C_2662, e8C_5051, e8C_4216]
def e8Kt_3520 : Fin 10 → Fin 10 → ℕ := ![e8K_4169, e8K_2198, e8K_2665, e8K_3917, e8K_5055, e8K_4685, e8K_2196, e8K_2662, e8K_5051, e8K_4216]
theorem e8ok_3520 : CheckData e8C_3520 e8K_3520 e8P_3520 e8G_3520 e8Ct_3520 e8Kt_3520 e8Q_3520 e8H_3520 := by
  decide +kernel
theorem e8ca_3520 : e8cert.CheckAt ⟨3520, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3520
def e8Ct_3521 : Fin 10 → Mat 10 := ![e8C_5056, e8C_5055, e8C_4136, e8C_3918, e8C_2198, e8C_2795, e8C_2197, e8C_3658, e8C_5052, e8C_3655]
def e8Kt_3521 : Fin 10 → Fin 10 → ℕ := ![e8K_5056, e8K_5055, e8K_4136, e8K_3918, e8K_2198, e8K_2795, e8K_2197, e8K_3658, e8K_5052, e8K_3655]
theorem e8ok_3521 : CheckData e8C_3521 e8K_3521 e8P_3521 e8G_3521 e8Ct_3521 e8Kt_3521 e8Q_3521 e8H_3521 := by
  decide +kernel
theorem e8ca_3521 : e8cert.CheckAt ⟨3521, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3521
def e8Ct_3522 : Fin 10 → Mat 10 := ![e8C_2198, e8C_5057, e8C_4228, e8C_3984, e8C_5056, e8C_3564, e8C_2243, e8C_5058, e8C_5053, e8C_2227]
def e8Kt_3522 : Fin 10 → Fin 10 → ℕ := ![e8K_2198, e8K_5057, e8K_4228, e8K_3984, e8K_5056, e8K_3564, e8K_2243, e8K_5058, e8K_5053, e8K_2227]
theorem e8ok_3522 : CheckData e8C_3522 e8K_3522 e8P_3522 e8G_3522 e8Ct_3522 e8Kt_3522 e8Q_3522 e8H_3522 := by
  decide +kernel
theorem e8ca_3522 : e8cert.CheckAt ⟨3522, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3522
def e8Ct_3523 : Fin 10 → Mat 10 := ![e8C_4192, e8C_2662, e8C_4200, e8C_3920, e8C_3658, e8C_3565, e8C_3513, e8C_2198, e8C_4095, e8C_3506]
def e8Kt_3523 : Fin 10 → Fin 10 → ℕ := ![e8K_4192, e8K_2662, e8K_4200, e8K_3920, e8K_3658, e8K_3565, e8K_3513, e8K_2198, e8K_4095, e8K_3506]
theorem e8ok_3523 : CheckData e8C_3523 e8K_3523 e8P_3523 e8G_3523 e8Ct_3523 e8Kt_3523 e8Q_3523 e8H_3523 := by
  decide +kernel
theorem e8ca_3523 : e8cert.CheckAt ⟨3523, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3523
def e8Ct_3524 : Fin 10 → Mat 10 := ![e8C_2248, e8C_4647, e8C_4201, e8C_3924, e8C_3986, e8C_3531, e8C_3500, e8C_3526, e8C_2199, e8C_4592]
def e8Kt_3524 : Fin 10 → Fin 10 → ℕ := ![e8K_2248, e8K_4647, e8K_4201, e8K_3924, e8K_3986, e8K_3531, e8K_3500, e8K_3526, e8K_2199, e8K_4592]
theorem e8ok_3524 : CheckData e8C_3524 e8K_3524 e8P_3524 e8G_3524 e8Ct_3524 e8Kt_3524 e8Q_3524 e8H_3524 := by
  decide +kernel
theorem e8ca_3524 : e8cert.CheckAt ⟨3524, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3524
def e8Ct_3525 : Fin 10 → Mat 10 := ![e8C_3617, e8C_4596, e8C_4202, e8C_3925, e8C_4798, e8C_3532, e8C_3501, e8C_3530, e8C_4598, e8C_2199]
def e8Kt_3525 : Fin 10 → Fin 10 → ℕ := ![e8K_3617, e8K_4596, e8K_4202, e8K_3925, e8K_4798, e8K_3532, e8K_3501, e8K_3530, e8K_4598, e8K_2199]
theorem e8ok_3525 : CheckData e8C_3525 e8K_3525 e8P_3525 e8G_3525 e8Ct_3525 e8Kt_3525 e8Q_3525 e8H_3525 := by
  decide +kernel
theorem e8ca_3525 : e8cert.CheckAt ⟨3525, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3525
def e8Ct_3526 : Fin 10 → Mat 10 := ![e8C_2250, e8C_4648, e8C_4203, e8C_3926, e8C_4155, e8C_2756, e8C_3502, e8C_2200, e8C_3524, e8C_4792]
def e8Kt_3526 : Fin 10 → Fin 10 → ℕ := ![e8K_2250, e8K_4648, e8K_4203, e8K_3926, e8K_4155, e8K_2756, e8K_3502, e8K_2200, e8K_3524, e8K_4792]
theorem e8ok_3526 : CheckData e8C_3526 e8K_3526 e8P_3526 e8G_3526 e8Ct_3526 e8Kt_3526 e8Q_3526 e8H_3526 := by
  decide +kernel
theorem e8ca_3526 : e8cert.CheckAt ⟨3526, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3526
def e8Ct_3527 : Fin 10 → Mat 10 := ![e8C_3626, e8C_5059, e8C_4204, e8C_3927, e8C_5060, e8C_3539, e8C_3503, e8C_5061, e8C_2201, e8C_2200]
def e8Kt_3527 : Fin 10 → Fin 10 → ℕ := ![e8K_3626, e8K_5059, e8K_4204, e8K_3927, e8K_5060, e8K_3539, e8K_3503, e8K_5061, e8K_2201, e8K_2200]
theorem e8ok_3527 : CheckData e8C_3527 e8K_3527 e8P_3527 e8G_3527 e8Ct_3527 e8Kt_3527 e8Q_3527 e8H_3527 := by
  decide +kernel
theorem e8ca_3527 : e8cert.CheckAt ⟨3527, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3527
def e8Ct_3528 : Fin 10 → Mat 10 := ![e8C_4487, e8C_2201, e8C_5062, e8C_3928, e8C_4174, e8C_4661, e8C_3504, e8C_4201, e8C_5059, e8C_3097]
def e8Kt_3528 : Fin 10 → Fin 10 → ℕ := ![e8K_4487, e8K_2201, e8K_5062, e8K_3928, e8K_4174, e8K_4661, e8K_3504, e8K_4201, e8K_5059, e8K_3097]
theorem e8ok_3528 : CheckData e8C_3528 e8K_3528 e8P_3528 e8G_3528 e8Ct_3528 e8Kt_3528 e8Q_3528 e8H_3528 := by
  decide +kernel
theorem e8ca_3528 : e8cert.CheckAt ⟨3528, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3528
def e8Ct_3529 : Fin 10 → Mat 10 := ![e8C_3630, e8C_4174, e8C_3851, e8C_3929, e8C_2201, e8C_2798, e8C_3663, e8C_3665, e8C_5060, e8C_3446]
def e8Kt_3529 : Fin 10 → Fin 10 → ℕ := ![e8K_3630, e8K_4174, e8K_3851, e8K_3929, e8K_2201, e8K_2798, e8K_3663, e8K_3665, e8K_5060, e8K_3446]
theorem e8ok_3529 : CheckData e8C_3529 e8K_3529 e8P_3529 e8G_3529 e8Ct_3529 e8Kt_3529 e8Q_3529 e8H_3529 := by
  decide +kernel
theorem e8ca_3529 : e8cert.CheckAt ⟨3529, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3529
def e8Ct_3530 : Fin 10 → Mat 10 := ![e8C_2701, e8C_4201, e8C_4206, e8C_3930, e8C_3665, e8C_3542, e8C_3506, e8C_2201, e8C_3986, e8C_3525]
def e8Kt_3530 : Fin 10 → Fin 10 → ℕ := ![e8K_2701, e8K_4201, e8K_4206, e8K_3930, e8K_3665, e8K_3542, e8K_3506, e8K_2201, e8K_3986, e8K_3525]
theorem e8ok_3530 : CheckData e8C_3530 e8K_3530 e8P_3530 e8G_3530 e8Ct_3530 e8Kt_3530 e8Q_3530 e8H_3530 := by
  decide +kernel
theorem e8ca_3530 : e8cert.CheckAt ⟨3530, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3530
def e8Ct_3531 : Fin 10 → Mat 10 := ![e8C_2255, e8C_4651, e8C_4207, e8C_3932, e8C_4012, e8C_3533, e8C_2773, e8C_3524, e8C_2202, e8C_4574]
def e8Kt_3531 : Fin 10 → Fin 10 → ℕ := ![e8K_2255, e8K_4651, e8K_4207, e8K_3932, e8K_4012, e8K_3533, e8K_2773, e8K_3524, e8K_2202, e8K_4574]
theorem e8ok_3531 : CheckData e8C_3531 e8K_3531 e8P_3531 e8G_3531 e8Ct_3531 e8Kt_3531 e8Q_3531 e8H_3531 := by
  decide +kernel
theorem e8ca_3531 : e8cert.CheckAt ⟨3531, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3531
def e8Ct_3532 : Fin 10 → Mat 10 := ![e8C_3637, e8C_4558, e8C_4208, e8C_3933, e8C_5063, e8C_3536, e8C_3543, e8C_3525, e8C_4562, e8C_2202]
def e8Kt_3532 : Fin 10 → Fin 10 → ℕ := ![e8K_3637, e8K_4558, e8K_4208, e8K_3933, e8K_5063, e8K_3536, e8K_3543, e8K_3525, e8K_4562, e8K_2202]
theorem e8ok_3532 : CheckData e8C_3532 e8K_3532 e8P_3532 e8G_3532 e8Ct_3532 e8Kt_3532 e8Q_3532 e8H_3532 := by
  decide +kernel
theorem e8ca_3532 : e8cert.CheckAt ⟨3532, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3532
def e8Ct_3533 : Fin 10 → Mat 10 := ![e8C_2257, e8C_4652, e8C_4209, e8C_3934, e8C_4085, e8C_2203, e8C_3544, e8C_2756, e8C_3531, e8C_5064]
def e8Kt_3533 : Fin 10 → Fin 10 → ℕ := ![e8K_2257, e8K_4652, e8K_4209, e8K_3934, e8K_4085, e8K_2203, e8K_3544, e8K_2756, e8K_3531, e8K_5064]
theorem e8ok_3533 : CheckData e8C_3533 e8K_3533 e8P_3533 e8G_3533 e8Ct_3533 e8Kt_3533 e8Q_3533 e8H_3533 := by
  decide +kernel
theorem e8ca_3533 : e8cert.CheckAt ⟨3533, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3533
def e8Ct_3534 : Fin 10 → Mat 10 := ![e8C_3641, e8C_5065, e8C_3844, e8C_3935, e8C_2800, e8C_5066, e8C_3545, e8C_3537, e8C_2204, e8C_2203]
def e8Kt_3534 : Fin 10 → Fin 10 → ℕ := ![e8K_3641, e8K_5065, e8K_3844, e8K_3935, e8K_2800, e8K_5066, e8K_3545, e8K_3537, e8K_2204, e8K_2203]
theorem e8ok_3534 : CheckData e8C_3534 e8K_3534 e8P_3534 e8G_3534 e8Ct_3534 e8Kt_3534 e8Q_3534 e8H_3534 := by
  decide +kernel
theorem e8ca_3534 : e8cert.CheckAt ⟨3534, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3534
def e8Ct_3535 : Fin 10 → Mat 10 := ![e8C_4654, e8C_2204, e8C_4846, e8C_3936, e8C_2782, e8C_5067, e8C_3546, e8C_2207, e8C_5065, e8C_3100]
def e8Kt_3535 : Fin 10 → Fin 10 → ℕ := ![e8K_4654, e8K_2204, e8K_4846, e8K_3936, e8K_2782, e8K_5067, e8K_3546, e8K_2207, e8K_5065, e8K_3100]
theorem e8ok_3535 : CheckData e8C_3535 e8K_3535 e8P_3535 e8G_3535 e8Ct_3535 e8Kt_3535 e8Q_3535 e8H_3535 := by
  decide +kernel
theorem e8ca_3535 : e8cert.CheckAt ⟨3535, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3535
def e8Ct_3536 : Fin 10 → Mat 10 := ![e8C_5068, e8C_5067, e8C_4051, e8C_3937, e8C_4350, e8C_2204, e8C_3547, e8C_3542, e8C_5069, e8C_3532]
def e8Kt_3536 : Fin 10 → Fin 10 → ℕ := ![e8K_5068, e8K_5067, e8K_4051, e8K_3937, e8K_4350, e8K_2204, e8K_3547, e8K_3542, e8K_5069, e8K_3532]
theorem e8ok_3536 : CheckData e8C_3536 e8K_3536 e8P_3536 e8G_3536 e8Ct_3536 e8Kt_3536 e8Q_3536 e8H_3536 := by
  decide +kernel
theorem e8ca_3536 : e8cert.CheckAt ⟨3536, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3536
def e8Ct_3537 : Fin 10 → Mat 10 := ![e8C_3650, e8C_5070, e8C_3848, e8C_3938, e8C_2801, e8C_5071, e8C_3554, e8C_2206, e8C_3534, e8C_2205]
def e8Kt_3537 : Fin 10 → Fin 10 → ℕ := ![e8K_3650, e8K_5070, e8K_3848, e8K_3938, e8K_2801, e8K_5071, e8K_3554, e8K_2206, e8K_3534, e8K_2205]
theorem e8ok_3537 : CheckData e8C_3537 e8K_3537 e8P_3537 e8G_3537 e8Ct_3537 e8Kt_3537 e8Q_3537 e8H_3537 := by
  decide +kernel
theorem e8ca_3537 : e8cert.CheckAt ⟨3537, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3537
def e8Ct_3538 : Fin 10 → Mat 10 := ![e8C_4657, e8C_2206, e8C_4848, e8C_3939, e8C_2783, e8C_5072, e8C_2218, e8C_5070, e8C_2207, e8C_3102]
def e8Kt_3538 : Fin 10 → Fin 10 → ℕ := ![e8K_4657, e8K_2206, e8K_4848, e8K_3939, e8K_2783, e8K_5072, e8K_2218, e8K_5070, e8K_2207, e8K_3102]
theorem e8ok_3538 : CheckData e8C_3538 e8K_3538 e8P_3538 e8G_3538 e8Ct_3538 e8Kt_3538 e8Q_3538 e8H_3538 := by
  decide +kernel
theorem e8ca_3538 : e8cert.CheckAt ⟨3538, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3538
def e8Ct_3539 : Fin 10 → Mat 10 := ![e8C_5073, e8C_5072, e8C_4060, e8C_3940, e8C_4348, e8C_2206, e8C_3559, e8C_5074, e8C_2208, e8C_3527]
def e8Kt_3539 : Fin 10 → Fin 10 → ℕ := ![e8K_5073, e8K_5072, e8K_4060, e8K_3940, e8K_4348, e8K_2206, e8K_3559, e8K_5074, e8K_2208, e8K_3527]
theorem e8ok_3539 : CheckData e8C_3539 e8K_3539 e8P_3539 e8G_3539 e8Ct_3539 e8Kt_3539 e8Q_3539 e8H_3539 := by
  decide +kernel
theorem e8ca_3539 : e8cert.CheckAt ⟨3539, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3539
def e8Ct_3540 : Fin 10 → Mat 10 := ![e8C_5075, e8C_2208, e8C_4262, e8C_3941, e8C_4326, e8C_2207, e8C_3561, e8C_4250, e8C_5072, e8C_4661]
def e8Kt_3540 : Fin 10 → Fin 10 → ℕ := ![e8K_5075, e8K_2208, e8K_4262, e8K_3941, e8K_4326, e8K_2207, e8K_3561, e8K_4250, e8K_5072, e8K_4661]
theorem e8ok_3540 : CheckData e8C_3540 e8K_3540 e8P_3540 e8G_3540 e8Ct_3540 e8Kt_3540 e8Q_3540 e8H_3540 := by
  decide +kernel
theorem e8ca_3540 : e8cert.CheckAt ⟨3540, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3540
def e8Ct_3541 : Fin 10 → Mat 10 := ![e8C_2208, e8C_5076, e8C_4270, e8C_4042, e8C_2830, e8C_2267, e8C_3564, e8C_5077, e8C_5073, e8C_2252]
def e8Kt_3541 : Fin 10 → Fin 10 → ℕ := ![e8K_2208, e8K_5076, e8K_4270, e8K_4042, e8K_2830, e8K_2267, e8K_3564, e8K_5077, e8K_5073, e8K_2252]
theorem e8ok_3541 : CheckData e8C_3541 e8K_3541 e8P_3541 e8G_3541 e8Ct_3541 e8Kt_3541 e8Q_3541 e8H_3541 := by
  decide +kernel
theorem e8ca_3541 : e8cert.CheckAt ⟨3541, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3541
def e8Ct_3542 : Fin 10 → Mat 10 := ![e8C_4229, e8C_4250, e8C_4070, e8C_3942, e8C_3668, e8C_3536, e8C_3565, e8C_2208, e8C_5006, e8C_3530]
def e8Kt_3542 : Fin 10 → Fin 10 → ℕ := ![e8K_4229, e8K_4250, e8K_4070, e8K_3942, e8K_3668, e8K_3536, e8K_3565, e8K_2208, e8K_5006, e8K_3530]
theorem e8ok_3542 : CheckData e8C_3542 e8K_3542 e8P_3542 e8G_3542 e8Ct_3542 e8Kt_3542 e8Q_3542 e8H_3542 := by
  decide +kernel
theorem e8ca_3542 : e8cert.CheckAt ⟨3542, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3542
def e8Ct_3543 : Fin 10 → Mat 10 := ![e8C_3671, e8C_4760, e8C_2737, e8C_2926, e8C_3773, e8C_3547, e8C_3508, e8C_3532, e8C_4759, e8C_2209]
def e8Kt_3543 : Fin 10 → Fin 10 → ℕ := ![e8K_3671, e8K_4760, e8K_2737, e8K_2926, e8K_3773, e8K_3547, e8K_3508, e8K_3532, e8K_4759, e8K_2209]
theorem e8ok_3543 : CheckData e8C_3543 e8K_3543 e8P_3543 e8G_3543 e8Ct_3543 e8Kt_3543 e8Q_3543 e8H_3543 := by
  decide +kernel
theorem e8ca_3543 : e8cert.CheckAt ⟨3543, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3543
def e8Ct_3544 : Fin 10 → Mat 10 := ![e8C_2273, e8C_4664, e8C_4210, e8C_3943, e8C_4104, e8C_2210, e8C_2757, e8C_3533, e8C_2773, e8C_5078]
def e8Kt_3544 : Fin 10 → Fin 10 → ℕ := ![e8K_2273, e8K_4664, e8K_4210, e8K_3943, e8K_4104, e8K_2210, e8K_2757, e8K_3533, e8K_2773, e8K_5078]
theorem e8ok_3544 : CheckData e8C_3544 e8K_3544 e8P_3544 e8G_3544 e8Ct_3544 e8Kt_3544 e8Q_3544 e8H_3544 := by
  decide +kernel
theorem e8ca_3544 : e8cert.CheckAt ⟨3544, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3544
def e8Ct_3545 : Fin 10 → Mat 10 := ![e8C_3675, e8C_5079, e8C_3863, e8C_3944, e8C_2803, e8C_5080, e8C_3548, e8C_3534, e8C_2211, e8C_2210]
def e8Kt_3545 : Fin 10 → Fin 10 → ℕ := ![e8K_3675, e8K_5079, e8K_3863, e8K_3944, e8K_2803, e8K_5080, e8K_3548, e8K_3534, e8K_2211, e8K_2210]
theorem e8ok_3545 : CheckData e8C_3545 e8K_3545 e8P_3545 e8G_3545 e8Ct_3545 e8Kt_3545 e8Q_3545 e8H_3545 := by
  decide +kernel
theorem e8ca_3545 : e8cert.CheckAt ⟨3545, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3545
def e8Ct_3546 : Fin 10 → Mat 10 := ![e8C_4666, e8C_2211, e8C_4851, e8C_3945, e8C_2784, e8C_5081, e8C_2214, e8C_3535, e8C_5079, e8C_3107]
def e8Kt_3546 : Fin 10 → Fin 10 → ℕ := ![e8K_4666, e8K_2211, e8K_4851, e8K_3945, e8K_2784, e8K_5081, e8K_2214, e8K_3535, e8K_5079, e8K_3107]
theorem e8ok_3546 : CheckData e8C_3546 e8K_3546 e8P_3546 e8G_3546 e8Ct_3546 e8Kt_3546 e8Q_3546 e8H_3546 := by
  decide +kernel
theorem e8ca_3546 : e8cert.CheckAt ⟨3546, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3546
def e8Ct_3547 : Fin 10 → Mat 10 := ![e8C_5082, e8C_5081, e8C_4078, e8C_3946, e8C_4154, e8C_2211, e8C_3553, e8C_3536, e8C_5083, e8C_3543]
def e8Kt_3547 : Fin 10 → Fin 10 → ℕ := ![e8K_5082, e8K_5081, e8K_4078, e8K_3946, e8K_4154, e8K_2211, e8K_3553, e8K_3536, e8K_5083, e8K_3543]
theorem e8ok_3547 : CheckData e8C_3547 e8K_3547 e8P_3547 e8G_3547 e8Ct_3547 e8Kt_3547 e8Q_3547 e8H_3547 := by
  decide +kernel
theorem e8ca_3547 : e8cert.CheckAt ⟨3547, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3547
def e8Ct_3548 : Fin 10 → Mat 10 := ![e8C_3682, e8C_5084, e8C_3867, e8C_3947, e8C_2804, e8C_5085, e8C_2213, e8C_3554, e8C_3545, e8C_2212]
def e8Kt_3548 : Fin 10 → Fin 10 → ℕ := ![e8K_3682, e8K_5084, e8K_3867, e8K_3947, e8K_2804, e8K_5085, e8K_2213, e8K_3554, e8K_3545, e8K_2212]
theorem e8ok_3548 : CheckData e8C_3548 e8K_3548 e8P_3548 e8G_3548 e8Ct_3548 e8Kt_3548 e8Q_3548 e8H_3548 := by
  decide +kernel
theorem e8ca_3548 : e8cert.CheckAt ⟨3548, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3548
def e8Ct_3549 : Fin 10 → Mat 10 := ![e8C_4669, e8C_2213, e8C_4853, e8C_3948, e8C_2785, e8C_5086, e8C_5084, e8C_3555, e8C_2214, e8C_3109]
def e8Kt_3549 : Fin 10 → Fin 10 → ℕ := ![e8K_4669, e8K_2213, e8K_4853, e8K_3948, e8K_2785, e8K_5086, e8K_5084, e8K_3555, e8K_2214, e8K_3109]
theorem e8ok_3549 : CheckData e8C_3549 e8K_3549 e8P_3549 e8G_3549 e8Ct_3549 e8Kt_3549 e8Q_3549 e8H_3549 := by
  decide +kernel
theorem e8ca_3549 : e8cert.CheckAt ⟨3549, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3549

theorem e8chunk70 : ∀ (i : ℕ) (h : i < 5739), 3500 ≤ i → i < 3550 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3500, e8ca_3501, e8ca_3502, e8ca_3503, e8ca_3504, e8ca_3505, e8ca_3506, e8ca_3507, e8ca_3508, e8ca_3509, e8ca_3510, e8ca_3511, e8ca_3512, e8ca_3513, e8ca_3514, e8ca_3515, e8ca_3516, e8ca_3517, e8ca_3518, e8ca_3519, e8ca_3520, e8ca_3521, e8ca_3522, e8ca_3523, e8ca_3524, e8ca_3525, e8ca_3526, e8ca_3527, e8ca_3528, e8ca_3529, e8ca_3530, e8ca_3531, e8ca_3532, e8ca_3533, e8ca_3534, e8ca_3535, e8ca_3536, e8ca_3537, e8ca_3538, e8ca_3539, e8ca_3540, e8ca_3541, e8ca_3542, e8ca_3543, e8ca_3544, e8ca_3545, e8ca_3546, e8ca_3547, e8ca_3548, e8ca_3549]

end QuiverMutation.COQ3
