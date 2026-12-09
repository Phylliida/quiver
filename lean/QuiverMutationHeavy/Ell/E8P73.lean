import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3650–3699 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3650 : Fin 10 → Mat 10 := ![e8C_2262, e8C_5158, e8C_3849, e8C_4055, e8C_2837, e8C_5159, e8C_3705, e8C_2263, e8C_3641, e8C_3537]
def e8Kt_3650 : Fin 10 → Fin 10 → ℕ := ![e8K_2262, e8K_5158, e8K_3849, e8K_4055, e8K_2837, e8K_5159, e8K_3705, e8K_2263, e8K_3641, e8K_3537]
theorem e8ok_3650 : CheckData e8C_3650 e8K_3650 e8P_3650 e8G_3650 e8Ct_3650 e8Kt_3650 e8Q_3650 e8H_3650 := by
  decide +kernel
theorem e8ca_3650 : e8cert.CheckAt ⟨3650, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3650
def e8Ct_3651 : Fin 10 → Mat 10 := ![e8C_5158, e8C_2262, e8C_4179, e8C_4876, e8C_4543, e8C_5055, e8C_3706, e8C_2264, e8C_3642, e8C_3151]
def e8Kt_3651 : Fin 10 → Fin 10 → ℕ := ![e8K_5158, e8K_2262, e8K_4179, e8K_4876, e8K_4543, e8K_5055, e8K_3706, e8K_2264, e8K_3642, e8K_3151]
theorem e8ok_3651 : CheckData e8C_3651 e8K_3651 e8P_3651 e8G_3651 e8Ct_3651 e8Kt_3651 e8Q_3651 e8H_3651 := by
  decide +kernel
theorem e8ca_3651 : e8cert.CheckAt ⟨3651, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3651
def e8Ct_3652 : Fin 10 → Mat 10 := ![e8C_5159, e8C_5055, e8C_2662, e8C_2407, e8C_3458, e8C_2262, e8C_2386, e8C_3658, e8C_3643, e8C_2384]
def e8Kt_3652 : Fin 10 → Fin 10 → ℕ := ![e8K_5159, e8K_5055, e8K_2662, e8K_2407, e8K_3458, e8K_2262, e8K_2386, e8K_3658, e8K_3643, e8K_2384]
theorem e8ok_3652 : CheckData e8C_3652 e8K_3652 e8P_3652 e8G_3652 e8Ct_3652 e8Kt_3652 e8Q_3652 e8H_3652 := by
  decide +kernel
theorem e8ca_3652 : e8cert.CheckAt ⟨3652, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3652
def e8Ct_3653 : Fin 10 → Mat 10 := ![e8C_2264, e8C_2263, e8C_3875, e8C_4877, e8C_3152, e8C_5160, e8C_2292, e8C_5158, e8C_2266, e8C_4657]
def e8Kt_3653 : Fin 10 → Fin 10 → ℕ := ![e8K_2264, e8K_2263, e8K_3875, e8K_4877, e8K_3152, e8K_5160, e8K_2292, e8K_5158, e8K_2266, e8K_4657]
theorem e8ok_3653 : CheckData e8C_3653 e8K_3653 e8P_3653 e8G_3653 e8Ct_3653 e8Kt_3653 e8Q_3653 e8H_3653 := by
  decide +kernel
theorem e8ca_3653 : e8cert.CheckAt ⟨3653, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3653
def e8Ct_3654 : Fin 10 → Mat 10 := ![e8C_2265, e8C_5160, e8C_5161, e8C_5162, e8C_2838, e8C_2263, e8C_3716, e8C_5163, e8C_2267, e8C_5073]
def e8Kt_3654 : Fin 10 → Fin 10 → ℕ := ![e8K_2265, e8K_5160, e8K_5161, e8K_5162, e8K_2838, e8K_2263, e8K_3716, e8K_5163, e8K_2267, e8K_5073]
theorem e8ok_3654 : CheckData e8C_3654 e8K_3654 e8P_3654 e8G_3654 e8Ct_3654 e8Kt_3654 e8Q_3654 e8H_3654 := by
  decide +kernel
theorem e8ca_3654 : e8cert.CheckAt ⟨3654, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3654
def e8Ct_3655 : Fin 10 → Mat 10 := ![e8C_5160, e8C_2265, e8C_3505, e8C_3418, e8C_4539, e8C_2264, e8C_3719, e8C_3521, e8C_2268, e8C_4723]
def e8Kt_3655 : Fin 10 → Fin 10 → ℕ := ![e8K_5160, e8K_2265, e8K_3505, e8K_3418, e8K_4539, e8K_2264, e8K_3719, e8K_3521, e8K_2268, e8K_4723]
theorem e8ok_3655 : CheckData e8C_3655 e8K_3655 e8P_3655 e8G_3655 e8Ct_3655 e8Kt_3655 e8Q_3655 e8H_3655 := by
  decide +kernel
theorem e8ca_3655 : e8cert.CheckAt ⟨3655, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3655
def e8Ct_3656 : Fin 10 → Mat 10 := ![e8C_5161, e8C_3505, e8C_2265, e8C_3823, e8C_3445, e8C_2668, e8C_3724, e8C_3506, e8C_2269, e8C_2723]
def e8Kt_3656 : Fin 10 → Fin 10 → ℕ := ![e8K_5161, e8K_3505, e8K_2265, e8K_3823, e8K_3445, e8K_2668, e8K_3724, e8K_3506, e8K_2269, e8K_2723]
theorem e8ok_3656 : CheckData e8C_3656 e8K_3656 e8P_3656 e8G_3656 e8Ct_3656 e8Kt_3656 e8Q_3656 e8H_3656 := by
  decide +kernel
theorem e8ca_3656 : e8cert.CheckAt ⟨3656, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3656
def e8Ct_3657 : Fin 10 → Mat 10 := ![e8C_5162, e8C_4981, e8C_3823, e8C_2265, e8C_3451, e8C_2532, e8C_3725, e8C_4473, e8C_2270, e8C_2513]
def e8Kt_3657 : Fin 10 → Fin 10 → ℕ := ![e8K_5162, e8K_4981, e8K_3823, e8K_2265, e8K_3451, e8K_2532, e8K_3725, e8K_4473, e8K_2270, e8K_2513]
theorem e8ok_3657 : CheckData e8C_3657 e8K_3657 e8P_3657 e8G_3657 e8Ct_3657 e8Kt_3657 e8Q_3657 e8H_3657 := by
  decide +kernel
theorem e8ca_3657 : e8cert.CheckAt ⟨3657, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3657
def e8Ct_3658 : Fin 10 → Mat 10 := ![e8C_5163, e8C_3521, e8C_3523, e8C_3910, e8C_3450, e8C_3652, e8C_3726, e8C_2265, e8C_3670, e8C_3628]
def e8Kt_3658 : Fin 10 → Fin 10 → ℕ := ![e8K_5163, e8K_3521, e8K_3523, e8K_3910, e8K_3450, e8K_3652, e8K_3726, e8K_2265, e8K_3670, e8K_3628]
theorem e8ok_3658 : CheckData e8C_3658 e8K_3658 e8P_3658 e8G_3658 e8Ct_3658 e8Kt_3658 e8Q_3658 e8H_3658 := by
  decide +kernel
theorem e8ca_3658 : e8cert.CheckAt ⟨3658, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3658
def e8Ct_3659 : Fin 10 → Mat 10 := ![e8C_2268, e8C_2267, e8C_5164, e8C_4402, e8C_3154, e8C_2266, e8C_3729, e8C_2932, e8C_5160, e8C_4498]
def e8Kt_3659 : Fin 10 → Fin 10 → ℕ := ![e8K_2268, e8K_2267, e8K_5164, e8K_4402, e8K_3154, e8K_2266, e8K_3729, e8K_2932, e8K_5160, e8K_4498]
theorem e8ok_3659 : CheckData e8C_3659 e8K_3659 e8P_3659 e8G_3659 e8Ct_3659 e8Kt_3659 e8Q_3659 e8H_3659 := by
  decide +kernel
theorem e8ca_3659 : e8cert.CheckAt ⟨3659, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3659
def e8Ct_3660 : Fin 10 → Mat 10 := ![e8C_2269, e8C_5164, e8C_2267, e8C_5165, e8C_2413, e8C_2387, e8C_3735, e8C_5166, e8C_5161, e8C_4270]
def e8Kt_3660 : Fin 10 → Fin 10 → ℕ := ![e8K_2269, e8K_5164, e8K_2267, e8K_5165, e8K_2413, e8K_2387, e8K_3735, e8K_5166, e8K_5161, e8K_4270]
theorem e8ok_3660 : CheckData e8C_3660 e8K_3660 e8P_3660 e8G_3660 e8Ct_3660 e8Kt_3660 e8Q_3660 e8H_3660 := by
  decide +kernel
theorem e8ca_3660 : e8cert.CheckAt ⟨3660, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3660
def e8Ct_3661 : Fin 10 → Mat 10 := ![e8C_2270, e8C_4823, e8C_5165, e8C_2267, e8C_2839, e8C_2538, e8C_3736, e8C_4822, e8C_5162, e8C_4042]
def e8Kt_3661 : Fin 10 → Fin 10 → ℕ := ![e8K_2270, e8K_4823, e8K_5165, e8K_2267, e8K_2839, e8K_2538, e8K_3736, e8K_4822, e8K_5162, e8K_4042]
theorem e8ok_3661 : CheckData e8C_3661 e8K_3661 e8P_3661 e8G_3661 e8Ct_3661 e8Kt_3661 e8Q_3661 e8H_3661 := by
  decide +kernel
theorem e8ca_3661 : e8cert.CheckAt ⟨3661, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3661
def e8Ct_3662 : Fin 10 → Mat 10 := ![e8C_2271, e8C_2932, e8C_4491, e8C_4475, e8C_2840, e8C_3645, e8C_3737, e8C_2267, e8C_4486, e8C_5077]
def e8Kt_3662 : Fin 10 → Fin 10 → ℕ := ![e8K_2271, e8K_2932, e8K_4491, e8K_4475, e8K_2840, e8K_3645, e8K_3737, e8K_2267, e8K_4486, e8K_5077]
theorem e8ok_3662 : CheckData e8C_3662 e8K_3662 e8P_3662 e8G_3662 e8Ct_3662 e8Kt_3662 e8Q_3662 e8H_3662 := by
  decide +kernel
theorem e8ca_3662 : e8cert.CheckAt ⟨3662, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3662
def e8Ct_3663 : Fin 10 → Mat 10 := ![e8C_5164, e8C_2269, e8C_2268, e8C_4970, e8C_4323, e8C_2651, e8C_3741, e8C_3529, e8C_3505, e8C_4272]
def e8Kt_3663 : Fin 10 → Fin 10 → ℕ := ![e8K_5164, e8K_2269, e8K_2268, e8K_4970, e8K_4323, e8K_2651, e8K_3741, e8K_3529, e8K_3505, e8K_4272]
theorem e8ok_3663 : CheckData e8C_3663 e8K_3663 e8P_3663 e8G_3663 e8Ct_3663 e8Kt_3663 e8Q_3663 e8H_3663 := by
  decide +kernel
theorem e8ca_3663 : e8cert.CheckAt ⟨3663, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3663
def e8Ct_3664 : Fin 10 → Mat 10 := ![e8C_5165, e8C_4803, e8C_2270, e8C_2269, e8C_3446, e8C_3851, e8C_3749, e8C_4802, e8C_3823, e8C_2363]
def e8Kt_3664 : Fin 10 → Fin 10 → ℕ := ![e8K_5165, e8K_4803, e8K_2270, e8K_2269, e8K_3446, e8K_3851, e8K_3749, e8K_4802, e8K_3823, e8K_2363]
theorem e8ok_3664 : CheckData e8C_3664 e8K_3664 e8P_3664 e8G_3664 e8Ct_3664 e8Kt_3664 e8Q_3664 e8H_3664 := by
  decide +kernel
theorem e8ca_3664 : e8cert.CheckAt ⟨3664, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3664
def e8Ct_3665 : Fin 10 → Mat 10 := ![e8C_5166, e8C_3529, e8C_3668, e8C_5167, e8C_3444, e8C_2667, e8C_3750, e8C_2269, e8C_3530, e8C_2726]
def e8Kt_3665 : Fin 10 → Fin 10 → ℕ := ![e8K_5166, e8K_3529, e8K_3668, e8K_5167, e8K_3444, e8K_2667, e8K_3750, e8K_2269, e8K_3530, e8K_2726]
theorem e8ok_3665 : CheckData e8C_3665 e8K_3665 e8P_3665 e8G_3665 e8Ct_3665 e8Kt_3665 e8Q_3665 e8H_3665 := by
  decide +kernel
theorem e8ca_3665 : e8cert.CheckAt ⟨3665, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3665
def e8Ct_3666 : Fin 10 → Mat 10 := ![e8C_4823, e8C_2270, e8C_4803, e8C_3442, e8C_4439, e8C_4066, e8C_3751, e8C_3224, e8C_4981, e8C_4041]
def e8Kt_3666 : Fin 10 → Fin 10 → ℕ := ![e8K_4823, e8K_2270, e8K_4803, e8K_3442, e8K_4439, e8K_4066, e8K_3751, e8K_3224, e8K_4981, e8K_4041]
theorem e8ok_3666 : CheckData e8C_3666 e8K_3666 e8P_3666 e8G_3666 e8Ct_3666 e8Kt_3666 e8Q_3666 e8H_3666 := by
  decide +kernel
theorem e8ca_3666 : e8cert.CheckAt ⟨3666, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3666
def e8Ct_3667 : Fin 10 → Mat 10 := ![e8C_4822, e8C_3224, e8C_3223, e8C_3669, e8C_3453, e8C_2541, e8C_3752, e8C_2270, e8C_4454, e8C_2516]
def e8Kt_3667 : Fin 10 → Fin 10 → ℕ := ![e8K_4822, e8K_3224, e8K_3223, e8K_3669, e8K_3453, e8K_2541, e8K_3752, e8K_2270, e8K_4454, e8K_2516]
theorem e8ok_3667 : CheckData e8C_3667 e8K_3667 e8P_3667 e8G_3667 e8Ct_3667 e8Kt_3667 e8Q_3667 e8H_3667 := by
  decide +kernel
theorem e8ca_3667 : e8cert.CheckAt ⟨3667, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3667
def e8Ct_3668 : Fin 10 → Mat 10 := ![e8C_4491, e8C_2798, e8C_2271, e8C_4346, e8C_3447, e8C_3647, e8C_3753, e8C_3665, e8C_3542, e8C_3633]
def e8Kt_3668 : Fin 10 → Fin 10 → ℕ := ![e8K_4491, e8K_2798, e8K_2271, e8K_4346, e8K_3447, e8K_3647, e8K_3753, e8K_3665, e8K_3542, e8K_3633]
theorem e8ok_3668 : CheckData e8C_3668 e8K_3668 e8P_3668 e8G_3668 e8Ct_3668 e8Kt_3668 e8Q_3668 e8H_3668 := by
  decide +kernel
theorem e8ca_3668 : e8cert.CheckAt ⟨3668, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3668
def e8Ct_3669 : Fin 10 → Mat 10 := ![e8C_4475, e8C_2787, e8C_4346, e8C_2271, e8C_3449, e8C_3648, e8C_3754, e8C_3667, e8C_4338, e8C_3634]
def e8Kt_3669 : Fin 10 → Fin 10 → ℕ := ![e8K_4475, e8K_2787, e8K_4346, e8K_2271, e8K_3449, e8K_3648, e8K_3754, e8K_3667, e8K_4338, e8K_3634]
theorem e8ok_3669 : CheckData e8C_3669 e8K_3669 e8P_3669 e8G_3669 e8Ct_3669 e8Kt_3669 e8Q_3669 e8H_3669 := by
  decide +kernel
theorem e8ca_3669 : e8cert.CheckAt ⟨3669, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3669
def e8Ct_3670 : Fin 10 → Mat 10 := ![e8C_4486, e8C_2795, e8C_3565, e8C_4341, e8C_3448, e8C_3649, e8C_3755, e8C_3658, e8C_2271, e8C_3635]
def e8Kt_3670 : Fin 10 → Fin 10 → ℕ := ![e8K_4486, e8K_2795, e8K_3565, e8K_4341, e8K_3448, e8K_3649, e8K_3755, e8K_3658, e8K_2271, e8K_3635]
theorem e8ok_3670 : CheckData e8C_3670 e8K_3670 e8P_3670 e8G_3670 e8Ct_3670 e8Kt_3670 e8Q_3670 e8H_3670 := by
  decide +kernel
theorem e8ca_3670 : e8cert.CheckAt ⟨3670, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3670
def e8Ct_3671 : Fin 10 → Mat 10 := ![e8C_2272, e8C_3584, e8C_2343, e8C_2607, e8C_2341, e8C_5082, e8C_3582, e8C_3637, e8C_5138, e8C_3543]
def e8Kt_3671 : Fin 10 → Fin 10 → ℕ := ![e8K_2272, e8K_3584, e8K_2343, e8K_2607, e8K_2341, e8K_5082, e8K_3582, e8K_3637, e8K_5138, e8K_3543]
theorem e8ok_3671 : CheckData e8C_3671 e8K_3671 e8P_3671 e8G_3671 e8Ct_3671 e8Kt_3671 e8Q_3671 e8H_3671 := by
  decide +kernel
theorem e8ca_3671 : e8cert.CheckAt ⟨3671, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3671
def e8Ct_3672 : Fin 10 → Mat 10 := ![e8C_3584, e8C_2272, e8C_2728, e8C_3369, e8C_2605, e8C_4735, e8C_3583, e8C_3638, e8C_5168, e8C_3158]
def e8Kt_3672 : Fin 10 → Fin 10 → ℕ := ![e8K_3584, e8K_2272, e8K_2728, e8K_3369, e8K_2605, e8K_4735, e8K_3583, e8K_3638, e8K_5168, e8K_3158]
theorem e8ok_3672 : CheckData e8C_3672 e8K_3672 e8P_3672 e8G_3672 e8Ct_3672 e8Kt_3672 e8Q_3672 e8H_3672 := by
  decide +kernel
theorem e8ca_3672 : e8cert.CheckAt ⟨3672, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3672
def e8Ct_3673 : Fin 10 → Mat 10 := ![e8C_5138, e8C_5168, e8C_2715, e8C_2917, e8C_2606, e8C_3681, e8C_3584, e8C_3639, e8C_2272, e8C_2772]
def e8Kt_3673 : Fin 10 → Fin 10 → ℕ := ![e8K_5138, e8K_5168, e8K_2715, e8K_2917, e8K_2606, e8K_3681, e8K_3584, e8K_3639, e8K_2272, e8K_2772]
theorem e8ok_3673 : CheckData e8C_3673 e8K_3673 e8P_3673 e8G_3673 e8Ct_3673 e8Kt_3673 e8Q_3673 e8H_3673 := by
  decide +kernel
theorem e8ca_3673 : e8cert.CheckAt ⟨3673, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3673
def e8Ct_3674 : Fin 10 → Mat 10 := ![e8C_5169, e8C_5170, e8C_2663, e8C_2408, e8C_2394, e8C_3677, e8C_2385, e8C_3640, e8C_2772, e8C_2273]
def e8Kt_3674 : Fin 10 → Fin 10 → ℕ := ![e8K_5169, e8K_5170, e8K_2663, e8K_2408, e8K_2394, e8K_3677, e8K_2385, e8K_3640, e8K_2772, e8K_2273]
theorem e8ok_3674 : CheckData e8C_3674 e8K_3674 e8P_3674 e8G_3674 e8Ct_3674 e8Kt_3674 e8Q_3674 e8H_3674 := by
  decide +kernel
theorem e8ca_3674 : e8cert.CheckAt ⟨3674, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3674
def e8Ct_3675 : Fin 10 → Mat 10 := ![e8C_2274, e8C_5171, e8C_3864, e8C_4074, e8C_2842, e8C_5172, e8C_3682, e8C_3641, e8C_2275, e8C_3545]
def e8Kt_3675 : Fin 10 → Fin 10 → ℕ := ![e8K_2274, e8K_5171, e8K_3864, e8K_4074, e8K_2842, e8K_5172, e8K_3682, e8K_3641, e8K_2275, e8K_3545]
theorem e8ok_3675 : CheckData e8C_3675 e8K_3675 e8P_3675 e8G_3675 e8Ct_3675 e8Kt_3675 e8Q_3675 e8H_3675 := by
  decide +kernel
theorem e8ca_3675 : e8cert.CheckAt ⟨3675, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3675
def e8Ct_3676 : Fin 10 → Mat 10 := ![e8C_5171, e8C_2274, e8C_4181, e8C_4882, e8C_4545, e8C_5173, e8C_3683, e8C_3642, e8C_2276, e8C_3160]
def e8Kt_3676 : Fin 10 → Fin 10 → ℕ := ![e8K_5171, e8K_2274, e8K_4181, e8K_4882, e8K_4545, e8K_5173, e8K_3683, e8K_3642, e8K_2276, e8K_3160]
theorem e8ok_3676 : CheckData e8C_3676 e8K_3676 e8P_3676 e8G_3676 e8Ct_3676 e8Kt_3676 e8Q_3676 e8H_3676 := by
  decide +kernel
theorem e8ca_3676 : e8cert.CheckAt ⟨3676, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3676
def e8Ct_3677 : Fin 10 → Mat 10 := ![e8C_5172, e8C_5173, e8C_4195, e8C_3911, e8C_3460, e8C_2274, e8C_3684, e8C_3643, e8C_3681, e8C_3674]
def e8Kt_3677 : Fin 10 → Fin 10 → ℕ := ![e8K_5172, e8K_5173, e8K_4195, e8K_3911, e8K_3460, e8K_2274, e8K_3684, e8K_3643, e8K_3681, e8K_3674]
theorem e8ok_3677 : CheckData e8C_3677 e8K_3677 e8P_3677 e8G_3677 e8Ct_3677 e8Kt_3677 e8Q_3677 e8H_3677 := by
  decide +kernel
theorem e8ca_3677 : e8cert.CheckAt ⟨3677, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3677
def e8Ct_3678 : Fin 10 → Mat 10 := ![e8C_2276, e8C_2275, e8C_3877, e8C_4883, e8C_3161, e8C_5174, e8C_2282, e8C_3644, e8C_5171, e8C_4666]
def e8Kt_3678 : Fin 10 → Fin 10 → ℕ := ![e8K_2276, e8K_2275, e8K_3877, e8K_4883, e8K_3161, e8K_5174, e8K_2282, e8K_3644, e8K_5171, e8K_4666]
theorem e8ok_3678 : CheckData e8C_3678 e8K_3678 e8P_3678 e8G_3678 e8Ct_3678 e8Kt_3678 e8Q_3678 e8H_3678 := by
  decide +kernel
theorem e8ca_3678 : e8cert.CheckAt ⟨3678, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3678
def e8Ct_3679 : Fin 10 → Mat 10 := ![e8C_2277, e8C_5174, e8C_4161, e8C_4143, e8C_2843, e8C_2275, e8C_3694, e8C_3645, e8C_5175, e8C_5082]
def e8Kt_3679 : Fin 10 → Fin 10 → ℕ := ![e8K_2277, e8K_5174, e8K_4161, e8K_4143, e8K_2843, e8K_2275, e8K_3694, e8K_3645, e8K_5175, e8K_5082]
theorem e8ok_3679 : CheckData e8C_3679 e8K_3679 e8P_3679 e8G_3679 e8Ct_3679 e8Kt_3679 e8Q_3679 e8H_3679 := by
  decide +kernel
theorem e8ca_3679 : e8cert.CheckAt ⟨3679, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3679
def e8Ct_3680 : Fin 10 → Mat 10 := ![e8C_5174, e8C_2277, e8C_4279, e8C_3246, e8C_4544, e8C_2276, e8C_3697, e8C_3646, e8C_4842, e8C_4735]
def e8Kt_3680 : Fin 10 → Fin 10 → ℕ := ![e8K_5174, e8K_2277, e8K_4279, e8K_3246, e8K_4544, e8K_2276, e8K_3697, e8K_3646, e8K_4842, e8K_4735]
theorem e8ok_3680 : CheckData e8C_3680 e8K_3680 e8P_3680 e8G_3680 e8Ct_3680 e8Kt_3680 e8Q_3680 e8H_3680 := by
  decide +kernel
theorem e8ca_3680 : e8cert.CheckAt ⟨3680, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3680
def e8Ct_3681 : Fin 10 → Mat 10 := ![e8C_5175, e8C_4842, e8C_4256, e8C_4466, e8C_3459, e8C_3677, e8C_3704, e8C_3649, e8C_2277, e8C_3673]
def e8Kt_3681 : Fin 10 → Fin 10 → ℕ := ![e8K_5175, e8K_4842, e8K_4256, e8K_4466, e8K_3459, e8K_3677, e8K_3704, e8K_3649, e8K_2277, e8K_3673]
theorem e8ok_3681 : CheckData e8C_3681 e8K_3681 e8P_3681 e8G_3681 e8Ct_3681 e8Kt_3681 e8Q_3681 e8H_3681 := by
  decide +kernel
theorem e8ca_3681 : e8cert.CheckAt ⟨3681, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3681
def e8Ct_3682 : Fin 10 → Mat 10 := ![e8C_2278, e8C_5176, e8C_3868, e8C_4080, e8C_2844, e8C_5177, e8C_2279, e8C_3705, e8C_3675, e8C_3548]
def e8Kt_3682 : Fin 10 → Fin 10 → ℕ := ![e8K_2278, e8K_5176, e8K_3868, e8K_4080, e8K_2844, e8K_5177, e8K_2279, e8K_3705, e8K_3675, e8K_3548]
theorem e8ok_3682 : CheckData e8C_3682 e8K_3682 e8P_3682 e8G_3682 e8Ct_3682 e8Kt_3682 e8Q_3682 e8H_3682 := by
  decide +kernel
theorem e8ca_3682 : e8cert.CheckAt ⟨3682, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3682
def e8Ct_3683 : Fin 10 → Mat 10 := ![e8C_5176, e8C_2278, e8C_4182, e8C_4884, e8C_4546, e8C_5178, e8C_2280, e8C_3706, e8C_3676, e8C_3163]
def e8Kt_3683 : Fin 10 → Fin 10 → ℕ := ![e8K_5176, e8K_2278, e8K_4182, e8K_4884, e8K_4546, e8K_5178, e8K_2280, e8K_3706, e8K_3676, e8K_3163]
theorem e8ok_3683 : CheckData e8C_3683 e8K_3683 e8P_3683 e8G_3683 e8Ct_3683 e8Kt_3683 e8Q_3683 e8H_3683 := by
  decide +kernel
theorem e8ca_3683 : e8cert.CheckAt ⟨3683, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3683
def e8Ct_3684 : Fin 10 → Mat 10 := ![e8C_5177, e8C_5178, e8C_2664, e8C_2409, e8C_3461, e8C_2278, e8C_3690, e8C_2386, e8C_3677, e8C_2385]
def e8Kt_3684 : Fin 10 → Fin 10 → ℕ := ![e8K_5177, e8K_5178, e8K_2664, e8K_2409, e8K_3461, e8K_2278, e8K_3690, e8K_2386, e8K_3677, e8K_2385]
theorem e8ok_3684 : CheckData e8C_3684 e8K_3684 e8P_3684 e8G_3684 e8Ct_3684 e8Kt_3684 e8Q_3684 e8H_3684 := by
  decide +kernel
theorem e8ca_3684 : e8cert.CheckAt ⟨3684, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3684
def e8Ct_3685 : Fin 10 → Mat 10 := ![e8C_2280, e8C_2279, e8C_3878, e8C_4885, e8C_3164, e8C_5179, e8C_5176, e8C_3707, e8C_2282, e8C_4669]
def e8Kt_3685 : Fin 10 → Fin 10 → ℕ := ![e8K_2280, e8K_2279, e8K_3878, e8K_4885, e8K_3164, e8K_5179, e8K_5176, e8K_3707, e8K_2282, e8K_4669]
theorem e8ok_3685 : CheckData e8C_3685 e8K_3685 e8P_3685 e8G_3685 e8Ct_3685 e8Kt_3685 e8Q_3685 e8H_3685 := by
  decide +kernel
theorem e8ca_3685 : e8cert.CheckAt ⟨3685, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3685
def e8Ct_3686 : Fin 10 → Mat 10 := ![e8C_2281, e8C_5179, e8C_5150, e8C_5180, e8C_2845, e8C_2279, e8C_5181, e8C_3708, e8C_2283, e8C_5087]
def e8Kt_3686 : Fin 10 → Fin 10 → ℕ := ![e8K_2281, e8K_5179, e8K_5150, e8K_5180, e8K_2845, e8K_2279, e8K_5181, e8K_3708, e8K_2283, e8K_5087]
theorem e8ok_3686 : CheckData e8C_3686 e8K_3686 e8P_3686 e8G_3686 e8Ct_3686 e8Kt_3686 e8Q_3686 e8H_3686 := by
  decide +kernel
theorem e8ca_3686 : e8cert.CheckAt ⟨3686, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3686
def e8Ct_3687 : Fin 10 → Mat 10 := ![e8C_5179, e8C_2281, e8C_5182, e8C_5183, e8C_4534, e8C_2280, e8C_5184, e8C_3709, e8C_2284, e8C_4740]
def e8Kt_3687 : Fin 10 → Fin 10 → ℕ := ![e8K_5179, e8K_2281, e8K_5182, e8K_5183, e8K_4534, e8K_2280, e8K_5184, e8K_3709, e8K_2284, e8K_4740]
theorem e8ok_3687 : CheckData e8C_3687 e8K_3687 e8P_3687 e8G_3687 e8Ct_3687 e8Kt_3687 e8Q_3687 e8H_3687 := by
  decide +kernel
theorem e8ca_3687 : e8cert.CheckAt ⟨3687, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3687
def e8Ct_3688 : Fin 10 → Mat 10 := ![e8C_5150, e8C_5182, e8C_2281, e8C_5185, e8C_3413, e8C_2661, e8C_5186, e8C_3710, e8C_2285, e8C_2704]
def e8Kt_3688 : Fin 10 → Fin 10 → ℕ := ![e8K_5150, e8K_5182, e8K_2281, e8K_5185, e8K_3413, e8K_2661, e8K_5186, e8K_3710, e8K_2285, e8K_2704]
theorem e8ok_3688 : CheckData e8C_3688 e8K_3688 e8P_3688 e8G_3688 e8Ct_3688 e8Kt_3688 e8Q_3688 e8H_3688 := by
  decide +kernel
theorem e8ca_3688 : e8cert.CheckAt ⟨3688, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3688
def e8Ct_3689 : Fin 10 → Mat 10 := ![e8C_5180, e8C_5187, e8C_5185, e8C_2281, e8C_3433, e8C_2557, e8C_5188, e8C_3711, e8C_2286, e8C_2480]
def e8Kt_3689 : Fin 10 → Fin 10 → ℕ := ![e8K_5180, e8K_5187, e8K_5185, e8K_2281, e8K_3433, e8K_2557, e8K_5188, e8K_3711, e8K_2286, e8K_2480]
theorem e8ok_3689 : CheckData e8C_3689 e8K_3689 e8P_3689 e8G_3689 e8Ct_3689 e8Kt_3689 e8Q_3689 e8H_3689 := by
  decide +kernel
theorem e8ca_3689 : e8cert.CheckAt ⟨3689, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3689
def e8Ct_3690 : Fin 10 → Mat 10 := ![e8C_5181, e8C_5184, e8C_4197, e8C_3914, e8C_3432, e8C_3684, e8C_2281, e8C_3712, e8C_3704, e8C_3588]
def e8Kt_3690 : Fin 10 → Fin 10 → ℕ := ![e8K_5181, e8K_5184, e8K_4197, e8K_3914, e8K_3432, e8K_3684, e8K_2281, e8K_3712, e8K_3704, e8K_3588]
theorem e8ok_3690 : CheckData e8C_3690 e8K_3690 e8P_3690 e8G_3690 e8Ct_3690 e8Kt_3690 e8Q_3690 e8H_3690 := by
  decide +kernel
theorem e8ca_3690 : e8cert.CheckAt ⟨3690, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3690
def e8Ct_3691 : Fin 10 → Mat 10 := ![e8C_2284, e8C_2283, e8C_5189, e8C_5190, e8C_3166, e8C_2282, e8C_4699, e8C_2298, e8C_5179, e8C_4698]
def e8Kt_3691 : Fin 10 → Fin 10 → ℕ := ![e8K_2284, e8K_2283, e8K_5189, e8K_5190, e8K_3166, e8K_2282, e8K_4699, e8K_2298, e8K_5179, e8K_4698]
theorem e8ok_3691 : CheckData e8C_3691 e8K_3691 e8P_3691 e8G_3691 e8Ct_3691 e8Kt_3691 e8Q_3691 e8H_3691 := by
  decide +kernel
theorem e8ca_3691 : e8cert.CheckAt ⟨3691, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3691
def e8Ct_3692 : Fin 10 → Mat 10 := ![e8C_2285, e8C_5189, e8C_2283, e8C_5191, e8C_2399, e8C_2384, e8C_5144, e8C_2299, e8C_5150, e8C_4235]
def e8Kt_3692 : Fin 10 → Fin 10 → ℕ := ![e8K_2285, e8K_5189, e8K_2283, e8K_5191, e8K_2399, e8K_2384, e8K_5144, e8K_2299, e8K_5150, e8K_4235]
theorem e8ok_3692 : CheckData e8C_3692 e8K_3692 e8P_3692 e8G_3692 e8Ct_3692 e8Kt_3692 e8Q_3692 e8H_3692 := by
  decide +kernel
theorem e8ca_3692 : e8cert.CheckAt ⟨3692, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3692
def e8Ct_3693 : Fin 10 → Mat 10 := ![e8C_2286, e8C_5192, e8C_5191, e8C_2283, e8C_2846, e8C_2563, e8C_5193, e8C_2300, e8C_5180, e8C_3997]
def e8Kt_3693 : Fin 10 → Fin 10 → ℕ := ![e8K_2286, e8K_5192, e8K_5191, e8K_2283, e8K_2846, e8K_2563, e8K_5193, e8K_2300, e8K_5180, e8K_3997]
theorem e8ok_3693 : CheckData e8C_3693 e8K_3693 e8P_3693 e8G_3693 e8Ct_3693 e8Kt_3693 e8Q_3693 e8H_3693 := by
  decide +kernel
theorem e8ca_3693 : e8cert.CheckAt ⟨3693, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3693
def e8Ct_3694 : Fin 10 → Mat 10 := ![e8C_2287, e8C_4699, e8C_4795, e8C_4692, e8C_2847, e8C_3679, e8C_2283, e8C_3737, e8C_4761, e8C_3134]
def e8Kt_3694 : Fin 10 → Fin 10 → ℕ := ![e8K_2287, e8K_4699, e8K_4795, e8K_4692, e8K_2847, e8K_3679, e8K_2283, e8K_3737, e8K_4761, e8K_3134]
theorem e8ok_3694 : CheckData e8C_3694 e8K_3694 e8P_3694 e8G_3694 e8Ct_3694 e8Kt_3694 e8Q_3694 e8H_3694 := by
  decide +kernel
theorem e8ca_3694 : e8cert.CheckAt ⟨3694, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3694
def e8Ct_3695 : Fin 10 → Mat 10 := ![e8C_5189, e8C_2285, e8C_2284, e8C_5194, e8C_4311, e8C_2648, e8C_5195, e8C_2302, e8C_5182, e8C_4238]
def e8Kt_3695 : Fin 10 → Fin 10 → ℕ := ![e8K_5189, e8K_2285, e8K_2284, e8K_5194, e8K_4311, e8K_2648, e8K_5195, e8K_2302, e8K_5182, e8K_4238]
theorem e8ok_3695 : CheckData e8C_3695 e8K_3695 e8P_3695 e8G_3695 e8Ct_3695 e8Kt_3695 e8Q_3695 e8H_3695 := by
  decide +kernel
theorem e8ca_3695 : e8cert.CheckAt ⟨3695, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3695
def e8Ct_3696 : Fin 10 → Mat 10 := ![e8C_5190, e8C_3700, e8C_5194, e8C_2284, e8C_4535, e8C_3286, e8C_4126, e8C_2303, e8C_5183, e8C_4864]
def e8Kt_3696 : Fin 10 → Fin 10 → ℕ := ![e8K_5190, e8K_3700, e8K_5194, e8K_2284, e8K_4535, e8K_3286, e8K_4126, e8K_2303, e8K_5183, e8K_4864]
theorem e8ok_3696 : CheckData e8C_3696 e8K_3696 e8P_3696 e8G_3696 e8Ct_3696 e8Kt_3696 e8Q_3696 e8H_3696 := by
  decide +kernel
theorem e8ca_3696 : e8cert.CheckAt ⟨3696, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3696
def e8Ct_3697 : Fin 10 → Mat 10 := ![e8C_4699, e8C_2287, e8C_4064, e8C_2588, e8C_4533, e8C_3680, e8C_2284, e8C_2599, e8C_4123, e8C_4129]
def e8Kt_3697 : Fin 10 → Fin 10 → ℕ := ![e8K_4699, e8K_2287, e8K_4064, e8K_2588, e8K_4533, e8K_3680, e8K_2284, e8K_2599, e8K_4123, e8K_4129]
theorem e8ok_3697 : CheckData e8C_3697 e8K_3697 e8P_3697 e8G_3697 e8Ct_3697 e8Kt_3697 e8Q_3697 e8H_3697 := by
  decide +kernel
theorem e8ca_3697 : e8cert.CheckAt ⟨3697, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3697
def e8Ct_3698 : Fin 10 → Mat 10 := ![e8C_5191, e8C_5196, e8C_2286, e8C_2285, e8C_3414, e8C_4097, e8C_5197, e8C_2305, e8C_5185, e8C_2484]
def e8Kt_3698 : Fin 10 → Fin 10 → ℕ := ![e8K_5191, e8K_5196, e8K_2286, e8K_2285, e8K_3414, e8K_4097, e8K_5197, e8K_2305, e8K_5185, e8K_2484]
theorem e8ok_3698 : CheckData e8C_3698 e8K_3698 e8P_3698 e8G_3698 e8Ct_3698 e8Kt_3698 e8Q_3698 e8H_3698 := by
  decide +kernel
theorem e8ca_3698 : e8cert.CheckAt ⟨3698, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3698
def e8Ct_3699 : Fin 10 → Mat 10 := ![e8C_5144, e8C_5195, e8C_3702, e8C_4796, e8C_3412, e8C_2660, e8C_2285, e8C_3746, e8C_5198, e8C_2707]
def e8Kt_3699 : Fin 10 → Fin 10 → ℕ := ![e8K_5144, e8K_5195, e8K_3702, e8K_4796, e8K_3412, e8K_2660, e8K_2285, e8K_3746, e8K_5198, e8K_2707]
theorem e8ok_3699 : CheckData e8C_3699 e8K_3699 e8P_3699 e8G_3699 e8Ct_3699 e8Kt_3699 e8Q_3699 e8H_3699 := by
  decide +kernel
theorem e8ca_3699 : e8cert.CheckAt ⟨3699, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3699

theorem e8chunk73 : ∀ (i : ℕ) (h : i < 5739), 3650 ≤ i → i < 3700 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3650, e8ca_3651, e8ca_3652, e8ca_3653, e8ca_3654, e8ca_3655, e8ca_3656, e8ca_3657, e8ca_3658, e8ca_3659, e8ca_3660, e8ca_3661, e8ca_3662, e8ca_3663, e8ca_3664, e8ca_3665, e8ca_3666, e8ca_3667, e8ca_3668, e8ca_3669, e8ca_3670, e8ca_3671, e8ca_3672, e8ca_3673, e8ca_3674, e8ca_3675, e8ca_3676, e8ca_3677, e8ca_3678, e8ca_3679, e8ca_3680, e8ca_3681, e8ca_3682, e8ca_3683, e8ca_3684, e8ca_3685, e8ca_3686, e8ca_3687, e8ca_3688, e8ca_3689, e8ca_3690, e8ca_3691, e8ca_3692, e8ca_3693, e8ca_3694, e8ca_3695, e8ca_3696, e8ca_3697, e8ca_3698, e8ca_3699]

end QuiverMutation.COQ3
