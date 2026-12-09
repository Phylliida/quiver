import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3800–3849 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3800 : Fin 10 → Mat 10 := ![e8C_3331, e8C_3333, e8C_3764, e8C_2335, e8C_3474, e8C_3594, e8C_2628, e8C_3820, e8C_3981, e8C_2609]
def e8Kt_3800 : Fin 10 → Fin 10 → ℕ := ![e8K_3331, e8K_3333, e8K_3764, e8K_2335, e8K_3474, e8K_3594, e8K_2628, e8K_3820, e8K_3981, e8K_2609]
theorem e8ok_3800 : CheckData e8C_3800 e8K_3800 e8P_3800 e8G_3800 e8Ct_3800 e8Kt_3800 e8Q_3800 e8H_3800 := by
  decide +kernel
theorem e8ca_3800 : e8cert.CheckAt ⟨3800, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3800
def e8Ct_3801 : Fin 10 → Mat 10 := ![e8C_3389, e8C_4159, e8C_5264, e8C_4780, e8C_3473, e8C_3595, e8C_3795, e8C_3821, e8C_2335, e8C_3791]
def e8Kt_3801 : Fin 10 → Fin 10 → ℕ := ![e8K_3389, e8K_4159, e8K_5264, e8K_4780, e8K_3473, e8K_3595, e8K_3795, e8K_3821, e8K_2335, e8K_3791]
theorem e8ok_3801 : CheckData e8C_3801 e8K_3801 e8P_3801 e8G_3801 e8Ct_3801 e8Kt_3801 e8Q_3801 e8H_3801 := by
  decide +kernel
theorem e8ca_3801 : e8cert.CheckAt ⟨3801, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3801
def e8Ct_3802 : Fin 10 → Mat 10 := ![e8C_2336, e8C_5265, e8C_2373, e8C_2899, e8C_2876, e8C_5125, e8C_5266, e8C_2337, e8C_3793, e8C_3769]
def e8Kt_3802 : Fin 10 → Fin 10 → ℕ := ![e8K_2336, e8K_5265, e8K_2373, e8K_2899, e8K_2876, e8K_5125, e8K_5266, e8K_2337, e8K_3793, e8K_3769]
theorem e8ok_3802 : CheckData e8C_3802 e8K_3802 e8P_3802 e8G_3802 e8Ct_3802 e8Kt_3802 e8Q_3802 e8H_3802 := by
  decide +kernel
theorem e8ca_3802 : e8cert.CheckAt ⟨3802, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3802
def e8Ct_3803 : Fin 10 → Mat 10 := ![e8C_5265, e8C_2336, e8C_4278, e8C_4949, e8C_4595, e8C_3597, e8C_5267, e8C_2338, e8C_3794, e8C_3209]
def e8Kt_3803 : Fin 10 → Fin 10 → ℕ := ![e8K_5265, e8K_2336, e8K_4278, e8K_4949, e8K_4595, e8K_3597, e8K_5267, e8K_2338, e8K_3794, e8K_3209]
theorem e8ok_3803 : CheckData e8C_3803 e8K_3803 e8P_3803 e8G_3803 e8Ct_3803 e8Kt_3803 e8Q_3803 e8H_3803 := by
  decide +kernel
theorem e8ca_3803 : e8cert.CheckAt ⟨3803, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3803
def e8Ct_3804 : Fin 10 → Mat 10 := ![e8C_5266, e8C_5267, e8C_2669, e8C_2416, e8C_3476, e8C_3598, e8C_2336, e8C_3810, e8C_3795, e8C_2387]
def e8Kt_3804 : Fin 10 → Fin 10 → ℕ := ![e8K_5266, e8K_5267, e8K_2669, e8K_2416, e8K_3476, e8K_3598, e8K_2336, e8K_3810, e8K_3795, e8K_2387]
theorem e8ok_3804 : CheckData e8C_3804 e8K_3804 e8P_3804 e8G_3804 e8Ct_3804 e8Kt_3804 e8Q_3804 e8H_3804 := by
  decide +kernel
theorem e8ca_3804 : e8cert.CheckAt ⟨3804, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3804
def e8Ct_3805 : Fin 10 → Mat 10 := ![e8C_2338, e8C_2337, e8C_3865, e8C_4832, e8C_3210, e8C_5128, e8C_5038, e8C_5265, e8C_2340, e8C_4778]
def e8Kt_3805 : Fin 10 → Fin 10 → ℕ := ![e8K_2338, e8K_2337, e8K_3865, e8K_4832, e8K_3210, e8K_5128, e8K_5038, e8K_5265, e8K_2340, e8K_4778]
theorem e8ok_3805 : CheckData e8C_3805 e8K_3805 e8P_3805 e8G_3805 e8Ct_3805 e8Kt_3805 e8Q_3805 e8H_3805 := by
  decide +kernel
theorem e8ca_3805 : e8cert.CheckAt ⟨3805, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3805
def e8Ct_3806 : Fin 10 → Mat 10 := ![e8C_2339, e8C_5038, e8C_3637, e8C_4379, e8C_2877, e8C_5102, e8C_2337, e8C_5244, e8C_2341, e8C_5063]
def e8Kt_3806 : Fin 10 → Fin 10 → ℕ := ![e8K_2339, e8K_5038, e8K_3637, e8K_4379, e8K_2877, e8K_5102, e8K_2337, e8K_5244, e8K_2341, e8K_5063]
theorem e8ok_3806 : CheckData e8C_3806 e8K_3806 e8P_3806 e8G_3806 e8Ct_3806 e8Kt_3806 e8Q_3806 e8H_3806 := by
  decide +kernel
theorem e8ca_3806 : e8cert.CheckAt ⟨3806, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3806
def e8Ct_3807 : Fin 10 → Mat 10 := ![e8C_5038, e8C_2339, e8C_5109, e8C_3500, e8C_4592, e8C_3602, e8C_2338, e8C_5107, e8C_2342, e8C_4793]
def e8Kt_3807 : Fin 10 → Fin 10 → ℕ := ![e8K_5038, e8K_2339, e8K_5109, e8K_3500, e8K_4592, e8K_3602, e8K_2338, e8K_5107, e8K_2342, e8K_4793]
theorem e8ok_3807 : CheckData e8C_3807 e8K_3807 e8P_3807 e8G_3807 e8Ct_3807 e8Kt_3807 e8Q_3807 e8H_3807 := by
  decide +kernel
theorem e8ca_3807 : e8cert.CheckAt ⟨3807, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3807
def e8Ct_3808 : Fin 10 → Mat 10 := ![e8C_3637, e8C_5109, e8C_2339, e8C_5268, e8C_3463, e8C_3603, e8C_2727, e8C_4266, e8C_2343, e8C_2736]
def e8Kt_3808 : Fin 10 → Fin 10 → ℕ := ![e8K_3637, e8K_5109, e8K_2339, e8K_5268, e8K_3463, e8K_3603, e8K_2727, e8K_4266, e8K_2343, e8K_2736]
theorem e8ok_3808 : CheckData e8C_3808 e8K_3808 e8P_3808 e8G_3808 e8Ct_3808 e8Kt_3808 e8Q_3808 e8H_3808 := by
  decide +kernel
theorem e8ca_3808 : e8cert.CheckAt ⟨3808, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3808
def e8Ct_3809 : Fin 10 → Mat 10 := ![e8C_4379, e8C_4967, e8C_5268, e8C_2339, e8C_3469, e8C_3604, e8C_2632, e8C_4471, e8C_2344, e8C_2619]
def e8Kt_3809 : Fin 10 → Fin 10 → ℕ := ![e8K_4379, e8K_4967, e8K_5268, e8K_2339, e8K_3469, e8K_3604, e8K_2632, e8K_4471, e8K_2344, e8K_2619]
theorem e8ok_3809 : CheckData e8C_3809 e8K_3809 e8P_3809 e8G_3809 e8Ct_3809 e8Kt_3809 e8Q_3809 e8H_3809 := by
  decide +kernel
theorem e8ca_3809 : e8cert.CheckAt ⟨3809, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3809
def e8Ct_3810 : Fin 10 → Mat 10 := ![e8C_5244, e8C_5107, e8C_4206, e8C_3930, e8C_3468, e8C_3605, e8C_3804, e8C_2339, e8C_3821, e8C_3782]
def e8Kt_3810 : Fin 10 → Fin 10 → ℕ := ![e8K_5244, e8K_5107, e8K_4206, e8K_3930, e8K_3468, e8K_3605, e8K_3804, e8K_2339, e8K_3821, e8K_3782]
theorem e8ok_3810 : CheckData e8C_3810 e8K_3810 e8P_3810 e8G_3810 e8Ct_3810 e8Kt_3810 e8Q_3810 e8H_3810 := by
  decide +kernel
theorem e8ca_3810 : e8cert.CheckAt ⟨3810, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3810
def e8Ct_3811 : Fin 10 → Mat 10 := ![e8C_2342, e8C_2341, e8C_3584, e8C_3900, e8C_3212, e8C_2917, e8C_2340, e8C_2920, e8C_5038, e8C_5123]
def e8Kt_3811 : Fin 10 → Fin 10 → ℕ := ![e8K_2342, e8K_2341, e8K_3584, e8K_3900, e8K_3212, e8K_2917, e8K_2340, e8K_2920, e8K_5038, e8K_5123]
theorem e8ok_3811 : CheckData e8C_3811 e8K_3811 e8P_3811 e8G_3811 e8Ct_3811 e8Kt_3811 e8Q_3811 e8H_3811 := by
  decide +kernel
theorem e8ca_3811 : e8cert.CheckAt ⟨3811, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3811
def e8Ct_3812 : Fin 10 → Mat 10 := ![e8C_2344, e8C_5141, e8C_5082, e8C_2341, e8C_2878, e8C_4452, e8C_2636, e8C_4362, e8C_4379, e8C_4154]
def e8Kt_3812 : Fin 10 → Fin 10 → ℕ := ![e8K_2344, e8K_5141, e8K_5082, e8K_2341, e8K_2878, e8K_4452, e8K_2636, e8K_4362, e8K_4379, e8K_4154]
theorem e8ok_3812 : CheckData e8C_3812 e8K_3812 e8P_3812 e8G_3812 e8Ct_3812 e8Kt_3812 e8Q_3812 e8H_3812 := by
  decide +kernel
theorem e8ca_3812 : e8cert.CheckAt ⟨3812, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3812
def e8Ct_3813 : Fin 10 → Mat 10 := ![e8C_2345, e8C_2920, e8C_3988, e8C_2906, e8C_2879, e8C_2824, e8C_3797, e8C_2341, e8C_4405, e8C_4941]
def e8Kt_3813 : Fin 10 → Fin 10 → ℕ := ![e8K_2345, e8K_2920, e8K_3988, e8K_2906, e8K_2879, e8K_2824, e8K_3797, e8K_2341, e8K_4405, e8K_4941]
theorem e8ok_3813 : CheckData e8C_3813 e8K_3813 e8P_3813 e8G_3813 e8Ct_3813 e8Kt_3813 e8Q_3813 e8H_3813 := by
  decide +kernel
theorem e8ca_3813 : e8cert.CheckAt ⟨3813, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3813
def e8Ct_3814 : Fin 10 → Mat 10 := ![e8C_3900, e8C_3817, e8C_3566, e8C_2342, e8C_3924, e8C_3614, e8C_3381, e8C_2437, e8C_3500, e8C_2402]
def e8Kt_3814 : Fin 10 → Fin 10 → ℕ := ![e8K_3900, e8K_3817, e8K_3566, e8K_2342, e8K_3924, e8K_3614, e8K_3381, e8K_2437, e8K_3500, e8K_2402]
theorem e8ok_3814 : CheckData e8C_3814 e8K_3814 e8P_3814 e8G_3814 e8Ct_3814 e8Kt_3814 e8Q_3814 e8H_3814 := by
  decide +kernel
theorem e8ca_3814 : e8cert.CheckAt ⟨3814, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3814
def e8Ct_3815 : Fin 10 → Mat 10 := ![e8C_2920, e8C_2345, e8C_2468, e8C_2469, e8C_4037, e8C_3615, e8C_3798, e8C_2342, e8C_3817, e8C_3818]
def e8Kt_3815 : Fin 10 → Fin 10 → ℕ := ![e8K_2920, e8K_2345, e8K_2468, e8K_2469, e8K_4037, e8K_3615, e8K_3798, e8K_2342, e8K_3817, e8K_3818]
theorem e8ok_3815 : CheckData e8C_3815 e8K_3815 e8P_3815 e8G_3815 e8Ct_3815 e8Kt_3815 e8Q_3815 e8H_3815 := by
  decide +kernel
theorem e8ca_3815 : e8cert.CheckAt ⟨3815, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3815
def e8Ct_3816 : Fin 10 → Mat 10 := ![e8C_5082, e8C_5107, e8C_2344, e8C_2343, e8C_3464, e8C_3616, e8C_4161, e8C_4793, e8C_5268, e8C_2623]
def e8Kt_3816 : Fin 10 → Fin 10 → ℕ := ![e8K_5082, e8K_5107, e8K_2344, e8K_2343, e8K_3464, e8K_3616, e8K_4161, e8K_4793, e8K_5268, e8K_2623]
theorem e8ok_3816 : CheckData e8C_3816 e8K_3816 e8P_3816 e8G_3816 e8Ct_3816 e8Kt_3816 e8Q_3816 e8H_3816 := by
  decide +kernel
theorem e8ca_3816 : e8cert.CheckAt ⟨3816, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3816
def e8Ct_3817 : Fin 10 → Mat 10 := ![e8C_5141, e8C_2344, e8C_5107, e8C_3814, e8C_3821, e8C_3618, e8C_4159, e8C_3815, e8C_4967, e8C_3889]
def e8Kt_3817 : Fin 10 → Fin 10 → ℕ := ![e8K_5141, e8K_2344, e8K_5107, e8K_3814, e8K_3821, e8K_3618, e8K_4159, e8K_3815, e8K_4967, e8K_3889]
theorem e8ok_3817 : CheckData e8C_3817 e8K_3817 e8P_3817 e8G_3817 e8Ct_3817 e8Kt_3817 e8Q_3817 e8H_3817 := by
  decide +kernel
theorem e8ca_3817 : e8cert.CheckAt ⟨3817, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3817
def e8Ct_3818 : Fin 10 → Mat 10 := ![e8C_4362, e8C_3815, e8C_3213, e8C_3820, e8C_3471, e8C_3619, e8C_2639, e8C_2344, e8C_3579, e8C_2624]
def e8Kt_3818 : Fin 10 → Fin 10 → ℕ := ![e8K_4362, e8K_3815, e8K_3213, e8K_3820, e8K_3471, e8K_3619, e8K_2639, e8K_2344, e8K_3579, e8K_2624]
theorem e8ok_3818 : CheckData e8C_3818 e8K_3818 e8P_3818 e8G_3818 e8Ct_3818 e8Kt_3818 e8Q_3818 e8H_3818 := by
  decide +kernel
theorem e8ca_3818 : e8cert.CheckAt ⟨3818, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3818
def e8Ct_3819 : Fin 10 → Mat 10 := ![e8C_3988, e8C_2468, e8C_2345, e8C_3960, e8C_3465, e8C_3620, e8C_3799, e8C_3567, e8C_5016, e8C_3786]
def e8Kt_3819 : Fin 10 → Fin 10 → ℕ := ![e8K_3988, e8K_2468, e8K_2345, e8K_3960, e8K_3465, e8K_3620, e8K_3799, e8K_3567, e8K_5016, e8K_3786]
theorem e8ok_3819 : CheckData e8C_3819 e8K_3819 e8P_3819 e8G_3819 e8Ct_3819 e8Kt_3819 e8Q_3819 e8H_3819 := by
  decide +kernel
theorem e8ca_3819 : e8cert.CheckAt ⟨3819, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3819
def e8Ct_3820 : Fin 10 → Mat 10 := ![e8C_2906, e8C_2477, e8C_3960, e8C_2345, e8C_3467, e8C_3621, e8C_3800, e8C_3818, e8C_2476, e8C_3787]
def e8Kt_3820 : Fin 10 → Fin 10 → ℕ := ![e8K_2906, e8K_2477, e8K_3960, e8K_2345, e8K_3467, e8K_3621, e8K_3800, e8K_3818, e8K_2476, e8K_3787]
theorem e8ok_3820 : CheckData e8C_3820 e8K_3820 e8P_3820 e8G_3820 e8Ct_3820 e8Kt_3820 e8Q_3820 e8H_3820 := by
  decide +kernel
theorem e8ca_3820 : e8cert.CheckAt ⟨3820, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3820
def e8Ct_3821 : Fin 10 → Mat 10 := ![e8C_4405, e8C_3817, e8C_4982, e8C_3987, e8C_3466, e8C_3622, e8C_3801, e8C_3810, e8C_2345, e8C_3470]
def e8Kt_3821 : Fin 10 → Fin 10 → ℕ := ![e8K_4405, e8K_3817, e8K_4982, e8K_3987, e8K_3466, e8K_3622, e8K_3801, e8K_3810, e8K_2345, e8K_3470]
theorem e8ok_3821 : CheckData e8C_3821 e8K_3821 e8P_3821 e8G_3821 e8Ct_3821 e8Kt_3821 e8Q_3821 e8H_3821 := by
  decide +kernel
theorem e8ca_3821 : e8cert.CheckAt ⟨3821, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3821
def e8Ct_3822 : Fin 10 → Mat 10 := ![e8C_2349, e8C_4796, e8C_2698, e8C_2471, e8C_5026, e8C_2475, e8C_5016, e8C_3824, e8C_2346, e8C_5134]
def e8Kt_3822 : Fin 10 → Fin 10 → ℕ := ![e8K_2349, e8K_4796, e8K_2698, e8K_2471, e8K_5026, e8K_2475, e8K_5016, e8K_3824, e8K_2346, e8K_5134]
theorem e8ok_3822 : CheckData e8C_3822 e8K_3822 e8P_3822 e8G_3822 e8Ct_3822 e8Kt_3822 e8Q_3822 e8H_3822 := by
  decide +kernel
theorem e8ca_3822 : e8cert.CheckAt ⟨3822, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3822
def e8Ct_3823 : Fin 10 → Mat 10 := ![e8C_3829, e8C_4971, e8C_3656, e8C_3657, e8C_4956, e8C_3664, e8C_4954, e8C_3827, e8C_5228, e8C_2346]
def e8Kt_3823 : Fin 10 → Fin 10 → ℕ := ![e8K_3829, e8K_4971, e8K_3656, e8K_3657, e8K_4956, e8K_3664, e8K_4954, e8K_3827, e8K_5228, e8K_2346]
theorem e8ok_3823 : CheckData e8C_3823 e8K_3823 e8P_3823 e8G_3823 e8Ct_3823 e8Kt_3823 e8Q_3823 e8H_3823 := by
  decide +kernel
theorem e8ca_3823 : e8cert.CheckAt ⟨3823, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3823
def e8Ct_3824 : Fin 10 → Mat 10 := ![e8C_2351, e8C_4797, e8C_2736, e8C_2619, e8C_4051, e8C_2623, e8C_5017, e8C_2347, e8C_3822, e8C_5268]
def e8Kt_3824 : Fin 10 → Fin 10 → ℕ := ![e8K_2351, e8K_4797, e8K_2736, e8K_2619, e8K_4051, e8K_2623, e8K_5017, e8K_2347, e8K_3822, e8K_5268]
theorem e8ok_3824 : CheckData e8C_3824 e8K_3824 e8P_3824 e8G_3824 e8Ct_3824 e8Kt_3824 e8Q_3824 e8H_3824 := by
  decide +kernel
theorem e8ca_3824 : e8cert.CheckAt ⟨3824, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3824
def e8Ct_3825 : Fin 10 → Mat 10 := ![e8C_3833, e8C_5269, e8C_2347, e8C_2882, e8C_2882, e8C_2348, e8C_5018, e8C_5018, e8C_2348, e8C_2347]
def e8Kt_3825 : Fin 10 → Fin 10 → ℕ := ![e8K_3833, e8K_5269, e8K_2347, e8K_2882, e8K_2882, e8K_2348, e8K_5018, e8K_5018, e8K_2348, e8K_2347]
theorem e8ok_3825 : CheckData e8C_3825 e8K_3825 e8P_3825 e8G_3825 e8Ct_3825 e8Kt_3825 e8Q_3825 e8H_3825 := by
  decide +kernel
theorem e8ca_3825 : e8cert.CheckAt ⟨3825, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3825
def e8Ct_3826 : Fin 10 → Mat 10 := ![e8C_4799, e8C_2348, e8C_4817, e8C_4162, e8C_2880, e8C_3850, e8C_3782, e8C_3780, e8C_5269, e8C_3218]
def e8Kt_3826 : Fin 10 → Fin 10 → ℕ := ![e8K_4799, e8K_2348, e8K_4817, e8K_4162, e8K_2880, e8K_3850, e8K_3782, e8K_3780, e8K_5269, e8K_3218]
theorem e8ok_3826 : CheckData e8C_3826 e8K_3826 e8P_3826 e8G_3826 e8Ct_3826 e8Kt_3826 e8Q_3826 e8H_3826 := by
  decide +kernel
theorem e8ca_3826 : e8cert.CheckAt ⟨3826, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3826
def e8Ct_3827 : Fin 10 → Mat 10 := ![e8C_5060, e8C_3780, e8C_3445, e8C_3451, e8C_3783, e8C_3446, e8C_3781, e8C_2348, e8C_4984, e8C_3823]
def e8Kt_3827 : Fin 10 → Fin 10 → ℕ := ![e8K_5060, e8K_3780, e8K_3445, e8K_3451, e8K_3783, e8K_3446, e8K_3781, e8K_2348, e8K_4984, e8K_3823]
theorem e8ok_3827 : CheckData e8C_3827 e8K_3827 e8P_3827 e8G_3827 e8Ct_3827 e8Kt_3827 e8Q_3827 e8H_3827 := by
  decide +kernel
theorem e8ca_3827 : e8cert.CheckAt ⟨3827, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3827
def e8Ct_3828 : Fin 10 → Mat 10 := ![e8C_5270, e8C_4880, e8C_4207, e8C_3932, e8C_3841, e8C_2761, e8C_3775, e8C_3832, e8C_3831, e8C_2349]
def e8Kt_3828 : Fin 10 → Fin 10 → ℕ := ![e8K_5270, e8K_4880, e8K_4207, e8K_3932, e8K_3841, e8K_2761, e8K_3775, e8K_3832, e8K_3831, e8K_2349]
theorem e8ok_3828 : CheckData e8C_3828 e8K_3828 e8P_3828 e8G_3828 e8Ct_3828 e8Kt_3828 e8Q_3828 e8H_3828 := by
  decide +kernel
theorem e8ca_3828 : e8cert.CheckAt ⟨3828, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3828
def e8Ct_3829 : Fin 10 → Mat 10 := ![e8C_2350, e8C_5271, e8C_4204, e8C_4061, e8C_4955, e8C_3851, e8C_4557, e8C_5060, e8C_4530, e8C_3823]
def e8Kt_3829 : Fin 10 → Fin 10 → ℕ := ![e8K_2350, e8K_5271, e8K_4204, e8K_4061, e8K_4955, e8K_3851, e8K_4557, e8K_5060, e8K_4530, e8K_3823]
theorem e8ok_3829 : CheckData e8C_3829 e8K_3829 e8P_3829 e8G_3829 e8Ct_3829 e8Kt_3829 e8Q_3829 e8H_3829 := by
  decide +kernel
theorem e8ca_3829 : e8cert.CheckAt ⟨3829, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3829
def e8Ct_3830 : Fin 10 → Mat 10 := ![e8C_5271, e8C_2350, e8C_4285, e8C_4962, e8C_3842, e8C_3852, e8C_3777, e8C_3443, e8C_3441, e8C_3220]
def e8Kt_3830 : Fin 10 → Fin 10 → ℕ := ![e8K_5271, e8K_2350, e8K_4285, e8K_4962, e8K_3842, e8K_3852, e8K_3777, e8K_3443, e8K_3441, e8K_3220]
theorem e8ok_3830 : CheckData e8C_3830 e8K_3830 e8P_3830 e8G_3830 e8Ct_3830 e8Kt_3830 e8Q_3830 e8H_3830 := by
  decide +kernel
theorem e8ca_3830 : e8cert.CheckAt ⟨3830, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3830
def e8Ct_3831 : Fin 10 → Mat 10 := ![e8C_4530, e8C_3441, e8C_5272, e8C_3038, e8C_3843, e8C_3853, e8C_3778, e8C_3427, e8C_2350, e8C_3828]
def e8Kt_3831 : Fin 10 → Fin 10 → ℕ := ![e8K_4530, e8K_3441, e8K_5272, e8K_3038, e8K_3843, e8K_3853, e8K_3778, e8K_3427, e8K_2350, e8K_3828]
theorem e8ok_3831 : CheckData e8C_3831 e8K_3831 e8P_3831 e8G_3831 e8Ct_3831 e8Kt_3831 e8Q_3831 e8H_3831 := by
  decide +kernel
theorem e8ca_3831 : e8cert.CheckAt ⟨3831, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3831
def e8Ct_3832 : Fin 10 → Mat 10 := ![e8C_5155, e8C_5273, e8C_2670, e8C_2417, e8C_2388, e8C_2775, e8C_3779, e8C_3835, e8C_3828, e8C_2351]
def e8Kt_3832 : Fin 10 → Fin 10 → ℕ := ![e8K_5155, e8K_5273, e8K_2670, e8K_2417, e8K_2388, e8K_2775, e8K_3779, e8K_3835, e8K_3828, e8K_2351]
theorem e8ok_3832 : CheckData e8C_3832 e8K_3832 e8P_3832 e8G_3832 e8Ct_3832 e8Kt_3832 e8Q_3832 e8H_3832 := by
  decide +kernel
theorem e8ca_3832 : e8cert.CheckAt ⟨3832, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3832
def e8Ct_3833 : Fin 10 → Mat 10 := ![e8C_2352, e8C_5005, e8C_2352, e8C_2886, e8C_2886, e8C_2353, e8C_5004, e8C_5004, e8C_2353, e8C_3825]
def e8Kt_3833 : Fin 10 → Fin 10 → ℕ := ![e8K_2352, e8K_5005, e8K_2352, e8K_2886, e8K_2886, e8K_2353, e8K_5004, e8K_5004, e8K_2353, e8K_3825]
theorem e8ok_3833 : CheckData e8C_3833 e8K_3833 e8P_3833 e8G_3833 e8Ct_3833 e8Kt_3833 e8Q_3833 e8H_3833 := by
  decide +kernel
theorem e8ca_3833 : e8cert.CheckAt ⟨3833, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3833
def e8Ct_3834 : Fin 10 → Mat 10 := ![e8C_5005, e8C_2352, e8C_4284, e8C_4959, e8C_4603, e8C_3854, e8C_3781, e8C_3421, e8C_2354, e8C_3222]
def e8Kt_3834 : Fin 10 → Fin 10 → ℕ := ![e8K_5005, e8K_2352, e8K_4284, e8K_4959, e8K_4603, e8K_3854, e8K_3781, e8K_3421, e8K_2354, e8K_3222]
theorem e8ok_3834 : CheckData e8C_3834 e8K_3834 e8P_3834 e8G_3834 e8Ct_3834 e8Kt_3834 e8Q_3834 e8H_3834 := by
  decide +kernel
theorem e8ca_3834 : e8cert.CheckAt ⟨3834, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3834
def e8Ct_3835 : Fin 10 → Mat 10 := ![e8C_5004, e8C_3421, e8C_4208, e8C_3933, e8C_3480, e8C_3855, e8C_3782, e8C_2352, e8C_3427, e8C_3832]
def e8Kt_3835 : Fin 10 → Fin 10 → ℕ := ![e8K_5004, e8K_3421, e8K_4208, e8K_3933, e8K_3480, e8K_3855, e8K_3782, e8K_2352, e8K_3427, e8K_3832]
theorem e8ok_3835 : CheckData e8C_3835 e8K_3835 e8P_3835 e8G_3835 e8Ct_3835 e8Kt_3835 e8Q_3835 e8H_3835 := by
  decide +kernel
theorem e8ca_3835 : e8cert.CheckAt ⟨3835, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3835
def e8Ct_3836 : Fin 10 → Mat 10 := ![e8C_2354, e8C_2353, e8C_3854, e8C_4820, e8C_3223, e8C_3856, e8C_3923, e8C_3453, e8C_5005, e8C_4799]
def e8Kt_3836 : Fin 10 → Fin 10 → ℕ := ![e8K_2354, e8K_2353, e8K_3854, e8K_4820, e8K_3223, e8K_3856, e8K_3923, e8K_3453, e8K_5005, e8K_4799]
theorem e8ok_3836 : CheckData e8C_3836 e8K_3836 e8P_3836 e8G_3836 e8Ct_3836 e8Kt_3836 e8Q_3836 e8H_3836 := by
  decide +kernel
theorem e8ca_3836 : e8cert.CheckAt ⟨3836, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3836
def e8Ct_3837 : Fin 10 → Mat 10 := ![e8C_2355, e8C_3453, e8C_3626, e8C_4372, e8C_2887, e8C_3630, e8C_4271, e8C_2353, e8C_3452, e8C_5060]
def e8Kt_3837 : Fin 10 → Fin 10 → ℕ := ![e8K_2355, e8K_3453, e8K_3626, e8K_4372, e8K_2887, e8K_3630, e8K_4271, e8K_2353, e8K_3452, e8K_5060]
theorem e8ok_3837 : CheckData e8C_3837 e8K_3837 e8P_3837 e8G_3837 e8Ct_3837 e8Kt_3837 e8Q_3837 e8H_3837 := by
  decide +kernel
theorem e8ca_3837 : e8cert.CheckAt ⟨3837, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3837
def e8Ct_3838 : Fin 10 → Mat 10 := ![e8C_3626, e8C_4992, e8C_2355, e8C_5255, e8C_3477, e8C_2724, e8C_3786, e8C_2723, e8C_4224, e8C_2742]
def e8Kt_3838 : Fin 10 → Fin 10 → ℕ := ![e8K_3626, e8K_4992, e8K_2355, e8K_5255, e8K_3477, e8K_2724, e8K_3786, e8K_2723, e8K_4224, e8K_2742]
theorem e8ok_3838 : CheckData e8C_3838 e8K_3838 e8P_3838 e8G_3838 e8Ct_3838 e8Kt_3838 e8Q_3838 e8H_3838 := by
  decide +kernel
theorem e8ca_3838 : e8cert.CheckAt ⟨3838, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3838
def e8Ct_3839 : Fin 10 → Mat 10 := ![e8C_4372, e8C_4988, e8C_5255, e8C_2355, e8C_3479, e8C_2923, e8C_3787, e8C_2646, e8C_4450, e8C_2643]
def e8Kt_3839 : Fin 10 → Fin 10 → ℕ := ![e8K_4372, e8K_4988, e8K_5255, e8K_2355, e8K_3479, e8K_2923, e8K_3787, e8K_2646, e8K_4450, e8K_2643]
theorem e8ok_3839 : CheckData e8C_3839 e8K_3839 e8P_3839 e8G_3839 e8Ct_3839 e8Kt_3839 e8Q_3839 e8H_3839 := by
  decide +kernel
theorem e8ca_3839 : e8cert.CheckAt ⟨3839, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3839
def e8Ct_3840 : Fin 10 → Mat 10 := ![e8C_2357, e8C_4805, e8C_2704, e8C_2480, e8C_5031, e8C_3859, e8C_2484, e8C_5026, e8C_2356, e8C_5185]
def e8Kt_3840 : Fin 10 → Fin 10 → ℕ := ![e8K_2357, e8K_4805, e8K_2704, e8K_2480, e8K_5031, e8K_3859, e8K_2484, e8K_5026, e8K_2356, e8K_5185]
theorem e8ok_3840 : CheckData e8C_3840 e8K_3840 e8P_3840 e8G_3840 e8Ct_3840 e8Kt_3840 e8Q_3840 e8H_3840 := by
  decide +kernel
theorem e8ca_3840 : e8cert.CheckAt ⟨3840, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3840
def e8Ct_3841 : Fin 10 → Mat 10 := ![e8C_5274, e8C_4899, e8C_4209, e8C_3934, e8C_3845, e8C_3860, e8C_2763, e8C_3828, e8C_3843, e8C_2357]
def e8Kt_3841 : Fin 10 → Fin 10 → ℕ := ![e8K_5274, e8K_4899, e8K_4209, e8K_3934, e8K_3845, e8K_3860, e8K_2763, e8K_3828, e8K_3843, e8K_2357]
theorem e8ok_3841 : CheckData e8C_3841 e8K_3841 e8P_3841 e8G_3841 e8Ct_3841 e8Kt_3841 e8Q_3841 e8H_3841 := by
  decide +kernel
theorem e8ca_3841 : e8cert.CheckAt ⟨3841, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3841
def e8Ct_3842 : Fin 10 → Mat 10 := ![e8C_5262, e8C_2358, e8C_4277, e8C_4946, e8C_4606, e8C_3861, e8C_3846, e8C_3830, e8C_4900, e8C_3227]
def e8Kt_3842 : Fin 10 → Fin 10 → ℕ := ![e8K_5262, e8K_2358, e8K_4277, e8K_4946, e8K_4606, e8K_3861, e8K_3846, e8K_3830, e8K_4900, e8K_3227]
theorem e8ok_3842 : CheckData e8C_3842 e8K_3842 e8P_3842 e8G_3842 e8Ct_3842 e8Kt_3842 e8Q_3842 e8H_3842 := by
  decide +kernel
theorem e8ca_3842 : e8cert.CheckAt ⟨3842, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3842
def e8Ct_3843 : Fin 10 → Mat 10 := ![e8C_5119, e8C_4900, e8C_4232, e8C_4455, e8C_3481, e8C_3862, e8C_3847, e8C_3831, e8C_2358, e8C_3841]
def e8Kt_3843 : Fin 10 → Fin 10 → ℕ := ![e8K_5119, e8K_4900, e8K_4232, e8K_4455, e8K_3481, e8K_3862, e8K_3847, e8K_3831, e8K_2358, e8K_3841]
theorem e8ok_3843 : CheckData e8C_3843 e8K_3843 e8P_3843 e8G_3843 e8Ct_3843 e8Kt_3843 e8Q_3843 e8H_3843 := by
  decide +kernel
theorem e8ca_3843 : e8cert.CheckAt ⟨3843, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3843
def e8Ct_3844 : Fin 10 → Mat 10 := ![e8C_2359, e8C_4810, e8C_2671, e8C_2519, e8C_3482, e8C_3863, e8C_3848, e8C_2523, e8C_5031, e8C_3534]
def e8Kt_3844 : Fin 10 → Fin 10 → ℕ := ![e8K_2359, e8K_4810, e8K_2671, e8K_2519, e8K_3482, e8K_3863, e8K_3848, e8K_2523, e8K_5031, e8K_3534]
theorem e8ok_3844 : CheckData e8C_3844 e8K_3844 e8P_3844 e8G_3844 e8Ct_3844 e8Kt_3844 e8Q_3844 e8H_3844 := by
  decide +kernel
theorem e8ca_3844 : e8cert.CheckAt ⟨3844, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3844
def e8Ct_3845 : Fin 10 → Mat 10 := ![e8C_3641, e8C_5275, e8C_2671, e8C_2418, e8C_3482, e8C_3864, e8C_3849, e8C_2388, e8C_3841, e8C_2359]
def e8Kt_3845 : Fin 10 → Fin 10 → ℕ := ![e8K_3641, e8K_5275, e8K_2671, e8K_2418, e8K_3482, e8K_3864, e8K_3849, e8K_2388, e8K_3841, e8K_2359]
theorem e8ok_3845 : CheckData e8C_3845 e8K_3845 e8P_3845 e8G_3845 e8Ct_3845 e8Kt_3845 e8Q_3845 e8H_3845 := by
  decide +kernel
theorem e8ca_3845 : e8cert.CheckAt ⟨3845, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3845
def e8Ct_3846 : Fin 10 → Mat 10 := ![e8C_3796, e8C_2361, e8C_2729, e8C_3370, e8C_4610, e8C_2605, e8C_3790, e8C_3842, e8C_4872, e8C_3230]
def e8Kt_3846 : Fin 10 → Fin 10 → ℕ := ![e8K_3796, e8K_2361, e8K_2729, e8K_3370, e8K_4610, e8K_2605, e8K_3790, e8K_3842, e8K_4872, e8K_3230]
theorem e8ok_3846 : CheckData e8C_3846 e8K_3846 e8P_3846 e8G_3846 e8Ct_3846 e8Kt_3846 e8Q_3846 e8H_3846 := by
  decide +kernel
theorem e8ca_3846 : e8cert.CheckAt ⟨3846, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3846
def e8Ct_3847 : Fin 10 → Mat 10 := ![e8C_3590, e8C_4872, e8C_2705, e8C_2908, e8C_3484, e8C_2606, e8C_3791, e8C_3843, e8C_2361, e8C_2763]
def e8Kt_3847 : Fin 10 → Fin 10 → ℕ := ![e8K_3590, e8K_4872, e8K_2705, e8K_2908, e8K_3484, e8K_2606, e8K_3791, e8K_3843, e8K_2361, e8K_2763]
theorem e8ok_3847 : CheckData e8C_3847 e8K_3847 e8P_3847 e8G_3847 e8Ct_3847 e8Kt_3847 e8Q_3847 e8H_3847 := by
  decide +kernel
theorem e8ca_3847 : e8cert.CheckAt ⟨3847, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3847
def e8Ct_3848 : Fin 10 → Mat 10 := ![e8C_2362, e8C_4815, e8C_2672, e8C_2527, e8C_3485, e8C_2768, e8C_2531, e8C_3844, e8C_3995, e8C_3537]
def e8Kt_3848 : Fin 10 → Fin 10 → ℕ := ![e8K_2362, e8K_4815, e8K_2672, e8K_2527, e8K_3485, e8K_2768, e8K_2531, e8K_3844, e8K_3995, e8K_3537]
theorem e8ok_3848 : CheckData e8C_3848 e8K_3848 e8P_3848 e8G_3848 e8Ct_3848 e8Kt_3848 e8Q_3848 e8H_3848 := by
  decide +kernel
theorem e8ca_3848 : e8cert.CheckAt ⟨3848, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3848
def e8Ct_3849 : Fin 10 → Mat 10 := ![e8C_3650, e8C_5276, e8C_2672, e8C_2420, e8C_3485, e8C_2767, e8C_2389, e8C_3845, e8C_2763, e8C_2362]
def e8Kt_3849 : Fin 10 → Fin 10 → ℕ := ![e8K_3650, e8K_5276, e8K_2672, e8K_2420, e8K_3485, e8K_2767, e8K_2389, e8K_3845, e8K_2763, e8K_2362]
theorem e8ok_3849 : CheckData e8C_3849 e8K_3849 e8P_3849 e8G_3849 e8Ct_3849 e8Kt_3849 e8Q_3849 e8H_3849 := by
  decide +kernel
theorem e8ca_3849 : e8cert.CheckAt ⟨3849, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3849

theorem e8chunk76 : ∀ (i : ℕ) (h : i < 5739), 3800 ≤ i → i < 3850 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3800, e8ca_3801, e8ca_3802, e8ca_3803, e8ca_3804, e8ca_3805, e8ca_3806, e8ca_3807, e8ca_3808, e8ca_3809, e8ca_3810, e8ca_3811, e8ca_3812, e8ca_3813, e8ca_3814, e8ca_3815, e8ca_3816, e8ca_3817, e8ca_3818, e8ca_3819, e8ca_3820, e8ca_3821, e8ca_3822, e8ca_3823, e8ca_3824, e8ca_3825, e8ca_3826, e8ca_3827, e8ca_3828, e8ca_3829, e8ca_3830, e8ca_3831, e8ca_3832, e8ca_3833, e8ca_3834, e8ca_3835, e8ca_3836, e8ca_3837, e8ca_3838, e8ca_3839, e8ca_3840, e8ca_3841, e8ca_3842, e8ca_3843, e8ca_3844, e8ca_3845, e8ca_3846, e8ca_3847, e8ca_3848, e8ca_3849]

end QuiverMutation.COQ3
