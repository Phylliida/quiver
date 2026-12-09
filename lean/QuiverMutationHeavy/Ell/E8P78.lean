import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 3900–3949 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_3900 : Fin 10 → Mat 10 := ![e8C_3502, e8C_4860, e8C_3581, e8C_2439, e8C_5141, e8C_3926, e8C_2601, e8C_2403, e8C_3814, e8C_3811]
def e8Kt_3900 : Fin 10 → Fin 10 → ℕ := ![e8K_3502, e8K_4860, e8K_3581, e8K_2439, e8K_5141, e8K_3926, e8K_2601, e8K_2403, e8K_3814, e8K_3811]
theorem e8ok_3900 : CheckData e8C_3900 e8K_3900 e8P_3900 e8G_3900 e8Ct_3900 e8Kt_3900 e8Q_3900 e8H_3900 := by
  decide +kernel
theorem e8ca_3900 : e8cert.CheckAt ⟨3900, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3900
def e8Ct_3901 : Fin 10 → Mat 10 := ![e8C_3503, e8C_5309, e8C_3588, e8C_3961, e8C_5310, e8C_3927, e8C_3914, e8C_5123, e8C_2404, e8C_2403]
def e8Kt_3901 : Fin 10 → Fin 10 → ℕ := ![e8K_3503, e8K_5309, e8K_3588, e8K_3961, e8K_5310, e8K_3927, e8K_3914, e8K_5123, e8K_2404, e8K_2403]
theorem e8ok_3901 : CheckData e8C_3901 e8K_3901 e8P_3901 e8G_3901 e8Ct_3901 e8Kt_3901 e8Q_3901 e8H_3901 := by
  decide +kernel
theorem e8ca_3901 : e8cert.CheckAt ⟨3901, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3901
def e8Ct_3902 : Fin 10 → Mat 10 := ![e8C_3504, e8C_2404, e8C_5116, e8C_4785, e8C_5261, e8C_3928, e8C_4295, e8C_3788, e8C_5309, e8C_3262]
def e8Kt_3902 : Fin 10 → Fin 10 → ℕ := ![e8K_3504, e8K_2404, e8K_5116, e8K_4785, e8K_5261, e8K_3928, e8K_4295, e8K_3788, e8K_5309, e8K_3262]
theorem e8ok_3902 : CheckData e8C_3902 e8K_3902 e8P_3902 e8G_3902 e8Ct_3902 e8Kt_3902 e8Q_3902 e8H_3902 := by
  decide +kernel
theorem e8ca_3902 : e8cert.CheckAt ⟨3902, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3902
def e8Ct_3903 : Fin 10 → Mat 10 := ![e8C_3505, e8C_5261, e8C_5126, e8C_3963, e8C_2404, e8C_5164, e8C_5160, e8C_5161, e8C_5310, e8C_3891]
def e8Kt_3903 : Fin 10 → Fin 10 → ℕ := ![e8K_3505, e8K_5261, e8K_5126, e8K_3963, e8K_2404, e8K_5164, e8K_5160, e8K_5161, e8K_5310, e8K_3891]
theorem e8ok_3903 : CheckData e8C_3903 e8K_3903 e8P_3903 e8G_3903 e8Ct_3903 e8Kt_3903 e8Q_3903 e8H_3903 := by
  decide +kernel
theorem e8ca_3903 : e8cert.CheckAt ⟨3903, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3903
def e8Ct_3904 : Fin 10 → Mat 10 := ![e8C_3506, e8C_3788, e8C_3605, e8C_5136, e8C_5161, e8C_3930, e8C_3920, e8C_2404, e8C_4156, e8C_3899]
def e8Kt_3904 : Fin 10 → Fin 10 → ℕ := ![e8K_3506, e8K_3788, e8K_3605, e8K_5136, e8K_5161, e8K_3930, e8K_3920, e8K_2404, e8K_4156, e8K_3899]
theorem e8ok_3904 : CheckData e8C_3904 e8K_3904 e8P_3904 e8G_3904 e8Ct_3904 e8Kt_3904 e8Q_3904 e8H_3904 := by
  decide +kernel
theorem e8ca_3904 : e8cert.CheckAt ⟨3904, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3904
def e8Ct_3905 : Fin 10 → Mat 10 := ![e8C_3508, e8C_3138, e8C_3628, e8C_2928, e8C_3330, e8C_2926, e8C_3910, e8C_3899, e8C_3137, e8C_2405]
def e8Kt_3905 : Fin 10 → Fin 10 → ℕ := ![e8K_3508, e8K_3138, e8K_3628, e8K_2928, e8K_3330, e8K_2926, e8K_3910, e8K_3899, e8K_3137, e8K_2405]
theorem e8ok_3905 : CheckData e8C_3905 e8K_3905 e8P_3905 e8G_3905 e8Ct_3905 e8Kt_3905 e8Q_3905 e8H_3905 := by
  decide +kernel
theorem e8ca_3905 : e8cert.CheckAt ⟨3905, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3905
def e8Ct_3906 : Fin 10 → Mat 10 := ![e8C_3509, e8C_4862, e8C_3636, e8C_2445, e8C_5140, e8C_2583, e8C_2406, e8C_2601, e8C_3614, e8C_3608]
def e8Kt_3906 : Fin 10 → Fin 10 → ℕ := ![e8K_3509, e8K_4862, e8K_3636, e8K_2445, e8K_5140, e8K_2583, e8K_2406, e8K_2601, e8K_3614, e8K_3608]
theorem e8ok_3906 : CheckData e8C_3906 e8K_3906 e8P_3906 e8G_3906 e8Ct_3906 e8Kt_3906 e8Q_3906 e8H_3906 := by
  decide +kernel
theorem e8ca_3906 : e8cert.CheckAt ⟨3906, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3906
def e8Ct_3907 : Fin 10 → Mat 10 := ![e8C_3510, e8C_5311, e8C_3643, e8C_3965, e8C_5312, e8C_3949, e8C_5137, e8C_3911, e8C_2407, e8C_2406]
def e8Kt_3907 : Fin 10 → Fin 10 → ℕ := ![e8K_3510, e8K_5311, e8K_3643, e8K_3965, e8K_5312, e8K_3949, e8K_5137, e8K_3911, e8K_2407, e8K_2406]
theorem e8ok_3907 : CheckData e8C_3907 e8K_3907 e8P_3907 e8G_3907 e8Ct_3907 e8Kt_3907 e8Q_3907 e8H_3907 := by
  decide +kernel
theorem e8ca_3907 : e8cert.CheckAt ⟨3907, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3907
def e8Ct_3908 : Fin 10 → Mat 10 := ![e8C_3511, e8C_2407, e8C_3519, e8C_4909, e8C_5313, e8C_4888, e8C_3512, e8C_2410, e8C_5311, e8C_3265]
def e8Kt_3908 : Fin 10 → Fin 10 → ℕ := ![e8K_3511, e8K_2407, e8K_3519, e8K_4909, e8K_5313, e8K_4888, e8K_3512, e8K_2410, e8K_5311, e8K_3265]
theorem e8ok_3908 : CheckData e8C_3908 e8K_3908 e8P_3908 e8G_3908 e8Ct_3908 e8Kt_3908 e8Q_3908 e8H_3908 := by
  decide +kernel
theorem e8ca_3908 : e8cert.CheckAt ⟨3908, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3908
def e8Ct_3909 : Fin 10 → Mat 10 := ![e8C_3512, e8C_5313, e8C_5159, e8C_3007, e8C_2407, e8C_2935, e8C_5314, e8C_2411, e8C_5312, e8C_3894]
def e8Kt_3909 : Fin 10 → Fin 10 → ℕ := ![e8K_3512, e8K_5313, e8K_5159, e8K_3007, e8K_2407, e8K_2935, e8K_5314, e8K_2411, e8K_5312, e8K_3894]
theorem e8ok_3909 : CheckData e8C_3909 e8K_3909 e8P_3909 e8G_3909 e8Ct_3909 e8Kt_3909 e8Q_3909 e8H_3909 := by
  decide +kernel
theorem e8ca_3909 : e8cert.CheckAt ⟨3909, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3909
def e8Ct_3910 : Fin 10 → Mat 10 := ![e8C_3513, e8C_3512, e8C_3658, e8C_4473, e8C_5314, e8C_3951, e8C_2407, e8C_3920, e8C_4341, e8C_3905]
def e8Kt_3910 : Fin 10 → Fin 10 → ℕ := ![e8K_3513, e8K_3512, e8K_3658, e8K_4473, e8K_5314, e8K_3951, e8K_2407, e8K_3920, e8K_4341, e8K_3905]
theorem e8ok_3910 : CheckData e8C_3910 e8K_3910 e8P_3910 e8G_3910 e8Ct_3910 e8Kt_3910 e8Q_3910 e8H_3910 := by
  decide +kernel
theorem e8ca_3910 : e8cert.CheckAt ⟨3910, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3910
def e8Ct_3911 : Fin 10 → Mat 10 := ![e8C_3514, e8C_5315, e8C_3677, e8C_3968, e8C_5316, e8C_3953, e8C_4466, e8C_2409, e8C_3907, e8C_2408]
def e8Kt_3911 : Fin 10 → Fin 10 → ℕ := ![e8K_3514, e8K_5315, e8K_3677, e8K_3968, e8K_5316, e8K_3953, e8K_4466, e8K_2409, e8K_3907, e8K_2408]
theorem e8ok_3911 : CheckData e8C_3911 e8K_3911 e8P_3911 e8G_3911 e8Ct_3911 e8Kt_3911 e8Q_3911 e8H_3911 := by
  decide +kernel
theorem e8ca_3911 : e8cert.CheckAt ⟨3911, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3911
def e8Ct_3912 : Fin 10 → Mat 10 := ![e8C_3515, e8C_2409, e8C_5317, e8C_4911, e8C_5318, e8C_4894, e8C_5319, e8C_5315, e8C_2410, e8C_3267]
def e8Kt_3912 : Fin 10 → Fin 10 → ℕ := ![e8K_3515, e8K_2409, e8K_5317, e8K_4911, e8K_5318, e8K_4894, e8K_5319, e8K_5315, e8K_2410, e8K_3267]
theorem e8ok_3912 : CheckData e8C_3912 e8K_3912 e8P_3912 e8G_3912 e8Ct_3912 e8Kt_3912 e8Q_3912 e8H_3912 := by
  decide +kernel
theorem e8ca_3912 : e8cert.CheckAt ⟨3912, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3912
def e8Ct_3913 : Fin 10 → Mat 10 := ![e8C_3516, e8C_5318, e8C_5177, e8C_3008, e8C_2409, e8C_2937, e8C_5320, e8C_5316, e8C_2411, e8C_3896]
def e8Kt_3913 : Fin 10 → Fin 10 → ℕ := ![e8K_3516, e8K_5318, e8K_5177, e8K_3008, e8K_2409, e8K_2937, e8K_5320, e8K_5316, e8K_2411, e8K_3896]
theorem e8ok_3913 : CheckData e8C_3913 e8K_3913 e8P_3913 e8G_3913 e8Ct_3913 e8Kt_3913 e8Q_3913 e8H_3913 := by
  decide +kernel
theorem e8ca_3913 : e8cert.CheckAt ⟨3913, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3913
def e8Ct_3914 : Fin 10 → Mat 10 := ![e8C_3517, e8C_5319, e8C_3690, e8C_5188, e8C_5320, e8C_3955, e8C_2409, e8C_5201, e8C_2412, e8C_3901]
def e8Kt_3914 : Fin 10 → Fin 10 → ℕ := ![e8K_3517, e8K_5319, e8K_3690, e8K_5188, e8K_5320, e8K_3955, e8K_2409, e8K_5201, e8K_2412, e8K_3901]
theorem e8ok_3914 : CheckData e8C_3914 e8K_3914 e8P_3914 e8G_3914 e8Ct_3914 e8Kt_3914 e8Q_3914 e8H_3914 := by
  decide +kernel
theorem e8ca_3914 : e8cert.CheckAt ⟨3914, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3914
def e8Ct_3915 : Fin 10 → Mat 10 := ![e8C_3518, e8C_3883, e8C_2410, e8C_4914, e8C_5321, e8C_5322, e8C_4137, e8C_3519, e8C_5317, e8C_3268]
def e8Kt_3915 : Fin 10 → Fin 10 → ℕ := ![e8K_3518, e8K_3883, e8K_2410, e8K_4914, e8K_5321, e8K_5322, e8K_4137, e8K_3519, e8K_5317, e8K_3268]
theorem e8ok_3915 : CheckData e8C_3915 e8K_3915 e8P_3915 e8G_3915 e8Ct_3915 e8Kt_3915 e8Q_3915 e8H_3915 := by
  decide +kernel
theorem e8ca_3915 : e8cert.CheckAt ⟨3915, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3915
def e8Ct_3916 : Fin 10 → Mat 10 := ![e8C_3519, e8C_2411, e8C_5321, e8C_4302, e8C_2410, e8C_4172, e8C_5323, e8C_5313, e8C_5318, e8C_4870]
def e8Kt_3916 : Fin 10 → Fin 10 → ℕ := ![e8K_3519, e8K_2411, e8K_5321, e8K_4302, e8K_2410, e8K_4172, e8K_5323, e8K_5313, e8K_5318, e8K_4870]
theorem e8ok_3916 : CheckData e8C_3916 e8K_3916 e8P_3916 e8G_3916 e8Ct_3916 e8Kt_3916 e8Q_3916 e8H_3916 := by
  decide +kernel
theorem e8ca_3916 : e8cert.CheckAt ⟨3916, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3916
def e8Ct_3917 : Fin 10 → Mat 10 := ![e8C_3520, e8C_2412, e8C_4137, e8C_5324, e8C_5323, e8C_4898, e8C_2410, e8C_4097, e8C_5319, e8C_4295]
def e8Kt_3917 : Fin 10 → Fin 10 → ℕ := ![e8K_3520, e8K_2412, e8K_4137, e8K_5324, e8K_5323, e8K_4898, e8K_2410, e8K_4097, e8K_5319, e8K_4295]
theorem e8ok_3917 : CheckData e8C_3917 e8K_3917 e8P_3917 e8G_3917 e8Ct_3917 e8Kt_3917 e8Q_3917 e8H_3917 := by
  decide +kernel
theorem e8ca_3917 : e8cert.CheckAt ⟨3917, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3917
def e8Ct_3918 : Fin 10 → Mat 10 := ![e8C_3521, e8C_5323, e8C_5205, e8C_4527, e8C_2412, e8C_2938, e8C_2411, e8C_5163, e8C_5320, e8C_5160]
def e8Kt_3918 : Fin 10 → Fin 10 → ℕ := ![e8K_3521, e8K_5323, e8K_5205, e8K_4527, e8K_2412, e8K_2938, e8K_2411, e8K_5163, e8K_5320, e8K_5160]
theorem e8ok_3918 : CheckData e8C_3918 e8K_3918 e8P_3918 e8G_3918 e8Ct_3918 e8Kt_3918 e8Q_3918 e8H_3918 := by
  decide +kernel
theorem e8ca_3918 : e8cert.CheckAt ⟨3918, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3918
def e8Ct_3919 : Fin 10 → Mat 10 := ![e8C_3984, e8C_5325, e8C_3711, e8C_2412, e8C_4527, e8C_3958, e8C_2458, e8C_5227, e8C_5188, e8C_2442]
def e8Kt_3919 : Fin 10 → Fin 10 → ℕ := ![e8K_3984, e8K_5325, e8K_3711, e8K_2412, e8K_4527, e8K_3958, e8K_2458, e8K_5227, e8K_5188, e8K_2442]
theorem e8ok_3919 : CheckData e8C_3919 e8K_3919 e8P_3919 e8G_3919 e8Ct_3919 e8Kt_3919 e8Q_3919 e8H_3919 := by
  decide +kernel
theorem e8ca_3919 : e8cert.CheckAt ⟨3919, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3919
def e8Ct_3920 : Fin 10 → Mat 10 := ![e8C_3523, e8C_4097, e8C_3726, e8C_5230, e8C_5163, e8C_3959, e8C_3910, e8C_2412, e8C_4096, e8C_3904]
def e8Kt_3920 : Fin 10 → Fin 10 → ℕ := ![e8K_3523, e8K_4097, e8K_3726, e8K_5230, e8K_5163, e8K_3959, e8K_3910, e8K_2412, e8K_4096, e8K_3904]
theorem e8ok_3920 : CheckData e8C_3920 e8K_3920 e8P_3920 e8G_3920 e8Ct_3920 e8Kt_3920 e8Q_3920 e8H_3920 := by
  decide +kernel
theorem e8ca_3920 : e8cert.CheckAt ⟨3920, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3920
def e8Ct_3921 : Fin 10 → Mat 10 := ![e8C_3444, e8C_3201, e8C_5166, e8C_2516, e8C_2414, e8C_4388, e8C_4405, e8C_2413, e8C_3987, e8C_3223]
def e8Kt_3921 : Fin 10 → Fin 10 → ℕ := ![e8K_3444, e8K_3201, e8K_5166, e8K_2516, e8K_2414, e8K_4388, e8K_4405, e8K_2413, e8K_3987, e8K_3223]
theorem e8ok_3921 : CheckData e8C_3921 e8K_3921 e8P_3921 e8G_3921 e8Ct_3921 e8Kt_3921 e8Q_3921 e8H_3921 := by
  decide +kernel
theorem e8ca_3921 : e8cert.CheckAt ⟨3921, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3921
def e8Ct_3922 : Fin 10 → Mat 10 := ![e8C_3445, e8C_4724, e8C_5161, e8C_2646, e8C_2415, e8C_2838, e8C_4400, e8C_4156, e8C_2413, e8C_3783]
def e8Kt_3922 : Fin 10 → Fin 10 → ℕ := ![e8K_3445, e8K_4724, e8K_5161, e8K_2646, e8K_2415, e8K_2838, e8K_4400, e8K_4156, e8K_2413, e8K_3783]
theorem e8ok_3922 : CheckData e8C_3922 e8K_3922 e8P_3922 e8G_3922 e8Ct_3922 e8Kt_3922 e8Q_3922 e8H_3922 := by
  decide +kernel
theorem e8ca_3922 : e8cert.CheckAt ⟨3922, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3922
def e8Ct_3923 : Fin 10 → Mat 10 := ![e8C_3446, e8C_3784, e8C_5165, e8C_2894, e8C_3929, e8C_2839, e8C_4404, e8C_3836, e8C_3783, e8C_2413]
def e8Kt_3923 : Fin 10 → Fin 10 → ℕ := ![e8K_3446, e8K_3784, e8K_5165, e8K_2894, e8K_3929, e8K_2839, e8K_4404, e8K_3836, e8K_3783, e8K_2413]
theorem e8ok_3923 : CheckData e8C_3923 e8K_3923 e8P_3923 e8G_3923 e8Ct_3923 e8Kt_3923 e8Q_3923 e8H_3923 := by
  decide +kernel
theorem e8ca_3923 : e8cert.CheckAt ⟨3923, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3923
def e8Ct_3924 : Fin 10 → Mat 10 := ![e8C_3524, e8C_3196, e8C_3775, e8C_2460, e8C_3987, e8C_3932, e8C_3814, e8C_3926, e8C_2414, e8C_3050]
def e8Kt_3924 : Fin 10 → Fin 10 → ℕ := ![e8K_3524, e8K_3196, e8K_3775, e8K_2460, e8K_3987, e8K_3932, e8K_3814, e8K_3926, e8K_2414, e8K_3050]
theorem e8ok_3924 : CheckData e8C_3924 e8K_3924 e8P_3924 e8G_3924 e8Ct_3924 e8Kt_3924 e8Q_3924 e8H_3924 := by
  decide +kernel
theorem e8ca_3924 : e8cert.CheckAt ⟨3924, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3924
def e8Ct_3925 : Fin 10 → Mat 10 := ![e8C_3525, e8C_3053, e8C_3782, e8C_3975, e8C_3218, e8C_3933, e8C_3899, e8C_3930, e8C_3056, e8C_2414]
def e8Kt_3925 : Fin 10 → Fin 10 → ℕ := ![e8K_3525, e8K_3053, e8K_3782, e8K_3975, e8K_3218, e8K_3933, e8K_3899, e8K_3930, e8K_3056, e8K_2414]
theorem e8ok_3925 : CheckData e8C_3925 e8K_3925 e8P_3925 e8G_3925 e8Ct_3925 e8Kt_3925 e8Q_3925 e8H_3925 := by
  decide +kernel
theorem e8ca_3925 : e8cert.CheckAt ⟨3925, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3925
def e8Ct_3926 : Fin 10 → Mat 10 := ![e8C_3526, e8C_4779, e8C_3788, e8C_2462, e8C_4156, e8C_2567, e8C_3900, e8C_2415, e8C_3924, e8C_3212]
def e8Kt_3926 : Fin 10 → Fin 10 → ℕ := ![e8K_3526, e8K_4779, e8K_3788, e8K_2462, e8K_4156, e8K_2567, e8K_3900, e8K_2415, e8K_3924, e8K_3212]
theorem e8ok_3926 : CheckData e8C_3926 e8K_3926 e8P_3926 e8G_3926 e8Ct_3926 e8Kt_3926 e8Q_3926 e8H_3926 := by
  decide +kernel
theorem e8ca_3926 : e8cert.CheckAt ⟨3926, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3926
def e8Ct_3927 : Fin 10 → Mat 10 := ![e8C_3527, e8C_4781, e8C_3795, e8C_2929, e8C_4435, e8C_3940, e8C_3901, e8C_4780, e8C_2416, e8C_2415]
def e8Kt_3927 : Fin 10 → Fin 10 → ℕ := ![e8K_3527, e8K_4781, e8K_3795, e8K_2929, e8K_4435, e8K_3940, e8K_3901, e8K_4780, e8K_2416, e8K_2415]
theorem e8ok_3927 : CheckData e8C_3927 e8K_3927 e8P_3927 e8G_3927 e8Ct_3927 e8Kt_3927 e8Q_3927 e8H_3927 := by
  decide +kernel
theorem e8ca_3927 : e8cert.CheckAt ⟨3927, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3927
def e8Ct_3928 : Fin 10 → Mat 10 := ![e8C_3528, e8C_2416, e8C_5108, e8C_4782, e8C_5254, e8C_4880, e8C_3902, e8C_3775, e8C_4781, e8C_3272]
def e8Kt_3928 : Fin 10 → Fin 10 → ℕ := ![e8K_3528, e8K_2416, e8K_5108, e8K_4782, e8K_5254, e8K_4880, e8K_3902, e8K_3775, e8K_4781, e8K_3272]
theorem e8ok_3928 : CheckData e8C_3928 e8K_3928 e8P_3928 e8G_3928 e8Ct_3928 e8Kt_3928 e8Q_3928 e8H_3928 := by
  decide +kernel
theorem e8ca_3928 : e8cert.CheckAt ⟨3928, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3928
def e8Ct_3929 : Fin 10 → Mat 10 := ![e8C_3529, e8C_5254, e8C_5266, e8C_2895, e8C_2416, e8C_2941, e8C_5164, e8C_5166, e8C_4435, e8C_3923]
def e8Kt_3929 : Fin 10 → Fin 10 → ℕ := ![e8K_3529, e8K_5254, e8K_5266, e8K_2895, e8K_2416, e8K_2941, e8K_5164, e8K_5166, e8K_4435, e8K_3923]
theorem e8ok_3929 : CheckData e8C_3929 e8K_3929 e8P_3929 e8G_3929 e8Ct_3929 e8Kt_3929 e8Q_3929 e8H_3929 := by
  decide +kernel
theorem e8ca_3929 : e8cert.CheckAt ⟨3929, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3929
def e8Ct_3930 : Fin 10 → Mat 10 := ![e8C_3530, e8C_3775, e8C_3810, e8C_4471, e8C_5166, e8C_3942, e8C_3904, e8C_2416, e8C_3987, e8C_3925]
def e8Kt_3930 : Fin 10 → Fin 10 → ℕ := ![e8K_3530, e8K_3775, e8K_3810, e8K_4471, e8K_5166, e8K_3942, e8K_3904, e8K_2416, e8K_3987, e8K_3925]
theorem e8ok_3930 : CheckData e8C_3930 e8K_3930 e8P_3930 e8G_3930 e8Ct_3930 e8Kt_3930 e8Q_3930 e8H_3930 := by
  decide +kernel
theorem e8ca_3930 : e8cert.CheckAt ⟨3930, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3930
def e8Ct_3931 : Fin 10 → Mat 10 := ![e8C_3454, e8C_4635, e8C_5155, e8C_2632, e8C_2417, e8C_2836, e8C_2638, e8C_4388, e8C_4013, e8C_4414]
def e8Kt_3931 : Fin 10 → Fin 10 → ℕ := ![e8K_3454, e8K_4635, e8K_5155, e8K_2632, e8K_2417, e8K_2836, e8K_2638, e8K_4388, e8K_4013, e8K_4414]
theorem e8ok_3931 : CheckData e8C_3931 e8K_3931 e8P_3931 e8G_3931 e8Ct_3931 e8Kt_3931 e8Q_3931 e8H_3931 := by
  decide +kernel
theorem e8ca_3931 : e8cert.CheckAt ⟨3931, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3931
def e8Ct_3932 : Fin 10 → Mat 10 := ![e8C_3531, e8C_4556, e8C_3828, e8C_2464, e8C_4013, e8C_3934, e8C_2507, e8C_3924, e8C_2417, e8C_3038]
def e8Kt_3932 : Fin 10 → Fin 10 → ℕ := ![e8K_3531, e8K_4556, e8K_3828, e8K_2464, e8K_4013, e8K_3934, e8K_2507, e8K_3924, e8K_2417, e8K_3038]
theorem e8ok_3932 : CheckData e8C_3932 e8K_3932 e8P_3932 e8G_3932 e8Ct_3932 e8Kt_3932 e8Q_3932 e8H_3932 := by
  decide +kernel
theorem e8ca_3932 : e8cert.CheckAt ⟨3932, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3932
def e8Ct_3933 : Fin 10 → Mat 10 := ![e8C_3532, e8C_3028, e8C_3835, e8C_2925, e8C_4419, e8C_3937, e8C_2926, e8C_3925, e8C_3031, e8C_2417]
def e8Kt_3933 : Fin 10 → Fin 10 → ℕ := ![e8K_3532, e8K_3028, e8K_3835, e8K_2925, e8K_4419, e8K_3937, e8K_2926, e8K_3925, e8K_3031, e8K_2417]
theorem e8ok_3933 : CheckData e8C_3933 e8K_3933 e8P_3933 e8G_3933 e8Ct_3933 e8Kt_3933 e8Q_3933 e8H_3933 := by
  decide +kernel
theorem e8ca_3933 : e8cert.CheckAt ⟨3933, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3933
def e8Ct_3934 : Fin 10 → Mat 10 := ![e8C_3533, e8C_4873, e8C_3841, e8C_2465, e8C_4086, e8C_2418, e8C_3943, e8C_2567, e8C_3932, e8C_4455]
def e8Kt_3934 : Fin 10 → Fin 10 → ℕ := ![e8K_3533, e8K_4873, e8K_3841, e8K_2465, e8K_4086, e8K_2418, e8K_3943, e8K_2567, e8K_3932, e8K_4455]
theorem e8ok_3934 : CheckData e8C_3934 e8K_3934 e8P_3934 e8G_3934 e8Ct_3934 e8Kt_3934 e8Q_3934 e8H_3934 := by
  decide +kernel
theorem e8ca_3934 : e8cert.CheckAt ⟨3934, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3934
def e8Ct_3935 : Fin 10 → Mat 10 := ![e8C_3534, e8C_5326, e8C_3482, e8C_2891, e8C_2943, e8C_5032, e8C_3944, e8C_3938, e8C_2419, e8C_2418]
def e8Kt_3935 : Fin 10 → Fin 10 → ℕ := ![e8K_3534, e8K_5326, e8K_3482, e8K_2891, e8K_2943, e8K_5032, e8K_3944, e8K_3938, e8K_2419, e8K_2418]
theorem e8ok_3935 : CheckData e8C_3935 e8K_3935 e8P_3935 e8G_3935 e8Ct_3935 e8Kt_3935 e8Q_3935 e8H_3935 := by
  decide +kernel
theorem e8ca_3935 : e8cert.CheckAt ⟨3935, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3935
def e8Ct_3936 : Fin 10 → Mat 10 := ![e8C_3535, e8C_2419, e8C_5288, e8C_4048, e8C_2652, e8C_5327, e8C_3945, e8C_2422, e8C_5326, e8C_3275]
def e8Kt_3936 : Fin 10 → Fin 10 → ℕ := ![e8K_3535, e8K_2419, e8K_5288, e8K_4048, e8K_2652, e8K_5327, e8K_3945, e8K_2422, e8K_5326, e8K_3275]
theorem e8ok_3936 : CheckData e8C_3936 e8K_3936 e8P_3936 e8G_3936 e8Ct_3936 e8Kt_3936 e8Q_3936 e8H_3936 := by
  decide +kernel
theorem e8ca_3936 : e8cert.CheckAt ⟨3936, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3936
def e8Ct_3937 : Fin 10 → Mat 10 := ![e8C_3536, e8C_5327, e8C_3480, e8C_4433, e8C_4493, e8C_2419, e8C_3946, e8C_3942, e8C_4563, e8C_3933]
def e8Kt_3937 : Fin 10 → Fin 10 → ℕ := ![e8K_3536, e8K_5327, e8K_3480, e8K_4433, e8K_4493, e8K_2419, e8K_3946, e8K_3942, e8K_4563, e8K_3933]
theorem e8ok_3937 : CheckData e8C_3937 e8K_3937 e8P_3937 e8G_3937 e8Ct_3937 e8Kt_3937 e8Q_3937 e8H_3937 := by
  decide +kernel
theorem e8ca_3937 : e8cert.CheckAt ⟨3937, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3937
def e8Ct_3938 : Fin 10 → Mat 10 := ![e8C_3537, e8C_5328, e8C_3485, e8C_2892, e8C_2944, e8C_4456, e8C_3010, e8C_2421, e8C_3935, e8C_2420]
def e8Kt_3938 : Fin 10 → Fin 10 → ℕ := ![e8K_3537, e8K_5328, e8K_3485, e8K_2892, e8K_2944, e8K_4456, e8K_3010, e8K_2421, e8K_3935, e8K_2420]
theorem e8ok_3938 : CheckData e8C_3938 e8K_3938 e8P_3938 e8G_3938 e8Ct_3938 e8Kt_3938 e8Q_3938 e8H_3938 := by
  decide +kernel
theorem e8ca_3938 : e8cert.CheckAt ⟨3938, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3938
def e8Ct_3939 : Fin 10 → Mat 10 := ![e8C_3538, e8C_2421, e8C_5289, e8C_4057, e8C_2653, e8C_5329, e8C_2433, e8C_5328, e8C_2422, e8C_3277]
def e8Kt_3939 : Fin 10 → Fin 10 → ℕ := ![e8K_3538, e8K_2421, e8K_5289, e8K_4057, e8K_2653, e8K_5329, e8K_2433, e8K_5328, e8K_2422, e8K_3277]
theorem e8ok_3939 : CheckData e8C_3939 e8K_3939 e8P_3939 e8G_3939 e8Ct_3939 e8Kt_3939 e8Q_3939 e8H_3939 := by
  decide +kernel
theorem e8ca_3939 : e8cert.CheckAt ⟨3939, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3939
def e8Ct_3940 : Fin 10 → Mat 10 := ![e8C_3539, e8C_5329, e8C_3475, e8C_4417, e8C_4490, e8C_2421, e8C_3955, e8C_5025, e8C_2423, e8C_3927]
def e8Kt_3940 : Fin 10 → Fin 10 → ℕ := ![e8K_3539, e8K_5329, e8K_3475, e8K_4417, e8K_4490, e8K_2421, e8K_3955, e8K_5025, e8K_2423, e8K_3927]
theorem e8ok_3940 : CheckData e8C_3940 e8K_3940 e8P_3940 e8G_3940 e8Ct_3940 e8Kt_3940 e8Q_3940 e8H_3940 := by
  decide +kernel
theorem e8ca_3940 : e8cert.CheckAt ⟨3940, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3940
def e8Ct_3941 : Fin 10 → Mat 10 := ![e8C_3540, e8C_2423, e8C_5290, e8C_5330, e8C_4176, e8C_2422, e8C_3957, e8C_5270, e8C_5329, e8C_4880]
def e8Kt_3941 : Fin 10 → Fin 10 → ℕ := ![e8K_3540, e8K_2423, e8K_5290, e8K_5330, e8K_4176, e8K_2422, e8K_3957, e8K_5270, e8K_5329, e8K_4880]
theorem e8ok_3941 : CheckData e8C_3941 e8K_3941 e8P_3941 e8G_3941 e8Ct_3941 e8Kt_3941 e8Q_3941 e8H_3941 := by
  decide +kernel
theorem e8ca_3941 : e8cert.CheckAt ⟨3941, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3941
def e8Ct_3942 : Fin 10 → Mat 10 := ![e8C_3542, e8C_5270, e8C_3468, e8C_5022, e8C_4491, e8C_3937, e8C_3959, e8C_2423, e8C_5020, e8C_3930]
def e8Kt_3942 : Fin 10 → Fin 10 → ℕ := ![e8K_3542, e8K_5270, e8K_3468, e8K_5022, e8K_4491, e8K_3937, e8K_3959, e8K_2423, e8K_5020, e8K_3930]
theorem e8ok_3942 : CheckData e8C_3942 e8K_3942 e8P_3942 e8G_3942 e8Ct_3942 e8Kt_3942 e8Q_3942 e8H_3942 := by
  decide +kernel
theorem e8ca_3942 : e8cert.CheckAt ⟨3942, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3942
def e8Ct_3943 : Fin 10 → Mat 10 := ![e8C_3544, e8C_4881, e8C_3860, e8C_2466, e8C_4105, e8C_2425, e8C_2583, e8C_3934, e8C_2507, e8C_4458]
def e8Kt_3943 : Fin 10 → Fin 10 → ℕ := ![e8K_3544, e8K_4881, e8K_3860, e8K_2466, e8K_4105, e8K_2425, e8K_2583, e8K_3934, e8K_2507, e8K_4458]
theorem e8ok_3943 : CheckData e8C_3943 e8K_3943 e8P_3943 e8G_3943 e8Ct_3943 e8Kt_3943 e8Q_3943 e8H_3943 := by
  decide +kernel
theorem e8ca_3943 : e8cert.CheckAt ⟨3943, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3943
def e8Ct_3944 : Fin 10 → Mat 10 := ![e8C_3545, e8C_5331, e8C_3492, e8C_2900, e8C_2946, e8C_5037, e8C_3947, e8C_3935, e8C_2426, e8C_2425]
def e8Kt_3944 : Fin 10 → Fin 10 → ℕ := ![e8K_3545, e8K_5331, e8K_3492, e8K_2900, e8K_2946, e8K_5037, e8K_3947, e8K_3935, e8K_2426, e8K_2425]
theorem e8ok_3944 : CheckData e8C_3944 e8K_3944 e8P_3944 e8G_3944 e8Ct_3944 e8Kt_3944 e8Q_3944 e8H_3944 := by
  decide +kernel
theorem e8ca_3944 : e8cert.CheckAt ⟨3944, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3944
def e8Ct_3945 : Fin 10 → Mat 10 := ![e8C_3546, e8C_2426, e8C_5291, e8C_4076, e8C_2654, e8C_5332, e8C_2429, e8C_3936, e8C_5331, e8C_3282]
def e8Kt_3945 : Fin 10 → Fin 10 → ℕ := ![e8K_3546, e8K_2426, e8K_5291, e8K_4076, e8K_2654, e8K_5332, e8K_2429, e8K_3936, e8K_5331, e8K_3282]
theorem e8ok_3945 : CheckData e8C_3945 e8K_3945 e8P_3945 e8G_3945 e8Ct_3945 e8Kt_3945 e8Q_3945 e8H_3945 := by
  decide +kernel
theorem e8ca_3945 : e8cert.CheckAt ⟨3945, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3945
def e8Ct_3946 : Fin 10 → Mat 10 := ![e8C_3547, e8C_5332, e8C_3490, e8C_2927, e8C_2997, e8C_2426, e8C_3951, e8C_3937, e8C_4769, e8C_2926]
def e8Kt_3946 : Fin 10 → Fin 10 → ℕ := ![e8K_3547, e8K_5332, e8K_3490, e8K_2927, e8K_2997, e8K_2426, e8K_3951, e8K_3937, e8K_4769, e8K_2926]
theorem e8ok_3946 : CheckData e8C_3946 e8K_3946 e8P_3946 e8G_3946 e8Ct_3946 e8Kt_3946 e8Q_3946 e8H_3946 := by
  decide +kernel
theorem e8ca_3946 : e8cert.CheckAt ⟨3946, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3946
def e8Ct_3947 : Fin 10 → Mat 10 := ![e8C_3548, e8C_5333, e8C_3495, e8C_2901, e8C_2947, e8C_4459, e8C_2428, e8C_3010, e8C_3944, e8C_2427]
def e8Kt_3947 : Fin 10 → Fin 10 → ℕ := ![e8K_3548, e8K_5333, e8K_3495, e8K_2901, e8K_2947, e8K_4459, e8K_2428, e8K_3010, e8K_3944, e8K_2427]
theorem e8ok_3947 : CheckData e8C_3947 e8K_3947 e8P_3947 e8G_3947 e8Ct_3947 e8Kt_3947 e8Q_3947 e8H_3947 := by
  decide +kernel
theorem e8ca_3947 : e8cert.CheckAt ⟨3947, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3947
def e8Ct_3948 : Fin 10 → Mat 10 := ![e8C_3549, e8C_2428, e8C_5292, e8C_4082, e8C_2655, e8C_5334, e8C_5333, e8C_3952, e8C_2429, e8C_3284]
def e8Kt_3948 : Fin 10 → Fin 10 → ℕ := ![e8K_3549, e8K_2428, e8K_5292, e8K_4082, e8K_2655, e8K_5334, e8K_5333, e8K_3952, e8K_2429, e8K_3284]
theorem e8ok_3948 : CheckData e8C_3948 e8K_3948 e8P_3948 e8G_3948 e8Ct_3948 e8Kt_3948 e8Q_3948 e8H_3948 := by
  decide +kernel
theorem e8ca_3948 : e8cert.CheckAt ⟨3948, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3948
def e8Ct_3949 : Fin 10 → Mat 10 := ![e8C_3550, e8C_5334, e8C_3457, e8C_4351, e8C_4481, e8C_2428, e8C_5014, e8C_3953, e8C_2430, e8C_3907]
def e8Kt_3949 : Fin 10 → Fin 10 → ℕ := ![e8K_3550, e8K_5334, e8K_3457, e8K_4351, e8K_4481, e8K_2428, e8K_5014, e8K_3953, e8K_2430, e8K_3907]
theorem e8ok_3949 : CheckData e8C_3949 e8K_3949 e8P_3949 e8G_3949 e8Ct_3949 e8Kt_3949 e8Q_3949 e8H_3949 := by
  decide +kernel
theorem e8ca_3949 : e8cert.CheckAt ⟨3949, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3949

theorem e8chunk78 : ∀ (i : ℕ) (h : i < 5739), 3900 ≤ i → i < 3950 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_3900, e8ca_3901, e8ca_3902, e8ca_3903, e8ca_3904, e8ca_3905, e8ca_3906, e8ca_3907, e8ca_3908, e8ca_3909, e8ca_3910, e8ca_3911, e8ca_3912, e8ca_3913, e8ca_3914, e8ca_3915, e8ca_3916, e8ca_3917, e8ca_3918, e8ca_3919, e8ca_3920, e8ca_3921, e8ca_3922, e8ca_3923, e8ca_3924, e8ca_3925, e8ca_3926, e8ca_3927, e8ca_3928, e8ca_3929, e8ca_3930, e8ca_3931, e8ca_3932, e8ca_3933, e8ca_3934, e8ca_3935, e8ca_3936, e8ca_3937, e8ca_3938, e8ca_3939, e8ca_3940, e8ca_3941, e8ca_3942, e8ca_3943, e8ca_3944, e8ca_3945, e8ca_3946, e8ca_3947, e8ca_3948, e8ca_3949]

end QuiverMutation.COQ3
