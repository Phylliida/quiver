import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4900–4949 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4900 : Fin 10 → Mat 10 := ![e8C_4687, e8C_3843, e8C_5279, e8C_3842, e8C_3747, e8C_3441, e8C_4889, e8C_3293, e8C_3440, e8C_4872]
def e8Kt_4900 : Fin 10 → Fin 10 → ℕ := ![e8K_4687, e8K_3843, e8K_5279, e8K_3842, e8K_3747, e8K_3441, e8K_4889, e8K_3293, e8K_3440, e8K_4872]
theorem e8ok_4900 : CheckData e8C_4900 e8K_4900 e8P_4900 e8G_4900 e8Ct_4900 e8Kt_4900 e8Q_4900 e8H_4900 := by
  decide +kernel
theorem e8ca_4900 : e8cert.CheckAt ⟨4900, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4900
def e8Ct_4901 : Fin 10 → Mat 10 := ![e8C_3324, e8C_3359, e8C_3326, e8C_3377, e8C_4905, e8C_4776, e8C_4906, e8C_3313, e8C_4902, e8C_3294]
def e8Kt_4901 : Fin 10 → Fin 10 → ℕ := ![e8K_3324, e8K_3359, e8K_3326, e8K_3377, e8K_4905, e8K_4776, e8K_4906, e8K_3313, e8K_4902, e8K_3294]
theorem e8ok_4901 : CheckData e8C_4901 e8K_4901 e8P_4901 e8G_4901 e8Ct_4901 e8Kt_4901 e8Q_4901 e8H_4901 := by
  decide +kernel
theorem e8ca_4901 : e8cert.CheckAt ⟨4901, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4901
def e8Ct_4902 : Fin 10 → Mat 10 := ![e8C_3326, e8C_4905, e8C_3333, e8C_3375, e8C_4937, e8C_4772, e8C_3357, e8C_4905, e8C_3295, e8C_4901]
def e8Kt_4902 : Fin 10 → Fin 10 → ℕ := ![e8K_3326, e8K_4905, e8K_3333, e8K_3375, e8K_4937, e8K_4772, e8K_3357, e8K_4905, e8K_3295, e8K_4901]
theorem e8ok_4902 : CheckData e8C_4902 e8K_4902 e8P_4902 e8G_4902 e8Ct_4902 e8Kt_4902 e8Q_4902 e8H_4902 := by
  decide +kernel
theorem e8ca_4902 : e8cert.CheckAt ⟨4902, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4902
def e8Ct_4903 : Fin 10 → Mat 10 := ![e8C_3998, e8C_4958, e8C_4566, e8C_3297, e8C_4564, e8C_4917, e8C_3991, e8C_3994, e8C_3298, e8C_4861]
def e8Kt_4903 : Fin 10 → Fin 10 → ℕ := ![e8K_3998, e8K_4958, e8K_4566, e8K_3297, e8K_4564, e8K_4917, e8K_3991, e8K_3994, e8K_3298, e8K_4861]
theorem e8ok_4903 : CheckData e8C_4903 e8K_4903 e8P_4903 e8G_4903 e8Ct_4903 e8Kt_4903 e8Q_4903 e8H_4903 := by
  decide +kernel
theorem e8ca_4903 : e8cert.CheckAt ⟨4903, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4903
def e8Ct_4904 : Fin 10 → Mat 10 := ![e8C_3328, e8C_3358, e8C_3342, e8C_3994, e8C_4772, e8C_3392, e8C_4906, e8C_3297, e8C_4905, e8C_3313]
def e8Kt_4904 : Fin 10 → Fin 10 → ℕ := ![e8K_3328, e8K_3358, e8K_3342, e8K_3994, e8K_4772, e8K_3392, e8K_4906, e8K_3297, e8K_4905, e8K_3313]
theorem e8ok_4904 : CheckData e8C_4904 e8K_4904 e8P_4904 e8G_4904 e8Ct_4904 e8Kt_4904 e8Q_4904 e8H_4904 := by
  decide +kernel
theorem e8ca_4904 : e8cert.CheckAt ⟨4904, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4904
def e8Ct_4905 : Fin 10 → Mat 10 := ![e8C_3333, e8C_4937, e8C_3359, e8C_3395, e8C_4902, e8C_3332, e8C_4901, e8C_4904, e8C_3299, e8C_4902]
def e8Kt_4905 : Fin 10 → Fin 10 → ℕ := ![e8K_3333, e8K_4937, e8K_3359, e8K_3395, e8K_4902, e8K_3332, e8K_4901, e8K_4904, e8K_3299, e8K_4902]
theorem e8ok_4905 : CheckData e8C_4905 e8K_4905 e8P_4905 e8G_4905 e8Ct_4905 e8Kt_4905 e8Q_4905 e8H_4905 := by
  decide +kernel
theorem e8ca_4905 : e8cert.CheckAt ⟨4905, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4905
def e8Ct_4906 : Fin 10 → Mat 10 := ![e8C_3334, e8C_3348, e8C_3362, e8C_3339, e8C_4904, e8C_3312, e8C_3308, e8C_4901, e8C_3357, e8C_3300]
def e8Kt_4906 : Fin 10 → Fin 10 → ℕ := ![e8K_3334, e8K_3348, e8K_3362, e8K_3339, e8K_4904, e8K_3312, e8K_3308, e8K_4901, e8K_3357, e8K_3300]
theorem e8ok_4906 : CheckData e8C_4906 e8K_4906 e8P_4906 e8G_4906 e8Ct_4906 e8Kt_4906 e8Q_4906 e8H_4906 := by
  decide +kernel
theorem e8ca_4906 : e8cert.CheckAt ⟨4906, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4906
def e8Ct_4907 : Fin 10 → Mat 10 := ![e8C_4569, e8C_5492, e8C_4555, e8C_3303, e8C_5357, e8C_5404, e8C_4552, e8C_4910, e8C_3304, e8C_4863]
def e8Kt_4907 : Fin 10 → Fin 10 → ℕ := ![e8K_4569, e8K_5492, e8K_4555, e8K_3303, e8K_5357, e8K_5404, e8K_4552, e8K_4910, e8K_3304, e8K_4863]
theorem e8ok_4907 : CheckData e8C_4907 e8K_4907 e8P_4907 e8G_4907 e8Ct_4907 e8Kt_4907 e8Q_4907 e8H_4907 := by
  decide +kernel
theorem e8ca_4907 : e8cert.CheckAt ⟨4907, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4907
def e8Ct_4908 : Fin 10 → Mat 10 := ![e8C_3337, e8C_3347, e8C_3320, e8C_4552, e8C_3402, e8C_3367, e8C_3303, e8C_3312, e8C_4776, e8C_3308]
def e8Kt_4908 : Fin 10 → Fin 10 → ℕ := ![e8K_3337, e8K_3347, e8K_3320, e8K_4552, e8K_3402, e8K_3367, e8K_3303, e8K_3312, e8K_4776, e8K_3308]
theorem e8ok_4908 : CheckData e8C_4908 e8K_4908 e8P_4908 e8G_4908 e8Ct_4908 e8Kt_4908 e8Q_4908 e8H_4908 := by
  decide +kernel
theorem e8ca_4908 : e8cert.CheckAt ⟨4908, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4908
def e8Ct_4909 : Fin 10 → Mat 10 := ![e8C_4640, e8C_3304, e8C_4645, e8C_3966, e8C_5477, e8C_5407, e8C_4975, e8C_3309, e8C_5492, e8C_3908]
def e8Kt_4909 : Fin 10 → Fin 10 → ℕ := ![e8K_4640, e8K_3304, e8K_4645, e8K_3966, e8K_5477, e8K_5407, e8K_4975, e8K_3309, e8K_5492, e8K_3908]
theorem e8ok_4909 : CheckData e8C_4909 e8K_4909 e8P_4909 e8G_4909 e8Ct_4909 e8Kt_4909 e8Q_4909 e8H_4909 := by
  decide +kernel
theorem e8ca_4909 : e8cert.CheckAt ⟨4909, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4909
def e8Ct_4910 : Fin 10 → Mat 10 := ![e8C_4745, e8C_5613, e8C_4768, e8C_3306, e8C_5363, e8C_5410, e8C_4746, e8C_3307, e8C_4907, e8C_4865]
def e8Kt_4910 : Fin 10 → Fin 10 → ℕ := ![e8K_4745, e8K_5613, e8K_4768, e8K_3306, e8K_5363, e8K_5410, e8K_4746, e8K_3307, e8K_4907, e8K_4865]
theorem e8ok_4910 : CheckData e8C_4910 e8K_4910 e8P_4910 e8G_4910 e8Ct_4910 e8Kt_4910 e8Q_4910 e8H_4910 := by
  decide +kernel
theorem e8ca_4910 : e8cert.CheckAt ⟨4910, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4910
def e8Ct_4911 : Fin 10 → Mat 10 := ![e8C_4927, e8C_3307, e8C_5621, e8C_3969, e8C_5478, e8C_5416, e8C_5565, e8C_5613, e8C_3309, e8C_3912]
def e8Kt_4911 : Fin 10 → Fin 10 → ℕ := ![e8K_4927, e8K_3307, e8K_5621, e8K_3969, e8K_5478, e8K_5416, e8K_5565, e8K_5613, e8K_3309, e8K_3912]
theorem e8ok_4911 : CheckData e8C_4911 e8K_4911 e8P_4911 e8G_4911 e8Ct_4911 e8Kt_4911 e8Q_4911 e8H_4911 := by
  decide +kernel
theorem e8ca_4911 : e8cert.CheckAt ⟨4911, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4911
def e8Ct_4912 : Fin 10 → Mat 10 := ![e8C_3607, e8C_5621, e8C_3307, e8C_4111, e8C_5370, e8C_5474, e8C_3353, e8C_4768, e8C_3310, e8C_4866]
def e8Kt_4912 : Fin 10 → Fin 10 → ℕ := ![e8K_3607, e8K_5621, e8K_3307, e8K_4111, e8K_5370, e8K_5474, e8K_3353, e8K_4768, e8K_3310, e8K_4866]
theorem e8ok_4912 : CheckData e8C_4912 e8K_4912 e8P_4912 e8G_4912 e8Ct_4912 e8Kt_4912 e8Q_4912 e8H_4912 := by
  decide +kernel
theorem e8ca_4912 : e8cert.CheckAt ⟨4912, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4912
def e8Ct_4913 : Fin 10 → Mat 10 := ![e8C_3589, e8C_4640, e8C_3353, e8C_3308, e8C_5371, e8C_5415, e8C_3307, e8C_3339, e8C_3311, e8C_3991]
def e8Kt_4913 : Fin 10 → Fin 10 → ℕ := ![e8K_3589, e8K_4640, e8K_3353, e8K_3308, e8K_5371, e8K_5415, e8K_3307, e8K_3339, e8K_3311, e8K_3991]
theorem e8ok_4913 : CheckData e8C_4913 e8K_4913 e8P_4913 e8G_4913 e8Ct_4913 e8Kt_4913 e8Q_4913 e8H_4913 := by
  decide +kernel
theorem e8ca_4913 : e8cert.CheckAt ⟨4913, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4913
def e8Ct_4914 : Fin 10 → Mat 10 := ![e8C_4462, e8C_3310, e8C_3309, e8C_4890, e8C_5484, e8C_5475, e8C_5651, e8C_4645, e8C_5621, e8C_3915]
def e8Kt_4914 : Fin 10 → Fin 10 → ℕ := ![e8K_4462, e8K_3310, e8K_3309, e8K_4890, e8K_5484, e8K_5475, e8K_5651, e8K_4645, e8K_5621, e8K_3915]
theorem e8ok_4914 : CheckData e8C_4914 e8K_4914 e8P_4914 e8G_4914 e8Ct_4914 e8Kt_4914 e8Q_4914 e8H_4914 := by
  decide +kernel
theorem e8ca_4914 : e8cert.CheckAt ⟨4914, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4914
def e8Ct_4915 : Fin 10 → Mat 10 := ![e8C_4863, e8C_4864, e8C_5651, e8C_5349, e8C_5485, e8C_5183, e8C_3309, e8C_5357, e8C_5565, e8C_5324]
def e8Kt_4915 : Fin 10 → Fin 10 → ℕ := ![e8K_4863, e8K_4864, e8K_5651, e8K_5349, e8K_5485, e8K_5183, e8K_3309, e8K_5357, e8K_5565, e8K_5324]
theorem e8ok_4915 : CheckData e8C_4915 e8K_4915 e8P_4915 e8G_4915 e8Ct_4915 e8Kt_4915 e8Q_4915 e8H_4915 := by
  decide +kernel
theorem e8ca_4915 : e8cert.CheckAt ⟨4915, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4915
def e8Ct_4916 : Fin 10 → Mat 10 := ![e8C_3606, e8C_4931, e8C_3311, e8C_4128, e8C_5386, e8C_5472, e8C_3310, e8C_3380, e8C_3353, e8C_4015]
def e8Kt_4916 : Fin 10 → Fin 10 → ℕ := ![e8K_3606, e8K_4931, e8K_3311, e8K_4128, e8K_5386, e8K_5472, e8K_3310, e8K_3380, e8K_3353, e8K_4015]
theorem e8ok_4916 : CheckData e8C_4916 e8K_4916 e8P_4916 e8G_4916 e8Ct_4916 e8Kt_4916 e8Q_4916 e8H_4916 := by
  decide +kernel
theorem e8ca_4916 : e8cert.CheckAt ⟨4916, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4916
def e8Ct_4917 : Fin 10 → Mat 10 := ![e8C_4940, e8C_4952, e8C_4995, e8C_3317, e8C_3774, e8C_5400, e8C_4903, e8C_4953, e8C_3318, e8C_3772]
def e8Kt_4917 : Fin 10 → Fin 10 → ℕ := ![e8K_4940, e8K_4952, e8K_4995, e8K_3317, e8K_3774, e8K_5400, e8K_4903, e8K_4953, e8K_3318, e8K_3772]
theorem e8ok_4917 : CheckData e8C_4917 e8K_4917 e8P_4917 e8G_4917 e8Ct_4917 e8Kt_4917 e8Q_4917 e8H_4917 := by
  decide +kernel
theorem e8ca_4917 : e8cert.CheckAt ⟨4917, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4917
def e8Ct_4918 : Fin 10 → Mat 10 := ![e8C_4948, e8C_4950, e8C_4138, e8C_3324, e8C_4952, e8C_4938, e8C_4922, e8C_4125, e8C_4995, e8C_4688]
def e8Kt_4918 : Fin 10 → Fin 10 → ℕ := ![e8K_4948, e8K_4950, e8K_4138, e8K_3324, e8K_4952, e8K_4938, e8K_4922, e8K_4125, e8K_4995, e8K_4688]
theorem e8ok_4918 : CheckData e8C_4918 e8K_4918 e8P_4918 e8G_4918 e8Ct_4918 e8Kt_4918 e8Q_4918 e8H_4918 := by
  decide +kernel
theorem e8ca_4918 : e8cert.CheckAt ⟨4918, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4918
def e8Ct_4919 : Fin 10 → Mat 10 := ![e8C_4148, e8C_4145, e8C_4036, e8C_3326, e8C_4953, e8C_4939, e8C_4023, e8C_3474, e8C_3325, e8C_4995]
def e8Kt_4919 : Fin 10 → Fin 10 → ℕ := ![e8K_4148, e8K_4145, e8K_4036, e8K_3326, e8K_4953, e8K_4939, e8K_4023, e8K_3474, e8K_3325, e8K_4995]
theorem e8ok_4919 : CheckData e8C_4919 e8K_4919 e8P_4919 e8G_4919 e8Ct_4919 e8Kt_4919 e8Q_4919 e8H_4919 := by
  decide +kernel
theorem e8ca_4919 : e8cert.CheckAt ⟨4919, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4919
def e8Ct_4920 : Fin 10 → Mat 10 := ![e8C_4473, e8C_3327, e8C_5259, e8C_3977, e8C_4954, e8C_4941, e8C_3508, e8C_3988, e8C_3330, e8C_3572]
def e8Kt_4920 : Fin 10 → Fin 10 → ℕ := ![e8K_4473, e8K_3327, e8K_5259, e8K_3977, e8K_4954, e8K_4941, e8K_3508, e8K_3988, e8K_3330, e8K_3572]
theorem e8ok_4920 : CheckData e8C_4920 e8K_4920 e8P_4920 e8G_4920 e8Ct_4920 e8Kt_4920 e8Q_4920 e8H_4920 := by
  decide +kernel
theorem e8ca_4920 : e8cert.CheckAt ⟨4920, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4920
def e8Ct_4921 : Fin 10 → Mat 10 := ![e8C_3330, e8C_4424, e8C_5450, e8C_3979, e8C_5162, e8C_4942, e8C_5314, e8C_5518, e8C_4473, e8C_3574]
def e8Kt_4921 : Fin 10 → Fin 10 → ℕ := ![e8K_3330, e8K_4424, e8K_5450, e8K_3979, e8K_5162, e8K_4942, e8K_5314, e8K_5518, e8K_4473, e8K_3574]
theorem e8ok_4921 : CheckData e8C_4921 e8K_4921 e8P_4921 e8G_4921 e8Ct_4921 e8Kt_4921 e8Q_4921 e8H_4921 := by
  decide +kernel
theorem e8ca_4921 : e8cert.CheckAt ⟨4921, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4921
def e8Ct_4922 : Fin 10 → Mat 10 := ![e8C_4923, e8C_5553, e8C_3974, e8C_3334, e8C_4958, e8C_3973, e8C_4109, e8C_4918, e8C_4566, e8C_4694]
def e8Kt_4922 : Fin 10 → Fin 10 → ℕ := ![e8K_4923, e8K_5553, e8K_3974, e8K_3334, e8K_4958, e8K_3973, e8K_4109, e8K_4918, e8K_4566, e8K_4694]
theorem e8ok_4922 : CheckData e8C_4922 e8K_4922 e8P_4922 e8G_4922 e8Ct_4922 e8Kt_4922 e8Q_4922 e8H_4922 := by
  decide +kernel
theorem e8ca_4922 : e8cert.CheckAt ⟨4922, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4922
def e8Ct_4923 : Fin 10 → Mat 10 := ![e8C_5415, e8C_3336, e8C_5452, e8C_3989, e8C_4948, e8C_5349, e8C_4922, e8C_4926, e8C_3339, e8C_3587]
def e8Kt_4923 : Fin 10 → Fin 10 → ℕ := ![e8K_5415, e8K_3336, e8K_5452, e8K_3989, e8K_4948, e8K_5349, e8K_4922, e8K_4926, e8K_3339, e8K_3587]
theorem e8ok_4923 : CheckData e8C_4923 e8K_4923 e8P_4923 e8G_4923 e8Ct_4923 e8Kt_4923 e8Q_4923 e8H_4923 := by
  decide +kernel
theorem e8ca_4923 : e8cert.CheckAt ⟨4923, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4923
def e8Ct_4924 : Fin 10 → Mat 10 := ![e8C_3370, e8C_3993, e8C_3350, e8C_3993, e8C_3338, e8C_4998, e8C_3370, e8C_3350, e8C_4998, e8C_3338]
def e8Kt_4924 : Fin 10 → Fin 10 → ℕ := ![e8K_3370, e8K_3993, e8K_3350, e8K_3993, e8K_3338, e8K_4998, e8K_3370, e8K_3350, e8K_4998, e8K_3338]
theorem e8ok_4924 : CheckData e8C_4924 e8K_4924 e8P_4924 e8G_4924 e8Ct_4924 e8Kt_4924 e8Q_4924 e8H_4924 := by
  decide +kernel
theorem e8ca_4924 : e8cert.CheckAt ⟨4924, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4924
def e8Ct_4925 : Fin 10 → Mat 10 := ![e8C_4744, e8C_5565, e8C_5594, e8C_4091, e8C_4998, e8C_3338, e8C_4787, e8C_3351, e8C_5543, e8C_4672]
def e8Kt_4925 : Fin 10 → Fin 10 → ℕ := ![e8K_4744, e8K_5565, e8K_5594, e8K_4091, e8K_4998, e8K_3338, e8K_4787, e8K_3351, e8K_5543, e8K_4672]
theorem e8ok_4925 : CheckData e8C_4925 e8K_4925 e8P_4925 e8G_4925 e8Ct_4925 e8Kt_4925 e8Q_4925 e8H_4925 := by
  decide +kernel
theorem e8ca_4925 : e8cert.CheckAt ⟨4925, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4925
def e8Ct_4926 : Fin 10 → Mat 10 := ![e8C_5593, e8C_3343, e8C_5457, e8C_4002, e8C_4949, e8C_5483, e8C_4694, e8C_3345, e8C_4923, e8C_3597]
def e8Kt_4926 : Fin 10 → Fin 10 → ℕ := ![e8K_5593, e8K_3343, e8K_5457, e8K_4002, e8K_4949, e8K_5483, e8K_4694, e8K_3345, e8K_4923, e8K_3597]
theorem e8ok_4926 : CheckData e8C_4926 e8K_4926 e8P_4926 e8G_4926 e8Ct_4926 e8Kt_4926 e8Q_4926 e8H_4926 := by
  decide +kernel
theorem e8ca_4926 : e8cert.CheckAt ⟨4926, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4926
def e8Ct_4927 : Fin 10 → Mat 10 := ![e8C_4930, e8C_3344, e8C_4764, e8C_4911, e8C_5567, e8C_5582, e8C_4639, e8C_4743, e8C_3349, e8C_4700]
def e8Kt_4927 : Fin 10 → Fin 10 → ℕ := ![e8K_4930, e8K_3344, e8K_4764, e8K_4911, e8K_5567, e8K_5582, e8K_4639, e8K_4743, e8K_3349, e8K_4700]
theorem e8ok_4927 : CheckData e8C_4927 e8K_4927 e8P_4927 e8G_4927 e8Ct_4927 e8Kt_4927 e8Q_4927 e8H_4927 := by
  decide +kernel
theorem e8ca_4927 : e8cert.CheckAt ⟨4927, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4927
def e8Ct_4928 : Fin 10 → Mat 10 := ![e8C_3371, e8C_5570, e8C_4252, e8C_4006, e8C_3344, e8C_5001, e8C_4234, e8C_5454, e8C_3350, e8C_4701]
def e8Kt_4928 : Fin 10 → Fin 10 → ℕ := ![e8K_3371, e8K_5570, e8K_4252, e8K_4006, e8K_3344, e8K_5001, e8K_4234, e8K_5454, e8K_3350, e8K_4701]
theorem e8ok_4928 : CheckData e8C_4928 e8K_4928 e8P_4928 e8G_4928 e8Ct_4928 e8Kt_4928 e8Q_4928 e8H_4928 := by
  decide +kernel
theorem e8ca_4928 : e8cert.CheckAt ⟨4928, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4928
def e8Ct_4929 : Fin 10 → Mat 10 := ![e8C_4755, e8C_5582, e8C_5657, e8C_4110, e8C_5001, e8C_3344, e8C_4674, e8C_5611, e8C_3351, e8C_4679]
def e8Kt_4929 : Fin 10 → Fin 10 → ℕ := ![e8K_4755, e8K_5582, e8K_5657, e8K_4110, e8K_5001, e8K_3344, e8K_4674, e8K_5611, e8K_3351, e8K_4679]
theorem e8ok_4929 : CheckData e8C_4929 e8K_4929 e8P_4929 e8G_4929 e8Ct_4929 e8Kt_4929 e8Q_4929 e8H_4929 := by
  decide +kernel
theorem e8ca_4929 : e8cert.CheckAt ⟨4929, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4929
def e8Ct_4930 : Fin 10 → Mat 10 := ![e8C_3345, e8C_4927, e8C_5459, e8C_4004, e8C_5472, e8C_5474, e8C_4638, e8C_5593, e8C_3353, e8C_3599]
def e8Kt_4930 : Fin 10 → Fin 10 → ℕ := ![e8K_3345, e8K_4927, e8K_5459, e8K_4004, e8K_5472, e8K_5474, e8K_4638, e8K_5593, e8K_3353, e8K_3599]
theorem e8ok_4930 : CheckData e8C_4930 e8K_4930 e8P_4930 e8G_4930 e8Ct_4930 e8Kt_4930 e8Q_4930 e8H_4930 := by
  decide +kernel
theorem e8ca_4930 : e8cert.CheckAt ⟨4930, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4930
def e8Ct_4931 : Fin 10 → Mat 10 := ![e8C_4916, e8C_4933, e8C_4869, e8C_4302, e8C_3349, e8C_5651, e8C_4865, e8C_4864, e8C_5567, e8C_4703]
def e8Kt_4931 : Fin 10 → Fin 10 → ℕ := ![e8K_4916, e8K_4933, e8K_4869, e8K_4302, e8K_3349, e8K_5651, e8K_4865, e8K_4864, e8K_5567, e8K_4703]
theorem e8ok_4931 : CheckData e8C_4931 e8K_4931 e8P_4931 e8G_4931 e8Ct_4931 e8Kt_4931 e8Q_4931 e8H_4931 := by
  decide +kernel
theorem e8ca_4931 : e8cert.CheckAt ⟨4931, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4931
def e8Ct_4932 : Fin 10 → Mat 10 := ![e8C_5621, e8C_3351, e8C_5658, e8C_4127, e8C_5651, e8C_3349, e8C_4886, e8C_5565, e8C_5582, e8C_4684]
def e8Kt_4932 : Fin 10 → Fin 10 → ℕ := ![e8K_5621, e8K_3351, e8K_5658, e8K_4127, e8K_5651, e8K_3349, e8K_4886, e8K_5565, e8K_5582, e8K_4684]
theorem e8ok_4932 : CheckData e8C_4932 e8K_4932 e8P_4932 e8G_4932 e8Ct_4932 e8Kt_4932 e8Q_4932 e8H_4932 := by
  decide +kernel
theorem e8ca_4932 : e8cert.CheckAt ⟨4932, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4932
def e8Ct_4933 : Fin 10 → Mat 10 := ![e8C_3372, e8C_3350, e8C_4020, e8C_4018, e8C_4931, e8C_4980, e8C_4868, e8C_3993, e8C_5570, e8C_4704]
def e8Kt_4933 : Fin 10 → Fin 10 → ℕ := ![e8K_3372, e8K_3350, e8K_4020, e8K_4018, e8K_4931, e8K_4980, e8K_4868, e8K_3993, e8K_5570, e8K_4704]
theorem e8ok_4933 : CheckData e8C_4933 e8K_4933 e8P_4933 e8G_4933 e8Ct_4933 e8Kt_4933 e8Q_4933 e8H_4933 := by
  decide +kernel
theorem e8ca_4933 : e8cert.CheckAt ⟨4933, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4933
def e8Ct_4934 : Fin 10 → Mat 10 := ![e8C_3727, e8C_5658, e8C_3351, e8C_4121, e8C_4259, e8C_4254, e8C_5648, e8C_5594, e8C_5657, e8C_3730]
def e8Kt_4934 : Fin 10 → Fin 10 → ℕ := ![e8K_3727, e8K_5658, e8K_3351, e8K_4121, e8K_4259, e8K_4254, e8K_5648, e8K_5594, e8K_5657, e8K_3730]
theorem e8ok_4934 : CheckData e8C_4934 e8K_4934 e8P_4934 e8G_4934 e8Ct_4934 e8Kt_4934 e8Q_4934 e8H_4934 := by
  decide +kernel
theorem e8ca_4934 : e8cert.CheckAt ⟨4934, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4934
def e8Ct_4935 : Fin 10 → Mat 10 := ![e8C_5633, e8C_4468, e8C_3354, e8C_5388, e8C_4950, e8C_5389, e8C_4258, e8C_4938, e8C_5497, e8C_5143]
def e8Kt_4935 : Fin 10 → Fin 10 → ℕ := ![e8K_5633, e8K_4468, e8K_3354, e8K_5388, e8K_4950, e8K_5389, e8K_4258, e8K_4938, e8K_5497, e8K_5143]
theorem e8ok_4935 : CheckData e8C_4935 e8K_4935 e8P_4935 e8G_4935 e8Ct_4935 e8Kt_4935 e8Q_4935 e8H_4935 := by
  decide +kernel
theorem e8ca_4935 : e8cert.CheckAt ⟨4935, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4935
def e8Ct_4936 : Fin 10 → Mat 10 := ![e8C_4744, e8C_4468, e8C_3356, e8C_4292, e8C_4951, e8C_4788, e8C_5388, e8C_4787, e8C_5490, e8C_5476]
def e8Kt_4936 : Fin 10 → Fin 10 → ℕ := ![e8K_4744, e8K_4468, e8K_3356, e8K_4292, e8K_4951, e8K_4788, e8K_5388, e8K_4787, e8K_5490, e8K_5476]
theorem e8ok_4936 : CheckData e8C_4936 e8K_4936 e8P_4936 e8G_4936 e8Ct_4936 e8Kt_4936 e8Q_4936 e8H_4936 := by
  decide +kernel
theorem e8ca_4936 : e8cert.CheckAt ⟨4936, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4936
def e8Ct_4937 : Fin 10 → Mat 10 := ![e8C_4905, e8C_4905, e8C_4902, e8C_3383, e8C_3358, e8C_4902, e8C_3358, e8C_4902, e8C_3358, e8C_4905]
def e8Kt_4937 : Fin 10 → Fin 10 → ℕ := ![e8K_4905, e8K_4905, e8K_4902, e8K_3383, e8K_3358, e8K_4902, e8K_3358, e8K_4902, e8K_3358, e8K_4905]
theorem e8ok_4937 : CheckData e8C_4937 e8K_4937 e8P_4937 e8G_4937 e8Ct_4937 e8Kt_4937 e8Q_4937 e8H_4937 := by
  decide +kernel
theorem e8ca_4937 : e8cert.CheckAt ⟨4937, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4937
def e8Ct_4938 : Fin 10 → Mat 10 := ![e8C_4774, e8C_4935, e8C_4099, e8C_3360, e8C_4292, e8C_4943, e8C_4918, e8C_4090, e8C_5467, e8C_4705]
def e8Kt_4938 : Fin 10 → Fin 10 → ℕ := ![e8K_4774, e8K_4935, e8K_4099, e8K_3360, e8K_4292, e8K_4943, e8K_4918, e8K_4090, e8K_5467, e8K_4705]
theorem e8ok_4938 : CheckData e8C_4938 e8K_4938 e8P_4938 e8G_4938 e8Ct_4938 e8Kt_4938 e8Q_4938 e8H_4938 := by
  decide +kernel
theorem e8ca_4938 : e8cert.CheckAt ⟨4938, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4938
def e8Ct_4939 : Fin 10 → Mat 10 := ![e8C_4771, e8C_4237, e8C_3964, e8C_3362, e8C_3962, e8C_4007, e8C_4919, e8C_4457, e8C_3361, e8C_5467]
def e8Kt_4939 : Fin 10 → Fin 10 → ℕ := ![e8K_4771, e8K_4237, e8K_3964, e8K_3362, e8K_3962, e8K_4007, e8K_4919, e8K_4457, e8K_3361, e8K_5467]
theorem e8ok_4939 : CheckData e8C_4939 e8K_4939 e8P_4939 e8G_4939 e8Ct_4939 e8Kt_4939 e8Q_4939 e8H_4939 := by
  decide +kernel
theorem e8ca_4939 : e8cert.CheckAt ⟨4939, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4939
def e8Ct_4940 : Fin 10 → Mat 10 := ![e8C_3363, e8C_4072, e8C_4988, e8C_4917, e8C_4960, e8C_5343, e8C_3998, e8C_4001, e8C_3364, e8C_4709]
def e8Kt_4940 : Fin 10 → Fin 10 → ℕ := ![e8K_3363, e8K_4072, e8K_4988, e8K_4917, e8K_4960, e8K_5343, e8K_3998, e8K_4001, e8K_3364, e8K_4709]
theorem e8ok_4940 : CheckData e8C_4940 e8K_4940 e8P_4940 e8G_4940 e8Ct_4940 e8Kt_4940 e8Q_4940 e8H_4940 := by
  decide +kernel
theorem e8ca_4940 : e8cert.CheckAt ⟨4940, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4940
def e8Ct_4941 : Fin 10 → Mat 10 := ![e8C_4454, e8C_3363, e8C_3785, e8C_3397, e8C_3396, e8C_3773, e8C_4920, e8C_3813, e8C_3365, e8C_3627]
def e8Kt_4941 : Fin 10 → Fin 10 → ℕ := ![e8K_4454, e8K_3363, e8K_3785, e8K_3397, e8K_3396, e8K_3773, e8K_4920, e8K_3813, e8K_3365, e8K_3627]
theorem e8ok_4941 : CheckData e8C_4941 e8K_4941 e8P_4941 e8G_4941 e8Ct_4941 e8Kt_4941 e8Q_4941 e8H_4941 := by
  decide +kernel
theorem e8ca_4941 : e8cert.CheckAt ⟨4941, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4941
def e8Ct_4942 : Fin 10 → Mat 10 := ![e8C_3365, e8C_4418, e8C_5468, e8C_4040, e8C_4822, e8C_4479, e8C_4921, e8C_4421, e8C_4454, e8C_3629]
def e8Kt_4942 : Fin 10 → Fin 10 → ℕ := ![e8K_3365, e8K_4418, e8K_5468, e8K_4040, e8K_4822, e8K_4479, e8K_4921, e8K_4421, e8K_4454, e8K_3629]
theorem e8ok_4942 : CheckData e8C_4942 e8K_4942 e8P_4942 e8G_4942 e8Ct_4942 e8Kt_4942 e8Q_4942 e8H_4942 := by
  decide +kernel
theorem e8ca_4942 : e8cert.CheckAt ⟨4942, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4942
def e8Ct_4943 : Fin 10 → Mat 10 := ![e8C_5537, e8C_5633, e8C_3970, e8C_3367, e8C_3969, e8C_4083, e8C_3973, e8C_4938, e8C_5367, e8C_4712]
def e8Kt_4943 : Fin 10 → Fin 10 → ℕ := ![e8K_5537, e8K_5633, e8K_3970, e8K_3367, e8K_3969, e8K_4083, e8K_3973, e8K_4938, e8K_5367, e8K_4712]
theorem e8ok_4943 : CheckData e8C_4943 e8K_4943 e8P_4943 e8G_4943 e8Ct_4943 e8Kt_4943 e8Q_4943 e8H_4943 := by
  decide +kernel
theorem e8ca_4943 : e8cert.CheckAt ⟨4943, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4943
def e8Ct_4944 : Fin 10 → Mat 10 := ![e8C_3368, e8C_5264, e8C_4967, e8C_4548, e8C_4631, e8C_5443, e8C_4159, e8C_4770, e8C_5373, e8C_4713]
def e8Kt_4944 : Fin 10 → Fin 10 → ℕ := ![e8K_3368, e8K_5264, e8K_4967, e8K_4548, e8K_4631, e8K_5443, e8K_4159, e8K_4770, e8K_5373, e8K_4713]
theorem e8ok_4944 : CheckData e8C_4944 e8K_4944 e8P_4944 e8G_4944 e8Ct_4944 e8Kt_4944 e8Q_4944 e8H_4944 := by
  decide +kernel
theorem e8ca_4944 : e8cert.CheckAt ⟨4944, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4944
def e8Ct_4945 : Fin 10 → Mat 10 := ![e8C_4409, e8C_3790, e8C_3375, e8C_3395, e8C_3375, e8C_3370, e8C_3370, e8C_3790, e8C_4409, e8C_3395]
def e8Kt_4945 : Fin 10 → Fin 10 → ℕ := ![e8K_4409, e8K_3790, e8K_3375, e8K_3395, e8K_3375, e8K_3370, e8K_3370, e8K_3790, e8K_4409, e8K_3395]
theorem e8ok_4945 : CheckData e8C_4945 e8K_4945 e8P_4945 e8G_4945 e8Ct_4945 e8Kt_4945 e8Q_4945 e8H_4945 := by
  decide +kernel
theorem e8ca_4945 : e8cert.CheckAt ⟨4945, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4945
def e8Ct_4946 : Fin 10 → Mat 10 := ![e8C_4410, e8C_3842, e8C_3376, e8C_3403, e8C_4787, e8C_4998, e8C_4962, e8C_4947, e8C_3370, e8C_4806]
def e8Kt_4946 : Fin 10 → Fin 10 → ℕ := ![e8K_4410, e8K_3842, e8K_3376, e8K_3403, e8K_4787, e8K_4998, e8K_4962, e8K_4947, e8K_3370, e8K_4806]
theorem e8ok_4946 : CheckData e8C_4946 e8K_4946 e8P_4946 e8G_4946 e8Ct_4946 e8Kt_4946 e8Q_4946 e8H_4946 := by
  decide +kernel
theorem e8ca_4946 : e8cert.CheckAt ⟨4946, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4946
def e8Ct_4947 : Fin 10 → Mat 10 := ![e8C_4411, e8C_3861, e8C_3378, e8C_3407, e8C_4790, e8C_5454, e8C_4965, e8C_3371, e8C_4946, e8C_4825]
def e8Kt_4947 : Fin 10 → Fin 10 → ℕ := ![e8K_4411, e8K_3861, e8K_3378, e8K_3407, e8K_4790, e8K_5454, e8K_4965, e8K_3371, e8K_4946, e8K_4825]
theorem e8ok_4947 : CheckData e8C_4947 e8K_4947 e8P_4947 e8G_4947 e8Ct_4947 e8Kt_4947 e8Q_4947 e8H_4947 := by
  decide +kernel
theorem e8ca_4947 : e8cert.CheckAt ⟨4947, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4947
def e8Ct_4948 : Fin 10 → Mat 10 := ![e8C_4774, e8C_4440, e8C_4808, e8C_3403, e8C_3794, e8C_4923, e8C_4918, e8C_4949, e8C_3377, e8C_3376]
def e8Kt_4948 : Fin 10 → Fin 10 → ℕ := ![e8K_4774, e8K_4440, e8K_4808, e8K_3403, e8K_3794, e8K_4923, e8K_4918, e8K_4949, e8K_3377, e8K_3376]
theorem e8ok_4948 : CheckData e8C_4948 e8K_4948 e8P_4948 e8G_4948 e8Ct_4948 e8Kt_4948 e8Q_4948 e8H_4948 := by
  decide +kernel
theorem e8ca_4948 : e8cert.CheckAt ⟨4948, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4948
def e8Ct_4949 : Fin 10 → Mat 10 := ![e8C_4777, e8C_4446, e8C_4827, e8C_3407, e8C_3803, e8C_4926, e8C_4688, e8C_3379, e8C_4948, e8C_3378]
def e8Kt_4949 : Fin 10 → Fin 10 → ℕ := ![e8K_4777, e8K_4446, e8K_4827, e8K_3407, e8K_3803, e8K_4926, e8K_4688, e8K_3379, e8K_4948, e8K_3378]
theorem e8ok_4949 : CheckData e8C_4949 e8K_4949 e8P_4949 e8G_4949 e8Ct_4949 e8Kt_4949 e8Q_4949 e8H_4949 := by
  decide +kernel
theorem e8ca_4949 : e8cert.CheckAt ⟨4949, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4949

theorem e8chunk98 : ∀ (i : ℕ) (h : i < 5739), 4900 ≤ i → i < 4950 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4900, e8ca_4901, e8ca_4902, e8ca_4903, e8ca_4904, e8ca_4905, e8ca_4906, e8ca_4907, e8ca_4908, e8ca_4909, e8ca_4910, e8ca_4911, e8ca_4912, e8ca_4913, e8ca_4914, e8ca_4915, e8ca_4916, e8ca_4917, e8ca_4918, e8ca_4919, e8ca_4920, e8ca_4921, e8ca_4922, e8ca_4923, e8ca_4924, e8ca_4925, e8ca_4926, e8ca_4927, e8ca_4928, e8ca_4929, e8ca_4930, e8ca_4931, e8ca_4932, e8ca_4933, e8ca_4934, e8ca_4935, e8ca_4936, e8ca_4937, e8ca_4938, e8ca_4939, e8ca_4940, e8ca_4941, e8ca_4942, e8ca_4943, e8ca_4944, e8ca_4945, e8ca_4946, e8ca_4947, e8ca_4948, e8ca_4949]

end QuiverMutation.COQ3
