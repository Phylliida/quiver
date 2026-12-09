import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 4750–4799 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_4750 : Fin 10 → Mat 10 := ![e8C_3172, e8C_5614, e8C_5203, e8C_5615, e8C_4536, e8C_3171, e8C_5616, e8C_3173, e8C_4739, e8C_5585]
def e8Kt_4750 : Fin 10 → Fin 10 → ℕ := ![e8K_3172, e8K_5614, e8K_5203, e8K_5615, e8K_4536, e8K_3171, e8K_5616, e8K_3173, e8K_4739, e8K_5585]
theorem e8ok_4750 : CheckData e8C_4750 e8K_4750 e8P_4750 e8G_4750 e8Ct_4750 e8Kt_4750 e8Q_4750 e8H_4750 := by
  decide +kernel
theorem e8ca_4750 : e8cert.CheckAt ⟨4750, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4750
def e8Ct_4751 : Fin 10 → Mat 10 := ![e8C_5617, e8C_3172, e8C_5458, e8C_5483, e8C_4572, e8C_3709, e8C_5488, e8C_3174, e8C_4740, e8C_3597]
def e8Kt_4751 : Fin 10 → Fin 10 → ℕ := ![e8K_5617, e8K_3172, e8K_5458, e8K_5483, e8K_4572, e8K_3709, e8K_5488, e8K_3174, e8K_4740, e8K_3597]
theorem e8ok_4751 : CheckData e8C_4751 e8K_4751 e8P_4751 e8G_4751 e8Ct_4751 e8Kt_4751 e8Q_4751 e8H_4751 := by
  decide +kernel
theorem e8ca_4751 : e8cert.CheckAt ⟨4751, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4751
def e8Ct_4752 : Fin 10 → Mat 10 := ![e8C_5615, e8C_5483, e8C_3895, e8C_3172, e8C_4553, e8C_3266, e8C_5423, e8C_3175, e8C_4741, e8C_3343]
def e8Kt_4752 : Fin 10 → Fin 10 → ℕ := ![e8K_5615, e8K_5483, e8K_3895, e8K_3172, e8K_4553, e8K_3266, e8K_5423, e8K_3175, e8K_4741, e8K_3343]
theorem e8ok_4752 : CheckData e8C_4752 e8K_4752 e8P_4752 e8G_4752 e8Ct_4752 e8Kt_4752 e8Q_4752 e8H_4752 := by
  decide +kernel
theorem e8ca_4752 : e8cert.CheckAt ⟨4752, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4752
def e8Ct_4753 : Fin 10 → Mat 10 := ![e8C_5616, e8C_5286, e8C_4130, e8C_4123, e8C_4571, e8C_4119, e8C_3172, e8C_4761, e8C_4742, e8C_4699]
def e8Kt_4753 : Fin 10 → Fin 10 → ℕ := ![e8K_5616, e8K_5286, e8K_4130, e8K_4123, e8K_4571, e8K_4119, e8K_3172, e8K_4761, e8K_4742, e8K_4699]
theorem e8ok_4753 : CheckData e8C_4753 e8K_4753 e8P_4753 e8G_4753 e8Ct_4753 e8Kt_4753 e8Q_4753 e8H_4753 := by
  decide +kernel
theorem e8ca_4753 : e8cert.CheckAt ⟨4753, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4753
def e8Ct_4754 : Fin 10 → Mat 10 := ![e8C_4757, e8C_3173, e8C_5212, e8C_5575, e8C_4537, e8C_4678, e8C_5618, e8C_5614, e8C_3177, e8C_5619]
def e8Kt_4754 : Fin 10 → Fin 10 → ℕ := ![e8K_4757, e8K_3173, e8K_5212, e8K_5575, e8K_4537, e8K_4678, e8K_5618, e8K_5614, e8K_3177, e8K_5619]
theorem e8ok_4754 : CheckData e8C_4754 e8K_4754 e8P_4754 e8G_4754 e8Ct_4754 e8Kt_4754 e8Q_4754 e8H_4754 := by
  decide +kernel
theorem e8ca_4754 : e8cert.CheckAt ⟨4754, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4754
def e8Ct_4755 : Fin 10 → Mat 10 := ![e8C_3175, e8C_5575, e8C_5211, e8C_3173, e8C_4312, e8C_3248, e8C_4667, e8C_5615, e8C_3178, e8C_4929]
def e8Kt_4755 : Fin 10 → Fin 10 → ℕ := ![e8K_3175, e8K_5575, e8K_5211, e8K_3173, e8K_4312, e8K_3248, e8K_4667, e8K_5615, e8K_3178, e8K_4929]
theorem e8ok_4755 : CheckData e8C_4755 e8K_4755 e8P_4755 e8G_4755 e8Ct_4755 e8Kt_4755 e8Q_4755 e8H_4755 := by
  decide +kernel
theorem e8ca_4755 : e8cert.CheckAt ⟨4755, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4755
def e8Ct_4756 : Fin 10 → Mat 10 := ![e8C_3176, e8C_5620, e8C_5213, e8C_5120, e8C_4531, e8C_4722, e8C_3173, e8C_5181, e8C_3179, e8C_5087]
def e8Kt_4756 : Fin 10 → Fin 10 → ℕ := ![e8K_3176, e8K_5620, e8K_5213, e8K_5120, e8K_4531, e8K_4722, e8K_3173, e8K_5181, e8K_3179, e8K_5087]
theorem e8ok_4756 : CheckData e8C_4756 e8K_4756 e8P_4756 e8G_4756 e8Ct_4756 e8Kt_4756 e8Q_4756 e8H_4756 := by
  decide +kernel
theorem e8ca_4756 : e8cert.CheckAt ⟨4756, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4756
def e8Ct_4757 : Fin 10 → Mat 10 := ![e8C_3174, e8C_4754, e8C_5463, e8C_5573, e8C_4573, e8C_5214, e8C_5078, e8C_5617, e8C_3180, e8C_5129]
def e8Kt_4757 : Fin 10 → Fin 10 → ℕ := ![e8K_3174, e8K_4754, e8K_5463, e8K_5573, e8K_4573, e8K_5214, e8K_5078, e8K_5617, e8K_3180, e8K_5129]
theorem e8ok_4757 : CheckData e8C_4757 e8K_4757 e8P_4757 e8G_4757 e8Ct_4757 e8Kt_4757 e8Q_4757 e8H_4757 := by
  decide +kernel
theorem e8ca_4757 : e8cert.CheckAt ⟨4757, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4757
def e8Ct_4758 : Fin 10 → Mat 10 := ![e8C_5573, e8C_3175, e8C_5304, e8C_3174, e8C_4554, e8C_4867, e8C_4303, e8C_5483, e8C_3181, e8C_3345]
def e8Kt_4758 : Fin 10 → Fin 10 → ℕ := ![e8K_5573, e8K_3175, e8K_5304, e8K_3174, e8K_4554, e8K_4867, e8K_4303, e8K_5483, e8K_3181, e8K_3345]
theorem e8ok_4758 : CheckData e8C_4758 e8K_4758 e8P_4758 e8G_4758 e8Ct_4758 e8Kt_4758 e8Q_4758 e8H_4758 := by
  decide +kernel
theorem e8ca_4758 : e8cert.CheckAt ⟨4758, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4758
def e8Ct_4759 : Fin 10 → Mat 10 := ![e8C_5083, e8C_3176, e8C_4227, e8C_3543, e8C_4562, e8C_4723, e8C_4307, e8C_5451, e8C_3184, e8C_4702]
def e8Kt_4759 : Fin 10 → Fin 10 → ℕ := ![e8K_5083, e8K_3176, e8K_4227, e8K_3543, e8K_4562, e8K_4723, e8K_4307, e8K_5451, e8K_3184, e8K_4702]
theorem e8ok_4759 : CheckData e8C_4759 e8K_4759 e8P_4759 e8G_4759 e8Ct_4759 e8Kt_4759 e8Q_4759 e8H_4759 := by
  decide +kernel
theorem e8ca_4759 : e8cert.CheckAt ⟨4759, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4759
def e8Ct_4760 : Fin 10 → Mat 10 := ![e8C_5120, e8C_3543, e8C_4400, e8C_3176, e8C_4558, e8C_4724, e8C_4663, e8C_3595, e8C_3185, e8C_3591]
def e8Kt_4760 : Fin 10 → Fin 10 → ℕ := ![e8K_5120, e8K_3543, e8K_4400, e8K_3176, e8K_4558, e8K_4724, e8K_4663, e8K_3595, e8K_3185, e8K_3591]
theorem e8ok_4760 : CheckData e8C_4760 e8K_4760 e8P_4760 e8G_4760 e8Ct_4760 e8Kt_4760 e8Q_4760 e8H_4760 := by
  decide +kernel
theorem e8ca_4760 : e8cert.CheckAt ⟨4760, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4760
def e8Ct_4761 : Fin 10 → Mat 10 := ![e8C_5181, e8C_5175, e8C_4401, e8C_3704, e8C_4561, e8C_4725, e8C_4753, e8C_3176, e8C_4396, e8C_3694]
def e8Kt_4761 : Fin 10 → Fin 10 → ℕ := ![e8K_5181, e8K_5175, e8K_4401, e8K_3704, e8K_4561, e8K_4725, e8K_4753, e8K_3176, e8K_4396, e8K_3694]
theorem e8ok_4761 : CheckData e8C_4761 e8K_4761 e8P_4761 e8G_4761 e8Ct_4761 e8Kt_4761 e8Q_4761 e8H_4761 := by
  decide +kernel
theorem e8ca_4761 : e8cert.CheckAt ⟨4761, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4761
def e8Ct_4762 : Fin 10 → Mat 10 := ![e8C_4768, e8C_3178, e8C_5231, e8C_3177, e8C_4313, e8C_4841, e8C_4882, e8C_5613, e8C_5575, e8C_5621]
def e8Kt_4762 : Fin 10 → Fin 10 → ℕ := ![e8K_4768, e8K_3178, e8K_5231, e8K_3177, e8K_4313, e8K_4841, e8K_4882, e8K_5613, e8K_5575, e8K_5621]
theorem e8ok_4762 : CheckData e8C_4762 e8K_4762 e8P_4762 e8G_4762 e8Ct_4762 e8Kt_4762 e8Q_4762 e8H_4762 := by
  decide +kernel
theorem e8ca_4762 : e8cert.CheckAt ⟨4762, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4762
def e8Ct_4763 : Fin 10 → Mat 10 := ![e8C_5037, e8C_4766, e8C_5233, e8C_5331, e8C_4538, e8C_4683, e8C_3177, e8C_5622, e8C_5618, e8C_5519]
def e8Kt_4763 : Fin 10 → Fin 10 → ℕ := ![e8K_5037, e8K_4766, e8K_5233, e8K_5331, e8K_4538, e8K_4683, e8K_3177, e8K_5622, e8K_5618, e8K_5519]
theorem e8ok_4763 : CheckData e8C_4763 e8K_4763 e8P_4763 e8G_4763 e8Ct_4763 e8Kt_4763 e8Q_4763 e8H_4763 := by
  decide +kernel
theorem e8ca_4763 : e8cert.CheckAt ⟨4763, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4763
def e8Ct_4764 : Fin 10 → Mat 10 := ![e8C_3607, e8C_4684, e8C_5234, e8C_5621, e8C_4462, e8C_3560, e8C_5519, e8C_4927, e8C_5619, e8C_3177]
def e8Kt_4764 : Fin 10 → Fin 10 → ℕ := ![e8K_3607, e8K_4684, e8K_5234, e8K_5621, e8K_4462, e8K_3560, e8K_5519, e8K_4927, e8K_5619, e8K_3177]
theorem e8ok_4764 : CheckData e8C_4764 e8K_4764 e8P_4764 e8G_4764 e8Ct_4764 e8Kt_4764 e8Q_4764 e8H_4764 := by
  decide +kernel
theorem e8ca_4764 : e8cert.CheckAt ⟨4764, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4764
def e8Ct_4765 : Fin 10 → Mat 10 := ![e8C_3183, e8C_3282, e8C_5232, e8C_4767, e8C_4310, e8C_3246, e8C_3178, e8C_4951, e8C_4667, e8C_4889]
def e8Kt_4765 : Fin 10 → Fin 10 → ℕ := ![e8K_3183, e8K_3282, e8K_5232, e8K_4767, e8K_4310, e8K_3246, e8K_3178, e8K_4951, e8K_4667, e8K_4889]
theorem e8ok_4765 : CheckData e8C_4765 e8K_4765 e8P_4765 e8G_4765 e8Ct_4765 e8Kt_4765 e8Q_4765 e8H_4765 := by
  decide +kernel
theorem e8ca_4765 : e8cert.CheckAt ⟨4765, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4765
def e8Ct_4766 : Fin 10 → Mat 10 := ![e8C_4769, e8C_3179, e8C_5236, e8C_5332, e8C_4532, e8C_4726, e8C_4763, e8C_5217, e8C_5620, e8C_5509]
def e8Kt_4766 : Fin 10 → Fin 10 → ℕ := ![e8K_4769, e8K_3179, e8K_5236, e8K_5332, e8K_4532, e8K_4726, e8K_4763, e8K_5217, e8K_5620, e8K_5509]
theorem e8ok_4766 : CheckData e8C_4766 e8K_4766 e8P_4766 e8G_4766 e8Ct_4766 e8Kt_4766 e8Q_4766 e8H_4766 := by
  decide +kernel
theorem e8ca_4766 : e8cert.CheckAt ⟨4766, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4766
def e8Ct_4767 : Fin 10 → Mat 10 := ![e8C_3185, e8C_5332, e8C_5235, e8C_3179, e8C_4530, e8C_4727, e8C_4765, e8C_4955, e8C_5120, e8C_5119]
def e8Kt_4767 : Fin 10 → Fin 10 → ℕ := ![e8K_3185, e8K_5332, e8K_5235, e8K_3179, e8K_4530, e8K_4727, e8K_4765, e8K_4955, e8K_5120, e8K_5119]
theorem e8ok_4767 : CheckData e8C_4767 e8K_4767 e8P_4767 e8G_4767 e8Ct_4767 e8Kt_4767 e8Q_4767 e8H_4767 := by
  decide +kernel
theorem e8ca_4767 : e8cert.CheckAt ⟨4767, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4767
def e8Ct_4768 : Fin 10 → Mat 10 := ![e8C_3181, e8C_4762, e8C_5306, e8C_3180, e8C_4555, e8C_5623, e8C_4881, e8C_4910, e8C_5573, e8C_4912]
def e8Kt_4768 : Fin 10 → Fin 10 → ℕ := ![e8K_3181, e8K_4762, e8K_5306, e8K_3180, e8K_4555, e8K_5623, e8K_4881, e8K_4910, e8K_5573, e8K_4912]
theorem e8ok_4768 : CheckData e8C_4768 e8K_4768 e8P_4768 e8G_4768 e8Ct_4768 e8Kt_4768 e8Q_4768 e8H_4768 := by
  decide +kernel
theorem e8ca_4768 : e8cert.CheckAt ⟨4768, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4768
def e8Ct_4769 : Fin 10 → Mat 10 := ![e8C_3184, e8C_4766, e8C_3488, e8C_3946, e8C_4563, e8C_4505, e8C_5037, e8C_4451, e8C_5083, e8C_5009]
def e8Kt_4769 : Fin 10 → Fin 10 → ℕ := ![e8K_3184, e8K_4766, e8K_3488, e8K_3946, e8K_4563, e8K_4505, e8K_5037, e8K_4451, e8K_5083, e8K_5009]
theorem e8ok_4769 : CheckData e8C_4769 e8K_4769 e8P_4769 e8G_4769 e8Ct_4769 e8Kt_4769 e8Q_4769 e8H_4769 := by
  decide +kernel
theorem e8ca_4769 : e8cert.CheckAt ⟨4769, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4769
def e8Ct_4770 : Fin 10 → Mat 10 := ![e8C_3197, e8C_3756, e8C_4280, e8C_3976, e8C_4240, e8C_4944, e8C_4771, e8C_4706, e8C_3187, e8C_3361]
def e8Kt_4770 : Fin 10 → Fin 10 → ℕ := ![e8K_3197, e8K_3756, e8K_4280, e8K_3976, e8K_4240, e8K_4944, e8K_4771, e8K_4706, e8K_3187, e8K_3361]
theorem e8ok_4770 : CheckData e8C_4770 e8K_4770 e8P_4770 e8G_4770 e8Ct_4770 e8Kt_4770 e8Q_4770 e8H_4770 := by
  decide +kernel
theorem e8ca_4770 : e8cert.CheckAt ⟨4770, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4770
def e8Ct_4771 : Fin 10 → Mat 10 := ![e8C_3203, e8C_3763, e8C_5469, e8C_4148, e8C_5361, e8C_5373, e8C_4773, e8C_4770, e8C_3190, e8C_4939]
def e8Kt_4771 : Fin 10 → Fin 10 → ℕ := ![e8K_3203, e8K_3763, e8K_5469, e8K_4148, e8K_5361, e8K_5373, e8K_4773, e8K_4770, e8K_3190, e8K_4939]
theorem e8ok_4771 : CheckData e8C_4771 e8K_4771 e8P_4771 e8G_4771 e8Ct_4771 e8Kt_4771 e8Q_4771 e8H_4771 := by
  decide +kernel
theorem e8ca_4771 : e8cert.CheckAt ⟨4771, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4771
def e8Ct_4772 : Fin 10 → Mat 10 := ![e8C_3299, e8C_3393, e8C_3332, e8C_4902, e8C_4904, e8C_3347, e8C_4776, e8C_3315, e8C_3362, e8C_3190]
def e8Kt_4772 : Fin 10 → Fin 10 → ℕ := ![e8K_3299, e8K_3393, e8K_3332, e8K_4902, e8K_4904, e8K_3347, e8K_4776, e8K_3315, e8K_3362, e8K_3190]
theorem e8ok_4772 : CheckData e8C_4772 e8K_4772 e8P_4772 e8G_4772 e8Ct_4772 e8Kt_4772 e8Q_4772 e8H_4772 := by
  decide +kernel
theorem e8ca_4772 : e8cert.CheckAt ⟨4772, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4772
def e8Ct_4773 : Fin 10 → Mat 10 := ![e8C_3205, e8C_3765, e8C_5471, e8C_4163, e8C_5398, e8C_5536, e8C_3191, e8C_4290, e8C_4771, e8C_5467]
def e8Kt_4773 : Fin 10 → Fin 10 → ℕ := ![e8K_3205, e8K_3765, e8K_5471, e8K_4163, e8K_5398, e8K_5536, e8K_3191, e8K_4290, e8K_4771, e8K_5467]
theorem e8ok_4773 : CheckData e8C_4773 e8K_4773 e8P_4773 e8G_4773 e8Ct_4773 e8Kt_4773 e8Q_4773 e8H_4773 := by
  decide +kernel
theorem e8ca_4773 : e8cert.CheckAt ⟨4773, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4773
def e8Ct_4774 : Fin 10 → Mat 10 := ![e8C_4787, e8C_5256, e8C_5406, e8C_4948, e8C_4594, e8C_5537, e8C_4938, e8C_4777, e8C_3192, e8C_3191]
def e8Kt_4774 : Fin 10 → Fin 10 → ℕ := ![e8K_4787, e8K_5256, e8K_5406, e8K_4948, e8K_4594, e8K_5537, e8K_4938, e8K_4777, e8K_3192, e8K_3191]
theorem e8ok_4774 : CheckData e8C_4774 e8K_4774 e8P_4774 e8G_4774 e8Ct_4774 e8Kt_4774 e8Q_4774 e8H_4774 := by
  decide +kernel
theorem e8ca_4774 : e8cert.CheckAt ⟨4774, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4774
def e8Ct_4775 : Fin 10 → Mat 10 := ![e8C_3796, e8C_4812, e8C_3192, e8C_4813, e8C_3207, e8C_3304, e8C_3305, e8C_3195, e8C_5406, e8C_3767]
def e8Kt_4775 : Fin 10 → Fin 10 → ℕ := ![e8K_3796, e8K_4812, e8K_3192, e8K_4813, e8K_3207, e8K_3304, e8K_3305, e8K_3195, e8K_5406, e8K_3767]
theorem e8ok_4775 : CheckData e8C_4775 e8K_4775 e8P_4775 e8G_4775 e8Ct_4775 e8Kt_4775 e8Q_4775 e8H_4775 := by
  decide +kernel
theorem e8ca_4775 : e8cert.CheckAt ⟨4775, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4775
def e8Ct_4776 : Fin 10 → Mat 10 := ![e8C_3357, e8C_3386, e8C_3305, e8C_4901, e8C_3342, e8C_4908, e8C_3192, e8C_3314, e8C_3360, e8C_4772]
def e8Kt_4776 : Fin 10 → Fin 10 → ℕ := ![e8K_3357, e8K_3386, e8K_3305, e8K_4901, e8K_3342, e8K_4908, e8K_3192, e8K_3314, e8K_3360, e8K_4772]
theorem e8ok_4776 : CheckData e8C_4776 e8K_4776 e8P_4776 e8G_4776 e8Ct_4776 e8Kt_4776 e8Q_4776 e8H_4776 := by
  decide +kernel
theorem e8ca_4776 : e8cert.CheckAt ⟨4776, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4776
def e8Ct_4777 : Fin 10 → Mat 10 := ![e8C_4790, e8C_5257, e8C_5596, e8C_4949, e8C_4595, e8C_5538, e8C_4705, e8C_3194, e8C_4774, e8C_3193]
def e8Kt_4777 : Fin 10 → Fin 10 → ℕ := ![e8K_4790, e8K_5257, e8K_5596, e8K_4949, e8K_4595, e8K_5538, e8K_4705, e8K_3194, e8K_4774, e8K_3193]
theorem e8ok_4777 : CheckData e8C_4777 e8K_4777 e8P_4777 e8G_4777 e8Ct_4777 e8Kt_4777 e8Q_4777 e8H_4777 := by
  decide +kernel
theorem e8ca_4777 : e8cert.CheckAt ⟨4777, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4777
def e8Ct_4778 : Fin 10 → Mat 10 := ![e8C_3805, e8C_4831, e8C_3194, e8C_4832, e8C_3210, e8C_5473, e8C_4648, e8C_5596, e8C_3195, e8C_3770]
def e8Kt_4778 : Fin 10 → Fin 10 → ℕ := ![e8K_3805, e8K_4831, e8K_3194, e8K_4832, e8K_3210, e8K_5473, e8K_4648, e8K_5596, e8K_3195, e8K_3770]
theorem e8ok_4778 : CheckData e8C_4778 e8K_4778 e8P_4778 e8G_4778 e8Ct_4778 e8Kt_4778 e8Q_4778 e8H_4778 := by
  decide +kernel
theorem e8ca_4778 : e8cert.CheckAt ⟨4778, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4778
def e8Ct_4779 : Fin 10 → Mat 10 := ![e8C_5123, e8C_5309, e8C_3196, e8C_4860, e8C_3926, e8C_4092, e8C_3195, e8C_3316, e8C_4648, e8C_3271]
def e8Kt_4779 : Fin 10 → Fin 10 → ℕ := ![e8K_5123, e8K_5309, e8K_3196, e8K_4860, e8K_3926, e8K_4092, e8K_3195, e8K_3316, e8K_4648, e8K_3271]
theorem e8ok_4779 : CheckData e8C_4779 e8K_4779 e8P_4779 e8G_4779 e8Ct_4779 e8Kt_4779 e8Q_4779 e8H_4779 := by
  decide +kernel
theorem e8ca_4779 : e8cert.CheckAt ⟨4779, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4779
def e8Ct_4780 : Fin 10 → Mat 10 := ![e8C_3196, e8C_3927, e8C_5123, e8C_3801, e8C_3987, e8C_5025, e8C_3212, e8C_3981, e8C_5061, e8C_3201]
def e8Kt_4780 : Fin 10 → Fin 10 → ℕ := ![e8K_3196, e8K_3927, e8K_5123, e8K_3801, e8K_3987, e8K_5025, e8K_3212, e8K_3981, e8K_5061, e8K_3201]
theorem e8ok_4780 : CheckData e8C_4780 e8K_4780 e8P_4780 e8G_4780 e8Ct_4780 e8Kt_4780 e8Q_4780 e8H_4780 := by
  decide +kernel
theorem e8ca_4780 : e8cert.CheckAt ⟨4780, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4780
def e8Ct_4781 : Fin 10 → Mat 10 := ![e8C_3927, e8C_3196, e8C_5309, e8C_4950, e8C_3928, e8C_5540, e8C_3772, e8C_4952, e8C_5059, e8C_3760]
def e8Kt_4781 : Fin 10 → Fin 10 → ℕ := ![e8K_3927, e8K_3196, e8K_5309, e8K_4950, e8K_3928, e8K_5540, e8K_3772, e8K_4952, e8K_5059, e8K_3760]
theorem e8ok_4781 : CheckData e8C_4781 e8K_4781 e8P_4781 e8G_4781 e8Ct_4781 e8Kt_4781 e8Q_4781 e8H_4781 := by
  decide +kernel
theorem e8ca_4781 : e8cert.CheckAt ⟨4781, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4781
def e8Ct_4782 : Fin 10 → Mat 10 := ![e8C_3406, e8C_3928, e8C_4418, e8C_4952, e8C_4800, e8C_4688, e8C_4785, e8C_4783, e8C_3318, e8C_3197]
def e8Kt_4782 : Fin 10 → Fin 10 → ℕ := ![e8K_3406, e8K_3928, e8K_4418, e8K_4952, e8K_4800, e8K_4688, e8K_4785, e8K_4783, e8K_3318, e8K_3197]
theorem e8ok_4782 : CheckData e8C_4782 e8K_4782 e8P_4782 e8G_4782 e8Ct_4782 e8Kt_4782 e8Q_4782 e8H_4782 := by
  decide +kernel
theorem e8ca_4782 : e8cert.CheckAt ⟨4782, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4782
def e8Ct_4783 : Fin 10 → Mat 10 := ![e8C_3235, e8C_5254, e8C_4069, e8C_4065, e8C_4801, e8C_4690, e8C_4062, e8C_4784, e8C_4782, e8C_3199]
def e8Kt_4783 : Fin 10 → Fin 10 → ℕ := ![e8K_3235, e8K_5254, e8K_4069, e8K_4065, e8K_4801, e8K_4690, e8K_4062, e8K_4784, e8K_4782, e8K_3199]
theorem e8ok_4783 : CheckData e8C_4783 e8K_4783 e8P_4783 e8G_4783 e8Ct_4783 e8Kt_4783 e8Q_4783 e8H_4783 := by
  decide +kernel
theorem e8ca_4783 : e8cert.CheckAt ⟨4783, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4783
def e8Ct_4784 : Fin 10 → Mat 10 := ![e8C_3232, e8C_3761, e8C_4420, e8C_3762, e8C_4803, e8C_4692, e8C_4795, e8C_3200, e8C_4041, e8C_4783]
def e8Kt_4784 : Fin 10 → Fin 10 → ℕ := ![e8K_3232, e8K_3761, e8K_4420, e8K_3762, e8K_4803, e8K_4692, e8K_4795, e8K_3200, e8K_4041, e8K_4783]
theorem e8ok_4784 : CheckData e8C_4784 e8K_4784 e8P_4784 e8G_4784 e8Ct_4784 e8Kt_4784 e8Q_4784 e8H_4784 := by
  decide +kernel
theorem e8ca_4784 : e8cert.CheckAt ⟨4784, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4784
def e8Ct_4785 : Fin 10 → Mat 10 := ![e8C_3962, e8C_3902, e8C_4424, e8C_4958, e8C_4294, e8C_4694, e8C_4786, e8C_4782, e8C_3298, e8C_3203]
def e8Kt_4785 : Fin 10 → Fin 10 → ℕ := ![e8K_3962, e8K_3902, e8K_4424, e8K_4958, e8K_4294, e8K_4694, e8K_4786, e8K_4782, e8K_3298, e8K_3203]
theorem e8ok_4785 : CheckData e8C_4785 e8K_4785 e8P_4785 e8G_4785 e8Ct_4785 e8Kt_4785 e8Q_4785 e8H_4785 := by
  decide +kernel
theorem e8ca_4785 : e8cert.CheckAt ⟨4785, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4785
def e8Ct_4786 : Fin 10 → Mat 10 := ![e8C_5344, e8C_5261, e8C_4059, e8C_4058, e8C_4056, e8C_4696, e8C_4788, e8C_4062, e8C_4785, e8C_3205]
def e8Kt_4786 : Fin 10 → Fin 10 → ℕ := ![e8K_5344, e8K_5261, e8K_4059, e8K_4058, e8K_4056, e8K_4696, e8K_4788, e8K_4062, e8K_4785, e8K_3205]
theorem e8ok_4786 : CheckData e8C_4786 e8K_4786 e8P_4786 e8G_4786 e8Ct_4786 e8Kt_4786 e8Q_4786 e8H_4786 := by
  decide +kernel
theorem e8ca_4786 : e8cert.CheckAt ⟨4786, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4786
def e8Ct_4787 : Fin 10 → Mat 10 := ![e8C_3206, e8C_5406, e8C_5262, e8C_4946, e8C_4594, e8C_4925, e8C_4936, e8C_4790, e8C_3207, e8C_4774]
def e8Kt_4787 : Fin 10 → Fin 10 → ℕ := ![e8K_3206, e8K_5406, e8K_5262, e8K_4946, e8K_4594, e8K_4925, e8K_4936, e8K_4790, e8K_3207, e8K_4774]
theorem e8ok_4787 : CheckData e8C_4787 e8K_4787 e8P_4787 e8G_4787 e8Ct_4787 e8Kt_4787 e8Q_4787 e8H_4787 := by
  decide +kernel
theorem e8ca_4787 : e8cert.CheckAt ⟨4787, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4787
def e8Ct_4788 : Fin 10 → Mat 10 := ![e8C_4936, e8C_5425, e8C_4425, e8C_5399, e8C_4601, e8C_4697, e8C_3206, e8C_4791, e8C_4747, e8C_4786]
def e8Kt_4788 : Fin 10 → Fin 10 → ℕ := ![e8K_4936, e8K_5425, e8K_4425, e8K_5399, e8K_4601, e8K_4697, e8K_3206, e8K_4791, e8K_4747, e8K_4786]
theorem e8ok_4788 : CheckData e8C_4788 e8K_4788 e8P_4788 e8G_4788 e8Ct_4788 e8Kt_4788 e8Q_4788 e8H_4788 := by
  decide +kernel
theorem e8ca_4788 : e8cert.CheckAt ⟨4788, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4788
def e8Ct_4789 : Fin 10 → Mat 10 := ![e8C_3375, e8C_3395, e8C_4144, e8C_3208, e8C_4599, e8C_3208, e8C_3375, e8C_4144, e8C_4599, e8C_3395]
def e8Kt_4789 : Fin 10 → Fin 10 → ℕ := ![e8K_3375, e8K_3395, e8K_4144, e8K_3208, e8K_4599, e8K_3208, e8K_3375, e8K_4144, e8K_4599, e8K_3395]
theorem e8ok_4789 : CheckData e8C_4789 e8K_4789 e8P_4789 e8G_4789 e8Ct_4789 e8Kt_4789 e8Q_4789 e8H_4789 := by
  decide +kernel
theorem e8ca_4789 : e8cert.CheckAt ⟨4789, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4789
def e8Ct_4790 : Fin 10 → Mat 10 := ![e8C_3209, e8C_5596, e8C_5265, e8C_4947, e8C_4595, e8C_5594, e8C_5476, e8C_3210, e8C_4787, e8C_4777]
def e8Kt_4790 : Fin 10 → Fin 10 → ℕ := ![e8K_3209, e8K_5596, e8K_5265, e8K_4947, e8K_4595, e8K_5594, e8K_5476, e8K_3210, e8K_4787, e8K_4777]
theorem e8ok_4790 : CheckData e8C_4790 e8K_4790 e8P_4790 e8G_4790 e8Ct_4790 e8Kt_4790 e8Q_4790 e8H_4790 := by
  decide +kernel
theorem e8ca_4790 : e8cert.CheckAt ⟨4790, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4790
def e8Ct_4791 : Fin 10 → Mat 10 := ![e8C_5476, e8C_5287, e8C_4068, e8C_4064, e8C_4602, e8C_4699, e8C_3209, e8C_4795, e8C_4788, e8C_4062]
def e8Kt_4791 : Fin 10 → Fin 10 → ℕ := ![e8K_5476, e8K_5287, e8K_4068, e8K_4064, e8K_4602, e8K_4699, e8K_3209, e8K_4795, e8K_4788, e8K_4062]
theorem e8ok_4791 : CheckData e8C_4791 e8K_4791 e8P_4791 e8G_4791 e8Ct_4791 e8Kt_4791 e8Q_4791 e8H_4791 := by
  decide +kernel
theorem e8ca_4791 : e8cert.CheckAt ⟨4791, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4791
def e8Ct_4792 : Fin 10 → Mat 10 := ![e8C_3211, e8C_3526, e8C_5038, e8C_4236, e8C_4592, e8C_4235, e8C_3210, e8C_5144, e8C_3212, e8C_5061]
def e8Kt_4792 : Fin 10 → Fin 10 → ℕ := ![e8K_3211, e8K_3526, e8K_5038, e8K_4236, e8K_4592, e8K_4235, e8K_3210, e8K_5144, e8K_3212, e8K_5061]
theorem e8ok_4792 : CheckData e8C_4792 e8K_4792 e8P_4792 e8G_4792 e8Ct_4792 e8Kt_4792 e8Q_4792 e8H_4792 := by
  decide +kernel
theorem e8ca_4792 : e8cert.CheckAt ⟨4792, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4792
def e8Ct_4793 : Fin 10 → Mat 10 := ![e8C_4155, e8C_3211, e8C_5114, e8C_3501, e8C_4598, e8C_4702, e8C_3807, e8C_3816, e8C_3213, e8C_3781]
def e8Kt_4793 : Fin 10 → Fin 10 → ℕ := ![e8K_4155, e8K_3211, e8K_5114, e8K_3501, e8K_4598, e8K_4702, e8K_3807, e8K_3816, e8K_3213, e8K_3781]
theorem e8ok_4793 : CheckData e8C_4793 e8K_4793 e8P_4793 e8G_4793 e8Ct_4793 e8Kt_4793 e8Q_4793 e8H_4793 := by
  decide +kernel
theorem e8ca_4793 : e8cert.CheckAt ⟨4793, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4793
def e8Ct_4794 : Fin 10 → Mat 10 := ![e8C_4236, e8C_3501, e8C_4044, e8C_3211, e8C_4596, e8C_3591, e8C_3374, e8C_3593, e8C_3214, e8C_3387]
def e8Kt_4794 : Fin 10 → Fin 10 → ℕ := ![e8K_4236, e8K_3501, e8K_4044, e8K_3211, e8K_4596, e8K_3591, e8K_3374, e8K_3593, e8K_3214, e8K_3387]
theorem e8ok_4794 : CheckData e8C_4794 e8K_4794 e8P_4794 e8G_4794 e8Ct_4794 e8Kt_4794 e8Q_4794 e8H_4794 := by
  decide +kernel
theorem e8ca_4794 : e8cert.CheckAt ⟨4794, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4794
def e8Ct_4795 : Fin 10 → Mat 10 := ![e8C_5144, e8C_4161, e8C_4429, e8C_3702, e8C_4597, e8C_3694, e8C_4791, e8C_3211, e8C_4160, e8C_4784]
def e8Kt_4795 : Fin 10 → Fin 10 → ℕ := ![e8K_5144, e8K_4161, e8K_4429, e8K_3702, e8K_4597, e8K_3694, e8K_4791, e8K_3211, e8K_4160, e8K_4784]
theorem e8ok_4795 : CheckData e8C_4795 e8K_4795 e8P_4795 e8G_4795 e8Ct_4795 e8Kt_4795 e8Q_4795 e8H_4795 := by
  decide +kernel
theorem e8ca_4795 : e8cert.CheckAt ⟨4795, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4795
def e8Ct_4796 : Fin 10 → Mat 10 := ![e8C_3219, e8C_3822, e8C_5259, e8C_3977, e8C_5197, e8C_3980, e8C_4240, e8C_4797, e8C_3216, e8C_3699]
def e8Kt_4796 : Fin 10 → Fin 10 → ℕ := ![e8K_3219, e8K_3822, e8K_5259, e8K_3977, e8K_5197, e8K_3980, e8K_4240, e8K_4797, e8K_3216, e8K_3699]
theorem e8ok_4796 : CheckData e8C_4796 e8K_4796 e8P_4796 e8G_4796 e8Ct_4796 e8Kt_4796 e8Q_4796 e8H_4796 := by
  decide +kernel
theorem e8ca_4796 : e8cert.CheckAt ⟨4796, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4796
def e8Ct_4797 : Fin 10 → Mat 10 := ![e8C_3221, e8C_3824, e8C_5439, e8C_4149, e8C_5250, e8C_4151, e8C_4264, e8C_3217, e8C_4796, e8C_3746]
def e8Kt_4797 : Fin 10 → Fin 10 → ℕ := ![e8K_3221, e8K_3824, e8K_5439, e8K_4149, e8K_5250, e8K_4151, e8K_4264, e8K_3217, e8K_4796, e8K_3746]
theorem e8ok_4797 : CheckData e8C_4797 e8K_4797 e8P_4797 e8G_4797 e8Ct_4797 e8Kt_4797 e8Q_4797 e8H_4797 := by
  decide +kernel
theorem e8ca_4797 : e8cert.CheckAt ⟨4797, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4797
def e8Ct_4798 : Fin 10 → Mat 10 := ![e8C_4802, e8C_5269, e8C_5167, e8C_4959, e8C_4603, e8C_4817, e8C_3525, e8C_3750, e8C_3218, e8C_3217]
def e8Kt_4798 : Fin 10 → Fin 10 → ℕ := ![e8K_4802, e8K_5269, e8K_5167, e8K_4959, e8K_4603, e8K_4817, e8K_3525, e8K_3750, e8K_3218, e8K_3217]
theorem e8ok_4798 : CheckData e8C_4798 e8K_4798 e8P_4798 e8G_4798 e8Ct_4798 e8Kt_4798 e8Q_4798 e8H_4798 := by
  decide +kernel
theorem e8ca_4798 : e8cert.CheckAt ⟨4798, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4798
def e8Ct_4799 : Fin 10 → Mat 10 := ![e8C_3836, e8C_4817, e8C_3218, e8C_4820, e8C_3223, e8C_4818, e8C_5166, e8C_4346, e8C_5167, e8C_3826]
def e8Kt_4799 : Fin 10 → Fin 10 → ℕ := ![e8K_3836, e8K_4817, e8K_3218, e8K_4820, e8K_3223, e8K_4818, e8K_5166, e8K_4346, e8K_5167, e8K_3826]
theorem e8ok_4799 : CheckData e8C_4799 e8K_4799 e8P_4799 e8G_4799 e8Ct_4799 e8Kt_4799 e8Q_4799 e8H_4799 := by
  decide +kernel
theorem e8ca_4799 : e8cert.CheckAt ⟨4799, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4799

theorem e8chunk95 : ∀ (i : ℕ) (h : i < 5739), 4750 ≤ i → i < 4800 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_4750, e8ca_4751, e8ca_4752, e8ca_4753, e8ca_4754, e8ca_4755, e8ca_4756, e8ca_4757, e8ca_4758, e8ca_4759, e8ca_4760, e8ca_4761, e8ca_4762, e8ca_4763, e8ca_4764, e8ca_4765, e8ca_4766, e8ca_4767, e8ca_4768, e8ca_4769, e8ca_4770, e8ca_4771, e8ca_4772, e8ca_4773, e8ca_4774, e8ca_4775, e8ca_4776, e8ca_4777, e8ca_4778, e8ca_4779, e8ca_4780, e8ca_4781, e8ca_4782, e8ca_4783, e8ca_4784, e8ca_4785, e8ca_4786, e8ca_4787, e8ca_4788, e8ca_4789, e8ca_4790, e8ca_4791, e8ca_4792, e8ca_4793, e8ca_4794, e8ca_4795, e8ca_4796, e8ca_4797, e8ca_4798, e8ca_4799]

end QuiverMutation.COQ3
