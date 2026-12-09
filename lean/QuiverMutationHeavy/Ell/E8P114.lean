import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 5700–5738 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_5700 : Fin 10 → Mat 10 := ![e8C_5430, e8C_5706, e8C_5315, e8C_5318, e8C_5283, e8C_5647, e8C_5316, e8C_5285, e8C_5719, e8C_5628]
def e8Kt_5700 : Fin 10 → Fin 10 → ℕ := ![e8K_5430, e8K_5706, e8K_5315, e8K_5318, e8K_5283, e8K_5647, e8K_5316, e8K_5285, e8K_5719, e8K_5628]
theorem e8ok_5700 : CheckData e8C_5700 e8K_5700 e8P_5700 e8G_5700 e8Ct_5700 e8Kt_5700 e8Q_5700 e8H_5700 := by
  decide +kernel
theorem e8ca_5700 : e8cert.CheckAt ⟨5700, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5700
def e8Ct_5701 : Fin 10 → Mat 10 := ![e8C_5432, e8C_5734, e8C_5636, e8C_5733, e8C_5284, e8C_5652, e8C_5603, e8C_5732, e8C_5285, e8C_5691]
def e8Kt_5701 : Fin 10 → Fin 10 → ℕ := ![e8K_5432, e8K_5734, e8K_5636, e8K_5733, e8K_5284, e8K_5652, e8K_5603, e8K_5732, e8K_5285, e8K_5691]
theorem e8ok_5701 : CheckData e8C_5701 e8K_5701 e8P_5701 e8G_5701 e8Ct_5701 e8Kt_5701 e8Q_5701 e8H_5701 := by
  decide +kernel
theorem e8ca_5701 : e8cert.CheckAt ⟨5701, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5701
def e8Ct_5702 : Fin 10 → Mat 10 := ![e8C_5321, e8C_5722, e8C_5317, e8C_5285, e8C_5419, e8C_5322, e8C_5681, e8C_5318, e8C_5733, e8C_5697]
def e8Kt_5702 : Fin 10 → Fin 10 → ℕ := ![e8K_5321, e8K_5722, e8K_5317, e8K_5285, e8K_5419, e8K_5322, e8K_5681, e8K_5318, e8K_5733, e8K_5697]
theorem e8ok_5702 : CheckData e8C_5702 e8K_5702 e8P_5702 e8G_5702 e8Ct_5702 e8Kt_5702 e8Q_5702 e8H_5702 := by
  decide +kernel
theorem e8ca_5702 : e8cert.CheckAt ⟨5702, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5702
def e8Ct_5703 : Fin 10 → Mat 10 := ![e8C_5592, e8C_5694, e8C_5304, e8C_5695, e8C_5731, e8C_5463, e8C_5589, e8C_5688, e8C_5306, e8C_5573]
def e8Kt_5703 : Fin 10 → Fin 10 → ℕ := ![e8K_5592, e8K_5694, e8K_5304, e8K_5695, e8K_5731, e8K_5463, e8K_5589, e8K_5688, e8K_5306, e8K_5573]
theorem e8ok_5703 : CheckData e8C_5703 e8K_5703 e8P_5703 e8G_5703 e8Ct_5703 e8Kt_5703 e8Q_5703 e8H_5703 := by
  decide +kernel
theorem e8ca_5703 : e8cert.CheckAt ⟨5703, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5703
def e8Ct_5704 : Fin 10 → Mat 10 := ![e8C_5651, e8C_5698, e8C_5484, e8C_5643, e8C_5306, e8C_5658, e8C_5649, e8C_5485, e8C_5731, e8C_5623]
def e8Kt_5704 : Fin 10 → Fin 10 → ℕ := ![e8K_5651, e8K_5698, e8K_5484, e8K_5643, e8K_5306, e8K_5658, e8K_5649, e8K_5485, e8K_5731, e8K_5623]
theorem e8ok_5704 : CheckData e8C_5704 e8K_5704 e8P_5704 e8G_5704 e8Ct_5704 e8Kt_5704 e8Q_5704 e8H_5704 := by
  decide +kernel
theorem e8ca_5704 : e8cert.CheckAt ⟨5704, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5704
def e8Ct_5705 : Fin 10 → Mat 10 := ![e8C_5668, e8C_5535, e8C_5652, e8C_5578, e8C_5733, e8C_5317, e8C_5414, e8C_5636, e8C_5322, e8C_5641]
def e8Kt_5705 : Fin 10 → Fin 10 → ℕ := ![e8K_5668, e8K_5535, e8K_5652, e8K_5578, e8K_5733, e8K_5317, e8K_5414, e8K_5636, e8K_5322, e8K_5641]
theorem e8ok_5705 : CheckData e8C_5705 e8K_5705 e8P_5705 e8G_5705 e8Ct_5705 e8Kt_5705 e8Q_5705 e8H_5705 := by
  decide +kernel
theorem e8ca_5705 : e8cert.CheckAt ⟨5705, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5705
def e8Ct_5706 : Fin 10 → Mat 10 := ![e8C_5700, e8C_5524, e8C_5698, e8C_5323, e8C_5324, e8C_5689, e8C_5485, e8C_5627, e8C_5714, e8C_5644]
def e8Kt_5706 : Fin 10 → Fin 10 → ℕ := ![e8K_5700, e8K_5524, e8K_5698, e8K_5323, e8K_5324, e8K_5689, e8K_5485, e8K_5627, e8K_5714, e8K_5644]
theorem e8ok_5706 : CheckData e8C_5706 e8K_5706 e8P_5706 e8G_5706 e8Ct_5706 e8Kt_5706 e8Q_5706 e8H_5706 := by
  decide +kernel
theorem e8ca_5706 : e8cert.CheckAt ⟨5706, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5706
def e8Ct_5707 : Fin 10 → Mat 10 := ![e8C_5497, e8C_5471, e8C_5388, e8C_5329, e8C_5443, e8C_5398, e8C_5710, e8C_5373, e8C_5330, e8C_5490]
def e8Kt_5707 : Fin 10 → Fin 10 → ℕ := ![e8K_5497, e8K_5471, e8K_5388, e8K_5329, e8K_5443, e8K_5398, e8K_5710, e8K_5373, e8K_5330, e8K_5490]
theorem e8ok_5707 : CheckData e8C_5707 e8K_5707 e8P_5707 e8G_5707 e8Ct_5707 e8Kt_5707 e8Q_5707 e8H_5707 := by
  decide +kernel
theorem e8ca_5707 : e8cert.CheckAt ⟨5707, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5707
def e8Ct_5708 : Fin 10 → Mat 10 := ![e8C_5588, e8C_5507, e8C_5534, e8C_5336, e8C_5442, e8C_5408, e8C_5642, e8C_5337, e8C_5591, e8C_5715]
def e8Kt_5708 : Fin 10 → Fin 10 → ℕ := ![e8K_5588, e8K_5507, e8K_5534, e8K_5336, e8K_5442, e8K_5408, e8K_5642, e8K_5337, e8K_5591, e8K_5715]
theorem e8ok_5708 : CheckData e8C_5708 e8K_5708 e8P_5708 e8G_5708 e8Ct_5708 e8Kt_5708 e8Q_5708 e8H_5708 := by
  decide +kernel
theorem e8ca_5708 : e8cert.CheckAt ⟨5708, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5708
def e8Ct_5709 : Fin 10 → Mat 10 := ![e8C_5337, e8C_5710, e8C_5526, e8C_5710, e8C_5339, e8C_5412, e8C_5337, e8C_5412, e8C_5339, e8C_5526]
def e8Kt_5709 : Fin 10 → Fin 10 → ℕ := ![e8K_5337, e8K_5710, e8K_5526, e8K_5710, e8K_5339, e8K_5412, e8K_5337, e8K_5412, e8K_5339, e8K_5526]
theorem e8ok_5709 : CheckData e8C_5709 e8K_5709 e8P_5709 e8G_5709 e8Ct_5709 e8Kt_5709 e8Q_5709 e8H_5709 := by
  decide +kernel
theorem e8ca_5709 : e8cert.CheckAt ⟨5709, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5709
def e8Ct_5710 : Fin 10 → Mat 10 := ![e8C_5498, e8C_5663, e8C_5544, e8C_5338, e8C_5523, e8C_5707, e8C_5709, e8C_5536, e8C_5340, e8C_5491]
def e8Kt_5710 : Fin 10 → Fin 10 → ℕ := ![e8K_5498, e8K_5663, e8K_5544, e8K_5338, e8K_5523, e8K_5707, e8K_5709, e8K_5536, e8K_5340, e8K_5491]
theorem e8ok_5710 : CheckData e8C_5710 e8K_5710 e8P_5710 e8G_5710 e8Ct_5710 e8Kt_5710 e8Q_5710 e8H_5710 := by
  decide +kernel
theorem e8ca_5710 : e8cert.CheckAt ⟨5710, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5710
def e8Ct_5711 : Fin 10 → Mat 10 := ![e8C_5699, e8C_5672, e8C_5366, e8C_5631, e8C_5563, e8C_5365, e8C_5675, e8C_5692, e8C_5377, e8C_5693]
def e8Kt_5711 : Fin 10 → Fin 10 → ℕ := ![e8K_5699, e8K_5672, e8K_5366, e8K_5631, e8K_5563, e8K_5365, e8K_5675, e8K_5692, e8K_5377, e8K_5693]
theorem e8ok_5711 : CheckData e8C_5711 e8K_5711 e8P_5711 e8G_5711 e8Ct_5711 e8Kt_5711 e8Q_5711 e8H_5711 := by
  decide +kernel
theorem e8ca_5711 : e8cert.CheckAt ⟨5711, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5711
def e8Ct_5712 : Fin 10 → Mat 10 := ![e8C_5377, e8C_5675, e8C_5552, e8C_5640, e8C_5552, e8C_5378, e8C_5377, e8C_5378, e8C_5675, e8C_5640]
def e8Kt_5712 : Fin 10 → Fin 10 → ℕ := ![e8K_5377, e8K_5675, e8K_5552, e8K_5640, e8K_5552, e8K_5378, e8K_5377, e8K_5378, e8K_5675, e8K_5640]
theorem e8ok_5712 : CheckData e8C_5712 e8K_5712 e8P_5712 e8G_5712 e8Ct_5712 e8Kt_5712 e8Q_5712 e8H_5712 := by
  decide +kernel
theorem e8ca_5712 : e8cert.CheckAt ⟨5712, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5712
def e8Ct_5713 : Fin 10 → Mat 10 := ![e8C_5723, e8C_5656, e8C_5404, e8C_5492, e8C_5527, e8C_5646, e8C_5491, e8C_5716, e8C_5407, e8C_5654]
def e8Kt_5713 : Fin 10 → Fin 10 → ℕ := ![e8K_5723, e8K_5656, e8K_5404, e8K_5492, e8K_5527, e8K_5646, e8K_5491, e8K_5716, e8K_5407, e8K_5654]
theorem e8ok_5713 : CheckData e8C_5713 e8K_5713 e8P_5713 e8G_5713 e8Ct_5713 e8Kt_5713 e8Q_5713 e8H_5713 := by
  decide +kernel
theorem e8ca_5713 : e8cert.CheckAt ⟨5713, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5713
def e8Ct_5714 : Fin 10 → Mat 10 := ![e8C_5407, e8C_5706, e8C_5405, e8C_5568, e8C_5566, e8C_5647, e8C_5660, e8C_5421, e8C_5723, e8C_5601]
def e8Kt_5714 : Fin 10 → Fin 10 → ℕ := ![e8K_5407, e8K_5706, e8K_5405, e8K_5568, e8K_5566, e8K_5647, e8K_5660, e8K_5421, e8K_5723, e8K_5601]
theorem e8ok_5714 : CheckData e8C_5714 e8K_5714 e8P_5714 e8G_5714 e8Ct_5714 e8Kt_5714 e8Q_5714 e8H_5714 := by
  decide +kernel
theorem e8ca_5714 : e8cert.CheckAt ⟨5714, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5714
def e8Ct_5715 : Fin 10 → Mat 10 := ![e8C_5603, e8C_5655, e8C_5716, e8C_5638, e8C_5652, e8C_5708, e8C_5542, e8C_5414, e8C_5654, e8C_5409]
def e8Kt_5715 : Fin 10 → Fin 10 → ℕ := ![e8K_5603, e8K_5655, e8K_5716, e8K_5638, e8K_5652, e8K_5708, e8K_5542, e8K_5414, e8K_5654, e8K_5409]
theorem e8ok_5715 : CheckData e8C_5715 e8K_5715 e8P_5715 e8G_5715 e8Ct_5715 e8Kt_5715 e8Q_5715 e8H_5715 := by
  decide +kernel
theorem e8ca_5715 : e8cert.CheckAt ⟨5715, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5715
def e8Ct_5716 : Fin 10 → Mat 10 := ![e8C_5727, e8C_5735, e8C_5410, e8C_5613, e8C_5608, e8C_5650, e8C_5609, e8C_5416, e8C_5713, e8C_5715]
def e8Kt_5716 : Fin 10 → Fin 10 → ℕ := ![e8K_5727, e8K_5735, e8K_5410, e8K_5613, e8K_5608, e8K_5650, e8K_5609, e8K_5416, e8K_5713, e8K_5715]
theorem e8ok_5716 : CheckData e8C_5716 e8K_5716 e8P_5716 e8G_5716 e8Ct_5716 e8Kt_5716 e8Q_5716 e8H_5716 := by
  decide +kernel
theorem e8ca_5716 : e8cert.CheckAt ⟨5716, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5716
def e8Ct_5717 : Fin 10 → Mat 10 := ![e8C_5416, e8C_5734, e8C_5411, e8C_5578, e8C_5729, e8C_5652, e8C_5608, e8C_5727, e8C_5421, e8C_5607]
def e8Kt_5717 : Fin 10 → Fin 10 → ℕ := ![e8K_5416, e8K_5734, e8K_5411, e8K_5578, e8K_5729, e8K_5652, e8K_5608, e8K_5727, e8K_5421, e8K_5607]
theorem e8ok_5717 : CheckData e8C_5717 e8K_5717 e8P_5717 e8G_5717 e8Ct_5717 e8Kt_5717 e8Q_5717 e8H_5717 := by
  decide +kernel
theorem e8ca_5717 : e8cert.CheckAt ⟨5717, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5717
def e8Ct_5718 : Fin 10 → Mat 10 := ![e8C_5646, e8C_5656, e8C_5430, e8C_5719, e8C_5429, e8C_5646, e8C_5429, e8C_5719, e8C_5430, e8C_5656]
def e8Kt_5718 : Fin 10 → Fin 10 → ℕ := ![e8K_5646, e8K_5656, e8K_5430, e8K_5719, e8K_5429, e8K_5646, e8K_5429, e8K_5719, e8K_5430, e8K_5656]
theorem e8ok_5718 : CheckData e8C_5718 e8K_5718 e8P_5718 e8G_5718 e8Ct_5718 e8Kt_5718 e8Q_5718 e8H_5718 := by
  decide +kernel
theorem e8ca_5718 : e8cert.CheckAt ⟨5718, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5718
def e8Ct_5719 : Fin 10 → Mat 10 := ![e8C_5724, e8C_5735, e8C_5700, e8C_5732, e8C_5431, e8C_5650, e8C_5599, e8C_5432, e8C_5718, e8C_5689]
def e8Kt_5719 : Fin 10 → Fin 10 → ℕ := ![e8K_5724, e8K_5735, e8K_5700, e8K_5732, e8K_5431, e8K_5650, e8K_5599, e8K_5432, e8K_5718, e8K_5689]
theorem e8ok_5719 : CheckData e8C_5719 e8K_5719 e8P_5719 e8G_5719 e8Ct_5719 e8Kt_5719 e8Q_5719 e8H_5719 := by
  decide +kernel
theorem e8ca_5719 : e8cert.CheckAt ⟨5719, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5719
def e8Ct_5720 : Fin 10 → Mat 10 := ![e8C_5458, e8C_5617, e8C_5688, e8C_5688, e8C_5665, e8C_5463, e8C_5458, e8C_5463, e8C_5665, e8C_5617]
def e8Kt_5720 : Fin 10 → Fin 10 → ℕ := ![e8K_5458, e8K_5617, e8K_5688, e8K_5688, e8K_5665, e8K_5463, e8K_5458, e8K_5463, e8K_5665, e8K_5617]
theorem e8ok_5720 : CheckData e8C_5720 e8K_5720 e8P_5720 e8G_5720 e8Ct_5720 e8Kt_5720 e8Q_5720 e8H_5720 := by
  decide +kernel
theorem e8ca_5720 : e8cert.CheckAt ⟨5720, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5720
def e8Ct_5721 : Fin 10 → Mat 10 := ![e8C_5645, e8C_5639, e8C_5587, e8C_5595, e8C_5503, e8C_5726, e8C_5466, e8C_5539, e8C_5590, e8C_5501]
def e8Kt_5721 : Fin 10 → Fin 10 → ℕ := ![e8K_5645, e8K_5639, e8K_5587, e8K_5595, e8K_5503, e8K_5726, e8K_5466, e8K_5539, e8K_5590, e8K_5501]
theorem e8ok_5721 : CheckData e8C_5721 e8K_5721 e8P_5721 e8G_5721 e8Ct_5721 e8Kt_5721 e8Q_5721 e8H_5721 := by
  decide +kernel
theorem e8ca_5721 : e8cert.CheckAt ⟨5721, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5721
def e8Ct_5722 : Fin 10 → Mat 10 := ![e8C_5583, e8C_5643, e8C_5475, e8C_5484, e8C_5698, e8C_5702, e8C_5731, e8C_5644, e8C_5728, e8C_5699]
def e8Kt_5722 : Fin 10 → Fin 10 → ℕ := ![e8K_5583, e8K_5643, e8K_5475, e8K_5484, e8K_5698, e8K_5702, e8K_5731, e8K_5644, e8K_5728, e8K_5699]
theorem e8ok_5722 : CheckData e8C_5722 e8K_5722 e8P_5722 e8G_5722 e8Ct_5722 e8Kt_5722 e8Q_5722 e8H_5722 := by
  decide +kernel
theorem e8ca_5722 : e8cert.CheckAt ⟨5722, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5722
def e8Ct_5723 : Fin 10 → Mat 10 := ![e8C_5597, e8C_5714, e8C_5689, e8C_5727, e8C_5724, e8C_5529, e8C_5598, e8C_5494, e8C_5713, e8C_5493]
def e8Kt_5723 : Fin 10 → Fin 10 → ℕ := ![e8K_5597, e8K_5714, e8K_5689, e8K_5727, e8K_5724, e8K_5529, e8K_5598, e8K_5494, e8K_5713, e8K_5493]
theorem e8ok_5723 : CheckData e8C_5723 e8K_5723 e8P_5723 e8G_5723 e8Ct_5723 e8Kt_5723 e8Q_5723 e8H_5723 := by
  decide +kernel
theorem e8ca_5723 : e8cert.CheckAt ⟨5723, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5723
def e8Ct_5724 : Fin 10 → Mat 10 := ![e8C_5645, e8C_5647, e8C_5719, e8C_5725, e8C_5500, e8C_5586, e8C_5551, e8C_5501, e8C_5646, e8C_5723]
def e8Kt_5724 : Fin 10 → Fin 10 → ℕ := ![e8K_5645, e8K_5647, e8K_5719, e8K_5725, e8K_5500, e8K_5586, e8K_5551, e8K_5501, e8K_5646, e8K_5723]
theorem e8ok_5724 : CheckData e8C_5724 e8K_5724 e8P_5724 e8G_5724 e8Ct_5724 e8Kt_5724 e8Q_5724 e8H_5724 := by
  decide +kernel
theorem e8ca_5724 : e8cert.CheckAt ⟨5724, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5724
def e8Ct_5725 : Fin 10 → Mat 10 := ![e8C_5730, e8C_5650, e8C_5554, e8C_5732, e8C_5649, e8C_5727, e8C_5652, e8C_5724, e8C_5635, e8C_5636]
def e8Kt_5725 : Fin 10 → Fin 10 → ℕ := ![e8K_5730, e8K_5650, e8K_5554, e8K_5732, e8K_5649, e8K_5727, e8K_5652, e8K_5724, e8K_5635, e8K_5636]
theorem e8ok_5725 : CheckData e8C_5725 e8K_5725 e8P_5725 e8G_5725 e8Ct_5725 e8Kt_5725 e8Q_5725 e8H_5725 := by
  decide +kernel
theorem e8ca_5725 : e8cert.CheckAt ⟨5725, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5725
def e8Ct_5726 : Fin 10 → Mat 10 := ![e8C_5649, e8C_5674, e8C_5731, e8C_5623, e8C_5573, e8C_5636, e8C_5641, e8C_5721, e8C_5643, e8C_5640]
def e8Kt_5726 : Fin 10 → Fin 10 → ℕ := ![e8K_5649, e8K_5674, e8K_5731, e8K_5623, e8K_5573, e8K_5636, e8K_5641, e8K_5721, e8K_5643, e8K_5640]
theorem e8ok_5726 : CheckData e8C_5726 e8K_5726 e8P_5726 e8G_5726 e8Ct_5726 e8Kt_5726 e8Q_5726 e8H_5726 := by
  decide +kernel
theorem e8ca_5726 : e8cert.CheckAt ⟨5726, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5726
def e8Ct_5727 : Fin 10 → Mat 10 := ![e8C_5575, e8C_5614, e8C_5738, e8C_5716, e8C_5725, e8C_5603, e8C_5717, e8C_5723, e8C_5615, e8C_5602]
def e8Kt_5727 : Fin 10 → Fin 10 → ℕ := ![e8K_5575, e8K_5614, e8K_5738, e8K_5716, e8K_5725, e8K_5603, e8K_5717, e8K_5723, e8K_5615, e8K_5602]
theorem e8ok_5727 : CheckData e8C_5727 e8K_5727 e8P_5727 e8G_5727 e8Ct_5727 e8Kt_5727 e8Q_5727 e8H_5727 := by
  decide +kernel
theorem e8ca_5727 : e8cert.CheckAt ⟨5727, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5727
def e8Ct_5728 : Fin 10 → Mat 10 := ![e8C_5734, e8C_5693, e8C_5578, e8C_5697, e8C_5733, e8C_5577, e8C_5729, e8C_5722, e8C_5691, e8C_5737]
def e8Kt_5728 : Fin 10 → Fin 10 → ℕ := ![e8K_5734, e8K_5693, e8K_5578, e8K_5697, e8K_5733, e8K_5577, e8K_5729, e8K_5722, e8K_5691, e8K_5737]
theorem e8ok_5728 : CheckData e8C_5728 e8K_5728 e8P_5728 e8G_5728 e8Ct_5728 e8Kt_5728 e8Q_5728 e8H_5728 := by
  decide +kernel
theorem e8ca_5728 : e8cert.CheckAt ⟨5728, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5728
def e8Ct_5729 : Fin 10 → Mat 10 := ![e8C_5614, e8C_5674, e8C_5582, e8C_5658, e8C_5717, e8C_5728, e8C_5579, e8C_5731, e8C_5657, e8C_5619]
def e8Kt_5729 : Fin 10 → Fin 10 → ℕ := ![e8K_5614, e8K_5674, e8K_5582, e8K_5658, e8K_5717, e8K_5728, e8K_5579, e8K_5731, e8K_5657, e8K_5619]
theorem e8ok_5729 : CheckData e8C_5729 e8K_5729 e8P_5729 e8G_5729 e8Ct_5729 e8Kt_5729 e8Q_5729 e8H_5729 := by
  decide +kernel
theorem e8ca_5729 : e8cert.CheckAt ⟨5729, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5729
def e8Ct_5730 : Fin 10 → Mat 10 := ![e8C_5584, e8C_5584, e8C_5586, e8C_5725, e8C_5725, e8C_5640, e8C_5640, e8C_5588, e8C_5586, e8C_5588]
def e8Kt_5730 : Fin 10 → Fin 10 → ℕ := ![e8K_5584, e8K_5584, e8K_5586, e8K_5725, e8K_5725, e8K_5640, e8K_5640, e8K_5588, e8K_5586, e8K_5588]
theorem e8ok_5730 : CheckData e8C_5730 e8K_5730 e8P_5730 e8G_5730 e8Ct_5730 e8Kt_5730 e8Q_5730 e8H_5730 := by
  decide +kernel
theorem e8ca_5730 : e8cert.CheckAt ⟨5730, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5730
def e8Ct_5731 : Fin 10 → Mat 10 := ![e8C_5685, e8C_5726, e8C_5587, e8C_5704, e8C_5734, e8C_5722, e8C_5584, e8C_5703, e8C_5729, e8C_5693]
def e8Kt_5731 : Fin 10 → Fin 10 → ℕ := ![e8K_5685, e8K_5726, e8K_5587, e8K_5704, e8K_5734, e8K_5722, e8K_5584, e8K_5703, e8K_5729, e8K_5693]
theorem e8ok_5731 : CheckData e8C_5731 e8K_5731 e8P_5731 e8G_5731 e8Ct_5731 e8Kt_5731 e8Q_5731 e8H_5731 := by
  decide +kernel
theorem e8ca_5731 : e8cert.CheckAt ⟨5731, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5731
def e8Ct_5732 : Fin 10 → Mat 10 := ![e8C_5604, e8C_5701, e8C_5719, e8C_5725, e8C_5725, e8C_5738, e8C_5701, e8C_5719, e8C_5604, e8C_5738]
def e8Kt_5732 : Fin 10 → Fin 10 → ℕ := ![e8K_5604, e8K_5701, e8K_5719, e8K_5725, e8K_5725, e8K_5738, e8K_5701, e8K_5719, e8K_5604, e8K_5738]
theorem e8ok_5732 : CheckData e8C_5732 e8K_5732 e8P_5732 e8G_5732 e8Ct_5732 e8Kt_5732 e8Q_5732 e8H_5732 := by
  decide +kernel
theorem e8ca_5732 : e8cert.CheckAt ⟨5732, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5732
def e8Ct_5733 : Fin 10 → Mat 10 := ![e8C_5701, e8C_5607, e8C_5702, e8C_5705, e8C_5705, e8C_5728, e8C_5607, e8C_5702, e8C_5701, e8C_5728]
def e8Kt_5733 : Fin 10 → Fin 10 → ℕ := ![e8K_5701, e8K_5607, e8K_5702, e8K_5705, e8K_5705, e8K_5728, e8K_5607, e8K_5702, e8K_5701, e8K_5728]
theorem e8ok_5733 : CheckData e8C_5733 e8K_5733 e8P_5733 e8G_5733 e8Ct_5733 e8Kt_5733 e8Q_5733 e8H_5733 := by
  decide +kernel
theorem e8ca_5733 : e8cert.CheckAt ⟨5733, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5733
def e8Ct_5734 : Fin 10 → Mat 10 := ![e8C_5738, e8C_5681, e8C_5698, e8C_5701, e8C_5696, e8C_5731, e8C_5614, e8C_5694, e8C_5717, e8C_5728]
def e8Kt_5734 : Fin 10 → Fin 10 → ℕ := ![e8K_5738, e8K_5681, e8K_5698, e8K_5701, e8K_5696, e8K_5731, e8K_5614, e8K_5694, e8K_5717, e8K_5728]
theorem e8ok_5734 : CheckData e8C_5734 e8K_5734 e8P_5734 e8G_5734 e8Ct_5734 e8Kt_5734 e8Q_5734 e8H_5734 := by
  decide +kernel
theorem e8ca_5734 : e8cert.CheckAt ⟨5734, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5734
def e8Ct_5735 : Fin 10 → Mat 10 := ![e8C_5655, e8C_5628, e8C_5719, e8C_5716, e8C_5738, e8C_5696, e8C_5656, e8C_5678, e8C_5682, e8C_5690]
def e8Kt_5735 : Fin 10 → Fin 10 → ℕ := ![e8K_5655, e8K_5628, e8K_5719, e8K_5716, e8K_5738, e8K_5696, e8K_5656, e8K_5678, e8K_5682, e8K_5690]
theorem e8ok_5735 : CheckData e8C_5735 e8K_5735 e8P_5735 e8G_5735 e8Ct_5735 e8Kt_5735 e8Q_5735 e8H_5735 := by
  decide +kernel
theorem e8ca_5735 : e8cert.CheckAt ⟨5735, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5735
def e8Ct_5736 : Fin 10 → Mat 10 := ![e8C_5694, e8C_5670, e8C_5690, e8C_5688, e8C_5688, e8C_5738, e8C_5694, e8C_5690, e8C_5670, e8C_5738]
def e8Kt_5736 : Fin 10 → Fin 10 → ℕ := ![e8K_5694, e8K_5670, e8K_5690, e8K_5688, e8K_5688, e8K_5738, e8K_5694, e8K_5690, e8K_5670, e8K_5738]
theorem e8ok_5736 : CheckData e8C_5736 e8K_5736 e8P_5736 e8G_5736 e8Ct_5736 e8Kt_5736 e8Q_5736 e8H_5736 := by
  decide +kernel
theorem e8ca_5736 : e8cert.CheckAt ⟨5736, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5736
def e8Ct_5737 : Fin 10 → Mat 10 := ![e8C_5672, e8C_5694, e8C_5699, e8C_5695, e8C_5695, e8C_5728, e8C_5672, e8C_5699, e8C_5694, e8C_5728]
def e8Kt_5737 : Fin 10 → Fin 10 → ℕ := ![e8K_5672, e8K_5694, e8K_5699, e8K_5695, e8K_5695, e8K_5728, e8K_5672, e8K_5699, e8K_5694, e8K_5728]
theorem e8ok_5737 : CheckData e8C_5737 e8K_5737 e8P_5737 e8G_5737 e8Ct_5737 e8Kt_5737 e8Q_5737 e8H_5737 := by
  decide +kernel
theorem e8ca_5737 : e8cert.CheckAt ⟨5737, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5737
def e8Ct_5738 : Fin 10 → Mat 10 := ![e8C_5732, e8C_5736, e8C_5689, e8C_5727, e8C_5685, e8C_5679, e8C_5691, e8C_5735, e8C_5680, e8C_5734]
def e8Kt_5738 : Fin 10 → Fin 10 → ℕ := ![e8K_5732, e8K_5736, e8K_5689, e8K_5727, e8K_5685, e8K_5679, e8K_5691, e8K_5735, e8K_5680, e8K_5734]
theorem e8ok_5738 : CheckData e8C_5738 e8K_5738 e8P_5738 e8G_5738 e8Ct_5738 e8Kt_5738 e8Q_5738 e8H_5738 := by
  decide +kernel
theorem e8ca_5738 : e8cert.CheckAt ⟨5738, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5738

theorem e8chunk114 : ∀ (i : ℕ) (h : i < 5739), 5700 ≤ i → i < 5739 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_5700, e8ca_5701, e8ca_5702, e8ca_5703, e8ca_5704, e8ca_5705, e8ca_5706, e8ca_5707, e8ca_5708, e8ca_5709, e8ca_5710, e8ca_5711, e8ca_5712, e8ca_5713, e8ca_5714, e8ca_5715, e8ca_5716, e8ca_5717, e8ca_5718, e8ca_5719, e8ca_5720, e8ca_5721, e8ca_5722, e8ca_5723, e8ca_5724, e8ca_5725, e8ca_5726, e8ca_5727, e8ca_5728, e8ca_5729, e8ca_5730, e8ca_5731, e8ca_5732, e8ca_5733, e8ca_5734, e8ca_5735, e8ca_5736, e8ca_5737, e8ca_5738]

end QuiverMutation.COQ3
