import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2700–2749 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2700 : Fin 10 → Mat 10 := ![e8C_4226, e8C_1583, e8C_1835, e8C_4230, e8C_2738, e8C_2725, e8C_3635, e8C_3631, e8C_4225, e8C_2228]
def e8Kt_2700 : Fin 10 → Fin 10 → ℕ := ![e8K_4226, e8K_1583, e8K_1835, e8K_4230, e8K_2738, e8K_2725, e8K_3635, e8K_3631, e8K_4225, e8K_2228]
theorem e8ok_2700 : CheckData e8C_2700 e8K_2700 e8P_2700 e8G_2700 e8Ct_2700 e8Kt_2700 e8Q_2700 e8H_2700 := by
  decide +kernel
theorem e8ca_2700 : e8cert.CheckAt ⟨2700, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2700
def e8Ct_2701 : Fin 10 → Mat 10 := ![e8C_4229, e8C_3631, e8C_1584, e8C_3530, e8C_2739, e8C_2726, e8C_3617, e8C_1583, e8C_4231, e8C_3578]
def e8Kt_2701 : Fin 10 → Fin 10 → ℕ := ![e8K_4229, e8K_3631, e8K_1584, e8K_3530, e8K_2739, e8K_2726, e8K_3617, e8K_1583, e8K_4231, e8K_3578]
theorem e8ok_2701 : CheckData e8C_2701 e8K_2701 e8P_2701 e8G_2701 e8Ct_2701 e8Kt_2701 e8Q_2701 e8H_2701 := by
  decide +kernel
theorem e8ca_2701 : e8cert.CheckAt ⟨2701, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2701
def e8Ct_2702 : Fin 10 → Mat 10 := ![e8C_2697, e8C_2972, e8C_4231, e8C_2697, e8C_2678, e8C_1584, e8C_2697, e8C_2678, e8C_1584, e8C_2697]
def e8Kt_2702 : Fin 10 → Fin 10 → ℕ := ![e8K_2697, e8K_2972, e8K_4231, e8K_2697, e8K_2678, e8K_1584, e8K_2697, e8K_2678, e8K_1584, e8K_2697]
theorem e8ok_2702 : CheckData e8C_2702 e8K_2702 e8P_2702 e8G_2702 e8Ct_2702 e8Kt_2702 e8Q_2702 e8H_2702 := by
  decide +kernel
theorem e8ca_2702 : e8cert.CheckAt ⟨2702, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2702
def e8Ct_2703 : Fin 10 → Mat 10 := ![e8C_3567, e8C_3568, e8C_1586, e8C_2312, e8C_2732, e8C_1610, e8C_3593, e8C_2696, e8C_2720, e8C_2231]
def e8Kt_2703 : Fin 10 → Fin 10 → ℕ := ![e8K_3567, e8K_3568, e8K_1586, e8K_2312, e8K_2732, e8K_1610, e8K_3593, e8K_2696, e8K_2720, e8K_2231]
theorem e8ok_2703 : CheckData e8C_2703 e8K_2703 e8P_2703 e8G_2703 e8Ct_2703 e8Kt_2703 e8Q_2703 e8H_2703 := by
  decide +kernel
theorem e8ca_2703 : e8cert.CheckAt ⟨2703, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2703
def e8Ct_2704 : Fin 10 → Mat 10 := ![e8C_4232, e8C_4233, e8C_1588, e8C_3840, e8C_2733, e8C_3688, e8C_4212, e8C_2709, e8C_1589, e8C_2233]
def e8Kt_2704 : Fin 10 → Fin 10 → ℕ := ![e8K_4232, e8K_4233, e8K_1588, e8K_3840, e8K_2733, e8K_3688, e8K_4212, e8K_2709, e8K_1589, e8K_2233]
theorem e8ok_2704 : CheckData e8C_2704 e8K_2704 e8P_2704 e8G_2704 e8Ct_2704 e8Kt_2704 e8Q_2704 e8H_2704 := by
  decide +kernel
theorem e8ca_2704 : e8cert.CheckAt ⟨2704, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2704
def e8Ct_2705 : Fin 10 → Mat 10 := ![e8C_1589, e8C_4234, e8C_2686, e8C_3995, e8C_3847, e8C_4235, e8C_4236, e8C_1594, e8C_4232, e8C_2234]
def e8Kt_2705 : Fin 10 → Fin 10 → ℕ := ![e8K_1589, e8K_4234, e8K_2686, e8K_3995, e8K_3847, e8K_4235, e8K_4236, e8K_1594, e8K_4232, e8K_2234]
theorem e8ok_2705 : CheckData e8C_2705 e8K_2705 e8P_2705 e8G_2705 e8Ct_2705 e8Kt_2705 e8Q_2705 e8H_2705 := by
  decide +kernel
theorem e8ca_2705 : e8cert.CheckAt ⟨2705, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2705
def e8Ct_2706 : Fin 10 → Mat 10 := ![e8C_4234, e8C_1589, e8C_1841, e8C_4237, e8C_2729, e8C_4238, e8C_4239, e8C_1595, e8C_4233, e8C_2235]
def e8Kt_2706 : Fin 10 → Fin 10 → ℕ := ![e8K_4234, e8K_1589, e8K_1841, e8K_4237, e8K_2729, e8K_4238, e8K_4239, e8K_1595, e8K_4233, e8K_2235]
theorem e8ok_2706 : CheckData e8C_2706 e8K_2706 e8P_2706 e8G_2706 e8Ct_2706 e8Kt_2706 e8Q_2706 e8H_2706 := by
  decide +kernel
theorem e8ca_2706 : e8cert.CheckAt ⟨2706, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2706
def e8Ct_2707 : Fin 10 → Mat 10 := ![e8C_4236, e8C_4239, e8C_1590, e8C_4240, e8C_2732, e8C_3699, e8C_1589, e8C_2720, e8C_4241, e8C_3593]
def e8Kt_2707 : Fin 10 → Fin 10 → ℕ := ![e8K_4236, e8K_4239, e8K_1590, e8K_4240, e8K_2732, e8K_3699, e8K_1589, e8K_2720, e8K_4241, e8K_3593]
theorem e8ok_2707 : CheckData e8C_2707 e8K_2707 e8P_2707 e8G_2707 e8Ct_2707 e8Kt_2707 e8Q_2707 e8H_2707 := by
  decide +kernel
theorem e8ca_2707 : e8cert.CheckAt ⟨2707, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2707
def e8Ct_2708 : Fin 10 → Mat 10 := ![e8C_2692, e8C_2977, e8C_4241, e8C_2678, e8C_1617, e8C_2683, e8C_2680, e8C_2697, e8C_1590, e8C_1598]
def e8Kt_2708 : Fin 10 → Fin 10 → ℕ := ![e8K_2692, e8K_2977, e8K_4241, e8K_2678, e8K_1617, e8K_2683, e8K_2680, e8K_2697, e8K_1590, e8K_1598]
theorem e8ok_2708 : CheckData e8C_2708 e8K_2708 e8P_2708 e8G_2708 e8Ct_2708 e8Kt_2708 e8Q_2708 e8H_2708 := by
  decide +kernel
theorem e8ca_2708 : e8cert.CheckAt ⟨2708, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2708
def e8Ct_2709 : Fin 10 → Mat 10 := ![e8C_4242, e8C_4243, e8C_1591, e8C_3859, e8C_2734, e8C_3710, e8C_2681, e8C_1592, e8C_2704, e8C_2237]
def e8Kt_2709 : Fin 10 → Fin 10 → ℕ := ![e8K_4242, e8K_4243, e8K_1591, e8K_3859, e8K_2734, e8K_3710, e8K_2681, e8K_1592, e8K_2704, e8K_2237]
theorem e8ok_2709 : CheckData e8C_2709 e8K_2709 e8P_2709 e8G_2709 e8Ct_2709 e8Kt_2709 e8Q_2709 e8H_2709 := by
  decide +kernel
theorem e8ca_2709 : e8cert.CheckAt ⟨2709, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2709
def e8Ct_2710 : Fin 10 → Mat 10 := ![e8C_1592, e8C_4244, e8C_2689, e8C_4008, e8C_3866, e8C_4245, e8C_4246, e8C_4242, e8C_1594, e8C_2238]
def e8Kt_2710 : Fin 10 → Fin 10 → ℕ := ![e8K_1592, e8K_4244, e8K_2689, e8K_4008, e8K_3866, e8K_4245, e8K_4246, e8K_4242, e8K_1594, e8K_2238]
theorem e8ok_2710 : CheckData e8C_2710 e8K_2710 e8P_2710 e8G_2710 e8Ct_2710 e8Kt_2710 e8Q_2710 e8H_2710 := by
  decide +kernel
theorem e8ca_2710 : e8cert.CheckAt ⟨2710, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2710
def e8Ct_2711 : Fin 10 → Mat 10 := ![e8C_4244, e8C_1592, e8C_1844, e8C_4247, e8C_2730, e8C_4248, e8C_4249, e8C_4243, e8C_1595, e8C_2239]
def e8Kt_2711 : Fin 10 → Fin 10 → ℕ := ![e8K_4244, e8K_1592, e8K_1844, e8K_4247, e8K_2730, e8K_4248, e8K_4249, e8K_4243, e8K_1595, e8K_2239]
theorem e8ok_2711 : CheckData e8C_2711 e8K_2711 e8P_2711 e8G_2711 e8Ct_2711 e8Kt_2711 e8Q_2711 e8H_2711 := by
  decide +kernel
theorem e8ca_2711 : e8cert.CheckAt ⟨2711, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2711
def e8Ct_2712 : Fin 10 → Mat 10 := ![e8C_4246, e8C_4249, e8C_1593, e8C_4250, e8C_2727, e8C_3721, e8C_1592, e8C_4215, e8C_1596, e8C_3603]
def e8Kt_2712 : Fin 10 → Fin 10 → ℕ := ![e8K_4246, e8K_4249, e8K_1593, e8K_4250, e8K_2727, e8K_3721, e8K_1592, e8K_4215, e8K_1596, e8K_3603]
theorem e8ok_2712 : CheckData e8C_2712 e8K_2712 e8P_2712 e8G_2712 e8Ct_2712 e8Kt_2712 e8Q_2712 e8H_2712 := by
  decide +kernel
theorem e8ca_2712 : e8cert.CheckAt ⟨2712, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2712
def e8Ct_2713 : Fin 10 → Mat 10 := ![e8C_1595, e8C_1594, e8C_2981, e8C_4251, e8C_4139, e8C_4252, e8C_4253, e8C_4234, e8C_4244, e8C_2241]
def e8Kt_2713 : Fin 10 → Fin 10 → ℕ := ![e8K_1595, e8K_1594, e8K_2981, e8K_4251, e8K_4139, e8K_4252, e8K_4253, e8K_4234, e8K_4244, e8K_2241]
theorem e8ok_2713 : CheckData e8C_2713 e8K_2713 e8P_2713 e8G_2713 e8Ct_2713 e8Kt_2713 e8Q_2713 e8H_2713 := by
  decide +kernel
theorem e8ca_2713 : e8cert.CheckAt ⟨2713, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2713
def e8Ct_2714 : Fin 10 → Mat 10 := ![e8C_2299, e8C_4254, e8C_1650, e8C_4026, e8C_1772, e8C_1594, e8C_4255, e8C_4235, e8C_4245, e8C_2221]
def e8Kt_2714 : Fin 10 → Fin 10 → ℕ := ![e8K_2299, e8K_4254, e8K_1650, e8K_4026, e8K_1772, e8K_1594, e8K_4255, e8K_4235, e8K_4245, e8K_2221]
theorem e8ok_2714 : CheckData e8C_2714 e8K_2714 e8P_2714 e8G_2714 e8Ct_2714 e8Kt_2714 e8Q_2714 e8H_2714 := by
  decide +kernel
theorem e8ca_2714 : e8cert.CheckAt ⟨2714, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2714
def e8Ct_2715 : Fin 10 → Mat 10 := ![e8C_1596, e8C_4253, e8C_2691, e8C_4256, e8C_3673, e8C_4255, e8C_1594, e8C_4257, e8C_4246, e8C_3610]
def e8Kt_2715 : Fin 10 → Fin 10 → ℕ := ![e8K_1596, e8K_4253, e8K_2691, e8K_4256, e8K_3673, e8K_4255, e8K_1594, e8K_4257, e8K_4246, e8K_3610]
theorem e8ok_2715 : CheckData e8C_2715 e8K_2715 e8P_2715 e8G_2715 e8Ct_2715 e8Kt_2715 e8Q_2715 e8H_2715 := by
  decide +kernel
theorem e8ca_2715 : e8cert.CheckAt ⟨2715, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2715
def e8Ct_2716 : Fin 10 → Mat 10 := ![e8C_4251, e8C_2495, e8C_1773, e8C_1595, e8C_2614, e8C_3897, e8C_4258, e8C_4237, e8C_4247, e8C_2083]
def e8Kt_2716 : Fin 10 → Fin 10 → ℕ := ![e8K_4251, e8K_2495, e8K_1773, e8K_1595, e8K_2614, e8K_3897, e8K_4258, e8K_4237, e8K_4247, e8K_2083]
theorem e8ok_2716 : CheckData e8C_2716 e8K_2716 e8P_2716 e8G_2716 e8Ct_2716 e8Kt_2716 e8Q_2716 e8H_2716 := by
  decide +kernel
theorem e8ca_2716 : e8cert.CheckAt ⟨2716, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2716
def e8Ct_2717 : Fin 10 → Mat 10 := ![e8C_4259, e8C_2302, e8C_1718, e8C_3897, e8C_2146, e8C_1595, e8C_4260, e8C_4238, e8C_4248, e8C_1985]
def e8Kt_2717 : Fin 10 → Fin 10 → ℕ := ![e8K_4259, e8K_2302, e8K_1718, e8K_3897, e8K_2146, e8K_1595, e8K_4260, e8K_4238, e8K_4248, e8K_1985]
theorem e8ok_2717 : CheckData e8C_2717 e8K_2717 e8P_2717 e8G_2717 e8Ct_2717 e8Kt_2717 e8Q_2717 e8H_2717 := by
  decide +kernel
theorem e8ca_2717 : e8cert.CheckAt ⟨2717, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2717
def e8Ct_2718 : Fin 10 → Mat 10 := ![e8C_4253, e8C_1596, e8C_1847, e8C_4261, e8C_2728, e8C_4260, e8C_1595, e8C_3624, e8C_4249, e8C_3613]
def e8Kt_2718 : Fin 10 → Fin 10 → ℕ := ![e8K_4253, e8K_1596, e8K_1847, e8K_4261, e8K_2728, e8K_4260, e8K_1595, e8K_3624, e8K_4249, e8K_3613]
theorem e8ok_2718 : CheckData e8C_2718 e8K_2718 e8P_2718 e8G_2718 e8Ct_2718 e8Kt_2718 e8Q_2718 e8H_2718 := by
  decide +kernel
theorem e8ca_2718 : e8cert.CheckAt ⟨2718, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2718
def e8Ct_2719 : Fin 10 → Mat 10 := ![e8C_4256, e8C_4262, e8C_2721, e8C_1596, e8C_2731, e8C_3745, e8C_2504, e8C_4263, e8C_4250, e8C_4035]
def e8Kt_2719 : Fin 10 → Fin 10 → ℕ := ![e8K_4256, e8K_4262, e8K_2721, e8K_1596, e8K_2731, e8K_3745, e8K_2504, e8K_4263, e8K_4250, e8K_4035]
theorem e8ok_2719 : CheckData e8C_2719 e8K_2719 e8P_2719 e8G_2719 e8Ct_2719 e8Kt_2719 e8Q_2719 e8H_2719 := by
  decide +kernel
theorem e8ca_2719 : e8cert.CheckAt ⟨2719, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2719
def e8Ct_2720 : Fin 10 → Mat 10 := ![e8C_4257, e8C_3624, e8C_1598, e8C_4264, e8C_2703, e8C_3746, e8C_2707, e8C_1596, e8C_4223, e8C_3617]
def e8Kt_2720 : Fin 10 → Fin 10 → ℕ := ![e8K_4257, e8K_3624, e8K_1598, e8K_4264, e8K_2703, e8K_3746, e8K_2707, e8K_1596, e8K_4223, e8K_3617]
theorem e8ok_2720 : CheckData e8C_2720 e8K_2720 e8P_2720 e8G_2720 e8Ct_2720 e8Kt_2720 e8Q_2720 e8H_2720 := by
  decide +kernel
theorem e8ca_2720 : e8cert.CheckAt ⟨2720, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2720
def e8Ct_2721 : Fin 10 → Mat 10 := ![e8C_4210, e8C_4265, e8C_1597, e8C_2719, e8C_2673, e8C_4214, e8C_2773, e8C_4191, e8C_4207, e8C_2761]
def e8Kt_2721 : Fin 10 → Fin 10 → ℕ := ![e8K_4210, e8K_4265, e8K_1597, e8K_2719, e8K_2673, e8K_4214, e8K_2773, e8K_4191, e8K_4207, e8K_2761]
theorem e8ok_2721 : CheckData e8C_2721 e8K_2721 e8P_2721 e8G_2721 e8Ct_2721 e8Kt_2721 e8Q_2721 e8H_2721 := by
  decide +kernel
theorem e8ca_2721 : e8cert.CheckAt ⟨2721, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2721
def e8Ct_2722 : Fin 10 → Mat 10 := ![e8C_4266, e8C_4267, e8C_1600, e8C_3758, e8C_2694, e8C_2727, e8C_2696, e8C_3633, e8C_4215, e8C_2249]
def e8Kt_2722 : Fin 10 → Fin 10 → ℕ := ![e8K_4266, e8K_4267, e8K_1600, e8K_3758, e8K_2694, e8K_2727, e8K_2696, e8K_3633, e8K_4215, e8K_2249]
theorem e8ok_2722 : CheckData e8C_2722 e8K_2722 e8P_2722 e8G_2722 e8Ct_2722 e8Kt_2722 e8Q_2722 e8H_2722 := by
  decide +kernel
theorem e8ca_2722 : e8cert.CheckAt ⟨2722, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2722
def e8Ct_2723 : Fin 10 → Mat 10 := ![e8C_3838, e8C_4268, e8C_1602, e8C_2346, e8C_1624, e8C_3656, e8C_2698, e8C_2739, e8C_1603, e8C_2251]
def e8Kt_2723 : Fin 10 → Fin 10 → ℕ := ![e8K_3838, e8K_4268, e8K_1602, e8K_2346, e8K_1624, e8K_3656, e8K_2698, e8K_2739, e8K_1603, e8K_2251]
theorem e8ok_2723 : CheckData e8C_2723 e8K_2723 e8P_2723 e8G_2723 e8Ct_2723 e8Kt_2723 e8Q_2723 e8H_2723 := by
  decide +kernel
theorem e8ca_2723 : e8cert.CheckAt ⟨2723, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2723
def e8Ct_2724 : Fin 10 → Mat 10 := ![e8C_1603, e8C_4269, e8C_2694, e8C_3487, e8C_2370, e8C_4270, e8C_2699, e8C_3633, e8C_3838, e8C_2252]
def e8Kt_2724 : Fin 10 → Fin 10 → ℕ := ![e8K_1603, e8K_4269, e8K_2694, e8K_3487, e8K_2370, e8K_4270, e8K_2699, e8K_3633, e8K_3838, e8K_2252]
theorem e8ok_2724 : CheckData e8C_2724 e8K_2724 e8P_2724 e8G_2724 e8Ct_2724 e8Kt_2724 e8Q_2724 e8H_2724 := by
  decide +kernel
theorem e8ca_2724 : e8cert.CheckAt ⟨2724, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2724
def e8Ct_2725 : Fin 10 → Mat 10 := ![e8C_4269, e8C_1603, e8C_1854, e8C_4271, e8C_2743, e8C_4272, e8C_2700, e8C_4273, e8C_4268, e8C_2253]
def e8Kt_2725 : Fin 10 → Fin 10 → ℕ := ![e8K_4269, e8K_1603, e8K_1854, e8K_4271, e8K_2743, e8K_4272, e8K_2700, e8K_4273, e8K_4268, e8K_2253]
theorem e8ok_2725 : CheckData e8C_2725 e8K_2725 e8P_2725 e8G_2725 e8Ct_2725 e8Kt_2725 e8Q_2725 e8H_2725 := by
  decide +kernel
theorem e8ca_2725 : e8cert.CheckAt ⟨2725, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2725
def e8Ct_2726 : Fin 10 → Mat 10 := ![e8C_3633, e8C_4273, e8C_1604, e8C_3665, e8C_1603, e8C_3665, e8C_2701, e8C_1603, e8C_2701, e8C_3633]
def e8Kt_2726 : Fin 10 → Fin 10 → ℕ := ![e8K_3633, e8K_4273, e8K_1604, e8K_3665, e8K_1603, e8K_3665, e8K_2701, e8K_1603, e8K_2701, e8K_3633]
theorem e8ok_2726 : CheckData e8C_2726 e8K_2726 e8P_2726 e8G_2726 e8Ct_2726 e8Kt_2726 e8Q_2726 e8H_2726 := by
  decide +kernel
theorem e8ca_2726 : e8cert.CheckAt ⟨2726, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2726
def e8Ct_2727 : Fin 10 → Mat 10 := ![e8C_3808, e8C_4274, e8C_1606, e8C_2313, e8C_1612, e8C_3647, e8C_1610, e8C_2722, e8C_2712, e8C_2256]
def e8Kt_2727 : Fin 10 → Fin 10 → ℕ := ![e8K_3808, e8K_4274, e8K_1606, e8K_2313, e8K_1612, e8K_3647, e8K_1610, e8K_2722, e8K_2712, e8K_2256]
theorem e8ok_2727 : CheckData e8C_2727 e8K_2727 e8P_2727 e8G_2727 e8Ct_2727 e8Kt_2727 e8Q_2727 e8H_2727 := by
  decide +kernel
theorem e8ca_2727 : e8cert.CheckAt ⟨2727, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2727
def e8Ct_2728 : Fin 10 → Mat 10 := ![e8C_2856, e8C_1610, e8C_1860, e8C_3672, e8C_3569, e8C_2718, e8C_1609, e8C_3568, e8C_4274, e8C_4275]
def e8Kt_2728 : Fin 10 → Fin 10 → ℕ := ![e8K_2856, e8K_1610, e8K_1860, e8K_3672, e8K_3569, e8K_2718, e8K_1609, e8K_3568, e8K_4274, e8K_4275]
theorem e8ok_2728 : CheckData e8C_2728 e8K_2728 e8P_2728 e8G_2728 e8Ct_2728 e8Kt_2728 e8Q_2728 e8H_2728 := by
  decide +kernel
theorem e8ca_2728 : e8cert.CheckAt ⟨2728, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2728
def e8Ct_2729 : Fin 10 → Mat 10 := ![e8C_2857, e8C_1611, e8C_1861, e8C_3846, e8C_2334, e8C_2706, e8C_4276, e8C_1609, e8C_4277, e8C_4145]
def e8Kt_2729 : Fin 10 → Fin 10 → ℕ := ![e8K_2857, e8K_1611, e8K_1861, e8K_3846, e8K_2334, e8K_2706, e8K_4276, e8K_1609, e8K_4277, e8K_4145]
theorem e8ok_2729 : CheckData e8C_2729 e8K_2729 e8P_2729 e8G_2729 e8Ct_2729 e8Kt_2729 e8Q_2729 e8H_2729 := by
  decide +kernel
theorem e8ca_2729 : e8cert.CheckAt ⟨2729, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2729
def e8Ct_2730 : Fin 10 → Mat 10 := ![e8C_2858, e8C_1612, e8C_1862, e8C_3865, e8C_2338, e8C_2711, e8C_4274, e8C_4278, e8C_1609, e8C_4146]
def e8Kt_2730 : Fin 10 → Fin 10 → ℕ := ![e8K_2858, e8K_1612, e8K_1862, e8K_3865, e8K_2338, e8K_2711, e8K_4274, e8K_4278, e8K_1609, e8K_4146]
theorem e8ok_2730 : CheckData e8C_2730 e8K_2730 e8P_2730 e8G_2730 e8Ct_2730 e8Kt_2730 e8Q_2730 e8H_2730 := by
  decide +kernel
theorem e8ca_2730 : e8cert.CheckAt ⟨2730, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2730
def e8Ct_2731 : Fin 10 → Mat 10 := ![e8C_2314, e8C_4279, e8C_2673, e8C_2277, e8C_4161, e8C_2719, e8C_2637, e8C_3702, e8C_3647, e8C_1610]
def e8Kt_2731 : Fin 10 → Fin 10 → ℕ := ![e8K_2314, e8K_4279, e8K_2673, e8K_2277, e8K_4161, e8K_2719, e8K_2637, e8K_3702, e8K_3647, e8K_1610]
theorem e8ok_2731 : CheckData e8C_2731 e8K_2731 e8P_2731 e8G_2731 e8Ct_2731 e8Kt_2731 e8Q_2731 e8H_2731 := by
  decide +kernel
theorem e8ca_2731 : e8cert.CheckAt ⟨2731, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2731
def e8Ct_2732 : Fin 10 → Mat 10 := ![e8C_2315, e8C_4276, e8C_1613, e8C_2330, e8C_3799, e8C_2707, e8C_1611, e8C_2703, e8C_2735, e8C_3799]
def e8Kt_2732 : Fin 10 → Fin 10 → ℕ := ![e8K_2315, e8K_4276, e8K_1613, e8K_2330, e8K_3799, e8K_2707, e8K_1611, e8K_2703, e8K_2735, e8K_3799]
theorem e8ok_2732 : CheckData e8C_2732 e8K_2732 e8P_2732 e8G_2732 e8Ct_2732 e8Kt_2732 e8Q_2732 e8H_2732 := by
  decide +kernel
theorem e8ca_2732 : e8cert.CheckAt ⟨2732, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2732
def e8Ct_2733 : Fin 10 → Mat 10 := ![e8C_2316, e8C_4277, e8C_1614, e8C_2358, e8C_2332, e8C_2704, e8C_2742, e8C_2734, e8C_1611, e8C_2356]
def e8Kt_2733 : Fin 10 → Fin 10 → ℕ := ![e8K_2316, e8K_4277, e8K_1614, e8K_2358, e8K_2332, e8K_2704, e8K_2742, e8K_2734, e8K_1611, e8K_2356]
theorem e8ok_2733 : CheckData e8C_2733 e8K_2733 e8P_2733 e8G_2733 e8Ct_2733 e8Kt_2733 e8Q_2733 e8H_2733 := by
  decide +kernel
theorem e8ca_2733 : e8cert.CheckAt ⟨2733, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2733
def e8Ct_2734 : Fin 10 → Mat 10 := ![e8C_2318, e8C_4278, e8C_1615, e8C_2373, e8C_2336, e8C_2709, e8C_2694, e8C_1612, e8C_2733, e8C_2371]
def e8Kt_2734 : Fin 10 → Fin 10 → ℕ := ![e8K_2318, e8K_4278, e8K_1615, e8K_2373, e8K_2336, e8K_2709, e8K_2694, e8K_1612, e8K_2733, e8K_2371]
theorem e8ok_2734 : CheckData e8C_2734 e8K_2734 e8P_2734 e8G_2734 e8Ct_2734 e8Kt_2734 e8Q_2734 e8H_2734 := by
  decide +kernel
theorem e8ca_2734 : e8cert.CheckAt ⟨2734, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2734
def e8Ct_2735 : Fin 10 → Mat 10 := ![e8C_4240, e8C_4280, e8C_1617, e8C_3763, e8C_2742, e8C_2696, e8C_2732, e8C_3786, e8C_4241, e8C_2323]
def e8Kt_2735 : Fin 10 → Fin 10 → ℕ := ![e8K_4240, e8K_4280, e8K_1617, e8K_3763, e8K_2742, e8K_2696, e8K_2732, e8K_3786, e8K_4241, e8K_2323]
theorem e8ok_2735 : CheckData e8C_2735 e8K_2735 e8P_2735 e8G_2735 e8Ct_2735 e8Kt_2735 e8Q_2735 e8H_2735 := by
  decide +kernel
theorem e8ca_2735 : e8cert.CheckAt ⟨2735, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2735
def e8Ct_2736 : Fin 10 → Mat 10 := ![e8C_4208, e8C_4281, e8C_1619, e8C_3824, e8C_2741, e8C_2698, e8C_3808, e8C_4219, e8C_1620, e8C_2325]
def e8Kt_2736 : Fin 10 → Fin 10 → ℕ := ![e8K_4208, e8K_4281, e8K_1619, e8K_3824, e8K_2741, e8K_2698, e8K_3808, e8K_4219, e8K_1620, e8K_2325]
theorem e8ok_2736 : CheckData e8C_2736 e8K_2736 e8P_2736 e8G_2736 e8Ct_2736 e8Kt_2736 e8Q_2736 e8H_2736 := by
  decide +kernel
theorem e8ca_2736 : e8cert.CheckAt ⟨2736, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2736
def e8Ct_2737 : Fin 10 → Mat 10 := ![e8C_1620, e8C_4282, e8C_2673, e8C_4078, e8C_3855, e8C_4227, e8C_3543, e8C_4192, e8C_4208, e8C_2326]
def e8Kt_2737 : Fin 10 → Fin 10 → ℕ := ![e8K_1620, e8K_4282, e8K_2673, e8K_4078, e8K_3855, e8K_4227, e8K_3543, e8K_4192, e8K_4208, e8K_2326]
theorem e8ok_2737 : CheckData e8C_2737 e8K_2737 e8P_2737 e8G_2737 e8Ct_2737 e8Kt_2737 e8Q_2737 e8H_2737 := by
  decide +kernel
theorem e8ca_2737 : e8cert.CheckAt ⟨2737, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2737
def e8Ct_2738 : Fin 10 → Mat 10 := ![e8C_4282, e8C_1620, e8C_1870, e8C_4283, e8C_2740, e8C_2700, e8C_3580, e8C_3576, e8C_4281, e8C_2327]
def e8Kt_2738 : Fin 10 → Fin 10 → ℕ := ![e8K_4282, e8K_1620, e8K_1870, e8K_4283, e8K_2740, e8K_2700, e8K_3580, e8K_3576, e8K_4281, e8K_2327]
theorem e8ok_2738 : CheckData e8C_2738 e8K_2738 e8P_2738 e8G_2738 e8Ct_2738 e8Kt_2738 e8Q_2738 e8H_2738 := by
  decide +kernel
theorem e8ca_2738 : e8cert.CheckAt ⟨2738, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2738
def e8Ct_2739 : Fin 10 → Mat 10 := ![e8C_4192, e8C_3576, e8C_1621, e8C_3506, e8C_2723, e8C_2701, e8C_3567, e8C_1620, e8C_4211, e8C_3786]
def e8Kt_2739 : Fin 10 → Fin 10 → ℕ := ![e8K_4192, e8K_3576, e8K_1621, e8K_3506, e8K_2723, e8K_2701, e8K_3567, e8K_1620, e8K_4211, e8K_3786]
theorem e8ok_2739 : CheckData e8C_2739 e8K_2739 e8P_2739 e8G_2739 e8Ct_2739 e8Kt_2739 e8Q_2739 e8H_2739 := by
  decide +kernel
theorem e8ca_2739 : e8cert.CheckAt ⟨2739, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2739
def e8Ct_2740 : Fin 10 → Mat 10 := ![e8C_2880, e8C_1624, e8C_1874, e8C_3854, e8C_2354, e8C_2743, e8C_2738, e8C_4268, e8C_4284, e8C_4162]
def e8Kt_2740 : Fin 10 → Fin 10 → ℕ := ![e8K_2880, e8K_1624, e8K_1874, e8K_3854, e8K_2354, e8K_2743, e8K_2738, e8K_4268, e8K_4284, e8K_4162]
theorem e8ok_2740 : CheckData e8C_2740 e8K_2740 e8P_2740 e8G_2740 e8Ct_2740 e8Kt_2740 e8Q_2740 e8H_2740 := by
  decide +kernel
theorem e8ca_2740 : e8cert.CheckAt ⟨2740, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2740
def e8Ct_2741 : Fin 10 → Mat 10 := ![e8C_2347, e8C_4284, e8C_1625, e8C_2352, e8C_2352, e8C_1624, e8C_2736, e8C_2736, e8C_1624, e8C_2347]
def e8Kt_2741 : Fin 10 → Fin 10 → ℕ := ![e8K_2347, e8K_4284, e8K_1625, e8K_2352, e8K_2352, e8K_1624, e8K_2736, e8K_2736, e8K_1624, e8K_2347]
theorem e8ok_2741 : CheckData e8C_2741 e8K_2741 e8P_2741 e8G_2741 e8Ct_2741 e8Kt_2741 e8Q_2741 e8H_2741 := by
  decide +kernel
theorem e8ca_2741 : e8cert.CheckAt ⟨2741, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2741
def e8Ct_2742 : Fin 10 → Mat 10 := ![e8C_4204, e8C_4285, e8C_1627, e8C_3765, e8C_2733, e8C_2694, e8C_2735, e8C_3838, e8C_4212, e8C_2350]
def e8Kt_2742 : Fin 10 → Fin 10 → ℕ := ![e8K_4204, e8K_4285, e8K_1627, e8K_3765, e8K_2733, e8K_2694, e8K_2735, e8K_3838, e8K_4212, e8K_2350]
theorem e8ok_2742 : CheckData e8C_2742 e8K_2742 e8P_2742 e8G_2742 e8Ct_2742 e8Kt_2742 e8Q_2742 e8H_2742 := by
  decide +kernel
theorem e8ca_2742 : e8cert.CheckAt ⟨2742, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2742
def e8Ct_2743 : Fin 10 → Mat 10 := ![e8C_2893, e8C_1632, e8C_1882, e8C_2369, e8C_2369, e8C_2725, e8C_2740, e8C_2725, e8C_2740, e8C_2893]
def e8Kt_2743 : Fin 10 → Fin 10 → ℕ := ![e8K_2893, e8K_1632, e8K_1882, e8K_2369, e8K_2369, e8K_2725, e8K_2740, e8K_2725, e8K_2740, e8K_2893]
theorem e8ok_2743 : CheckData e8C_2743 e8K_2743 e8P_2743 e8G_2743 e8Ct_2743 e8Kt_2743 e8Q_2743 e8H_2743 := by
  decide +kernel
theorem e8ca_2743 : e8cert.CheckAt ⟨2743, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2743
def e8Ct_2744 : Fin 10 → Mat 10 := ![e8C_4286, e8C_1650, e8C_3001, e8C_2590, e8C_1636, e8C_2586, e8C_4287, e8C_4288, e8C_4289, e8C_3112]
def e8Kt_2744 : Fin 10 → Fin 10 → ℕ := ![e8K_4286, e8K_1650, e8K_3001, e8K_2590, e8K_1636, e8K_2586, e8K_4287, e8K_4288, e8K_4289, e8K_3112]
theorem e8ok_2744 : CheckData e8C_2744 e8K_2744 e8P_2744 e8G_2744 e8Ct_2744 e8Kt_2744 e8Q_2744 e8H_2744 := by
  decide +kernel
theorem e8ca_2744 : e8cert.CheckAt ⟨2744, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2744
def e8Ct_2745 : Fin 10 → Mat 10 := ![e8C_4120, e8C_1651, e8C_1887, e8C_1641, e8C_4287, e8C_2748, e8C_1636, e8C_3122, e8C_3128, e8C_1959]
def e8Kt_2745 : Fin 10 → Fin 10 → ℕ := ![e8K_4120, e8K_1651, e8K_1887, e8K_1641, e8K_4287, e8K_2748, e8K_1636, e8K_3122, e8K_3128, e8K_1959]
theorem e8ok_2745 : CheckData e8C_2745 e8K_2745 e8P_2745 e8G_2745 e8Ct_2745 e8Kt_2745 e8Q_2745 e8H_2745 := by
  decide +kernel
theorem e8ca_2745 : e8cert.CheckAt ⟨2745, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2745
def e8Ct_2746 : Fin 10 → Mat 10 := ![e8C_4087, e8C_1652, e8C_1888, e8C_1642, e8C_4288, e8C_1638, e8C_3141, e8C_1636, e8C_3147, e8C_1969]
def e8Kt_2746 : Fin 10 → Fin 10 → ℕ := ![e8K_4087, e8K_1652, e8K_1888, e8K_1642, e8K_4288, e8K_1638, e8K_3141, e8K_1636, e8K_3147, e8K_1969]
theorem e8ok_2746 : CheckData e8C_2746 e8K_2746 e8P_2746 e8G_2746 e8Ct_2746 e8Kt_2746 e8Q_2746 e8H_2746 := by
  decide +kernel
theorem e8ca_2746 : e8cert.CheckAt ⟨2746, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2746
def e8Ct_2747 : Fin 10 → Mat 10 := ![e8C_4106, e8C_1653, e8C_1889, e8C_1643, e8C_4289, e8C_1639, e8C_3128, e8C_3159, e8C_1636, e8C_1976]
def e8Kt_2747 : Fin 10 → Fin 10 → ℕ := ![e8K_4106, e8K_1653, e8K_1889, e8K_1643, e8K_4289, e8K_1639, e8K_3128, e8K_3159, e8K_1636, e8K_1976]
theorem e8ok_2747 : CheckData e8C_2747 e8K_2747 e8P_2747 e8G_2747 e8Ct_2747 e8Kt_2747 e8Q_2747 e8H_2747 := by
  decide +kernel
theorem e8ca_2747 : e8cert.CheckAt ⟨2747, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2747
def e8Ct_2748 : Fin 10 → Mat 10 := ![e8C_4062, e8C_1654, e8C_1890, e8C_1644, e8C_4290, e8C_1637, e8C_2745, e8C_3199, e8C_3205, e8C_1998]
def e8Kt_2748 : Fin 10 → Fin 10 → ℕ := ![e8K_4062, e8K_1654, e8K_1890, e8K_1644, e8K_4290, e8K_1637, e8K_2745, e8K_3199, e8K_3205, e8K_1998]
theorem e8ok_2748 : CheckData e8C_2748 e8K_2748 e8P_2748 e8G_2748 e8Ct_2748 e8Kt_2748 e8Q_2748 e8H_2748 := by
  decide +kernel
theorem e8ca_2748 : e8cert.CheckAt ⟨2748, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2748
def e8Ct_2749 : Fin 10 → Mat 10 := ![e8C_4047, e8C_1655, e8C_1891, e8C_1645, e8C_4048, e8C_3221, e8C_2751, e8C_1637, e8C_3228, e8C_2008]
def e8Kt_2749 : Fin 10 → Fin 10 → ℕ := ![e8K_4047, e8K_1655, e8K_1891, e8K_1645, e8K_4048, e8K_3221, e8K_2751, e8K_1637, e8K_3228, e8K_2008]
theorem e8ok_2749 : CheckData e8C_2749 e8K_2749 e8P_2749 e8G_2749 e8Ct_2749 e8Kt_2749 e8Q_2749 e8H_2749 := by
  decide +kernel
theorem e8ca_2749 : e8cert.CheckAt ⟨2749, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2749

theorem e8chunk54 : ∀ (i : ℕ) (h : i < 5739), 2700 ≤ i → i < 2750 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2700, e8ca_2701, e8ca_2702, e8ca_2703, e8ca_2704, e8ca_2705, e8ca_2706, e8ca_2707, e8ca_2708, e8ca_2709, e8ca_2710, e8ca_2711, e8ca_2712, e8ca_2713, e8ca_2714, e8ca_2715, e8ca_2716, e8ca_2717, e8ca_2718, e8ca_2719, e8ca_2720, e8ca_2721, e8ca_2722, e8ca_2723, e8ca_2724, e8ca_2725, e8ca_2726, e8ca_2727, e8ca_2728, e8ca_2729, e8ca_2730, e8ca_2731, e8ca_2732, e8ca_2733, e8ca_2734, e8ca_2735, e8ca_2736, e8ca_2737, e8ca_2738, e8ca_2739, e8ca_2740, e8ca_2741, e8ca_2742, e8ca_2743, e8ca_2744, e8ca_2745, e8ca_2746, e8ca_2747, e8ca_2748, e8ca_2749]

end QuiverMutation.COQ3
