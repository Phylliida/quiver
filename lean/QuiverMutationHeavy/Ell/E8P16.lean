import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 800–849 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_800 : Fin 10 → Mat 10 := ![e8C_1576, e8C_1020, e8C_1307, e8C_382, e8C_386, e8C_316, e8C_787, e8C_797, e8C_898, e8C_805]
def e8Kt_800 : Fin 10 → Fin 10 → ℕ := ![e8K_1576, e8K_1020, e8K_1307, e8K_382, e8K_386, e8K_316, e8K_787, e8K_797, e8K_898, e8K_805]
theorem e8ok_800 : CheckData e8C_800 e8K_800 e8P_800 e8G_800 e8Ct_800 e8Kt_800 e8Q_800 e8H_800 := by
  decide +kernel
theorem e8ca_800 : e8cert.CheckAt ⟨800, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_800
def e8Ct_801 : Fin 10 → Mat 10 := ![e8C_1577, e8C_1021, e8C_1308, e8C_383, e8C_336, e8C_1608, e8C_802, e8C_798, e8C_316, e8C_1577]
def e8Kt_801 : Fin 10 → Fin 10 → ℕ := ![e8K_1577, e8K_1021, e8K_1308, e8K_383, e8K_336, e8K_1608, e8K_802, e8K_798, e8K_316, e8K_1577]
theorem e8ok_801 : CheckData e8C_801 e8K_801 e8P_801 e8G_801 e8Ct_801 e8Kt_801 e8Q_801 e8H_801 := by
  decide +kernel
theorem e8ca_801 : e8cert.CheckAt ⟨801, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_801
def e8Ct_802 : Fin 10 → Mat 10 := ![e8C_1578, e8C_1022, e8C_1310, e8C_384, e8C_337, e8C_859, e8C_317, e8C_803, e8C_801, e8C_1578]
def e8Kt_802 : Fin 10 → Fin 10 → ℕ := ![e8K_1578, e8K_1022, e8K_1310, e8K_384, e8K_337, e8K_859, e8K_317, e8K_803, e8K_801, e8K_1578]
theorem e8ok_802 : CheckData e8C_802 e8K_802 e8P_802 e8G_802 e8Ct_802 e8Kt_802 e8Q_802 e8H_802 := by
  decide +kernel
theorem e8ca_802 : e8cert.CheckAt ⟨802, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_802
def e8Ct_803 : Fin 10 → Mat 10 := ![e8C_1568, e8C_1023, e8C_1315, e8C_354, e8C_338, e8C_346, e8C_318, e8C_799, e8C_802, e8C_1568]
def e8Kt_803 : Fin 10 → Fin 10 → ℕ := ![e8K_1568, e8K_1023, e8K_1315, e8K_354, e8K_338, e8K_346, e8K_318, e8K_799, e8K_802, e8K_1568]
theorem e8ok_803 : CheckData e8C_803 e8K_803 e8P_803 e8G_803 e8Ct_803 e8Kt_803 e8Q_803 e8H_803 := by
  decide +kernel
theorem e8ca_803 : e8cert.CheckAt ⟨803, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_803
def e8Ct_804 : Fin 10 → Mat 10 := ![e8C_651, e8C_1609, e8C_319, e8C_1499, e8C_655, e8C_792, e8C_1610, e8C_1611, e8C_1612, e8C_1527]
def e8Kt_804 : Fin 10 → Fin 10 → ℕ := ![e8K_651, e8K_1609, e8K_319, e8K_1499, e8K_655, e8K_792, e8K_1610, e8K_1611, e8K_1612, e8K_1527]
theorem e8ok_804 : CheckData e8C_804 e8K_804 e8P_804 e8G_804 e8Ct_804 e8Kt_804 e8Q_804 e8H_804 := by
  decide +kernel
theorem e8ca_804 : e8cert.CheckAt ⟨804, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_804
def e8Ct_805 : Fin 10 → Mat 10 := ![e8C_320, e8C_1025, e8C_1610, e8C_800, e8C_810, e8C_793, e8C_319, e8C_1586, e8C_1606, e8C_1576]
def e8Kt_805 : Fin 10 → Fin 10 → ℕ := ![e8K_320, e8K_1025, e8K_1610, e8K_800, e8K_810, e8K_793, e8K_319, e8K_1586, e8K_1606, e8K_1576]
theorem e8ok_805 : CheckData e8C_805 e8K_805 e8P_805 e8G_805 e8Ct_805 e8Kt_805 e8Q_805 e8H_805 := by
  decide +kernel
theorem e8ca_805 : e8cert.CheckAt ⟨805, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_805
def e8Ct_806 : Fin 10 → Mat 10 := ![e8C_321, e8C_1026, e8C_1611, e8C_820, e8C_321, e8C_789, e8C_1613, e8C_319, e8C_1614, e8C_820]
def e8Kt_806 : Fin 10 → Fin 10 → ℕ := ![e8K_321, e8K_1026, e8K_1611, e8K_820, e8K_321, e8K_789, e8K_1613, e8K_319, e8K_1614, e8K_820]
theorem e8ok_806 : CheckData e8C_806 e8K_806 e8P_806 e8G_806 e8Ct_806 e8Kt_806 e8Q_806 e8H_806 := by
  decide +kernel
theorem e8ca_806 : e8cert.CheckAt ⟨806, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_806
def e8Ct_807 : Fin 10 → Mat 10 := ![e8C_322, e8C_1027, e8C_1612, e8C_830, e8C_322, e8C_791, e8C_1606, e8C_1615, e8C_319, e8C_830]
def e8Kt_807 : Fin 10 → Fin 10 → ℕ := ![e8K_322, e8K_1027, e8K_1612, e8K_830, e8K_322, e8K_791, e8K_1606, e8K_1615, e8K_319, e8K_830]
theorem e8ok_807 : CheckData e8C_807 e8K_807 e8P_807 e8G_807 e8Ct_807 e8Kt_807 e8Q_807 e8H_807 := by
  decide +kernel
theorem e8ca_807 : e8cert.CheckAt ⟨807, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_807
def e8Ct_808 : Fin 10 → Mat 10 := ![e8C_1586, e8C_1028, e8C_1330, e8C_389, e8C_815, e8C_784, e8C_811, e8C_320, e8C_1616, e8C_1617]
def e8Kt_808 : Fin 10 → Fin 10 → ℕ := ![e8K_1586, e8K_1028, e8K_1330, e8K_389, e8K_815, e8K_784, e8K_811, e8K_320, e8K_1616, e8K_1617]
theorem e8ok_808 : CheckData e8C_808 e8K_808 e8P_808 e8G_808 e8Ct_808 e8Kt_808 e8Q_808 e8H_808 := by
  decide +kernel
theorem e8ca_808 : e8cert.CheckAt ⟨808, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_808
def e8Ct_809 : Fin 10 → Mat 10 := ![e8C_1606, e8C_1029, e8C_1331, e8C_390, e8C_816, e8C_785, e8C_322, e8C_1618, e8C_320, e8C_1619]
def e8Kt_809 : Fin 10 → Fin 10 → ℕ := ![e8K_1606, e8K_1029, e8K_1331, e8K_390, e8K_816, e8K_785, e8K_322, e8K_1618, e8K_320, e8K_1619]
theorem e8ok_809 : CheckData e8C_809 e8K_809 e8P_809 e8G_809 e8Ct_809 e8Kt_809 e8Q_809 e8H_809 := by
  decide +kernel
theorem e8ca_809 : e8cert.CheckAt ⟨809, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_809
def e8Ct_810 : Fin 10 → Mat 10 := ![e8C_1576, e8C_1030, e8C_1620, e8C_902, e8C_814, e8C_786, e8C_805, e8C_1621, e8C_1619, e8C_320]
def e8Kt_810 : Fin 10 → Fin 10 → ℕ := ![e8K_1576, e8K_1030, e8K_1620, e8K_902, e8K_814, e8K_786, e8K_805, e8K_1621, e8K_1619, e8K_320]
theorem e8ok_810 : CheckData e8C_810 e8K_810 e8P_810 e8G_810 e8Ct_810 e8Kt_810 e8Q_810 e8H_810 := by
  decide +kernel
theorem e8ca_810 : e8cert.CheckAt ⟨810, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_810
def e8Ct_811 : Fin 10 → Mat 10 := ![e8C_1613, e8C_1031, e8C_1333, e8C_392, e8C_820, e8C_787, e8C_321, e8C_808, e8C_1622, e8C_1613]
def e8Kt_811 : Fin 10 → Fin 10 → ℕ := ![e8K_1613, e8K_1031, e8K_1333, e8K_392, e8K_820, e8K_787, e8K_321, e8K_808, e8K_1622, e8K_1613]
theorem e8ok_811 : CheckData e8C_811 e8K_811 e8P_811 e8G_811 e8Ct_811 e8Kt_811 e8Q_811 e8H_811 := by
  decide +kernel
theorem e8ca_811 : e8cert.CheckAt ⟨811, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_811
def e8Ct_812 : Fin 10 → Mat 10 := ![e8C_1614, e8C_1032, e8C_1334, e8C_393, e8C_327, e8C_788, e8C_1623, e8C_813, e8C_321, e8C_1614]
def e8Kt_812 : Fin 10 → Fin 10 → ℕ := ![e8K_1614, e8K_1032, e8K_1334, e8K_393, e8K_327, e8K_788, e8K_1623, e8K_813, e8K_321, e8K_1614]
theorem e8ok_812 : CheckData e8C_812 e8K_812 e8P_812 e8G_812 e8Ct_812 e8Kt_812 e8Q_812 e8H_812 := by
  decide +kernel
theorem e8ca_812 : e8cert.CheckAt ⟨812, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_812
def e8Ct_813 : Fin 10 → Mat 10 := ![e8C_1615, e8C_1033, e8C_1336, e8C_394, e8C_328, e8C_790, e8C_860, e8C_322, e8C_812, e8C_1615]
def e8Kt_813 : Fin 10 → Fin 10 → ℕ := ![e8K_1615, e8K_1033, e8K_1336, e8K_394, e8K_328, e8K_790, e8K_860, e8K_322, e8K_812, e8K_1615]
theorem e8ok_813 : CheckData e8C_813 e8K_813 e8P_813 e8G_813 e8Ct_813 e8Kt_813 e8Q_813 e8H_813 := by
  decide +kernel
theorem e8ca_813 : e8cert.CheckAt ⟨813, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_813
def e8Ct_814 : Fin 10 → Mat 10 := ![e8C_323, e8C_1034, e8C_1624, e8C_826, e8C_323, e8C_824, e8C_810, e8C_1602, e8C_1625, e8C_826]
def e8Kt_814 : Fin 10 → Fin 10 → ℕ := ![e8K_323, e8K_1034, e8K_1624, e8K_826, e8K_323, e8K_824, e8K_810, e8K_1602, e8K_1625, e8K_826]
theorem e8ok_814 : CheckData e8C_814 e8K_814 e8P_814 e8G_814 e8Ct_814 e8Kt_814 e8Q_814 e8H_814 := by
  decide +kernel
theorem e8ca_814 : e8cert.CheckAt ⟨814, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_814
def e8Ct_815 : Fin 10 → Mat 10 := ![e8C_1602, e8C_1035, e8C_1342, e8C_396, e8C_817, e8C_825, e8C_808, e8C_323, e8C_1626, e8C_1627]
def e8Kt_815 : Fin 10 → Fin 10 → ℕ := ![e8K_1602, e8K_1035, e8K_1342, e8K_396, e8K_817, e8K_825, e8K_808, e8K_323, e8K_1626, e8K_1627]
theorem e8ok_815 : CheckData e8C_815 e8K_815 e8P_815 e8G_815 e8Ct_815 e8Kt_815 e8Q_815 e8H_815 := by
  decide +kernel
theorem e8ca_815 : e8cert.CheckAt ⟨815, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_815
def e8Ct_816 : Fin 10 → Mat 10 := ![e8C_1625, e8C_1036, e8C_1343, e8C_397, e8C_325, e8C_826, e8C_809, e8C_1628, e8C_323, e8C_1625]
def e8Kt_816 : Fin 10 → Fin 10 → ℕ := ![e8K_1625, e8K_1036, e8K_1343, e8K_397, e8K_325, e8K_826, e8K_809, e8K_1628, e8K_323, e8K_1625]
theorem e8ok_816 : CheckData e8C_816 e8K_816 e8P_816 e8G_816 e8Ct_816 e8Kt_816 e8Q_816 e8H_816 := by
  decide +kernel
theorem e8ca_816 : e8cert.CheckAt ⟨816, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_816
def e8Ct_817 : Fin 10 → Mat 10 := ![e8C_1614, e8C_1037, e8C_1345, e8C_398, e8C_324, e8C_827, e8C_820, e8C_815, e8C_1629, e8C_1614]
def e8Kt_817 : Fin 10 → Fin 10 → ℕ := ![e8K_1614, e8K_1037, e8K_1345, e8K_398, e8K_324, e8K_827, e8K_820, e8K_815, e8K_1629, e8K_1614]
theorem e8ok_817 : CheckData e8C_817 e8K_817 e8P_817 e8G_817 e8Ct_817 e8Kt_817 e8Q_817 e8H_817 := by
  decide +kernel
theorem e8ca_817 : e8cert.CheckAt ⟨817, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_817
def e8Ct_818 : Fin 10 → Mat 10 := ![e8C_818, e8C_1038, e8C_1346, e8C_399, e8C_1630, e8C_828, e8C_821, e8C_819, e8C_324, e8C_818]
def e8Kt_818 : Fin 10 → Fin 10 → ℕ := ![e8K_818, e8K_1038, e8K_1346, e8K_399, e8K_1630, e8K_828, e8K_821, e8K_819, e8K_324, e8K_818]
theorem e8ok_818 : CheckData e8C_818 e8K_818 e8P_818 e8G_818 e8Ct_818 e8Kt_818 e8Q_818 e8H_818 := by
  decide +kernel
theorem e8ca_818 : e8cert.CheckAt ⟨818, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_818
def e8Ct_819 : Fin 10 → Mat 10 := ![e8C_819, e8C_1039, e8C_1347, e8C_400, e8C_861, e8C_829, e8C_823, e8C_325, e8C_818, e8C_819]
def e8Kt_819 : Fin 10 → Fin 10 → ℕ := ![e8K_819, e8K_1039, e8K_1347, e8K_400, e8K_861, e8K_829, e8K_823, e8K_325, e8K_818, e8K_819]
theorem e8ok_819 : CheckData e8C_819 e8K_819 e8P_819 e8G_819 e8Ct_819 e8Kt_819 e8Q_819 e8H_819 := by
  decide +kernel
theorem e8ca_819 : e8cert.CheckAt ⟨819, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_819
def e8Ct_820 : Fin 10 → Mat 10 := ![e8C_806, e8C_1040, e8C_1348, e8C_387, e8C_326, e8C_386, e8C_811, e8C_817, e8C_888, e8C_806]
def e8Kt_820 : Fin 10 → Fin 10 → ℕ := ![e8K_806, e8K_1040, e8K_1348, e8K_387, e8K_326, e8K_386, e8K_811, e8K_817, e8K_888, e8K_806]
theorem e8ok_820 : CheckData e8C_820 e8K_820 e8P_820 e8G_820 e8Ct_820 e8Kt_820 e8Q_820 e8H_820 := by
  decide +kernel
theorem e8ca_820 : e8cert.CheckAt ⟨820, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_820
def e8Ct_821 : Fin 10 → Mat 10 := ![e8C_821, e8C_1041, e8C_1349, e8C_401, e8C_1631, e8C_834, e8C_822, e8C_818, e8C_326, e8C_821]
def e8Kt_821 : Fin 10 → Fin 10 → ℕ := ![e8K_821, e8K_1041, e8K_1349, e8K_401, e8K_1631, e8K_834, e8K_822, e8K_818, e8K_326, e8K_821]
theorem e8ok_821 : CheckData e8C_821 e8K_821 e8P_821 e8G_821 e8Ct_821 e8Kt_821 e8Q_821 e8H_821 := by
  decide +kernel
theorem e8ca_821 : e8cert.CheckAt ⟨821, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_821
def e8Ct_822 : Fin 10 → Mat 10 := ![e8C_822, e8C_1042, e8C_1350, e8C_402, e8C_862, e8C_836, e8C_327, e8C_823, e8C_821, e8C_822]
def e8Kt_822 : Fin 10 → Fin 10 → ℕ := ![e8K_822, e8K_1042, e8K_1350, e8K_402, e8K_862, e8K_836, e8K_327, e8K_823, e8K_821, e8K_822]
theorem e8ok_822 : CheckData e8C_822 e8K_822 e8P_822 e8G_822 e8Ct_822 e8Kt_822 e8Q_822 e8H_822 := by
  decide +kernel
theorem e8ca_822 : e8cert.CheckAt ⟨822, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_822
def e8Ct_823 : Fin 10 → Mat 10 := ![e8C_823, e8C_1043, e8C_1351, e8C_358, e8C_347, e8C_350, e8C_328, e8C_819, e8C_822, e8C_823]
def e8Kt_823 : Fin 10 → Fin 10 → ℕ := ![e8K_823, e8K_1043, e8K_1351, e8K_358, e8K_347, e8K_350, e8K_328, e8K_819, e8K_822, e8K_823]
theorem e8ok_823 : CheckData e8C_823 e8K_823 e8P_823 e8G_823 e8Ct_823 e8Kt_823 e8Q_823 e8H_823 := by
  decide +kernel
theorem e8ca_823 : e8cert.CheckAt ⟨823, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_823
def e8Ct_824 : Fin 10 → Mat 10 := ![e8C_329, e8C_1044, e8C_1632, e8C_329, e8C_329, e8C_796, e8C_814, e8C_796, e8C_814, e8C_329]
def e8Kt_824 : Fin 10 → Fin 10 → ℕ := ![e8K_329, e8K_1044, e8K_1632, e8K_329, e8K_329, e8K_796, e8K_814, e8K_796, e8K_814, e8K_329]
theorem e8ok_824 : CheckData e8C_824 e8K_824 e8P_824 e8G_824 e8Ct_824 e8Kt_824 e8Q_824 e8H_824 := by
  decide +kernel
theorem e8ca_824 : e8cert.CheckAt ⟨824, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_824
def e8Ct_825 : Fin 10 → Mat 10 := ![e8C_796, e8C_1045, e8C_1353, e8C_378, e8C_827, e8C_794, e8C_815, e8C_329, e8C_883, e8C_1572]
def e8Kt_825 : Fin 10 → Fin 10 → ℕ := ![e8K_796, e8K_1045, e8K_1353, e8K_378, e8K_827, e8K_794, e8K_815, e8K_329, e8K_883, e8K_1572]
theorem e8ok_825 : CheckData e8C_825 e8K_825 e8P_825 e8G_825 e8Ct_825 e8Kt_825 e8Q_825 e8H_825 := by
  decide +kernel
theorem e8ca_825 : e8cert.CheckAt ⟨825, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_825
def e8Ct_826 : Fin 10 → Mat 10 := ![e8C_814, e8C_1046, e8C_1354, e8C_395, e8C_331, e8C_795, e8C_816, e8C_902, e8C_329, e8C_814]
def e8Kt_826 : Fin 10 → Fin 10 → ℕ := ![e8K_814, e8K_1046, e8K_1354, e8K_395, e8K_331, e8K_795, e8K_816, e8K_902, e8K_329, e8K_814]
theorem e8ok_826 : CheckData e8C_826 e8K_826 e8P_826 e8G_826 e8Ct_826 e8Kt_826 e8Q_826 e8H_826 := by
  decide +kernel
theorem e8ca_826 : e8cert.CheckAt ⟨826, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_826
def e8Ct_827 : Fin 10 → Mat 10 := ![e8C_1615, e8C_1047, e8C_1356, e8C_403, e8C_330, e8C_830, e8C_817, e8C_825, e8C_1633, e8C_1615]
def e8Kt_827 : Fin 10 → Fin 10 → ℕ := ![e8K_1615, e8K_1047, e8K_1356, e8K_403, e8K_330, e8K_830, e8K_817, e8K_825, e8K_1633, e8K_1615]
theorem e8ok_827 : CheckData e8C_827 e8K_827 e8P_827 e8G_827 e8Ct_827 e8Kt_827 e8Q_827 e8H_827 := by
  decide +kernel
theorem e8ca_827 : e8cert.CheckAt ⟨827, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_827
def e8Ct_828 : Fin 10 → Mat 10 := ![e8C_828, e8C_1048, e8C_1357, e8C_404, e8C_1634, e8C_831, e8C_818, e8C_829, e8C_330, e8C_828]
def e8Kt_828 : Fin 10 → Fin 10 → ℕ := ![e8K_828, e8K_1048, e8K_1357, e8K_404, e8K_1634, e8K_831, e8K_818, e8K_829, e8K_330, e8K_828]
theorem e8ok_828 : CheckData e8C_828 e8K_828 e8P_828 e8G_828 e8Ct_828 e8Kt_828 e8Q_828 e8H_828 := by
  decide +kernel
theorem e8ca_828 : e8cert.CheckAt ⟨828, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_828
def e8Ct_829 : Fin 10 → Mat 10 := ![e8C_829, e8C_1049, e8C_1358, e8C_405, e8C_863, e8C_833, e8C_819, e8C_331, e8C_828, e8C_829]
def e8Kt_829 : Fin 10 → Fin 10 → ℕ := ![e8K_829, e8K_1049, e8K_1358, e8K_405, e8K_863, e8K_833, e8K_819, e8K_331, e8K_828, e8K_829]
theorem e8ok_829 : CheckData e8C_829 e8K_829 e8P_829 e8G_829 e8Ct_829 e8Kt_829 e8Q_829 e8H_829 := by
  decide +kernel
theorem e8ca_829 : e8cert.CheckAt ⟨829, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_829
def e8Ct_830 : Fin 10 → Mat 10 := ![e8C_807, e8C_1050, e8C_1359, e8C_388, e8C_332, e8C_797, e8C_386, e8C_827, e8C_891, e8C_807]
def e8Kt_830 : Fin 10 → Fin 10 → ℕ := ![e8K_807, e8K_1050, e8K_1359, e8K_388, e8K_332, e8K_797, e8K_386, e8K_827, e8K_891, e8K_807]
theorem e8ok_830 : CheckData e8C_830 e8K_830 e8P_830 e8G_830 e8Ct_830 e8Kt_830 e8Q_830 e8H_830 := by
  decide +kernel
theorem e8ca_830 : e8cert.CheckAt ⟨830, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_830
def e8Ct_831 : Fin 10 → Mat 10 := ![e8C_831, e8C_1051, e8C_1360, e8C_406, e8C_1635, e8C_832, e8C_834, e8C_828, e8C_332, e8C_831]
def e8Kt_831 : Fin 10 → Fin 10 → ℕ := ![e8K_831, e8K_1051, e8K_1360, e8K_406, e8K_1635, e8K_832, e8K_834, e8K_828, e8K_332, e8K_831]
theorem e8ok_831 : CheckData e8C_831 e8K_831 e8P_831 e8G_831 e8Ct_831 e8Kt_831 e8Q_831 e8H_831 := by
  decide +kernel
theorem e8ca_831 : e8cert.CheckAt ⟨831, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_831
def e8Ct_832 : Fin 10 → Mat 10 := ![e8C_832, e8C_1052, e8C_1361, e8C_407, e8C_864, e8C_333, e8C_835, e8C_833, e8C_831, e8C_832]
def e8Kt_832 : Fin 10 → Fin 10 → ℕ := ![e8K_832, e8K_1052, e8K_1361, e8K_407, e8K_864, e8K_333, e8K_835, e8K_833, e8K_831, e8K_832]
theorem e8ok_832 : CheckData e8C_832 e8K_832 e8P_832 e8G_832 e8Ct_832 e8Kt_832 e8Q_832 e8H_832 := by
  decide +kernel
theorem e8ca_832 : e8cert.CheckAt ⟨832, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_832
def e8Ct_833 : Fin 10 → Mat 10 := ![e8C_833, e8C_1053, e8C_1362, e8C_361, e8C_348, e8C_334, e8C_350, e8C_829, e8C_832, e8C_833]
def e8Kt_833 : Fin 10 → Fin 10 → ℕ := ![e8K_833, e8K_1053, e8K_1362, e8K_361, e8K_348, e8K_334, e8K_350, e8K_829, e8K_832, e8K_833]
theorem e8ok_833 : CheckData e8C_833 e8K_833 e8P_833 e8G_833 e8Ct_833 e8Kt_833 e8Q_833 e8H_833 := by
  decide +kernel
theorem e8ca_833 : e8cert.CheckAt ⟨833, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_833
def e8Ct_834 : Fin 10 → Mat 10 := ![e8C_834, e8C_1054, e8C_1363, e8C_408, e8C_894, e8C_835, e8C_821, e8C_831, e8C_335, e8C_834]
def e8Kt_834 : Fin 10 → Fin 10 → ℕ := ![e8K_834, e8K_1054, e8K_1363, e8K_408, e8K_894, e8K_835, e8K_821, e8K_831, e8K_335, e8K_834]
theorem e8ok_834 : CheckData e8C_834 e8K_834 e8P_834 e8G_834 e8Ct_834 e8Kt_834 e8Q_834 e8H_834 := by
  decide +kernel
theorem e8ca_834 : e8cert.CheckAt ⟨834, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_834
def e8Ct_835 : Fin 10 → Mat 10 := ![e8C_835, e8C_1055, e8C_1364, e8C_409, e8C_865, e8C_336, e8C_836, e8C_832, e8C_834, e8C_835]
def e8Kt_835 : Fin 10 → Fin 10 → ℕ := ![e8K_835, e8K_1055, e8K_1364, e8K_409, e8K_865, e8K_336, e8K_836, e8K_832, e8K_834, e8K_835]
theorem e8ok_835 : CheckData e8C_835 e8K_835 e8P_835 e8G_835 e8Ct_835 e8Kt_835 e8Q_835 e8H_835 := by
  decide +kernel
theorem e8ca_835 : e8cert.CheckAt ⟨835, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_835
def e8Ct_836 : Fin 10 → Mat 10 := ![e8C_836, e8C_1056, e8C_1365, e8C_363, e8C_349, e8C_337, e8C_822, e8C_350, e8C_835, e8C_836]
def e8Kt_836 : Fin 10 → Fin 10 → ℕ := ![e8K_836, e8K_1056, e8K_1365, e8K_363, e8K_349, e8K_337, e8K_822, e8K_350, e8K_835, e8K_836]
theorem e8ok_836 : CheckData e8C_836 e8K_836 e8P_836 e8G_836 e8Ct_836 e8Kt_836 e8Q_836 e8H_836 := by
  decide +kernel
theorem e8ca_836 : e8cert.CheckAt ⟨836, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_836
def e8Ct_837 : Fin 10 → Mat 10 := ![e8C_1486, e8C_340, e8C_490, e8C_339, e8C_1487, e8C_1636, e8C_1637, e8C_1638, e8C_1639, e8C_1640]
def e8Kt_837 : Fin 10 → Fin 10 → ℕ := ![e8K_1486, e8K_340, e8K_490, e8K_339, e8K_1487, e8K_1636, e8K_1637, e8K_1638, e8K_1639, e8K_1640]
theorem e8ok_837 : CheckData e8C_837 e8K_837 e8P_837 e8G_837 e8Ct_837 e8Kt_837 e8Q_837 e8H_837 := by
  decide +kernel
theorem e8ca_837 : e8cert.CheckAt ⟨837, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_837
def e8Ct_838 : Fin 10 → Mat 10 := ![e8C_724, e8C_341, e8C_491, e8C_1636, e8C_1489, e8C_339, e8C_1641, e8C_1642, e8C_1643, e8C_1206]
def e8Kt_838 : Fin 10 → Fin 10 → ℕ := ![e8K_724, e8K_341, e8K_491, e8K_1636, e8K_1489, e8K_339, e8K_1641, e8K_1642, e8K_1643, e8K_1206]
theorem e8ok_838 : CheckData e8C_838 e8K_838 e8P_838 e8G_838 e8Ct_838 e8Kt_838 e8Q_838 e8H_838 := by
  decide +kernel
theorem e8ca_838 : e8cert.CheckAt ⟨838, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_838
def e8Ct_839 : Fin 10 → Mat 10 := ![e8C_707, e8C_342, e8C_492, e8C_1637, e8C_707, e8C_1644, e8C_339, e8C_1645, e8C_1646, e8C_1226]
def e8Kt_839 : Fin 10 → Fin 10 → ℕ := ![e8K_707, e8K_342, e8K_492, e8K_1637, e8K_707, e8K_1644, e8K_339, e8K_1645, e8K_1646, e8K_1226]
theorem e8ok_839 : CheckData e8C_839 e8K_839 e8P_839 e8G_839 e8Ct_839 e8Kt_839 e8Q_839 e8H_839 := by
  decide +kernel
theorem e8ca_839 : e8cert.CheckAt ⟨839, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_839
def e8Ct_840 : Fin 10 → Mat 10 := ![e8C_715, e8C_343, e8C_493, e8C_1638, e8C_715, e8C_1642, e8C_1647, e8C_339, e8C_1648, e8C_1236]
def e8Kt_840 : Fin 10 → Fin 10 → ℕ := ![e8K_715, e8K_343, e8K_493, e8K_1638, e8K_715, e8K_1642, e8K_1647, e8K_339, e8K_1648, e8K_1236]
theorem e8ok_840 : CheckData e8C_840 e8K_840 e8P_840 e8G_840 e8Ct_840 e8Kt_840 e8Q_840 e8H_840 := by
  decide +kernel
theorem e8ca_840 : e8cert.CheckAt ⟨840, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_840
def e8Ct_841 : Fin 10 → Mat 10 := ![e8C_720, e8C_344, e8C_494, e8C_1639, e8C_720, e8C_1643, e8C_1646, e8C_1649, e8C_339, e8C_1239]
def e8Kt_841 : Fin 10 → Fin 10 → ℕ := ![e8K_720, e8K_344, e8K_494, e8K_1639, e8K_720, e8K_1643, e8K_1646, e8K_1649, e8K_339, e8K_1239]
theorem e8ok_841 : CheckData e8C_841 e8K_841 e8P_841 e8G_841 e8Ct_841 e8Kt_841 e8Q_841 e8H_841 := by
  decide +kernel
theorem e8ca_841 : e8cert.CheckAt ⟨841, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_841
def e8Ct_842 : Fin 10 → Mat 10 := ![e8C_842, e8C_345, e8C_495, e8C_1640, e8C_842, e8C_615, e8C_1226, e8C_1236, e8C_1239, e8C_339]
def e8Kt_842 : Fin 10 → Fin 10 → ℕ := ![e8K_842, e8K_345, e8K_495, e8K_1640, e8K_842, e8K_615, e8K_1226, e8K_1236, e8K_1239, e8K_339]
theorem e8ok_842 : CheckData e8C_842 e8K_842 e8P_842 e8G_842 e8Ct_842 e8Kt_842 e8Q_842 e8H_842 := by
  decide +kernel
theorem e8ca_842 : e8cert.CheckAt ⟨842, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_842
def e8Ct_843 : Fin 10 → Mat 10 := ![e8C_1367, e8C_1636, e8C_346, e8C_341, e8C_1650, e8C_340, e8C_1651, e8C_1652, e8C_1653, e8C_1315]
def e8Kt_843 : Fin 10 → Fin 10 → ℕ := ![e8K_1367, e8K_1636, e8K_346, e8K_341, e8K_1650, e8K_340, e8K_1651, e8K_1652, e8K_1653, e8K_1315]
theorem e8ok_843 : CheckData e8C_843 e8K_843 e8P_843 e8G_843 e8Ct_843 e8Kt_843 e8Q_843 e8H_843 := by
  decide +kernel
theorem e8ca_843 : e8cert.CheckAt ⟨843, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_843
def e8Ct_844 : Fin 10 → Mat 10 := ![e8C_1368, e8C_1637, e8C_347, e8C_342, e8C_1456, e8C_1654, e8C_340, e8C_1655, e8C_1656, e8C_1351]
def e8Kt_844 : Fin 10 → Fin 10 → ℕ := ![e8K_1368, e8K_1637, e8K_347, e8K_342, e8K_1456, e8K_1654, e8K_340, e8K_1655, e8K_1656, e8K_1351]
theorem e8ok_844 : CheckData e8C_844 e8K_844 e8P_844 e8G_844 e8Ct_844 e8Kt_844 e8Q_844 e8H_844 := by
  decide +kernel
theorem e8ca_844 : e8cert.CheckAt ⟨844, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_844
def e8Ct_845 : Fin 10 → Mat 10 := ![e8C_1369, e8C_1638, e8C_348, e8C_343, e8C_1472, e8C_1652, e8C_1657, e8C_340, e8C_1658, e8C_1362]
def e8Kt_845 : Fin 10 → Fin 10 → ℕ := ![e8K_1369, e8K_1638, e8K_348, e8K_343, e8K_1472, e8K_1652, e8K_1657, e8K_340, e8K_1658, e8K_1362]
theorem e8ok_845 : CheckData e8C_845 e8K_845 e8P_845 e8G_845 e8Ct_845 e8Kt_845 e8Q_845 e8H_845 := by
  decide +kernel
theorem e8ca_845 : e8cert.CheckAt ⟨845, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_845
def e8Ct_846 : Fin 10 → Mat 10 := ![e8C_1370, e8C_1639, e8C_349, e8C_344, e8C_1482, e8C_1653, e8C_1656, e8C_1659, e8C_340, e8C_1365]
def e8Kt_846 : Fin 10 → Fin 10 → ℕ := ![e8K_1370, e8K_1639, e8K_349, e8K_344, e8K_1482, e8K_1653, e8K_1656, e8K_1659, e8K_340, e8K_1365]
theorem e8ok_846 : CheckData e8C_846 e8K_846 e8P_846 e8G_846 e8Ct_846 e8Kt_846 e8Q_846 e8H_846 := by
  decide +kernel
theorem e8ca_846 : e8cert.CheckAt ⟨846, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_846
def e8Ct_847 : Fin 10 → Mat 10 := ![e8C_1660, e8C_1640, e8C_350, e8C_345, e8C_1660, e8C_671, e8C_1351, e8C_1362, e8C_1365, e8C_340]
def e8Kt_847 : Fin 10 → Fin 10 → ℕ := ![e8K_1660, e8K_1640, e8K_350, e8K_345, e8K_1660, e8K_671, e8K_1351, e8K_1362, e8K_1365, e8K_340]
theorem e8ok_847 : CheckData e8C_847 e8K_847 e8P_847 e8G_847 e8Ct_847 e8Kt_847 e8Q_847 e8H_847 := by
  decide +kernel
theorem e8ca_847 : e8cert.CheckAt ⟨847, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_847
def e8Ct_848 : Fin 10 → Mat 10 := ![e8C_678, e8C_1641, e8C_351, e8C_1651, e8C_1496, e8C_851, e8C_341, e8C_1412, e8C_1419, e8C_694]
def e8Kt_848 : Fin 10 → Fin 10 → ℕ := ![e8K_678, e8K_1641, e8K_351, e8K_1651, e8K_1496, e8K_851, e8K_341, e8K_1412, e8K_1419, e8K_694]
theorem e8ok_848 : CheckData e8C_848 e8K_848 e8P_848 e8G_848 e8Ct_848 e8Kt_848 e8Q_848 e8H_848 := by
  decide +kernel
theorem e8ca_848 : e8cert.CheckAt ⟨848, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_848
def e8Ct_849 : Fin 10 → Mat 10 := ![e8C_679, e8C_1642, e8C_352, e8C_1652, e8C_1474, e8C_343, e8C_1437, e8C_341, e8C_1444, e8C_705]
def e8Kt_849 : Fin 10 → Fin 10 → ℕ := ![e8K_679, e8K_1642, e8K_352, e8K_1652, e8K_1474, e8K_343, e8K_1437, e8K_341, e8K_1444, e8K_705]
theorem e8ok_849 : CheckData e8C_849 e8K_849 e8P_849 e8G_849 e8Ct_849 e8Kt_849 e8Q_849 e8H_849 := by
  decide +kernel
theorem e8ca_849 : e8cert.CheckAt ⟨849, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_849

theorem e8chunk16 : ∀ (i : ℕ) (h : i < 5739), 800 ≤ i → i < 850 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_800, e8ca_801, e8ca_802, e8ca_803, e8ca_804, e8ca_805, e8ca_806, e8ca_807, e8ca_808, e8ca_809, e8ca_810, e8ca_811, e8ca_812, e8ca_813, e8ca_814, e8ca_815, e8ca_816, e8ca_817, e8ca_818, e8ca_819, e8ca_820, e8ca_821, e8ca_822, e8ca_823, e8ca_824, e8ca_825, e8ca_826, e8ca_827, e8ca_828, e8ca_829, e8ca_830, e8ca_831, e8ca_832, e8ca_833, e8ca_834, e8ca_835, e8ca_836, e8ca_837, e8ca_838, e8ca_839, e8ca_840, e8ca_841, e8ca_842, e8ca_843, e8ca_844, e8ca_845, e8ca_846, e8ca_847, e8ca_848, e8ca_849]

end QuiverMutation.COQ3
