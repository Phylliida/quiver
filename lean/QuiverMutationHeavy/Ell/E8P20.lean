import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 1000–1049 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_1000 : Fin 10 → Mat 10 := ![e8C_466, e8C_780, e8C_1807, e8C_1076, e8C_466, e8C_1823, e8C_459, e8C_1827, e8C_457, e8C_1076]
def e8Kt_1000 : Fin 10 → Fin 10 → ℕ := ![e8K_466, e8K_780, e8K_1807, e8K_1076, e8K_466, e8K_1823, e8K_459, e8K_1827, e8K_457, e8K_1076]
theorem e8ok_1000 : CheckData e8C_1000 e8K_1000 e8P_1000 e8G_1000 e8Ct_1000 e8Kt_1000 e8Q_1000 e8H_1000 := by
  decide +kernel
theorem e8ca_1000 : e8cert.CheckAt ⟨1000, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1000
def e8Ct_1001 : Fin 10 → Mat 10 := ![e8C_467, e8C_781, e8C_1808, e8C_1077, e8C_467, e8C_1828, e8C_458, e8C_999, e8C_1829, e8C_1077]
def e8Kt_1001 : Fin 10 → Fin 10 → ℕ := ![e8K_467, e8K_781, e8K_1808, e8K_1077, e8K_467, e8K_1828, e8K_458, e8K_999, e8K_1829, e8K_1077]
theorem e8ok_1001 : CheckData e8C_1001 e8K_1001 e8P_1001 e8G_1001 e8Ct_1001 e8Kt_1001 e8Q_1001 e8H_1001 := by
  decide +kernel
theorem e8ca_1001 : e8cert.CheckAt ⟨1001, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1001
def e8Ct_1002 : Fin 10 → Mat 10 := ![e8C_468, e8C_782, e8C_1809, e8C_1078, e8C_468, e8C_1815, e8C_1830, e8C_1003, e8C_458, e8C_1078]
def e8Kt_1002 : Fin 10 → Fin 10 → ℕ := ![e8K_468, e8K_782, e8K_1809, e8K_1078, e8K_468, e8K_1815, e8K_1830, e8K_1003, e8K_458, e8K_1078]
theorem e8ok_1002 : CheckData e8C_1002 e8K_1002 e8P_1002 e8G_1002 e8Ct_1002 e8Kt_1002 e8Q_1002 e8H_1002 := by
  decide +kernel
theorem e8ca_1002 : e8cert.CheckAt ⟨1002, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1002
def e8Ct_1003 : Fin 10 → Mat 10 := ![e8C_469, e8C_783, e8C_1810, e8C_1079, e8C_469, e8C_1817, e8C_1820, e8C_459, e8C_1002, e8C_1079]
def e8Kt_1003 : Fin 10 → Fin 10 → ℕ := ![e8K_469, e8K_783, e8K_1810, e8K_1079, e8K_469, e8K_1817, e8K_1820, e8K_459, e8K_1002, e8K_1079]
theorem e8ok_1003 : CheckData e8C_1003 e8K_1003 e8P_1003 e8G_1003 e8Ct_1003 e8Kt_1003 e8Q_1003 e8H_1003 := by
  decide +kernel
theorem e8ca_1003 : e8cert.CheckAt ⟨1003, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1003
def e8Ct_1004 : Fin 10 → Mat 10 := ![e8C_1811, e8C_784, e8C_1690, e8C_514, e8C_1028, e8C_1014, e8C_1007, e8C_460, e8C_1831, e8C_1832]
def e8Kt_1004 : Fin 10 → Fin 10 → ℕ := ![e8K_1811, e8K_784, e8K_1690, e8K_514, e8K_1028, e8K_1014, e8K_1007, e8K_460, e8K_1831, e8K_1832]
theorem e8ok_1004 : CheckData e8C_1004 e8K_1004 e8P_1004 e8G_1004 e8Ct_1004 e8Kt_1004 e8Q_1004 e8H_1004 := by
  decide +kernel
theorem e8ca_1004 : e8cert.CheckAt ⟨1004, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1004
def e8Ct_1005 : Fin 10 → Mat 10 := ![e8C_1812, e8C_785, e8C_1691, e8C_515, e8C_1029, e8C_1015, e8C_462, e8C_1833, e8C_460, e8C_1834]
def e8Kt_1005 : Fin 10 → Fin 10 → ℕ := ![e8K_1812, e8K_785, e8K_1691, e8K_515, e8K_1029, e8K_1015, e8K_462, e8K_1833, e8K_460, e8K_1834]
theorem e8ok_1005 : CheckData e8C_1005 e8K_1005 e8P_1005 e8G_1005 e8Ct_1005 e8Kt_1005 e8Q_1005 e8H_1005 := by
  decide +kernel
theorem e8ca_1005 : e8cert.CheckAt ⟨1005, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1005
def e8Ct_1006 : Fin 10 → Mat 10 := ![e8C_1813, e8C_786, e8C_1835, e8C_1097, e8C_1030, e8C_1016, e8C_1013, e8C_1836, e8C_1834, e8C_460]
def e8Kt_1006 : Fin 10 → Fin 10 → ℕ := ![e8K_1813, e8K_786, e8K_1835, e8K_1097, e8K_1030, e8K_1016, e8K_1013, e8K_1836, e8K_1834, e8K_460]
theorem e8ok_1006 : CheckData e8C_1006 e8K_1006 e8P_1006 e8G_1006 e8Ct_1006 e8Kt_1006 e8Q_1006 e8H_1006 := by
  decide +kernel
theorem e8ca_1006 : e8cert.CheckAt ⟨1006, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1006
def e8Ct_1007 : Fin 10 → Mat 10 := ![e8C_1814, e8C_787, e8C_1693, e8C_517, e8C_1031, e8C_1020, e8C_461, e8C_1004, e8C_1837, e8C_1838]
def e8Kt_1007 : Fin 10 → Fin 10 → ℕ := ![e8K_1814, e8K_787, e8K_1693, e8K_517, e8K_1031, e8K_1020, e8K_461, e8K_1004, e8K_1837, e8K_1838]
theorem e8ok_1007 : CheckData e8C_1007 e8K_1007 e8P_1007 e8G_1007 e8Ct_1007 e8Kt_1007 e8Q_1007 e8H_1007 := by
  decide +kernel
theorem e8ca_1007 : e8cert.CheckAt ⟨1007, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1007
def e8Ct_1008 : Fin 10 → Mat 10 := ![e8C_1815, e8C_788, e8C_1694, e8C_518, e8C_1032, e8C_468, e8C_1839, e8C_1010, e8C_461, e8C_1840]
def e8Kt_1008 : Fin 10 → Fin 10 → ℕ := ![e8K_1815, e8K_788, e8K_1694, e8K_518, e8K_1032, e8K_468, e8K_1839, e8K_1010, e8K_461, e8K_1840]
theorem e8ok_1008 : CheckData e8C_1008 e8K_1008 e8P_1008 e8G_1008 e8Ct_1008 e8Kt_1008 e8Q_1008 e8H_1008 := by
  decide +kernel
theorem e8ca_1008 : e8cert.CheckAt ⟨1008, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1008
def e8Ct_1009 : Fin 10 → Mat 10 := ![e8C_1816, e8C_789, e8C_1841, e8C_1102, e8C_1026, e8C_995, e8C_1842, e8C_463, e8C_1840, e8C_461]
def e8Kt_1009 : Fin 10 → Fin 10 → ℕ := ![e8K_1816, e8K_789, e8K_1841, e8K_1102, e8K_1026, e8K_995, e8K_1842, e8K_463, e8K_1840, e8K_461]
theorem e8ok_1009 : CheckData e8C_1009 e8K_1009 e8P_1009 e8G_1009 e8Ct_1009 e8Kt_1009 e8Q_1009 e8H_1009 := by
  decide +kernel
theorem e8ca_1009 : e8cert.CheckAt ⟨1009, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1009
def e8Ct_1010 : Fin 10 → Mat 10 := ![e8C_1817, e8C_790, e8C_1696, e8C_520, e8C_1033, e8C_469, e8C_1071, e8C_462, e8C_1008, e8C_1843]
def e8Kt_1010 : Fin 10 → Fin 10 → ℕ := ![e8K_1817, e8K_790, e8K_1696, e8K_520, e8K_1033, e8K_469, e8K_1071, e8K_462, e8K_1008, e8K_1843]
theorem e8ok_1010 : CheckData e8C_1010 e8K_1010 e8P_1010 e8G_1010 e8Ct_1010 e8Kt_1010 e8Q_1010 e8H_1010 := by
  decide +kernel
theorem e8ca_1010 : e8cert.CheckAt ⟨1010, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1010
def e8Ct_1011 : Fin 10 → Mat 10 := ![e8C_1818, e8C_791, e8C_1844, e8C_1105, e8C_1027, e8C_996, e8C_1845, e8C_1843, e8C_463, e8C_462]
def e8Kt_1011 : Fin 10 → Fin 10 → ℕ := ![e8K_1818, e8K_791, e8K_1844, e8K_1105, e8K_1027, e8K_996, e8K_1845, e8K_1843, e8K_463, e8K_462]
theorem e8ok_1011 : CheckData e8C_1011 e8K_1011 e8P_1011 e8G_1011 e8Ct_1011 e8Kt_1011 e8Q_1011 e8H_1011 := by
  decide +kernel
theorem e8ca_1011 : e8cert.CheckAt ⟨1011, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1011
def e8Ct_1012 : Fin 10 → Mat 10 := ![e8C_1846, e8C_1595, e8C_463, e8C_1773, e8C_1024, e8C_1718, e8C_1847, e8C_1841, e8C_1844, e8C_911]
def e8Kt_1012 : Fin 10 → Fin 10 → ℕ := ![e8K_1846, e8K_1595, e8K_463, e8K_1773, e8K_1024, e8K_1718, e8K_1847, e8K_1841, e8K_1844, e8K_911]
theorem e8ok_1012 : CheckData e8C_1012 e8K_1012 e8P_1012 e8G_1012 e8Ct_1012 e8Kt_1012 e8Q_1012 e8H_1012 := by
  decide +kernel
theorem e8ca_1012 : e8cert.CheckAt ⟨1012, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1012
def e8Ct_1013 : Fin 10 → Mat 10 := ![e8C_1821, e8C_793, e8C_1847, e8C_1848, e8C_1025, e8C_994, e8C_463, e8C_1849, e8C_1845, e8C_1006]
def e8Kt_1013 : Fin 10 → Fin 10 → ℕ := ![e8K_1821, e8K_793, e8K_1847, e8K_1848, e8K_1025, e8K_994, e8K_463, e8K_1849, e8K_1845, e8K_1006]
theorem e8ok_1013 : CheckData e8C_1013 e8K_1013 e8P_1013 e8G_1013 e8Ct_1013 e8Kt_1013 e8Q_1013 e8H_1013 := by
  decide +kernel
theorem e8ca_1013 : e8cert.CheckAt ⟨1013, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1013
def e8Ct_1014 : Fin 10 → Mat 10 := ![e8C_1822, e8C_794, e8C_1700, e8C_526, e8C_1045, e8C_1017, e8C_1004, e8C_464, e8C_1850, e8C_1851]
def e8Kt_1014 : Fin 10 → Fin 10 → ℕ := ![e8K_1822, e8K_794, e8K_1700, e8K_526, e8K_1045, e8K_1017, e8K_1004, e8K_464, e8K_1850, e8K_1851]
theorem e8ok_1014 : CheckData e8C_1014 e8K_1014 e8P_1014 e8G_1014 e8Ct_1014 e8Kt_1014 e8Q_1014 e8H_1014 := by
  decide +kernel
theorem e8ca_1014 : e8cert.CheckAt ⟨1014, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1014
def e8Ct_1015 : Fin 10 → Mat 10 := ![e8C_1823, e8C_795, e8C_1701, e8C_527, e8C_1046, e8C_466, e8C_1005, e8C_1852, e8C_464, e8C_1853]
def e8Kt_1015 : Fin 10 → Fin 10 → ℕ := ![e8K_1823, e8K_795, e8K_1701, e8K_527, e8K_1046, e8K_466, e8K_1005, e8K_1852, e8K_464, e8K_1853]
theorem e8ok_1015 : CheckData e8C_1015 e8K_1015 e8P_1015 e8G_1015 e8Ct_1015 e8Kt_1015 e8Q_1015 e8H_1015 := by
  decide +kernel
theorem e8ca_1015 : e8cert.CheckAt ⟨1015, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1015
def e8Ct_1016 : Fin 10 → Mat 10 := ![e8C_1824, e8C_796, e8C_1854, e8C_1045, e8C_1044, e8C_998, e8C_1006, e8C_1855, e8C_1853, e8C_464]
def e8Kt_1016 : Fin 10 → Fin 10 → ℕ := ![e8K_1824, e8K_796, e8K_1854, e8K_1045, e8K_1044, e8K_998, e8K_1006, e8K_1855, e8K_1853, e8K_464]
theorem e8ok_1016 : CheckData e8C_1016 e8K_1016 e8P_1016 e8G_1016 e8Ct_1016 e8Kt_1016 e8Q_1016 e8H_1016 := by
  decide +kernel
theorem e8ca_1016 : e8cert.CheckAt ⟨1016, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1016
def e8Ct_1017 : Fin 10 → Mat 10 := ![e8C_1825, e8C_797, e8C_1703, e8C_529, e8C_1050, e8C_465, e8C_1020, e8C_1014, e8C_1856, e8C_1857]
def e8Kt_1017 : Fin 10 → Fin 10 → ℕ := ![e8K_1825, e8K_797, e8K_1703, e8K_529, e8K_1050, e8K_465, e8K_1020, e8K_1014, e8K_1856, e8K_1857]
theorem e8ok_1017 : CheckData e8C_1017 e8K_1017 e8P_1017 e8G_1017 e8Ct_1017 e8Kt_1017 e8Q_1017 e8H_1017 := by
  decide +kernel
theorem e8ca_1017 : e8cert.CheckAt ⟨1017, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1017
def e8Ct_1018 : Fin 10 → Mat 10 := ![e8C_1826, e8C_798, e8C_1704, e8C_530, e8C_484, e8C_1858, e8C_1021, e8C_1019, e8C_465, e8C_1826]
def e8Kt_1018 : Fin 10 → Fin 10 → ℕ := ![e8K_1826, e8K_798, e8K_1704, e8K_530, e8K_484, e8K_1858, e8K_1021, e8K_1019, e8K_465, e8K_1826]
theorem e8ok_1018 : CheckData e8C_1018 e8K_1018 e8P_1018 e8G_1018 e8Ct_1018 e8Kt_1018 e8Q_1018 e8H_1018 := by
  decide +kernel
theorem e8ca_1018 : e8cert.CheckAt ⟨1018, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1018
def e8Ct_1019 : Fin 10 → Mat 10 := ![e8C_1827, e8C_799, e8C_1706, e8C_531, e8C_485, e8C_1072, e8C_1023, e8C_466, e8C_1018, e8C_1827]
def e8Kt_1019 : Fin 10 → Fin 10 → ℕ := ![e8K_1827, e8K_799, e8K_1706, e8K_531, e8K_485, e8K_1072, e8K_1023, e8K_466, e8K_1018, e8K_1827]
theorem e8ok_1019 : CheckData e8C_1019 e8K_1019 e8P_1019 e8G_1019 e8Ct_1019 e8Kt_1019 e8Q_1019 e8H_1019 := by
  decide +kernel
theorem e8ca_1019 : e8cert.CheckAt ⟨1019, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1019
def e8Ct_1020 : Fin 10 → Mat 10 := ![e8C_1828, e8C_800, e8C_1709, e8C_532, e8C_536, e8C_467, e8C_1007, e8C_1017, e8C_1111, e8C_1025]
def e8Kt_1020 : Fin 10 → Fin 10 → ℕ := ![e8K_1828, e8K_800, e8K_1709, e8K_532, e8K_536, e8K_467, e8K_1007, e8K_1017, e8K_1111, e8K_1025]
theorem e8ok_1020 : CheckData e8C_1020 e8K_1020 e8P_1020 e8G_1020 e8Ct_1020 e8Kt_1020 e8Q_1020 e8H_1020 := by
  decide +kernel
theorem e8ca_1020 : e8cert.CheckAt ⟨1020, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1020
def e8Ct_1021 : Fin 10 → Mat 10 := ![e8C_1829, e8C_801, e8C_1710, e8C_533, e8C_487, e8C_1859, e8C_1022, e8C_1018, e8C_467, e8C_1829]
def e8Kt_1021 : Fin 10 → Fin 10 → ℕ := ![e8K_1829, e8K_801, e8K_1710, e8K_533, e8K_487, e8K_1859, e8K_1022, e8K_1018, e8K_467, e8K_1829]
theorem e8ok_1021 : CheckData e8C_1021 e8K_1021 e8P_1021 e8G_1021 e8Ct_1021 e8Kt_1021 e8Q_1021 e8H_1021 := by
  decide +kernel
theorem e8ca_1021 : e8cert.CheckAt ⟨1021, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1021
def e8Ct_1022 : Fin 10 → Mat 10 := ![e8C_1830, e8C_802, e8C_1712, e8C_534, e8C_488, e8C_1073, e8C_468, e8C_1023, e8C_1021, e8C_1830]
def e8Kt_1022 : Fin 10 → Fin 10 → ℕ := ![e8K_1830, e8K_802, e8K_1712, e8K_534, e8K_488, e8K_1073, e8K_468, e8K_1023, e8K_1021, e8K_1830]
theorem e8ok_1022 : CheckData e8C_1022 e8K_1022 e8P_1022 e8G_1022 e8Ct_1022 e8Kt_1022 e8Q_1022 e8H_1022 := by
  decide +kernel
theorem e8ca_1022 : e8cert.CheckAt ⟨1022, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1022
def e8Ct_1023 : Fin 10 → Mat 10 := ![e8C_1820, e8C_803, e8C_1715, e8C_504, e8C_489, e8C_496, e8C_469, e8C_1019, e8C_1022, e8C_1820]
def e8Kt_1023 : Fin 10 → Fin 10 → ℕ := ![e8K_1820, e8K_803, e8K_1715, e8K_504, e8K_489, e8K_496, e8K_469, e8K_1019, e8K_1022, e8K_1820]
theorem e8ok_1023 : CheckData e8C_1023 e8K_1023 e8P_1023 e8G_1023 e8Ct_1023 e8Kt_1023 e8Q_1023 e8H_1023 := by
  decide +kernel
theorem e8ca_1023 : e8cert.CheckAt ⟨1023, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1023
def e8Ct_1024 : Fin 10 → Mat 10 := ![e8C_922, e8C_1609, e8C_470, e8C_1526, e8C_926, e8C_1012, e8C_1860, e8C_1861, e8C_1862, e8C_1503]
def e8Kt_1024 : Fin 10 → Fin 10 → ℕ := ![e8K_922, e8K_1609, e8K_470, e8K_1526, e8K_926, e8K_1012, e8K_1860, e8K_1861, e8K_1862, e8K_1503]
theorem e8ok_1024 : CheckData e8C_1024 e8K_1024 e8P_1024 e8G_1024 e8Ct_1024 e8Kt_1024 e8Q_1024 e8H_1024 := by
  decide +kernel
theorem e8ca_1024 : e8cert.CheckAt ⟨1024, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1024
def e8Ct_1025 : Fin 10 → Mat 10 := ![e8C_471, e8C_805, e8C_1860, e8C_1020, e8C_1030, e8C_1013, e8C_470, e8C_1838, e8C_1857, e8C_1828]
def e8Kt_1025 : Fin 10 → Fin 10 → ℕ := ![e8K_471, e8K_805, e8K_1860, e8K_1020, e8K_1030, e8K_1013, e8K_470, e8K_1838, e8K_1857, e8K_1828]
theorem e8ok_1025 : CheckData e8C_1025 e8K_1025 e8P_1025 e8G_1025 e8Ct_1025 e8Kt_1025 e8Q_1025 e8H_1025 := by
  decide +kernel
theorem e8ca_1025 : e8cert.CheckAt ⟨1025, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1025
def e8Ct_1026 : Fin 10 → Mat 10 := ![e8C_472, e8C_806, e8C_1861, e8C_1040, e8C_472, e8C_1009, e8C_1863, e8C_470, e8C_1864, e8C_1040]
def e8Kt_1026 : Fin 10 → Fin 10 → ℕ := ![e8K_472, e8K_806, e8K_1861, e8K_1040, e8K_472, e8K_1009, e8K_1863, e8K_470, e8K_1864, e8K_1040]
theorem e8ok_1026 : CheckData e8C_1026 e8K_1026 e8P_1026 e8G_1026 e8Ct_1026 e8Kt_1026 e8Q_1026 e8H_1026 := by
  decide +kernel
theorem e8ca_1026 : e8cert.CheckAt ⟨1026, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1026
def e8Ct_1027 : Fin 10 → Mat 10 := ![e8C_473, e8C_807, e8C_1862, e8C_1050, e8C_473, e8C_1011, e8C_1857, e8C_1865, e8C_470, e8C_1050]
def e8Kt_1027 : Fin 10 → Fin 10 → ℕ := ![e8K_473, e8K_807, e8K_1862, e8K_1050, e8K_473, e8K_1011, e8K_1857, e8K_1865, e8K_470, e8K_1050]
theorem e8ok_1027 : CheckData e8C_1027 e8K_1027 e8P_1027 e8G_1027 e8Ct_1027 e8Kt_1027 e8Q_1027 e8H_1027 := by
  decide +kernel
theorem e8ca_1027 : e8cert.CheckAt ⟨1027, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1027
def e8Ct_1028 : Fin 10 → Mat 10 := ![e8C_1838, e8C_808, e8C_1724, e8C_539, e8C_1035, e8C_1004, e8C_1031, e8C_471, e8C_1866, e8C_1867]
def e8Kt_1028 : Fin 10 → Fin 10 → ℕ := ![e8K_1838, e8K_808, e8K_1724, e8K_539, e8K_1035, e8K_1004, e8K_1031, e8K_471, e8K_1866, e8K_1867]
theorem e8ok_1028 : CheckData e8C_1028 e8K_1028 e8P_1028 e8G_1028 e8Ct_1028 e8Kt_1028 e8Q_1028 e8H_1028 := by
  decide +kernel
theorem e8ca_1028 : e8cert.CheckAt ⟨1028, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1028
def e8Ct_1029 : Fin 10 → Mat 10 := ![e8C_1857, e8C_809, e8C_1725, e8C_540, e8C_1036, e8C_1005, e8C_473, e8C_1868, e8C_471, e8C_1869]
def e8Kt_1029 : Fin 10 → Fin 10 → ℕ := ![e8K_1857, e8K_809, e8K_1725, e8K_540, e8K_1036, e8K_1005, e8K_473, e8K_1868, e8K_471, e8K_1869]
theorem e8ok_1029 : CheckData e8C_1029 e8K_1029 e8P_1029 e8G_1029 e8Ct_1029 e8Kt_1029 e8Q_1029 e8H_1029 := by
  decide +kernel
theorem e8ca_1029 : e8cert.CheckAt ⟨1029, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1029
def e8Ct_1030 : Fin 10 → Mat 10 := ![e8C_1828, e8C_810, e8C_1870, e8C_1114, e8C_1034, e8C_1006, e8C_1025, e8C_1871, e8C_1869, e8C_471]
def e8Kt_1030 : Fin 10 → Fin 10 → ℕ := ![e8K_1828, e8K_810, e8K_1870, e8K_1114, e8K_1034, e8K_1006, e8K_1025, e8K_1871, e8K_1869, e8K_471]
theorem e8ok_1030 : CheckData e8C_1030 e8K_1030 e8P_1030 e8G_1030 e8Ct_1030 e8Kt_1030 e8Q_1030 e8H_1030 := by
  decide +kernel
theorem e8ca_1030 : e8cert.CheckAt ⟨1030, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1030
def e8Ct_1031 : Fin 10 → Mat 10 := ![e8C_1863, e8C_811, e8C_1727, e8C_542, e8C_1040, e8C_1007, e8C_472, e8C_1028, e8C_1872, e8C_1863]
def e8Kt_1031 : Fin 10 → Fin 10 → ℕ := ![e8K_1863, e8K_811, e8K_1727, e8K_542, e8K_1040, e8K_1007, e8K_472, e8K_1028, e8K_1872, e8K_1863]
theorem e8ok_1031 : CheckData e8C_1031 e8K_1031 e8P_1031 e8G_1031 e8Ct_1031 e8Kt_1031 e8Q_1031 e8H_1031 := by
  decide +kernel
theorem e8ca_1031 : e8cert.CheckAt ⟨1031, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1031
def e8Ct_1032 : Fin 10 → Mat 10 := ![e8C_1864, e8C_812, e8C_1728, e8C_543, e8C_478, e8C_1008, e8C_1873, e8C_1033, e8C_472, e8C_1864]
def e8Kt_1032 : Fin 10 → Fin 10 → ℕ := ![e8K_1864, e8K_812, e8K_1728, e8K_543, e8K_478, e8K_1008, e8K_1873, e8K_1033, e8K_472, e8K_1864]
theorem e8ok_1032 : CheckData e8C_1032 e8K_1032 e8P_1032 e8G_1032 e8Ct_1032 e8Kt_1032 e8Q_1032 e8H_1032 := by
  decide +kernel
theorem e8ca_1032 : e8cert.CheckAt ⟨1032, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1032
def e8Ct_1033 : Fin 10 → Mat 10 := ![e8C_1865, e8C_813, e8C_1730, e8C_544, e8C_479, e8C_1010, e8C_1074, e8C_473, e8C_1032, e8C_1865]
def e8Kt_1033 : Fin 10 → Fin 10 → ℕ := ![e8K_1865, e8K_813, e8K_1730, e8K_544, e8K_479, e8K_1010, e8K_1074, e8K_473, e8K_1032, e8K_1865]
theorem e8ok_1033 : CheckData e8C_1033 e8K_1033 e8P_1033 e8G_1033 e8Ct_1033 e8Kt_1033 e8Q_1033 e8H_1033 := by
  decide +kernel
theorem e8ca_1033 : e8cert.CheckAt ⟨1033, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1033
def e8Ct_1034 : Fin 10 → Mat 10 := ![e8C_474, e8C_814, e8C_1874, e8C_1046, e8C_474, e8C_1044, e8C_1030, e8C_1853, e8C_1875, e8C_1046]
def e8Kt_1034 : Fin 10 → Fin 10 → ℕ := ![e8K_474, e8K_814, e8K_1874, e8K_1046, e8K_474, e8K_1044, e8K_1030, e8K_1853, e8K_1875, e8K_1046]
theorem e8ok_1034 : CheckData e8C_1034 e8K_1034 e8P_1034 e8G_1034 e8Ct_1034 e8Kt_1034 e8Q_1034 e8H_1034 := by
  decide +kernel
theorem e8ca_1034 : e8cert.CheckAt ⟨1034, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1034
def e8Ct_1035 : Fin 10 → Mat 10 := ![e8C_1853, e8C_815, e8C_1734, e8C_546, e8C_1037, e8C_1045, e8C_1028, e8C_474, e8C_1876, e8C_1877]
def e8Kt_1035 : Fin 10 → Fin 10 → ℕ := ![e8K_1853, e8K_815, e8K_1734, e8K_546, e8K_1037, e8K_1045, e8K_1028, e8K_474, e8K_1876, e8K_1877]
theorem e8ok_1035 : CheckData e8C_1035 e8K_1035 e8P_1035 e8G_1035 e8Ct_1035 e8Kt_1035 e8Q_1035 e8H_1035 := by
  decide +kernel
theorem e8ca_1035 : e8cert.CheckAt ⟨1035, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1035
def e8Ct_1036 : Fin 10 → Mat 10 := ![e8C_1875, e8C_816, e8C_1735, e8C_547, e8C_476, e8C_1046, e8C_1029, e8C_1878, e8C_474, e8C_1875]
def e8Kt_1036 : Fin 10 → Fin 10 → ℕ := ![e8K_1875, e8K_816, e8K_1735, e8K_547, e8K_476, e8K_1046, e8K_1029, e8K_1878, e8K_474, e8K_1875]
theorem e8ok_1036 : CheckData e8C_1036 e8K_1036 e8P_1036 e8G_1036 e8Ct_1036 e8Kt_1036 e8Q_1036 e8H_1036 := by
  decide +kernel
theorem e8ca_1036 : e8cert.CheckAt ⟨1036, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1036
def e8Ct_1037 : Fin 10 → Mat 10 := ![e8C_1864, e8C_817, e8C_1737, e8C_548, e8C_475, e8C_1047, e8C_1040, e8C_1035, e8C_1879, e8C_1864]
def e8Kt_1037 : Fin 10 → Fin 10 → ℕ := ![e8K_1864, e8K_817, e8K_1737, e8K_548, e8K_475, e8K_1047, e8K_1040, e8K_1035, e8K_1879, e8K_1864]
theorem e8ok_1037 : CheckData e8C_1037 e8K_1037 e8P_1037 e8G_1037 e8Ct_1037 e8Kt_1037 e8Q_1037 e8H_1037 := by
  decide +kernel
theorem e8ca_1037 : e8cert.CheckAt ⟨1037, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1037
def e8Ct_1038 : Fin 10 → Mat 10 := ![e8C_1038, e8C_818, e8C_1738, e8C_549, e8C_1880, e8C_1048, e8C_1041, e8C_1039, e8C_475, e8C_1038]
def e8Kt_1038 : Fin 10 → Fin 10 → ℕ := ![e8K_1038, e8K_818, e8K_1738, e8K_549, e8K_1880, e8K_1048, e8K_1041, e8K_1039, e8K_475, e8K_1038]
theorem e8ok_1038 : CheckData e8C_1038 e8K_1038 e8P_1038 e8G_1038 e8Ct_1038 e8Kt_1038 e8Q_1038 e8H_1038 := by
  decide +kernel
theorem e8ca_1038 : e8cert.CheckAt ⟨1038, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1038
def e8Ct_1039 : Fin 10 → Mat 10 := ![e8C_1039, e8C_819, e8C_1739, e8C_550, e8C_1075, e8C_1049, e8C_1043, e8C_476, e8C_1038, e8C_1039]
def e8Kt_1039 : Fin 10 → Fin 10 → ℕ := ![e8K_1039, e8K_819, e8K_1739, e8K_550, e8K_1075, e8K_1049, e8K_1043, e8K_476, e8K_1038, e8K_1039]
theorem e8ok_1039 : CheckData e8C_1039 e8K_1039 e8P_1039 e8G_1039 e8Ct_1039 e8Kt_1039 e8Q_1039 e8H_1039 := by
  decide +kernel
theorem e8ca_1039 : e8cert.CheckAt ⟨1039, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1039
def e8Ct_1040 : Fin 10 → Mat 10 := ![e8C_1026, e8C_820, e8C_1740, e8C_537, e8C_477, e8C_536, e8C_1031, e8C_1037, e8C_1102, e8C_1026]
def e8Kt_1040 : Fin 10 → Fin 10 → ℕ := ![e8K_1026, e8K_820, e8K_1740, e8K_537, e8K_477, e8K_536, e8K_1031, e8K_1037, e8K_1102, e8K_1026]
theorem e8ok_1040 : CheckData e8C_1040 e8K_1040 e8P_1040 e8G_1040 e8Ct_1040 e8Kt_1040 e8Q_1040 e8H_1040 := by
  decide +kernel
theorem e8ca_1040 : e8cert.CheckAt ⟨1040, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1040
def e8Ct_1041 : Fin 10 → Mat 10 := ![e8C_1041, e8C_821, e8C_1741, e8C_551, e8C_1881, e8C_1054, e8C_1042, e8C_1038, e8C_477, e8C_1041]
def e8Kt_1041 : Fin 10 → Fin 10 → ℕ := ![e8K_1041, e8K_821, e8K_1741, e8K_551, e8K_1881, e8K_1054, e8K_1042, e8K_1038, e8K_477, e8K_1041]
theorem e8ok_1041 : CheckData e8C_1041 e8K_1041 e8P_1041 e8G_1041 e8Ct_1041 e8Kt_1041 e8Q_1041 e8H_1041 := by
  decide +kernel
theorem e8ca_1041 : e8cert.CheckAt ⟨1041, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1041
def e8Ct_1042 : Fin 10 → Mat 10 := ![e8C_1042, e8C_822, e8C_1742, e8C_552, e8C_1076, e8C_1056, e8C_478, e8C_1043, e8C_1041, e8C_1042]
def e8Kt_1042 : Fin 10 → Fin 10 → ℕ := ![e8K_1042, e8K_822, e8K_1742, e8K_552, e8K_1076, e8K_1056, e8K_478, e8K_1043, e8K_1041, e8K_1042]
theorem e8ok_1042 : CheckData e8C_1042 e8K_1042 e8P_1042 e8G_1042 e8Ct_1042 e8Kt_1042 e8Q_1042 e8H_1042 := by
  decide +kernel
theorem e8ca_1042 : e8cert.CheckAt ⟨1042, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1042
def e8Ct_1043 : Fin 10 → Mat 10 := ![e8C_1043, e8C_823, e8C_1743, e8C_508, e8C_497, e8C_500, e8C_479, e8C_1039, e8C_1042, e8C_1043]
def e8Kt_1043 : Fin 10 → Fin 10 → ℕ := ![e8K_1043, e8K_823, e8K_1743, e8K_508, e8K_497, e8K_500, e8K_479, e8K_1039, e8K_1042, e8K_1043]
theorem e8ok_1043 : CheckData e8C_1043 e8K_1043 e8P_1043 e8G_1043 e8Ct_1043 e8Kt_1043 e8Q_1043 e8H_1043 := by
  decide +kernel
theorem e8ca_1043 : e8cert.CheckAt ⟨1043, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1043
def e8Ct_1044 : Fin 10 → Mat 10 := ![e8C_480, e8C_824, e8C_1882, e8C_480, e8C_480, e8C_1016, e8C_1034, e8C_1016, e8C_1034, e8C_480]
def e8Kt_1044 : Fin 10 → Fin 10 → ℕ := ![e8K_480, e8K_824, e8K_1882, e8K_480, e8K_480, e8K_1016, e8K_1034, e8K_1016, e8K_1034, e8K_480]
theorem e8ok_1044 : CheckData e8C_1044 e8K_1044 e8P_1044 e8G_1044 e8Ct_1044 e8Kt_1044 e8Q_1044 e8H_1044 := by
  decide +kernel
theorem e8ca_1044 : e8cert.CheckAt ⟨1044, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1044
def e8Ct_1045 : Fin 10 → Mat 10 := ![e8C_1016, e8C_825, e8C_1745, e8C_528, e8C_1047, e8C_1014, e8C_1035, e8C_480, e8C_1097, e8C_1824]
def e8Kt_1045 : Fin 10 → Fin 10 → ℕ := ![e8K_1016, e8K_825, e8K_1745, e8K_528, e8K_1047, e8K_1014, e8K_1035, e8K_480, e8K_1097, e8K_1824]
theorem e8ok_1045 : CheckData e8C_1045 e8K_1045 e8P_1045 e8G_1045 e8Ct_1045 e8Kt_1045 e8Q_1045 e8H_1045 := by
  decide +kernel
theorem e8ca_1045 : e8cert.CheckAt ⟨1045, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1045
def e8Ct_1046 : Fin 10 → Mat 10 := ![e8C_1034, e8C_826, e8C_1746, e8C_545, e8C_482, e8C_1015, e8C_1036, e8C_1114, e8C_480, e8C_1034]
def e8Kt_1046 : Fin 10 → Fin 10 → ℕ := ![e8K_1034, e8K_826, e8K_1746, e8K_545, e8K_482, e8K_1015, e8K_1036, e8K_1114, e8K_480, e8K_1034]
theorem e8ok_1046 : CheckData e8C_1046 e8K_1046 e8P_1046 e8G_1046 e8Ct_1046 e8Kt_1046 e8Q_1046 e8H_1046 := by
  decide +kernel
theorem e8ca_1046 : e8cert.CheckAt ⟨1046, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1046
def e8Ct_1047 : Fin 10 → Mat 10 := ![e8C_1865, e8C_827, e8C_1748, e8C_553, e8C_481, e8C_1050, e8C_1037, e8C_1045, e8C_1883, e8C_1865]
def e8Kt_1047 : Fin 10 → Fin 10 → ℕ := ![e8K_1865, e8K_827, e8K_1748, e8K_553, e8K_481, e8K_1050, e8K_1037, e8K_1045, e8K_1883, e8K_1865]
theorem e8ok_1047 : CheckData e8C_1047 e8K_1047 e8P_1047 e8G_1047 e8Ct_1047 e8Kt_1047 e8Q_1047 e8H_1047 := by
  decide +kernel
theorem e8ca_1047 : e8cert.CheckAt ⟨1047, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1047
def e8Ct_1048 : Fin 10 → Mat 10 := ![e8C_1048, e8C_828, e8C_1749, e8C_554, e8C_1884, e8C_1051, e8C_1038, e8C_1049, e8C_481, e8C_1048]
def e8Kt_1048 : Fin 10 → Fin 10 → ℕ := ![e8K_1048, e8K_828, e8K_1749, e8K_554, e8K_1884, e8K_1051, e8K_1038, e8K_1049, e8K_481, e8K_1048]
theorem e8ok_1048 : CheckData e8C_1048 e8K_1048 e8P_1048 e8G_1048 e8Ct_1048 e8Kt_1048 e8Q_1048 e8H_1048 := by
  decide +kernel
theorem e8ca_1048 : e8cert.CheckAt ⟨1048, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1048
def e8Ct_1049 : Fin 10 → Mat 10 := ![e8C_1049, e8C_829, e8C_1750, e8C_555, e8C_1077, e8C_1053, e8C_1039, e8C_482, e8C_1048, e8C_1049]
def e8Kt_1049 : Fin 10 → Fin 10 → ℕ := ![e8K_1049, e8K_829, e8K_1750, e8K_555, e8K_1077, e8K_1053, e8K_1039, e8K_482, e8K_1048, e8K_1049]
theorem e8ok_1049 : CheckData e8C_1049 e8K_1049 e8P_1049 e8G_1049 e8Ct_1049 e8Kt_1049 e8Q_1049 e8H_1049 := by
  decide +kernel
theorem e8ca_1049 : e8cert.CheckAt ⟨1049, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1049

theorem e8chunk20 : ∀ (i : ℕ) (h : i < 5739), 1000 ≤ i → i < 1050 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_1000, e8ca_1001, e8ca_1002, e8ca_1003, e8ca_1004, e8ca_1005, e8ca_1006, e8ca_1007, e8ca_1008, e8ca_1009, e8ca_1010, e8ca_1011, e8ca_1012, e8ca_1013, e8ca_1014, e8ca_1015, e8ca_1016, e8ca_1017, e8ca_1018, e8ca_1019, e8ca_1020, e8ca_1021, e8ca_1022, e8ca_1023, e8ca_1024, e8ca_1025, e8ca_1026, e8ca_1027, e8ca_1028, e8ca_1029, e8ca_1030, e8ca_1031, e8ca_1032, e8ca_1033, e8ca_1034, e8ca_1035, e8ca_1036, e8ca_1037, e8ca_1038, e8ca_1039, e8ca_1040, e8ca_1041, e8ca_1042, e8ca_1043, e8ca_1044, e8ca_1045, e8ca_1046, e8ca_1047, e8ca_1048, e8ca_1049]

end QuiverMutation.COQ3
