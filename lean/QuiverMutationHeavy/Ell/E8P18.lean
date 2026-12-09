import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 900–949 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_900 : Fin 10 → Mat 10 := ![e8C_1499, e8C_1673, e8C_386, e8C_385, e8C_1527, e8C_896, e8C_1307, e8C_1348, e8C_1359, e8C_668]
def e8Kt_900 : Fin 10 → Fin 10 → ℕ := ![e8K_1499, e8K_1673, e8K_386, e8K_385, e8K_1527, e8K_896, e8K_1307, e8K_1348, e8K_1359, e8K_668]
theorem e8ok_900 : CheckData e8C_900 e8K_900 e8P_900 e8G_900 e8Ct_900 e8Kt_900 e8Q_900 e8H_900 := by
  decide +kernel
theorem e8ca_900 : e8cert.CheckAt ⟨900, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_900
def e8Ct_901 : Fin 10 → Mat 10 := ![e8C_854, e8C_1674, e8C_391, e8C_1675, e8C_758, e8C_882, e8C_1406, e8C_1437, e8C_1534, e8C_736]
def e8Kt_901 : Fin 10 → Fin 10 → ℕ := ![e8K_854, e8K_1674, e8K_391, e8K_1675, e8K_758, e8K_882, e8K_1406, e8K_1437, e8K_1534, e8K_736]
theorem e8ok_901 : CheckData e8C_901 e8K_901 e8P_901 e8G_901 e8Ct_901 e8Kt_901 e8Q_901 e8H_901 := by
  decide +kernel
theorem e8ca_901 : e8cert.CheckAt ⟨901, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_901
def e8Ct_902 : Fin 10 → Mat 10 := ![e8C_863, e8C_1114, e8C_1675, e8C_391, e8C_826, e8C_883, e8C_1576, e8C_1601, e8C_1628, e8C_810]
def e8Kt_902 : Fin 10 → Fin 10 → ℕ := ![e8K_863, e8K_1114, e8K_1675, e8K_391, e8K_826, e8K_883, e8K_1576, e8K_1601, e8K_1628, e8K_810]
theorem e8ok_902 : CheckData e8C_902 e8K_902 e8P_902 e8G_902 e8Ct_902 e8Kt_902 e8Q_902 e8H_902 := by
  decide +kernel
theorem e8ca_902 : e8cert.CheckAt ⟨902, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_902
def e8Ct_903 : Fin 10 → Mat 10 := ![e8C_565, e8C_410, e8C_769, e8C_1171, e8C_1115, e8C_1676, e8C_1677, e8C_1678, e8C_1679, e8C_1283]
def e8Kt_903 : Fin 10 → Fin 10 → ℕ := ![e8K_565, e8K_410, e8K_769, e8K_1171, e8K_1115, e8K_1676, e8K_1677, e8K_1678, e8K_1679, e8K_1283]
theorem e8ok_903 : CheckData e8C_903 e8K_903 e8P_903 e8G_903 e8Ct_903 e8Kt_903 e8Q_903 e8H_903 := by
  decide +kernel
theorem e8ca_903 : e8cert.CheckAt ⟨903, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_903
def e8Ct_904 : Fin 10 → Mat 10 := ![e8C_411, e8C_1676, e8C_990, e8C_727, e8C_1244, e8C_410, e8C_1680, e8C_1681, e8C_1682, e8C_1683]
def e8Kt_904 : Fin 10 → Fin 10 → ℕ := ![e8K_411, e8K_1676, e8K_990, e8K_727, e8K_1244, e8K_410, e8K_1680, e8K_1681, e8K_1682, e8K_1683]
theorem e8ok_904 : CheckData e8C_904 e8K_904 e8P_904 e8G_904 e8Ct_904 e8Kt_904 e8Q_904 e8H_904 := by
  decide +kernel
theorem e8ca_904 : e8cert.CheckAt ⟨904, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_904
def e8Ct_905 : Fin 10 → Mat 10 := ![e8C_412, e8C_1677, e8C_991, e8C_708, e8C_617, e8C_1684, e8C_410, e8C_1685, e8C_1686, e8C_1277]
def e8Kt_905 : Fin 10 → Fin 10 → ℕ := ![e8K_412, e8K_1677, e8K_991, e8K_708, e8K_617, e8K_1684, e8K_410, e8K_1685, e8K_1686, e8K_1277]
theorem e8ok_905 : CheckData e8C_905 e8K_905 e8P_905 e8G_905 e8Ct_905 e8Kt_905 e8Q_905 e8H_905 := by
  decide +kernel
theorem e8ca_905 : e8cert.CheckAt ⟨905, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_905
def e8Ct_906 : Fin 10 → Mat 10 := ![e8C_413, e8C_1678, e8C_992, e8C_716, e8C_618, e8C_1681, e8C_1687, e8C_410, e8C_1688, e8C_1280]
def e8Kt_906 : Fin 10 → Fin 10 → ℕ := ![e8K_413, e8K_1678, e8K_992, e8K_716, e8K_618, e8K_1681, e8K_1687, e8K_410, e8K_1688, e8K_1280]
theorem e8ok_906 : CheckData e8C_906 e8K_906 e8P_906 e8G_906 e8Ct_906 e8Kt_906 e8Q_906 e8H_906 := by
  decide +kernel
theorem e8ca_906 : e8cert.CheckAt ⟨906, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_906
def e8Ct_907 : Fin 10 → Mat 10 := ![e8C_414, e8C_1679, e8C_993, e8C_721, e8C_619, e8C_1682, e8C_1686, e8C_1689, e8C_410, e8C_1282]
def e8Kt_907 : Fin 10 → Fin 10 → ℕ := ![e8K_414, e8K_1679, e8K_993, e8K_721, e8K_619, e8K_1682, e8K_1686, e8K_1689, e8K_410, e8K_1282]
theorem e8ok_907 : CheckData e8C_907 e8K_907 e8P_907 e8G_907 e8Ct_907 e8Kt_907 e8Q_907 e8H_907 := by
  decide +kernel
theorem e8ca_907 : e8cert.CheckAt ⟨907, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_907
def e8Ct_908 : Fin 10 → Mat 10 := ![e8C_1680, e8C_1135, e8C_460, e8C_426, e8C_923, e8C_912, e8C_411, e8C_1690, e8C_1691, e8C_1692]
def e8Kt_908 : Fin 10 → Fin 10 → ℕ := ![e8K_1680, e8K_1135, e8K_460, e8K_426, e8K_923, e8K_912, e8K_411, e8K_1690, e8K_1691, e8K_1692]
theorem e8ok_908 : CheckData e8C_908 e8K_908 e8P_908 e8G_908 e8Ct_908 e8Kt_908 e8Q_908 e8H_908 := by
  decide +kernel
theorem e8ca_908 : e8cert.CheckAt ⟨908, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_908
def e8Ct_909 : Fin 10 → Mat 10 := ![e8C_1681, e8C_1136, e8C_461, e8C_427, e8C_924, e8C_413, e8C_1693, e8C_411, e8C_1694, e8C_1695]
def e8Kt_909 : Fin 10 → Fin 10 → ℕ := ![e8K_1681, e8K_1136, e8K_461, e8K_427, e8K_924, e8K_413, e8K_1693, e8K_411, e8K_1694, e8K_1695]
theorem e8ok_909 : CheckData e8C_909 e8K_909 e8P_909 e8G_909 e8Ct_909 e8Kt_909 e8Q_909 e8H_909 := by
  decide +kernel
theorem e8ca_909 : e8cert.CheckAt ⟨909, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_909
def e8Ct_910 : Fin 10 → Mat 10 := ![e8C_1682, e8C_1137, e8C_462, e8C_428, e8C_925, e8C_414, e8C_1691, e8C_1696, e8C_411, e8C_1697]
def e8Kt_910 : Fin 10 → Fin 10 → ℕ := ![e8K_1682, e8K_1137, e8K_462, e8K_428, e8K_925, e8K_414, e8K_1691, e8K_1696, e8K_411, e8K_1697]
theorem e8ok_910 : CheckData e8C_910 e8K_910 e8P_910 e8G_910 e8Ct_910 e8Kt_910 e8Q_910 e8H_910 := by
  decide +kernel
theorem e8ca_910 : e8cert.CheckAt ⟨910, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_910
def e8Ct_911 : Fin 10 → Mat 10 := ![e8C_1698, e8C_1138, e8C_1012, e8C_951, e8C_926, e8C_921, e8C_1699, e8C_1695, e8C_1697, e8C_411]
def e8Kt_911 : Fin 10 → Fin 10 → ℕ := ![e8K_1698, e8K_1138, e8K_1012, e8K_951, e8K_926, e8K_921, e8K_1699, e8K_1695, e8K_1697, e8K_411]
theorem e8ok_911 : CheckData e8C_911 e8K_911 e8P_911 e8G_911 e8Ct_911 e8Kt_911 e8Q_911 e8H_911 := by
  decide +kernel
theorem e8ca_911 : e8cert.CheckAt ⟨911, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_911
def e8Ct_912 : Fin 10 → Mat 10 := ![e8C_1684, e8C_1139, e8C_464, e8C_430, e8C_933, e8C_412, e8C_908, e8C_1700, e8C_1701, e8C_1702]
def e8Kt_912 : Fin 10 → Fin 10 → ℕ := ![e8K_1684, e8K_1139, e8K_464, e8K_430, e8K_933, e8K_412, e8K_908, e8K_1700, e8K_1701, e8K_1702]
theorem e8ok_912 : CheckData e8C_912 e8K_912 e8P_912 e8G_912 e8Ct_912 e8Kt_912 e8Q_912 e8H_912 := by
  decide +kernel
theorem e8ca_912 : e8cert.CheckAt ⟨912, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_912
def e8Ct_913 : Fin 10 → Mat 10 := ![e8C_1685, e8C_1140, e8C_465, e8C_431, e8C_421, e8C_1703, e8C_916, e8C_412, e8C_1704, e8C_1705]
def e8Kt_913 : Fin 10 → Fin 10 → ℕ := ![e8K_1685, e8K_1140, e8K_465, e8K_431, e8K_421, e8K_1703, e8K_916, e8K_412, e8K_1704, e8K_1705]
theorem e8ok_913 : CheckData e8C_913 e8K_913 e8P_913 e8G_913 e8Ct_913 e8Kt_913 e8Q_913 e8H_913 := by
  decide +kernel
theorem e8ca_913 : e8cert.CheckAt ⟨913, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_913
def e8Ct_914 : Fin 10 → Mat 10 := ![e8C_1686, e8C_1141, e8C_466, e8C_432, e8C_422, e8C_1701, e8C_414, e8C_1706, e8C_412, e8C_1707]
def e8Kt_914 : Fin 10 → Fin 10 → ℕ := ![e8K_1686, e8K_1141, e8K_466, e8K_432, e8K_422, e8K_1701, e8K_414, e8K_1706, e8K_412, e8K_1707]
theorem e8ok_914 : CheckData e8C_914 e8K_914 e8P_914 e8G_914 e8Ct_914 e8Kt_914 e8Q_914 e8H_914 := by
  decide +kernel
theorem e8ca_914 : e8cert.CheckAt ⟨914, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_914
def e8Ct_915 : Fin 10 → Mat 10 := ![e8C_1304, e8C_1142, e8C_991, e8C_674, e8C_617, e8C_1708, e8C_415, e8C_1705, e8C_1707, e8C_412]
def e8Kt_915 : Fin 10 → Fin 10 → ℕ := ![e8K_1304, e8K_1142, e8K_991, e8K_674, e8K_617, e8K_1708, e8K_415, e8K_1705, e8K_1707, e8K_412]
theorem e8ok_915 : CheckData e8C_915 e8K_915 e8P_915 e8G_915 e8Ct_915 e8Kt_915 e8Q_915 e8H_915 := by
  decide +kernel
theorem e8ca_915 : e8cert.CheckAt ⟨915, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_915
def e8Ct_916 : Fin 10 → Mat 10 := ![e8C_1687, e8C_1143, e8C_467, e8C_433, e8C_423, e8C_1709, e8C_413, e8C_913, e8C_1710, e8C_1711]
def e8Kt_916 : Fin 10 → Fin 10 → ℕ := ![e8K_1687, e8K_1143, e8K_467, e8K_433, e8K_423, e8K_1709, e8K_413, e8K_913, e8K_1710, e8K_1711]
theorem e8ok_916 : CheckData e8C_916 e8K_916 e8P_916 e8G_916 e8Ct_916 e8Kt_916 e8Q_916 e8H_916 := by
  decide +kernel
theorem e8ca_916 : e8cert.CheckAt ⟨916, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_916
def e8Ct_917 : Fin 10 → Mat 10 := ![e8C_1688, e8C_1144, e8C_468, e8C_434, e8C_424, e8C_1694, e8C_1712, e8C_919, e8C_413, e8C_1713]
def e8Kt_917 : Fin 10 → Fin 10 → ℕ := ![e8K_1688, e8K_1144, e8K_468, e8K_434, e8K_424, e8K_1694, e8K_1712, e8K_919, e8K_413, e8K_1713]
theorem e8ok_917 : CheckData e8C_917 e8K_917 e8P_917 e8G_917 e8Ct_917 e8Kt_917 e8Q_917 e8H_917 := by
  decide +kernel
theorem e8ca_917 : e8cert.CheckAt ⟨917, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_917
def e8Ct_918 : Fin 10 → Mat 10 := ![e8C_1312, e8C_1145, e8C_992, e8C_675, e8C_618, e8C_1714, e8C_1711, e8C_415, e8C_1713, e8C_413]
def e8Kt_918 : Fin 10 → Fin 10 → ℕ := ![e8K_1312, e8K_1145, e8K_992, e8K_675, e8K_618, e8K_1714, e8K_1711, e8K_415, e8K_1713, e8K_413]
theorem e8ok_918 : CheckData e8C_918 e8K_918 e8P_918 e8G_918 e8Ct_918 e8Kt_918 e8Q_918 e8H_918 := by
  decide +kernel
theorem e8ca_918 : e8cert.CheckAt ⟨918, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_918
def e8Ct_919 : Fin 10 → Mat 10 := ![e8C_1689, e8C_1146, e8C_469, e8C_435, e8C_425, e8C_1696, e8C_1715, e8C_414, e8C_917, e8C_1716]
def e8Kt_919 : Fin 10 → Fin 10 → ℕ := ![e8K_1689, e8K_1146, e8K_469, e8K_435, e8K_425, e8K_1696, e8K_1715, e8K_414, e8K_917, e8K_1716]
theorem e8ok_919 : CheckData e8C_919 e8K_919 e8P_919 e8G_919 e8Ct_919 e8Kt_919 e8Q_919 e8H_919 := by
  decide +kernel
theorem e8ca_919 : e8cert.CheckAt ⟨919, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_919
def e8Ct_920 : Fin 10 → Mat 10 := ![e8C_1317, e8C_1147, e8C_993, e8C_676, e8C_619, e8C_1717, e8C_1707, e8C_1716, e8C_415, e8C_414]
def e8Kt_920 : Fin 10 → Fin 10 → ℕ := ![e8K_1317, e8K_1147, e8K_993, e8K_676, e8K_619, e8K_1717, e8K_1707, e8K_1716, e8K_415, e8K_414]
theorem e8ok_920 : CheckData e8C_920 e8K_920 e8P_920 e8G_920 e8Ct_920 e8Kt_920 e8Q_920 e8H_920 := by
  decide +kernel
theorem e8ca_920 : e8cert.CheckAt ⟨920, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_920
def e8Ct_921 : Fin 10 → Mat 10 := ![e8C_1321, e8C_1149, e8C_1718, e8C_1372, e8C_616, e8C_415, e8C_1719, e8C_1714, e8C_1717, e8C_911]
def e8Kt_921 : Fin 10 → Fin 10 → ℕ := ![e8K_1321, e8K_1149, e8K_1718, e8K_1372, e8K_616, e8K_415, e8K_1719, e8K_1714, e8K_1717, e8K_911]
theorem e8ok_921 : CheckData e8C_921 e8K_921 e8P_921 e8G_921 e8Ct_921 e8Kt_921 e8Q_921 e8H_921 := by
  decide +kernel
theorem e8ca_921 : e8cert.CheckAt ⟨921, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_921
def e8Ct_922 : Fin 10 → Mat 10 := ![e8C_416, e8C_1720, e8C_1024, e8C_743, e8C_620, e8C_1244, e8C_1721, e8C_1722, e8C_1723, e8C_1329]
def e8Kt_922 : Fin 10 → Fin 10 → ℕ := ![e8K_416, e8K_1720, e8K_1024, e8K_743, e8K_620, e8K_1244, e8K_1721, e8K_1722, e8K_1723, e8K_1329]
theorem e8ok_922 : CheckData e8C_922 e8K_922 e8P_922 e8G_922 e8Ct_922 e8Kt_922 e8Q_922 e8H_922 := by
  decide +kernel
theorem e8ca_922 : e8cert.CheckAt ⟨922, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_922
def e8Ct_923 : Fin 10 → Mat 10 := ![e8C_1721, e8C_1151, e8C_471, e8C_436, e8C_927, e8C_908, e8C_416, e8C_1724, e8C_1725, e8C_1726]
def e8Kt_923 : Fin 10 → Fin 10 → ℕ := ![e8K_1721, e8K_1151, e8K_471, e8K_436, e8K_927, e8K_908, e8K_416, e8K_1724, e8K_1725, e8K_1726]
theorem e8ok_923 : CheckData e8C_923 e8K_923 e8P_923 e8G_923 e8Ct_923 e8Kt_923 e8Q_923 e8H_923 := by
  decide +kernel
theorem e8ca_923 : e8cert.CheckAt ⟨923, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_923
def e8Ct_924 : Fin 10 → Mat 10 := ![e8C_1722, e8C_1152, e8C_472, e8C_437, e8C_418, e8C_909, e8C_1727, e8C_416, e8C_1728, e8C_1729]
def e8Kt_924 : Fin 10 → Fin 10 → ℕ := ![e8K_1722, e8K_1152, e8K_472, e8K_437, e8K_418, e8K_909, e8K_1727, e8K_416, e8K_1728, e8K_1729]
theorem e8ok_924 : CheckData e8C_924 e8K_924 e8P_924 e8G_924 e8Ct_924 e8Kt_924 e8Q_924 e8H_924 := by
  decide +kernel
theorem e8ca_924 : e8cert.CheckAt ⟨924, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_924
def e8Ct_925 : Fin 10 → Mat 10 := ![e8C_1723, e8C_1153, e8C_473, e8C_438, e8C_419, e8C_910, e8C_1725, e8C_1730, e8C_416, e8C_1731]
def e8Kt_925 : Fin 10 → Fin 10 → ℕ := ![e8K_1723, e8K_1153, e8K_473, e8K_438, e8K_419, e8K_910, e8K_1725, e8K_1730, e8K_416, e8K_1731]
theorem e8ok_925 : CheckData e8C_925 e8K_925 e8P_925 e8G_925 e8Ct_925 e8Kt_925 e8Q_925 e8H_925 := by
  decide +kernel
theorem e8ca_925 : e8cert.CheckAt ⟨925, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_925
def e8Ct_926 : Fin 10 → Mat 10 := ![e8C_1338, e8C_1154, e8C_1024, e8C_730, e8C_620, e8C_911, e8C_1732, e8C_1729, e8C_1731, e8C_416]
def e8Kt_926 : Fin 10 → Fin 10 → ℕ := ![e8K_1338, e8K_1154, e8K_1024, e8K_730, e8K_620, e8K_911, e8K_1732, e8K_1729, e8K_1731, e8K_416]
theorem e8ok_926 : CheckData e8C_926 e8K_926 e8P_926 e8G_926 e8Ct_926 e8Kt_926 e8Q_926 e8H_926 := by
  decide +kernel
theorem e8ca_926 : e8cert.CheckAt ⟨926, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_926
def e8Ct_927 : Fin 10 → Mat 10 := ![e8C_1733, e8C_1155, e8C_474, e8C_439, e8C_417, e8C_933, e8C_923, e8C_1734, e8C_1735, e8C_1736]
def e8Kt_927 : Fin 10 → Fin 10 → ℕ := ![e8K_1733, e8K_1155, e8K_474, e8K_439, e8K_417, e8K_933, e8K_923, e8K_1734, e8K_1735, e8K_1736]
theorem e8ok_927 : CheckData e8C_927 e8K_927 e8P_927 e8G_927 e8Ct_927 e8Kt_927 e8Q_927 e8H_927 := by
  decide +kernel
theorem e8ca_927 : e8cert.CheckAt ⟨927, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_927
def e8Ct_928 : Fin 10 → Mat 10 := ![e8C_1255, e8C_1156, e8C_475, e8C_440, e8C_1737, e8C_934, e8C_930, e8C_417, e8C_1738, e8C_1255]
def e8Kt_928 : Fin 10 → Fin 10 → ℕ := ![e8K_1255, e8K_1156, e8K_475, e8K_440, e8K_1737, e8K_934, e8K_930, e8K_417, e8K_1738, e8K_1255]
theorem e8ok_928 : CheckData e8C_928 e8K_928 e8P_928 e8G_928 e8Ct_928 e8Kt_928 e8Q_928 e8H_928 := by
  decide +kernel
theorem e8ca_928 : e8cert.CheckAt ⟨928, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_928
def e8Ct_929 : Fin 10 → Mat 10 := ![e8C_1256, e8C_1157, e8C_476, e8C_441, e8C_1735, e8C_935, e8C_419, e8C_1739, e8C_417, e8C_1256]
def e8Kt_929 : Fin 10 → Fin 10 → ℕ := ![e8K_1256, e8K_1157, e8K_476, e8K_441, e8K_1735, e8K_935, e8K_419, e8K_1739, e8K_417, e8K_1256]
theorem e8ok_929 : CheckData e8C_929 e8K_929 e8P_929 e8G_929 e8Ct_929 e8Kt_929 e8Q_929 e8H_929 := by
  decide +kernel
theorem e8ca_929 : e8cert.CheckAt ⟨929, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_929
def e8Ct_930 : Fin 10 → Mat 10 := ![e8C_1257, e8C_1158, e8C_477, e8C_442, e8C_1740, e8C_939, e8C_418, e8C_928, e8C_1741, e8C_1257]
def e8Kt_930 : Fin 10 → Fin 10 → ℕ := ![e8K_1257, e8K_1158, e8K_477, e8K_442, e8K_1740, e8K_939, e8K_418, e8K_928, e8K_1741, e8K_1257]
theorem e8ok_930 : CheckData e8C_930 e8K_930 e8P_930 e8G_930 e8Ct_930 e8Kt_930 e8Q_930 e8H_930 := by
  decide +kernel
theorem e8ca_930 : e8cert.CheckAt ⟨930, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_930
def e8Ct_931 : Fin 10 → Mat 10 := ![e8C_1258, e8C_1159, e8C_478, e8C_443, e8C_1728, e8C_424, e8C_1742, e8C_932, e8C_418, e8C_1258]
def e8Kt_931 : Fin 10 → Fin 10 → ℕ := ![e8K_1258, e8K_1159, e8K_478, e8K_443, e8K_1728, e8K_424, e8K_1742, e8K_932, e8K_418, e8K_1258]
theorem e8ok_931 : CheckData e8C_931 e8K_931 e8P_931 e8G_931 e8Ct_931 e8Kt_931 e8Q_931 e8H_931 := by
  decide +kernel
theorem e8ca_931 : e8cert.CheckAt ⟨931, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_931
def e8Ct_932 : Fin 10 → Mat 10 := ![e8C_1259, e8C_1160, e8C_479, e8C_444, e8C_1730, e8C_425, e8C_1743, e8C_419, e8C_931, e8C_1259]
def e8Kt_932 : Fin 10 → Fin 10 → ℕ := ![e8K_1259, e8K_1160, e8K_479, e8K_444, e8K_1730, e8K_425, e8K_1743, e8K_419, e8K_931, e8K_1259]
theorem e8ok_932 : CheckData e8C_932 e8K_932 e8P_932 e8G_932 e8Ct_932 e8Kt_932 e8Q_932 e8H_932 := by
  decide +kernel
theorem e8ca_932 : e8cert.CheckAt ⟨932, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_932
def e8Ct_933 : Fin 10 → Mat 10 := ![e8C_1744, e8C_1161, e8C_480, e8C_445, e8C_420, e8C_912, e8C_927, e8C_1745, e8C_1746, e8C_1747]
def e8Kt_933 : Fin 10 → Fin 10 → ℕ := ![e8K_1744, e8K_1161, e8K_480, e8K_445, e8K_420, e8K_912, e8K_927, e8K_1745, e8K_1746, e8K_1747]
theorem e8ok_933 : CheckData e8C_933 e8K_933 e8P_933 e8G_933 e8Ct_933 e8Kt_933 e8Q_933 e8H_933 := by
  decide +kernel
theorem e8ca_933 : e8cert.CheckAt ⟨933, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_933
def e8Ct_934 : Fin 10 → Mat 10 := ![e8C_1261, e8C_1162, e8C_481, e8C_446, e8C_1748, e8C_936, e8C_928, e8C_420, e8C_1749, e8C_1261]
def e8Kt_934 : Fin 10 → Fin 10 → ℕ := ![e8K_1261, e8K_1162, e8K_481, e8K_446, e8K_1748, e8K_936, e8K_928, e8K_420, e8K_1749, e8K_1261]
theorem e8ok_934 : CheckData e8C_934 e8K_934 e8P_934 e8G_934 e8Ct_934 e8Kt_934 e8Q_934 e8H_934 := by
  decide +kernel
theorem e8ca_934 : e8cert.CheckAt ⟨934, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_934
def e8Ct_935 : Fin 10 → Mat 10 := ![e8C_1262, e8C_1163, e8C_482, e8C_447, e8C_1746, e8C_422, e8C_929, e8C_1750, e8C_420, e8C_1262]
def e8Kt_935 : Fin 10 → Fin 10 → ℕ := ![e8K_1262, e8K_1163, e8K_482, e8K_447, e8K_1746, e8K_422, e8K_929, e8K_1750, e8K_420, e8K_1262]
theorem e8ok_935 : CheckData e8C_935 e8K_935 e8P_935 e8G_935 e8Ct_935 e8Kt_935 e8Q_935 e8H_935 := by
  decide +kernel
theorem e8ca_935 : e8cert.CheckAt ⟨935, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_935
def e8Ct_936 : Fin 10 → Mat 10 := ![e8C_1263, e8C_1164, e8C_483, e8C_448, e8C_1751, e8C_421, e8C_939, e8C_934, e8C_1752, e8C_1263]
def e8Kt_936 : Fin 10 → Fin 10 → ℕ := ![e8K_1263, e8K_1164, e8K_483, e8K_448, e8K_1751, e8K_421, e8K_939, e8K_934, e8K_1752, e8K_1263]
theorem e8ok_936 : CheckData e8C_936 e8K_936 e8P_936 e8G_936 e8Ct_936 e8Kt_936 e8Q_936 e8H_936 := by
  decide +kernel
theorem e8ca_936 : e8cert.CheckAt ⟨936, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_936
def e8Ct_937 : Fin 10 → Mat 10 := ![e8C_1264, e8C_1165, e8C_484, e8C_449, e8C_1704, e8C_1753, e8C_940, e8C_938, e8C_421, e8C_1264]
def e8Kt_937 : Fin 10 → Fin 10 → ℕ := ![e8K_1264, e8K_1165, e8K_484, e8K_449, e8K_1704, e8K_1753, e8K_940, e8K_938, e8K_421, e8K_1264]
theorem e8ok_937 : CheckData e8C_937 e8K_937 e8P_937 e8G_937 e8Ct_937 e8Kt_937 e8Q_937 e8H_937 := by
  decide +kernel
theorem e8ca_937 : e8cert.CheckAt ⟨937, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_937
def e8Ct_938 : Fin 10 → Mat 10 := ![e8C_1265, e8C_1166, e8C_485, e8C_450, e8C_1706, e8C_1754, e8C_942, e8C_422, e8C_937, e8C_1265]
def e8Kt_938 : Fin 10 → Fin 10 → ℕ := ![e8K_1265, e8K_1166, e8K_485, e8K_450, e8K_1706, e8K_1754, e8K_942, e8K_422, e8K_937, e8K_1265]
theorem e8ok_938 : CheckData e8C_938 e8K_938 e8P_938 e8G_938 e8Ct_938 e8Kt_938 e8Q_938 e8H_938 := by
  decide +kernel
theorem e8ca_938 : e8cert.CheckAt ⟨938, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_938
def e8Ct_939 : Fin 10 → Mat 10 := ![e8C_1266, e8C_1167, e8C_486, e8C_451, e8C_1112, e8C_423, e8C_930, e8C_936, e8C_1755, e8C_1266]
def e8Kt_939 : Fin 10 → Fin 10 → ℕ := ![e8K_1266, e8K_1167, e8K_486, e8K_451, e8K_1112, e8K_423, e8K_930, e8K_936, e8K_1755, e8K_1266]
theorem e8ok_939 : CheckData e8C_939 e8K_939 e8P_939 e8G_939 e8Ct_939 e8Kt_939 e8Q_939 e8H_939 := by
  decide +kernel
theorem e8ca_939 : e8cert.CheckAt ⟨939, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_939
def e8Ct_940 : Fin 10 → Mat 10 := ![e8C_1267, e8C_1168, e8C_487, e8C_452, e8C_1710, e8C_1756, e8C_941, e8C_937, e8C_423, e8C_1267]
def e8Kt_940 : Fin 10 → Fin 10 → ℕ := ![e8K_1267, e8K_1168, e8K_487, e8K_452, e8K_1710, e8K_1756, e8K_941, e8K_937, e8K_423, e8K_1267]
theorem e8ok_940 : CheckData e8C_940 e8K_940 e8P_940 e8G_940 e8Ct_940 e8Kt_940 e8Q_940 e8H_940 := by
  decide +kernel
theorem e8ca_940 : e8cert.CheckAt ⟨940, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_940
def e8Ct_941 : Fin 10 → Mat 10 := ![e8C_1268, e8C_1169, e8C_488, e8C_453, e8C_1712, e8C_1757, e8C_424, e8C_942, e8C_940, e8C_1268]
def e8Kt_941 : Fin 10 → Fin 10 → ℕ := ![e8K_1268, e8K_1169, e8K_488, e8K_453, e8K_1712, e8K_1757, e8K_424, e8K_942, e8K_940, e8K_1268]
theorem e8ok_941 : CheckData e8C_941 e8K_941 e8P_941 e8G_941 e8Ct_941 e8Kt_941 e8Q_941 e8H_941 := by
  decide +kernel
theorem e8ca_941 : e8cert.CheckAt ⟨941, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_941
def e8Ct_942 : Fin 10 → Mat 10 := ![e8C_1269, e8C_1170, e8C_489, e8C_454, e8C_1715, e8C_1061, e8C_425, e8C_938, e8C_941, e8C_1269]
def e8Kt_942 : Fin 10 → Fin 10 → ℕ := ![e8K_1269, e8K_1170, e8K_489, e8K_454, e8K_1715, e8K_1061, e8K_425, e8K_938, e8K_941, e8K_1269]
theorem e8ok_942 : CheckData e8C_942 e8K_942 e8P_942 e8G_942 e8Ct_942 e8Kt_942 e8Q_942 e8H_942 := by
  decide +kernel
theorem e8ca_942 : e8cert.CheckAt ⟨942, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_942
def e8Ct_943 : Fin 10 → Mat 10 := ![e8C_1498, e8C_1187, e8C_514, e8C_1690, e8C_963, e8C_953, e8C_946, e8C_426, e8C_1758, e8C_1759]
def e8Kt_943 : Fin 10 → Fin 10 → ℕ := ![e8K_1498, e8K_1187, e8K_514, e8K_1690, e8K_963, e8K_953, e8K_946, e8K_426, e8K_1758, e8K_1759]
theorem e8ok_943 : CheckData e8C_943 e8K_943 e8P_943 e8G_943 e8Ct_943 e8Kt_943 e8Q_943 e8H_943 := by
  decide +kernel
theorem e8ca_943 : e8cert.CheckAt ⟨943, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_943
def e8Ct_944 : Fin 10 → Mat 10 := ![e8C_1485, e8C_1188, e8C_515, e8C_1691, e8C_964, e8C_954, e8C_428, e8C_1760, e8C_426, e8C_1761]
def e8Kt_944 : Fin 10 → Fin 10 → ℕ := ![e8K_1485, e8K_1188, e8K_515, e8K_1691, e8K_964, e8K_954, e8K_428, e8K_1760, e8K_426, e8K_1761]
theorem e8ok_944 : CheckData e8C_944 e8K_944 e8P_944 e8G_944 e8Ct_944 e8Kt_944 e8Q_944 e8H_944 := by
  decide +kernel
theorem e8ca_944 : e8cert.CheckAt ⟨944, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_944
def e8Ct_945 : Fin 10 → Mat 10 := ![e8C_1497, e8C_1189, e8C_1096, e8C_1762, e8C_965, e8C_955, e8C_952, e8C_1763, e8C_1761, e8C_426]
def e8Kt_945 : Fin 10 → Fin 10 → ℕ := ![e8K_1497, e8K_1189, e8K_1096, e8K_1762, e8K_965, e8K_955, e8K_952, e8K_1763, e8K_1761, e8K_426]
theorem e8ok_945 : CheckData e8C_945 e8K_945 e8P_945 e8G_945 e8Ct_945 e8Kt_945 e8Q_945 e8H_945 := by
  decide +kernel
theorem e8ca_945 : e8cert.CheckAt ⟨945, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_945
def e8Ct_946 : Fin 10 → Mat 10 := ![e8C_1475, e8C_1190, e8C_517, e8C_1693, e8C_966, e8C_959, e8C_427, e8C_943, e8C_1764, e8C_1529]
def e8Kt_946 : Fin 10 → Fin 10 → ℕ := ![e8K_1475, e8K_1190, e8K_517, e8K_1693, e8K_966, e8K_959, e8K_427, e8K_943, e8K_1764, e8K_1529]
theorem e8ok_946 : CheckData e8C_946 e8K_946 e8P_946 e8G_946 e8Ct_946 e8Kt_946 e8Q_946 e8H_946 := by
  decide +kernel
theorem e8ca_946 : e8cert.CheckAt ⟨946, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_946
def e8Ct_947 : Fin 10 → Mat 10 := ![e8C_1468, e8C_1191, e8C_518, e8C_1694, e8C_967, e8C_434, e8C_1765, e8C_949, e8C_427, e8C_1766]
def e8Kt_947 : Fin 10 → Fin 10 → ℕ := ![e8K_1468, e8K_1191, e8K_518, e8K_1694, e8K_967, e8K_434, e8K_1765, e8K_949, e8K_427, e8K_1766]
theorem e8ok_947 : CheckData e8C_947 e8K_947 e8P_947 e8G_947 e8Ct_947 e8Kt_947 e8Q_947 e8H_947 := by
  decide +kernel
theorem e8ca_947 : e8cert.CheckAt ⟨947, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_947
def e8Ct_948 : Fin 10 → Mat 10 := ![e8C_1474, e8C_1192, e8C_1101, e8C_1767, e8C_732, e8C_679, e8C_1768, e8C_429, e8C_1766, e8C_427]
def e8Kt_948 : Fin 10 → Fin 10 → ℕ := ![e8K_1474, e8K_1192, e8K_1101, e8K_1767, e8K_732, e8K_679, e8K_1768, e8K_429, e8K_1766, e8K_427]
theorem e8ok_948 : CheckData e8C_948 e8K_948 e8P_948 e8G_948 e8Ct_948 e8Kt_948 e8Q_948 e8H_948 := by
  decide +kernel
theorem e8ca_948 : e8cert.CheckAt ⟨948, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_948
def e8Ct_949 : Fin 10 → Mat 10 := ![e8C_1478, e8C_1193, e8C_520, e8C_1696, e8C_968, e8C_435, e8C_1062, e8C_428, e8C_947, e8C_1769]
def e8Kt_949 : Fin 10 → Fin 10 → ℕ := ![e8K_1478, e8K_1193, e8K_520, e8K_1696, e8K_968, e8K_435, e8K_1062, e8K_428, e8K_947, e8K_1769]
theorem e8ok_949 : CheckData e8C_949 e8K_949 e8P_949 e8G_949 e8Ct_949 e8Kt_949 e8Q_949 e8H_949 := by
  decide +kernel
theorem e8ca_949 : e8cert.CheckAt ⟨949, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_949

theorem e8chunk18 : ∀ (i : ℕ) (h : i < 5739), 900 ≤ i → i < 950 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_900, e8ca_901, e8ca_902, e8ca_903, e8ca_904, e8ca_905, e8ca_906, e8ca_907, e8ca_908, e8ca_909, e8ca_910, e8ca_911, e8ca_912, e8ca_913, e8ca_914, e8ca_915, e8ca_916, e8ca_917, e8ca_918, e8ca_919, e8ca_920, e8ca_921, e8ca_922, e8ca_923, e8ca_924, e8ca_925, e8ca_926, e8ca_927, e8ca_928, e8ca_929, e8ca_930, e8ca_931, e8ca_932, e8ca_933, e8ca_934, e8ca_935, e8ca_936, e8ca_937, e8ca_938, e8ca_939, e8ca_940, e8ca_941, e8ca_942, e8ca_943, e8ca_944, e8ca_945, e8ca_946, e8ca_947, e8ca_948, e8ca_949]

end QuiverMutation.COQ3
