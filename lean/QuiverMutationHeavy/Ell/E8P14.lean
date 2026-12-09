import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 700–749 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_700 : Fin 10 → Mat 10 := ![e8C_1401, e8C_1198, e8C_377, e8C_1297, e8C_758, e8C_273, e8C_689, e8C_1437, e8C_271, e8C_1438]
def e8Kt_700 : Fin 10 → Fin 10 → ℕ := ![e8K_1401, e8K_1198, e8K_377, e8K_1297, e8K_758, e8K_273, e8K_689, e8K_1437, e8K_271, e8K_1438]
theorem e8ok_700 : CheckData e8C_700 e8K_700 e8P_700 e8G_700 e8Ct_700 e8Kt_700 e8Q_700 e8H_700 := by
  decide +kernel
theorem e8ca_700 : e8cert.CheckAt ⟨700, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_700
def e8Ct_701 : Fin 10 → Mat 10 := ![e8C_1402, e8C_1439, e8C_757, e8C_1440, e8C_756, e8C_709, e8C_690, e8C_1441, e8C_1438, e8C_271]
def e8Kt_701 : Fin 10 → Fin 10 → ℕ := ![e8K_1402, e8K_1439, e8K_757, e8K_1440, e8K_756, e8K_709, e8K_690, e8K_1441, e8K_1438, e8K_271]
theorem e8ok_701 : CheckData e8C_701 e8K_701 e8P_701 e8G_701 e8Ct_701 e8Kt_701 e8Q_701 e8H_701 := by
  decide +kernel
theorem e8ca_701 : e8cert.CheckAt ⟨701, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_701
def e8Ct_702 : Fin 10 → Mat 10 := ![e8C_1403, e8C_1200, e8C_379, e8C_1299, e8C_762, e8C_272, e8C_710, e8C_699, e8C_1442, e8C_1443]
def e8Kt_702 : Fin 10 → Fin 10 → ℕ := ![e8K_1403, e8K_1200, e8K_379, e8K_1299, e8K_762, e8K_272, e8K_710, e8K_699, e8K_1442, e8K_1443]
theorem e8ok_702 : CheckData e8C_702 e8K_702 e8P_702 e8G_702 e8Ct_702 e8Kt_702 e8Q_702 e8H_702 := by
  decide +kernel
theorem e8ca_702 : e8cert.CheckAt ⟨702, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_702
def e8Ct_703 : Fin 10 → Mat 10 := ![e8C_1404, e8C_1201, e8C_380, e8C_1300, e8C_298, e8C_1444, e8C_711, e8C_705, e8C_272, e8C_1445]
def e8Kt_703 : Fin 10 → Fin 10 → ℕ := ![e8K_1404, e8K_1201, e8K_380, e8K_1300, e8K_298, e8K_1444, e8K_711, e8K_705, e8K_272, e8K_1445]
theorem e8ok_703 : CheckData e8C_703 e8K_703 e8P_703 e8G_703 e8Ct_703 e8Kt_703 e8Q_703 e8H_703 := by
  decide +kernel
theorem e8ca_703 : e8cert.CheckAt ⟨703, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_703
def e8Ct_704 : Fin 10 → Mat 10 := ![e8C_1066, e8C_1446, e8C_852, e8C_1447, e8C_431, e8C_1448, e8C_712, e8C_274, e8C_1445, e8C_272]
def e8Kt_704 : Fin 10 → Fin 10 → ℕ := ![e8K_1066, e8K_1446, e8K_852, e8K_1447, e8K_431, e8K_1448, e8K_712, e8K_274, e8K_1445, e8K_272]
theorem e8ok_704 : CheckData e8C_704 e8K_704 e8P_704 e8G_704 e8Ct_704 e8Kt_704 e8Q_704 e8H_704 := by
  decide +kernel
theorem e8ca_704 : e8cert.CheckAt ⟨704, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_704
def e8Ct_705 : Fin 10 → Mat 10 := ![e8C_1405, e8C_1202, e8C_381, e8C_1302, e8C_299, e8C_849, e8C_718, e8C_273, e8C_703, e8C_1449]
def e8Kt_705 : Fin 10 → Fin 10 → ℕ := ![e8K_1405, e8K_1202, e8K_381, e8K_1302, e8K_299, e8K_849, e8K_718, e8K_273, e8K_703, e8K_1449]
theorem e8ok_705 : CheckData e8C_705 e8K_705 e8P_705 e8G_705 e8Ct_705 e8Kt_705 e8Q_705 e8H_705 := by
  decide +kernel
theorem e8ca_705 : e8cert.CheckAt ⟨705, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_705
def e8Ct_706 : Fin 10 → Mat 10 := ![e8C_1067, e8C_1450, e8C_853, e8C_1451, e8C_432, e8C_1452, e8C_279, e8C_1449, e8C_274, e8C_273]
def e8Kt_706 : Fin 10 → Fin 10 → ℕ := ![e8K_1067, e8K_1450, e8K_853, e8K_1451, e8K_432, e8K_1452, e8K_279, e8K_1449, e8K_274, e8K_273]
theorem e8ok_706 : CheckData e8C_706 e8K_706 e8P_706 e8G_706 e8Ct_706 e8Kt_706 e8Q_706 e8H_706 := by
  decide +kernel
theorem e8ca_706 : e8cert.CheckAt ⟨706, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_706
def e8Ct_707 : Fin 10 → Mat 10 := ![e8C_839, e8C_274, e8C_839, e8C_1453, e8C_583, e8C_1454, e8C_280, e8C_1446, e8C_1450, e8C_583]
def e8Kt_707 : Fin 10 → Fin 10 → ℕ := ![e8K_839, e8K_274, e8K_839, e8K_1453, e8K_583, e8K_1454, e8K_280, e8K_1446, e8K_1450, e8K_583]
theorem e8ok_707 : CheckData e8C_707 e8K_707 e8P_707 e8G_707 e8Ct_707 e8Kt_707 e8Q_707 e8H_707 := by
  decide +kernel
theorem e8ca_707 : e8cert.CheckAt ⟨707, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_707
def e8Ct_708 : Fin 10 → Mat 10 := ![e8C_1455, e8C_1453, e8C_1456, e8C_274, e8C_905, e8C_1457, e8C_281, e8C_1447, e8C_1451, e8C_642]
def e8Kt_708 : Fin 10 → Fin 10 → ℕ := ![e8K_1455, e8K_1453, e8K_1456, e8K_274, e8K_905, e8K_1457, e8K_281, e8K_1447, e8K_1451, e8K_642]
theorem e8ok_708 : CheckData e8C_708 e8K_708 e8P_708 e8G_708 e8Ct_708 e8Kt_708 e8Q_708 e8H_708 := by
  decide +kernel
theorem e8ca_708 : e8cert.CheckAt ⟨708, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_708
def e8Ct_709 : Fin 10 → Mat 10 := ![e8C_1065, e8C_1454, e8C_1458, e8C_1457, e8C_430, e8C_274, e8C_729, e8C_1459, e8C_1452, e8C_701]
def e8Kt_709 : Fin 10 → Fin 10 → ℕ := ![e8K_1065, e8K_1454, e8K_1458, e8K_1457, e8K_430, e8K_274, e8K_729, e8K_1459, e8K_1452, e8K_701]
theorem e8ok_709 : CheckData e8C_709 e8K_709 e8P_709 e8G_709 e8Ct_709 e8Kt_709 e8Q_709 e8H_709 := by
  decide +kernel
theorem e8ca_709 : e8cert.CheckAt ⟨709, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_709
def e8Ct_710 : Fin 10 → Mat 10 := ![e8C_1406, e8C_1203, e8C_382, e8C_1307, e8C_385, e8C_275, e8C_691, e8C_702, e8C_897, e8C_731]
def e8Kt_710 : Fin 10 → Fin 10 → ℕ := ![e8K_1406, e8K_1203, e8K_382, e8K_1307, e8K_385, e8K_275, e8K_691, e8K_702, e8K_897, e8K_731]
theorem e8ok_710 : CheckData e8C_710 e8K_710 e8P_710 e8G_710 e8Ct_710 e8Kt_710 e8Q_710 e8H_710 := by
  decide +kernel
theorem e8ca_710 : e8cert.CheckAt ⟨710, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_710
def e8Ct_711 : Fin 10 → Mat 10 := ![e8C_1407, e8C_1204, e8C_383, e8C_1308, e8C_301, e8C_1460, e8C_713, e8C_703, e8C_275, e8C_1461]
def e8Kt_711 : Fin 10 → Fin 10 → ℕ := ![e8K_1407, e8K_1204, e8K_383, e8K_1308, e8K_301, e8K_1460, e8K_713, e8K_703, e8K_275, e8K_1461]
theorem e8ok_711 : CheckData e8C_711 e8K_711 e8P_711 e8G_711 e8Ct_711 e8Kt_711 e8Q_711 e8H_711 := by
  decide +kernel
theorem e8ca_711 : e8cert.CheckAt ⟨711, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_711
def e8Ct_712 : Fin 10 → Mat 10 := ![e8C_1068, e8C_1462, e8C_854, e8C_1463, e8C_433, e8C_1464, e8C_277, e8C_704, e8C_1461, e8C_275]
def e8Kt_712 : Fin 10 → Fin 10 → ℕ := ![e8K_1068, e8K_1462, e8K_854, e8K_1463, e8K_433, e8K_1464, e8K_277, e8K_704, e8K_1461, e8K_275]
theorem e8ok_712 : CheckData e8C_712 e8K_712 e8P_712 e8G_712 e8Ct_712 e8Kt_712 e8Q_712 e8H_712 := by
  decide +kernel
theorem e8ca_712 : e8cert.CheckAt ⟨712, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_712
def e8Ct_713 : Fin 10 → Mat 10 := ![e8C_1408, e8C_1205, e8C_384, e8C_1310, e8C_302, e8C_850, e8C_276, e8C_718, e8C_711, e8C_1465]
def e8Kt_713 : Fin 10 → Fin 10 → ℕ := ![e8K_1408, e8K_1205, e8K_384, e8K_1310, e8K_302, e8K_850, e8K_276, e8K_718, e8K_711, e8K_1465]
theorem e8ok_713 : CheckData e8C_713 e8K_713 e8P_713 e8G_713 e8Ct_713 e8Kt_713 e8Q_713 e8H_713 := by
  decide +kernel
theorem e8ca_713 : e8cert.CheckAt ⟨713, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_713
def e8Ct_714 : Fin 10 → Mat 10 := ![e8C_1069, e8C_1466, e8C_855, e8C_1467, e8C_434, e8C_1468, e8C_1465, e8C_719, e8C_277, e8C_276]
def e8Kt_714 : Fin 10 → Fin 10 → ℕ := ![e8K_1069, e8K_1466, e8K_855, e8K_1467, e8K_434, e8K_1468, e8K_1465, e8K_719, e8K_277, e8K_276]
theorem e8ok_714 : CheckData e8C_714 e8K_714 e8P_714 e8G_714 e8Ct_714 e8Kt_714 e8Q_714 e8H_714 := by
  decide +kernel
theorem e8ca_714 : e8cert.CheckAt ⟨714, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_714
def e8Ct_715 : Fin 10 → Mat 10 := ![e8C_840, e8C_277, e8C_840, e8C_1469, e8C_584, e8C_1470, e8C_1462, e8C_280, e8C_1466, e8C_584]
def e8Kt_715 : Fin 10 → Fin 10 → ℕ := ![e8K_840, e8K_277, e8K_840, e8K_1469, e8K_584, e8K_1470, e8K_1462, e8K_280, e8K_1466, e8K_584]
theorem e8ok_715 : CheckData e8C_715 e8K_715 e8P_715 e8G_715 e8Ct_715 e8Kt_715 e8Q_715 e8H_715 := by
  decide +kernel
theorem e8ca_715 : e8cert.CheckAt ⟨715, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_715
def e8Ct_716 : Fin 10 → Mat 10 := ![e8C_1471, e8C_1469, e8C_1472, e8C_277, e8C_906, e8C_1473, e8C_1463, e8C_281, e8C_1467, e8C_645]
def e8Kt_716 : Fin 10 → Fin 10 → ℕ := ![e8K_1471, e8K_1469, e8K_1472, e8K_277, e8K_906, e8K_1473, e8K_1463, e8K_281, e8K_1467, e8K_645]
theorem e8ok_716 : CheckData e8C_716 e8K_716 e8P_716 e8G_716 e8Ct_716 e8Kt_716 e8Q_716 e8H_716 := by
  decide +kernel
theorem e8ca_716 : e8cert.CheckAt ⟨716, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_716
def e8Ct_717 : Fin 10 → Mat 10 := ![e8C_1063, e8C_1470, e8C_1474, e8C_1473, e8C_427, e8C_277, e8C_1475, e8C_282, e8C_1468, e8C_693]
def e8Kt_717 : Fin 10 → Fin 10 → ℕ := ![e8K_1063, e8K_1470, e8K_1474, e8K_1473, e8K_427, e8K_277, e8K_1475, e8K_282, e8K_1468, e8K_693]
theorem e8ok_717 : CheckData e8C_717 e8K_717 e8P_717 e8G_717 e8Ct_717 e8Kt_717 e8Q_717 e8H_717 := by
  decide +kernel
theorem e8ca_717 : e8cert.CheckAt ⟨717, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_717
def e8Ct_718 : Fin 10 → Mat 10 := ![e8C_1409, e8C_1206, e8C_354, e8C_1315, e8C_303, e8C_341, e8C_278, e8C_705, e8C_713, e8C_1397]
def e8Kt_718 : Fin 10 → Fin 10 → ℕ := ![e8K_1409, e8K_1206, e8K_354, e8K_1315, e8K_303, e8K_341, e8K_278, e8K_705, e8K_713, e8K_1397]
theorem e8ok_718 : CheckData e8C_718 e8K_718 e8P_718 e8G_718 e8Ct_718 e8Kt_718 e8Q_718 e8H_718 := by
  decide +kernel
theorem e8ca_718 : e8cert.CheckAt ⟨718, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_718
def e8Ct_719 : Fin 10 → Mat 10 := ![e8C_1070, e8C_1476, e8C_856, e8C_1477, e8C_435, e8C_1478, e8C_1397, e8C_279, e8C_714, e8C_278]
def e8Kt_719 : Fin 10 → Fin 10 → ℕ := ![e8K_1070, e8K_1476, e8K_856, e8K_1477, e8K_435, e8K_1478, e8K_1397, e8K_279, e8K_714, e8K_278]
theorem e8ok_719 : CheckData e8C_719 e8K_719 e8P_719 e8G_719 e8Ct_719 e8Kt_719 e8Q_719 e8H_719 := by
  decide +kernel
theorem e8ca_719 : e8cert.CheckAt ⟨719, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_719
def e8Ct_720 : Fin 10 → Mat 10 := ![e8C_841, e8C_279, e8C_841, e8C_1479, e8C_585, e8C_1480, e8C_1450, e8C_1476, e8C_280, e8C_585]
def e8Kt_720 : Fin 10 → Fin 10 → ℕ := ![e8K_841, e8K_279, e8K_841, e8K_1479, e8K_585, e8K_1480, e8K_1450, e8K_1476, e8K_280, e8K_585]
theorem e8ok_720 : CheckData e8C_720 e8K_720 e8P_720 e8G_720 e8Ct_720 e8Kt_720 e8Q_720 e8H_720 := by
  decide +kernel
theorem e8ca_720 : e8cert.CheckAt ⟨720, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_720
def e8Ct_721 : Fin 10 → Mat 10 := ![e8C_1481, e8C_1479, e8C_1482, e8C_279, e8C_907, e8C_1483, e8C_1451, e8C_1477, e8C_281, e8C_647]
def e8Kt_721 : Fin 10 → Fin 10 → ℕ := ![e8K_1481, e8K_1479, e8K_1482, e8K_279, e8K_907, e8K_1483, e8K_1451, e8K_1477, e8K_281, e8K_647]
theorem e8ok_721 : CheckData e8C_721 e8K_721 e8P_721 e8G_721 e8Ct_721 e8Kt_721 e8Q_721 e8H_721 := by
  decide +kernel
theorem e8ca_721 : e8cert.CheckAt ⟨721, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_721
def e8Ct_722 : Fin 10 → Mat 10 := ![e8C_1064, e8C_1480, e8C_1484, e8C_1483, e8C_428, e8C_279, e8C_1485, e8C_1478, e8C_282, e8C_695]
def e8Kt_722 : Fin 10 → Fin 10 → ℕ := ![e8K_1064, e8K_1480, e8K_1484, e8K_1483, e8K_428, e8K_279, e8K_1485, e8K_1478, e8K_282, e8K_695]
theorem e8ok_722 : CheckData e8C_722 e8K_722 e8P_722 e8G_722 e8Ct_722 e8Kt_722 e8Q_722 e8H_722 := by
  decide +kernel
theorem e8ca_722 : e8cert.CheckAt ⟨722, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_722
def e8Ct_723 : Fin 10 → Mat 10 := ![e8C_1486, e8C_281, e8C_1487, e8C_280, e8C_1171, e8C_1488, e8C_1453, e8C_1469, e8C_1479, e8C_1176]
def e8Kt_723 : Fin 10 → Fin 10 → ℕ := ![e8K_1486, e8K_281, e8K_1487, e8K_280, e8K_1171, e8K_1488, e8K_1453, e8K_1469, e8K_1479, e8K_1176]
theorem e8ok_723 : CheckData e8C_723 e8K_723 e8P_723 e8G_723 e8Ct_723 e8Kt_723 e8Q_723 e8H_723 := by
  decide +kernel
theorem e8ca_723 : e8cert.CheckAt ⟨723, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_723
def e8Ct_724 : Fin 10 → Mat 10 := ![e8C_838, e8C_282, e8C_1489, e8C_1488, e8C_582, e8C_280, e8C_1490, e8C_1470, e8C_1480, e8C_1180]
def e8Kt_724 : Fin 10 → Fin 10 → ℕ := ![e8K_838, e8K_282, e8K_1489, e8K_1488, e8K_582, e8K_280, e8K_1490, e8K_1470, e8K_1480, e8K_1180]
theorem e8ok_724 : CheckData e8C_724 e8K_724 e8P_724 e8G_724 e8Ct_724 e8Kt_724 e8Q_724 e8H_724 := by
  decide +kernel
theorem e8ca_724 : e8cert.CheckAt ⟨724, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_724
def e8Ct_725 : Fin 10 → Mat 10 := ![e8C_281, e8C_1486, e8C_1371, e8C_490, e8C_455, e8C_1491, e8C_1455, e8C_1471, e8C_1481, e8C_648]
def e8Kt_725 : Fin 10 → Fin 10 → ℕ := ![e8K_281, e8K_1486, e8K_1371, e8K_490, e8K_455, e8K_1491, e8K_1455, e8K_1471, e8K_1481, e8K_648]
theorem e8ok_725 : CheckData e8C_725 e8K_725 e8P_725 e8G_725 e8Ct_725 e8Kt_725 e8Q_725 e8H_725 := by
  decide +kernel
theorem e8ca_725 : e8cert.CheckAt ⟨725, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_725
def e8Ct_726 : Fin 10 → Mat 10 := ![e8C_1371, e8C_1487, e8C_281, e8C_340, e8C_634, e8C_1492, e8C_1456, e8C_1472, e8C_1482, e8C_304]
def e8Kt_726 : Fin 10 → Fin 10 → ℕ := ![e8K_1371, e8K_1487, e8K_281, e8K_340, e8K_634, e8K_1492, e8K_1456, e8K_1472, e8K_1482, e8K_304]
theorem e8ok_726 : CheckData e8C_726 e8K_726 e8P_726 e8G_726 e8Ct_726 e8Kt_726 e8Q_726 e8H_726 := by
  decide +kernel
theorem e8ca_726 : e8cert.CheckAt ⟨726, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_726
def e8Ct_727 : Fin 10 → Mat 10 := ![e8C_1491, e8C_1488, e8C_1493, e8C_282, e8C_904, e8C_281, e8C_1494, e8C_1473, e8C_1483, e8C_1324]
def e8Kt_727 : Fin 10 → Fin 10 → ℕ := ![e8K_1491, e8K_1488, e8K_1493, e8K_282, e8K_904, e8K_281, e8K_1494, e8K_1473, e8K_1483, e8K_1324]
theorem e8ok_727 : CheckData e8C_727 e8K_727 e8P_727 e8G_727 e8Ct_727 e8Kt_727 e8Q_727 e8H_727 := by
  decide +kernel
theorem e8ca_727 : e8cert.CheckAt ⟨727, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_727
def e8Ct_728 : Fin 10 → Mat 10 := ![e8C_1409, e8C_1489, e8C_282, e8C_1495, e8C_429, e8C_341, e8C_1496, e8C_1474, e8C_1484, e8C_373]
def e8Kt_728 : Fin 10 → Fin 10 → ℕ := ![e8K_1409, e8K_1489, e8K_282, e8K_1495, e8K_429, e8K_341, e8K_1496, e8K_1474, e8K_1484, e8K_373]
theorem e8ok_728 : CheckData e8C_728 e8K_728 e8P_728 e8G_728 e8Ct_728 e8Kt_728 e8Q_728 e8H_728 := by
  decide +kernel
theorem e8ca_728 : e8cert.CheckAt ⟨728, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_728
def e8Ct_729 : Fin 10 → Mat 10 := ![e8C_1062, e8C_1490, e8C_1497, e8C_1494, e8C_426, e8C_709, e8C_282, e8C_1498, e8C_1485, e8C_698]
def e8Kt_729 : Fin 10 → Fin 10 → ℕ := ![e8K_1062, e8K_1490, e8K_1497, e8K_1494, e8K_426, e8K_709, e8K_282, e8K_1498, e8K_1485, e8K_698]
theorem e8ok_729 : CheckData e8C_729 e8K_729 e8P_729 e8G_729 e8Ct_729 e8Kt_729 e8Q_729 e8H_729 := by
  decide +kernel
theorem e8ca_729 : e8cert.CheckAt ⟨729, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_729
def e8Ct_730 : Fin 10 → Mat 10 := ![e8C_651, e8C_1207, e8C_1499, e8C_283, e8C_926, e8C_951, e8C_1500, e8C_1501, e8C_1502, e8C_1503]
def e8Kt_730 : Fin 10 → Fin 10 → ℕ := ![e8K_651, e8K_1207, e8K_1499, e8K_283, e8K_926, e8K_951, e8K_1500, e8K_1501, e8K_1502, e8K_1503]
theorem e8ok_730 : CheckData e8C_730 e8K_730 e8P_730 e8G_730 e8Ct_730 e8Kt_730 e8Q_730 e8H_730 := by
  decide +kernel
theorem e8ca_730 : e8cert.CheckAt ⟨730, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_730
def e8Ct_731 : Fin 10 → Mat 10 := ![e8C_284, e8C_1208, e8C_710, e8C_1500, e8C_965, e8C_952, e8C_283, e8C_1418, e8C_1443, e8C_1464]
def e8Kt_731 : Fin 10 → Fin 10 → ℕ := ![e8K_284, e8K_1208, e8K_710, e8K_1500, e8K_965, e8K_952, e8K_283, e8K_1418, e8K_1443, e8K_1464]
theorem e8ok_731 : CheckData e8C_731 e8K_731 e8P_731 e8G_731 e8Ct_731 e8Kt_731 e8Q_731 e8H_731 := by
  decide +kernel
theorem e8ca_731 : e8cert.CheckAt ⟨731, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_731
def e8Ct_732 : Fin 10 → Mat 10 := ![e8C_285, e8C_1209, e8C_752, e8C_1501, e8C_437, e8C_948, e8C_1504, e8C_283, e8C_1505, e8C_974]
def e8Kt_732 : Fin 10 → Fin 10 → ℕ := ![e8K_285, e8K_1209, e8K_752, e8K_1501, e8K_437, e8K_948, e8K_1504, e8K_283, e8K_1505, e8K_974]
theorem e8ok_732 : CheckData e8C_732 e8K_732 e8P_732 e8G_732 e8Ct_732 e8Kt_732 e8Q_732 e8H_732 := by
  decide +kernel
theorem e8ca_732 : e8cert.CheckAt ⟨732, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_732
def e8Ct_733 : Fin 10 → Mat 10 := ![e8C_286, e8C_1210, e8C_762, e8C_1502, e8C_438, e8C_950, e8C_1443, e8C_1506, e8C_283, e8C_983]
def e8Kt_733 : Fin 10 → Fin 10 → ℕ := ![e8K_286, e8K_1210, e8K_762, e8K_1502, e8K_438, e8K_950, e8K_1443, e8K_1506, e8K_283, e8K_983]
theorem e8ok_733 : CheckData e8C_733 e8K_733 e8P_733 e8G_733 e8Ct_733 e8Kt_733 e8Q_733 e8H_733 := by
  decide +kernel
theorem e8ca_733 : e8cert.CheckAt ⟨733, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_733
def e8Ct_734 : Fin 10 → Mat 10 := ![e8C_1418, e8C_1211, e8C_389, e8C_1330, e8C_746, e8C_688, e8C_737, e8C_284, e8C_1507, e8C_1508]
def e8Kt_734 : Fin 10 → Fin 10 → ℕ := ![e8K_1418, e8K_1211, e8K_389, e8K_1330, e8K_746, e8K_688, e8K_737, e8K_284, e8K_1507, e8K_1508]
theorem e8ok_734 : CheckData e8C_734 e8K_734 e8P_734 e8G_734 e8Ct_734 e8Kt_734 e8Q_734 e8H_734 := by
  decide +kernel
theorem e8ca_734 : e8cert.CheckAt ⟨734, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_734
def e8Ct_735 : Fin 10 → Mat 10 := ![e8C_1443, e8C_1212, e8C_390, e8C_1331, e8C_747, e8C_689, e8C_286, e8C_1509, e8C_284, e8C_1510]
def e8Kt_735 : Fin 10 → Fin 10 → ℕ := ![e8K_1443, e8K_1212, e8K_390, e8K_1331, e8K_747, e8K_689, e8K_286, e8K_1509, e8K_284, e8K_1510]
theorem e8ok_735 : CheckData e8C_735 e8K_735 e8P_735 e8G_735 e8Ct_735 e8Kt_735 e8Q_735 e8H_735 := by
  decide +kernel
theorem e8ca_735 : e8cert.CheckAt ⟨735, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_735
def e8Ct_736 : Fin 10 → Mat 10 := ![e8C_1464, e8C_1511, e8C_901, e8C_1512, e8C_748, e8C_690, e8C_744, e8C_1513, e8C_1510, e8C_284]
def e8Kt_736 : Fin 10 → Fin 10 → ℕ := ![e8K_1464, e8K_1511, e8K_901, e8K_1512, e8K_748, e8K_690, e8K_744, e8K_1513, e8K_1510, e8K_284]
theorem e8ok_736 : CheckData e8C_736 e8K_736 e8P_736 e8G_736 e8Ct_736 e8Kt_736 e8Q_736 e8H_736 := by
  decide +kernel
theorem e8ca_736 : e8cert.CheckAt ⟨736, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_736
def e8Ct_737 : Fin 10 → Mat 10 := ![e8C_1504, e8C_1214, e8C_392, e8C_1333, e8C_752, e8C_691, e8C_285, e8C_734, e8C_1514, e8C_1504]
def e8Kt_737 : Fin 10 → Fin 10 → ℕ := ![e8K_1504, e8K_1214, e8K_392, e8K_1333, e8K_752, e8K_691, e8K_285, e8K_734, e8K_1514, e8K_1504]
theorem e8ok_737 : CheckData e8C_737 e8K_737 e8P_737 e8G_737 e8Ct_737 e8Kt_737 e8Q_737 e8H_737 := by
  decide +kernel
theorem e8ca_737 : e8cert.CheckAt ⟨737, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_737
def e8Ct_738 : Fin 10 → Mat 10 := ![e8C_1505, e8C_1215, e8C_393, e8C_1334, e8C_292, e8C_692, e8C_1515, e8C_740, e8C_285, e8C_1516]
def e8Kt_738 : Fin 10 → Fin 10 → ℕ := ![e8K_1505, e8K_1215, e8K_393, e8K_1334, e8K_292, e8K_692, e8K_1515, e8K_740, e8K_285, e8K_1516]
theorem e8ok_738 : CheckData e8C_738 e8K_738 e8P_738 e8G_738 e8Ct_738 e8Kt_738 e8Q_738 e8H_738 := by
  decide +kernel
theorem e8ca_738 : e8cert.CheckAt ⟨738, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_738
def e8Ct_739 : Fin 10 → Mat 10 := ![e8C_974, e8C_1517, e8C_752, e8C_1518, e8C_437, e8C_693, e8C_1519, e8C_287, e8C_1516, e8C_285]
def e8Kt_739 : Fin 10 → Fin 10 → ℕ := ![e8K_974, e8K_1517, e8K_752, e8K_1518, e8K_437, e8K_693, e8K_1519, e8K_287, e8K_1516, e8K_285]
theorem e8ok_739 : CheckData e8C_739 e8K_739 e8P_739 e8G_739 e8Ct_739 e8Kt_739 e8Q_739 e8H_739 := by
  decide +kernel
theorem e8ca_739 : e8cert.CheckAt ⟨739, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_739
def e8Ct_740 : Fin 10 → Mat 10 := ![e8C_1506, e8C_1216, e8C_394, e8C_1336, e8C_293, e8C_694, e8C_851, e8C_286, e8C_738, e8C_1520]
def e8Kt_740 : Fin 10 → Fin 10 → ℕ := ![e8K_1506, e8K_1216, e8K_394, e8K_1336, e8K_293, e8K_694, e8K_851, e8K_286, e8K_738, e8K_1520]
theorem e8ok_740 : CheckData e8C_740 e8K_740 e8P_740 e8G_740 e8Ct_740 e8Kt_740 e8Q_740 e8H_740 := by
  decide +kernel
theorem e8ca_740 : e8cert.CheckAt ⟨740, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_740
def e8Ct_741 : Fin 10 → Mat 10 := ![e8C_983, e8C_1521, e8C_762, e8C_1522, e8C_438, e8C_695, e8C_1523, e8C_1520, e8C_287, e8C_286]
def e8Kt_741 : Fin 10 → Fin 10 → ℕ := ![e8K_983, e8K_1521, e8K_762, e8K_1522, e8K_438, e8K_695, e8K_1523, e8K_1520, e8K_287, e8K_286]
theorem e8ok_741 : CheckData e8C_741 e8K_741 e8P_741 e8G_741 e8Ct_741 e8Kt_741 e8Q_741 e8H_741 := by
  decide +kernel
theorem e8ca_741 : e8cert.CheckAt ⟨741, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_741
def e8Ct_742 : Fin 10 → Mat 10 := ![e8C_899, e8C_287, e8C_899, e8C_1524, e8C_596, e8C_696, e8C_1525, e8C_1517, e8C_1521, e8C_596]
def e8Kt_742 : Fin 10 → Fin 10 → ℕ := ![e8K_899, e8K_287, e8K_899, e8K_1524, e8K_596, e8K_696, e8K_1525, e8K_1517, e8K_1521, e8K_596]
theorem e8ok_742 : CheckData e8C_742 e8K_742 e8P_742 e8G_742 e8Ct_742 e8Kt_742 e8Q_742 e8H_742 := by
  decide +kernel
theorem e8ca_742 : e8cert.CheckAt ⟨742, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_742
def e8Ct_743 : Fin 10 → Mat 10 := ![e8C_1526, e8C_1524, e8C_1527, e8C_287, e8C_922, e8C_697, e8C_1528, e8C_1518, e8C_1522, e8C_655]
def e8Kt_743 : Fin 10 → Fin 10 → ℕ := ![e8K_1526, e8K_1524, e8K_1527, e8K_287, e8K_922, e8K_697, e8K_1528, e8K_1518, e8K_1522, e8K_655]
theorem e8ok_743 : CheckData e8C_743 e8K_743 e8P_743 e8G_743 e8Ct_743 e8Kt_743 e8Q_743 e8H_743 := by
  decide +kernel
theorem e8ca_743 : e8cert.CheckAt ⟨743, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_743
def e8Ct_744 : Fin 10 → Mat 10 := ![e8C_959, e8C_1525, e8C_1406, e8C_1528, e8C_436, e8C_698, e8C_287, e8C_1529, e8C_1523, e8C_736]
def e8Kt_744 : Fin 10 → Fin 10 → ℕ := ![e8K_959, e8K_1525, e8K_1406, e8K_1528, e8K_436, e8K_698, e8K_287, e8K_1529, e8K_1523, e8K_736]
theorem e8ok_744 : CheckData e8C_744 e8K_744 e8P_744 e8G_744 e8Ct_744 e8Kt_744 e8Q_744 e8H_744 := by
  decide +kernel
theorem e8ca_744 : e8cert.CheckAt ⟨744, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_744
def e8Ct_745 : Fin 10 → Mat 10 := ![e8C_288, e8C_1217, e8C_758, e8C_1530, e8C_439, e8C_756, e8C_965, e8C_1438, e8C_1531, e8C_979]
def e8Kt_745 : Fin 10 → Fin 10 → ℕ := ![e8K_288, e8K_1217, e8K_758, e8K_1530, e8K_439, e8K_756, e8K_965, e8K_1438, e8K_1531, e8K_979]
theorem e8ok_745 : CheckData e8C_745 e8K_745 e8P_745 e8G_745 e8Ct_745 e8Kt_745 e8Q_745 e8H_745 := by
  decide +kernel
theorem e8ca_745 : e8cert.CheckAt ⟨745, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_745
def e8Ct_746 : Fin 10 → Mat 10 := ![e8C_1438, e8C_1218, e8C_396, e8C_1342, e8C_749, e8C_757, e8C_734, e8C_288, e8C_1532, e8C_1533]
def e8Kt_746 : Fin 10 → Fin 10 → ℕ := ![e8K_1438, e8K_1218, e8K_396, e8K_1342, e8K_749, e8K_757, e8K_734, e8K_288, e8K_1532, e8K_1533]
theorem e8ok_746 : CheckData e8C_746 e8K_746 e8P_746 e8G_746 e8Ct_746 e8Kt_746 e8Q_746 e8H_746 := by
  decide +kernel
theorem e8ca_746 : e8cert.CheckAt ⟨746, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_746
def e8Ct_747 : Fin 10 → Mat 10 := ![e8C_1531, e8C_1219, e8C_397, e8C_1343, e8C_290, e8C_758, e8C_735, e8C_1534, e8C_288, e8C_1531]
def e8Kt_747 : Fin 10 → Fin 10 → ℕ := ![e8K_1531, e8K_1219, e8K_397, e8K_1343, e8K_290, e8K_758, e8K_735, e8K_1534, e8K_288, e8K_1531]
theorem e8ok_747 : CheckData e8C_747 e8K_747 e8P_747 e8G_747 e8Ct_747 e8Kt_747 e8Q_747 e8H_747 := by
  decide +kernel
theorem e8ca_747 : e8cert.CheckAt ⟨747, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_747
def e8Ct_748 : Fin 10 → Mat 10 := ![e8C_979, e8C_1535, e8C_758, e8C_1536, e8C_439, e8C_756, e8C_736, e8C_1537, e8C_1531, e8C_288]
def e8Kt_748 : Fin 10 → Fin 10 → ℕ := ![e8K_979, e8K_1535, e8K_758, e8K_1536, e8K_439, e8K_756, e8K_736, e8K_1537, e8K_1531, e8K_288]
theorem e8ok_748 : CheckData e8C_748 e8K_748 e8P_748 e8G_748 e8Ct_748 e8Kt_748 e8Q_748 e8H_748 := by
  decide +kernel
theorem e8ca_748 : e8cert.CheckAt ⟨748, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_748
def e8Ct_749 : Fin 10 → Mat 10 := ![e8C_1516, e8C_1220, e8C_398, e8C_1345, e8C_289, e8C_759, e8C_752, e8C_746, e8C_1538, e8C_1505]
def e8Kt_749 : Fin 10 → Fin 10 → ℕ := ![e8K_1516, e8K_1220, e8K_398, e8K_1345, e8K_289, e8K_759, e8K_752, e8K_746, e8K_1538, e8K_1505]
theorem e8ok_749 : CheckData e8C_749 e8K_749 e8P_749 e8G_749 e8Ct_749 e8Kt_749 e8Q_749 e8H_749 := by
  decide +kernel
theorem e8ca_749 : e8cert.CheckAt ⟨749, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_749

theorem e8chunk14 : ∀ (i : ℕ) (h : i < 5739), 700 ≤ i → i < 750 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_700, e8ca_701, e8ca_702, e8ca_703, e8ca_704, e8ca_705, e8ca_706, e8ca_707, e8ca_708, e8ca_709, e8ca_710, e8ca_711, e8ca_712, e8ca_713, e8ca_714, e8ca_715, e8ca_716, e8ca_717, e8ca_718, e8ca_719, e8ca_720, e8ca_721, e8ca_722, e8ca_723, e8ca_724, e8ca_725, e8ca_726, e8ca_727, e8ca_728, e8ca_729, e8ca_730, e8ca_731, e8ca_732, e8ca_733, e8ca_734, e8ca_735, e8ca_736, e8ca_737, e8ca_738, e8ca_739, e8ca_740, e8ca_741, e8ca_742, e8ca_743, e8ca_744, e8ca_745, e8ca_746, e8ca_747, e8ca_748, e8ca_749]

end QuiverMutation.COQ3
