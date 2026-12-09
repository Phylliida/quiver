import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 650–699 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_650 : Fin 10 → Mat 10 := ![e8C_1321, e8C_1322, e8C_1323, e8C_1324, e8C_616, e8C_251, e8C_1325, e8C_1314, e8C_1319, e8C_638]
def e8Kt_650 : Fin 10 → Fin 10 → ℕ := ![e8K_1321, e8K_1322, e8K_1323, e8K_1324, e8K_616, e8K_251, e8K_1325, e8K_1314, e8K_1319, e8K_638]
theorem e8ok_650 : CheckData e8C_650 e8K_650 e8P_650 e8G_650 e8Ct_650 e8Kt_650 e8Q_650 e8H_650 := by
  decide +kernel
theorem e8ca_650 : e8cert.CheckAt ⟨650, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_650
def e8Ct_651 : Fin 10 → Mat 10 := ![e8C_252, e8C_1150, e8C_804, e8C_730, e8C_620, e8C_1240, e8C_1326, e8C_1327, e8C_1328, e8C_1329]
def e8Kt_651 : Fin 10 → Fin 10 → ℕ := ![e8K_252, e8K_1150, e8K_804, e8K_730, e8K_620, e8K_1240, e8K_1326, e8K_1327, e8K_1328, e8K_1329]
theorem e8ok_651 : CheckData e8C_651 e8K_651 e8P_651 e8G_651 e8Ct_651 e8Kt_651 e8Q_651 e8H_651 := by
  decide +kernel
theorem e8ca_651 : e8cert.CheckAt ⟨651, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_651
def e8Ct_652 : Fin 10 → Mat 10 := ![e8C_1326, e8C_1151, e8C_320, e8C_284, e8C_656, e8C_635, e8C_252, e8C_1330, e8C_1331, e8C_1332]
def e8Kt_652 : Fin 10 → Fin 10 → ℕ := ![e8K_1326, e8K_1151, e8K_320, e8K_284, e8K_656, e8K_635, e8K_252, e8K_1330, e8K_1331, e8K_1332]
theorem e8ok_652 : CheckData e8C_652 e8K_652 e8P_652 e8G_652 e8Ct_652 e8Kt_652 e8Q_652 e8H_652 := by
  decide +kernel
theorem e8ca_652 : e8cert.CheckAt ⟨652, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_652
def e8Ct_653 : Fin 10 → Mat 10 := ![e8C_1327, e8C_1152, e8C_321, e8C_285, e8C_254, e8C_636, e8C_1333, e8C_252, e8C_1334, e8C_1335]
def e8Kt_653 : Fin 10 → Fin 10 → ℕ := ![e8K_1327, e8K_1152, e8K_321, e8K_285, e8K_254, e8K_636, e8K_1333, e8K_252, e8K_1334, e8K_1335]
theorem e8ok_653 : CheckData e8C_653 e8K_653 e8P_653 e8G_653 e8Ct_653 e8Kt_653 e8Q_653 e8H_653 := by
  decide +kernel
theorem e8ca_653 : e8cert.CheckAt ⟨653, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_653
def e8Ct_654 : Fin 10 → Mat 10 := ![e8C_1328, e8C_1153, e8C_322, e8C_286, e8C_255, e8C_637, e8C_1331, e8C_1336, e8C_252, e8C_1337]
def e8Kt_654 : Fin 10 → Fin 10 → ℕ := ![e8K_1328, e8K_1153, e8K_322, e8K_286, e8K_255, e8K_637, e8K_1331, e8K_1336, e8K_252, e8K_1337]
theorem e8ok_654 : CheckData e8C_654 e8K_654 e8P_654 e8G_654 e8Ct_654 e8Kt_654 e8Q_654 e8H_654 := by
  decide +kernel
theorem e8ca_654 : e8cert.CheckAt ⟨654, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_654
def e8Ct_655 : Fin 10 → Mat 10 := ![e8C_1338, e8C_1339, e8C_804, e8C_743, e8C_620, e8C_638, e8C_1340, e8C_1335, e8C_1337, e8C_252]
def e8Kt_655 : Fin 10 → Fin 10 → ℕ := ![e8K_1338, e8K_1339, e8K_804, e8K_743, e8K_620, e8K_638, e8K_1340, e8K_1335, e8K_1337, e8K_252]
theorem e8ok_655 : CheckData e8C_655 e8K_655 e8P_655 e8G_655 e8Ct_655 e8Kt_655 e8Q_655 e8H_655 := by
  decide +kernel
theorem e8ca_655 : e8cert.CheckAt ⟨655, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_655
def e8Ct_656 : Fin 10 → Mat 10 := ![e8C_1341, e8C_1155, e8C_323, e8C_288, e8C_253, e8C_662, e8C_652, e8C_1342, e8C_1343, e8C_1344]
def e8Kt_656 : Fin 10 → Fin 10 → ℕ := ![e8K_1341, e8K_1155, e8K_323, e8K_288, e8K_253, e8K_662, e8K_652, e8K_1342, e8K_1343, e8K_1344]
theorem e8ok_656 : CheckData e8C_656 e8K_656 e8P_656 e8G_656 e8Ct_656 e8Kt_656 e8Q_656 e8H_656 := by
  decide +kernel
theorem e8ca_656 : e8cert.CheckAt ⟨656, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_656
def e8Ct_657 : Fin 10 → Mat 10 := ![e8C_1255, e8C_1156, e8C_324, e8C_289, e8C_1345, e8C_663, e8C_659, e8C_253, e8C_1346, e8C_1255]
def e8Kt_657 : Fin 10 → Fin 10 → ℕ := ![e8K_1255, e8K_1156, e8K_324, e8K_289, e8K_1345, e8K_663, e8K_659, e8K_253, e8K_1346, e8K_1255]
theorem e8ok_657 : CheckData e8C_657 e8K_657 e8P_657 e8G_657 e8Ct_657 e8Kt_657 e8Q_657 e8H_657 := by
  decide +kernel
theorem e8ca_657 : e8cert.CheckAt ⟨657, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_657
def e8Ct_658 : Fin 10 → Mat 10 := ![e8C_1256, e8C_1157, e8C_325, e8C_290, e8C_1343, e8C_664, e8C_255, e8C_1347, e8C_253, e8C_1256]
def e8Kt_658 : Fin 10 → Fin 10 → ℕ := ![e8K_1256, e8K_1157, e8K_325, e8K_290, e8K_1343, e8K_664, e8K_255, e8K_1347, e8K_253, e8K_1256]
theorem e8ok_658 : CheckData e8C_658 e8K_658 e8P_658 e8G_658 e8Ct_658 e8Kt_658 e8Q_658 e8H_658 := by
  decide +kernel
theorem e8ca_658 : e8cert.CheckAt ⟨658, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_658
def e8Ct_659 : Fin 10 → Mat 10 := ![e8C_1257, e8C_1158, e8C_326, e8C_291, e8C_1348, e8C_668, e8C_254, e8C_657, e8C_1349, e8C_1257]
def e8Kt_659 : Fin 10 → Fin 10 → ℕ := ![e8K_1257, e8K_1158, e8K_326, e8K_291, e8K_1348, e8K_668, e8K_254, e8K_657, e8K_1349, e8K_1257]
theorem e8ok_659 : CheckData e8C_659 e8K_659 e8P_659 e8G_659 e8Ct_659 e8Kt_659 e8Q_659 e8H_659 := by
  decide +kernel
theorem e8ca_659 : e8cert.CheckAt ⟨659, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_659
def e8Ct_660 : Fin 10 → Mat 10 := ![e8C_1258, e8C_1159, e8C_327, e8C_292, e8C_1334, e8C_260, e8C_1350, e8C_661, e8C_254, e8C_1258]
def e8Kt_660 : Fin 10 → Fin 10 → ℕ := ![e8K_1258, e8K_1159, e8K_327, e8K_292, e8K_1334, e8K_260, e8K_1350, e8K_661, e8K_254, e8K_1258]
theorem e8ok_660 : CheckData e8C_660 e8K_660 e8P_660 e8G_660 e8Ct_660 e8Kt_660 e8Q_660 e8H_660 := by
  decide +kernel
theorem e8ca_660 : e8cert.CheckAt ⟨660, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_660
def e8Ct_661 : Fin 10 → Mat 10 := ![e8C_1259, e8C_1160, e8C_328, e8C_293, e8C_1336, e8C_261, e8C_1351, e8C_255, e8C_660, e8C_1259]
def e8Kt_661 : Fin 10 → Fin 10 → ℕ := ![e8K_1259, e8K_1160, e8K_328, e8K_293, e8K_1336, e8K_261, e8K_1351, e8K_255, e8K_660, e8K_1259]
theorem e8ok_661 : CheckData e8C_661 e8K_661 e8P_661 e8G_661 e8Ct_661 e8Kt_661 e8Q_661 e8H_661 := by
  decide +kernel
theorem e8ca_661 : e8cert.CheckAt ⟨661, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_661
def e8Ct_662 : Fin 10 → Mat 10 := ![e8C_1352, e8C_1161, e8C_329, e8C_294, e8C_256, e8C_639, e8C_656, e8C_1353, e8C_1354, e8C_1355]
def e8Kt_662 : Fin 10 → Fin 10 → ℕ := ![e8K_1352, e8K_1161, e8K_329, e8K_294, e8K_256, e8K_639, e8K_656, e8K_1353, e8K_1354, e8K_1355]
theorem e8ok_662 : CheckData e8C_662 e8K_662 e8P_662 e8G_662 e8Ct_662 e8Kt_662 e8Q_662 e8H_662 := by
  decide +kernel
theorem e8ca_662 : e8cert.CheckAt ⟨662, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_662
def e8Ct_663 : Fin 10 → Mat 10 := ![e8C_1261, e8C_1162, e8C_330, e8C_295, e8C_1356, e8C_665, e8C_657, e8C_256, e8C_1357, e8C_1261]
def e8Kt_663 : Fin 10 → Fin 10 → ℕ := ![e8K_1261, e8K_1162, e8K_330, e8K_295, e8K_1356, e8K_665, e8K_657, e8K_256, e8K_1357, e8K_1261]
theorem e8ok_663 : CheckData e8C_663 e8K_663 e8P_663 e8G_663 e8Ct_663 e8Kt_663 e8Q_663 e8H_663 := by
  decide +kernel
theorem e8ca_663 : e8cert.CheckAt ⟨663, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_663
def e8Ct_664 : Fin 10 → Mat 10 := ![e8C_1262, e8C_1163, e8C_331, e8C_296, e8C_1354, e8C_258, e8C_658, e8C_1358, e8C_256, e8C_1262]
def e8Kt_664 : Fin 10 → Fin 10 → ℕ := ![e8K_1262, e8K_1163, e8K_331, e8K_296, e8K_1354, e8K_258, e8K_658, e8K_1358, e8K_256, e8K_1262]
theorem e8ok_664 : CheckData e8C_664 e8K_664 e8P_664 e8G_664 e8Ct_664 e8Kt_664 e8Q_664 e8H_664 := by
  decide +kernel
theorem e8ca_664 : e8cert.CheckAt ⟨664, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_664
def e8Ct_665 : Fin 10 → Mat 10 := ![e8C_1263, e8C_1164, e8C_332, e8C_297, e8C_1359, e8C_257, e8C_668, e8C_663, e8C_1360, e8C_1263]
def e8Kt_665 : Fin 10 → Fin 10 → ℕ := ![e8K_1263, e8K_1164, e8K_332, e8K_297, e8K_1359, e8K_257, e8K_668, e8K_663, e8K_1360, e8K_1263]
theorem e8ok_665 : CheckData e8C_665 e8K_665 e8P_665 e8G_665 e8Ct_665 e8Kt_665 e8Q_665 e8H_665 := by
  decide +kernel
theorem e8ca_665 : e8cert.CheckAt ⟨665, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_665
def e8Ct_666 : Fin 10 → Mat 10 := ![e8C_1264, e8C_1165, e8C_333, e8C_298, e8C_1300, e8C_1361, e8C_669, e8C_667, e8C_257, e8C_1264]
def e8Kt_666 : Fin 10 → Fin 10 → ℕ := ![e8K_1264, e8K_1165, e8K_333, e8K_298, e8K_1300, e8K_1361, e8K_669, e8K_667, e8K_257, e8K_1264]
theorem e8ok_666 : CheckData e8C_666 e8K_666 e8P_666 e8G_666 e8Ct_666 e8Kt_666 e8Q_666 e8H_666 := by
  decide +kernel
theorem e8ca_666 : e8cert.CheckAt ⟨666, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_666
def e8Ct_667 : Fin 10 → Mat 10 := ![e8C_1265, e8C_1166, e8C_334, e8C_299, e8C_1302, e8C_1362, e8C_671, e8C_258, e8C_666, e8C_1265]
def e8Kt_667 : Fin 10 → Fin 10 → ℕ := ![e8K_1265, e8K_1166, e8K_334, e8K_299, e8K_1302, e8K_1362, e8K_671, e8K_258, e8K_666, e8K_1265]
theorem e8ok_667 : CheckData e8C_667 e8K_667 e8P_667 e8G_667 e8Ct_667 e8Kt_667 e8Q_667 e8H_667 := by
  decide +kernel
theorem e8ca_667 : e8cert.CheckAt ⟨667, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_667
def e8Ct_668 : Fin 10 → Mat 10 := ![e8C_1266, e8C_1167, e8C_335, e8C_300, e8C_900, e8C_259, e8C_659, e8C_665, e8C_1363, e8C_1266]
def e8Kt_668 : Fin 10 → Fin 10 → ℕ := ![e8K_1266, e8K_1167, e8K_335, e8K_300, e8K_900, e8K_259, e8K_659, e8K_665, e8K_1363, e8K_1266]
theorem e8ok_668 : CheckData e8C_668 e8K_668 e8P_668 e8G_668 e8Ct_668 e8Kt_668 e8Q_668 e8H_668 := by
  decide +kernel
theorem e8ca_668 : e8cert.CheckAt ⟨668, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_668
def e8Ct_669 : Fin 10 → Mat 10 := ![e8C_1267, e8C_1168, e8C_336, e8C_301, e8C_1308, e8C_1364, e8C_670, e8C_666, e8C_259, e8C_1267]
def e8Kt_669 : Fin 10 → Fin 10 → ℕ := ![e8K_1267, e8K_1168, e8K_336, e8K_301, e8K_1308, e8K_1364, e8K_670, e8K_666, e8K_259, e8K_1267]
theorem e8ok_669 : CheckData e8C_669 e8K_669 e8P_669 e8G_669 e8Ct_669 e8Kt_669 e8Q_669 e8H_669 := by
  decide +kernel
theorem e8ca_669 : e8cert.CheckAt ⟨669, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_669
def e8Ct_670 : Fin 10 → Mat 10 := ![e8C_1268, e8C_1169, e8C_337, e8C_302, e8C_1310, e8C_1365, e8C_260, e8C_671, e8C_669, e8C_1268]
def e8Kt_670 : Fin 10 → Fin 10 → ℕ := ![e8K_1268, e8K_1169, e8K_337, e8K_302, e8K_1310, e8K_1365, e8K_260, e8K_671, e8K_669, e8K_1268]
theorem e8ok_670 : CheckData e8C_670 e8K_670 e8P_670 e8G_670 e8Ct_670 e8Kt_670 e8Q_670 e8H_670 := by
  decide +kernel
theorem e8ca_670 : e8cert.CheckAt ⟨670, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_670
def e8Ct_671 : Fin 10 → Mat 10 := ![e8C_1269, e8C_1170, e8C_338, e8C_303, e8C_1315, e8C_847, e8C_261, e8C_667, e8C_670, e8C_1269]
def e8Kt_671 : Fin 10 → Fin 10 → ℕ := ![e8K_1269, e8K_1170, e8K_338, e8K_303, e8K_1315, e8K_847, e8K_261, e8K_667, e8K_670, e8K_1269]
theorem e8ok_671 : CheckData e8C_671 e8K_671 e8P_671 e8G_671 e8Ct_671 e8Kt_671 e8Q_671 e8H_671 := by
  decide +kernel
theorem e8ca_671 : e8cert.CheckAt ⟨671, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_671
def e8Ct_672 : Fin 10 → Mat 10 := ![e8C_304, e8C_1366, e8C_262, e8C_340, e8C_648, e8C_1367, e8C_1368, e8C_1369, e8C_1370, e8C_1371]
def e8Kt_672 : Fin 10 → Fin 10 → ℕ := ![e8K_304, e8K_1366, e8K_262, e8K_340, e8K_648, e8K_1367, e8K_1368, e8K_1369, e8K_1370, e8K_1371]
theorem e8ok_672 : CheckData e8C_672 e8K_672 e8P_672 e8G_672 e8Ct_672 e8Kt_672 e8Q_672 e8H_672 := by
  decide +kernel
theorem e8ca_672 : e8cert.CheckAt ⟨672, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_672
def e8Ct_673 : Fin 10 → Mat 10 := ![e8C_630, e8C_1172, e8C_1367, e8C_263, e8C_1372, e8C_262, e8C_1373, e8C_1374, e8C_1375, e8C_1376]
def e8Kt_673 : Fin 10 → Fin 10 → ℕ := ![e8K_630, e8K_1172, e8K_1367, e8K_263, e8K_1372, e8K_262, e8K_1373, e8K_1374, e8K_1375, e8K_1376]
theorem e8ok_673 : CheckData e8C_673 e8K_673 e8P_673 e8G_673 e8Ct_673 e8Kt_673 e8Q_673 e8H_673 := by
  decide +kernel
theorem e8ca_673 : e8cert.CheckAt ⟨673, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_673
def e8Ct_674 : Fin 10 → Mat 10 := ![e8C_631, e8C_1173, e8C_1368, e8C_264, e8C_915, e8C_1377, e8C_262, e8C_1378, e8C_1379, e8C_1380]
def e8Kt_674 : Fin 10 → Fin 10 → ℕ := ![e8K_631, e8K_1173, e8K_1368, e8K_264, e8K_915, e8K_1377, e8K_262, e8K_1378, e8K_1379, e8K_1380]
theorem e8ok_674 : CheckData e8C_674 e8K_674 e8P_674 e8G_674 e8Ct_674 e8Kt_674 e8Q_674 e8H_674 := by
  decide +kernel
theorem e8ca_674 : e8cert.CheckAt ⟨674, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_674
def e8Ct_675 : Fin 10 → Mat 10 := ![e8C_632, e8C_1174, e8C_1369, e8C_265, e8C_918, e8C_1374, e8C_1381, e8C_262, e8C_1382, e8C_1383]
def e8Kt_675 : Fin 10 → Fin 10 → ℕ := ![e8K_632, e8K_1174, e8K_1369, e8K_265, e8K_918, e8K_1374, e8K_1381, e8K_262, e8K_1382, e8K_1383]
theorem e8ok_675 : CheckData e8C_675 e8K_675 e8P_675 e8G_675 e8Ct_675 e8Kt_675 e8Q_675 e8H_675 := by
  decide +kernel
theorem e8ca_675 : e8cert.CheckAt ⟨675, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_675
def e8Ct_676 : Fin 10 → Mat 10 := ![e8C_633, e8C_1175, e8C_1370, e8C_266, e8C_920, e8C_1375, e8C_1379, e8C_1384, e8C_262, e8C_1385]
def e8Kt_676 : Fin 10 → Fin 10 → ℕ := ![e8K_633, e8K_1175, e8K_1370, e8K_266, e8K_920, e8K_1375, e8K_1379, e8K_1384, e8K_262, e8K_1385]
theorem e8ok_676 : CheckData e8C_676 e8K_676 e8P_676 e8G_676 e8Ct_676 e8Kt_676 e8Q_676 e8H_676 := by
  decide +kernel
theorem e8ca_676 : e8cert.CheckAt ⟨676, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_676
def e8Ct_677 : Fin 10 → Mat 10 := ![e8C_634, e8C_1386, e8C_1371, e8C_490, e8C_455, e8C_1387, e8C_1380, e8C_1383, e8C_1385, e8C_262]
def e8Kt_677 : Fin 10 → Fin 10 → ℕ := ![e8K_634, e8K_1386, e8K_1371, e8K_490, e8K_455, e8K_1387, e8K_1380, e8K_1383, e8K_1385, e8K_262]
theorem e8ok_677 : CheckData e8C_677 e8K_677 e8P_677 e8G_677 e8Ct_677 e8Kt_677 e8Q_677 e8H_677 := by
  decide +kernel
theorem e8ca_677 : e8cert.CheckAt ⟨677, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_677
def e8Ct_678 : Fin 10 → Mat 10 := ![e8C_267, e8C_1177, e8C_848, e8C_1373, e8C_952, e8C_682, e8C_263, e8C_1388, e8C_1389, e8C_1390]
def e8Kt_678 : Fin 10 → Fin 10 → ℕ := ![e8K_267, e8K_1177, e8K_848, e8K_1373, e8K_952, e8K_682, e8K_263, e8K_1388, e8K_1389, e8K_1390]
theorem e8ok_678 : CheckData e8C_678 e8K_678 e8P_678 e8G_678 e8Ct_678 e8Kt_678 e8Q_678 e8H_678 := by
  decide +kernel
theorem e8ca_678 : e8cert.CheckAt ⟨678, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_678
def e8Ct_679 : Fin 10 → Mat 10 := ![e8C_268, e8C_1178, e8C_849, e8C_1374, e8C_948, e8C_265, e8C_1391, e8C_263, e8C_1392, e8C_1393]
def e8Kt_679 : Fin 10 → Fin 10 → ℕ := ![e8K_268, e8K_1178, e8K_849, e8K_1374, e8K_948, e8K_265, e8K_1391, e8K_263, e8K_1392, e8K_1393]
theorem e8ok_679 : CheckData e8C_679 e8K_679 e8P_679 e8G_679 e8Ct_679 e8Kt_679 e8Q_679 e8H_679 := by
  decide +kernel
theorem e8ca_679 : e8cert.CheckAt ⟨679, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_679
def e8Ct_680 : Fin 10 → Mat 10 := ![e8C_269, e8C_1179, e8C_850, e8C_1375, e8C_950, e8C_266, e8C_1389, e8C_1394, e8C_263, e8C_1395]
def e8Kt_680 : Fin 10 → Fin 10 → ℕ := ![e8K_269, e8K_1179, e8K_850, e8K_1375, e8K_950, e8K_266, e8K_1389, e8K_1394, e8K_263, e8K_1395]
theorem e8ok_680 : CheckData e8C_680 e8K_680 e8P_680 e8G_680 e8Ct_680 e8Kt_680 e8Q_680 e8H_680 := by
  decide +kernel
theorem e8ca_680 : e8cert.CheckAt ⟨680, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_680
def e8Ct_681 : Fin 10 → Mat 10 := ![e8C_270, e8C_1396, e8C_1397, e8C_1398, e8C_523, e8C_491, e8C_1399, e8C_1393, e8C_1395, e8C_263]
def e8Kt_681 : Fin 10 → Fin 10 → ℕ := ![e8K_270, e8K_1396, e8K_1397, e8K_1398, e8K_523, e8K_491, e8K_1399, e8K_1393, e8K_1395, e8K_263]
theorem e8ok_681 : CheckData e8C_681 e8K_681 e8P_681 e8G_681 e8Ct_681 e8Kt_681 e8Q_681 e8H_681 := by
  decide +kernel
theorem e8ca_681 : e8cert.CheckAt ⟨681, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_681
def e8Ct_682 : Fin 10 → Mat 10 := ![e8C_271, e8C_1181, e8C_851, e8C_1377, e8C_955, e8C_264, e8C_678, e8C_1400, e8C_1401, e8C_1402]
def e8Kt_682 : Fin 10 → Fin 10 → ℕ := ![e8K_271, e8K_1181, e8K_851, e8K_1377, e8K_955, e8K_264, e8K_678, e8K_1400, e8K_1401, e8K_1402]
theorem e8ok_682 : CheckData e8C_682 e8K_682 e8P_682 e8G_682 e8Ct_682 e8Kt_682 e8Q_682 e8H_682 := by
  decide +kernel
theorem e8ca_682 : e8cert.CheckAt ⟨682, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_682
def e8Ct_683 : Fin 10 → Mat 10 := ![e8C_272, e8C_1182, e8C_852, e8C_1378, e8C_431, e8C_1403, e8C_685, e8C_264, e8C_1404, e8C_1066]
def e8Kt_683 : Fin 10 → Fin 10 → ℕ := ![e8K_272, e8K_1182, e8K_852, e8K_1378, e8K_431, e8K_1403, e8K_685, e8K_264, e8K_1404, e8K_1066]
theorem e8ok_683 : CheckData e8C_683 e8K_683 e8P_683 e8G_683 e8Ct_683 e8Kt_683 e8Q_683 e8H_683 := by
  decide +kernel
theorem e8ca_683 : e8cert.CheckAt ⟨683, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_683
def e8Ct_684 : Fin 10 → Mat 10 := ![e8C_273, e8C_1183, e8C_853, e8C_1379, e8C_432, e8C_1401, e8C_266, e8C_1405, e8C_264, e8C_1067]
def e8Kt_684 : Fin 10 → Fin 10 → ℕ := ![e8K_273, e8K_1183, e8K_853, e8K_1379, e8K_432, e8K_1401, e8K_266, e8K_1405, e8K_264, e8K_1067]
theorem e8ok_684 : CheckData e8C_684 e8K_684 e8P_684 e8G_684 e8Ct_684 e8Kt_684 e8Q_684 e8H_684 := by
  decide +kernel
theorem e8ca_684 : e8cert.CheckAt ⟨684, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_684
def e8Ct_685 : Fin 10 → Mat 10 := ![e8C_275, e8C_1184, e8C_854, e8C_1381, e8C_433, e8C_1406, e8C_265, e8C_683, e8C_1407, e8C_1068]
def e8Kt_685 : Fin 10 → Fin 10 → ℕ := ![e8K_275, e8K_1184, e8K_854, e8K_1381, e8K_433, e8K_1406, e8K_265, e8K_683, e8K_1407, e8K_1068]
theorem e8ok_685 : CheckData e8C_685 e8K_685 e8P_685 e8G_685 e8Ct_685 e8Kt_685 e8Q_685 e8H_685 := by
  decide +kernel
theorem e8ca_685 : e8cert.CheckAt ⟨685, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_685
def e8Ct_686 : Fin 10 → Mat 10 := ![e8C_276, e8C_1185, e8C_855, e8C_1382, e8C_434, e8C_1392, e8C_1408, e8C_687, e8C_265, e8C_1069]
def e8Kt_686 : Fin 10 → Fin 10 → ℕ := ![e8K_276, e8K_1185, e8K_855, e8K_1382, e8K_434, e8K_1392, e8K_1408, e8K_687, e8K_265, e8K_1069]
theorem e8ok_686 : CheckData e8C_686 e8K_686 e8P_686 e8G_686 e8Ct_686 e8Kt_686 e8Q_686 e8H_686 := by
  decide +kernel
theorem e8ca_686 : e8cert.CheckAt ⟨686, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_686
def e8Ct_687 : Fin 10 → Mat 10 := ![e8C_278, e8C_1186, e8C_856, e8C_1384, e8C_435, e8C_1394, e8C_1409, e8C_266, e8C_686, e8C_1070]
def e8Kt_687 : Fin 10 → Fin 10 → ℕ := ![e8K_278, e8K_1186, e8K_856, e8K_1384, e8K_435, e8K_1394, e8K_1409, e8K_266, e8K_686, e8K_1070]
theorem e8ok_687 : CheckData e8C_687 e8K_687 e8P_687 e8G_687 e8Ct_687 e8Kt_687 e8Q_687 e8H_687 := by
  decide +kernel
theorem e8ca_687 : e8cert.CheckAt ⟨687, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_687
def e8Ct_688 : Fin 10 → Mat 10 := ![e8C_1388, e8C_1187, e8C_364, e8C_1285, e8C_734, e8C_699, e8C_691, e8C_267, e8C_1410, e8C_1411]
def e8Kt_688 : Fin 10 → Fin 10 → ℕ := ![e8K_1388, e8K_1187, e8K_364, e8K_1285, e8K_734, e8K_699, e8K_691, e8K_267, e8K_1410, e8K_1411]
theorem e8ok_688 : CheckData e8C_688 e8K_688 e8P_688 e8G_688 e8Ct_688 e8Kt_688 e8Q_688 e8H_688 := by
  decide +kernel
theorem e8ca_688 : e8cert.CheckAt ⟨688, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_688
def e8Ct_689 : Fin 10 → Mat 10 := ![e8C_1389, e8C_1188, e8C_365, e8C_1286, e8C_735, e8C_700, e8C_269, e8C_1412, e8C_267, e8C_1413]
def e8Kt_689 : Fin 10 → Fin 10 → ℕ := ![e8K_1389, e8K_1188, e8K_365, e8K_1286, e8K_735, e8K_700, e8K_269, e8K_1412, e8K_267, e8K_1413]
theorem e8ok_689 : CheckData e8C_689 e8K_689 e8P_689 e8G_689 e8Ct_689 e8Kt_689 e8Q_689 e8H_689 := by
  decide +kernel
theorem e8ca_689 : e8cert.CheckAt ⟨689, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_689
def e8Ct_690 : Fin 10 → Mat 10 := ![e8C_1390, e8C_1414, e8C_882, e8C_1415, e8C_736, e8C_701, e8C_698, e8C_1416, e8C_1413, e8C_267]
def e8Kt_690 : Fin 10 → Fin 10 → ℕ := ![e8K_1390, e8K_1414, e8K_882, e8K_1415, e8K_736, e8K_701, e8K_698, e8K_1416, e8K_1413, e8K_267]
theorem e8ok_690 : CheckData e8C_690 e8K_690 e8P_690 e8G_690 e8Ct_690 e8Kt_690 e8Q_690 e8H_690 := by
  decide +kernel
theorem e8ca_690 : e8cert.CheckAt ⟨690, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_690
def e8Ct_691 : Fin 10 → Mat 10 := ![e8C_1391, e8C_1190, e8C_367, e8C_1288, e8C_737, e8C_710, e8C_268, e8C_688, e8C_1417, e8C_1418]
def e8Kt_691 : Fin 10 → Fin 10 → ℕ := ![e8K_1391, e8K_1190, e8K_367, e8K_1288, e8K_737, e8K_710, e8K_268, e8K_688, e8K_1417, e8K_1418]
theorem e8ok_691 : CheckData e8C_691 e8K_691 e8P_691 e8G_691 e8Ct_691 e8Kt_691 e8Q_691 e8H_691 := by
  decide +kernel
theorem e8ca_691 : e8cert.CheckAt ⟨691, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_691
def e8Ct_692 : Fin 10 → Mat 10 := ![e8C_1392, e8C_1191, e8C_368, e8C_1289, e8C_738, e8C_276, e8C_1419, e8C_694, e8C_268, e8C_1420]
def e8Kt_692 : Fin 10 → Fin 10 → ℕ := ![e8K_1392, e8K_1191, e8K_368, e8K_1289, e8K_738, e8K_276, e8K_1419, e8K_694, e8K_268, e8K_1420]
theorem e8ok_692 : CheckData e8C_692 e8K_692 e8P_692 e8G_692 e8Ct_692 e8Kt_692 e8Q_692 e8H_692 := by
  decide +kernel
theorem e8ca_692 : e8cert.CheckAt ⟨692, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_692
def e8Ct_693 : Fin 10 → Mat 10 := ![e8C_1393, e8C_1421, e8C_887, e8C_1422, e8C_739, e8C_717, e8C_1423, e8C_270, e8C_1420, e8C_268]
def e8Kt_693 : Fin 10 → Fin 10 → ℕ := ![e8K_1393, e8K_1421, e8K_887, e8K_1422, e8K_739, e8K_717, e8K_1423, e8K_270, e8K_1420, e8K_268]
theorem e8ok_693 : CheckData e8C_693 e8K_693 e8P_693 e8G_693 e8Ct_693 e8Kt_693 e8Q_693 e8H_693 := by
  decide +kernel
theorem e8ca_693 : e8cert.CheckAt ⟨693, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_693
def e8Ct_694 : Fin 10 → Mat 10 := ![e8C_1394, e8C_1193, e8C_370, e8C_1291, e8C_740, e8C_278, e8C_848, e8C_269, e8C_692, e8C_1424]
def e8Kt_694 : Fin 10 → Fin 10 → ℕ := ![e8K_1394, e8K_1193, e8K_370, e8K_1291, e8K_740, e8K_278, e8K_848, e8K_269, e8K_692, e8K_1424]
theorem e8ok_694 : CheckData e8C_694 e8K_694 e8P_694 e8G_694 e8Ct_694 e8Kt_694 e8Q_694 e8H_694 := by
  decide +kernel
theorem e8ca_694 : e8cert.CheckAt ⟨694, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_694
def e8Ct_695 : Fin 10 → Mat 10 := ![e8C_1395, e8C_1425, e8C_890, e8C_1426, e8C_741, e8C_722, e8C_1427, e8C_1424, e8C_270, e8C_269]
def e8Kt_695 : Fin 10 → Fin 10 → ℕ := ![e8K_1395, e8K_1425, e8K_890, e8K_1426, e8K_741, e8K_722, e8K_1427, e8K_1424, e8K_270, e8K_269]
theorem e8ok_695 : CheckData e8C_695 e8K_695 e8P_695 e8G_695 e8Ct_695 e8Kt_695 e8Q_695 e8H_695 := by
  decide +kernel
theorem e8ca_695 : e8cert.CheckAt ⟨695, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_695
def e8Ct_696 : Fin 10 → Mat 10 := ![e8C_1396, e8C_270, e8C_895, e8C_1428, e8C_742, e8C_1180, e8C_1429, e8C_1421, e8C_1425, e8C_589]
def e8Kt_696 : Fin 10 → Fin 10 → ℕ := ![e8K_1396, e8K_270, e8K_895, e8K_1428, e8K_742, e8K_1180, e8K_1429, e8K_1421, e8K_1425, e8K_589]
theorem e8ok_696 : CheckData e8C_696 e8K_696 e8P_696 e8G_696 e8Ct_696 e8Kt_696 e8Q_696 e8H_696 := by
  decide +kernel
theorem e8ca_696 : e8cert.CheckAt ⟨696, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_696
def e8Ct_697 : Fin 10 → Mat 10 := ![e8C_1430, e8C_1428, e8C_1431, e8C_270, e8C_743, e8C_1324, e8C_1432, e8C_1422, e8C_1426, e8C_638]
def e8Kt_697 : Fin 10 → Fin 10 → ℕ := ![e8K_1430, e8K_1428, e8K_1431, e8K_270, e8K_743, e8K_1324, e8K_1432, e8K_1422, e8K_1426, e8K_638]
theorem e8ok_697 : CheckData e8C_697 e8K_697 e8P_697 e8G_697 e8Ct_697 e8Kt_697 e8Q_697 e8H_697 := by
  decide +kernel
theorem e8ca_697 : e8cert.CheckAt ⟨697, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_697
def e8Ct_698 : Fin 10 → Mat 10 := ![e8C_1399, e8C_1429, e8C_1433, e8C_1432, e8C_744, e8C_729, e8C_270, e8C_1434, e8C_1427, e8C_690]
def e8Kt_698 : Fin 10 → Fin 10 → ℕ := ![e8K_1399, e8K_1429, e8K_1433, e8K_1432, e8K_744, e8K_729, e8K_270, e8K_1434, e8K_1427, e8K_690]
theorem e8ok_698 : CheckData e8C_698 e8K_698 e8P_698 e8G_698 e8Ct_698 e8Kt_698 e8Q_698 e8H_698 := by
  decide +kernel
theorem e8ca_698 : e8cert.CheckAt ⟨698, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_698
def e8Ct_699 : Fin 10 → Mat 10 := ![e8C_1400, e8C_1197, e8C_376, e8C_1296, e8C_757, e8C_702, e8C_688, e8C_271, e8C_1435, e8C_1436]
def e8Kt_699 : Fin 10 → Fin 10 → ℕ := ![e8K_1400, e8K_1197, e8K_376, e8K_1296, e8K_757, e8K_702, e8K_688, e8K_271, e8K_1435, e8K_1436]
theorem e8ok_699 : CheckData e8C_699 e8K_699 e8P_699 e8G_699 e8Ct_699 e8Kt_699 e8Q_699 e8H_699 := by
  decide +kernel
theorem e8ca_699 : e8cert.CheckAt ⟨699, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_699

theorem e8chunk13 : ∀ (i : ℕ) (h : i < 5739), 650 ≤ i → i < 700 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_650, e8ca_651, e8ca_652, e8ca_653, e8ca_654, e8ca_655, e8ca_656, e8ca_657, e8ca_658, e8ca_659, e8ca_660, e8ca_661, e8ca_662, e8ca_663, e8ca_664, e8ca_665, e8ca_666, e8ca_667, e8ca_668, e8ca_669, e8ca_670, e8ca_671, e8ca_672, e8ca_673, e8ca_674, e8ca_675, e8ca_676, e8ca_677, e8ca_678, e8ca_679, e8ca_680, e8ca_681, e8ca_682, e8ca_683, e8ca_684, e8ca_685, e8ca_686, e8ca_687, e8ca_688, e8ca_689, e8ca_690, e8ca_691, e8ca_692, e8ca_693, e8ca_694, e8ca_695, e8ca_696, e8ca_697, e8ca_698, e8ca_699]

end QuiverMutation.COQ3
