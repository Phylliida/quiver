import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 600–649 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_600 : Fin 10 → Mat 10 := ![e8C_1217, e8C_288, e8C_439, e8C_1155, e8C_232, e8C_606, e8C_597, e8C_1218, e8C_1219, e8C_1217]
def e8Kt_600 : Fin 10 → Fin 10 → ℕ := ![e8K_1217, e8K_288, e8K_439, e8K_1155, e8K_232, e8K_606, e8K_597, e8K_1218, e8K_1219, e8K_1217]
theorem e8ok_600 : CheckData e8C_600 e8K_600 e8P_600 e8G_600 e8Ct_600 e8Kt_600 e8Q_600 e8H_600 := by
  decide +kernel
theorem e8ca_600 : e8cert.CheckAt ⟨600, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_600
def e8Ct_601 : Fin 10 → Mat 10 := ![e8C_601, e8C_289, e8C_440, e8C_1156, e8C_1220, e8C_607, e8C_603, e8C_232, e8C_1221, e8C_601]
def e8Kt_601 : Fin 10 → Fin 10 → ℕ := ![e8K_601, e8K_289, e8K_440, e8K_1156, e8K_1220, e8K_607, e8K_603, e8K_232, e8K_1221, e8K_601]
theorem e8ok_601 : CheckData e8C_601 e8K_601 e8P_601 e8G_601 e8Ct_601 e8Kt_601 e8Q_601 e8H_601 := by
  decide +kernel
theorem e8ca_601 : e8cert.CheckAt ⟨601, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_601
def e8Ct_602 : Fin 10 → Mat 10 := ![e8C_602, e8C_290, e8C_441, e8C_1157, e8C_1219, e8C_608, e8C_234, e8C_1222, e8C_232, e8C_602]
def e8Kt_602 : Fin 10 → Fin 10 → ℕ := ![e8K_602, e8K_290, e8K_441, e8K_1157, e8K_1219, e8K_608, e8K_234, e8K_1222, e8K_232, e8K_602]
theorem e8ok_602 : CheckData e8C_602 e8K_602 e8P_602 e8G_602 e8Ct_602 e8Kt_602 e8Q_602 e8H_602 := by
  decide +kernel
theorem e8ca_602 : e8cert.CheckAt ⟨602, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_602
def e8Ct_603 : Fin 10 → Mat 10 := ![e8C_603, e8C_291, e8C_442, e8C_1158, e8C_1223, e8C_612, e8C_233, e8C_601, e8C_1224, e8C_603]
def e8Kt_603 : Fin 10 → Fin 10 → ℕ := ![e8K_603, e8K_291, e8K_442, e8K_1158, e8K_1223, e8K_612, e8K_233, e8K_601, e8K_1224, e8K_603]
theorem e8ok_603 : CheckData e8C_603 e8K_603 e8P_603 e8G_603 e8Ct_603 e8Kt_603 e8Q_603 e8H_603 := by
  decide +kernel
theorem e8ca_603 : e8cert.CheckAt ⟨603, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_603
def e8Ct_604 : Fin 10 → Mat 10 := ![e8C_604, e8C_292, e8C_443, e8C_1159, e8C_1215, e8C_239, e8C_1225, e8C_605, e8C_233, e8C_604]
def e8Kt_604 : Fin 10 → Fin 10 → ℕ := ![e8K_604, e8K_292, e8K_443, e8K_1159, e8K_1215, e8K_239, e8K_1225, e8K_605, e8K_233, e8K_604]
theorem e8ok_604 : CheckData e8C_604 e8K_604 e8P_604 e8G_604 e8Ct_604 e8Kt_604 e8Q_604 e8H_604 := by
  decide +kernel
theorem e8ca_604 : e8cert.CheckAt ⟨604, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_604
def e8Ct_605 : Fin 10 → Mat 10 := ![e8C_605, e8C_293, e8C_444, e8C_1160, e8C_1216, e8C_240, e8C_1226, e8C_234, e8C_604, e8C_605]
def e8Kt_605 : Fin 10 → Fin 10 → ℕ := ![e8K_605, e8K_293, e8K_444, e8K_1160, e8K_1216, e8K_240, e8K_1226, e8K_234, e8K_604, e8K_605]
theorem e8ok_605 : CheckData e8C_605 e8K_605 e8P_605 e8G_605 e8Ct_605 e8Kt_605 e8Q_605 e8H_605 := by
  decide +kernel
theorem e8ca_605 : e8cert.CheckAt ⟨605, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_605
def e8Ct_606 : Fin 10 → Mat 10 := ![e8C_1227, e8C_294, e8C_445, e8C_1161, e8C_235, e8C_590, e8C_600, e8C_1228, e8C_1229, e8C_1227]
def e8Kt_606 : Fin 10 → Fin 10 → ℕ := ![e8K_1227, e8K_294, e8K_445, e8K_1161, e8K_235, e8K_590, e8K_600, e8K_1228, e8K_1229, e8K_1227]
theorem e8ok_606 : CheckData e8C_606 e8K_606 e8P_606 e8G_606 e8Ct_606 e8Kt_606 e8Q_606 e8H_606 := by
  decide +kernel
theorem e8ca_606 : e8cert.CheckAt ⟨606, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_606
def e8Ct_607 : Fin 10 → Mat 10 := ![e8C_607, e8C_295, e8C_446, e8C_1162, e8C_1230, e8C_609, e8C_601, e8C_235, e8C_1231, e8C_607]
def e8Kt_607 : Fin 10 → Fin 10 → ℕ := ![e8K_607, e8K_295, e8K_446, e8K_1162, e8K_1230, e8K_609, e8K_601, e8K_235, e8K_1231, e8K_607]
theorem e8ok_607 : CheckData e8C_607 e8K_607 e8P_607 e8G_607 e8Ct_607 e8Kt_607 e8Q_607 e8H_607 := by
  decide +kernel
theorem e8ca_607 : e8cert.CheckAt ⟨607, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_607
def e8Ct_608 : Fin 10 → Mat 10 := ![e8C_608, e8C_296, e8C_447, e8C_1163, e8C_1229, e8C_237, e8C_602, e8C_1232, e8C_235, e8C_608]
def e8Kt_608 : Fin 10 → Fin 10 → ℕ := ![e8K_608, e8K_296, e8K_447, e8K_1163, e8K_1229, e8K_237, e8K_602, e8K_1232, e8K_235, e8K_608]
theorem e8ok_608 : CheckData e8C_608 e8K_608 e8P_608 e8G_608 e8Ct_608 e8Kt_608 e8Q_608 e8H_608 := by
  decide +kernel
theorem e8ca_608 : e8cert.CheckAt ⟨608, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_608
def e8Ct_609 : Fin 10 → Mat 10 := ![e8C_609, e8C_297, e8C_448, e8C_1164, e8C_1233, e8C_236, e8C_612, e8C_607, e8C_1234, e8C_609]
def e8Kt_609 : Fin 10 → Fin 10 → ℕ := ![e8K_609, e8K_297, e8K_448, e8K_1164, e8K_1233, e8K_236, e8K_612, e8K_607, e8K_1234, e8K_609]
theorem e8ok_609 : CheckData e8C_609 e8K_609 e8P_609 e8G_609 e8Ct_609 e8Kt_609 e8Q_609 e8H_609 := by
  decide +kernel
theorem e8ca_609 : e8cert.CheckAt ⟨609, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_609
def e8Ct_610 : Fin 10 → Mat 10 := ![e8C_610, e8C_298, e8C_449, e8C_1165, e8C_1201, e8C_1235, e8C_613, e8C_611, e8C_236, e8C_610]
def e8Kt_610 : Fin 10 → Fin 10 → ℕ := ![e8K_610, e8K_298, e8K_449, e8K_1165, e8K_1201, e8K_1235, e8K_613, e8K_611, e8K_236, e8K_610]
theorem e8ok_610 : CheckData e8C_610 e8K_610 e8P_610 e8G_610 e8Ct_610 e8Kt_610 e8Q_610 e8H_610 := by
  decide +kernel
theorem e8ca_610 : e8cert.CheckAt ⟨610, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_610
def e8Ct_611 : Fin 10 → Mat 10 := ![e8C_611, e8C_299, e8C_450, e8C_1166, e8C_1202, e8C_1236, e8C_615, e8C_237, e8C_610, e8C_611]
def e8Kt_611 : Fin 10 → Fin 10 → ℕ := ![e8K_611, e8K_299, e8K_450, e8K_1166, e8K_1202, e8K_1236, e8K_615, e8K_237, e8K_610, e8K_611]
theorem e8ok_611 : CheckData e8C_611 e8K_611 e8P_611 e8G_611 e8Ct_611 e8Kt_611 e8Q_611 e8H_611 := by
  decide +kernel
theorem e8ca_611 : e8cert.CheckAt ⟨611, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_611
def e8Ct_612 : Fin 10 → Mat 10 := ![e8C_612, e8C_300, e8C_451, e8C_1167, e8C_899, e8C_238, e8C_603, e8C_609, e8C_1237, e8C_612]
def e8Kt_612 : Fin 10 → Fin 10 → ℕ := ![e8K_612, e8K_300, e8K_451, e8K_1167, e8K_899, e8K_238, e8K_603, e8K_609, e8K_1237, e8K_612]
theorem e8ok_612 : CheckData e8C_612 e8K_612 e8P_612 e8G_612 e8Ct_612 e8Kt_612 e8Q_612 e8H_612 := by
  decide +kernel
theorem e8ca_612 : e8cert.CheckAt ⟨612, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_612
def e8Ct_613 : Fin 10 → Mat 10 := ![e8C_613, e8C_301, e8C_452, e8C_1168, e8C_1204, e8C_1238, e8C_614, e8C_610, e8C_238, e8C_613]
def e8Kt_613 : Fin 10 → Fin 10 → ℕ := ![e8K_613, e8K_301, e8K_452, e8K_1168, e8K_1204, e8K_1238, e8K_614, e8K_610, e8K_238, e8K_613]
theorem e8ok_613 : CheckData e8C_613 e8K_613 e8P_613 e8G_613 e8Ct_613 e8Kt_613 e8Q_613 e8H_613 := by
  decide +kernel
theorem e8ca_613 : e8cert.CheckAt ⟨613, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_613
def e8Ct_614 : Fin 10 → Mat 10 := ![e8C_614, e8C_302, e8C_453, e8C_1169, e8C_1205, e8C_1239, e8C_239, e8C_615, e8C_613, e8C_614]
def e8Kt_614 : Fin 10 → Fin 10 → ℕ := ![e8K_614, e8K_302, e8K_453, e8K_1169, e8K_1205, e8K_1239, e8K_239, e8K_615, e8K_613, e8K_614]
theorem e8ok_614 : CheckData e8C_614 e8K_614 e8P_614 e8G_614 e8Ct_614 e8Kt_614 e8Q_614 e8H_614 := by
  decide +kernel
theorem e8ca_614 : e8cert.CheckAt ⟨614, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_614
def e8Ct_615 : Fin 10 → Mat 10 := ![e8C_615, e8C_303, e8C_454, e8C_1170, e8C_1206, e8C_842, e8C_240, e8C_611, e8C_614, e8C_615]
def e8Kt_615 : Fin 10 → Fin 10 → ℕ := ![e8K_615, e8K_303, e8K_454, e8K_1170, e8K_1206, e8K_842, e8K_240, e8K_611, e8K_614, e8K_615]
theorem e8ok_615 : CheckData e8C_615 e8K_615 e8P_615 e8G_615 e8Ct_615 e8Kt_615 e8Q_615 e8H_615 := by
  decide +kernel
theorem e8ca_615 : e8cert.CheckAt ⟨615, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_615
def e8Ct_616 : Fin 10 → Mat 10 := ![e8C_1240, e8C_1116, e8C_650, e8C_921, e8C_620, e8C_241, e8C_1241, e8C_1242, e8C_1243, e8C_1244]
def e8Kt_616 : Fin 10 → Fin 10 → ℕ := ![e8K_1240, e8K_1116, e8K_650, e8K_921, e8K_620, e8K_241, e8K_1241, e8K_1242, e8K_1243, e8K_1244]
theorem e8ok_616 : CheckData e8C_616 e8K_616 e8P_616 e8G_616 e8Ct_616 e8Kt_616 e8Q_616 e8H_616 := by
  decide +kernel
theorem e8ca_616 : e8cert.CheckAt ⟨616, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_616
def e8Ct_617 : Fin 10 → Mat 10 := ![e8C_631, e8C_1117, e8C_642, e8C_915, e8C_243, e8C_1245, e8C_241, e8C_1246, e8C_1247, e8C_905]
def e8Kt_617 : Fin 10 → Fin 10 → ℕ := ![e8K_631, e8K_1117, e8K_642, e8K_915, e8K_243, e8K_1245, e8K_241, e8K_1246, e8K_1247, e8K_905]
theorem e8ok_617 : CheckData e8C_617 e8K_617 e8P_617 e8G_617 e8Ct_617 e8Kt_617 e8Q_617 e8H_617 := by
  decide +kernel
theorem e8ca_617 : e8cert.CheckAt ⟨617, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_617
def e8Ct_618 : Fin 10 → Mat 10 := ![e8C_632, e8C_1118, e8C_645, e8C_918, e8C_244, e8C_1242, e8C_1248, e8C_241, e8C_1249, e8C_906]
def e8Kt_618 : Fin 10 → Fin 10 → ℕ := ![e8K_632, e8K_1118, e8K_645, e8K_918, e8K_244, e8K_1242, e8K_1248, e8K_241, e8K_1249, e8K_906]
theorem e8ok_618 : CheckData e8C_618 e8K_618 e8P_618 e8G_618 e8Ct_618 e8Kt_618 e8Q_618 e8H_618 := by
  decide +kernel
theorem e8ca_618 : e8cert.CheckAt ⟨618, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_618
def e8Ct_619 : Fin 10 → Mat 10 := ![e8C_633, e8C_1119, e8C_647, e8C_920, e8C_245, e8C_1243, e8C_1247, e8C_1250, e8C_241, e8C_907]
def e8Kt_619 : Fin 10 → Fin 10 → ℕ := ![e8K_633, e8K_1119, e8K_647, e8K_920, e8K_245, e8K_1243, e8K_1247, e8K_1250, e8K_241, e8K_907]
theorem e8ok_619 : CheckData e8C_619 e8K_619 e8P_619 e8G_619 e8Ct_619 e8Kt_619 e8Q_619 e8H_619 := by
  decide +kernel
theorem e8ca_619 : e8cert.CheckAt ⟨619, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_619
def e8Ct_620 : Fin 10 → Mat 10 := ![e8C_651, e8C_1120, e8C_655, e8C_926, e8C_242, e8C_616, e8C_1251, e8C_1252, e8C_1253, e8C_922]
def e8Kt_620 : Fin 10 → Fin 10 → ℕ := ![e8K_651, e8K_1120, e8K_655, e8K_926, e8K_242, e8K_616, e8K_1251, e8K_1252, e8K_1253, e8K_922]
theorem e8ok_620 : CheckData e8C_620 e8K_620 e8P_620 e8G_620 e8Ct_620 e8Kt_620 e8Q_620 e8H_620 := by
  decide +kernel
theorem e8ca_620 : e8cert.CheckAt ⟨620, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_620
def e8Ct_621 : Fin 10 → Mat 10 := ![e8C_253, e8C_1121, e8C_253, e8C_417, e8C_1254, e8C_624, e8C_242, e8C_1255, e8C_1256, e8C_417]
def e8Kt_621 : Fin 10 → Fin 10 → ℕ := ![e8K_253, e8K_1121, e8K_253, e8K_417, e8K_1254, e8K_624, e8K_242, e8K_1255, e8K_1256, e8K_417]
theorem e8ok_621 : CheckData e8C_621 e8K_621 e8P_621 e8G_621 e8Ct_621 e8Kt_621 e8Q_621 e8H_621 := by
  decide +kernel
theorem e8ca_621 : e8cert.CheckAt ⟨621, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_621
def e8Ct_622 : Fin 10 → Mat 10 := ![e8C_254, e8C_1122, e8C_254, e8C_418, e8C_1252, e8C_244, e8C_1257, e8C_242, e8C_1258, e8C_418]
def e8Kt_622 : Fin 10 → Fin 10 → ℕ := ![e8K_254, e8K_1122, e8K_254, e8K_418, e8K_1252, e8K_244, e8K_1257, e8K_242, e8K_1258, e8K_418]
theorem e8ok_622 : CheckData e8C_622 e8K_622 e8P_622 e8G_622 e8Ct_622 e8Kt_622 e8Q_622 e8H_622 := by
  decide +kernel
theorem e8ca_622 : e8cert.CheckAt ⟨622, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_622
def e8Ct_623 : Fin 10 → Mat 10 := ![e8C_255, e8C_1123, e8C_255, e8C_419, e8C_1253, e8C_245, e8C_1256, e8C_1259, e8C_242, e8C_419]
def e8Kt_623 : Fin 10 → Fin 10 → ℕ := ![e8K_255, e8K_1123, e8K_255, e8K_419, e8K_1253, e8K_245, e8K_1256, e8K_1259, e8K_242, e8K_419]
theorem e8ok_623 : CheckData e8C_623 e8K_623 e8P_623 e8G_623 e8Ct_623 e8Kt_623 e8Q_623 e8H_623 := by
  decide +kernel
theorem e8ca_623 : e8cert.CheckAt ⟨623, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_623
def e8Ct_624 : Fin 10 → Mat 10 := ![e8C_256, e8C_1124, e8C_256, e8C_420, e8C_1260, e8C_243, e8C_621, e8C_1261, e8C_1262, e8C_420]
def e8Kt_624 : Fin 10 → Fin 10 → ℕ := ![e8K_256, e8K_1124, e8K_256, e8K_420, e8K_1260, e8K_243, e8K_621, e8K_1261, e8K_1262, e8K_420]
theorem e8ok_624 : CheckData e8C_624 e8K_624 e8P_624 e8G_624 e8Ct_624 e8Kt_624 e8Q_624 e8H_624 := by
  decide +kernel
theorem e8ca_624 : e8cert.CheckAt ⟨624, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_624
def e8Ct_625 : Fin 10 → Mat 10 := ![e8C_257, e8C_1125, e8C_257, e8C_421, e8C_1246, e8C_1263, e8C_627, e8C_243, e8C_1264, e8C_421]
def e8Kt_625 : Fin 10 → Fin 10 → ℕ := ![e8K_257, e8K_1125, e8K_257, e8K_421, e8K_1246, e8K_1263, e8K_627, e8K_243, e8K_1264, e8K_421]
theorem e8ok_625 : CheckData e8C_625 e8K_625 e8P_625 e8G_625 e8Ct_625 e8Kt_625 e8Q_625 e8H_625 := by
  decide +kernel
theorem e8ca_625 : e8cert.CheckAt ⟨625, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_625
def e8Ct_626 : Fin 10 → Mat 10 := ![e8C_258, e8C_1126, e8C_258, e8C_422, e8C_1247, e8C_1262, e8C_245, e8C_1265, e8C_243, e8C_422]
def e8Kt_626 : Fin 10 → Fin 10 → ℕ := ![e8K_258, e8K_1126, e8K_258, e8K_422, e8K_1247, e8K_1262, e8K_245, e8K_1265, e8K_243, e8K_422]
theorem e8ok_626 : CheckData e8C_626 e8K_626 e8P_626 e8G_626 e8Ct_626 e8Kt_626 e8Q_626 e8H_626 := by
  decide +kernel
theorem e8ca_626 : e8cert.CheckAt ⟨626, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_626
def e8Ct_627 : Fin 10 → Mat 10 := ![e8C_259, e8C_1127, e8C_259, e8C_423, e8C_1248, e8C_1266, e8C_244, e8C_625, e8C_1267, e8C_423]
def e8Kt_627 : Fin 10 → Fin 10 → ℕ := ![e8K_259, e8K_1127, e8K_259, e8K_423, e8K_1248, e8K_1266, e8K_244, e8K_625, e8K_1267, e8K_423]
theorem e8ok_627 : CheckData e8C_627 e8K_627 e8P_627 e8G_627 e8Ct_627 e8Kt_627 e8Q_627 e8H_627 := by
  decide +kernel
theorem e8ca_627 : e8cert.CheckAt ⟨627, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_627
def e8Ct_628 : Fin 10 → Mat 10 := ![e8C_260, e8C_1128, e8C_260, e8C_424, e8C_1249, e8C_1258, e8C_1268, e8C_629, e8C_244, e8C_424]
def e8Kt_628 : Fin 10 → Fin 10 → ℕ := ![e8K_260, e8K_1128, e8K_260, e8K_424, e8K_1249, e8K_1258, e8K_1268, e8K_629, e8K_244, e8K_424]
theorem e8ok_628 : CheckData e8C_628 e8K_628 e8P_628 e8G_628 e8Ct_628 e8Kt_628 e8Q_628 e8H_628 := by
  decide +kernel
theorem e8ca_628 : e8cert.CheckAt ⟨628, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_628
def e8Ct_629 : Fin 10 → Mat 10 := ![e8C_261, e8C_1129, e8C_261, e8C_425, e8C_1250, e8C_1259, e8C_1269, e8C_245, e8C_628, e8C_425]
def e8Kt_629 : Fin 10 → Fin 10 → ℕ := ![e8K_261, e8K_1129, e8K_261, e8K_425, e8K_1250, e8K_1259, e8K_1269, e8K_245, e8K_628, e8K_425]
theorem e8ok_629 : CheckData e8C_629 e8K_629 e8P_629 e8G_629 e8Ct_629 e8Kt_629 e8Q_629 e8H_629 := by
  decide +kernel
theorem e8ca_629 : e8cert.CheckAt ⟨629, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_629
def e8Ct_630 : Fin 10 → Mat 10 := ![e8C_247, e8C_1130, e8C_770, e8C_673, e8C_1240, e8C_246, e8C_1270, e8C_1271, e8C_1272, e8C_1273]
def e8Kt_630 : Fin 10 → Fin 10 → ℕ := ![e8K_247, e8K_1130, e8K_770, e8K_673, e8K_1240, e8K_246, e8K_1270, e8K_1271, e8K_1272, e8K_1273]
theorem e8ok_630 : CheckData e8C_630 e8K_630 e8P_630 e8G_630 e8Ct_630 e8Kt_630 e8Q_630 e8H_630 := by
  decide +kernel
theorem e8ca_630 : e8cert.CheckAt ⟨630, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_630
def e8Ct_631 : Fin 10 → Mat 10 := ![e8C_248, e8C_1131, e8C_771, e8C_674, e8C_617, e8C_1274, e8C_246, e8C_1275, e8C_1276, e8C_1277]
def e8Kt_631 : Fin 10 → Fin 10 → ℕ := ![e8K_248, e8K_1131, e8K_771, e8K_674, e8K_617, e8K_1274, e8K_246, e8K_1275, e8K_1276, e8K_1277]
theorem e8ok_631 : CheckData e8C_631 e8K_631 e8P_631 e8G_631 e8Ct_631 e8Kt_631 e8Q_631 e8H_631 := by
  decide +kernel
theorem e8ca_631 : e8cert.CheckAt ⟨631, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_631
def e8Ct_632 : Fin 10 → Mat 10 := ![e8C_249, e8C_1132, e8C_772, e8C_675, e8C_618, e8C_1271, e8C_1278, e8C_246, e8C_1279, e8C_1280]
def e8Kt_632 : Fin 10 → Fin 10 → ℕ := ![e8K_249, e8K_1132, e8K_772, e8K_675, e8K_618, e8K_1271, e8K_1278, e8K_246, e8K_1279, e8K_1280]
theorem e8ok_632 : CheckData e8C_632 e8K_632 e8P_632 e8G_632 e8Ct_632 e8Kt_632 e8Q_632 e8H_632 := by
  decide +kernel
theorem e8ca_632 : e8cert.CheckAt ⟨632, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_632
def e8Ct_633 : Fin 10 → Mat 10 := ![e8C_250, e8C_1133, e8C_773, e8C_676, e8C_619, e8C_1272, e8C_1276, e8C_1281, e8C_246, e8C_1282]
def e8Kt_633 : Fin 10 → Fin 10 → ℕ := ![e8K_250, e8K_1133, e8K_773, e8K_676, e8K_619, e8K_1272, e8K_1276, e8K_1281, e8K_246, e8K_1282]
theorem e8ok_633 : CheckData e8C_633 e8K_633 e8P_633 e8G_633 e8Ct_633 e8Kt_633 e8Q_633 e8H_633 := by
  decide +kernel
theorem e8ca_633 : e8cert.CheckAt ⟨633, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_633
def e8Ct_634 : Fin 10 → Mat 10 := ![e8C_648, e8C_1283, e8C_726, e8C_677, e8C_410, e8C_1284, e8C_1277, e8C_1280, e8C_1282, e8C_246]
def e8Kt_634 : Fin 10 → Fin 10 → ℕ := ![e8K_648, e8K_1283, e8K_726, e8K_677, e8K_410, e8K_1284, e8K_1277, e8K_1280, e8K_1282, e8K_246]
theorem e8ok_634 : CheckData e8C_634 e8K_634 e8P_634 e8G_634 e8Ct_634 e8Kt_634 e8Q_634 e8H_634 := by
  decide +kernel
theorem e8ca_634 : e8cert.CheckAt ⟨634, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_634
def e8Ct_635 : Fin 10 → Mat 10 := ![e8C_1270, e8C_1135, e8C_309, e8C_267, e8C_652, e8C_639, e8C_247, e8C_1285, e8C_1286, e8C_1287]
def e8Kt_635 : Fin 10 → Fin 10 → ℕ := ![e8K_1270, e8K_1135, e8K_309, e8K_267, e8K_652, e8K_639, e8K_247, e8K_1285, e8K_1286, e8K_1287]
theorem e8ok_635 : CheckData e8C_635 e8K_635 e8P_635 e8G_635 e8Ct_635 e8Kt_635 e8Q_635 e8H_635 := by
  decide +kernel
theorem e8ca_635 : e8cert.CheckAt ⟨635, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_635
def e8Ct_636 : Fin 10 → Mat 10 := ![e8C_1271, e8C_1136, e8C_310, e8C_268, e8C_653, e8C_249, e8C_1288, e8C_247, e8C_1289, e8C_1290]
def e8Kt_636 : Fin 10 → Fin 10 → ℕ := ![e8K_1271, e8K_1136, e8K_310, e8K_268, e8K_653, e8K_249, e8K_1288, e8K_247, e8K_1289, e8K_1290]
theorem e8ok_636 : CheckData e8C_636 e8K_636 e8P_636 e8G_636 e8Ct_636 e8Kt_636 e8Q_636 e8H_636 := by
  decide +kernel
theorem e8ca_636 : e8cert.CheckAt ⟨636, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_636
def e8Ct_637 : Fin 10 → Mat 10 := ![e8C_1272, e8C_1137, e8C_311, e8C_269, e8C_654, e8C_250, e8C_1286, e8C_1291, e8C_247, e8C_1292]
def e8Kt_637 : Fin 10 → Fin 10 → ℕ := ![e8K_1272, e8K_1137, e8K_311, e8K_269, e8K_654, e8K_250, e8K_1286, e8K_1291, e8K_247, e8K_1292]
theorem e8ok_637 : CheckData e8C_637 e8K_637 e8P_637 e8G_637 e8Ct_637 e8Kt_637 e8Q_637 e8H_637 := by
  decide +kernel
theorem e8ca_637 : e8cert.CheckAt ⟨637, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_637
def e8Ct_638 : Fin 10 → Mat 10 := ![e8C_1293, e8C_1294, e8C_792, e8C_697, e8C_655, e8C_650, e8C_1295, e8C_1290, e8C_1292, e8C_247]
def e8Kt_638 : Fin 10 → Fin 10 → ℕ := ![e8K_1293, e8K_1294, e8K_792, e8K_697, e8K_655, e8K_650, e8K_1295, e8K_1290, e8K_1292, e8K_247]
theorem e8ok_638 : CheckData e8C_638 e8K_638 e8P_638 e8G_638 e8Ct_638 e8Kt_638 e8Q_638 e8H_638 := by
  decide +kernel
theorem e8ca_638 : e8cert.CheckAt ⟨638, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_638
def e8Ct_639 : Fin 10 → Mat 10 := ![e8C_1274, e8C_1139, e8C_313, e8C_271, e8C_662, e8C_248, e8C_635, e8C_1296, e8C_1297, e8C_1298]
def e8Kt_639 : Fin 10 → Fin 10 → ℕ := ![e8K_1274, e8K_1139, e8K_313, e8K_271, e8K_662, e8K_248, e8K_635, e8K_1296, e8K_1297, e8K_1298]
theorem e8ok_639 : CheckData e8C_639 e8K_639 e8P_639 e8G_639 e8Ct_639 e8Kt_639 e8Q_639 e8H_639 := by
  decide +kernel
theorem e8ca_639 : e8cert.CheckAt ⟨639, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_639
def e8Ct_640 : Fin 10 → Mat 10 := ![e8C_1275, e8C_1140, e8C_314, e8C_272, e8C_257, e8C_1299, e8C_643, e8C_248, e8C_1300, e8C_1301]
def e8Kt_640 : Fin 10 → Fin 10 → ℕ := ![e8K_1275, e8K_1140, e8K_314, e8K_272, e8K_257, e8K_1299, e8K_643, e8K_248, e8K_1300, e8K_1301]
theorem e8ok_640 : CheckData e8C_640 e8K_640 e8P_640 e8G_640 e8Ct_640 e8Kt_640 e8Q_640 e8H_640 := by
  decide +kernel
theorem e8ca_640 : e8cert.CheckAt ⟨640, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_640
def e8Ct_641 : Fin 10 → Mat 10 := ![e8C_1276, e8C_1141, e8C_315, e8C_273, e8C_258, e8C_1297, e8C_250, e8C_1302, e8C_248, e8C_1303]
def e8Kt_641 : Fin 10 → Fin 10 → ℕ := ![e8K_1276, e8K_1141, e8K_315, e8K_273, e8K_258, e8K_1297, e8K_250, e8K_1302, e8K_248, e8K_1303]
theorem e8ok_641 : CheckData e8C_641 e8K_641 e8P_641 e8G_641 e8Ct_641 e8Kt_641 e8Q_641 e8H_641 := by
  decide +kernel
theorem e8ca_641 : e8cert.CheckAt ⟨641, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_641
def e8Ct_642 : Fin 10 → Mat 10 := ![e8C_1304, e8C_1305, e8C_771, e8C_708, e8C_617, e8C_1306, e8C_251, e8C_1301, e8C_1303, e8C_248]
def e8Kt_642 : Fin 10 → Fin 10 → ℕ := ![e8K_1304, e8K_1305, e8K_771, e8K_708, e8K_617, e8K_1306, e8K_251, e8K_1301, e8K_1303, e8K_248]
theorem e8ok_642 : CheckData e8C_642 e8K_642 e8P_642 e8G_642 e8Ct_642 e8Kt_642 e8Q_642 e8H_642 := by
  decide +kernel
theorem e8ca_642 : e8cert.CheckAt ⟨642, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_642
def e8Ct_643 : Fin 10 → Mat 10 := ![e8C_1278, e8C_1143, e8C_316, e8C_275, e8C_259, e8C_1307, e8C_249, e8C_640, e8C_1308, e8C_1309]
def e8Kt_643 : Fin 10 → Fin 10 → ℕ := ![e8K_1278, e8K_1143, e8K_316, e8K_275, e8K_259, e8K_1307, e8K_249, e8K_640, e8K_1308, e8K_1309]
theorem e8ok_643 : CheckData e8C_643 e8K_643 e8P_643 e8G_643 e8Ct_643 e8Kt_643 e8Q_643 e8H_643 := by
  decide +kernel
theorem e8ca_643 : e8cert.CheckAt ⟨643, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_643
def e8Ct_644 : Fin 10 → Mat 10 := ![e8C_1279, e8C_1144, e8C_317, e8C_276, e8C_260, e8C_1289, e8C_1310, e8C_646, e8C_249, e8C_1311]
def e8Kt_644 : Fin 10 → Fin 10 → ℕ := ![e8K_1279, e8K_1144, e8K_317, e8K_276, e8K_260, e8K_1289, e8K_1310, e8K_646, e8K_249, e8K_1311]
theorem e8ok_644 : CheckData e8C_644 e8K_644 e8P_644 e8G_644 e8Ct_644 e8Kt_644 e8Q_644 e8H_644 := by
  decide +kernel
theorem e8ca_644 : e8cert.CheckAt ⟨644, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_644
def e8Ct_645 : Fin 10 → Mat 10 := ![e8C_1312, e8C_1313, e8C_772, e8C_716, e8C_618, e8C_1314, e8C_1309, e8C_251, e8C_1311, e8C_249]
def e8Kt_645 : Fin 10 → Fin 10 → ℕ := ![e8K_1312, e8K_1313, e8K_772, e8K_716, e8K_618, e8K_1314, e8K_1309, e8K_251, e8K_1311, e8K_249]
theorem e8ok_645 : CheckData e8C_645 e8K_645 e8P_645 e8G_645 e8Ct_645 e8Kt_645 e8Q_645 e8H_645 := by
  decide +kernel
theorem e8ca_645 : e8cert.CheckAt ⟨645, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_645
def e8Ct_646 : Fin 10 → Mat 10 := ![e8C_1281, e8C_1146, e8C_318, e8C_278, e8C_261, e8C_1291, e8C_1315, e8C_250, e8C_644, e8C_1316]
def e8Kt_646 : Fin 10 → Fin 10 → ℕ := ![e8K_1281, e8K_1146, e8K_318, e8K_278, e8K_261, e8K_1291, e8K_1315, e8K_250, e8K_644, e8K_1316]
theorem e8ok_646 : CheckData e8C_646 e8K_646 e8P_646 e8G_646 e8Ct_646 e8Kt_646 e8Q_646 e8H_646 := by
  decide +kernel
theorem e8ca_646 : e8cert.CheckAt ⟨646, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_646
def e8Ct_647 : Fin 10 → Mat 10 := ![e8C_1317, e8C_1318, e8C_773, e8C_721, e8C_619, e8C_1319, e8C_1303, e8C_1316, e8C_251, e8C_250]
def e8Kt_647 : Fin 10 → Fin 10 → ℕ := ![e8K_1317, e8K_1318, e8K_773, e8K_721, e8K_619, e8K_1319, e8K_1303, e8K_1316, e8K_251, e8K_250]
theorem e8ok_647 : CheckData e8C_647 e8K_647 e8P_647 e8G_647 e8Ct_647 e8Kt_647 e8Q_647 e8H_647 := by
  decide +kernel
theorem e8ca_647 : e8cert.CheckAt ⟨647, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_647
def e8Ct_648 : Fin 10 → Mat 10 := ![e8C_251, e8C_1320, e8C_672, e8C_725, e8C_415, e8C_1321, e8C_1304, e8C_1312, e8C_1317, e8C_634]
def e8Kt_648 : Fin 10 → Fin 10 → ℕ := ![e8K_251, e8K_1320, e8K_672, e8K_725, e8K_415, e8K_1321, e8K_1304, e8K_1312, e8K_1317, e8K_634]
theorem e8ok_648 : CheckData e8C_648 e8K_648 e8P_648 e8G_648 e8Ct_648 e8Kt_648 e8Q_648 e8H_648 := by
  decide +kernel
theorem e8ca_648 : e8cert.CheckAt ⟨648, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_648
def e8Ct_649 : Fin 10 → Mat 10 := ![e8C_1320, e8C_251, e8C_769, e8C_1176, e8C_1115, e8C_1322, e8C_1305, e8C_1313, e8C_1318, e8C_570]
def e8Kt_649 : Fin 10 → Fin 10 → ℕ := ![e8K_1320, e8K_251, e8K_769, e8K_1176, e8K_1115, e8K_1322, e8K_1305, e8K_1313, e8K_1318, e8K_570]
theorem e8ok_649 : CheckData e8C_649 e8K_649 e8P_649 e8G_649 e8Ct_649 e8Kt_649 e8Q_649 e8H_649 := by
  decide +kernel
theorem e8ca_649 : e8cert.CheckAt ⟨649, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_649

theorem e8chunk12 : ∀ (i : ℕ) (h : i < 5739), 600 ≤ i → i < 650 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_600, e8ca_601, e8ca_602, e8ca_603, e8ca_604, e8ca_605, e8ca_606, e8ca_607, e8ca_608, e8ca_609, e8ca_610, e8ca_611, e8ca_612, e8ca_613, e8ca_614, e8ca_615, e8ca_616, e8ca_617, e8ca_618, e8ca_619, e8ca_620, e8ca_621, e8ca_622, e8ca_623, e8ca_624, e8ca_625, e8ca_626, e8ca_627, e8ca_628, e8ca_629, e8ca_630, e8ca_631, e8ca_632, e8ca_633, e8ca_634, e8ca_635, e8ca_636, e8ca_637, e8ca_638, e8ca_639, e8ca_640, e8ca_641, e8ca_642, e8ca_643, e8ca_644, e8ca_645, e8ca_646, e8ca_647, e8ca_648, e8ca_649]

end QuiverMutation.COQ3
