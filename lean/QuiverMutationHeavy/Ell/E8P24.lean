import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 1200–1249 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_1200 : Fin 10 → Mat 10 := ![e8C_2060, e8C_702, e8C_956, e8C_1966, e8C_1233, e8C_591, e8C_1203, e8C_1197, e8C_2093, e8C_2094]
def e8Kt_1200 : Fin 10 → Fin 10 → ℕ := ![e8K_2060, e8K_702, e8K_956, e8K_1966, e8K_1233, e8K_591, e8K_1203, e8K_1197, e8K_2093, e8K_2094]
theorem e8ok_1200 : CheckData e8C_1200 e8K_1200 e8P_1200 e8G_1200 e8Ct_1200 e8Kt_1200 e8Q_1200 e8H_1200 := by
  decide +kernel
theorem e8ca_1200 : e8cert.CheckAt ⟨1200, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1200
def e8Ct_1201 : Fin 10 → Mat 10 := ![e8C_2061, e8C_703, e8C_957, e8C_1967, e8C_610, e8C_2095, e8C_1204, e8C_1202, e8C_591, e8C_2061]
def e8Kt_1201 : Fin 10 → Fin 10 → ℕ := ![e8K_2061, e8K_703, e8K_957, e8K_1967, e8K_610, e8K_2095, e8K_1204, e8K_1202, e8K_591, e8K_2061]
theorem e8ok_1201 : CheckData e8C_1201 e8K_1201 e8P_1201 e8G_1201 e8Ct_1201 e8Kt_1201 e8Q_1201 e8H_1201 := by
  decide +kernel
theorem e8ca_1201 : e8cert.CheckAt ⟨1201, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1201
def e8Ct_1202 : Fin 10 → Mat 10 := ![e8C_2062, e8C_705, e8C_958, e8C_1969, e8C_611, e8C_1642, e8C_1206, e8C_592, e8C_1201, e8C_2062]
def e8Kt_1202 : Fin 10 → Fin 10 → ℕ := ![e8K_2062, e8K_705, e8K_958, e8K_1969, e8K_611, e8K_1642, e8K_1206, e8K_592, e8K_1201, e8K_2062]
theorem e8ok_1202 : CheckData e8C_1202 e8K_1202 e8P_1202 e8G_1202 e8Ct_1202 e8Kt_1202 e8Q_1202 e8H_1202 := by
  decide +kernel
theorem e8ca_1202 : e8cert.CheckAt ⟨1202, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1202
def e8Ct_1203 : Fin 10 → Mat 10 := ![e8C_2063, e8C_710, e8C_959, e8C_1973, e8C_899, e8C_593, e8C_1190, e8C_1200, e8C_1670, e8C_1525]
def e8Kt_1203 : Fin 10 → Fin 10 → ℕ := ![e8K_2063, e8K_710, e8K_959, e8K_1973, e8K_899, e8K_593, e8K_1190, e8K_1200, e8K_1670, e8K_1525]
theorem e8ok_1203 : CheckData e8C_1203 e8K_1203 e8P_1203 e8G_1203 e8Ct_1203 e8Kt_1203 e8Q_1203 e8H_1203 := by
  decide +kernel
theorem e8ca_1203 : e8cert.CheckAt ⟨1203, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1203
def e8Ct_1204 : Fin 10 → Mat 10 := ![e8C_2064, e8C_711, e8C_960, e8C_1974, e8C_613, e8C_2096, e8C_1205, e8C_1201, e8C_593, e8C_2064]
def e8Kt_1204 : Fin 10 → Fin 10 → ℕ := ![e8K_2064, e8K_711, e8K_960, e8K_1974, e8K_613, e8K_2096, e8K_1205, e8K_1201, e8K_593, e8K_2064]
theorem e8ok_1204 : CheckData e8C_1204 e8K_1204 e8P_1204 e8G_1204 e8Ct_1204 e8Kt_1204 e8Q_1204 e8H_1204 := by
  decide +kernel
theorem e8ca_1204 : e8cert.CheckAt ⟨1204, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1204
def e8Ct_1205 : Fin 10 → Mat 10 := ![e8C_2065, e8C_713, e8C_961, e8C_1976, e8C_614, e8C_1643, e8C_594, e8C_1206, e8C_1204, e8C_2065]
def e8Kt_1205 : Fin 10 → Fin 10 → ℕ := ![e8K_2065, e8K_713, e8K_961, e8K_1976, e8K_614, e8K_1643, e8K_594, e8K_1206, e8K_1204, e8K_2065]
theorem e8ok_1205 : CheckData e8C_1205 e8K_1205 e8P_1205 e8G_1205 e8Ct_1205 e8Kt_1205 e8Q_1205 e8H_1205 := by
  decide +kernel
theorem e8ca_1205 : e8cert.CheckAt ⟨1205, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1205
def e8Ct_1206 : Fin 10 → Mat 10 := ![e8C_2066, e8C_718, e8C_962, e8C_1980, e8C_615, e8C_838, e8C_595, e8C_1202, e8C_1205, e8C_2066]
def e8Kt_1206 : Fin 10 → Fin 10 → ℕ := ![e8K_2066, e8K_718, e8K_962, e8K_1980, e8K_615, e8K_838, e8K_595, e8K_1202, e8K_1205, e8K_2066]
theorem e8ok_1206 : CheckData e8C_1206 e8K_1206 e8P_1206 e8G_1206 e8Ct_1206 e8Kt_1206 e8Q_1206 e8H_1206 := by
  decide +kernel
theorem e8ca_1206 : e8cert.CheckAt ⟨1206, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1206
def e8Ct_1207 : Fin 10 → Mat 10 := ![e8C_1150, e8C_730, e8C_2097, e8C_596, e8C_1154, e8C_1195, e8C_2098, e8C_2099, e8C_2100, e8C_2101]
def e8Kt_1207 : Fin 10 → Fin 10 → ℕ := ![e8K_1150, e8K_730, e8K_2097, e8K_596, e8K_1154, e8K_1195, e8K_2098, e8K_2099, e8K_2100, e8K_2101]
theorem e8ok_1207 : CheckData e8C_1207 e8K_1207 e8P_1207 e8G_1207 e8Ct_1207 e8Kt_1207 e8Q_1207 e8H_1207 := by
  decide +kernel
theorem e8ca_1207 : e8cert.CheckAt ⟨1207, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1207
def e8Ct_1208 : Fin 10 → Mat 10 := ![e8C_597, e8C_731, e8C_1525, e8C_2098, e8C_1213, e8C_1196, e8C_596, e8C_2102, e8C_2103, e8C_2104]
def e8Kt_1208 : Fin 10 → Fin 10 → ℕ := ![e8K_597, e8K_731, e8K_1525, e8K_2098, e8K_1213, e8K_1196, e8K_596, e8K_2102, e8K_2103, e8K_2104]
theorem e8ok_1208 : CheckData e8C_1208 e8K_1208 e8P_1208 e8G_1208 e8Ct_1208 e8Kt_1208 e8Q_1208 e8H_1208 := by
  decide +kernel
theorem e8ca_1208 : e8cert.CheckAt ⟨1208, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1208
def e8Ct_1209 : Fin 10 → Mat 10 := ![e8C_598, e8C_732, e8C_1517, e8C_2099, e8C_598, e8C_1192, e8C_2105, e8C_596, e8C_2106, e8C_1517]
def e8Kt_1209 : Fin 10 → Fin 10 → ℕ := ![e8K_598, e8K_732, e8K_1517, e8K_2099, e8K_598, e8K_1192, e8K_2105, e8K_596, e8K_2106, e8K_1517]
theorem e8ok_1209 : CheckData e8C_1209 e8K_1209 e8P_1209 e8G_1209 e8Ct_1209 e8Kt_1209 e8Q_1209 e8H_1209 := by
  decide +kernel
theorem e8ca_1209 : e8cert.CheckAt ⟨1209, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1209
def e8Ct_1210 : Fin 10 → Mat 10 := ![e8C_599, e8C_733, e8C_1521, e8C_2100, e8C_599, e8C_1194, e8C_2103, e8C_2107, e8C_596, e8C_1521]
def e8Kt_1210 : Fin 10 → Fin 10 → ℕ := ![e8K_599, e8K_733, e8K_1521, e8K_2100, e8K_599, e8K_1194, e8K_2103, e8K_2107, e8K_596, e8K_1521]
theorem e8ok_1210 : CheckData e8C_1210 e8K_1210 e8P_1210 e8G_1210 e8Ct_1210 e8Kt_1210 e8Q_1210 e8H_1210 := by
  decide +kernel
theorem e8ca_1210 : e8cert.CheckAt ⟨1210, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1210
def e8Ct_1211 : Fin 10 → Mat 10 := ![e8C_2102, e8C_734, e8C_963, e8C_1992, e8C_1218, e8C_1187, e8C_1214, e8C_597, e8C_2108, e8C_2109]
def e8Kt_1211 : Fin 10 → Fin 10 → ℕ := ![e8K_2102, e8K_734, e8K_963, e8K_1992, e8K_1218, e8K_1187, e8K_1214, e8K_597, e8K_2108, e8K_2109]
theorem e8ok_1211 : CheckData e8C_1211 e8K_1211 e8P_1211 e8G_1211 e8Ct_1211 e8Kt_1211 e8Q_1211 e8H_1211 := by
  decide +kernel
theorem e8ca_1211 : e8cert.CheckAt ⟨1211, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1211
def e8Ct_1212 : Fin 10 → Mat 10 := ![e8C_2103, e8C_735, e8C_964, e8C_1993, e8C_1219, e8C_1188, e8C_599, e8C_2110, e8C_597, e8C_2111]
def e8Kt_1212 : Fin 10 → Fin 10 → ℕ := ![e8K_2103, e8K_735, e8K_964, e8K_1993, e8K_1219, e8K_1188, e8K_599, e8K_2110, e8K_597, e8K_2111]
theorem e8ok_1212 : CheckData e8C_1212 e8K_1212 e8P_1212 e8G_1212 e8Ct_1212 e8Kt_1212 e8Q_1212 e8H_1212 := by
  decide +kernel
theorem e8ca_1212 : e8cert.CheckAt ⟨1212, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1212
def e8Ct_1213 : Fin 10 → Mat 10 := ![e8C_2104, e8C_1511, e8C_965, e8C_2112, e8C_1217, e8C_1189, e8C_1208, e8C_2113, e8C_2111, e8C_597]
def e8Kt_1213 : Fin 10 → Fin 10 → ℕ := ![e8K_2104, e8K_1511, e8K_965, e8K_2112, e8K_1217, e8K_1189, e8K_1208, e8K_2113, e8K_2111, e8K_597]
theorem e8ok_1213 : CheckData e8C_1213 e8K_1213 e8P_1213 e8G_1213 e8Ct_1213 e8Kt_1213 e8Q_1213 e8H_1213 := by
  decide +kernel
theorem e8ca_1213 : e8cert.CheckAt ⟨1213, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1213
def e8Ct_1214 : Fin 10 → Mat 10 := ![e8C_2105, e8C_737, e8C_966, e8C_1995, e8C_1223, e8C_1190, e8C_598, e8C_1211, e8C_2114, e8C_2115]
def e8Kt_1214 : Fin 10 → Fin 10 → ℕ := ![e8K_2105, e8K_737, e8K_966, e8K_1995, e8K_1223, e8K_1190, e8K_598, e8K_1211, e8K_2114, e8K_2115]
theorem e8ok_1214 : CheckData e8C_1214 e8K_1214 e8P_1214 e8G_1214 e8Ct_1214 e8Kt_1214 e8Q_1214 e8H_1214 := by
  decide +kernel
theorem e8ca_1214 : e8cert.CheckAt ⟨1214, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1214
def e8Ct_1215 : Fin 10 → Mat 10 := ![e8C_2106, e8C_738, e8C_967, e8C_1996, e8C_604, e8C_1191, e8C_2116, e8C_1216, e8C_598, e8C_2106]
def e8Kt_1215 : Fin 10 → Fin 10 → ℕ := ![e8K_2106, e8K_738, e8K_967, e8K_1996, e8K_604, e8K_1191, e8K_2116, e8K_1216, e8K_598, e8K_2106]
theorem e8ok_1215 : CheckData e8C_1215 e8K_1215 e8P_1215 e8G_1215 e8Ct_1215 e8Kt_1215 e8Q_1215 e8H_1215 := by
  decide +kernel
theorem e8ca_1215 : e8cert.CheckAt ⟨1215, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1215
def e8Ct_1216 : Fin 10 → Mat 10 := ![e8C_2107, e8C_740, e8C_968, e8C_1998, e8C_605, e8C_1193, e8C_1644, e8C_599, e8C_1215, e8C_2107]
def e8Kt_1216 : Fin 10 → Fin 10 → ℕ := ![e8K_2107, e8K_740, e8K_968, e8K_1998, e8K_605, e8K_1193, e8K_1644, e8K_599, e8K_1215, e8K_2107]
theorem e8ok_1216 : CheckData e8C_1216 e8K_1216 e8P_1216 e8G_1216 e8Ct_1216 e8Kt_1216 e8Q_1216 e8H_1216 := by
  decide +kernel
theorem e8ca_1216 : e8cert.CheckAt ⟨1216, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1216
def e8Ct_1217 : Fin 10 → Mat 10 := ![e8C_600, e8C_745, e8C_1535, e8C_2117, e8C_600, e8C_1227, e8C_1213, e8C_2118, e8C_2119, e8C_1535]
def e8Kt_1217 : Fin 10 → Fin 10 → ℕ := ![e8K_600, e8K_745, e8K_1535, e8K_2117, e8K_600, e8K_1227, e8K_1213, e8K_2118, e8K_2119, e8K_1535]
theorem e8ok_1217 : CheckData e8C_1217 e8K_1217 e8P_1217 e8G_1217 e8Ct_1217 e8Kt_1217 e8Q_1217 e8H_1217 := by
  decide +kernel
theorem e8ca_1217 : e8cert.CheckAt ⟨1217, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1217
def e8Ct_1218 : Fin 10 → Mat 10 := ![e8C_2118, e8C_746, e8C_969, e8C_2003, e8C_1220, e8C_1228, e8C_1211, e8C_600, e8C_2120, e8C_2121]
def e8Kt_1218 : Fin 10 → Fin 10 → ℕ := ![e8K_2118, e8K_746, e8K_969, e8K_2003, e8K_1220, e8K_1228, e8K_1211, e8K_600, e8K_2120, e8K_2121]
theorem e8ok_1218 : CheckData e8C_1218 e8K_1218 e8P_1218 e8G_1218 e8Ct_1218 e8Kt_1218 e8Q_1218 e8H_1218 := by
  decide +kernel
theorem e8ca_1218 : e8cert.CheckAt ⟨1218, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1218
def e8Ct_1219 : Fin 10 → Mat 10 := ![e8C_2119, e8C_747, e8C_970, e8C_2004, e8C_602, e8C_1229, e8C_1212, e8C_2122, e8C_600, e8C_2119]
def e8Kt_1219 : Fin 10 → Fin 10 → ℕ := ![e8K_2119, e8K_747, e8K_970, e8K_2004, e8K_602, e8K_1229, e8K_1212, e8K_2122, e8K_600, e8K_2119]
theorem e8ok_1219 : CheckData e8C_1219 e8K_1219 e8P_1219 e8G_1219 e8Ct_1219 e8Kt_1219 e8Q_1219 e8H_1219 := by
  decide +kernel
theorem e8ca_1219 : e8cert.CheckAt ⟨1219, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1219
def e8Ct_1220 : Fin 10 → Mat 10 := ![e8C_2123, e8C_749, e8C_971, e8C_2006, e8C_601, e8C_1230, e8C_1223, e8C_1218, e8C_2124, e8C_2123]
def e8Kt_1220 : Fin 10 → Fin 10 → ℕ := ![e8K_2123, e8K_749, e8K_971, e8K_2006, e8K_601, e8K_1230, e8K_1223, e8K_1218, e8K_2124, e8K_2123]
theorem e8ok_1220 : CheckData e8C_1220 e8K_1220 e8P_1220 e8G_1220 e8Ct_1220 e8Kt_1220 e8Q_1220 e8H_1220 := by
  decide +kernel
theorem e8ca_1220 : e8cert.CheckAt ⟨1220, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1220
def e8Ct_1221 : Fin 10 → Mat 10 := ![e8C_1221, e8C_750, e8C_972, e8C_2007, e8C_2125, e8C_1231, e8C_1224, e8C_1222, e8C_601, e8C_1221]
def e8Kt_1221 : Fin 10 → Fin 10 → ℕ := ![e8K_1221, e8K_750, e8K_972, e8K_2007, e8K_2125, e8K_1231, e8K_1224, e8K_1222, e8K_601, e8K_1221]
theorem e8ok_1221 : CheckData e8C_1221 e8K_1221 e8P_1221 e8G_1221 e8Ct_1221 e8Kt_1221 e8Q_1221 e8H_1221 := by
  decide +kernel
theorem e8ca_1221 : e8cert.CheckAt ⟨1221, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1221
def e8Ct_1222 : Fin 10 → Mat 10 := ![e8C_1222, e8C_751, e8C_973, e8C_2008, e8C_1645, e8C_1232, e8C_1226, e8C_602, e8C_1221, e8C_1222]
def e8Kt_1222 : Fin 10 → Fin 10 → ℕ := ![e8K_1222, e8K_751, e8K_973, e8K_2008, e8K_1645, e8K_1232, e8K_1226, e8K_602, e8K_1221, e8K_1222]
theorem e8ok_1222 : CheckData e8C_1222 e8K_1222 e8P_1222 e8G_1222 e8Ct_1222 e8Kt_1222 e8Q_1222 e8H_1222 := by
  decide +kernel
theorem e8ca_1222 : e8cert.CheckAt ⟨1222, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1222
def e8Ct_1223 : Fin 10 → Mat 10 := ![e8C_1517, e8C_752, e8C_974, e8C_2009, e8C_603, e8C_899, e8C_1214, e8C_1220, e8C_1663, e8C_1517]
def e8Kt_1223 : Fin 10 → Fin 10 → ℕ := ![e8K_1517, e8K_752, e8K_974, e8K_2009, e8K_603, e8K_899, e8K_1214, e8K_1220, e8K_1663, e8K_1517]
theorem e8ok_1223 : CheckData e8C_1223 e8K_1223 e8P_1223 e8G_1223 e8Ct_1223 e8Kt_1223 e8Q_1223 e8H_1223 := by
  decide +kernel
theorem e8ca_1223 : e8cert.CheckAt ⟨1223, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1223
def e8Ct_1224 : Fin 10 → Mat 10 := ![e8C_1224, e8C_753, e8C_975, e8C_2010, e8C_2126, e8C_1237, e8C_1225, e8C_1221, e8C_603, e8C_1224]
def e8Kt_1224 : Fin 10 → Fin 10 → ℕ := ![e8K_1224, e8K_753, e8K_975, e8K_2010, e8K_2126, e8K_1237, e8K_1225, e8K_1221, e8K_603, e8K_1224]
theorem e8ok_1224 : CheckData e8C_1224 e8K_1224 e8P_1224 e8G_1224 e8Ct_1224 e8Kt_1224 e8Q_1224 e8H_1224 := by
  decide +kernel
theorem e8ca_1224 : e8cert.CheckAt ⟨1224, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1224
def e8Ct_1225 : Fin 10 → Mat 10 := ![e8C_1225, e8C_754, e8C_976, e8C_2011, e8C_1646, e8C_1239, e8C_604, e8C_1226, e8C_1224, e8C_1225]
def e8Kt_1225 : Fin 10 → Fin 10 → ℕ := ![e8K_1225, e8K_754, e8K_976, e8K_2011, e8K_1646, e8K_1239, e8K_604, e8K_1226, e8K_1224, e8K_1225]
theorem e8ok_1225 : CheckData e8C_1225 e8K_1225 e8P_1225 e8G_1225 e8Ct_1225 e8Kt_1225 e8Q_1225 e8H_1225 := by
  decide +kernel
theorem e8ca_1225 : e8cert.CheckAt ⟨1225, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1225
def e8Ct_1226 : Fin 10 → Mat 10 := ![e8C_1226, e8C_755, e8C_977, e8C_2012, e8C_839, e8C_842, e8C_605, e8C_1222, e8C_1225, e8C_1226]
def e8Kt_1226 : Fin 10 → Fin 10 → ℕ := ![e8K_1226, e8K_755, e8K_977, e8K_2012, e8K_839, e8K_842, e8K_605, e8K_1222, e8K_1225, e8K_1226]
theorem e8ok_1226 : CheckData e8C_1226 e8K_1226 e8P_1226 e8G_1226 e8Ct_1226 e8Kt_1226 e8Q_1226 e8H_1226 := by
  decide +kernel
theorem e8ca_1226 : e8cert.CheckAt ⟨1226, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1226
def e8Ct_1227 : Fin 10 → Mat 10 := ![e8C_606, e8C_756, e8C_1227, e8C_2127, e8C_606, e8C_1199, e8C_1217, e8C_1439, e8C_1535, e8C_1227]
def e8Kt_1227 : Fin 10 → Fin 10 → ℕ := ![e8K_606, e8K_756, e8K_1227, e8K_2127, e8K_606, e8K_1199, e8K_1217, e8K_1439, e8K_1535, e8K_1227]
theorem e8ok_1227 : CheckData e8C_1227 e8K_1227 e8P_1227 e8G_1227 e8Ct_1227 e8Kt_1227 e8Q_1227 e8H_1227 := by
  decide +kernel
theorem e8ca_1227 : e8cert.CheckAt ⟨1227, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1227
def e8Ct_1228 : Fin 10 → Mat 10 := ![e8C_1439, e8C_757, e8C_978, e8C_2014, e8C_1230, e8C_1197, e8C_1218, e8C_606, e8C_1661, e8C_2128]
def e8Kt_1228 : Fin 10 → Fin 10 → ℕ := ![e8K_1439, e8K_757, e8K_978, e8K_2014, e8K_1230, e8K_1197, e8K_1218, e8K_606, e8K_1661, e8K_2128]
theorem e8ok_1228 : CheckData e8C_1228 e8K_1228 e8P_1228 e8G_1228 e8Ct_1228 e8Kt_1228 e8Q_1228 e8H_1228 := by
  decide +kernel
theorem e8ca_1228 : e8cert.CheckAt ⟨1228, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1228
def e8Ct_1229 : Fin 10 → Mat 10 := ![e8C_1535, e8C_758, e8C_979, e8C_2015, e8C_608, e8C_1198, e8C_1219, e8C_1674, e8C_606, e8C_1535]
def e8Kt_1229 : Fin 10 → Fin 10 → ℕ := ![e8K_1535, e8K_758, e8K_979, e8K_2015, e8K_608, e8K_1198, e8K_1219, e8K_1674, e8K_606, e8K_1535]
theorem e8ok_1229 : CheckData e8C_1229 e8K_1229 e8P_1229 e8G_1229 e8Ct_1229 e8Kt_1229 e8Q_1229 e8H_1229 := by
  decide +kernel
theorem e8ca_1229 : e8cert.CheckAt ⟨1229, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1229
def e8Ct_1230 : Fin 10 → Mat 10 := ![e8C_2129, e8C_759, e8C_980, e8C_2017, e8C_607, e8C_1233, e8C_1220, e8C_1228, e8C_2130, e8C_2129]
def e8Kt_1230 : Fin 10 → Fin 10 → ℕ := ![e8K_2129, e8K_759, e8K_980, e8K_2017, e8K_607, e8K_1233, e8K_1220, e8K_1228, e8K_2130, e8K_2129]
theorem e8ok_1230 : CheckData e8C_1230 e8K_1230 e8P_1230 e8G_1230 e8Ct_1230 e8Kt_1230 e8Q_1230 e8H_1230 := by
  decide +kernel
theorem e8ca_1230 : e8cert.CheckAt ⟨1230, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1230
def e8Ct_1231 : Fin 10 → Mat 10 := ![e8C_1231, e8C_760, e8C_981, e8C_2018, e8C_2131, e8C_1234, e8C_1221, e8C_1232, e8C_607, e8C_1231]
def e8Kt_1231 : Fin 10 → Fin 10 → ℕ := ![e8K_1231, e8K_760, e8K_981, e8K_2018, e8K_2131, e8K_1234, e8K_1221, e8K_1232, e8K_607, e8K_1231]
theorem e8ok_1231 : CheckData e8C_1231 e8K_1231 e8P_1231 e8G_1231 e8Ct_1231 e8Kt_1231 e8Q_1231 e8H_1231 := by
  decide +kernel
theorem e8ca_1231 : e8cert.CheckAt ⟨1231, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1231
def e8Ct_1232 : Fin 10 → Mat 10 := ![e8C_1232, e8C_761, e8C_982, e8C_2019, e8C_1647, e8C_1236, e8C_1222, e8C_608, e8C_1231, e8C_1232]
def e8Kt_1232 : Fin 10 → Fin 10 → ℕ := ![e8K_1232, e8K_761, e8K_982, e8K_2019, e8K_1647, e8K_1236, e8K_1222, e8K_608, e8K_1231, e8K_1232]
theorem e8ok_1232 : CheckData e8C_1232 e8K_1232 e8P_1232 e8G_1232 e8Ct_1232 e8Kt_1232 e8Q_1232 e8H_1232 := by
  decide +kernel
theorem e8ca_1232 : e8cert.CheckAt ⟨1232, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1232
def e8Ct_1233 : Fin 10 → Mat 10 := ![e8C_1521, e8C_762, e8C_983, e8C_2020, e8C_609, e8C_1200, e8C_899, e8C_1230, e8C_1665, e8C_1521]
def e8Kt_1233 : Fin 10 → Fin 10 → ℕ := ![e8K_1521, e8K_762, e8K_983, e8K_2020, e8K_609, e8K_1200, e8K_899, e8K_1230, e8K_1665, e8K_1521]
theorem e8ok_1233 : CheckData e8C_1233 e8K_1233 e8P_1233 e8G_1233 e8Ct_1233 e8Kt_1233 e8Q_1233 e8H_1233 := by
  decide +kernel
theorem e8ca_1233 : e8cert.CheckAt ⟨1233, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1233
def e8Ct_1234 : Fin 10 → Mat 10 := ![e8C_1234, e8C_763, e8C_984, e8C_2021, e8C_2132, e8C_1235, e8C_1237, e8C_1231, e8C_609, e8C_1234]
def e8Kt_1234 : Fin 10 → Fin 10 → ℕ := ![e8K_1234, e8K_763, e8K_984, e8K_2021, e8K_2132, e8K_1235, e8K_1237, e8K_1231, e8K_609, e8K_1234]
theorem e8ok_1234 : CheckData e8C_1234 e8K_1234 e8P_1234 e8G_1234 e8Ct_1234 e8Kt_1234 e8Q_1234 e8H_1234 := by
  decide +kernel
theorem e8ca_1234 : e8cert.CheckAt ⟨1234, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1234
def e8Ct_1235 : Fin 10 → Mat 10 := ![e8C_1235, e8C_764, e8C_985, e8C_2022, e8C_1648, e8C_610, e8C_1238, e8C_1236, e8C_1234, e8C_1235]
def e8Kt_1235 : Fin 10 → Fin 10 → ℕ := ![e8K_1235, e8K_764, e8K_985, e8K_2022, e8K_1648, e8K_610, e8K_1238, e8K_1236, e8K_1234, e8K_1235]
theorem e8ok_1235 : CheckData e8C_1235 e8K_1235 e8P_1235 e8G_1235 e8Ct_1235 e8Kt_1235 e8Q_1235 e8H_1235 := by
  decide +kernel
theorem e8ca_1235 : e8cert.CheckAt ⟨1235, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1235
def e8Ct_1236 : Fin 10 → Mat 10 := ![e8C_1236, e8C_765, e8C_986, e8C_2023, e8C_840, e8C_611, e8C_842, e8C_1232, e8C_1235, e8C_1236]
def e8Kt_1236 : Fin 10 → Fin 10 → ℕ := ![e8K_1236, e8K_765, e8K_986, e8K_2023, e8K_840, e8K_611, e8K_842, e8K_1232, e8K_1235, e8K_1236]
theorem e8ok_1236 : CheckData e8C_1236 e8K_1236 e8P_1236 e8G_1236 e8Ct_1236 e8Kt_1236 e8Q_1236 e8H_1236 := by
  decide +kernel
theorem e8ca_1236 : e8cert.CheckAt ⟨1236, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1236
def e8Ct_1237 : Fin 10 → Mat 10 := ![e8C_1237, e8C_766, e8C_987, e8C_2024, e8C_1667, e8C_1238, e8C_1224, e8C_1234, e8C_612, e8C_1237]
def e8Kt_1237 : Fin 10 → Fin 10 → ℕ := ![e8K_1237, e8K_766, e8K_987, e8K_2024, e8K_1667, e8K_1238, e8K_1224, e8K_1234, e8K_612, e8K_1237]
theorem e8ok_1237 : CheckData e8C_1237 e8K_1237 e8P_1237 e8G_1237 e8Ct_1237 e8Kt_1237 e8Q_1237 e8H_1237 := by
  decide +kernel
theorem e8ca_1237 : e8cert.CheckAt ⟨1237, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1237
def e8Ct_1238 : Fin 10 → Mat 10 := ![e8C_1238, e8C_767, e8C_988, e8C_2025, e8C_1649, e8C_613, e8C_1239, e8C_1235, e8C_1237, e8C_1238]
def e8Kt_1238 : Fin 10 → Fin 10 → ℕ := ![e8K_1238, e8K_767, e8K_988, e8K_2025, e8K_1649, e8K_613, e8K_1239, e8K_1235, e8K_1237, e8K_1238]
theorem e8ok_1238 : CheckData e8C_1238 e8K_1238 e8P_1238 e8G_1238 e8Ct_1238 e8Kt_1238 e8Q_1238 e8H_1238 := by
  decide +kernel
theorem e8ca_1238 : e8cert.CheckAt ⟨1238, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1238
def e8Ct_1239 : Fin 10 → Mat 10 := ![e8C_1239, e8C_768, e8C_989, e8C_2026, e8C_841, e8C_614, e8C_1225, e8C_842, e8C_1238, e8C_1239]
def e8Kt_1239 : Fin 10 → Fin 10 → ℕ := ![e8K_1239, e8K_768, e8K_989, e8K_2026, e8K_841, e8K_614, e8K_1225, e8K_842, e8K_1238, e8K_1239]
theorem e8ok_1239 : CheckData e8C_1239 e8K_1239 e8P_1239 e8G_1239 e8Ct_1239 e8Kt_1239 e8Q_1239 e8H_1239 := by
  decide +kernel
theorem e8ca_1239 : e8cert.CheckAt ⟨1239, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1239
def e8Ct_1240 : Fin 10 → Mat 10 := ![e8C_616, e8C_1907, e8C_1323, e8C_1372, e8C_651, e8C_630, e8C_2133, e8C_2134, e8C_2135, e8C_2136]
def e8Kt_1240 : Fin 10 → Fin 10 → ℕ := ![e8K_616, e8K_1907, e8K_1323, e8K_1372, e8K_651, e8K_630, e8K_2133, e8K_2134, e8K_2135, e8K_2136]
theorem e8ok_1240 : CheckData e8C_1240 e8K_1240 e8P_1240 e8G_1240 e8Ct_1240 e8Kt_1240 e8Q_1240 e8H_1240 := by
  decide +kernel
theorem e8ca_1240 : e8cert.CheckAt ⟨1240, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1240
def e8Ct_1241 : Fin 10 → Mat 10 := ![e8C_2137, e8C_1908, e8C_1325, e8C_1719, e8C_1251, e8C_1245, e8C_616, e8C_2138, e8C_2139, e8C_2140]
def e8Kt_1241 : Fin 10 → Fin 10 → ℕ := ![e8K_2137, e8K_1908, e8K_1325, e8K_1719, e8K_1251, e8K_1245, e8K_616, e8K_2138, e8K_2139, e8K_2140]
theorem e8ok_1241 : CheckData e8C_1241 e8K_1241 e8P_1241 e8G_1241 e8Ct_1241 e8Kt_1241 e8Q_1241 e8H_1241 := by
  decide +kernel
theorem e8ca_1241 : e8cert.CheckAt ⟨1241, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1241
def e8Ct_1242 : Fin 10 → Mat 10 := ![e8C_2134, e8C_1909, e8C_1314, e8C_1714, e8C_1252, e8C_618, e8C_2141, e8C_616, e8C_2142, e8C_2143]
def e8Kt_1242 : Fin 10 → Fin 10 → ℕ := ![e8K_2134, e8K_1909, e8K_1314, e8K_1714, e8K_1252, e8K_618, e8K_2141, e8K_616, e8K_2142, e8K_2143]
theorem e8ok_1242 : CheckData e8C_1242 e8K_1242 e8P_1242 e8G_1242 e8Ct_1242 e8Kt_1242 e8Q_1242 e8H_1242 := by
  decide +kernel
theorem e8ca_1242 : e8cert.CheckAt ⟨1242, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1242
def e8Ct_1243 : Fin 10 → Mat 10 := ![e8C_2135, e8C_1910, e8C_1319, e8C_1717, e8C_1253, e8C_619, e8C_2139, e8C_2144, e8C_616, e8C_2145]
def e8Kt_1243 : Fin 10 → Fin 10 → ℕ := ![e8K_2135, e8K_1910, e8K_1319, e8K_1717, e8K_1253, e8K_619, e8K_2139, e8K_2144, e8K_616, e8K_2145]
theorem e8ok_1243 : CheckData e8C_1243 e8K_1243 e8P_1243 e8G_1243 e8Ct_1243 e8Kt_1243 e8Q_1243 e8H_1243 := by
  decide +kernel
theorem e8ca_1243 : e8cert.CheckAt ⟨1243, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1243
def e8Ct_1244 : Fin 10 → Mat 10 := ![e8C_2136, e8C_2146, e8C_1324, e8C_1718, e8C_922, e8C_904, e8C_2147, e8C_2143, e8C_2145, e8C_616]
def e8Kt_1244 : Fin 10 → Fin 10 → ℕ := ![e8K_2136, e8K_2146, e8K_1324, e8K_1718, e8K_922, e8K_904, e8K_2147, e8K_2143, e8K_2145, e8K_616]
theorem e8ok_1244 : CheckData e8C_1244 e8K_1244 e8P_1244 e8G_1244 e8Ct_1244 e8Kt_1244 e8Q_1244 e8H_1244 := by
  decide +kernel
theorem e8ca_1244 : e8cert.CheckAt ⟨1244, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1244
def e8Ct_1245 : Fin 10 → Mat 10 := ![e8C_2148, e8C_1912, e8C_1306, e8C_1708, e8C_1260, e8C_617, e8C_1241, e8C_2149, e8C_2150, e8C_2151]
def e8Kt_1245 : Fin 10 → Fin 10 → ℕ := ![e8K_2148, e8K_1912, e8K_1306, e8K_1708, e8K_1260, e8K_617, e8K_1241, e8K_2149, e8K_2150, e8K_2151]
theorem e8ok_1245 : CheckData e8C_1245 e8K_1245 e8P_1245 e8G_1245 e8Ct_1245 e8Kt_1245 e8Q_1245 e8H_1245 := by
  decide +kernel
theorem e8ca_1245 : e8cert.CheckAt ⟨1245, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1245
def e8Ct_1246 : Fin 10 → Mat 10 := ![e8C_1275, e8C_1913, e8C_1301, e8C_1705, e8C_625, e8C_2152, e8C_1248, e8C_617, e8C_2153, e8C_1685]
def e8Kt_1246 : Fin 10 → Fin 10 → ℕ := ![e8K_1275, e8K_1913, e8K_1301, e8K_1705, e8K_625, e8K_2152, e8K_1248, e8K_617, e8K_2153, e8K_1685]
theorem e8ok_1246 : CheckData e8C_1246 e8K_1246 e8P_1246 e8G_1246 e8Ct_1246 e8Kt_1246 e8Q_1246 e8H_1246 := by
  decide +kernel
theorem e8ca_1246 : e8cert.CheckAt ⟨1246, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1246
def e8Ct_1247 : Fin 10 → Mat 10 := ![e8C_1276, e8C_1914, e8C_1303, e8C_1707, e8C_626, e8C_2150, e8C_619, e8C_2154, e8C_617, e8C_1686]
def e8Kt_1247 : Fin 10 → Fin 10 → ℕ := ![e8K_1276, e8K_1914, e8K_1303, e8K_1707, e8K_626, e8K_2150, e8K_619, e8K_2154, e8K_617, e8K_1686]
theorem e8ok_1247 : CheckData e8C_1247 e8K_1247 e8P_1247 e8G_1247 e8Ct_1247 e8Kt_1247 e8Q_1247 e8H_1247 := by
  decide +kernel
theorem e8ca_1247 : e8cert.CheckAt ⟨1247, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1247
def e8Ct_1248 : Fin 10 → Mat 10 := ![e8C_1278, e8C_1915, e8C_1309, e8C_1711, e8C_627, e8C_2155, e8C_618, e8C_1246, e8C_2156, e8C_1687]
def e8Kt_1248 : Fin 10 → Fin 10 → ℕ := ![e8K_1278, e8K_1915, e8K_1309, e8K_1711, e8K_627, e8K_2155, e8K_618, e8K_1246, e8K_2156, e8K_1687]
theorem e8ok_1248 : CheckData e8C_1248 e8K_1248 e8P_1248 e8G_1248 e8Ct_1248 e8Kt_1248 e8Q_1248 e8H_1248 := by
  decide +kernel
theorem e8ca_1248 : e8cert.CheckAt ⟨1248, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1248
def e8Ct_1249 : Fin 10 → Mat 10 := ![e8C_1279, e8C_1916, e8C_1311, e8C_1713, e8C_628, e8C_2142, e8C_2157, e8C_1250, e8C_618, e8C_1688]
def e8Kt_1249 : Fin 10 → Fin 10 → ℕ := ![e8K_1279, e8K_1916, e8K_1311, e8K_1713, e8K_628, e8K_2142, e8K_2157, e8K_1250, e8K_618, e8K_1688]
theorem e8ok_1249 : CheckData e8C_1249 e8K_1249 e8P_1249 e8G_1249 e8Ct_1249 e8Kt_1249 e8Q_1249 e8H_1249 := by
  decide +kernel
theorem e8ca_1249 : e8cert.CheckAt ⟨1249, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1249

theorem e8chunk24 : ∀ (i : ℕ) (h : i < 5739), 1200 ≤ i → i < 1250 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_1200, e8ca_1201, e8ca_1202, e8ca_1203, e8ca_1204, e8ca_1205, e8ca_1206, e8ca_1207, e8ca_1208, e8ca_1209, e8ca_1210, e8ca_1211, e8ca_1212, e8ca_1213, e8ca_1214, e8ca_1215, e8ca_1216, e8ca_1217, e8ca_1218, e8ca_1219, e8ca_1220, e8ca_1221, e8ca_1222, e8ca_1223, e8ca_1224, e8ca_1225, e8ca_1226, e8ca_1227, e8ca_1228, e8ca_1229, e8ca_1230, e8ca_1231, e8ca_1232, e8ca_1233, e8ca_1234, e8ca_1235, e8ca_1236, e8ca_1237, e8ca_1238, e8ca_1239, e8ca_1240, e8ca_1241, e8ca_1242, e8ca_1243, e8ca_1244, e8ca_1245, e8ca_1246, e8ca_1247, e8ca_1248, e8ca_1249]

end QuiverMutation.COQ3
