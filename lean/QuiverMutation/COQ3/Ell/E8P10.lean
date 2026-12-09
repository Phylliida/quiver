import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 500–549 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_500 : Fin 10 → Mat 10 := ![e8C_500, e8C_350, e8C_1061, e8C_189, e8C_500, e8C_489, e8C_1043, e8C_1053, e8C_1056, e8C_184]
def e8Kt_500 : Fin 10 → Fin 10 → ℕ := ![e8K_500, e8K_350, e8K_1061, e8K_189, e8K_500, e8K_489, e8K_1043, e8K_1053, e8K_1056, e8K_184]
theorem e8ok_500 : CheckData e8C_500 e8K_500 e8P_500 e8G_500 e8Ct_500 e8Kt_500 e8Q_500 e8H_500 := by
  decide +kernel
theorem e8ca_500 : e8cert.CheckAt ⟨500, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_500
def e8Ct_501 : Fin 10 → Mat 10 := ![e8C_190, e8C_351, e8C_1062, e8C_1071, e8C_525, e8C_505, e8C_185, e8C_1080, e8C_1081, e8C_520]
def e8Kt_501 : Fin 10 → Fin 10 → ℕ := ![e8K_190, e8K_351, e8K_1062, e8K_1071, e8K_525, e8K_505, e8K_185, e8K_1080, e8K_1081, e8K_520]
theorem e8ok_501 : CheckData e8C_501 e8K_501 e8P_501 e8G_501 e8Ct_501 e8Kt_501 e8Q_501 e8H_501 := by
  decide +kernel
theorem e8ca_501 : e8cert.CheckAt ⟨501, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_501
def e8Ct_502 : Fin 10 → Mat 10 := ![e8C_191, e8C_352, e8C_1063, e8C_1072, e8C_519, e8C_187, e8C_1082, e8C_185, e8C_1083, e8C_531]
def e8Kt_502 : Fin 10 → Fin 10 → ℕ := ![e8K_191, e8K_352, e8K_1063, e8K_1072, e8K_519, e8K_187, e8K_1082, e8K_185, e8K_1083, e8K_531]
theorem e8ok_502 : CheckData e8C_502 e8K_502 e8P_502 e8G_502 e8Ct_502 e8Kt_502 e8Q_502 e8H_502 := by
  decide +kernel
theorem e8ca_502 : e8cert.CheckAt ⟨502, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_502
def e8Ct_503 : Fin 10 → Mat 10 := ![e8C_192, e8C_353, e8C_1064, e8C_1073, e8C_521, e8C_188, e8C_1081, e8C_1084, e8C_185, e8C_534]
def e8Kt_503 : Fin 10 → Fin 10 → ℕ := ![e8K_192, e8K_353, e8K_1064, e8K_1073, e8K_521, e8K_188, e8K_1081, e8K_1084, e8K_185, e8K_534]
theorem e8ok_503 : CheckData e8C_503 e8K_503 e8P_503 e8G_503 e8Ct_503 e8Kt_503 e8Q_503 e8H_503 := by
  decide +kernel
theorem e8ca_503 : e8cert.CheckAt ⟨503, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_503
def e8Ct_504 : Fin 10 → Mat 10 := ![e8C_522, e8C_354, e8C_962, e8C_1023, e8C_522, e8C_219, e8C_199, e8C_531, e8C_534, e8C_185]
def e8Kt_504 : Fin 10 → Fin 10 → ℕ := ![e8K_522, e8K_354, e8K_962, e8K_1023, e8K_522, e8K_219, e8K_199, e8K_531, e8K_534, e8K_185]
theorem e8ok_504 : CheckData e8C_504 e8K_504 e8P_504 e8G_504 e8Ct_504 e8Kt_504 e8Q_504 e8H_504 := by
  decide +kernel
theorem e8ca_504 : e8cert.CheckAt ⟨504, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_504
def e8Ct_505 : Fin 10 → Mat 10 := ![e8C_194, e8C_355, e8C_1065, e8C_1074, e8C_528, e8C_186, e8C_501, e8C_1085, e8C_1086, e8C_544]
def e8Kt_505 : Fin 10 → Fin 10 → ℕ := ![e8K_194, e8K_355, e8K_1065, e8K_1074, e8K_528, e8K_186, e8K_501, e8K_1085, e8K_1086, e8K_544]
theorem e8ok_505 : CheckData e8C_505 e8K_505 e8P_505 e8G_505 e8Ct_505 e8Kt_505 e8Q_505 e8H_505 := by
  decide +kernel
theorem e8ca_505 : e8cert.CheckAt ⟨505, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_505
def e8Ct_506 : Fin 10 → Mat 10 := ![e8C_195, e8C_356, e8C_1066, e8C_1075, e8C_195, e8C_1087, e8C_509, e8C_186, e8C_1088, e8C_550]
def e8Kt_506 : Fin 10 → Fin 10 → ℕ := ![e8K_195, e8K_356, e8K_1066, e8K_1075, e8K_195, e8K_1087, e8K_509, e8K_186, e8K_1088, e8K_550]
theorem e8ok_506 : CheckData e8C_506 e8K_506 e8P_506 e8G_506 e8Ct_506 e8Kt_506 e8Q_506 e8H_506 := by
  decide +kernel
theorem e8ca_506 : e8cert.CheckAt ⟨506, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_506
def e8Ct_507 : Fin 10 → Mat 10 := ![e8C_196, e8C_357, e8C_1067, e8C_1076, e8C_196, e8C_1086, e8C_188, e8C_1089, e8C_186, e8C_552]
def e8Kt_507 : Fin 10 → Fin 10 → ℕ := ![e8K_196, e8K_357, e8K_1067, e8K_1076, e8K_196, e8K_1086, e8K_188, e8K_1089, e8K_186, e8K_552]
theorem e8ok_507 : CheckData e8C_507 e8K_507 e8P_507 e8G_507 e8Ct_507 e8Kt_507 e8Q_507 e8H_507 := by
  decide +kernel
theorem e8ca_507 : e8cert.CheckAt ⟨507, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_507
def e8Ct_508 : Fin 10 → Mat 10 := ![e8C_508, e8C_358, e8C_977, e8C_1043, e8C_508, e8C_209, e8C_189, e8C_550, e8C_552, e8C_186]
def e8Kt_508 : Fin 10 → Fin 10 → ℕ := ![e8K_508, e8K_358, e8K_977, e8K_1043, e8K_508, e8K_209, e8K_189, e8K_550, e8K_552, e8K_186]
theorem e8ok_508 : CheckData e8C_508 e8K_508 e8P_508 e8G_508 e8Ct_508 e8Kt_508 e8Q_508 e8H_508 := by
  decide +kernel
theorem e8ca_508 : e8cert.CheckAt ⟨508, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_508
def e8Ct_509 : Fin 10 → Mat 10 := ![e8C_197, e8C_359, e8C_1068, e8C_1077, e8C_197, e8C_541, e8C_187, e8C_506, e8C_1090, e8C_555]
def e8Kt_509 : Fin 10 → Fin 10 → ℕ := ![e8K_197, e8K_359, e8K_1068, e8K_1077, e8K_197, e8K_541, e8K_187, e8K_506, e8K_1090, e8K_555]
theorem e8ok_509 : CheckData e8C_509 e8K_509 e8P_509 e8G_509 e8Ct_509 e8Kt_509 e8Q_509 e8H_509 := by
  decide +kernel
theorem e8ca_509 : e8cert.CheckAt ⟨509, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_509
def e8Ct_510 : Fin 10 → Mat 10 := ![e8C_198, e8C_360, e8C_1069, e8C_1078, e8C_198, e8C_1083, e8C_1091, e8C_512, e8C_187, e8C_557]
def e8Kt_510 : Fin 10 → Fin 10 → ℕ := ![e8K_198, e8K_360, e8K_1069, e8K_1078, e8K_198, e8K_1083, e8K_1091, e8K_512, e8K_187, e8K_557]
theorem e8ok_510 : CheckData e8C_510 e8K_510 e8P_510 e8G_510 e8Ct_510 e8Kt_510 e8Q_510 e8H_510 := by
  decide +kernel
theorem e8ca_510 : e8cert.CheckAt ⟨510, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_510
def e8Ct_511 : Fin 10 → Mat 10 := ![e8C_511, e8C_361, e8C_986, e8C_1053, e8C_511, e8C_215, e8C_555, e8C_189, e8C_557, e8C_187]
def e8Kt_511 : Fin 10 → Fin 10 → ℕ := ![e8K_511, e8K_361, e8K_986, e8K_1053, e8K_511, e8K_215, e8K_555, e8K_189, e8K_557, e8K_187]
theorem e8ok_511 : CheckData e8C_511 e8K_511 e8P_511 e8G_511 e8Ct_511 e8Kt_511 e8Q_511 e8H_511 := by
  decide +kernel
theorem e8ca_511 : e8cert.CheckAt ⟨511, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_511
def e8Ct_512 : Fin 10 → Mat 10 := ![e8C_199, e8C_362, e8C_1070, e8C_1079, e8C_199, e8C_1084, e8C_522, e8C_188, e8C_510, e8C_559]
def e8Kt_512 : Fin 10 → Fin 10 → ℕ := ![e8K_199, e8K_362, e8K_1070, e8K_1079, e8K_199, e8K_1084, e8K_522, e8K_188, e8K_510, e8K_559]
theorem e8ok_512 : CheckData e8C_512 e8K_512 e8P_512 e8G_512 e8Ct_512 e8Kt_512 e8Q_512 e8H_512 := by
  decide +kernel
theorem e8ca_512 : e8cert.CheckAt ⟨512, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_512
def e8Ct_513 : Fin 10 → Mat 10 := ![e8C_513, e8C_363, e8C_989, e8C_1056, e8C_513, e8C_218, e8C_552, e8C_559, e8C_189, e8C_188]
def e8Kt_513 : Fin 10 → Fin 10 → ℕ := ![e8K_513, e8K_363, e8K_989, e8K_1056, e8K_513, e8K_218, e8K_552, e8K_559, e8K_189, e8K_188]
theorem e8ok_513 : CheckData e8C_513 e8K_513 e8P_513 e8G_513 e8Ct_513 e8Kt_513 e8Q_513 e8H_513 := by
  decide +kernel
theorem e8ca_513 : e8cert.CheckAt ⟨513, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_513
def e8Ct_514 : Fin 10 → Mat 10 := ![e8C_1080, e8C_364, e8C_943, e8C_1004, e8C_539, e8C_526, e8C_517, e8C_190, e8C_1092, e8C_1093]
def e8Kt_514 : Fin 10 → Fin 10 → ℕ := ![e8K_1080, e8K_364, e8K_943, e8K_1004, e8K_539, e8K_526, e8K_517, e8K_190, e8K_1092, e8K_1093]
theorem e8ok_514 : CheckData e8C_514 e8K_514 e8P_514 e8G_514 e8Ct_514 e8Kt_514 e8Q_514 e8H_514 := by
  decide +kernel
theorem e8ca_514 : e8cert.CheckAt ⟨514, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_514
def e8Ct_515 : Fin 10 → Mat 10 := ![e8C_1081, e8C_365, e8C_944, e8C_1005, e8C_540, e8C_527, e8C_192, e8C_1080, e8C_190, e8C_1094]
def e8Kt_515 : Fin 10 → Fin 10 → ℕ := ![e8K_1081, e8K_365, e8K_944, e8K_1005, e8K_540, e8K_527, e8K_192, e8K_1080, e8K_190, e8K_1094]
theorem e8ok_515 : CheckData e8C_515 e8K_515 e8P_515 e8G_515 e8Ct_515 e8Kt_515 e8Q_515 e8H_515 := by
  decide +kernel
theorem e8ca_515 : e8cert.CheckAt ⟨515, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_515
def e8Ct_516 : Fin 10 → Mat 10 := ![e8C_1095, e8C_366, e8C_1096, e8C_1097, e8C_541, e8C_528, e8C_525, e8C_1098, e8C_1094, e8C_190]
def e8Kt_516 : Fin 10 → Fin 10 → ℕ := ![e8K_1095, e8K_366, e8K_1096, e8K_1097, e8K_541, e8K_528, e8K_525, e8K_1098, e8K_1094, e8K_190]
theorem e8ok_516 : CheckData e8C_516 e8K_516 e8P_516 e8G_516 e8Ct_516 e8Kt_516 e8Q_516 e8H_516 := by
  decide +kernel
theorem e8ca_516 : e8cert.CheckAt ⟨516, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_516
def e8Ct_517 : Fin 10 → Mat 10 := ![e8C_1082, e8C_367, e8C_946, e8C_1007, e8C_542, e8C_532, e8C_191, e8C_514, e8C_1099, e8C_539]
def e8Kt_517 : Fin 10 → Fin 10 → ℕ := ![e8K_1082, e8K_367, e8K_946, e8K_1007, e8K_542, e8K_532, e8K_191, e8K_514, e8K_1099, e8K_539]
theorem e8ok_517 : CheckData e8C_517 e8K_517 e8P_517 e8G_517 e8Ct_517 e8Kt_517 e8Q_517 e8H_517 := by
  decide +kernel
theorem e8ca_517 : e8cert.CheckAt ⟨517, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_517
def e8Ct_518 : Fin 10 → Mat 10 := ![e8C_1083, e8C_368, e8C_947, e8C_1008, e8C_543, e8C_198, e8C_1081, e8C_520, e8C_191, e8C_1100]
def e8Kt_518 : Fin 10 → Fin 10 → ℕ := ![e8K_1083, e8K_368, e8K_947, e8K_1008, e8K_543, e8K_198, e8K_1081, e8K_520, e8K_191, e8K_1100]
theorem e8ok_518 : CheckData e8C_518 e8K_518 e8P_518 e8G_518 e8Ct_518 e8Kt_518 e8Q_518 e8H_518 := by
  decide +kernel
theorem e8ca_518 : e8cert.CheckAt ⟨518, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_518
def e8Ct_519 : Fin 10 → Mat 10 := ![e8C_1089, e8C_369, e8C_1101, e8C_1102, e8C_537, e8C_502, e8C_1103, e8C_193, e8C_1100, e8C_191]
def e8Kt_519 : Fin 10 → Fin 10 → ℕ := ![e8K_1089, e8K_369, e8K_1101, e8K_1102, e8K_537, e8K_502, e8K_1103, e8K_193, e8K_1100, e8K_191]
theorem e8ok_519 : CheckData e8C_519 e8K_519 e8P_519 e8G_519 e8Ct_519 e8Kt_519 e8Q_519 e8H_519 := by
  decide +kernel
theorem e8ca_519 : e8cert.CheckAt ⟨519, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_519
def e8Ct_520 : Fin 10 → Mat 10 := ![e8C_1084, e8C_370, e8C_949, e8C_1010, e8C_544, e8C_199, e8C_501, e8C_192, e8C_518, e8C_1095]
def e8Kt_520 : Fin 10 → Fin 10 → ℕ := ![e8K_1084, e8K_370, e8K_949, e8K_1010, e8K_544, e8K_199, e8K_501, e8K_192, e8K_518, e8K_1095]
theorem e8ok_520 : CheckData e8C_520 e8K_520 e8P_520 e8G_520 e8Ct_520 e8Kt_520 e8Q_520 e8H_520 := by
  decide +kernel
theorem e8ca_520 : e8cert.CheckAt ⟨520, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_520
def e8Ct_521 : Fin 10 → Mat 10 := ![e8C_1091, e8C_371, e8C_1104, e8C_1105, e8C_538, e8C_503, e8C_1106, e8C_1095, e8C_193, e8C_192]
def e8Kt_521 : Fin 10 → Fin 10 → ℕ := ![e8K_1091, e8K_371, e8K_1104, e8K_1105, e8K_538, e8K_503, e8K_1106, e8K_1095, e8K_193, e8K_192]
theorem e8ok_521 : CheckData e8C_521 e8K_521 e8P_521 e8G_521 e8Ct_521 e8Kt_521 e8Q_521 e8H_521 := by
  decide +kernel
theorem e8ca_521 : e8cert.CheckAt ⟨521, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_521
def e8Ct_522 : Fin 10 → Mat 10 := ![e8C_193, e8C_372, e8C_1107, e8C_1108, e8C_558, e8C_504, e8C_512, e8C_1089, e8C_1091, e8C_504]
def e8Kt_522 : Fin 10 → Fin 10 → ℕ := ![e8K_193, e8K_372, e8K_1107, e8K_1108, e8K_558, e8K_504, e8K_512, e8K_1089, e8K_1091, e8K_504]
theorem e8ok_522 : CheckData e8C_522 e8K_522 e8P_522 e8G_522 e8Ct_522 e8Kt_522 e8Q_522 e8H_522 := by
  decide +kernel
theorem e8ca_522 : e8cert.CheckAt ⟨522, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_522
def e8Ct_523 : Fin 10 → Mat 10 := ![e8C_1107, e8C_895, e8C_193, e8C_1109, e8C_535, e8C_681, e8C_1110, e8C_1101, e8C_1104, e8C_429]
def e8Kt_523 : Fin 10 → Fin 10 → ℕ := ![e8K_1107, e8K_895, e8K_193, e8K_1109, e8K_535, e8K_681, e8K_1110, e8K_1101, e8K_1104, e8K_429]
theorem e8ok_523 : CheckData e8C_523 e8K_523 e8P_523 e8G_523 e8Ct_523 e8Kt_523 e8Q_523 e8H_523 := by
  decide +kernel
theorem e8ca_523 : e8cert.CheckAt ⟨523, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_523
def e8Ct_524 : Fin 10 → Mat 10 := ![e8C_1108, e8C_374, e8C_1109, e8C_193, e8C_536, e8C_997, e8C_1111, e8C_1102, e8C_1105, e8C_463]
def e8Kt_524 : Fin 10 → Fin 10 → ℕ := ![e8K_1108, e8K_374, e8K_1109, e8K_193, e8K_536, e8K_997, e8K_1111, e8K_1102, e8K_1105, e8K_463]
theorem e8ok_524 : CheckData e8C_524 e8K_524 e8P_524 e8G_524 e8Ct_524 e8Kt_524 e8Q_524 e8H_524 := by
  decide +kernel
theorem e8ca_524 : e8cert.CheckAt ⟨524, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_524
def e8Ct_525 : Fin 10 → Mat 10 := ![e8C_1084, e8C_375, e8C_1110, e8C_1111, e8C_532, e8C_501, e8C_193, e8C_1099, e8C_1106, e8C_516]
def e8Kt_525 : Fin 10 → Fin 10 → ℕ := ![e8K_1084, e8K_375, e8K_1110, e8K_1111, e8K_532, e8K_501, e8K_193, e8K_1099, e8K_1106, e8K_516]
theorem e8ok_525 : CheckData e8C_525 e8K_525 e8P_525 e8G_525 e8Ct_525 e8Kt_525 e8Q_525 e8H_525 := by
  decide +kernel
theorem e8ca_525 : e8cert.CheckAt ⟨525, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_525
def e8Ct_526 : Fin 10 → Mat 10 := ![e8C_1085, e8C_376, e8C_953, e8C_1014, e8C_528, e8C_529, e8C_514, e8C_194, e8C_1098, e8C_1085]
def e8Kt_526 : Fin 10 → Fin 10 → ℕ := ![e8K_1085, e8K_376, e8K_953, e8K_1014, e8K_528, e8K_529, e8K_514, e8K_194, e8K_1098, e8K_1085]
theorem e8ok_526 : CheckData e8C_526 e8K_526 e8P_526 e8G_526 e8Ct_526 e8Kt_526 e8Q_526 e8H_526 := by
  decide +kernel
theorem e8ca_526 : e8cert.CheckAt ⟨526, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_526
def e8Ct_527 : Fin 10 → Mat 10 := ![e8C_1086, e8C_377, e8C_954, e8C_1015, e8C_545, e8C_196, e8C_515, e8C_1082, e8C_194, e8C_546]
def e8Kt_527 : Fin 10 → Fin 10 → ℕ := ![e8K_1086, e8K_377, e8K_954, e8K_1015, e8K_545, e8K_196, e8K_515, e8K_1082, e8K_194, e8K_546]
theorem e8ok_527 : CheckData e8C_527 e8K_527 e8P_527 e8G_527 e8Ct_527 e8Kt_527 e8Q_527 e8H_527 := by
  decide +kernel
theorem e8ca_527 : e8cert.CheckAt ⟨527, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_527
def e8Ct_528 : Fin 10 → Mat 10 := ![e8C_553, e8C_378, e8C_978, e8C_1045, e8C_210, e8C_505, e8C_516, e8C_526, e8C_546, e8C_194]
def e8Kt_528 : Fin 10 → Fin 10 → ℕ := ![e8K_553, e8K_378, e8K_978, e8K_1045, e8K_210, e8K_505, e8K_516, e8K_526, e8K_546, e8K_194]
theorem e8ok_528 : CheckData e8C_528 e8K_528 e8P_528 e8G_528 e8Ct_528 e8Kt_528 e8Q_528 e8H_528 := by
  decide +kernel
theorem e8ca_528 : e8cert.CheckAt ⟨528, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_528
def e8Ct_529 : Fin 10 → Mat 10 := ![e8C_1087, e8C_379, e8C_956, e8C_1017, e8C_538, e8C_195, e8C_532, e8C_526, e8C_1106, e8C_540]
def e8Kt_529 : Fin 10 → Fin 10 → ℕ := ![e8K_1087, e8K_379, e8K_956, e8K_1017, e8K_538, e8K_195, e8K_532, e8K_526, e8K_1106, e8K_540]
theorem e8ok_529 : CheckData e8C_529 e8K_529 e8P_529 e8G_529 e8Ct_529 e8Kt_529 e8Q_529 e8H_529 := by
  decide +kernel
theorem e8ca_529 : e8cert.CheckAt ⟨529, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_529
def e8Ct_530 : Fin 10 → Mat 10 := ![e8C_1088, e8C_380, e8C_957, e8C_1018, e8C_214, e8C_1083, e8C_533, e8C_531, e8C_195, e8C_1088]
def e8Kt_530 : Fin 10 → Fin 10 → ℕ := ![e8K_1088, e8K_380, e8K_957, e8K_1018, e8K_214, e8K_1083, e8K_533, e8K_531, e8K_195, e8K_1088]
theorem e8ok_530 : CheckData e8C_530 e8K_530 e8P_530 e8G_530 e8Ct_530 e8Kt_530 e8Q_530 e8H_530 := by
  decide +kernel
theorem e8ca_530 : e8cert.CheckAt ⟨530, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_530
def e8Ct_531 : Fin 10 → Mat 10 := ![e8C_1089, e8C_381, e8C_958, e8C_1019, e8C_215, e8C_502, e8C_504, e8C_196, e8C_530, e8C_1089]
def e8Kt_531 : Fin 10 → Fin 10 → ℕ := ![e8K_1089, e8K_381, e8K_958, e8K_1019, e8K_215, e8K_502, e8K_504, e8K_196, e8K_530, e8K_1089]
theorem e8ok_531 : CheckData e8C_531 e8K_531 e8P_531 e8G_531 e8Ct_531 e8Kt_531 e8Q_531 e8H_531 := by
  decide +kernel
theorem e8ca_531 : e8cert.CheckAt ⟨531, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_531
def e8Ct_532 : Fin 10 → Mat 10 := ![e8C_541, e8C_382, e8C_959, e8C_1020, e8C_200, e8C_197, e8C_517, e8C_529, e8C_525, e8C_201]
def e8Kt_532 : Fin 10 → Fin 10 → ℕ := ![e8K_541, e8K_382, e8K_959, e8K_1020, e8K_200, e8K_197, e8K_517, e8K_529, e8K_525, e8K_201]
theorem e8ok_532 : CheckData e8C_532 e8K_532 e8P_532 e8G_532 e8Ct_532 e8Kt_532 e8Q_532 e8H_532 := by
  decide +kernel
theorem e8ca_532 : e8cert.CheckAt ⟨532, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_532
def e8Ct_533 : Fin 10 → Mat 10 := ![e8C_1090, e8C_383, e8C_960, e8C_1021, e8C_217, e8C_1084, e8C_534, e8C_530, e8C_197, e8C_1090]
def e8Kt_533 : Fin 10 → Fin 10 → ℕ := ![e8K_1090, e8K_383, e8K_960, e8K_1021, e8K_217, e8K_1084, e8K_534, e8K_530, e8K_197, e8K_1090]
theorem e8ok_533 : CheckData e8C_533 e8K_533 e8P_533 e8G_533 e8Ct_533 e8Kt_533 e8Q_533 e8H_533 := by
  decide +kernel
theorem e8ca_533 : e8cert.CheckAt ⟨533, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_533
def e8Ct_534 : Fin 10 → Mat 10 := ![e8C_1091, e8C_384, e8C_961, e8C_1022, e8C_218, e8C_503, e8C_198, e8C_504, e8C_533, e8C_1091]
def e8Kt_534 : Fin 10 → Fin 10 → ℕ := ![e8K_1091, e8K_384, e8K_961, e8K_1022, e8K_218, e8K_503, e8K_198, e8K_504, e8K_533, e8K_1091]
theorem e8ok_534 : CheckData e8C_534 e8K_534 e8P_534 e8G_534 e8Ct_534 e8Kt_534 e8Q_534 e8H_534 := by
  decide +kernel
theorem e8ca_534 : e8cert.CheckAt ⟨534, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_534
def e8Ct_535 : Fin 10 → Mat 10 := ![e8C_287, e8C_899, e8C_200, e8C_1112, e8C_283, e8C_523, e8C_959, e8C_974, e8C_983, e8C_451]
def e8Kt_535 : Fin 10 → Fin 10 → ℕ := ![e8K_287, e8K_899, e8K_200, e8K_1112, e8K_283, e8K_523, e8K_959, e8K_974, e8K_983, e8K_451]
theorem e8ok_535 : CheckData e8C_535 e8K_535 e8P_535 e8G_535 e8Ct_535 e8Kt_535 e8Q_535 e8H_535 := by
  decide +kernel
theorem e8ca_535 : e8cert.CheckAt ⟨535, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_535
def e8Ct_536 : Fin 10 → Mat 10 := ![e8C_470, e8C_386, e8C_1112, e8C_200, e8C_470, e8C_524, e8C_1020, e8C_1040, e8C_1050, e8C_486]
def e8Kt_536 : Fin 10 → Fin 10 → ℕ := ![e8K_470, e8K_386, e8K_1112, e8K_200, e8K_470, e8K_524, e8K_1020, e8K_1040, e8K_1050, e8K_486]
theorem e8ok_536 : CheckData e8C_536 e8K_536 e8P_536 e8G_536 e8Ct_536 e8Kt_536 e8Q_536 e8H_536 := by
  decide +kernel
theorem e8ca_536 : e8cert.CheckAt ⟨536, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_536
def e8Ct_537 : Fin 10 → Mat 10 := ![e8C_202, e8C_387, e8C_974, e8C_1040, e8C_202, e8C_519, e8C_542, e8C_200, e8C_548, e8C_207]
def e8Kt_537 : Fin 10 → Fin 10 → ℕ := ![e8K_202, e8K_387, e8K_974, e8K_1040, e8K_202, e8K_519, e8K_542, e8K_200, e8K_548, e8K_207]
theorem e8ok_537 : CheckData e8C_537 e8K_537 e8P_537 e8G_537 e8Ct_537 e8Kt_537 e8Q_537 e8H_537 := by
  decide +kernel
theorem e8ca_537 : e8cert.CheckAt ⟨537, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_537
def e8Ct_538 : Fin 10 → Mat 10 := ![e8C_203, e8C_388, e8C_983, e8C_1050, e8C_203, e8C_521, e8C_529, e8C_553, e8C_200, e8C_213]
def e8Kt_538 : Fin 10 → Fin 10 → ℕ := ![e8K_203, e8K_388, e8K_983, e8K_1050, e8K_203, e8K_521, e8K_529, e8K_553, e8K_200, e8K_213]
theorem e8ok_538 : CheckData e8C_538 e8K_538 e8P_538 e8G_538 e8Ct_538 e8Kt_538 e8Q_538 e8H_538 := by
  decide +kernel
theorem e8ca_538 : e8cert.CheckAt ⟨538, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_538
def e8Ct_539 : Fin 10 → Mat 10 := ![e8C_517, e8C_389, e8C_963, e8C_1028, e8C_546, e8C_514, e8C_542, e8C_201, e8C_1093, e8C_1103]
def e8Kt_539 : Fin 10 → Fin 10 → ℕ := ![e8K_517, e8K_389, e8K_963, e8K_1028, e8K_546, e8K_514, e8K_542, e8K_201, e8K_1093, e8K_1103]
theorem e8ok_539 : CheckData e8C_539 e8K_539 e8P_539 e8G_539 e8Ct_539 e8Kt_539 e8Q_539 e8H_539 := by
  decide +kernel
theorem e8ca_539 : e8cert.CheckAt ⟨539, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_539
def e8Ct_540 : Fin 10 → Mat 10 := ![e8C_529, e8C_390, e8C_964, e8C_1029, e8C_547, e8C_515, e8C_203, e8C_1085, e8C_201, e8C_1087]
def e8Kt_540 : Fin 10 → Fin 10 → ℕ := ![e8K_529, e8K_390, e8K_964, e8K_1029, e8K_547, e8K_515, e8K_203, e8K_1085, e8K_201, e8K_1087]
theorem e8ok_540 : CheckData e8C_540 e8K_540 e8P_540 e8G_540 e8Ct_540 e8Kt_540 e8Q_540 e8H_540 := by
  decide +kernel
theorem e8ca_540 : e8cert.CheckAt ⟨540, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_540
def e8Ct_541 : Fin 10 → Mat 10 := ![e8C_509, e8C_391, e8C_1113, e8C_1114, e8C_545, e8C_516, e8C_532, e8C_1082, e8C_1087, e8C_201]
def e8Kt_541 : Fin 10 → Fin 10 → ℕ := ![e8K_509, e8K_391, e8K_1113, e8K_1114, e8K_545, e8K_516, e8K_532, e8K_1082, e8K_1087, e8K_201]
theorem e8ok_541 : CheckData e8C_541 e8K_541 e8P_541 e8G_541 e8Ct_541 e8Kt_541 e8Q_541 e8H_541 := by
  decide +kernel
theorem e8ca_541 : e8cert.CheckAt ⟨541, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_541
def e8Ct_542 : Fin 10 → Mat 10 := ![e8C_542, e8C_392, e8C_966, e8C_1031, e8C_537, e8C_517, e8C_202, e8C_539, e8C_1103, e8C_542]
def e8Kt_542 : Fin 10 → Fin 10 → ℕ := ![e8K_542, e8K_392, e8K_966, e8K_1031, e8K_537, e8K_517, e8K_202, e8K_539, e8K_1103, e8K_542]
theorem e8ok_542 : CheckData e8C_542 e8K_542 e8P_542 e8G_542 e8Ct_542 e8Kt_542 e8Q_542 e8H_542 := by
  decide +kernel
theorem e8ca_542 : e8cert.CheckAt ⟨542, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_542
def e8Ct_543 : Fin 10 → Mat 10 := ![e8C_548, e8C_393, e8C_967, e8C_1032, e8C_208, e8C_518, e8C_1086, e8C_544, e8C_202, e8C_548]
def e8Kt_543 : Fin 10 → Fin 10 → ℕ := ![e8K_548, e8K_393, e8K_967, e8K_1032, e8K_208, e8K_518, e8K_1086, e8K_544, e8K_202, e8K_548]
theorem e8ok_543 : CheckData e8C_543 e8K_543 e8P_543 e8G_543 e8Ct_543 e8Kt_543 e8Q_543 e8H_543 := by
  decide +kernel
theorem e8ca_543 : e8cert.CheckAt ⟨543, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_543
def e8Ct_544 : Fin 10 → Mat 10 := ![e8C_553, e8C_394, e8C_968, e8C_1033, e8C_209, e8C_520, e8C_505, e8C_203, e8C_543, e8C_553]
def e8Kt_544 : Fin 10 → Fin 10 → ℕ := ![e8K_553, e8K_394, e8K_968, e8K_1033, e8K_209, e8K_520, e8K_505, e8K_203, e8K_543, e8K_553]
theorem e8ok_544 : CheckData e8C_544 e8K_544 e8P_544 e8G_544 e8Ct_544 e8Kt_544 e8Q_544 e8H_544 := by
  decide +kernel
theorem e8ca_544 : e8cert.CheckAt ⟨544, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_544
def e8Ct_545 : Fin 10 → Mat 10 := ![e8C_204, e8C_395, e8C_979, e8C_1046, e8C_204, e8C_210, e8C_541, e8C_527, e8C_547, e8C_212]
def e8Kt_545 : Fin 10 → Fin 10 → ℕ := ![e8K_204, e8K_395, e8K_979, e8K_1046, e8K_204, e8K_210, e8K_541, e8K_527, e8K_547, e8K_212]
theorem e8ok_545 : CheckData e8C_545 e8K_545 e8P_545 e8G_545 e8Ct_545 e8Kt_545 e8Q_545 e8H_545 := by
  decide +kernel
theorem e8ca_545 : e8cert.CheckAt ⟨545, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_545
def e8Ct_546 : Fin 10 → Mat 10 := ![e8C_527, e8C_396, e8C_969, e8C_1035, e8C_548, e8C_528, e8C_539, e8C_204, e8C_1094, e8C_1086]
def e8Kt_546 : Fin 10 → Fin 10 → ℕ := ![e8K_527, e8K_396, e8K_969, e8K_1035, e8K_548, e8K_528, e8K_539, e8K_204, e8K_1094, e8K_1086]
theorem e8ok_546 : CheckData e8C_546 e8K_546 e8P_546 e8G_546 e8Ct_546 e8Kt_546 e8Q_546 e8H_546 := by
  decide +kernel
theorem e8ca_546 : e8cert.CheckAt ⟨546, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_546
def e8Ct_547 : Fin 10 → Mat 10 := ![e8C_547, e8C_397, e8C_970, e8C_1036, e8C_206, e8C_545, e8C_540, e8C_1087, e8C_204, e8C_547]
def e8Kt_547 : Fin 10 → Fin 10 → ℕ := ![e8K_547, e8K_397, e8K_970, e8K_1036, e8K_206, e8K_545, e8K_540, e8K_1087, e8K_204, e8K_547]
theorem e8ok_547 : CheckData e8C_547 e8K_547 e8P_547 e8G_547 e8Ct_547 e8Kt_547 e8Q_547 e8H_547 := by
  decide +kernel
theorem e8ca_547 : e8cert.CheckAt ⟨547, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_547
def e8Ct_548 : Fin 10 → Mat 10 := ![e8C_543, e8C_398, e8C_971, e8C_1037, e8C_205, e8C_553, e8C_537, e8C_546, e8C_1100, e8C_543]
def e8Kt_548 : Fin 10 → Fin 10 → ℕ := ![e8K_543, e8K_398, e8K_971, e8K_1037, e8K_205, e8K_553, e8K_537, e8K_546, e8K_1100, e8K_543]
theorem e8ok_548 : CheckData e8C_548 e8K_548 e8P_548 e8G_548 e8Ct_548 e8Kt_548 e8Q_548 e8H_548 := by
  decide +kernel
theorem e8ca_548 : e8cert.CheckAt ⟨548, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_548
def e8Ct_549 : Fin 10 → Mat 10 := ![e8C_549, e8C_399, e8C_972, e8C_1038, e8C_1088, e8C_554, e8C_551, e8C_550, e8C_205, e8C_549]
def e8Kt_549 : Fin 10 → Fin 10 → ℕ := ![e8K_549, e8K_399, e8K_972, e8K_1038, e8K_1088, e8K_554, e8K_551, e8K_550, e8K_205, e8K_549]
theorem e8ok_549 : CheckData e8C_549 e8K_549 e8P_549 e8G_549 e8Ct_549 e8Kt_549 e8Q_549 e8H_549 := by
  decide +kernel
theorem e8ca_549 : e8cert.CheckAt ⟨549, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_549

theorem e8chunk10 : ∀ (i : ℕ) (h : i < 5739), 500 ≤ i → i < 550 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_500, e8ca_501, e8ca_502, e8ca_503, e8ca_504, e8ca_505, e8ca_506, e8ca_507, e8ca_508, e8ca_509, e8ca_510, e8ca_511, e8ca_512, e8ca_513, e8ca_514, e8ca_515, e8ca_516, e8ca_517, e8ca_518, e8ca_519, e8ca_520, e8ca_521, e8ca_522, e8ca_523, e8ca_524, e8ca_525, e8ca_526, e8ca_527, e8ca_528, e8ca_529, e8ca_530, e8ca_531, e8ca_532, e8ca_533, e8ca_534, e8ca_535, e8ca_536, e8ca_537, e8ca_538, e8ca_539, e8ca_540, e8ca_541, e8ca_542, e8ca_543, e8ca_544, e8ca_545, e8ca_546, e8ca_547, e8ca_548, e8ca_549]

end QuiverMutation.COQ3
