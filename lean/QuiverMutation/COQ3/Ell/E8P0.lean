import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 0–49 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_0 : Fin 10 → Mat 10 := ![e8C_0, e8C_1, e8C_2, e8C_3, e8C_4, e8C_5, e8C_6, e8C_7, e8C_8, e8C_0]
def e8Kt_0 : Fin 10 → Fin 10 → ℕ := ![e8K_0, e8K_1, e8K_2, e8K_3, e8K_4, e8K_5, e8K_6, e8K_7, e8K_8, e8K_0]
theorem e8ok_0 : CheckData e8C_0 e8K_0 e8P_0 e8G_0 e8Ct_0 e8Kt_0 e8Q_0 e8H_0 := by
  decide +kernel
theorem e8ca_0 : e8cert.CheckAt ⟨0, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_0
def e8Ct_1 : Fin 10 → Mat 10 := ![e8C_1, e8C_0, e8C_9, e8C_10, e8C_11, e8C_12, e8C_13, e8C_14, e8C_15, e8C_1]
def e8Kt_1 : Fin 10 → Fin 10 → ℕ := ![e8K_1, e8K_0, e8K_9, e8K_10, e8K_11, e8K_12, e8K_13, e8K_14, e8K_15, e8K_1]
theorem e8ok_1 : CheckData e8C_1 e8K_1 e8P_1 e8G_1 e8Ct_1 e8Kt_1 e8Q_1 e8H_1 := by
  decide +kernel
theorem e8ca_1 : e8cert.CheckAt ⟨1, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1
def e8Ct_2 : Fin 10 → Mat 10 := ![e8C_9, e8C_16, e8C_0, e8C_17, e8C_18, e8C_19, e8C_20, e8C_21, e8C_22, e8C_9]
def e8Kt_2 : Fin 10 → Fin 10 → ℕ := ![e8K_9, e8K_16, e8K_0, e8K_17, e8K_18, e8K_19, e8K_20, e8K_21, e8K_22, e8K_9]
theorem e8ok_2 : CheckData e8C_2 e8K_2 e8P_2 e8G_2 e8Ct_2 e8Kt_2 e8Q_2 e8H_2 := by
  decide +kernel
theorem e8ca_2 : e8cert.CheckAt ⟨2, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2
def e8Ct_3 : Fin 10 → Mat 10 := ![e8C_3, e8C_10, e8C_17, e8C_0, e8C_23, e8C_24, e8C_25, e8C_26, e8C_27, e8C_3]
def e8Kt_3 : Fin 10 → Fin 10 → ℕ := ![e8K_3, e8K_10, e8K_17, e8K_0, e8K_23, e8K_24, e8K_25, e8K_26, e8K_27, e8K_3]
theorem e8ok_3 : CheckData e8C_3 e8K_3 e8P_3 e8G_3 e8Ct_3 e8Kt_3 e8Q_3 e8H_3 := by
  decide +kernel
theorem e8ca_3 : e8cert.CheckAt ⟨3, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_3
def e8Ct_4 : Fin 10 → Mat 10 := ![e8C_28, e8C_11, e8C_18, e8C_23, e8C_0, e8C_29, e8C_30, e8C_31, e8C_32, e8C_28]
def e8Kt_4 : Fin 10 → Fin 10 → ℕ := ![e8K_28, e8K_11, e8K_18, e8K_23, e8K_0, e8K_29, e8K_30, e8K_31, e8K_32, e8K_28]
theorem e8ok_4 : CheckData e8C_4 e8K_4 e8P_4 e8G_4 e8Ct_4 e8Kt_4 e8Q_4 e8H_4 := by
  decide +kernel
theorem e8ca_4 : e8cert.CheckAt ⟨4, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_4
def e8Ct_5 : Fin 10 → Mat 10 := ![e8C_5, e8C_12, e8C_19, e8C_24, e8C_33, e8C_0, e8C_34, e8C_35, e8C_36, e8C_5]
def e8Kt_5 : Fin 10 → Fin 10 → ℕ := ![e8K_5, e8K_12, e8K_19, e8K_24, e8K_33, e8K_0, e8K_34, e8K_35, e8K_36, e8K_5]
theorem e8ok_5 : CheckData e8C_5 e8K_5 e8P_5 e8G_5 e8Ct_5 e8Kt_5 e8Q_5 e8H_5 := by
  decide +kernel
theorem e8ca_5 : e8cert.CheckAt ⟨5, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_5
def e8Ct_6 : Fin 10 → Mat 10 := ![e8C_6, e8C_13, e8C_20, e8C_25, e8C_30, e8C_37, e8C_0, e8C_38, e8C_39, e8C_6]
def e8Kt_6 : Fin 10 → Fin 10 → ℕ := ![e8K_6, e8K_13, e8K_20, e8K_25, e8K_30, e8K_37, e8K_0, e8K_38, e8K_39, e8K_6]
theorem e8ok_6 : CheckData e8C_6 e8K_6 e8P_6 e8G_6 e8Ct_6 e8Kt_6 e8Q_6 e8H_6 := by
  decide +kernel
theorem e8ca_6 : e8cert.CheckAt ⟨6, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_6
def e8Ct_7 : Fin 10 → Mat 10 := ![e8C_7, e8C_14, e8C_21, e8C_26, e8C_31, e8C_35, e8C_40, e8C_0, e8C_41, e8C_7]
def e8Kt_7 : Fin 10 → Fin 10 → ℕ := ![e8K_7, e8K_14, e8K_21, e8K_26, e8K_31, e8K_35, e8K_40, e8K_0, e8K_41, e8K_7]
theorem e8ok_7 : CheckData e8C_7 e8K_7 e8P_7 e8G_7 e8Ct_7 e8Kt_7 e8Q_7 e8H_7 := by
  decide +kernel
theorem e8ca_7 : e8cert.CheckAt ⟨7, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_7
def e8Ct_8 : Fin 10 → Mat 10 := ![e8C_8, e8C_15, e8C_22, e8C_27, e8C_32, e8C_36, e8C_39, e8C_42, e8C_0, e8C_8]
def e8Kt_8 : Fin 10 → Fin 10 → ℕ := ![e8K_8, e8K_15, e8K_22, e8K_27, e8K_32, e8K_36, e8K_39, e8K_42, e8K_0, e8K_8]
theorem e8ok_8 : CheckData e8C_8 e8K_8 e8P_8 e8G_8 e8Ct_8 e8Kt_8 e8Q_8 e8H_8 := by
  decide +kernel
theorem e8ca_8 : e8cert.CheckAt ⟨8, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_8
def e8Ct_9 : Fin 10 → Mat 10 := ![e8C_2, e8C_16, e8C_1, e8C_43, e8C_44, e8C_45, e8C_46, e8C_47, e8C_48, e8C_2]
def e8Kt_9 : Fin 10 → Fin 10 → ℕ := ![e8K_2, e8K_16, e8K_1, e8K_43, e8K_44, e8K_45, e8K_46, e8K_47, e8K_48, e8K_2]
theorem e8ok_9 : CheckData e8C_9 e8K_9 e8P_9 e8G_9 e8Ct_9 e8Kt_9 e8Q_9 e8H_9 := by
  decide +kernel
theorem e8ca_9 : e8cert.CheckAt ⟨9, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_9
def e8Ct_10 : Fin 10 → Mat 10 := ![e8C_10, e8C_3, e8C_43, e8C_1, e8C_49, e8C_50, e8C_51, e8C_52, e8C_53, e8C_10]
def e8Kt_10 : Fin 10 → Fin 10 → ℕ := ![e8K_10, e8K_3, e8K_43, e8K_1, e8K_49, e8K_50, e8K_51, e8K_52, e8K_53, e8K_10]
theorem e8ok_10 : CheckData e8C_10 e8K_10 e8P_10 e8G_10 e8Ct_10 e8Kt_10 e8Q_10 e8H_10 := by
  decide +kernel
theorem e8ca_10 : e8cert.CheckAt ⟨10, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_10
def e8Ct_11 : Fin 10 → Mat 10 := ![e8C_54, e8C_4, e8C_44, e8C_49, e8C_1, e8C_55, e8C_56, e8C_57, e8C_58, e8C_54]
def e8Kt_11 : Fin 10 → Fin 10 → ℕ := ![e8K_54, e8K_4, e8K_44, e8K_49, e8K_1, e8K_55, e8K_56, e8K_57, e8K_58, e8K_54]
theorem e8ok_11 : CheckData e8C_11 e8K_11 e8P_11 e8G_11 e8Ct_11 e8Kt_11 e8Q_11 e8H_11 := by
  decide +kernel
theorem e8ca_11 : e8cert.CheckAt ⟨11, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_11
def e8Ct_12 : Fin 10 → Mat 10 := ![e8C_12, e8C_5, e8C_45, e8C_50, e8C_59, e8C_1, e8C_60, e8C_61, e8C_62, e8C_12]
def e8Kt_12 : Fin 10 → Fin 10 → ℕ := ![e8K_12, e8K_5, e8K_45, e8K_50, e8K_59, e8K_1, e8K_60, e8K_61, e8K_62, e8K_12]
theorem e8ok_12 : CheckData e8C_12 e8K_12 e8P_12 e8G_12 e8Ct_12 e8Kt_12 e8Q_12 e8H_12 := by
  decide +kernel
theorem e8ca_12 : e8cert.CheckAt ⟨12, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_12
def e8Ct_13 : Fin 10 → Mat 10 := ![e8C_13, e8C_6, e8C_46, e8C_51, e8C_56, e8C_63, e8C_1, e8C_64, e8C_65, e8C_13]
def e8Kt_13 : Fin 10 → Fin 10 → ℕ := ![e8K_13, e8K_6, e8K_46, e8K_51, e8K_56, e8K_63, e8K_1, e8K_64, e8K_65, e8K_13]
theorem e8ok_13 : CheckData e8C_13 e8K_13 e8P_13 e8G_13 e8Ct_13 e8Kt_13 e8Q_13 e8H_13 := by
  decide +kernel
theorem e8ca_13 : e8cert.CheckAt ⟨13, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_13
def e8Ct_14 : Fin 10 → Mat 10 := ![e8C_14, e8C_7, e8C_47, e8C_52, e8C_57, e8C_61, e8C_66, e8C_1, e8C_67, e8C_14]
def e8Kt_14 : Fin 10 → Fin 10 → ℕ := ![e8K_14, e8K_7, e8K_47, e8K_52, e8K_57, e8K_61, e8K_66, e8K_1, e8K_67, e8K_14]
theorem e8ok_14 : CheckData e8C_14 e8K_14 e8P_14 e8G_14 e8Ct_14 e8Kt_14 e8Q_14 e8H_14 := by
  decide +kernel
theorem e8ca_14 : e8cert.CheckAt ⟨14, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_14
def e8Ct_15 : Fin 10 → Mat 10 := ![e8C_15, e8C_8, e8C_48, e8C_53, e8C_58, e8C_62, e8C_65, e8C_68, e8C_1, e8C_15]
def e8Kt_15 : Fin 10 → Fin 10 → ℕ := ![e8K_15, e8K_8, e8K_48, e8K_53, e8K_58, e8K_62, e8K_65, e8K_68, e8K_1, e8K_15]
theorem e8ok_15 : CheckData e8C_15 e8K_15 e8P_15 e8G_15 e8Ct_15 e8Kt_15 e8Q_15 e8H_15 := by
  decide +kernel
theorem e8ca_15 : e8cert.CheckAt ⟨15, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_15
def e8Ct_16 : Fin 10 → Mat 10 := ![e8C_16, e8C_2, e8C_9, e8C_69, e8C_70, e8C_71, e8C_72, e8C_73, e8C_74, e8C_16]
def e8Kt_16 : Fin 10 → Fin 10 → ℕ := ![e8K_16, e8K_2, e8K_9, e8K_69, e8K_70, e8K_71, e8K_72, e8K_73, e8K_74, e8K_16]
theorem e8ok_16 : CheckData e8C_16 e8K_16 e8P_16 e8G_16 e8Ct_16 e8Kt_16 e8Q_16 e8H_16 := by
  decide +kernel
theorem e8ca_16 : e8cert.CheckAt ⟨16, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_16
def e8Ct_17 : Fin 10 → Mat 10 := ![e8C_75, e8C_69, e8C_3, e8C_2, e8C_76, e8C_77, e8C_78, e8C_79, e8C_80, e8C_75]
def e8Kt_17 : Fin 10 → Fin 10 → ℕ := ![e8K_75, e8K_69, e8K_3, e8K_2, e8K_76, e8K_77, e8K_78, e8K_79, e8K_80, e8K_75]
theorem e8ok_17 : CheckData e8C_17 e8K_17 e8P_17 e8G_17 e8Ct_17 e8Kt_17 e8Q_17 e8H_17 := by
  decide +kernel
theorem e8ca_17 : e8cert.CheckAt ⟨17, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_17
def e8Ct_18 : Fin 10 → Mat 10 := ![e8C_81, e8C_70, e8C_4, e8C_76, e8C_2, e8C_82, e8C_83, e8C_84, e8C_85, e8C_86]
def e8Kt_18 : Fin 10 → Fin 10 → ℕ := ![e8K_81, e8K_70, e8K_4, e8K_76, e8K_2, e8K_82, e8K_83, e8K_84, e8K_85, e8K_86]
theorem e8ok_18 : CheckData e8C_18 e8K_18 e8P_18 e8G_18 e8Ct_18 e8Kt_18 e8Q_18 e8H_18 := by
  decide +kernel
theorem e8ca_18 : e8cert.CheckAt ⟨18, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_18
def e8Ct_19 : Fin 10 → Mat 10 := ![e8C_45, e8C_71, e8C_5, e8C_77, e8C_87, e8C_2, e8C_88, e8C_89, e8C_90, e8C_45]
def e8Kt_19 : Fin 10 → Fin 10 → ℕ := ![e8K_45, e8K_71, e8K_5, e8K_77, e8K_87, e8K_2, e8K_88, e8K_89, e8K_90, e8K_45]
theorem e8ok_19 : CheckData e8C_19 e8K_19 e8P_19 e8G_19 e8Ct_19 e8Kt_19 e8Q_19 e8H_19 := by
  decide +kernel
theorem e8ca_19 : e8cert.CheckAt ⟨19, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_19
def e8Ct_20 : Fin 10 → Mat 10 := ![e8C_46, e8C_72, e8C_6, e8C_78, e8C_83, e8C_91, e8C_2, e8C_92, e8C_93, e8C_46]
def e8Kt_20 : Fin 10 → Fin 10 → ℕ := ![e8K_46, e8K_72, e8K_6, e8K_78, e8K_83, e8K_91, e8K_2, e8K_92, e8K_93, e8K_46]
theorem e8ok_20 : CheckData e8C_20 e8K_20 e8P_20 e8G_20 e8Ct_20 e8Kt_20 e8Q_20 e8H_20 := by
  decide +kernel
theorem e8ca_20 : e8cert.CheckAt ⟨20, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_20
def e8Ct_21 : Fin 10 → Mat 10 := ![e8C_47, e8C_73, e8C_7, e8C_79, e8C_84, e8C_89, e8C_94, e8C_2, e8C_95, e8C_47]
def e8Kt_21 : Fin 10 → Fin 10 → ℕ := ![e8K_47, e8K_73, e8K_7, e8K_79, e8K_84, e8K_89, e8K_94, e8K_2, e8K_95, e8K_47]
theorem e8ok_21 : CheckData e8C_21 e8K_21 e8P_21 e8G_21 e8Ct_21 e8Kt_21 e8Q_21 e8H_21 := by
  decide +kernel
theorem e8ca_21 : e8cert.CheckAt ⟨21, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_21
def e8Ct_22 : Fin 10 → Mat 10 := ![e8C_48, e8C_74, e8C_8, e8C_80, e8C_85, e8C_90, e8C_93, e8C_96, e8C_2, e8C_48]
def e8Kt_22 : Fin 10 → Fin 10 → ℕ := ![e8K_48, e8K_74, e8K_8, e8K_80, e8K_85, e8K_90, e8K_93, e8K_96, e8K_2, e8K_48]
theorem e8ok_22 : CheckData e8C_22 e8K_22 e8P_22 e8G_22 e8Ct_22 e8Kt_22 e8Q_22 e8H_22 := by
  decide +kernel
theorem e8ca_22 : e8cert.CheckAt ⟨22, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_22
def e8Ct_23 : Fin 10 → Mat 10 := ![e8C_97, e8C_49, e8C_76, e8C_4, e8C_3, e8C_98, e8C_99, e8C_100, e8C_101, e8C_97]
def e8Kt_23 : Fin 10 → Fin 10 → ℕ := ![e8K_97, e8K_49, e8K_76, e8K_4, e8K_3, e8K_98, e8K_99, e8K_100, e8K_101, e8K_97]
theorem e8ok_23 : CheckData e8C_23 e8K_23 e8P_23 e8G_23 e8Ct_23 e8Kt_23 e8Q_23 e8H_23 := by
  decide +kernel
theorem e8ca_23 : e8cert.CheckAt ⟨23, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_23
def e8Ct_24 : Fin 10 → Mat 10 := ![e8C_24, e8C_50, e8C_77, e8C_5, e8C_102, e8C_3, e8C_103, e8C_104, e8C_105, e8C_24]
def e8Kt_24 : Fin 10 → Fin 10 → ℕ := ![e8K_24, e8K_50, e8K_77, e8K_5, e8K_102, e8K_3, e8K_103, e8K_104, e8K_105, e8K_24]
theorem e8ok_24 : CheckData e8C_24 e8K_24 e8P_24 e8G_24 e8Ct_24 e8Kt_24 e8Q_24 e8H_24 := by
  decide +kernel
theorem e8ca_24 : e8cert.CheckAt ⟨24, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_24
def e8Ct_25 : Fin 10 → Mat 10 := ![e8C_25, e8C_51, e8C_78, e8C_6, e8C_99, e8C_106, e8C_3, e8C_107, e8C_108, e8C_25]
def e8Kt_25 : Fin 10 → Fin 10 → ℕ := ![e8K_25, e8K_51, e8K_78, e8K_6, e8K_99, e8K_106, e8K_3, e8K_107, e8K_108, e8K_25]
theorem e8ok_25 : CheckData e8C_25 e8K_25 e8P_25 e8G_25 e8Ct_25 e8Kt_25 e8Q_25 e8H_25 := by
  decide +kernel
theorem e8ca_25 : e8cert.CheckAt ⟨25, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_25
def e8Ct_26 : Fin 10 → Mat 10 := ![e8C_26, e8C_52, e8C_79, e8C_7, e8C_100, e8C_104, e8C_109, e8C_3, e8C_110, e8C_26]
def e8Kt_26 : Fin 10 → Fin 10 → ℕ := ![e8K_26, e8K_52, e8K_79, e8K_7, e8K_100, e8K_104, e8K_109, e8K_3, e8K_110, e8K_26]
theorem e8ok_26 : CheckData e8C_26 e8K_26 e8P_26 e8G_26 e8Ct_26 e8Kt_26 e8Q_26 e8H_26 := by
  decide +kernel
theorem e8ca_26 : e8cert.CheckAt ⟨26, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_26
def e8Ct_27 : Fin 10 → Mat 10 := ![e8C_27, e8C_53, e8C_80, e8C_8, e8C_101, e8C_105, e8C_108, e8C_111, e8C_3, e8C_27]
def e8Kt_27 : Fin 10 → Fin 10 → ℕ := ![e8K_27, e8K_53, e8K_80, e8K_8, e8K_101, e8K_105, e8K_108, e8K_111, e8K_3, e8K_27]
theorem e8ok_27 : CheckData e8C_27 e8K_27 e8P_27 e8G_27 e8Ct_27 e8Kt_27 e8Q_27 e8H_27 := by
  decide +kernel
theorem e8ca_27 : e8cert.CheckAt ⟨27, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_27
def e8Ct_28 : Fin 10 → Mat 10 := ![e8C_4, e8C_54, e8C_112, e8C_113, e8C_4, e8C_114, e8C_115, e8C_116, e8C_117, e8C_118]
def e8Kt_28 : Fin 10 → Fin 10 → ℕ := ![e8K_4, e8K_54, e8K_112, e8K_113, e8K_4, e8K_114, e8K_115, e8K_116, e8K_117, e8K_118]
theorem e8ok_28 : CheckData e8C_28 e8K_28 e8P_28 e8G_28 e8Ct_28 e8Kt_28 e8Q_28 e8H_28 := by
  decide +kernel
theorem e8ca_28 : e8cert.CheckAt ⟨28, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_28
def e8Ct_29 : Fin 10 → Mat 10 := ![e8C_114, e8C_55, e8C_82, e8C_98, e8C_33, e8C_4, e8C_119, e8C_120, e8C_121, e8C_122]
def e8Kt_29 : Fin 10 → Fin 10 → ℕ := ![e8K_114, e8K_55, e8K_82, e8K_98, e8K_33, e8K_4, e8K_119, e8K_120, e8K_121, e8K_122]
theorem e8ok_29 : CheckData e8C_29 e8K_29 e8P_29 e8G_29 e8Ct_29 e8Kt_29 e8Q_29 e8H_29 := by
  decide +kernel
theorem e8ca_29 : e8cert.CheckAt ⟨29, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_29
def e8Ct_30 : Fin 10 → Mat 10 := ![e8C_115, e8C_56, e8C_83, e8C_99, e8C_6, e8C_123, e8C_4, e8C_124, e8C_125, e8C_115]
def e8Kt_30 : Fin 10 → Fin 10 → ℕ := ![e8K_115, e8K_56, e8K_83, e8K_99, e8K_6, e8K_123, e8K_4, e8K_124, e8K_125, e8K_115]
theorem e8ok_30 : CheckData e8C_30 e8K_30 e8P_30 e8G_30 e8Ct_30 e8Kt_30 e8Q_30 e8H_30 := by
  decide +kernel
theorem e8ca_30 : e8cert.CheckAt ⟨30, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_30
def e8Ct_31 : Fin 10 → Mat 10 := ![e8C_116, e8C_57, e8C_84, e8C_100, e8C_7, e8C_120, e8C_126, e8C_4, e8C_127, e8C_116]
def e8Kt_31 : Fin 10 → Fin 10 → ℕ := ![e8K_116, e8K_57, e8K_84, e8K_100, e8K_7, e8K_120, e8K_126, e8K_4, e8K_127, e8K_116]
theorem e8ok_31 : CheckData e8C_31 e8K_31 e8P_31 e8G_31 e8Ct_31 e8Kt_31 e8Q_31 e8H_31 := by
  decide +kernel
theorem e8ca_31 : e8cert.CheckAt ⟨31, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_31
def e8Ct_32 : Fin 10 → Mat 10 := ![e8C_117, e8C_58, e8C_85, e8C_101, e8C_8, e8C_121, e8C_125, e8C_128, e8C_4, e8C_117]
def e8Kt_32 : Fin 10 → Fin 10 → ℕ := ![e8K_117, e8K_58, e8K_85, e8K_101, e8K_8, e8K_121, e8K_125, e8K_128, e8K_4, e8K_117]
theorem e8ok_32 : CheckData e8C_32 e8K_32 e8P_32 e8G_32 e8Ct_32 e8Kt_32 e8Q_32 e8H_32 := by
  decide +kernel
theorem e8ca_32 : e8cert.CheckAt ⟨32, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_32
def e8Ct_33 : Fin 10 → Mat 10 := ![e8C_129, e8C_59, e8C_87, e8C_102, e8C_5, e8C_29, e8C_130, e8C_131, e8C_132, e8C_129]
def e8Kt_33 : Fin 10 → Fin 10 → ℕ := ![e8K_129, e8K_59, e8K_87, e8K_102, e8K_5, e8K_29, e8K_130, e8K_131, e8K_132, e8K_129]
theorem e8ok_33 : CheckData e8C_33 e8K_33 e8P_33 e8G_33 e8Ct_33 e8Kt_33 e8Q_33 e8H_33 := by
  decide +kernel
theorem e8ca_33 : e8cert.CheckAt ⟨33, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_33
def e8Ct_34 : Fin 10 → Mat 10 := ![e8C_34, e8C_60, e8C_88, e8C_103, e8C_133, e8C_37, e8C_5, e8C_134, e8C_135, e8C_34]
def e8Kt_34 : Fin 10 → Fin 10 → ℕ := ![e8K_34, e8K_60, e8K_88, e8K_103, e8K_133, e8K_37, e8K_5, e8K_134, e8K_135, e8K_34]
theorem e8ok_34 : CheckData e8C_34 e8K_34 e8P_34 e8G_34 e8Ct_34 e8Kt_34 e8Q_34 e8H_34 := by
  decide +kernel
theorem e8ca_34 : e8cert.CheckAt ⟨34, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_34
def e8Ct_35 : Fin 10 → Mat 10 := ![e8C_35, e8C_61, e8C_89, e8C_104, e8C_131, e8C_7, e8C_136, e8C_5, e8C_137, e8C_35]
def e8Kt_35 : Fin 10 → Fin 10 → ℕ := ![e8K_35, e8K_61, e8K_89, e8K_104, e8K_131, e8K_7, e8K_136, e8K_5, e8K_137, e8K_35]
theorem e8ok_35 : CheckData e8C_35 e8K_35 e8P_35 e8G_35 e8Ct_35 e8Kt_35 e8Q_35 e8H_35 := by
  decide +kernel
theorem e8ca_35 : e8cert.CheckAt ⟨35, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_35
def e8Ct_36 : Fin 10 → Mat 10 := ![e8C_36, e8C_62, e8C_90, e8C_105, e8C_132, e8C_8, e8C_135, e8C_138, e8C_5, e8C_36]
def e8Kt_36 : Fin 10 → Fin 10 → ℕ := ![e8K_36, e8K_62, e8K_90, e8K_105, e8K_132, e8K_8, e8K_135, e8K_138, e8K_5, e8K_36]
theorem e8ok_36 : CheckData e8C_36 e8K_36 e8P_36 e8G_36 e8Ct_36 e8Kt_36 e8Q_36 e8H_36 := by
  decide +kernel
theorem e8ca_36 : e8cert.CheckAt ⟨36, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_36
def e8Ct_37 : Fin 10 → Mat 10 := ![e8C_37, e8C_63, e8C_91, e8C_106, e8C_139, e8C_6, e8C_34, e8C_140, e8C_141, e8C_37]
def e8Kt_37 : Fin 10 → Fin 10 → ℕ := ![e8K_37, e8K_63, e8K_91, e8K_106, e8K_139, e8K_6, e8K_34, e8K_140, e8K_141, e8K_37]
theorem e8ok_37 : CheckData e8C_37 e8K_37 e8P_37 e8G_37 e8Ct_37 e8Kt_37 e8Q_37 e8H_37 := by
  decide +kernel
theorem e8ca_37 : e8cert.CheckAt ⟨37, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_37
def e8Ct_38 : Fin 10 → Mat 10 := ![e8C_38, e8C_64, e8C_92, e8C_107, e8C_124, e8C_142, e8C_40, e8C_6, e8C_143, e8C_38]
def e8Kt_38 : Fin 10 → Fin 10 → ℕ := ![e8K_38, e8K_64, e8K_92, e8K_107, e8K_124, e8K_142, e8K_40, e8K_6, e8K_143, e8K_38]
theorem e8ok_38 : CheckData e8C_38 e8K_38 e8P_38 e8G_38 e8Ct_38 e8Kt_38 e8Q_38 e8H_38 := by
  decide +kernel
theorem e8ca_38 : e8cert.CheckAt ⟨38, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_38
def e8Ct_39 : Fin 10 → Mat 10 := ![e8C_39, e8C_65, e8C_93, e8C_108, e8C_125, e8C_141, e8C_8, e8C_144, e8C_6, e8C_39]
def e8Kt_39 : Fin 10 → Fin 10 → ℕ := ![e8K_39, e8K_65, e8K_93, e8K_108, e8K_125, e8K_141, e8K_8, e8K_144, e8K_6, e8K_39]
theorem e8ok_39 : CheckData e8C_39 e8K_39 e8P_39 e8G_39 e8Ct_39 e8Kt_39 e8Q_39 e8H_39 := by
  decide +kernel
theorem e8ca_39 : e8cert.CheckAt ⟨39, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_39
def e8Ct_40 : Fin 10 → Mat 10 := ![e8C_40, e8C_66, e8C_94, e8C_109, e8C_126, e8C_145, e8C_7, e8C_38, e8C_146, e8C_40]
def e8Kt_40 : Fin 10 → Fin 10 → ℕ := ![e8K_40, e8K_66, e8K_94, e8K_109, e8K_126, e8K_145, e8K_7, e8K_38, e8K_146, e8K_40]
theorem e8ok_40 : CheckData e8C_40 e8K_40 e8P_40 e8G_40 e8Ct_40 e8Kt_40 e8Q_40 e8H_40 := by
  decide +kernel
theorem e8ca_40 : e8cert.CheckAt ⟨40, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_40
def e8Ct_41 : Fin 10 → Mat 10 := ![e8C_41, e8C_67, e8C_95, e8C_110, e8C_127, e8C_137, e8C_147, e8C_42, e8C_7, e8C_41]
def e8Kt_41 : Fin 10 → Fin 10 → ℕ := ![e8K_41, e8K_67, e8K_95, e8K_110, e8K_127, e8K_137, e8K_147, e8K_42, e8K_7, e8K_41]
theorem e8ok_41 : CheckData e8C_41 e8K_41 e8P_41 e8G_41 e8Ct_41 e8Kt_41 e8Q_41 e8H_41 := by
  decide +kernel
theorem e8ca_41 : e8cert.CheckAt ⟨41, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_41
def e8Ct_42 : Fin 10 → Mat 10 := ![e8C_42, e8C_68, e8C_96, e8C_111, e8C_128, e8C_138, e8C_148, e8C_8, e8C_41, e8C_42]
def e8Kt_42 : Fin 10 → Fin 10 → ℕ := ![e8K_42, e8K_68, e8K_96, e8K_111, e8K_128, e8K_138, e8K_148, e8K_8, e8K_41, e8K_42]
theorem e8ok_42 : CheckData e8C_42 e8K_42 e8P_42 e8G_42 e8Ct_42 e8Kt_42 e8Q_42 e8H_42 := by
  decide +kernel
theorem e8ca_42 : e8cert.CheckAt ⟨42, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_42
def e8Ct_43 : Fin 10 → Mat 10 := ![e8C_75, e8C_69, e8C_10, e8C_9, e8C_149, e8C_150, e8C_151, e8C_152, e8C_153, e8C_75]
def e8Kt_43 : Fin 10 → Fin 10 → ℕ := ![e8K_75, e8K_69, e8K_10, e8K_9, e8K_149, e8K_150, e8K_151, e8K_152, e8K_153, e8K_75]
theorem e8ok_43 : CheckData e8C_43 e8K_43 e8P_43 e8G_43 e8Ct_43 e8Kt_43 e8Q_43 e8H_43 := by
  decide +kernel
theorem e8ca_43 : e8cert.CheckAt ⟨43, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_43
def e8Ct_44 : Fin 10 → Mat 10 := ![e8C_86, e8C_70, e8C_11, e8C_149, e8C_9, e8C_154, e8C_155, e8C_156, e8C_157, e8C_81]
def e8Kt_44 : Fin 10 → Fin 10 → ℕ := ![e8K_86, e8K_70, e8K_11, e8K_149, e8K_9, e8K_154, e8K_155, e8K_156, e8K_157, e8K_81]
theorem e8ok_44 : CheckData e8C_44 e8K_44 e8P_44 e8G_44 e8Ct_44 e8Kt_44 e8Q_44 e8H_44 := by
  decide +kernel
theorem e8ca_44 : e8cert.CheckAt ⟨44, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_44
def e8Ct_45 : Fin 10 → Mat 10 := ![e8C_19, e8C_71, e8C_12, e8C_150, e8C_158, e8C_9, e8C_159, e8C_160, e8C_161, e8C_19]
def e8Kt_45 : Fin 10 → Fin 10 → ℕ := ![e8K_19, e8K_71, e8K_12, e8K_150, e8K_158, e8K_9, e8K_159, e8K_160, e8K_161, e8K_19]
theorem e8ok_45 : CheckData e8C_45 e8K_45 e8P_45 e8G_45 e8Ct_45 e8Kt_45 e8Q_45 e8H_45 := by
  decide +kernel
theorem e8ca_45 : e8cert.CheckAt ⟨45, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_45
def e8Ct_46 : Fin 10 → Mat 10 := ![e8C_20, e8C_72, e8C_13, e8C_151, e8C_155, e8C_162, e8C_9, e8C_163, e8C_164, e8C_20]
def e8Kt_46 : Fin 10 → Fin 10 → ℕ := ![e8K_20, e8K_72, e8K_13, e8K_151, e8K_155, e8K_162, e8K_9, e8K_163, e8K_164, e8K_20]
theorem e8ok_46 : CheckData e8C_46 e8K_46 e8P_46 e8G_46 e8Ct_46 e8Kt_46 e8Q_46 e8H_46 := by
  decide +kernel
theorem e8ca_46 : e8cert.CheckAt ⟨46, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_46
def e8Ct_47 : Fin 10 → Mat 10 := ![e8C_21, e8C_73, e8C_14, e8C_152, e8C_156, e8C_160, e8C_165, e8C_9, e8C_166, e8C_21]
def e8Kt_47 : Fin 10 → Fin 10 → ℕ := ![e8K_21, e8K_73, e8K_14, e8K_152, e8K_156, e8K_160, e8K_165, e8K_9, e8K_166, e8K_21]
theorem e8ok_47 : CheckData e8C_47 e8K_47 e8P_47 e8G_47 e8Ct_47 e8Kt_47 e8Q_47 e8H_47 := by
  decide +kernel
theorem e8ca_47 : e8cert.CheckAt ⟨47, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_47
def e8Ct_48 : Fin 10 → Mat 10 := ![e8C_22, e8C_74, e8C_15, e8C_153, e8C_157, e8C_161, e8C_164, e8C_167, e8C_9, e8C_22]
def e8Kt_48 : Fin 10 → Fin 10 → ℕ := ![e8K_22, e8K_74, e8K_15, e8K_153, e8K_157, e8K_161, e8K_164, e8K_167, e8K_9, e8K_22]
theorem e8ok_48 : CheckData e8C_48 e8K_48 e8P_48 e8G_48 e8Ct_48 e8Kt_48 e8Q_48 e8H_48 := by
  decide +kernel
theorem e8ca_48 : e8cert.CheckAt ⟨48, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_48
def e8Ct_49 : Fin 10 → Mat 10 := ![e8C_168, e8C_23, e8C_149, e8C_11, e8C_10, e8C_169, e8C_170, e8C_171, e8C_172, e8C_168]
def e8Kt_49 : Fin 10 → Fin 10 → ℕ := ![e8K_168, e8K_23, e8K_149, e8K_11, e8K_10, e8K_169, e8K_170, e8K_171, e8K_172, e8K_168]
theorem e8ok_49 : CheckData e8C_49 e8K_49 e8P_49 e8G_49 e8Ct_49 e8Kt_49 e8Q_49 e8H_49 := by
  decide +kernel
theorem e8ca_49 : e8cert.CheckAt ⟨49, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_49

theorem e8chunk0 : ∀ (i : ℕ) (h : i < 5739), 0 ≤ i → i < 50 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_0, e8ca_1, e8ca_2, e8ca_3, e8ca_4, e8ca_5, e8ca_6, e8ca_7, e8ca_8, e8ca_9, e8ca_10, e8ca_11, e8ca_12, e8ca_13, e8ca_14, e8ca_15, e8ca_16, e8ca_17, e8ca_18, e8ca_19, e8ca_20, e8ca_21, e8ca_22, e8ca_23, e8ca_24, e8ca_25, e8ca_26, e8ca_27, e8ca_28, e8ca_29, e8ca_30, e8ca_31, e8ca_32, e8ca_33, e8ca_34, e8ca_35, e8ca_36, e8ca_37, e8ca_38, e8ca_39, e8ca_40, e8ca_41, e8ca_42, e8ca_43, e8ca_44, e8ca_45, e8ca_46, e8ca_47, e8ca_48, e8ca_49]

end QuiverMutation.COQ3
