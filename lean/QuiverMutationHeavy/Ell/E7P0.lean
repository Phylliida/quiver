import QuiverMutationHeavy.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 0–24 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_0 : Fin 9 → Mat 9 := ![e7C_0, e7C_1, e7C_2, e7C_3, e7C_4, e7C_3, e7C_2, e7C_1, e7C_0]
def e7Kt_0 : Fin 9 → Fin 9 → ℕ := ![e7K_0, e7K_1, e7K_2, e7K_3, e7K_4, e7K_3, e7K_2, e7K_1, e7K_0]
theorem e7ok_0 : CheckData e7C_0 e7K_0 e7P_0 e7G_0 e7Ct_0 e7Kt_0 e7Q_0 e7H_0 := by
  decide +kernel
theorem e7ca_0 : e7cert.CheckAt ⟨0, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_0
def e7Ct_1 : Fin 9 → Mat 9 := ![e7C_1, e7C_0, e7C_5, e7C_6, e7C_7, e7C_8, e7C_9, e7C_10, e7C_1]
def e7Kt_1 : Fin 9 → Fin 9 → ℕ := ![e7K_1, e7K_0, e7K_5, e7K_6, e7K_7, e7K_8, e7K_9, e7K_10, e7K_1]
theorem e7ok_1 : CheckData e7C_1 e7K_1 e7P_1 e7G_1 e7Ct_1 e7Kt_1 e7Q_1 e7H_1 := by
  decide +kernel
theorem e7ca_1 : e7cert.CheckAt ⟨1, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_1
def e7Ct_2 : Fin 9 → Mat 9 := ![e7C_2, e7C_11, e7C_0, e7C_12, e7C_13, e7C_14, e7C_15, e7C_9, e7C_2]
def e7Kt_2 : Fin 9 → Fin 9 → ℕ := ![e7K_2, e7K_11, e7K_0, e7K_12, e7K_13, e7K_14, e7K_15, e7K_9, e7K_2]
theorem e7ok_2 : CheckData e7C_2 e7K_2 e7P_2 e7G_2 e7Ct_2 e7Kt_2 e7Q_2 e7H_2 := by
  decide +kernel
theorem e7ca_2 : e7cert.CheckAt ⟨2, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_2
def e7Ct_3 : Fin 9 → Mat 9 := ![e7C_16, e7C_6, e7C_17, e7C_0, e7C_18, e7C_19, e7C_14, e7C_8, e7C_16]
def e7Kt_3 : Fin 9 → Fin 9 → ℕ := ![e7K_16, e7K_6, e7K_17, e7K_0, e7K_18, e7K_19, e7K_14, e7K_8, e7K_16]
theorem e7ok_3 : CheckData e7C_3 e7K_3 e7P_3 e7G_3 e7Ct_3 e7Kt_3 e7Q_3 e7H_3 := by
  decide +kernel
theorem e7ca_3 : e7cert.CheckAt ⟨3, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_3
def e7Ct_4 : Fin 9 → Mat 9 := ![e7C_4, e7C_7, e7C_13, e7C_18, e7C_0, e7C_18, e7C_13, e7C_7, e7C_4]
def e7Kt_4 : Fin 9 → Fin 9 → ℕ := ![e7K_4, e7K_7, e7K_13, e7K_18, e7K_0, e7K_18, e7K_13, e7K_7, e7K_4]
theorem e7ok_4 : CheckData e7C_4 e7K_4 e7P_4 e7G_4 e7Ct_4 e7Kt_4 e7Q_4 e7H_4 := by
  decide +kernel
theorem e7ca_4 : e7cert.CheckAt ⟨4, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_4
def e7Ct_5 : Fin 9 → Mat 9 := ![e7C_5, e7C_11, e7C_1, e7C_16, e7C_20, e7C_21, e7C_22, e7C_23, e7C_5]
def e7Kt_5 : Fin 9 → Fin 9 → ℕ := ![e7K_5, e7K_11, e7K_1, e7K_16, e7K_20, e7K_21, e7K_22, e7K_23, e7K_5]
theorem e7ok_5 : CheckData e7C_5 e7K_5 e7P_5 e7G_5 e7Ct_5 e7Kt_5 e7Q_5 e7H_5 := by
  decide +kernel
theorem e7ca_5 : e7cert.CheckAt ⟨5, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_5
def e7Ct_6 : Fin 9 → Mat 9 := ![e7C_24, e7C_3, e7C_25, e7C_1, e7C_26, e7C_27, e7C_28, e7C_29, e7C_24]
def e7Kt_6 : Fin 9 → Fin 9 → ℕ := ![e7K_24, e7K_3, e7K_25, e7K_1, e7K_26, e7K_27, e7K_28, e7K_29, e7K_24]
theorem e7ok_6 : CheckData e7C_6 e7K_6 e7P_6 e7G_6 e7Ct_6 e7Kt_6 e7Q_6 e7H_6 := by
  decide +kernel
theorem e7ca_6 : e7cert.CheckAt ⟨6, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_6
def e7Ct_7 : Fin 9 → Mat 9 := ![e7C_7, e7C_4, e7C_20, e7C_26, e7C_1, e7C_30, e7C_31, e7C_32, e7C_7]
def e7Kt_7 : Fin 9 → Fin 9 → ℕ := ![e7K_7, e7K_4, e7K_20, e7K_26, e7K_1, e7K_30, e7K_31, e7K_32, e7K_7]
theorem e7ok_7 : CheckData e7C_7 e7K_7 e7P_7 e7G_7 e7Ct_7 e7Kt_7 e7Q_7 e7H_7 := by
  decide +kernel
theorem e7ca_7 : e7cert.CheckAt ⟨7, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_7
def e7Ct_8 : Fin 9 → Mat 9 := ![e7C_33, e7C_3, e7C_21, e7C_27, e7C_30, e7C_1, e7C_34, e7C_29, e7C_33]
def e7Kt_8 : Fin 9 → Fin 9 → ℕ := ![e7K_33, e7K_3, e7K_21, e7K_27, e7K_30, e7K_1, e7K_34, e7K_29, e7K_33]
theorem e7ok_8 : CheckData e7C_8 e7K_8 e7P_8 e7G_8 e7Ct_8 e7Kt_8 e7Q_8 e7H_8 := by
  decide +kernel
theorem e7ca_8 : e7cert.CheckAt ⟨8, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_8
def e7Ct_9 : Fin 9 → Mat 9 := ![e7C_9, e7C_2, e7C_22, e7C_28, e7C_31, e7C_35, e7C_1, e7C_36, e7C_9]
def e7Kt_9 : Fin 9 → Fin 9 → ℕ := ![e7K_9, e7K_2, e7K_22, e7K_28, e7K_31, e7K_35, e7K_1, e7K_36, e7K_9]
theorem e7ok_9 : CheckData e7C_9 e7K_9 e7P_9 e7G_9 e7Ct_9 e7Kt_9 e7Q_9 e7H_9 := by
  decide +kernel
theorem e7ca_9 : e7cert.CheckAt ⟨9, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_9
def e7Ct_10 : Fin 9 → Mat 9 := ![e7C_10, e7C_1, e7C_23, e7C_29, e7C_32, e7C_29, e7C_23, e7C_1, e7C_10]
def e7Kt_10 : Fin 9 → Fin 9 → ℕ := ![e7K_10, e7K_1, e7K_23, e7K_29, e7K_32, e7K_29, e7K_23, e7K_1, e7K_10]
theorem e7ok_10 : CheckData e7C_10 e7K_10 e7P_10 e7G_10 e7Ct_10 e7Kt_10 e7Q_10 e7H_10 := by
  decide +kernel
theorem e7ca_10 : e7cert.CheckAt ⟨10, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_10
def e7Ct_11 : Fin 9 → Mat 9 := ![e7C_11, e7C_2, e7C_5, e7C_24, e7C_37, e7C_38, e7C_39, e7C_36, e7C_11]
def e7Kt_11 : Fin 9 → Fin 9 → ℕ := ![e7K_11, e7K_2, e7K_5, e7K_24, e7K_37, e7K_38, e7K_39, e7K_36, e7K_11]
theorem e7ok_11 : CheckData e7C_11 e7K_11 e7P_11 e7G_11 e7Ct_11 e7Kt_11 e7Q_11 e7H_11 := by
  decide +kernel
theorem e7ca_11 : e7cert.CheckAt ⟨11, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_11
def e7Ct_12 : Fin 9 → Mat 9 := ![e7C_12, e7C_40, e7C_17, e7C_2, e7C_41, e7C_42, e7C_43, e7C_35, e7C_12]
def e7Kt_12 : Fin 9 → Fin 9 → ℕ := ![e7K_12, e7K_40, e7K_17, e7K_2, e7K_41, e7K_42, e7K_43, e7K_35, e7K_12]
theorem e7ok_12 : CheckData e7C_12 e7K_12 e7P_12 e7G_12 e7Ct_12 e7Kt_12 e7Q_12 e7H_12 := by
  decide +kernel
theorem e7ca_12 : e7cert.CheckAt ⟨12, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_12
def e7Ct_13 : Fin 9 → Mat 9 := ![e7C_13, e7C_37, e7C_4, e7C_41, e7C_2, e7C_44, e7C_45, e7C_31, e7C_13]
def e7Kt_13 : Fin 9 → Fin 9 → ℕ := ![e7K_13, e7K_37, e7K_4, e7K_41, e7K_2, e7K_44, e7K_45, e7K_31, e7K_13]
theorem e7ok_13 : CheckData e7C_13 e7K_13 e7P_13 e7G_13 e7Ct_13 e7Kt_13 e7Q_13 e7H_13 := by
  decide +kernel
theorem e7ca_13 : e7cert.CheckAt ⟨13, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_13
def e7Ct_14 : Fin 9 → Mat 9 := ![e7C_46, e7C_38, e7C_3, e7C_42, e7C_44, e7C_2, e7C_47, e7C_28, e7C_46]
def e7Kt_14 : Fin 9 → Fin 9 → ℕ := ![e7K_46, e7K_38, e7K_3, e7K_42, e7K_44, e7K_2, e7K_47, e7K_28, e7K_46]
theorem e7ok_14 : CheckData e7C_14 e7K_14 e7P_14 e7G_14 e7Ct_14 e7Kt_14 e7Q_14 e7H_14 := by
  decide +kernel
theorem e7ca_14 : e7cert.CheckAt ⟨14, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_14
def e7Ct_15 : Fin 9 → Mat 9 := ![e7C_15, e7C_39, e7C_2, e7C_43, e7C_45, e7C_43, e7C_2, e7C_39, e7C_15]
def e7Kt_15 : Fin 9 → Fin 9 → ℕ := ![e7K_15, e7K_39, e7K_2, e7K_43, e7K_45, e7K_43, e7K_2, e7K_39, e7K_15]
theorem e7ok_15 : CheckData e7C_15 e7K_15 e7P_15 e7G_15 e7Ct_15 e7Kt_15 e7Q_15 e7H_15 := by
  decide +kernel
theorem e7ca_15 : e7cert.CheckAt ⟨15, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_15
def e7Ct_16 : Fin 9 → Mat 9 := ![e7C_3, e7C_24, e7C_25, e7C_3, e7C_48, e7C_49, e7C_46, e7C_33, e7C_5]
def e7Kt_16 : Fin 9 → Fin 9 → ℕ := ![e7K_3, e7K_24, e7K_25, e7K_3, e7K_48, e7K_49, e7K_46, e7K_33, e7K_5]
theorem e7ok_16 : CheckData e7C_16 e7K_16 e7P_16 e7G_16 e7Ct_16 e7Kt_16 e7Q_16 e7H_16 := by
  decide +kernel
theorem e7ca_16 : e7cert.CheckAt ⟨16, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_16
def e7Ct_17 : Fin 9 → Mat 9 := ![e7C_25, e7C_50, e7C_3, e7C_12, e7C_51, e7C_52, e7C_47, e7C_34, e7C_40]
def e7Kt_17 : Fin 9 → Fin 9 → ℕ := ![e7K_25, e7K_50, e7K_3, e7K_12, e7K_51, e7K_52, e7K_47, e7K_34, e7K_40]
theorem e7ok_17 : CheckData e7C_17 e7K_17 e7P_17 e7G_17 e7Ct_17 e7Kt_17 e7Q_17 e7H_17 := by
  decide +kernel
theorem e7ca_17 : e7cert.CheckAt ⟨17, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_17
def e7Ct_18 : Fin 9 → Mat 9 := ![e7C_53, e7C_26, e7C_51, e7C_4, e7C_3, e7C_54, e7C_44, e7C_30, e7C_53]
def e7Kt_18 : Fin 9 → Fin 9 → ℕ := ![e7K_53, e7K_26, e7K_51, e7K_4, e7K_3, e7K_54, e7K_44, e7K_30, e7K_53]
theorem e7ok_18 : CheckData e7C_18 e7K_18 e7P_18 e7G_18 e7Ct_18 e7Kt_18 e7Q_18 e7H_18 := by
  decide +kernel
theorem e7ca_18 : e7cert.CheckAt ⟨18, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_18
def e7Ct_19 : Fin 9 → Mat 9 := ![e7C_55, e7C_27, e7C_52, e7C_3, e7C_54, e7C_3, e7C_52, e7C_27, e7C_56]
def e7Kt_19 : Fin 9 → Fin 9 → ℕ := ![e7K_55, e7K_27, e7K_52, e7K_3, e7K_54, e7K_3, e7K_52, e7K_27, e7K_56]
theorem e7ok_19 : CheckData e7C_19 e7K_19 e7P_19 e7G_19 e7Ct_19 e7Kt_19 e7Q_19 e7H_19 := by
  decide +kernel
theorem e7ca_19 : e7cert.CheckAt ⟨19, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_19
def e7Ct_20 : Fin 9 → Mat 9 := ![e7C_20, e7C_37, e7C_7, e7C_48, e7C_5, e7C_57, e7C_58, e7C_59, e7C_20]
def e7Kt_20 : Fin 9 → Fin 9 → ℕ := ![e7K_20, e7K_37, e7K_7, e7K_48, e7K_5, e7K_57, e7K_58, e7K_59, e7K_20]
theorem e7ok_20 : CheckData e7C_20 e7K_20 e7P_20 e7G_20 e7Ct_20 e7Kt_20 e7Q_20 e7H_20 := by
  decide +kernel
theorem e7ca_20 : e7cert.CheckAt ⟨20, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_20
def e7Ct_21 : Fin 9 → Mat 9 := ![e7C_60, e7C_38, e7C_8, e7C_49, e7C_57, e7C_5, e7C_61, e7C_62, e7C_60]
def e7Kt_21 : Fin 9 → Fin 9 → ℕ := ![e7K_60, e7K_38, e7K_8, e7K_49, e7K_57, e7K_5, e7K_61, e7K_62, e7K_60]
theorem e7ok_21 : CheckData e7C_21 e7K_21 e7P_21 e7G_21 e7Ct_21 e7Kt_21 e7Q_21 e7H_21 := by
  decide +kernel
theorem e7ca_21 : e7cert.CheckAt ⟨21, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_21
def e7Ct_22 : Fin 9 → Mat 9 := ![e7C_22, e7C_39, e7C_9, e7C_46, e7C_58, e7C_63, e7C_5, e7C_64, e7C_22]
def e7Kt_22 : Fin 9 → Fin 9 → ℕ := ![e7K_22, e7K_39, e7K_9, e7K_46, e7K_58, e7K_63, e7K_5, e7K_64, e7K_22]
theorem e7ok_22 : CheckData e7C_22 e7K_22 e7P_22 e7G_22 e7Ct_22 e7Kt_22 e7Q_22 e7H_22 := by
  decide +kernel
theorem e7ca_22 : e7cert.CheckAt ⟨22, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_22
def e7Ct_23 : Fin 9 → Mat 9 := ![e7C_23, e7C_36, e7C_10, e7C_33, e7C_59, e7C_62, e7C_65, e7C_5, e7C_23]
def e7Kt_23 : Fin 9 → Fin 9 → ℕ := ![e7K_23, e7K_36, e7K_10, e7K_33, e7K_59, e7K_62, e7K_65, e7K_5, e7K_23]
theorem e7ok_23 : CheckData e7C_23 e7K_23 e7P_23 e7G_23 e7Ct_23 e7Kt_23 e7Q_23 e7H_23 := by
  decide +kernel
theorem e7ca_23 : e7cert.CheckAt ⟨23, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_23
def e7Ct_24 : Fin 9 → Mat 9 := ![e7C_6, e7C_16, e7C_40, e7C_6, e7C_66, e7C_67, e7C_68, e7C_69, e7C_11]
def e7Kt_24 : Fin 9 → Fin 9 → ℕ := ![e7K_6, e7K_16, e7K_40, e7K_6, e7K_66, e7K_67, e7K_68, e7K_69, e7K_11]
theorem e7ok_24 : CheckData e7C_24 e7K_24 e7P_24 e7G_24 e7Ct_24 e7Kt_24 e7Q_24 e7H_24 := by
  decide +kernel
theorem e7ca_24 : e7cert.CheckAt ⟨24, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_24

theorem e7chunk0 : ∀ (i : ℕ) (h : i < 506), 0 ≤ i → i < 25 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_0, e7ca_1, e7ca_2, e7ca_3, e7ca_4, e7ca_5, e7ca_6, e7ca_7, e7ca_8, e7ca_9, e7ca_10, e7ca_11, e7ca_12, e7ca_13, e7ca_14, e7ca_15, e7ca_16, e7ca_17, e7ca_18, e7ca_19, e7ca_20, e7ca_21, e7ca_22, e7ca_23, e7ca_24]

end QuiverMutation.COQ3
