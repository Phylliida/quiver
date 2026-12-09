import QuiverMutationHeavy.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 25–49 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_25 : Fin 9 → Mat 9 := ![e7C_40, e7C_50, e7C_6, e7C_16, e7C_70, e7C_71, e7C_72, e7C_73, e7C_17]
def e7Kt_25 : Fin 9 → Fin 9 → ℕ := ![e7K_40, e7K_50, e7K_6, e7K_16, e7K_70, e7K_71, e7K_72, e7K_73, e7K_17]
theorem e7ok_25 : CheckData e7C_25 e7K_25 e7P_25 e7G_25 e7Ct_25 e7Kt_25 e7Q_25 e7H_25 := by
  decide +kernel
theorem e7ca_25 : e7cert.CheckAt ⟨25, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_25
def e7Ct_26 : Fin 9 → Mat 9 := ![e7C_74, e7C_18, e7C_70, e7C_7, e7C_6, e7C_75, e7C_76, e7C_77, e7C_74]
def e7Kt_26 : Fin 9 → Fin 9 → ℕ := ![e7K_74, e7K_18, e7K_70, e7K_7, e7K_6, e7K_75, e7K_76, e7K_77, e7K_74]
theorem e7ok_26 : CheckData e7C_26 e7K_26 e7P_26 e7G_26 e7Ct_26 e7Kt_26 e7Q_26 e7H_26 := by
  decide +kernel
theorem e7ca_26 : e7cert.CheckAt ⟨26, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_26
def e7Ct_27 : Fin 9 → Mat 9 := ![e7C_78, e7C_19, e7C_71, e7C_8, e7C_75, e7C_6, e7C_79, e7C_80, e7C_81]
def e7Kt_27 : Fin 9 → Fin 9 → ℕ := ![e7K_78, e7K_19, e7K_71, e7K_8, e7K_75, e7K_6, e7K_79, e7K_80, e7K_81]
theorem e7ok_27 : CheckData e7C_27 e7K_27 e7P_27 e7G_27 e7Ct_27 e7Kt_27 e7Q_27 e7H_27 := by
  decide +kernel
theorem e7ca_27 : e7cert.CheckAt ⟨27, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_27
def e7Ct_28 : Fin 9 → Mat 9 := ![e7C_68, e7C_14, e7C_72, e7C_9, e7C_76, e7C_82, e7C_6, e7C_83, e7C_68]
def e7Kt_28 : Fin 9 → Fin 9 → ℕ := ![e7K_68, e7K_14, e7K_72, e7K_9, e7K_76, e7K_82, e7K_6, e7K_83, e7K_68]
theorem e7ok_28 : CheckData e7C_28 e7K_28 e7P_28 e7G_28 e7Ct_28 e7Kt_28 e7Q_28 e7H_28 := by
  decide +kernel
theorem e7ca_28 : e7cert.CheckAt ⟨28, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_28
def e7Ct_29 : Fin 9 → Mat 9 := ![e7C_69, e7C_8, e7C_73, e7C_10, e7C_77, e7C_80, e7C_62, e7C_6, e7C_69]
def e7Kt_29 : Fin 9 → Fin 9 → ℕ := ![e7K_69, e7K_8, e7K_73, e7K_10, e7K_77, e7K_80, e7K_62, e7K_6, e7K_69]
theorem e7ok_29 : CheckData e7C_29 e7K_29 e7P_29 e7G_29 e7Ct_29 e7Kt_29 e7Q_29 e7H_29 := by
  decide +kernel
theorem e7ca_29 : e7cert.CheckAt ⟨29, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_29
def e7Ct_30 : Fin 9 → Mat 9 := ![e7C_84, e7C_18, e7C_57, e7C_75, e7C_8, e7C_7, e7C_85, e7C_77, e7C_84]
def e7Kt_30 : Fin 9 → Fin 9 → ℕ := ![e7K_84, e7K_18, e7K_57, e7K_75, e7K_8, e7K_7, e7K_85, e7K_77, e7K_84]
theorem e7ok_30 : CheckData e7C_30 e7K_30 e7P_30 e7G_30 e7Ct_30 e7Kt_30 e7Q_30 e7H_30 := by
  decide +kernel
theorem e7ca_30 : e7cert.CheckAt ⟨30, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_30
def e7Ct_31 : Fin 9 → Mat 9 := ![e7C_31, e7C_13, e7C_58, e7C_76, e7C_9, e7C_86, e7C_7, e7C_87, e7C_31]
def e7Kt_31 : Fin 9 → Fin 9 → ℕ := ![e7K_31, e7K_13, e7K_58, e7K_76, e7K_9, e7K_86, e7K_7, e7K_87, e7K_31]
theorem e7ok_31 : CheckData e7C_31 e7K_31 e7P_31 e7G_31 e7Ct_31 e7Kt_31 e7Q_31 e7H_31 := by
  decide +kernel
theorem e7ca_31 : e7cert.CheckAt ⟨31, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_31
def e7Ct_32 : Fin 9 → Mat 9 := ![e7C_32, e7C_7, e7C_59, e7C_77, e7C_10, e7C_77, e7C_59, e7C_7, e7C_32]
def e7Kt_32 : Fin 9 → Fin 9 → ℕ := ![e7K_32, e7K_7, e7K_59, e7K_77, e7K_10, e7K_77, e7K_59, e7K_7, e7K_32]
theorem e7ok_32 : CheckData e7C_32 e7K_32 e7P_32 e7G_32 e7Ct_32 e7Kt_32 e7Q_32 e7H_32 := by
  decide +kernel
theorem e7ca_32 : e7cert.CheckAt ⟨32, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_32
def e7Ct_33 : Fin 9 → Mat 9 := ![e7C_8, e7C_16, e7C_60, e7C_88, e7C_89, e7C_8, e7C_73, e7C_69, e7C_23]
def e7Kt_33 : Fin 9 → Fin 9 → ℕ := ![e7K_8, e7K_16, e7K_60, e7K_88, e7K_89, e7K_8, e7K_73, e7K_69, e7K_23]
theorem e7ok_33 : CheckData e7C_33 e7K_33 e7P_33 e7G_33 e7Ct_33 e7Kt_33 e7Q_33 e7H_33 := by
  decide +kernel
theorem e7ca_33 : e7cert.CheckAt ⟨33, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_33
def e7Ct_34 : Fin 9 → Mat 9 := ![e7C_73, e7C_17, e7C_61, e7C_79, e7C_85, e7C_35, e7C_8, e7C_90, e7C_91]
def e7Kt_34 : Fin 9 → Fin 9 → ℕ := ![e7K_73, e7K_17, e7K_61, e7K_79, e7K_85, e7K_35, e7K_8, e7K_90, e7K_91]
theorem e7ok_34 : CheckData e7C_34 e7K_34 e7P_34 e7G_34 e7Ct_34 e7Kt_34 e7Q_34 e7H_34 := by
  decide +kernel
theorem e7ca_34 : e7cert.CheckAt ⟨34, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_34
def e7Ct_35 : Fin 9 → Mat 9 := ![e7C_35, e7C_12, e7C_63, e7C_82, e7C_86, e7C_9, e7C_34, e7C_91, e7C_35]
def e7Kt_35 : Fin 9 → Fin 9 → ℕ := ![e7K_35, e7K_12, e7K_63, e7K_82, e7K_86, e7K_9, e7K_34, e7K_91, e7K_35]
theorem e7ok_35 : CheckData e7C_35 e7K_35 e7P_35 e7G_35 e7Ct_35 e7Kt_35 e7Q_35 e7H_35 := by
  decide +kernel
theorem e7ca_35 : e7cert.CheckAt ⟨35, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_35
def e7Ct_36 : Fin 9 → Mat 9 := ![e7C_36, e7C_11, e7C_64, e7C_83, e7C_87, e7C_69, e7C_23, e7C_9, e7C_36]
def e7Kt_36 : Fin 9 → Fin 9 → ℕ := ![e7K_36, e7K_11, e7K_64, e7K_83, e7K_87, e7K_69, e7K_23, e7K_9, e7K_36]
theorem e7ok_36 : CheckData e7C_36 e7K_36 e7P_36 e7G_36 e7Ct_36 e7Kt_36 e7Q_36 e7H_36 := by
  decide +kernel
theorem e7ca_36 : e7cert.CheckAt ⟨36, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_36
def e7Ct_37 : Fin 9 → Mat 9 := ![e7C_37, e7C_13, e7C_20, e7C_66, e7C_11, e7C_92, e7C_93, e7C_87, e7C_37]
def e7Kt_37 : Fin 9 → Fin 9 → ℕ := ![e7K_37, e7K_13, e7K_20, e7K_66, e7K_11, e7K_92, e7K_93, e7K_87, e7K_37]
theorem e7ok_37 : CheckData e7C_37 e7K_37 e7P_37 e7G_37 e7Ct_37 e7Kt_37 e7Q_37 e7H_37 := by
  decide +kernel
theorem e7ca_37 : e7cert.CheckAt ⟨37, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_37
def e7Ct_38 : Fin 9 → Mat 9 := ![e7C_94, e7C_14, e7C_21, e7C_67, e7C_92, e7C_11, e7C_95, e7C_83, e7C_94]
def e7Kt_38 : Fin 9 → Fin 9 → ℕ := ![e7K_94, e7K_14, e7K_21, e7K_67, e7K_92, e7K_11, e7K_95, e7K_83, e7K_94]
theorem e7ok_38 : CheckData e7C_38 e7K_38 e7P_38 e7G_38 e7Ct_38 e7Kt_38 e7Q_38 e7H_38 := by
  decide +kernel
theorem e7ca_38 : e7cert.CheckAt ⟨38, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_38
def e7Ct_39 : Fin 9 → Mat 9 := ![e7C_39, e7C_15, e7C_22, e7C_68, e7C_93, e7C_96, e7C_11, e7C_97, e7C_39]
def e7Kt_39 : Fin 9 → Fin 9 → ℕ := ![e7K_39, e7K_15, e7K_22, e7K_68, e7K_93, e7K_96, e7K_11, e7K_97, e7K_39]
theorem e7ok_39 : CheckData e7C_39 e7K_39 e7P_39 e7G_39 e7Ct_39 e7Kt_39 e7Q_39 e7H_39 := by
  decide +kernel
theorem e7ca_39 : e7cert.CheckAt ⟨39, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_39
def e7Ct_40 : Fin 9 → Mat 9 := ![e7C_17, e7C_12, e7C_50, e7C_24, e7C_98, e7C_99, e7C_100, e7C_91, e7C_25]
def e7Kt_40 : Fin 9 → Fin 9 → ℕ := ![e7K_17, e7K_12, e7K_50, e7K_24, e7K_98, e7K_99, e7K_100, e7K_91, e7K_25]
theorem e7ok_40 : CheckData e7C_40 e7K_40 e7P_40 e7G_40 e7Ct_40 e7Kt_40 e7Q_40 e7H_40 := by
  decide +kernel
theorem e7ca_40 : e7cert.CheckAt ⟨40, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_40
def e7Ct_41 : Fin 9 → Mat 9 := ![e7C_101, e7C_98, e7C_51, e7C_13, e7C_12, e7C_102, e7C_103, e7C_86, e7C_101]
def e7Kt_41 : Fin 9 → Fin 9 → ℕ := ![e7K_101, e7K_98, e7K_51, e7K_13, e7K_12, e7K_102, e7K_103, e7K_86, e7K_101]
theorem e7ok_41 : CheckData e7C_41 e7K_41 e7P_41 e7G_41 e7Ct_41 e7Kt_41 e7Q_41 e7H_41 := by
  decide +kernel
theorem e7ca_41 : e7cert.CheckAt ⟨41, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_41
def e7Ct_42 : Fin 9 → Mat 9 := ![e7C_104, e7C_99, e7C_52, e7C_14, e7C_102, e7C_12, e7C_105, e7C_82, e7C_104]
def e7Kt_42 : Fin 9 → Fin 9 → ℕ := ![e7K_104, e7K_99, e7K_52, e7K_14, e7K_102, e7K_12, e7K_105, e7K_82, e7K_104]
theorem e7ok_42 : CheckData e7C_42 e7K_42 e7P_42 e7G_42 e7Ct_42 e7Kt_42 e7Q_42 e7H_42 := by
  decide +kernel
theorem e7ca_42 : e7cert.CheckAt ⟨42, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_42
def e7Ct_43 : Fin 9 → Mat 9 := ![e7C_43, e7C_100, e7C_47, e7C_15, e7C_103, e7C_106, e7C_12, e7C_96, e7C_43]
def e7Kt_43 : Fin 9 → Fin 9 → ℕ := ![e7K_43, e7K_100, e7K_47, e7K_15, e7K_103, e7K_106, e7K_12, e7K_96, e7K_43]
theorem e7ok_43 : CheckData e7C_43 e7K_43 e7P_43 e7G_43 e7Ct_43 e7Kt_43 e7Q_43 e7H_43 := by
  decide +kernel
theorem e7ca_43 : e7cert.CheckAt ⟨43, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_43
def e7Ct_44 : Fin 9 → Mat 9 := ![e7C_107, e7C_92, e7C_18, e7C_102, e7C_14, e7C_13, e7C_108, e7C_76, e7C_107]
def e7Kt_44 : Fin 9 → Fin 9 → ℕ := ![e7K_107, e7K_92, e7K_18, e7K_102, e7K_14, e7K_13, e7K_108, e7K_76, e7K_107]
theorem e7ok_44 : CheckData e7C_44 e7K_44 e7P_44 e7G_44 e7Ct_44 e7Kt_44 e7Q_44 e7H_44 := by
  decide +kernel
theorem e7ca_44 : e7cert.CheckAt ⟨44, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_44
def e7Ct_45 : Fin 9 → Mat 9 := ![e7C_45, e7C_93, e7C_13, e7C_103, e7C_15, e7C_103, e7C_13, e7C_93, e7C_45]
def e7Kt_45 : Fin 9 → Fin 9 → ℕ := ![e7K_45, e7K_93, e7K_13, e7K_103, e7K_15, e7K_103, e7K_13, e7K_93, e7K_45]
theorem e7ok_45 : CheckData e7C_45 e7K_45 e7P_45 e7G_45 e7Ct_45 e7Kt_45 e7Q_45 e7H_45 := by
  decide +kernel
theorem e7ca_45 : e7cert.CheckAt ⟨45, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_45
def e7Ct_46 : Fin 9 → Mat 9 := ![e7C_14, e7C_94, e7C_16, e7C_109, e7C_110, e7C_14, e7C_72, e7C_68, e7C_22]
def e7Kt_46 : Fin 9 → Fin 9 → ℕ := ![e7K_14, e7K_94, e7K_16, e7K_109, e7K_110, e7K_14, e7K_72, e7K_68, e7K_22]
theorem e7ok_46 : CheckData e7C_46 e7K_46 e7P_46 e7G_46 e7Ct_46 e7Kt_46 e7Q_46 e7H_46 := by
  decide +kernel
theorem e7ca_46 : e7cert.CheckAt ⟨46, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_46
def e7Ct_47 : Fin 9 → Mat 9 := ![e7C_72, e7C_95, e7C_17, e7C_105, e7C_108, e7C_43, e7C_14, e7C_111, e7C_100]
def e7Kt_47 : Fin 9 → Fin 9 → ℕ := ![e7K_72, e7K_95, e7K_17, e7K_105, e7K_108, e7K_43, e7K_14, e7K_111, e7K_100]
theorem e7ok_47 : CheckData e7C_47 e7K_47 e7P_47 e7G_47 e7Ct_47 e7Kt_47 e7Q_47 e7H_47 := by
  decide +kernel
theorem e7ca_47 : e7cert.CheckAt ⟨47, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_47
def e7Ct_48 : Fin 9 → Mat 9 := ![e7C_53, e7C_66, e7C_70, e7C_53, e7C_16, e7C_112, e7C_110, e7C_89, e7C_20]
def e7Kt_48 : Fin 9 → Fin 9 → ℕ := ![e7K_53, e7K_66, e7K_70, e7K_53, e7K_16, e7K_112, e7K_110, e7K_89, e7K_20]
theorem e7ok_48 : CheckData e7C_48 e7K_48 e7P_48 e7G_48 e7Ct_48 e7Kt_48 e7Q_48 e7H_48 := by
  decide +kernel
theorem e7ca_48 : e7cert.CheckAt ⟨48, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_48
def e7Ct_49 : Fin 9 → Mat 9 := ![e7C_55, e7C_67, e7C_71, e7C_56, e7C_112, e7C_16, e7C_113, e7C_88, e7C_21]
def e7Kt_49 : Fin 9 → Fin 9 → ℕ := ![e7K_55, e7K_67, e7K_71, e7K_56, e7K_112, e7K_16, e7K_113, e7K_88, e7K_21]
theorem e7ok_49 : CheckData e7C_49 e7K_49 e7P_49 e7G_49 e7Ct_49 e7Kt_49 e7Q_49 e7H_49 := by
  decide +kernel
theorem e7ca_49 : e7cert.CheckAt ⟨49, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_49

theorem e7chunk1 : ∀ (i : ℕ) (h : i < 506), 25 ≤ i → i < 50 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_25, e7ca_26, e7ca_27, e7ca_28, e7ca_29, e7ca_30, e7ca_31, e7ca_32, e7ca_33, e7ca_34, e7ca_35, e7ca_36, e7ca_37, e7ca_38, e7ca_39, e7ca_40, e7ca_41, e7ca_42, e7ca_43, e7ca_44, e7ca_45, e7ca_46, e7ca_47, e7ca_48, e7ca_49]

end QuiverMutation.COQ3
