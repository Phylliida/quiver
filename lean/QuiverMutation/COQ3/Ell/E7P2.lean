import QuiverMutation.COQ3.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 50–74 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_50 : Fin 9 → Mat 9 := ![e7C_50, e7C_17, e7C_25, e7C_40, e7C_114, e7C_115, e7C_111, e7C_90, e7C_50]
def e7Kt_50 : Fin 9 → Fin 9 → ℕ := ![e7K_50, e7K_17, e7K_25, e7K_40, e7K_114, e7K_115, e7K_111, e7K_90, e7K_50]
theorem e7ok_50 : CheckData e7C_50 e7K_50 e7P_50 e7G_50 e7Ct_50 e7Kt_50 e7Q_50 e7H_50 := by
  decide +kernel
theorem e7ca_50 : e7cert.CheckAt ⟨50, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_50
def e7Ct_51 : Fin 9 → Mat 9 := ![e7C_116, e7C_114, e7C_18, e7C_41, e7C_17, e7C_117, e7C_108, e7C_85, e7C_118]
def e7Kt_51 : Fin 9 → Fin 9 → ℕ := ![e7K_116, e7K_114, e7K_18, e7K_41, e7K_17, e7K_117, e7K_108, e7K_85, e7K_118]
theorem e7ok_51 : CheckData e7C_51 e7K_51 e7P_51 e7G_51 e7Ct_51 e7Kt_51 e7Q_51 e7H_51 := by
  decide +kernel
theorem e7ca_51 : e7cert.CheckAt ⟨51, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_51
def e7Ct_52 : Fin 9 → Mat 9 := ![e7C_119, e7C_115, e7C_19, e7C_42, e7C_117, e7C_17, e7C_120, e7C_79, e7C_121]
def e7Kt_52 : Fin 9 → Fin 9 → ℕ := ![e7K_119, e7K_115, e7K_19, e7K_42, e7K_117, e7K_17, e7K_120, e7K_79, e7K_121]
theorem e7ok_52 : CheckData e7C_52 e7K_52 e7P_52 e7G_52 e7Ct_52 e7Kt_52 e7Q_52 e7H_52 := by
  decide +kernel
theorem e7ca_52 : e7cert.CheckAt ⟨52, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_52
def e7Ct_53 : Fin 9 → Mat 9 := ![e7C_18, e7C_74, e7C_116, e7C_18, e7C_48, e7C_122, e7C_107, e7C_84, e7C_48]
def e7Kt_53 : Fin 9 → Fin 9 → ℕ := ![e7K_18, e7K_74, e7K_116, e7K_18, e7K_48, e7K_122, e7K_107, e7K_84, e7K_48]
theorem e7ok_53 : CheckData e7C_53 e7K_53 e7P_53 e7G_53 e7Ct_53 e7Kt_53 e7Q_53 e7H_53 := by
  decide +kernel
theorem e7ca_53 : e7cert.CheckAt ⟨53, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_53
def e7Ct_54 : Fin 9 → Mat 9 := ![e7C_123, e7C_75, e7C_117, e7C_18, e7C_19, e7C_18, e7C_117, e7C_75, e7C_124]
def e7Kt_54 : Fin 9 → Fin 9 → ℕ := ![e7K_123, e7K_75, e7K_117, e7K_18, e7K_19, e7K_18, e7K_117, e7K_75, e7K_124]
theorem e7ok_54 : CheckData e7C_54 e7K_54 e7P_54 e7G_54 e7Ct_54 e7Kt_54 e7Q_54 e7H_54 := by
  decide +kernel
theorem e7ca_54 : e7cert.CheckAt ⟨54, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_54
def e7Ct_55 : Fin 9 → Mat 9 := ![e7C_19, e7C_78, e7C_119, e7C_49, e7C_125, e7C_49, e7C_119, e7C_78, e7C_126]
def e7Kt_55 : Fin 9 → Fin 9 → ℕ := ![e7K_19, e7K_78, e7K_119, e7K_49, e7K_125, e7K_49, e7K_119, e7K_78, e7K_126]
theorem e7ok_55 : CheckData e7C_55 e7K_55 e7P_55 e7G_55 e7Ct_55 e7Kt_55 e7Q_55 e7H_55 := by
  decide +kernel
theorem e7ca_55 : e7cert.CheckAt ⟨55, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_55
def e7Ct_56 : Fin 9 → Mat 9 := ![e7C_126, e7C_81, e7C_127, e7C_49, e7C_128, e7C_49, e7C_127, e7C_81, e7C_19]
def e7Kt_56 : Fin 9 → Fin 9 → ℕ := ![e7K_126, e7K_81, e7K_127, e7K_49, e7K_128, e7K_49, e7K_127, e7K_81, e7K_19]
theorem e7ok_56 : CheckData e7C_56 e7K_56 e7P_56 e7G_56 e7Ct_56 e7Kt_56 e7Q_56 e7H_56 := by
  decide +kernel
theorem e7ca_56 : e7cert.CheckAt ⟨56, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_56
def e7Ct_57 : Fin 9 → Mat 9 := ![e7C_129, e7C_92, e7C_30, e7C_112, e7C_21, e7C_20, e7C_130, e7C_131, e7C_129]
def e7Kt_57 : Fin 9 → Fin 9 → ℕ := ![e7K_129, e7K_92, e7K_30, e7K_112, e7K_21, e7K_20, e7K_130, e7K_131, e7K_129]
theorem e7ok_57 : CheckData e7C_57 e7K_57 e7P_57 e7G_57 e7Ct_57 e7Kt_57 e7Q_57 e7H_57 := by
  decide +kernel
theorem e7ca_57 : e7cert.CheckAt ⟨57, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_57
def e7Ct_58 : Fin 9 → Mat 9 := ![e7C_58, e7C_93, e7C_31, e7C_110, e7C_22, e7C_132, e7C_20, e7C_133, e7C_58]
def e7Kt_58 : Fin 9 → Fin 9 → ℕ := ![e7K_58, e7K_93, e7K_31, e7K_110, e7K_22, e7K_132, e7K_20, e7K_133, e7K_58]
theorem e7ok_58 : CheckData e7C_58 e7K_58 e7P_58 e7G_58 e7Ct_58 e7Kt_58 e7Q_58 e7H_58 := by
  decide +kernel
theorem e7ca_58 : e7cert.CheckAt ⟨58, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_58
def e7Ct_59 : Fin 9 → Mat 9 := ![e7C_59, e7C_87, e7C_32, e7C_89, e7C_23, e7C_131, e7C_134, e7C_20, e7C_59]
def e7Kt_59 : Fin 9 → Fin 9 → ℕ := ![e7K_59, e7K_87, e7K_32, e7K_89, e7K_23, e7K_131, e7K_134, e7K_20, e7K_59]
theorem e7ok_59 : CheckData e7C_59 e7K_59 e7P_59 e7G_59 e7Ct_59 e7Kt_59 e7Q_59 e7H_59 := by
  decide +kernel
theorem e7ca_59 : e7cert.CheckAt ⟨59, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_59
def e7Ct_60 : Fin 9 → Mat 9 := ![e7C_21, e7C_94, e7C_33, e7C_126, e7C_135, e7C_21, e7C_136, e7C_137, e7C_65]
def e7Kt_60 : Fin 9 → Fin 9 → ℕ := ![e7K_21, e7K_94, e7K_33, e7K_126, e7K_135, e7K_21, e7K_136, e7K_137, e7K_65]
theorem e7ok_60 : CheckData e7C_60 e7K_60 e7P_60 e7G_60 e7Ct_60 e7Kt_60 e7Q_60 e7H_60 := by
  decide +kernel
theorem e7ca_60 : e7cert.CheckAt ⟨60, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_60
def e7Ct_61 : Fin 9 → Mat 9 := ![e7C_136, e7C_95, e7C_34, e7C_113, e7C_130, e7C_63, e7C_21, e7C_138, e7C_139]
def e7Kt_61 : Fin 9 → Fin 9 → ℕ := ![e7K_136, e7K_95, e7K_34, e7K_113, e7K_130, e7K_63, e7K_21, e7K_138, e7K_139]
theorem e7ok_61 : CheckData e7C_61 e7K_61 e7P_61 e7G_61 e7Ct_61 e7Kt_61 e7Q_61 e7H_61 := by
  decide +kernel
theorem e7ca_61 : e7cert.CheckAt ⟨61, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_61
def e7Ct_62 : Fin 9 → Mat 9 := ![e7C_137, e7C_83, e7C_29, e7C_88, e7C_131, e7C_23, e7C_136, e7C_21, e7C_137]
def e7Kt_62 : Fin 9 → Fin 9 → ℕ := ![e7K_137, e7K_83, e7K_29, e7K_88, e7K_131, e7K_23, e7K_136, e7K_21, e7K_137]
theorem e7ok_62 : CheckData e7C_62 e7K_62 e7P_62 e7G_62 e7Ct_62 e7Kt_62 e7Q_62 e7H_62 := by
  decide +kernel
theorem e7ca_62 : e7cert.CheckAt ⟨62, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_62
def e7Ct_63 : Fin 9 → Mat 9 := ![e7C_63, e7C_96, e7C_35, e7C_109, e7C_132, e7C_22, e7C_61, e7C_139, e7C_63]
def e7Kt_63 : Fin 9 → Fin 9 → ℕ := ![e7K_63, e7K_96, e7K_35, e7K_109, e7K_132, e7K_22, e7K_61, e7K_139, e7K_63]
theorem e7ok_63 : CheckData e7C_63 e7K_63 e7P_63 e7G_63 e7Ct_63 e7Kt_63 e7Q_63 e7H_63 := by
  decide +kernel
theorem e7ca_63 : e7cert.CheckAt ⟨63, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_63
def e7Ct_64 : Fin 9 → Mat 9 := ![e7C_64, e7C_97, e7C_36, e7C_94, e7C_133, e7C_137, e7C_65, e7C_22, e7C_64]
def e7Kt_64 : Fin 9 → Fin 9 → ℕ := ![e7K_64, e7K_97, e7K_36, e7K_94, e7K_133, e7K_137, e7K_65, e7K_22, e7K_64]
theorem e7ok_64 : CheckData e7C_64 e7K_64 e7P_64 e7G_64 e7Ct_64 e7Kt_64 e7Q_64 e7H_64 := by
  decide +kernel
theorem e7ca_64 : e7cert.CheckAt ⟨64, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_64
def e7Ct_65 : Fin 9 → Mat 9 := ![e7C_65, e7C_64, e7C_23, e7C_60, e7C_134, e7C_60, e7C_23, e7C_64, e7C_65]
def e7Kt_65 : Fin 9 → Fin 9 → ℕ := ![e7K_65, e7K_64, e7K_23, e7K_60, e7K_134, e7K_60, e7K_23, e7K_64, e7K_65]
theorem e7ok_65 : CheckData e7C_65 e7K_65 e7P_65 e7G_65 e7Ct_65 e7Kt_65 e7Q_65 e7H_65 := by
  decide +kernel
theorem e7ca_65 : e7cert.CheckAt ⟨65, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_65
def e7Ct_66 : Fin 9 → Mat 9 := ![e7C_74, e7C_48, e7C_98, e7C_74, e7C_24, e7C_140, e7C_141, e7C_142, e7C_37]
def e7Kt_66 : Fin 9 → Fin 9 → ℕ := ![e7K_74, e7K_48, e7K_98, e7K_74, e7K_24, e7K_140, e7K_141, e7K_142, e7K_37]
theorem e7ok_66 : CheckData e7C_66 e7K_66 e7P_66 e7G_66 e7Ct_66 e7Kt_66 e7Q_66 e7H_66 := by
  decide +kernel
theorem e7ca_66 : e7cert.CheckAt ⟨66, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_66
def e7Ct_67 : Fin 9 → Mat 9 := ![e7C_78, e7C_49, e7C_99, e7C_81, e7C_140, e7C_24, e7C_143, e7C_144, e7C_38]
def e7Kt_67 : Fin 9 → Fin 9 → ℕ := ![e7K_78, e7K_49, e7K_99, e7K_81, e7K_140, e7K_24, e7K_143, e7K_144, e7K_38]
theorem e7ok_67 : CheckData e7C_67 e7K_67 e7P_67 e7G_67 e7Ct_67 e7Kt_67 e7Q_67 e7H_67 := by
  decide +kernel
theorem e7ca_67 : e7cert.CheckAt ⟨67, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_67
def e7Ct_68 : Fin 9 → Mat 9 := ![e7C_28, e7C_46, e7C_100, e7C_28, e7C_141, e7C_145, e7C_24, e7C_146, e7C_39]
def e7Kt_68 : Fin 9 → Fin 9 → ℕ := ![e7K_28, e7K_46, e7K_100, e7K_28, e7K_141, e7K_145, e7K_24, e7K_146, e7K_39]
theorem e7ok_68 : CheckData e7C_68 e7K_68 e7P_68 e7G_68 e7Ct_68 e7Kt_68 e7Q_68 e7H_68 := by
  decide +kernel
theorem e7ca_68 : e7cert.CheckAt ⟨68, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_68
def e7Ct_69 : Fin 9 → Mat 9 := ![e7C_29, e7C_33, e7C_91, e7C_29, e7C_142, e7C_144, e7C_137, e7C_24, e7C_36]
def e7Kt_69 : Fin 9 → Fin 9 → ℕ := ![e7K_29, e7K_33, e7K_91, e7K_29, e7K_142, e7K_144, e7K_137, e7K_24, e7K_36]
theorem e7ok_69 : CheckData e7C_69 e7K_69 e7P_69 e7G_69 e7Ct_69 e7Kt_69 e7Q_69 e7H_69 := by
  decide +kernel
theorem e7ca_69 : e7cert.CheckAt ⟨69, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_69
def e7Ct_70 : Fin 9 → Mat 9 := ![e7C_147, e7C_114, e7C_26, e7C_48, e7C_25, e7C_148, e7C_149, e7C_150, e7C_116]
def e7Kt_70 : Fin 9 → Fin 9 → ℕ := ![e7K_147, e7K_114, e7K_26, e7K_48, e7K_25, e7K_148, e7K_149, e7K_150, e7K_116]
theorem e7ok_70 : CheckData e7C_70 e7K_70 e7P_70 e7G_70 e7Ct_70 e7Kt_70 e7Q_70 e7H_70 := by
  decide +kernel
theorem e7ca_70 : e7cert.CheckAt ⟨70, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_70
def e7Ct_71 : Fin 9 → Mat 9 := ![e7C_151, e7C_115, e7C_27, e7C_49, e7C_148, e7C_25, e7C_152, e7C_153, e7C_119]
def e7Kt_71 : Fin 9 → Fin 9 → ℕ := ![e7K_151, e7K_115, e7K_27, e7K_49, e7K_148, e7K_25, e7K_152, e7K_153, e7K_119]
theorem e7ok_71 : CheckData e7C_71 e7K_71 e7P_71 e7G_71 e7Ct_71 e7Kt_71 e7Q_71 e7H_71 := by
  decide +kernel
theorem e7ca_71 : e7cert.CheckAt ⟨71, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_71
def e7Ct_72 : Fin 9 → Mat 9 := ![e7C_100, e7C_111, e7C_28, e7C_46, e7C_149, e7C_154, e7C_25, e7C_155, e7C_47]
def e7Kt_72 : Fin 9 → Fin 9 → ℕ := ![e7K_100, e7K_111, e7K_28, e7K_46, e7K_149, e7K_154, e7K_25, e7K_155, e7K_47]
theorem e7ok_72 : CheckData e7C_72 e7K_72 e7P_72 e7G_72 e7Ct_72 e7Kt_72 e7Q_72 e7H_72 := by
  decide +kernel
theorem e7ca_72 : e7cert.CheckAt ⟨72, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_72
def e7Ct_73 : Fin 9 → Mat 9 := ![e7C_91, e7C_90, e7C_29, e7C_33, e7C_150, e7C_153, e7C_136, e7C_25, e7C_34]
def e7Kt_73 : Fin 9 → Fin 9 → ℕ := ![e7K_91, e7K_90, e7K_29, e7K_33, e7K_150, e7K_153, e7K_136, e7K_25, e7K_34]
theorem e7ok_73 : CheckData e7C_73 e7K_73 e7P_73 e7G_73 e7Ct_73 e7Kt_73 e7Q_73 e7H_73 := by
  decide +kernel
theorem e7ca_73 : e7cert.CheckAt ⟨73, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_73
def e7Ct_74 : Fin 9 → Mat 9 := ![e7C_26, e7C_53, e7C_147, e7C_26, e7C_66, e7C_156, e7C_157, e7C_158, e7C_66]
def e7Kt_74 : Fin 9 → Fin 9 → ℕ := ![e7K_26, e7K_53, e7K_147, e7K_26, e7K_66, e7K_156, e7K_157, e7K_158, e7K_66]
theorem e7ok_74 : CheckData e7C_74 e7K_74 e7P_74 e7G_74 e7Ct_74 e7Kt_74 e7Q_74 e7H_74 := by
  decide +kernel
theorem e7ca_74 : e7cert.CheckAt ⟨74, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_74

theorem e7chunk2 : ∀ (i : ℕ) (h : i < 506), 50 ≤ i → i < 75 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_50, e7ca_51, e7ca_52, e7ca_53, e7ca_54, e7ca_55, e7ca_56, e7ca_57, e7ca_58, e7ca_59, e7ca_60, e7ca_61, e7ca_62, e7ca_63, e7ca_64, e7ca_65, e7ca_66, e7ca_67, e7ca_68, e7ca_69, e7ca_70, e7ca_71, e7ca_72, e7ca_73, e7ca_74]

end QuiverMutation.COQ3
